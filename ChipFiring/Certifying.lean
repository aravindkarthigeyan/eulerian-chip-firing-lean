import ChipFiring.Certificates
import ChipFiring.Output

/-! # Certifying algorithms on canonical words -/
namespace ChipFiring
open Machine Potential OAI.Optimization.LinearProgramming.OracleSpec

namespace System

noncomputable def output (v : Tape) :=
  if (parse v).encode = v then (parse v).problem.certificate else []

theorem certificate_result (s : System) :
    (∃ x : Fin s.n → ℕ, output s.encode = s.problem.print true x ∧
      s.Satisfied (fun i => x i) ∧ (∀ i, x i ≤ s.problem.B) ∧
      ∀ y : Fin s.n → ℕ, s.Satisfied (fun i => y i) → ∀ i, x i ≤ y i) ∨
    (∃ c, output s.encode = s.problem.print false c ∧
      (∀ i, c i ≤ s.problem.refutation.B) ∧ Fits s.problem.refutation.test c ∧ ¬s.Satisfiable) := by
  rw [output,parse_encode,ite_eq_left rfl]
  rcases s.problem.certificate_spec with ⟨x,e,b,p,l⟩|⟨c,e,b,f,h⟩
  · exact .inl ⟨x,e,p,b,l⟩
  · exact .inr ⟨c,e,b,f,mt s.feasible_iff.mpr h⟩

theorem outputP (esr : ExtremalSignRecovery) : WordP id output :=
  (SystemP.raw.writing.sameWord (Poly.self id)).test (certificates SystemP.raw.access esr)
    (literal id [])

end System

namespace Pile

open Classical in
noncomputable def certificate (v : Tape) :=
  let G := parse v
  if G.encode = v ∧ G.Balanced then G.system.problem.certificate else []

variable (G : Pile)

theorem negative_verifier (bal : G.Balanced) (c : G.Config)
    (f : Fits G.system.problem.refutation.test c) : G.Infinite :=
  G.endless_of_not (mt (G.reduction bal).mpr (G.system.problem.refutes f))

theorem positive_verifier (bal : G.Balanced) (x : G.Config)
    (f : Fits G.system.problem.test x) : G.Halts :=
  G.halts_iff_stops.mpr ⟨x,fun i => (G.row_spec bal i x).mp (f i (0 : Fin 1)).choose_spec⟩

theorem certificates_correct (bal : G.Balanced) :
    (certificate G.encode = G.system.problem.print true G.odometer ∧
      Fits G.system.test G.odometer ∧
      G.Counted G.duration G.finalPiles G.odometer ∧ G.Stable G.finalPiles) ∨
    (∃ c, certificate G.encode = G.system.problem.print false c ∧
      (∀ i, c i ≤ G.system.problem.refutation.B) ∧
      Fits G.system.problem.refutation.test c ∧ G.Infinite) := by
  classical
  unfold certificate
  rw [parse_encode]
  simp only [bal,and_self,↓reduceIte]
  by_cases h : G.Halts
  · have ok := (G.reduction bal).mpr h
    rw [Problem.certificate,ite_eq_left ok]
    exact .inl ⟨rfl,(G.system.problem.solution_ok ok).1,G.exact_stabilization bal h⟩
  · have no := mt (G.reduction bal).mp h
    have f := G.system.problem.refutation.solution_ok (G.system.problem.alternative.mpr no)
    rw [Problem.certificate,ite_eq_right no]
    exact .inr ⟨_,rfl,G.system.problem.refutation.solution_le,f.1,G.negative_verifier bal _ f.1⟩

theorem certificateP (esr : ExtremalSignRecovery) : WordP id certificate := by
  classical
  have p := (Decides.of_flag (rawPile.writing.sameWord (Poly.self id))).conj rawPile.balanced
  apply (p.flag.pick (certificates rawPile.system.access esr) (literal id [])).congr
  intro v
  simp only [id_eq,certificate,decide_eq_true_eq]

end Pile
end ChipFiring
