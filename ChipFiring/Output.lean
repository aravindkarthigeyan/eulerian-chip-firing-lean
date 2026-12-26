import ChipFiring.Odometer

namespace ChipFiring.Machine
open OAI.Optimization.LinearProgramming.OracleSpec
open OAI.ExactQuantumFactoring.BitStackProgram

variable {X : Type} {e : X → Tape} {G : X → Pile}

namespace PileP
variable (p : PileP e G) (esr : ExtremalSignRecovery)
include p esr

theorem count (i : ∀ x, (G x).Vertex) (b : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (G x).odometer (i x)) :=
  p.system.solveAt esr i b

theorem duration : Bin e (fun x => (G x).duration) :=
  p.size.sumFin (fun x => (G x).pos) (f := fun x => (G x).odometer)
    (fun _ i a b => (p.comp a).count esr i b)

theorem finalAt (i : ∀ x, (G x).Vertex) (b : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (G x).finalPiles (i x)) := by
  have total := p.size.sumFin (fun x => (G x).pos)
    (f := fun x j => (G x).arc j (i x) * (G x).odometer j)
    (fun l j a c => (p.arc l j _ a c (b.comp a)).mul ((p.comp a).count esr j c))
  exact ((p.chips id i (Poly.self _) b).add total).sub
    ((p.degree i b).mul (p.count esr i b))

theorem summary :
    WordP e (fun x => Pile.encodeOutcome (G := G x) (G x).duration
      (G x).finalPiles (G x).odometer) := by
  have u := p.size.dump (fun x => (G x).pos) (f := fun x i => ((G x).finalPiles i).bits)
    (fun _ i a b => ((p.comp a).finalAt esr i b).encoded)
  exact (bit _ true).prepend ((p.duration esr).encoded.pack ((p.system.vector esr).pack u))

end PileP

theorem outputP (esr : ExtremalSignRecovery) : WordP id Pile.output := by
  classical
  have valid := (Decides.of_flag (rawPile.writing.sameWord (Poly.self id))).conj rawPile.balanced
  have yes := rawPile.system.decide esr
  apply (valid.flag.pick (yes.flag.pick (rawPile.summary esr) (literal _ [false]))
    (literal _ [])).congr
  intro w
  simp only [decide_eq_true_eq,id_eq,Pile.output]
  split
  · rename_i h
    rw [(Pile.parse w).reduction h.2]
  · rfl

def FP (f : Tape → Tape) :=
  ∃ M : Turing.TM2ComputableInPolyTime id id f, ∀ k, Finite (M.tm.Γ k)

theorem fp {f : Tape → Tape} (h : WordP id f) : FP f := by
  obtain ⟨p⟩ := h
  exact ⟨p.toTM2,p.toTM2_finite⟩

end ChipFiring.Machine
