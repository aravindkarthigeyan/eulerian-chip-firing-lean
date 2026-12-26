import ChipFiring.SignedPlay

/-! # Output words for signed stabilization and constructive debt clearance -/
namespace ChipFiring
open Machine

namespace Ledger
variable (G : Ledger)

def summary (x : G.Script) (c : G.State) :=
  true :: Wire.pack (∑ i, x i).bits
    (Wire.pack (Wire.table fun i => (x i).bits) (Sandpile.vector c))

open Classical in
noncomputable def solve (p : Ledger → Prop) (f : Ledger → Tape) (v : Tape) : Tape :=
  let L := parse v
  if L.encode = v ∧ L.Balanced then if p L then f L else [false] else []

noncomputable def dollar := solve Winnable (fun L => L.summary L.loans L.assets)
noncomputable def stabilize := solve Halts (fun L => L.summary L.firedCount L.quietState)

theorem dollar_result (b : G.Balanced) :
    (¬G.Winnable ∧ dollar G.encode = [false]) ∨
    ∃ x c, dollar G.encode = G.summary x c ∧ G.Borrow c x ∧ (∀ i, 0 ≤ c i) ∧
      (∀ i, c i = G.transfer (-G.ints x) i) ∧
      (∀ z, (∀ i, 0 ≤ G.transfer (-G.ints z) i) → ∀ i, x i ≤ z i) ∧
      ∀ y d, G.Borrow d y → (∀ i, 0 ≤ d i) → y = x ∧ d = c := by
  classical
  simp only [dollar,solve,parse_encode,b,and_self,↓reduceIte]
  by_cases ok : G.Winnable
  · obtain ⟨r,t⟩ := G.legal_loans b ok
    rw [ite_eq_left ok,parse_encode]
    refine Or.inr ⟨G.loans,G.assets,rfl,r,t,fun i => G.loan_equation b _ i,
      fun z p => (G.least_loans b ok).2 z ?_,fun _ _ s => s.exact b⟩
    intro i
    rw [G.loan_equation b]
    exact p i
  exact .inl ⟨ok,ite_eq_right ok⟩

theorem signed_result (b : G.Balanced) :
    (G.Forever ∧ stabilize G.encode = [false]) ∨
    ∃ x c, stabilize G.encode = G.summary x c ∧ G.Fired c x ∧ G.Quiet c ∧
      ∀ y d, G.Fired d y → G.Quiet d → y = x ∧ d = c := by
  classical
  simp only [stabilize,solve,parse_encode,b,and_self,↓reduceIte]
  by_cases ok : G.Halts
  · obtain ⟨r,t⟩ := G.signed_stabilization b ok
    rw [ite_eq_left ok,parse_encode]
    exact Or.inr ⟨G.firedCount,G.quietState,rfl,r,t,fun _ _ s => G.fired_exact b s⟩
  exact .inl ⟨G.forever ok,ite_eq_right ok⟩

theorem rejects (v : Tape) :
    (dollar v = [] ↔ ¬ ∃ L : Ledger, L.encode = v ∧ L.Balanced) ∧
    (stabilize v = [] ↔ ¬ ∃ L : Ledger, L.encode = v ∧ L.Balanced) := by
  classical
  have e : (parse v).encode = v ∧ (parse v).Balanced ↔
      ∃ L : Ledger, L.encode = v ∧ L.Balanced := by
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨A,rfl,p⟩; simp [p]
  rw [←e]
  simp only [dollar,stabilize,solve]
  split_ifs <;> simp_all [summary]

end Ledger

namespace Machine
open OAI.Optimization.LinearProgramming.OracleSpec

namespace LedgerP
variable {X : Type} {e : X → Tape} {G : X → Ledger} (p : LedgerP e G)
include p

theorem pointed : SinkP e G (fun x => ⟨0,(G x).pos⟩) := ⟨p,num e 0⟩
theorem opposite : LedgerP e (fun x => (G x).opposite) :=
  ⟨p.size,p.pointed.dual (D := fun x => (G x).start) p.chips,p.arc⟩

variable (esr : ExtremalSignRecovery)
include esr

theorem after : VectorP e (fun x => (G x).assets) := by
  have l : VectorP e (fun x => (G x).ints (G x).loans) :=
    fun _ i a b => ((p.divisor.comp a).solveAt esr i b).int
  intro Y d k i a b
  exact (p.chips k i a b).plus (p.pointed.delta
    (D := fun x => (G x).ints (G x).loans) l k i a b)

theorem summary {D : ∀ x, (G x).State} (h : VectorP e D) :
    WordP e (fun x => (G x).summary (G x).loans (D x)) := by
  have t := p.size.sumFin (fun x => (G x).pos) (f := fun x => (G x).loans)
    (fun _ i a b => (p.divisor.comp a).solveAt esr i b)
  exact (bit e true).prepend (t.encoded.pack ((p.divisor.vector esr).pack (p.pointed.field h)))

theorem fireReport :
    WordP e (fun x => (G x).summary (G x).firedCount (G x).quietState) :=
  p.opposite.summary esr (D := fun x => (G x).quietState)
    (p.opposite.pointed.dual (D := fun x => (G x).opposite.assets) (p.opposite.after esr))

end LedgerP

private theorem solveP {p : Ledger → Prop} {f : Ledger → Tape}
    (test : Decides id (fun w => (Ledger.parse w).Balanced ∧ p (Ledger.parse w)))
    (out : WordP id (fun w => f (Ledger.parse w))) : WordP id (Ledger.solve p f) := by
  classical
  have raw := Decides.of_flag (LedgerP.raw.writing.sameWord (Poly.self id))
  apply ((raw.conj LedgerP.raw.balanced).flag.pick
    (test.flag.pick out (literal _ [false])) (literal _ [])).congr
  intro w
  simp only [Ledger.solve,id_eq,decide_eq_true_eq]
  split
  · rename_i h
    simp [h.2]
  · rfl

theorem dollarFP (esr : ExtremalSignRecovery) : WordP id Ledger.dollar := by
  apply solveP (p := Ledger.Winnable) (f := fun L => L.summary L.loans L.assets) _
    (LedgerP.raw.summary esr (LedgerP.raw.after esr))
  exact (LedgerP.raw.balanced.conj (LedgerP.raw.divisor.decide esr)).ext fun _ =>
    and_congr_right fun h => Ledger.divisor_iff _ h

theorem signedFP (esr : ExtremalSignRecovery) : WordP id Ledger.stabilize := by
  apply solveP (p := Ledger.Halts) (f := fun L => L.summary L.firedCount L.quietState) _
    (LedgerP.raw.fireReport esr)
  exact (LedgerP.raw.balanced.conj (LedgerP.raw.opposite.divisor.decide esr)).ext fun w =>
    and_congr_right fun h => ((Ledger.parse w).opposite.divisor_iff h).trans
      ((Ledger.parse w).opposite_win h)

end Machine
end ChipFiring
