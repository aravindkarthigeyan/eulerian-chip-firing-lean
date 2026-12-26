import ChipFiring.Machine.Coordinates

/-! Computing least solutions for arbitrary raw-word families. -/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

namespace Access

def probeAt (q : Problem) (i k : ℕ) :=
  q.probe ⟨i % q.n,Nat.mod_lt _ q.pos⟩ k

def probeOn (Q : Tape → Problem) (w : Tape) : Problem :=
  probeAt (Q (Wire.snd (Wire.snd w))) (binaryValue (Wire.fst w))
    (binaryValue (Wire.fst (Wire.snd w)))

variable {Q : Tape → Problem} (p : Access id Q)
include p

theorem probeAny : Access id (probeOn Q) := by
  have a := Poly.self (id : Tape → Tape)
  have s := p.comp a.rightWord.rightWord
  exact s.probe (i := fun w => ⟨binaryValue (Wire.fst w) % (Q (Wire.snd (Wire.snd w))).n,
    Nat.mod_lt _ (Q (Wire.snd (Wire.snd w))).pos⟩)
    (a.leftWord.value.mod s.size.bits) a.rightWord.leftWord.value

variable (esr : ExtremalSignRecovery) {X : Type} {e : X → Tape} {l : X → Tape}
  (a : WordP e l) (i : ∀ x, Fin (Q (l x)).n) (b : Bin e (fun x => (i x).val))
include esr a b

theorem compare {k : X → ℕ} (c : Bin e k) :
    Decides e (fun x => (Q (l x)).solution (i x) ≤ k x) := by
  have s := b.encoded.pack (c.encoded.pack a)
  have ok := (bounded_feasibility p esr).comp a
  have probe := (bounded_feasibility p.probeAny esr).comp s
  apply (ok.neg.disj probe).ext
  intro x
  rw [(Q (l x)).solution_test]
  simp only [probeOn,Wire.snd_pack,Wire.fst_pack,binaryValue_bits]
  simp [probeAt,Nat.mod_eq_of_lt (i x).isLt]

theorem solveAt : Bin e (fun x => (Q (l x)).solution (i x)) := by
  refine BinarySearch.compute (p.bound.comp a).encoded.len ?_ ?_
  · intro x
    rw [Nat.size_eq_bits_len]
    exact ((Q (l x)).solution_le (i x)).trans_lt (Nat.lt_size_self _)
  · intro Z d j k h u
    exact p.compare esr (a.comp h) (fun z => i (j z)) (b.comp h) u

end Access
end ChipFiring.Machine
