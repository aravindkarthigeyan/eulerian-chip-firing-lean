import ChipFiring.Least
import ChipFiring.Machine.BinarySearch

/-! Computing every coordinate of the least solution in polynomial bit
time, including the cost of writing the comparison instances. -/

namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

variable {X : Type} {e : X → Tape} {Q : X → Problem} {S : X → System}

theorem Access.probe (p : Access e Q) {i : ∀ x, Fin (Q x).n} {k : X → ℕ}
    (a : Bin e (fun x => (i x).val)) (b : Bin e k) :
    Access e (fun x => (Q x).probe (i x) (k x)) := by
  refine ⟨p.size,p.bound,?_⟩
  intro Y d j v z h t g
  exact (p.run j v z h t g).conj
    ((g id (fun y => i (j y)) (Poly.self d) (a.comp h)).zle (b.int.comp h))

namespace SystemP

def instanceOf (w : Tape) := System.parse (Wire.snd (Wire.snd w))

def formProbe (s : System) (i k : ℕ) : Problem :=
  s.problem.probe ⟨i % s.n,Nat.mod_lt _ s.hn⟩ k

def probeInput (w : Tape) : Problem :=
  formProbe (instanceOf w) (binaryValue (Wire.fst w)) (binaryValue (Wire.fst (Wire.snd w)))

theorem probe_access : Access id probeInput := by
  have p := Poly.self (id : Tape → Tape)
  have h : SystemP id instanceOf := SystemP.raw.comp p.rightWord.rightWord
  exact h.access.probe (i := fun w => ⟨binaryValue (Wire.fst w) % (instanceOf w).n,
    Nat.mod_lt _ (instanceOf w).hn⟩)
    (p.leftWord.value.mod h.n.bits) p.rightWord.leftWord.value

variable (p : SystemP e S)
include p

theorem compare (esr : ExtremalSignRecovery) (i : ∀ x, Fin (S x).n)
    (a : Bin e (fun x => (i x).val)) {k : X → ℕ} (b : Bin e k) :
    Decides e (fun x => (S x).problem.solution (i x) ≤ k x) := by
  have w := a.encoded.pack (b.encoded.pack p.writing)
  have t := (bounded_feasibility probe_access esr).comp w
  apply ((p.decide esr).neg.disj t).ext
  intro x
  refine Iff.trans ?_ ((S x).problem.solution_test (i x) (k x)).symm
  simp only [probeInput,instanceOf,Wire.snd_pack,Wire.fst_pack,System.parse_encode,
    binaryValue_bits]
  simp [formProbe,Nat.mod_eq_of_lt (i x).isLt]
  rfl

theorem solveAt (esr : ExtremalSignRecovery) (i : ∀ x, Fin (S x).n)
    (a : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (S x).problem.solution (i x)) := by
  refine BinarySearch.compute p.access.bound.encoded.len ?_ ?_
  · intro x
    rw [Nat.size_eq_bits_len]
    exact ((S x).problem.solution_le (i x)).trans_lt (Nat.lt_size_self _)
  · intro Z d j k h b
    exact (p.comp h).compare esr (fun z => i (j z)) (a.comp h) b

theorem vector (esr : ExtremalSignRecovery) :
    WordP e (fun x => Wire.table fun i : Fin (S x).n =>
      ((S x).problem.solution i).bits) := by
  refine p.n.dump (fun x => (S x).hn)
    (f := fun x i => ((S x).problem.solution i).bits) ?_
  intro Z d j i h b
  exact ((p.comp h).solveAt esr i b).encoded

end SystemP
end ChipFiring.Machine
