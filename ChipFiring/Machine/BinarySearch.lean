import ChipFiring.Machine.Arithmetic

/-! Turning a comparison procedure into a binary output procedure. Each
iteration writes one more high bit. The binary accumulator grows by at
most one bit even on malformed intermediate states. -/

namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

namespace BinarySearch
variable {X : Type} {e : X → Tape}

abbrev State (X : Type) := X × ℕ × ℕ
abbrev code (e : X → Tape) := prodCode e (prodCode unaryCode Nat.bits)

def pivot (r u : ℕ) := (2*u+1)*2^(r-1) - 1

def step (f : X → ℕ → Bool) (s : State X) : State X :=
  let r := s.2.1
  let u := s.2.2
  (s.1,r-1,if f s.1 (pivot r u) then 2*u else 2*u+1)

theorem step_length (f : X → ℕ → Bool) (s : State X) :
    (code e (step f s)).length ≤ (code e s).length + 1 := by
  have b : (step f s).2.2.size ≤ s.2.2.size + 1 := by
    rw [Nat.size_le,pow_succ]
    have := Nat.lt_size_self s.2.2
    simp only [step]
    split <;> omega
  simp only [code,prodCode,pairBits_length,unaryCode,List.length_replicate,Nat.size_eq_bits_len]
  have t : (step f s).2.1 ≤ s.2.1 := Nat.sub_le _ 1
  have w : (step f s).1 = s.1 := rfl
  rw [w]
  omega

theorem correct {f : X → ℕ → Bool} {x : X} {target : ℕ}
    (spec : ∀ m, f x m = true ↔ target ≤ m) (r u : ℕ)
    (lo : u * 2^r ≤ target) (hi : target < (u+1)*2^r) :
    ((step f)^[r] (x,r,u)).2.2 = target := by
  induction r generalizing u with
  | zero =>
    simp at lo hi
    simp
    omega
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    simp only [step,Nat.add_sub_cancel,spec,pivot]
    have a : (2*u+1)*2^r = u*2^(r+1) + 2^r := by ring
    have b : (2*u+1+1)*2^r = (u+1)*2^(r+1) := by ring
    have c : (2*u)*2^r = u*2^(r+1) := by ring
    have := Nat.two_pow_pos r
    split
    · apply ih <;> omega
    · apply ih <;> omega

theorem compute {value width : X → ℕ} (w : Unary e width)
    (range : ∀ x, value x < 2^(width x))
    (le : ∀ {Z : Type} {d : Z → Tape} (j : Z → X) (k : Z → ℕ),
      Poly d e j → Bin d k → Decides d (fun z => value (j z) ≤ k z)) :
    Bin e value := by
  classical
  let f (x : X) (m : ℕ) := decide (value x ≤ m)
  have st : Poly (code e) (code e) (step f) := by
    have x := Poly.fstP e (prodCode unaryCode Nat.bits)
    have tail := Poly.sndP e (prodCode unaryCode Nat.bits)
    have r := (Poly.fstP unaryCode Nat.bits).comp tail
    have u := (Poly.sndP unaryCode Nat.bits).comp tail
    have half := r.usub (tally _ 1)
    have even := (num _ 2).mul u
    have odd := even.add (num _ 1)
    have q := (odd.mul half.twoPow).sub (num _ 1)
    apply (x.pair (half.pair ((le _ _ x q).flag.pick even odd))).congr
    intro s
    simp [step,f,pivot]
  obtain ⟨p⟩ := st
  let it := p.iterateLinear 1 (step_length f)
  have first := (Poly.self e).pair (w.pair (num e 0))
  have z := (w.pair first).thenDo it
  apply ((Poly.sndP unaryCode Nat.bits).comp
    ((Poly.sndP e (prodCode unaryCode Nat.bits)).comp z)).congr
  intro x
  exact correct (x := x) (f := f) (target := value x) (fun _ => decide_eq_true_iff)
    (width x) 0 (by simp) (by simpa using range x)

end BinarySearch
end ChipFiring.Machine
