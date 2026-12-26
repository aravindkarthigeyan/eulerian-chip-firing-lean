-- Reused from the local ChordalMatching project, with renamed imports and namespace.
import ChipFiring.Machine.Decisions

/-! Binary digits and bounded words. The power of two operation
requires the exponent in unary. Random access to a digit accepts
a binary index, including out-of-range indices. -/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

def digits (width n : ℕ) := (List.range width).map n.testBit

@[simp] theorem digits_length (width n : ℕ) : (digits width n).length = width := by
  simp [digits]

theorem digits_succ (w n : ℕ) : digits (w+1) n =
    n.testBit 0 :: digits w (n/2) := by
  simp [digits,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.testBit_succ]

theorem digits_value (w n : ℕ) (t : n < 2^w) : binaryValue (digits w n) = n := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by rw [pow_zero] at t; omega
    subst n
    rfl
  | succ w ih =>
    have h : n/2 < 2^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at t)
    rw [digits_succ,binaryValue,ih _ h,Nat.testBit_zero]
    by_cases b : n%2 = 1 <;> simp [b] <;> omega

theorem value_bit (l : Tape) (i : ℕ) :
    (binaryValue l).testBit i = l.getD i false := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [binaryValue,Nat.testBit_zero]
      cases b <;> simp
  | succ i ih =>
    cases l with
    | nil => simp [binaryValue]
    | cons b l =>
      rw [Nat.testBit_succ,List.getD_cons_succ]
      have e : binaryValue (b::l)/2 = binaryValue l := by
        rw [binaryValue]
        cases b <;> simp
        omega
      rw [e,ih]

theorem bits_access (n i : ℕ) : n.bits.getD i false = n.testBit i := by
  rw [←value_bit,binaryValue_bits]

theorem double_iter (k x : ℕ) : (fun a : ℕ => 2*a)^[k] x = 2^k*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    ring

namespace Poly
variable {X : Type} {e : X → Tape} {n k : X → ℕ} {w : X → Tape}

theorem value (p : WordP e w) : Bin e (fun x => binaryValue (w x)) := p.thenDo normalize

theorem twoPow (h : Unary e k) : Bin e (fun x => 2^(k x)) := by
  let m := double.iterate Polynomial.X (by
    intro n a i hi
    rw [double_iter,Nat.size_eq_bits_len,Nat.size_eq_bits_len,Polynomial.eval_X,Nat.size_le]
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) hi))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self a) (Nat.two_pow_pos _)))
  apply ((h.pair (num e 1)).thenDo m).congr
  intro x
  change (fun a : ℕ => 2*a)^[k x] 1 = 2^(k x)
  rw [double_iter,mul_one]

theorem digit (p : Bin e n) (h : Bin e k) :
    Flag e (fun x => (n x).testBit (k x)) :=
  (p.encoded.atBit h).congr fun _ => bits_access _ _

theorem digitEq (p : Bin e n) (h : Bin e k) :
    Flag e (fun x => decide (n x / 2^(k x) % 2 = 1)) :=
  (p.digit h).congr fun _ => Nat.testBit_eq_decide_div_mod_eq

theorem writeDigits (p : Bin e n) (h : Unary e k) :
    WordP e (fun x => digits (k x) (n x)) :=
  h.tabBits (f := fun x => (n x).testBit) (fun _ _ a b => (p.comp a).digit b)

theorem drop (p : WordP e w) (h : Bin e k) : WordP e (fun x => (w x).drop (k x)) :=
  ((h.pair p.asList).thenDo (listDrop boolCode)).unlist

end Poly
end ChipFiring.Machine
