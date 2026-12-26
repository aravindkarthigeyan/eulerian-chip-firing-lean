import ChipFiring.Machine.Wire
import OAI.Computability.QuantumFactoring.BitStackIntegers
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Signed arithmetic, uniform finite quantifiers and summation. -/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

abbrev Signed {X : Type} (e : X → Tape) := Poly e intCode

variable {X Y : Type} {e : X → Tape} {r : Y → Tape} {P Q : X → Prop}
  {n m : X → ℕ} {u v : X → ℤ}

namespace Decides

open Classical in
theorem flag (p : Decides e P) : Flag e (fun x => decide (P x)) := by
  obtain ⟨f,k,h⟩ := p
  exact k.congr fun _ => Bool.eq_iff_iff.mpr (by simp [h])

theorem of_flag [∀ x, Decidable (P x)] (f : Flag e (fun x => decide (P x))) :
    Decides e P := ⟨_,f,fun _ => decide_eq_true_iff⟩

theorem conj (p : Decides e P) (q : Decides e Q) : Decides e (fun x => P x ∧ Q x) := by
  obtain ⟨f,k,h⟩ := p
  obtain ⟨g,l,t⟩ := q
  exact ⟨_,k.and l,fun _ => by simp only [Bool.and_eq_true,h,t]⟩

theorem disj (p : Decides e P) (q : Decides e Q) : Decides e (fun x => P x ∨ Q x) := by
  obtain ⟨f,k,h⟩ := p
  obtain ⟨g,l,t⟩ := q
  exact ⟨_,k.or l,fun _ => by simp only [Bool.or_eq_true,h,t]⟩

theorem neg (p : Decides e P) : Decides e (fun x => ¬ P x) := by
  obtain ⟨f,k,h⟩ := p
  exact ⟨_,k.neg,fun x => by dsimp only; rw [←h x]; simp⟩

theorem comp {j : Y → X} (p : Decides e P) (q : Poly r e j) :
    Decides r (fun y => P (j y)) := p.reduce q fun _ => Iff.rfl

end Decides

namespace Poly

theorem int (p : Bin e n) : Signed e (fun x => n x) := p.thenDo natToInt
theorem opp (p : Signed e u) : Signed e (fun x => -u x) := p.thenDo intNeg
theorem plus (p : Signed e u) (q : Signed e v) : Signed e (fun x => u x + v x) :=
  (p.pair q).thenDo intAdd
theorem minus (p : Signed e u) (q : Signed e v) : Signed e (fun x => u x - v x) :=
  (p.pair q).thenDo intSub
theorem times (p : Signed e u) (q : Signed e v) : Signed e (fun x => u x * v x) :=
  (p.pair q).thenDo intMul
theorem abs (p : Signed e u) : Bin e (fun x => (u x).natAbs) := p.thenDo intAbs
theorem sign (p : Signed e u) : Flag e (fun x => decide (u x < 0)) := p.thenDo intSign

theorem nonnegPart (p : Signed e u) : Bin e (fun x => (u x).toNat) := by
  apply (p.sign.test (num e 0) p.abs).congr
  intro x
  split <;> omega

theorem zlt (p : Signed e u) (q : Signed e v) : Decides e (fun x => u x < v x) :=
  (Decides.of_flag (p.minus q).sign).ext fun _ => sub_neg

theorem zle (p : Signed e u) (q : Signed e v) : Decides e (fun x => u x ≤ v x) :=
  (q.zlt p).neg.ext fun _ => not_lt

theorem zeq (p : Signed e u) (q : Signed e v) : Decides e (fun x => u x = v x) :=
  ((p.zle q).conj (q.zle p)).ext fun _ => le_antisymm_iff.symm

theorem fixed (e : X → Tape) (z : ℤ) : Signed e (fun _ => z) := const e intCode z

theorem someFin (p : Unary e n) (pos : ∀ x, 0 < n x)
    {A : ∀ x, Fin (n x) → Prop}
    (body : ∀ {Z : Type} {d : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly d e j → Bin d (fun z => (i z).val) → Decides d (fun z => A (j z) (i z))) :
    Decides e (fun x => ∃ i, A x i) := by
  classical
  have t := p.finTable (r := boolCode) (f := fun x i => decide (A x i)) pos false
    (fun j i a b => (body j i a b).flag)
  apply (Decides.of_flag ((num e 0).lt t.unlist.ones.bits)).ext
  intro x
  simp [List.count_pos_iff]

theorem allFin (p : Unary e n) (pos : ∀ x, 0 < n x)
    {A : ∀ x, Fin (n x) → Prop}
    (body : ∀ {Z : Type} {d : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly d e j → Bin d (fun z => (i z).val) → Decides d (fun z => A (j z) (i z))) :
    Decides e (fun x => ∀ i, A x i) := by
  have g := p.someFin pos (A := fun x i => ¬ A x i) (fun j i a b => (body j i a b).neg)
  exact g.neg.ext fun _ => by simp

-- Natural summation adapts the argument in ChordalMatching.
private theorem bits_add (a b : ℕ) :
    (a+b).bits.length ≤ a.bits.length + b.bits.length + 1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  have ha : a < 2^(a.bits.length + b.bits.length) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide)
      (by simp only [Nat.size_eq_bits_len]; omega))
  have hb : b < 2^(a.bits.length + b.bits.length) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide)
      (by simp only [Nat.size_eq_bits_len]; omega))
  rw [pow_succ]
  omega

private theorem sum_bound (xs : List ℕ) (b i : ℕ) :
    ((xs.take i).foldl (fun s a => a+s) b).bits.length ≤
    (listCode Nat.bits xs).length + b.bits.length := by
  induction xs generalizing b i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons,List.foldl_cons,listCode_length_cons]
      have t := ih (a+b) i
      have h := bits_add a b
      omega

private theorem sum_fold (l : List ℕ) (a : ℕ) :
    l.foldl (fun s b => b+s) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons,ih,List.sum_cons]
    omega

theorem sumFin (sz : Unary e n) (pos : ∀ x, 0 < n x) {f : ∀ x, Fin (n x) → ℕ}
    (body : ∀ {Z : Type} {d : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly d e j → Bin d (fun z => (i z).val) → Bin d (fun z => f (j z) (i z))) :
    Bin e (fun x => ∑ i, f x i) := by
  have p := sz.finTable (r := Nat.bits) (f := f) pos 0 body
  let step := foldList 0 binaryAdd Polynomial.X (by
    intro xs b i
    rw [Polynomial.eval_X]
    exact sum_bound xs b i)
  apply ((p.pair (num e 0)).thenDo step).congr
  intro x
  change ((List.finRange (n x)).map (f x)).foldl (fun s b => b+s) 0 = _
  rw [sum_fold,zero_add,← List.sum_toFinset _ (List.nodup_finRange _)]
  apply Finset.sum_congr _ (by intros; rfl)
  ext
  simp

theorem sumZ (sz : Unary e n) (pos : ∀ x, 0 < n x) {f : ∀ x, Fin (n x) → ℤ}
    (body : ∀ {Z : Type} {d : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly d e j → Bin d (fun z => (i z).val) → Signed d (fun z => f (j z) (i z))) :
    Signed e (fun x => ∑ i, f x i) := by
  have h := sz.sumFin pos (f := fun x i => (f x i).toNat)
    (fun j i a b => (body j i a b).nonnegPart)
  have g := sz.sumFin pos (f := fun x i => (-f x i).toNat)
    (fun j i a b => (body j i a b).opp.nonnegPart)
  apply (h.int.minus g.int).congr
  intro x
  rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

end Poly
end ChipFiring.Machine
