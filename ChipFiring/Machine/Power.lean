import ChipFiring.Machine.Arithmetic

namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
variable {X : Type} {e : X → Tape}

namespace Poly

private theorem mul_bound (a b : ℕ) :
    (a*b).bits.length ≤ a.bits.length + b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len,Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem product_bound (xs : List ℕ) (b i : ℕ) :
    ((xs.take i).foldl (fun s a => a*s) b).bits.length ≤
      (listCode Nat.bits xs).length + b.bits.length := by
  induction xs generalizing b i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons,List.foldl_cons,listCode_length_cons]
      have p := ih (a*b) i
      have q := mul_bound a b
      omega

private theorem product_eq (a b n : ℕ) :
    (List.replicate n a).foldl (fun s c => c*s) b = a^n * b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.foldl_cons,ih,pow_succ,mul_assoc]

theorem power {a n : X → ℕ} (base : Bin e a) (exp : Unary e n) :
    Bin e (fun x => a x ^ n x) := by
  have p := exp.table (r := Nat.bits) (f := fun x _ => a x) 0 (fun _ _ h _ => base.comp h)
  let step := foldList 1 binaryMul Polynomial.X (by
    intro xs b i
    rw [Polynomial.eval_X]
    exact product_bound xs b i)
  apply ((p.pair (num e 1)).thenDo step).congr
  intro x
  change ((List.range (n x)).map (fun _ => a x)).foldl (fun s c => c*s) 1 = _
  rw [List.map_const',List.length_range,product_eq,mul_one]

end Poly

namespace Decides

theorem someBool {P : X → Bool → Prop} (p : ∀ b, Decides e (fun x => P x b)) :
    Decides e (fun x => ∃ b, P x b) :=
  ((p false).disj (p true)).ext fun _ => by simp

theorem allBool {P : X → Bool → Prop} (p : ∀ b, Decides e (fun x => P x b)) :
    Decides e (fun x => ∀ b, P x b) :=
  ((p false).conj (p true)).ext fun _ => by simp

theorem imp {P Q : X → Prop} (p : Decides e P) (q : Decides e Q) :
    Decides e (fun x => P x → Q x) :=
  (p.neg.disj q).ext fun _ => or_iff_not_imp_left.trans (by simp)

theorem isTrue {p : X → Bool} (h : Flag e p) : Decides e (fun x => p x = true) :=
  ⟨p,h,fun _ => Iff.rfl⟩

theorem isFalse {p : X → Bool} (h : Flag e p) : Decides e (fun x => p x = false) :=
  (isTrue h).neg.ext fun _ => by simp

end Decides
end ChipFiring.Machine
