import ChipFiring.Potential
import OAI.Optimization.LinearProgramming.OracleSpec.PriceGame
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price queries for the bounded potential problem. There is one good per
coordinate. Both explanations use the entire set, including every tie. -/
namespace ChipFiring.Potential
open OAI.Optimization.LinearProgramming.OracleSpec

variable {n B : ℕ} {P : Test n}

def scale (n B : ℕ) := horizon n B + 1
def radius (n B : ℕ) := scale n B * (B + 2)

/-- The ceiling of (pᵢ − pⱼ)/M, written with a single floor. -/
def estimate (B : ℕ) (i : Fin n) (p : Fin n → ℚ) (j : Fin n) : ℤ :=
  -⌊(p j - p i) / (scale n B : ℚ)⌋

def Answer (P : Test n) (B : ℕ) (i : Fin n) (p : Fin n → ℚ) :=
  checked P B i (estimate B i p)

def Explains (P : Test n) (B : ℕ) (sign : Bool) (c : Fin n → ℕ) : Prop :=
  (∀ i, c i ≤ radius n B) ∧
    ∀ i p, (∀ j, adjustedCost sign c p i ≤ adjustedCost sign c p j) →
      (Answer P B i p ↔ sign = true)

theorem scale_pos (n B : ℕ) : 0 < scale n B := Nat.succ_pos _
theorem radius_pos (n B : ℕ) : 0 < radius n B := Nat.mul_pos (scale_pos ..) (by omega)

theorem positive (d : Downward P) (h : Feasible P B) :
    ∃ c, Explains P B true c := by
  obtain ⟨x,b,f⟩ := h
  refine ⟨fun i => scale n B * x i,fun i => Nat.mul_le_mul_left _ (by have := b i; omega),?_⟩
  intro i p a
  refine ⟨fun _ => rfl, fun _ => checked_down d i _ (diff x i) ?_ ⟨f i,?_⟩⟩
  · intro j
    have u := a j
    simp only [adjustedCost,↓reduceIte,Nat.cast_mul] at u
    have pos : 0 < (scale n B : ℚ) := by exact_mod_cast scale_pos n B
    have v : (x i : ℤ) - x j ≤ ⌊(p j - p i) / (scale n B : ℚ)⌋ := by
      rw [Int.le_floor,le_div_iff₀ pos]
      push_cast
      linarith
    unfold estimate diff
    omega
  · intro j
    have := b j
    unfold diff
    omega

def reverseCost (B : ℕ) (x t : Fin n → ℕ) (i : Fin n) :=
  scale n B * (B + 1 - x i) + t i

theorem reverse_bound {x t : Fin n → ℕ} (ht : ∀ i, t i ≤ horizon n B) (i : Fin n) :
    reverseCost B x t i ≤ radius n B := by
  have q := Nat.mul_le_mul_left (scale n B) (Nat.sub_le (B+1) (x i))
  have a : t i ≤ scale n B := (ht i).trans (Nat.le_succ _)
  unfold reverseCost radius
  rw [show B+2 = (B+1)+1 by omega, Nat.mul_succ]
  exact Nat.add_le_add q a

/-- At a negative minimizer, the ceiling gives sufficient credit for
every coordinate whose final change took place earlier. -/
theorem at_negative {x t : Fin n → ℕ} {i : Fin n} {p : Fin n → ℚ}
    (hb : ∀ j, x j ≤ B + 1) (ht : ∀ j, t j ≤ horizon n B)
    (a : ∀ j, adjustedCost false (reverseCost B x t) p i ≤
        adjustedCost false (reverseCost B x t) p j) (j : Fin n) :
    lastDiff x t i j ≤ estimate B i p j := by
  have u := a j
  simp only [adjustedCost, Bool.false_eq_true, ↓reduceIte, reverseCost,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hb i),Nat.cast_sub (hb j)] at u
  have pos : 0 < (scale n B : ℚ) := by exact_mod_cast scale_pos n B
  suffices v : ⌊(p j - p i) / (scale n B : ℚ)⌋ < 1 - lastDiff x t i j by
    unfold estimate
    omega
  rw [Int.floor_lt, div_lt_iff₀ pos]
  unfold lastDiff diff
  split
  · rename_i l
    have v : (t j : ℚ) < t i := by exact_mod_cast l
    push_cast
    linarith
  · have v : (t j : ℚ) < scale n B := by exact_mod_cast Nat.lt_succ_of_le (ht j)
    have w : (0 : ℚ) ≤ t i := Nat.cast_nonneg _
    push_cast
    linarith

theorem negative (d : Downward P) (h : ¬ Feasible P B) :
    ∃ c, Explains P B false c := by
  obtain ⟨x,t,hb,ht,f⟩ := last_certificate h d
  refine ⟨reverseCost B x t,reverse_bound ht,?_⟩
  intro i p a
  exact ⟨fun ok => (f i (checked_down d i _ _ (at_negative hb ht a) ok)).elim,
         fun e => by contradiction⟩

open Classical in
theorem explains (d : Downward P) (B : ℕ) :
    ∃ c, Explains P B (decide (Feasible P B)) c := by
  by_cases h : Feasible P B
  · rw [decide_eq_true h]; exact positive d h
  · rw [decide_eq_false h]; exact negative d h

end ChipFiring.Potential
