import ChipFiring.Potential
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Small integer solutions by closing gaps

A row compares a weighted sum of differences xⱼ − xᵢ with a signed
integer. The weights are arbitrary nonnegative integers. A local test
may combine rows centered at the same coordinate by any monotone rule.
-/
namespace ChipFiring
open Potential

structure Row (n : ℕ) where
  weight : Fin n → ℕ
  rhs : ℤ

variable {n : ℕ}

namespace Row

def holds (a : Row n) (z : Fin n → ℤ) : Prop :=
  ∑ j, (a.weight j : ℤ) * z j ≤ a.rhs

def height (a : Row n) : ℕ := (∑ j, a.weight j) + a.rhs.natAbs + 2

theorem down (a : Row n) {u v : Fin n → ℤ} (le : ∀ j, u j ≤ v j) (p : a.holds v) :
    a.holds u :=
  (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le j)
    (Int.natCast_nonneg (a.weight j)))).trans p

/-- A single coordinate far enough below the center supplies the slack
for every positive term in this row, even with a negative right side. -/
theorem slack {H r : ℕ} (a : Row n) (ha : a.height ≤ H) (hr : 0 < r)
    (z : Fin n → ℤ) (hi : ∀ j, z j ≤ r) (k : Fin n) (hk : 0 < a.weight k)
    (lo : z k + ↑(H*r) ≤ r) : a.holds z := by
  have big : (↑(H*r) : ℤ) ≤ ∑ j, (a.weight j : ℤ) * ((r : ℤ) - z j) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => (a.weight j : ℤ) * ((r : ℤ) - z j))
      (fun j _ => mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (hi j)))
      (Finset.mem_univ k))
    have h1 : (1 : ℤ) ≤ a.weight k := by exact_mod_cast hk
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hi k))
    rw [one_mul] at h2
    omega
  have d : (∑ j, (a.weight j : ℤ)) + (a.rhs.natAbs : ℤ) ≤ (H : ℤ) := by
    rw [←Nat.cast_sum]
    unfold height at ha
    omega
  have h1 := mul_le_mul_of_nonneg_right d (Int.natCast_nonneg r)
  have h2 := Nat.le_mul_of_pos_right a.rhs.natAbs hr
  have h3 : (a.rhs.natAbs : ℤ) ≤ (a.rhs.natAbs : ℤ) * r := by exact_mod_cast h2
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Nat.cast_mul] at big
  rw [add_mul] at h1
  unfold holds
  omega

end Row

namespace Potential

/-- If every previously satisfied row of height at most H remains true,
then each previously satisfied test remains true. -/
def Controlled (H : ℕ) (P : Test n) : Prop :=
  ∀ i v w, (∀ a : Row n, a.height ≤ H → a.holds v → a.holds w) → P i v → P i w

variable {H : ℕ} {P : Test n}

theorem Controlled.down (h : Controlled H P) : Downward P :=
  fun i u v le => h i v u (fun a _ => a.down le)

private def lower (x : Fin n → ℕ) (m r : ℕ) (i : Fin n) :=
  if m < x i + r then x i - 1 else x i

private theorem lower_le (x : Fin n → ℕ) (m r : ℕ) (i : Fin n) : lower x m r i ≤ x i := by
  unfold lower
  split <;> omega

private theorem keep {x : Fin n → ℕ} {m r : ℕ}
    (mx : ∀ j, x j ≤ m) (hr : 0 < r) (rm : r ≤ m)
    (gap : ∀ j, m < x j + H*r → m < x j + r)
    (h : Controlled H P) (f : Fits P x) :
    Fits P (lower x m r) := by
  intro i
  by_cases hi : m < x i + r
  · have fi : lower x m r i + 1 = x i := by rw [lower,ite_eq_left hi]; omega
    refine h i _ _ ?_ (f i)
    intro a ha ok
    by_cases t : ∃ k, 0 < a.weight k ∧ ¬ m < x k + r
    · obtain ⟨k,hk,out⟩ := t
      refine a.slack ha hr _ ?_ k hk ?_
      · intro j
        have := (lower_le x m r j).trans (mx j)
        unfold diff
        omega
      · have := mt (gap k) out
        have := lower_le x m r k
        unfold diff
        omega
    · have eq : ∀ j, (a.weight j : ℤ) * diff (lower x m r) i j =
          (a.weight j : ℤ) * diff x i j := by
        intro j
        by_cases hw : a.weight j = 0
        · simp [hw]
        have hj : m < x j + r := by
          by_contra no
          exact t ⟨j,Nat.pos_of_ne_zero hw,no⟩
        have fj : lower x m r j + 1 = x j := by rw [lower,ite_eq_left hj]; omega
        congr 1
        unfold diff
        omega
      unfold Row.holds at *
      simpa only [eq] using ok
  · apply h.down i _ (diff x i) _ (f i)
    intro j
    have := lower_le x m r j
    have fi : lower x m r i = x i := ite_eq_right hi
    unfold diff
    omega

/-- A minimum-sum nonnegative solution cannot have a large empty band
between two successive multiplicative distance scales from its maximum. -/
theorem range_bound (h : Controlled H P) (ph : 1 ≤ H)
    {x : Fin n → ℕ} (f : Fits P x)
    (least : ∀ y, Fits P y → ∑ j, x j ≤ ∑ j, y j) (i : Fin n) :
    x i < H^n := by
  obtain ⟨a,_,ma⟩ := Finset.exists_max_image Finset.univ x ⟨i,Finset.mem_univ i⟩
  have mx : ∀ j, x j ≤ x a := fun j => ma j (Finset.mem_univ _)
  by_contra! bad
  have high := bad.trans (mx i)
  let band (k : ℕ) := Finset.univ.filter (fun j => x a < x j + H^k)
  have mem (k : ℕ) (j : Fin n) : j ∈ band k ↔ x a < x j + H^k := by simp [band]
  have grow : ∀ k ≤ n, k < (band k).card := by
    intro k kn
    induction k with
    | zero =>
      exact Finset.card_pos.mpr ⟨a,(mem 0 a).mpr (by simp)⟩
    | succ k ih =>
      have sub : band k ⊂ band (k+1) := by
        constructor
        · intro j hj
          exact (mem _ _).mpr (((mem _ _).mp hj).trans_le
            (Nat.add_le_add_left (Nat.pow_le_pow_right ph (Nat.le_succ k)) _))
        · intro back
          have gap : ∀ j, x a < x j + H * H^k → x a < x j + H^k := by
            intro j hj
            rw [←pow_succ'] at hj
            exact (mem _ _).mp (back ((mem _ _).mpr hj))
          have rm := (Nat.pow_le_pow_right ph (show k ≤ n by omega)).trans high
          have hr := Nat.one_le_pow k H ph
          have fy := keep mx hr rm gap h f
          apply (not_lt_of_ge (least _ fy))
          apply Finset.sum_lt_sum (fun j _ => lower_le x (x a) (H^k) j)
          refine ⟨a,Finset.mem_univ _,?_⟩
          rw [lower,ite_eq_left (show x a < x a + H^k by omega)]
          omega
      exact lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card sub)
  have t := grow n le_rfl
  have l : (band n).card ≤ n := by simpa using Finset.card_le_univ (band n)
  omega

/-- The index of this power of two is a product of input dimensions
and binary lengths. No unary expansion of a coefficient is needed. -/
def limit (n H : ℕ) := 2^(H.bits.length*n)

theorem bounded_iff (h : Controlled H P) (ph : 1 ≤ H) :
    Feasible P (limit n H) ↔ ∃ x, Fits P x := by
  classical
  constructor
  · rintro ⟨x,_,f⟩
    exact ⟨x,f⟩
  · rintro ⟨y,fy⟩
    have q : ∃ k : ℕ, ∃ x, Fits P x ∧ ∑ j, x j = k := ⟨_,y,fy,rfl⟩
    obtain ⟨x,f,m⟩ := Nat.find_spec q
    have least : ∀ z, Fits P z → ∑ j, x j ≤ ∑ j, z j := by
      intro z p
      rw [m]
      exact Nat.find_min' q ⟨z,p,rfl⟩
    refine ⟨x,fun i => (range_bound h ph f least i).le.trans ?_,f⟩
    rw [limit,Nat.size_eq_bits_len,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self H).le _

end Potential
end ChipFiring
