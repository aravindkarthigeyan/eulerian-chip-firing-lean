import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Integer potentials with local downward tests

At index i the test sees xⱼ − xᵢ for every j. The tests can include
an arbitrary downward closed relation on these integer differences.
This file proves the alternative used by the algorithm. The long
sequence in the proof is existential and never simulated by the machine.
-/

namespace ChipFiring

abbrev Test (n : ℕ) := Fin n → (Fin n → ℤ) → Prop

namespace Potential

variable {n : ℕ} {P : Test n} {B : ℕ}

def Downward (P : Test n) : Prop :=
  ∀ i u v, (∀ j, u j ≤ v j) → P i v → P i u

def diff (x : Fin n → ℕ) (i j : Fin n) : ℤ := (x j : ℤ) - x i

def Fits (P : Test n) (x : Fin n → ℕ) : Prop := ∀ i, P i (diff x i)

def Feasible (P : Test n) (B : ℕ) : Prop :=
  ∃ x : Fin n → ℕ, (∀ i, x i ≤ B) ∧ Fits P x

/-- Supplement each test with the common range bound. -/
def checked (P : Test n) (B : ℕ) : Test n :=
  fun i z => P i z ∧ ∀ j, z j ≤ (B : ℤ)

theorem checked_down (h : Downward P) : Downward (checked P B) :=
  fun i u v e p => ⟨h i u v e p.1,fun j => (e j).trans (p.2 j)⟩

/-- A coordinate changed earlier than i may use its entire final count when
testing the configuration just before i last changed. -/
def lastDiff (x t : Fin n → ℕ) (i j : Fin n) : ℤ :=
  diff x i j + if t j < t i then 1 else 0

def bump (x : Fin n → ℕ) (i j : Fin n) := x j + if j = i then 1 else 0

theorem bump_total (x : Fin n → ℕ) (i : Fin n) :
    ∑ j, bump x i j = (∑ j, x j) + 1 := by
  simp [bump,Finset.sum_add_distrib]

private theorem can_increment (h : ¬ Feasible P B) (x : Fin n → ℕ)
    (hz : ∃ i, x i = 0) :
    ∃ i, x i ≤ B ∧ ¬ checked P B i (diff x i) := by
  by_cases a : ∀ j, x j ≤ B
  · have f : ¬ ∀ i, P i (diff x i) := fun p => h ⟨x,a,p⟩
    obtain ⟨i,k⟩ := not_forall.mp f
    exact ⟨i,a i,fun z => k z.1⟩
  · obtain ⟨j,hj⟩ := not_forall.mp a
    obtain ⟨i,hi⟩ := hz
    refine ⟨i,by omega,fun z => ?_⟩
    have k := z.2 j
    unfold diff at k
    omega

private theorem preserve {t x : Fin n → ℕ} {k : ℕ}
    (ht : ∀ j, t j ≤ k) (i : Fin n)
    (h : ∀ j, 0 < x j → ¬ P j (lastDiff x t j))
    (e : ¬ P i (diff x i)) (d : Downward P) :
    ∀ j, 0 < bump x i j →
      ¬ P j (lastDiff (bump x i) (fun a => if a = i then k+1 else t a) j) := by
  intro j hj
  by_cases eq : j = i
  · subst j
    refine fun p => e (d i _ _ ?_ p)
    intro a
    by_cases ha : a = i
    · subst a; simp [lastDiff,diff]
    · have := ht a
      simp only [lastDiff,diff,bump,ha,↓reduceIte]
      split <;> omega
  · have hj' : 0 < x j := by simpa [bump,eq] using hj
    refine fun p => h j hj' (d j _ _ ?_ p)
    intro a
    by_cases ha : a = i
    · subst a
      simp only [lastDiff,diff,bump,eq,↓reduceIte]
      split_ifs <;> omega
    · simp [lastDiff,diff,bump,ha,eq]

/-- After k increments either all coordinates have been touched, or the sum
is k. Halt the construction as soon as all have been touched. -/
private theorem witness_at (h : ¬ Feasible P B) (d : Downward P) (k : ℕ) :
    ∃ x t : Fin n → ℕ, (∀ i, x i ≤ B+1) ∧ (∀ i, t i ≤ k) ∧
      (∀ i, 0 < x i → ¬ checked P B i (lastDiff x t i)) ∧
      ((∀ i, 0 < x i) ∨ ∑ i, x i = k) := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0,fun _ => 0,by simp,by simp,by simp,Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨x,t,hb,ht,f,r⟩ := ih
    by_cases a : ∀ i, 0 < x i
    · exact ⟨x,t,hb,fun i => (ht i).trans (Nat.le_succ k),f,Or.inl a⟩
    have hz : ∃ i, x i = 0 := by
      obtain ⟨i,u⟩ := not_forall.mp a
      exact ⟨i, by omega⟩
    obtain ⟨i,hi,e⟩ := can_increment h x hz
    refine ⟨bump x i,fun j => if j = i then k+1 else t j,?_,?_,
      preserve ht i f e (checked_down d),Or.inr ?_⟩
    · intro j
      unfold bump
      have := hb j
      split <;> subst_vars <;> omega
    · intro j
      have := ht j
      dsimp only
      split <;> omega
    · rw [bump_total,r.resolve_left a]

def horizon (n B : ℕ) := n * (B + 1)

/-- Every failure has a simultaneous, bounded certificate, including when
the original relation is satisfiable only outside the prescribed box. -/
theorem last_certificate (h : ¬ Feasible P B) (d : Downward P) :
    ∃ x t : Fin n → ℕ, (∀ i, x i ≤ B+1) ∧ (∀ i, t i ≤ horizon n B) ∧
      ∀ i, ¬ checked P B i (lastDiff x t i) := by
  obtain ⟨x,t,hb,ht,f,r⟩ := witness_at h d (horizon n B)
  refine ⟨x,t,hb,ht,fun i => f i ?_⟩
  rcases r with r|r
  · exact r i
  · by_contra! he
    have lt : (∑ j, x j) < ∑ _j : Fin n, (B+1) :=
      Finset.sum_lt_sum (fun j _ => hb j) ⟨i,Finset.mem_univ i,by omega⟩
    rw [r] at lt
    simp [horizon] at lt

end Potential
end ChipFiring
