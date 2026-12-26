import ChipFiring.SystemCode

/-! Least solutions for arbitrary downward tests. A single family of
pairwise bounds suffices to test any one coordinate. -/
namespace ChipFiring
open Potential Machine

namespace Potential
variable {n : ℕ} {P : Test n}

theorem min_fits (d : Downward P) {x y : Fin n → ℕ} (hx : Fits P x) (hy : Fits P y) :
    Fits P (fun j => min (x j) (y j)) := by
  intro i
  by_cases b : x i ≤ y i
  · refine d i _ _ ?_ (hx i)
    intro j
    dsimp only [diff]
    omega
  · refine d i _ _ ?_ (hy i)
    intro j
    dsimp only [diff]
    omega

theorem least (d : Downward P) (h : ∃ x, Fits P x) :
    ∃ x, Fits P x ∧ ∀ y, Fits P y → ∀ i, x i ≤ y i := by
  classical
  have q : ∃ k : ℕ, ∃ x, Fits P x ∧ ∑ i, x i = k := by
    obtain ⟨x,p⟩ := h
    exact ⟨_,x,p,rfl⟩
  obtain ⟨x,hx,b⟩ := Nat.find_spec q
  refine ⟨x,hx,?_⟩
  intro y hy i
  have t : Nat.find q ≤ ∑ j, min (x j) (y j) :=
    Nat.find_min' q ⟨_,min_fits d hx hy,rfl⟩
  by_contra! z
  rw [←b] at t
  exact (not_lt_of_ge t) (Finset.sum_lt_sum (fun j _ => min_le_left (x j) (y j))
    ⟨i,Finset.mem_univ _,by omega⟩)

end Potential

namespace Machine.Problem
variable (q : Problem)

theorem least_exists (h : q.feasible) :
    ∃ x, Fits q.test x ∧ ∀ y, Fits q.test y → ∀ i, x i ≤ y i := by
  obtain ⟨y,_,s⟩ := h
  exact Potential.least q.down ⟨y,s⟩

open Classical in
noncomputable def solution : Fin q.n → ℕ :=
  if h : q.feasible then Classical.choose (q.least_exists h) else fun _ => 0

theorem solution_ok (h : q.feasible) : Fits q.test q.solution ∧
    ∀ y, Fits q.test y → ∀ i, q.solution i ≤ y i := by
  rw [solution,dite_eq_left h]
  exact Classical.choose_spec (q.least_exists h)

theorem solution_le (i : Fin q.n) : q.solution i ≤ q.B := by
  by_cases h : q.feasible
  · have s := (q.solution_ok h).2
    obtain ⟨y,b,f⟩ := h
    exact (s y f i).trans (b i)
  · rw [solution,dite_eq_right h]
    exact Nat.zero_le _

def probe (i : Fin q.n) (k : ℕ) : Problem where
  n := q.n
  pos := q.pos
  B := q.B
  test j z := q.test j z ∧ z i ≤ (k : ℤ)
  down := fun j u v e h => ⟨q.down j u v e h.1,(e i).trans h.2⟩

theorem solution_test (i : Fin q.n) (k : ℕ) :
    q.solution i ≤ k ↔ ¬ q.feasible ∨ (q.probe i k).feasible := by
  constructor
  · intro t
    by_cases h : q.feasible
    · refine Or.inr ⟨q.solution,q.solution_le,fun j => ⟨(q.solution_ok h).1 j,?_⟩⟩
      unfold diff
      omega
    · exact Or.inl h
  · rintro (no|⟨x,_,p⟩)
    · rw [solution,dite_eq_right no]
      exact Nat.zero_le _
    · by_cases h : q.feasible
      · obtain ⟨a,_,low⟩ := Finset.exists_min_image Finset.univ x
          ⟨⟨0,q.pos⟩,Finset.mem_univ _⟩
        let y : Fin q.n → ℕ := fun j => x j - x a
        have f : Fits q.test y := by
          intro j
          have eq : diff y j = diff x j := by
            funext l
            have a1 := low l (Finset.mem_univ _)
            have a2 := low j (Finset.mem_univ _)
            unfold diff y
            omega
          rw [eq]
          exact (p j).1
        refine ((q.solution_ok h).2 y f i).trans ?_
        have t : diff x a i ≤ (k : ℤ) := (p a).2
        unfold diff at t
        unfold y
        omega
      · rw [solution,dite_eq_right h]
        exact Nat.zero_le _

end Machine.Problem
end ChipFiring
