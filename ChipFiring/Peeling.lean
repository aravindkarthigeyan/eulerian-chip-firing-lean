import ChipFiring.Certifying

/-!
# A small independent test for minimality

From a putative solution subtract one on a nonempty set of positive
entries. An entry which fails its new local test cannot be part of
any smaller such set. At most n rounds rule out all improvements.
This check uses neither price recovery nor an iteration over the
magnitudes of the proposed solution.
-/
namespace ChipFiring.Potential
variable {n : ℕ} (P : Test n) (x : Fin n → ℕ)

def support := Finset.univ.filter fun i => 0 < x i
def decrease (S : Finset (Fin n)) (j : Fin n) := if j ∈ S then x j - 1 else x j

open Classical in
noncomputable def peel (S : Finset (Fin n)) :=
  S.filter fun i => P i (diff (decrease x S) i)

noncomputable def core := (peel P x)^[n] (support x)

theorem mem_peel (S : Finset (Fin n)) (i : Fin n) :
    i ∈ peel P x S ↔ i ∈ S ∧ P i (diff (decrease x S) i) := by
  classical
  simp [peel]

theorem peel_sub (S : Finset (Fin n)) : peel P x S ⊆ S :=
  fun i h => ((mem_peel P x S i).mp h).1

theorem peel_mono (d : Downward P) {S T : Finset (Fin n)} (h : S ⊆ T) :
    peel P x S ⊆ peel P x T := by
  intro i hi
  obtain ⟨u,t⟩ := (mem_peel P x S i).mp hi
  refine (mem_peel P x T i).mpr ⟨h u,d _ _ _ ?_ t⟩
  intro j
  by_cases q : j ∈ S
  · simp [diff,decrease,q,h q,u,h u]
  · simp only [diff,decrease,q,u,h u,↓reduceIte]
    split <;> omega

theorem peel_fixed : peel P x (core P x) = core P x := by
  let f k := (peel P x)^[k] (support x)
  have step (k) : f (k+1) = peel P x (f k) := Function.iterate_succ_apply' ..
  have sub (k) : f (k+1) ⊆ f k := by rw [step]; exact peel_sub P x _
  change peel P x (f n) = f n
  rw [←step]
  by_contra bad
  have strict : ∀ k ≤ n, f (k+1) ⊂ f k := by
    intro k le
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub k,fun eq => bad ?_⟩
    have later (r : ℕ) (t : k ≤ r) : f (r+1) = f r := by
      induction r, t using Nat.le_induction with
      | base => exact eq
      | succ l _ ih => rw [step (l+1),ih,←step]; exact ih
    exact later n le
  have size : ∀ k ≤ n+1, (f k).card + k ≤ n := by
    intro k h
    induction k with
    | zero => simpa using Finset.card_le_univ (f 0)
    | succ k ih =>
      have t := Finset.card_lt_card (strict k (by omega))
      have := ih (by omega)
      omega
  have := size (n+1) le_rfl
  omega

theorem peel_below : core P x ⊆ support x := by
  have h (k) : (peel P x)^[k] (support x) ⊆ support x := by
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (peel_sub P x _).trans ih
  exact h n

theorem core_empty (d : Downward P) (fit : Fits P x)
    (least : ∀ y, Fits P y → ∀ i, x i ≤ y i) : core P x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have good : Fits P (decrease x (core P x)) := by
    intro j
    by_cases u : j ∈ core P x
    · exact ((mem_peel P x _ j).mp ((peel_fixed P x).symm ▸ u : j ∈ peel P x (core P x))).2
    refine d j _ _ ?_ (fit j)
    intro k
    simp only [diff,decrease,u,↓reduceIte]
    split <;> omega
  have b := least _ good i
  have pos : 0 < x i := (Finset.mem_filter.mp (peel_below P x hi)).2
  rw [decrease,ite_eq_left hi] at b
  omega

theorem core_least (d : Downward P) (empty : core P x = ∅)
    (y : Fin n → ℕ) (h : Fits P y) : ∀ i, x i ≤ y i := by
  intro a
  by_contra! no
  let g (j : Fin n) := (x j : ℤ) - y j
  obtain ⟨b,_,maximal⟩ := Finset.exists_max_image Finset.univ g ⟨a,Finset.mem_univ _⟩
  let S := Finset.univ.filter fun j => g j = g b
  have pos : 0 < g b := lt_of_lt_of_le (by unfold g; omega) (maximal a (Finset.mem_univ _))
  have mem (i) : i ∈ S ↔ g i = g b := by simp [S]
  have yes : S ⊆ support x := by
    intro i u
    have := (mem i).mp u
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold g at *
    omega
  have keep : S ⊆ peel P x S := by
    intro i u
    refine (mem_peel P x _ i).mpr ⟨u,d i _ _ ?_ (h i)⟩
    intro j
    have hi := (mem i).mp u
    have hj := maximal j (Finset.mem_univ _)
    simp only [diff,decrease,u,↓reduceIte]
    split
    · rename_i z
      have := (mem j).mp z
      unfold g at *
      omega
    · rename_i z
      have := mt (mem j).mpr z
      unfold g at *
      omega
  have persist (k) : S ⊆ (peel P x)^[k] (support x) := by
    induction k with
    | zero => exact yes
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact keep.trans (peel_mono P x d ih)
  have inside : b ∈ core P x := persist n ((mem _).mpr rfl)
  simp [empty] at inside

end ChipFiring.Potential

namespace ChipFiring.Pile
open Potential

theorem check_odometer (G : Pile) (b : G.Balanced) (x : G.Config) :
    Fits G.system.test x ∧ core G.system.test x = ∅ ↔
      ∃ k c, G.Counted k c x ∧ G.Stable c := by
  constructor
  · rintro ⟨f,u⟩
    have h := G.positive_verifier b x f
    have sol := G.system.problem.solution_ok ((G.reduction b).mpr h)
    have y := core_least _ _ G.system.controls.down u _ sol.1
    have eq : x = G.odometer := funext fun i => le_antisymm (y i) (sol.2 x f i)
    rw [eq]
    exact ⟨_,_,G.exact_stabilization b h⟩
  · rintro ⟨k,c,r,s⟩
    have h : G.Halts := ⟨k,c,(G.counted_spec r).1,s⟩
    rw [(G.counted_eq b r s).1]
    have sol := G.system.problem.solution_ok ((G.reduction b).mpr h)
    exact ⟨sol.1,core_empty _ _ G.system.controls.down sol.1 sol.2⟩

end ChipFiring.Pile
