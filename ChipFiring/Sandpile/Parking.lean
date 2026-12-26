import ChipFiring.Sandpile.Offset

/-!
# Parking functions and reduced divisors

A root-reduced divisor is nonnegative off the root. Every nonempty
set avoiding the root must have a site with fewer chips than incoming
edges from its complement. For symmetric graphs this is precisely
the usual q-reduction test.
-/
namespace ChipFiring.Ledger
variable (G : Ledger) (q : G.Vertex)

def nonnegative (D : G.State) := ∀ i, i ≠ q → 0 ≤ D i

def outside (S : Finset G.Vertex) (i : G.Vertex) :=
  ∑ j, if j ∈ S then 0 else G.arc j i

def Reduced (D : G.State) :=
  G.nonnegative q D ∧ ∀ S : Finset G.Vertex, q ∉ S → S.Nonempty →
    ∃ i ∈ S, D i < (G.outside S i : ℤ)

def indicator (S : Finset G.Vertex) : G.State := fun i => if i ∈ S then 1 else 0

theorem delta_indicator (S : Finset G.Vertex) {i : G.Vertex} (hi : i ∈ S) :
    G.delta (G.indicator S) i = (G.outside S i : ℤ) := by
  rw [delta,outside,Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : j ∈ S <;> simp [indicator,hi,hj]

theorem delta_nonpos (S : Finset G.Vertex) {i : G.Vertex} (hi : i ∉ S) :
    G.delta (G.indicator S) i ≤ 0 := by
  apply Finset.sum_nonpos
  intro j _
  refine mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) ?_
  by_cases hj : j ∈ S <;> simp [indicator,hi,hj]

theorem can_fire {D : G.State} (nn : G.nonnegative q D) (S : Finset G.Vertex)
    (h : ∀ i ∈ S, (G.outside S i : ℤ) ≤ D i) (i : G.Vertex) (ne : i ≠ q) :
    G.delta (G.indicator S) i ≤ D i := by
  by_cases hi : i ∈ S
  · rw [delta_indicator _ _ hi]
    exact h i hi
  · exact (G.delta_nonpos _ hi).trans (nn i ne)

/-- A reduced divisor cannot pay the cost of any script that is
positive anywhere relative to the root, even allowing signed scripts. -/
theorem maximum_principle {D x : G.State} (h : G.Reduced q D)
    (ok : ∀ i, i ≠ q → G.delta x i ≤ D i) (j : G.Vertex) : x j ≤ x q := by
  classical
  by_contra! bad
  obtain ⟨a,_,hi⟩ := Finset.exists_max_image Finset.univ x ⟨j,Finset.mem_univ _⟩
  let S := Finset.univ.filter (fun i => x i = x a)
  have mem (i : G.Vertex) : i ∈ S ↔ x i = x a := by simp [S]
  have away : q ∉ S := by
    rw [mem]
    have := hi j (Finset.mem_univ _)
    omega
  obtain ⟨i,inside,low⟩ := h.2 S away ⟨a,(mem a).mpr rfl⟩
  have ne : i ≠ q := fun e => away (e ▸ inside)
  have bound : (G.outside S i : ℤ) ≤ G.delta x i := by
    rw [outside,Nat.cast_sum,delta]
    refine Finset.sum_le_sum ?_
    intro k _
    have e := (mem i).mp inside
    have hk := hi k (Finset.mem_univ _)
    split
    · simp only [Nat.cast_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (by omega)
    · rename_i out
      have := mt (mem k).mpr out
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  exact low.not_ge (bound.trans (ok i ne))

def Equivalent (C D : G.State) := ∃ x : G.State, ∀ i, D i = C i + G.delta x i

theorem unique_reduced {C D E : G.State} (a : G.Equivalent C D) (b : G.Equivalent C E)
    (d : G.Reduced q D) (e : G.Reduced q E) : D = E := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have small (i : G.Vertex) : x i - y i ≤ x q - y q := by
    apply G.maximum_principle q (x := fun j => x j - y j) d _ i
    intro j ne
    rw [delta_sub,hx]
    have := e.1 j ne
    rw [hy] at this
    omega
  have large (i : G.Vertex) : y i - x i ≤ y q - x q := by
    apply G.maximum_principle q (x := fun j => y j - x j) e _ i
    intro j ne
    rw [delta_sub,hy]
    have := d.1 j ne
    rw [hx] at this
    omega
  funext i
  have eq : G.delta x i = G.delta y i := by
    refine Finset.sum_congr rfl ?_
    intro j _
    have := small i
    have := large i
    have := small j
    have := large j
    rw [show x i - x j = y i - y j by omega]
  rw [hx,hy,eq]

noncomputable def script (D : G.State) : G.State :=
  G.ints (G.put q (G.liftSize D) (G.least q (G.shifted q D)))

noncomputable def reduce (D : G.State) : G.State :=
  fun i => D i + G.delta (G.script q D) i

theorem equivalent_reduce (D : G.State) : G.Equivalent D (G.reduce q D) :=
  ⟨_,fun _ => rfl⟩

theorem reduced (root : G.Rooted q) (D : G.State) : G.Reduced q (G.reduce q D) := by
  let x := G.least q (G.shifted q D)
  have f := G.barrier q root (G.shifted q D)
  obtain ⟨free,leastX⟩ := G.least_ok q f
  have base := (G.change_root q D x).mp free
  have big := G.strict_nonsink q root base (by simp [put])
  have nn : G.nonnegative q (G.reduce q D) := base
  refine ⟨nn,?_⟩
  intro S away pos
  by_contra! no
  let y : G.Script := fun i => if i ∈ S then x i - 1 else x i
  have eq : G.ints (G.put q (G.liftSize D) y) =
      fun i => G.script q D i - G.indicator S i := by
    funext i
    change ((G.put q (G.liftSize D) y i : ℕ) : ℤ) =
      ↑(G.put q (G.liftSize D) x i) - G.indicator S i
    have := big i
    by_cases hi : i ∈ S
    · have ne : i ≠ q := fun e => away (e ▸ hi)
      simp only [put,indicator,y,hi,ne,↓reduceIte] at *
      omega
    · simp [put,indicator,y,hi]
  have can : G.Free q (G.shifted q D) (G.ints y) := by
    apply (G.change_root q D y).mpr
    rw [eq]
    intro i ne
    have t := G.can_fire q nn S no i ne
    rw [delta_sub]
    unfold reduce at t
    omega
  obtain ⟨i,hi⟩ := pos
  have ne : i ≠ q := fun e => away (e ▸ hi)
  have h : x i ≤ y i := leastX _ can i
  have := big i
  simp only [put,ne,hi,y,↓reduceIte] at h this
  omega

theorem reduced_iff (root : G.Rooted q) (D E : G.State) :
    G.reduce q D = E ↔ G.Equivalent D E ∧ G.Reduced q E := by
  constructor
  · rintro rfl
    exact ⟨G.equivalent_reduce q D,G.reduced q root D⟩
  · rintro ⟨a,b⟩
    exact G.unique_reduced q (G.equivalent_reduce q D) a (G.reduced q root D) b

end ChipFiring.Ledger
