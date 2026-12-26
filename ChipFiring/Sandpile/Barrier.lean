import ChipFiring.Sandpile.Ground

/-!
# The sink condition is itself an integer potential problem

The right side -1 tests whether every non-root vertex has a predecessor
of lower rank. Conversely, gap sizes decreasing geometrically along a
ranking give a strict feasible script, even with arbitrary initial debts.
-/

namespace ChipFiring.Ledger
variable (G : Ledger) (q : G.Vertex)

def mass (D : G.State) := ∑ i, (G.incoming i + (D i).natAbs + 1)

theorem mass_bound (D : G.State) (i : G.Vertex) :
    G.incoming i + (D i).natAbs + 1 ≤ G.mass D :=
  Finset.single_le_sum (f := fun j => G.incoming j + (D j).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem mass_pos (D : G.State) : 0 < G.mass D :=
  lt_of_lt_of_le (Nat.succ_pos _) (G.mass_bound D ⟨0,G.pos⟩)

private theorem large_gap (D : G.State) (r : G.Script) (R : ℕ)
    (hr : ∀ i, r i ≤ R) {i j : G.Vertex} (low : r j < r i) :
    G.mass D * G.mass D ^ (R-r i) ≤ G.mass D ^ (R-r j) := by
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (G.mass_pos D) (by have := hr i; omega)

theorem barrier (root : G.Rooted q) (D : G.State) :
    (G.grounded q D).problem.feasible := by
  obtain ⟨r,e⟩ := root
  obtain ⟨a,_,hi⟩ := Finset.exists_max_image Finset.univ r ⟨q,Finset.mem_univ _⟩
  let H := G.mass D
  let p (i : G.Vertex) := H^(r a-r i)
  let x := fun i => H^(r a) - p i
  have hp : 0 < H := G.mass_pos D
  have cast (i) : (x i : ℤ) = (H^(r a) : ℕ) - (p i : ℤ) :=
    Nat.cast_sub (Nat.pow_le_pow_right hp (Nat.sub_le _ _))
  refine (G.solvable q D).mpr ⟨x,?_⟩
  intro i ne
  obtain ⟨j,b,c⟩ := e i ne
  have key : H*p i ≤ ∑ k, G.arc k i * p k := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => G.arc k i * p k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact (G.large_gap D r (r a) (fun k => hi k (Finset.mem_univ _)) c).trans
      (Nat.le_mul_of_pos_left _ b)
  have large : G.incoming i + (D i).natAbs + 1 ≤ H := G.mass_bound D i
  have lower := Nat.mul_le_mul_right (p i) large
  rw [Nat.add_mul,Nat.add_mul,one_mul] at lower
  have d := Nat.le_mul_of_pos_right (D i).natAbs (show 0 < p i from Nat.pow_pos hp)
  have eq : G.delta (G.ints x) i = (↑(∑ k, G.arc k i * p k) : ℤ) - ↑(G.incoming i * p i) := by
    simp only [delta,ints,cast,incoming,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul,
      ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [eq]
  omega

def rootCheck := G.grounded q (fun _ => -1)

theorem root_iff : (G.rootCheck q).problem.feasible ↔ G.Rooted q := by
  refine ⟨?_,fun h => G.barrier q h _⟩
  intro h
  obtain ⟨x,p⟩ := (G.solvable q _).mp h
  refine ⟨x,?_⟩
  intro i ne
  by_contra! no
  have t : G.delta (G.ints x) i ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro j _
    by_cases b : 0 < G.arc j i
    · have := no j b
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by unfold ints; omega)
    · simp [Nat.eq_zero_of_not_pos b]
  have : 0 ≤ -1 + G.delta (G.ints x) i := p i ne
  omega

inductive Walk : ℕ → G.Vertex → Prop
  | base : Walk 0 q
  | step {k i j} : Walk k i → 0 < G.arc i j → Walk (k+1) j

theorem rooted_iff : G.Rooted q ↔ ∀ i, G.Path q i := by
  classical
  refine ⟨G.rooted_path q,?_⟩
  intro h
  have can (i) : ∃ k, G.Walk q k i := by
    have p := h i
    induction p with
    | base => exact ⟨_,.base⟩
    | step _ a ih =>
      obtain ⟨k,b⟩ := ih
      exact ⟨_,.step b a⟩
  refine ⟨fun i => Nat.find (can i),?_⟩
  intro i ne
  have short : ∀ k, G.Walk q k i → ∃ j, 0 < G.arc j i ∧ Nat.find (can j) < k := by
    intro k a
    cases a with
    | base => contradiction
    | step w b => exact ⟨_,b,Nat.lt_succ_of_le (Nat.find_min' (can _) w)⟩
  exact short _ (Nat.find_spec (can i))

end ChipFiring.Ledger
