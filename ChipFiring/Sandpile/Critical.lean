import ChipFiring.Sandpile.Recurrence

/-!
# Representatives and the identity of the sandpile group

We retain the root in the vector so that total degree is preserved.
The root entry is ignored in the physical sandpile. In particular the
degree-zero identity can have a negative root entry.
-/
namespace ChipFiring.Ledger
variable (G : Ledger) (q : G.Vertex)

theorem delta_neg (x : G.State) (i : G.Vertex) :
    G.delta (-x) i = -G.delta x i := by
  rw [delta,delta,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [←mul_neg]; exact .inl (by omega)

theorem root_maximum (h : G.Rooted q) {D E : G.State}
    (e : G.Equivalent D E) (nn : G.nonnegative q E) : E q ≤ G.reduce q D q := by
  obtain ⟨y,hy⟩ := e
  let z : G.State := fun j => G.script q D j - y j
  have eq (i) : G.delta z i = G.reduce q D i - E i := by
    unfold z
    rw [delta_sub,reduce,hy]
    omega
  have large := G.maximum_principle q (G.reduced q h D) (x := z)
    (fun i ne => by rw [eq]; have := nn i ne; omega)
  have a : 0 ≤ G.delta z q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (large i))
  rw [eq] at a
  omega

theorem effective_at_root (bal : G.Balanced) (h : G.Rooted q) :
    G.Winnable ↔ 0 ≤ G.reduce q G.start q := by
  constructor
  · rintro ⟨y,p⟩
    refine (p q).trans (G.root_maximum q h ?_ (fun i _ => p i))
    refine ⟨-y,fun i => ?_⟩
    rw [transfer_eq _ bal,delta_neg,sub_eq_add_neg]
  · intro ok
    refine ⟨-G.script q G.start,fun i => ?_⟩
    rw [transfer_eq _ bal,delta_neg,sub_neg_eq_add]
    by_cases ne : i = q
    · subst i; exact ok
    · exact (G.reduced q h G.start).1 i ne

noncomputable def represent (D : G.State) := G.dual (G.reduce q (G.dual D))

theorem represent_eq (D : G.State) (i : G.Vertex) :
    G.represent q D i = D i - G.delta (G.script q (G.dual D)) i := by
  simp only [represent,reduce,dual]
  omega

theorem recurrent_rep (bal : G.Balanced) (h : G.Rooted q) (D : G.State) :
    G.Recurrent q (G.represent q D) := by
  rw [recurrent_iff _ _ bal h,represent,dual_dual]
  exact G.reduced q h _

theorem rep_iff (bal : G.Balanced) (h : G.Rooted q) (D c : G.State) :
    G.represent q D = c ↔ G.Equivalent D c ∧ G.Recurrent q c := by
  constructor
  · rintro rfl
    refine ⟨⟨-G.script q (G.dual D),fun i => ?_⟩,G.recurrent_rep q bal h D⟩
    rw [represent_eq,delta_neg,sub_eq_add_neg]
  · rintro ⟨⟨y,hy⟩,r⟩
    have a : G.Equivalent (G.dual D) (G.dual c) := by
      refine ⟨-y,fun i => ?_⟩
      rw [delta_neg,dual,dual,hy]
      omega
    have u := (G.reduced_iff q h _ _).mpr ⟨a,(G.recurrent_iff q bal h _).mp r⟩
    rw [represent,u,dual_dual]

/-- If one can start with a recurrent configuration and add chips,
ordinary legal stabilization already produces the recurrent representative. -/
theorem settle_rep (bal : G.Balanced) (h : G.Rooted q)
    {D c : G.State} (r : G.Recurrent q c) (above : ∀ i, i ≠ q → c i ≤ D i) :
    G.settled q D = G.represent q D := by
  let z := G.script q (G.dual D)
  let y := fun i => (z i - z q).toNat
  have eq (i) : G.represent q D i = D i - G.delta z i := G.represent_eq q _ i
  have rr := G.recurrent_rep q bal h D
  have nn (i) (ne : i ≠ q) : G.delta (-z) i ≤ G.dual c i := by
    have small := rr.2.1 i ne
    rw [eq] at small
    have := above i ne
    rw [delta_neg,dual]
    omega
  have low := G.maximum_principle q ((G.recurrent_iff q bal h c).mp r) nn
  have yn : G.ints y = fun i => z i - z q := by
    funext i
    have e : -z i ≤ -z q := low i
    exact Int.toNat_of_nonneg (by omega)
  have fy : G.Free q (G.dual D) (G.ints y) := by
    intro i ne
    rw [yn,delta_shift,dual]
    have := rr.2.1 i ne
    rw [eq] at this
    omega
  obtain ⟨run,stable⟩ := G.stabilization q bal h D
  let x := G.counts q D
  have le := run.limited bal fy
  let a := fun j => G.ints y j - G.ints x j
  have ok (i) (ne : i ≠ q) : G.delta a i ≤ G.dual (G.represent q D) i := by
    unfold a
    rw [delta_sub,yn,delta_shift,dual,eq]
    have t := stable i ne
    rw [settled] at t
    unfold x
    omega
  have back := G.maximum_principle q ((G.recurrent_iff q bal h _).mp rr) ok
  have same : G.counts q D = y := by
    funext i
    apply le_antisymm (le i)
    have b := back i
    have xq : x q = 0 := run.root
    have yq : y q = 0 := by simp [y]
    unfold a ints at b
    change y i ≤ x i
    omega
  funext i
  rw [settled,same,yn,delta_shift,eq]

noncomputable def identity := G.represent q (fun _ => 0)

theorem identity_spec (bal : G.Balanced) (h : G.Rooted q) :
    G.Recurrent q (G.identity q) ∧
      ∀ c, G.Recurrent q c → G.settled q (fun i => c i + G.identity q i) = c := by
  have e := G.recurrent_rep q bal h (fun _ => 0)
  refine ⟨e,fun c r => ?_⟩
  rw [identity,G.settle_rep q bal h r (fun i ne => le_add_of_nonneg_right (e.1 i ne))]
  refine (G.rep_iff q bal h _ _).mpr ⟨⟨G.script q (G.dual (fun _ => 0)),?_⟩,r⟩
  intro i
  simp only [represent_eq]
  omega

end ChipFiring.Ledger
