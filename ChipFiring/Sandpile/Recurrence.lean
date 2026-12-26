import ChipFiring.Sandpile.Topple

/-!
# Recurrent configurations

A stable configuration is recurrent when it can be reached from every
nonnegative configuration by adding chips and legally stabilizing.
The sink is ignored in the final comparison. The following duality is
proved directly for this definition, including both directions.
-/

namespace ChipFiring.Ledger
variable (G : Ledger) (q : G.Vertex)

def AwayEq (D E : G.State) := ∀ i, i ≠ q → D i = E i

def Recurrent (c : G.State) :=
  G.nonnegative q c ∧ G.Stable q c ∧
  ∀ b : G.State, G.nonnegative q b → ∃ (D f : G.State) (x : G.Script),
    D q = b q ∧ (∀ i, i ≠ q → b i ≤ D i) ∧ G.Topple q D f x ∧ G.AwayEq q f c

theorem stable_dual {c : G.State} : G.Stable q c ↔ G.nonnegative q (G.dual c) := by
  unfold Stable nonnegative dual
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  omega

theorem nonnegative_of_reduced (bal : G.Balanced) {c : G.State}
    (r : G.Reduced q (G.dual c)) : G.nonnegative q c := by
  intro i ne
  obtain ⟨j,hj,low⟩ := r.2 {i} (by simp [Ne.symm ne]) ⟨i,by simp⟩
  have eq := Finset.mem_singleton.mp hj
  subst j
  have out : G.outside {i} i ≤ G.degree i := by
    rw [bal i]
    apply Finset.sum_le_sum
    intro k _
    split <;> omega
  unfold dual at low
  omega

theorem recurrent_of_reduced (bal : G.Balanced) (root : G.Rooted q)
    {c : G.State} (r : G.Reduced q (G.dual c)) : G.Recurrent q c := by
  have stable := G.stable_dual q |>.mpr r.1
  refine ⟨G.nonnegative_of_reduced q bal r,stable,?_⟩
  intro b _
  let debt := fun i => c i - b i
  have feasible := G.barrier q root debt
  let y := G.least q debt
  have free : G.Free q debt (G.ints y) := (G.least_ok q feasible).1
  have yq : y q = 0 := G.at_root q feasible
  let D : G.State := fun i => if i = q then b i else c i + G.delta (G.ints y) i
  have eq (i) (ne : i ≠ q) : D i = c i + G.delta (G.ints y) i := ite_eq_right ne
  have money (i) (ne : i ≠ q) : b i ≤ D i := by
    have p := free i ne
    unfold debt at p
    rw [eq i ne]
    omega
  obtain ⟨run,final⟩ := G.stabilization q bal root D
  let x := G.counts q D
  have upper : G.Free q (G.dual D) (G.ints y) := by
    intro i ne
    rw [dual,eq i ne]
    have := stable i ne
    omega
  have xy : x = y := by
    have le := run.limited bal upper
    let z : G.State := fun i => G.ints y i - G.ints x i
    have ok (i) (ne : i ≠ q) : G.delta z i ≤ G.dual c i := by
      have a := final i ne
      rw [run.account bal,eq i ne] at a
      unfold z
      rw [delta_sub,dual]
      unfold x
      omega
    funext i
    refine le_antisymm (le i) ?_
    have b := G.maximum_principle q r ok i
    have xq : x q = 0 := run.root
    unfold z ints at b
    omega
  refine ⟨D,_,_,ite_eq_left rfl,money,run,?_⟩
  intro i ne
  rw [run.account bal,eq i ne,show G.counts q D = y from xy]
  omega

theorem reduced_of_recurrent (bal : G.Balanced)
    {c : G.State} (recurs : G.Recurrent q c) : G.Reduced q (G.dual c) := by
  have stable := recurs.2.1
  have nn := (G.stable_dual q).mp stable
  obtain ⟨D,f,x,_,big,run,eq⟩ :=
    recurs.2.2 (fun i => (G.degree i : ℤ)) (fun _ _ => Int.natCast_nonneg _)
  have val (i) (ne : i ≠ q) : c i = D i - G.delta (G.ints x) i :=
    (eq i ne).symm.trans (run.account bal i)
  have positive (i) (ne : i ≠ q) : 0 < x i := by
    by_contra! h
    have a : G.delta (G.ints x) i ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by unfold ints; omega)
    have b : (G.degree i : ℤ) ≤ D i := big i ne
    have := val i ne
    have := stable i ne
    omega
  refine ⟨nn,?_⟩
  intro S away pos
  by_contra! no
  let y : G.Script := fun i => if i ∈ S then x i - 1 else x i
  have sub : G.ints y = fun i => G.ints x i - G.indicator S i := by
    funext i
    by_cases hi : i ∈ S
    · have p := positive i (fun e => away (e ▸ hi))
      simp only [ints,y,indicator,hi,↓reduceIte]
      omega
    · simp [ints,y,indicator,hi]
  have upper : G.Free q (G.dual D) (G.ints y) := by
    intro i ne
    rw [sub,delta_sub,dual]
    have a := G.can_fire q nn S no i ne
    have := val i ne
    unfold dual at a
    omega
  obtain ⟨i,hi⟩ := pos
  have p := positive i (fun e => away (e ▸ hi))
  have le := run.limited bal upper i
  simp only [y,hi,↓reduceIte] at le
  omega

theorem recurrent_iff (bal : G.Balanced) (root : G.Rooted q) (c : G.State) :
    G.Recurrent q c ↔ G.Reduced q (G.dual c) :=
  ⟨G.reduced_of_recurrent q bal,G.recurrent_of_reduced q bal root⟩

end ChipFiring.Ledger
