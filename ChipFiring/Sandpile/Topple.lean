import ChipFiring.Sandpile.Parking

/-!
# A sandpile with a fixed sink

Topplings are actual legal single-site moves. We retain the chips
absorbed by q in the account at q. They can never fire again. The
proof also permits a signed initial balance at the sink.
-/

namespace ChipFiring.Ledger
open Potential
variable (G : Ledger) (q : G.Vertex)

inductive Topple (D : G.State) : G.State → G.Script → Prop
  | start : Topple D D (fun _ => 0)
  | step {c x i} : Topple D c x → i ≠ q → (G.degree i : ℤ) ≤ c i →
      Topple D (G.fire c i) (bump x i)

def Stable (c : G.State) := ∀ i, i ≠ q → c i < (G.degree i : ℤ)

def dual (D : G.State) : G.State := fun i => (G.degree i : ℤ) - 1 - D i

theorem dual_dual (D : G.State) : G.dual (G.dual D) = D := by
  funext i
  unfold dual
  omega

noncomputable def counts (D : G.State) : G.Script := G.least q (G.dual D)

noncomputable def settled (D : G.State) : G.State :=
  fun i => D i - G.delta (G.ints (G.counts q D)) i

variable {G q} {D c : G.State} {x : G.Script}

theorem Topple.root (r : G.Topple q D c x) : x q = 0 := by
  induction r with
  | start => rfl
  | step _ ne _ ih => simp [bump,Ne.symm ne,ih]

theorem Topple.positive (r : G.Topple q D c x) (h : G.nonnegative q D) :
    G.nonnegative q c := by
  induction r with
  | start => exact h
  | @step c x i _ ne legal ih =>
    intro j nj
    have := ih j nj
    unfold fire
    split <;> subst_vars <;> omega

theorem Topple.account (r : G.Topple q D c x) (bal : G.Balanced) :
    ∀ i, c i = D i - G.delta (G.ints x) i := by
  induction r with
  | start => simp [delta,ints]
  | @step c x i _ ne legal ih =>
    intro j
    have add : G.ints (bump x i) =
        fun k => G.ints x k + G.indicator {i} k := by
      funext k
      simp [ints,bump,indicator]
    have e : G.delta (G.indicator {i}) j =
        (if j = i then (G.degree i : ℤ) else 0) - G.arc i j := by
      rw [delta_eq,show G.incoming j = G.degree j from (bal j).symm]
      by_cases same : j = i <;> simp [same,indicator,mul_ite]
    rw [add,delta_add,e,fire,ih]
    omega

theorem Topple.limited (r : G.Topple q D c x) (bal : G.Balanced)
    {y : G.Script} (f : G.Free q (G.dual D) (G.ints y)) : ∀ i, x i ≤ y i := by
  induction r with
  | start => exact fun _ => Nat.zero_le _
  | @step c x a r ne legal ih =>
    intro i
    by_cases eq : i = a
    · subst i
      simp only [bump,↓reduceIte]
      by_contra! no
      have same : x a = y a := by have := ih a; omega
      have cmp : G.delta (G.ints y) a ≤ G.delta (G.ints x) a := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
        have := ih j
        unfold ints
        omega
      have ok := f a ne
      unfold dual at ok
      rw [r.account bal] at legal
      omega
    · simpa [bump,eq] using ih i

theorem Topple.stable_iff (r : G.Topple q D c x) (bal : G.Balanced) :
    G.Stable q c ↔ G.Free q (G.dual D) (G.ints x) := by
  unfold Stable Free
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [r.account bal,dual]
  omega

theorem Topple.exact (r : G.Topple q D c x) (bal : G.Balanced) (s : G.Stable q c) :
    x = G.counts q D ∧ c = G.settled q D := by
  have f := (r.stable_iff bal).mp s
  have h := (G.solvable q (G.dual D)).mpr ⟨x,f⟩
  obtain ⟨best,le⟩ := G.least_ok q h
  have eq : x = G.counts q D :=
    funext fun i => le_antisymm (r.limited bal best i) (le x f i)
  refine ⟨eq,?_⟩
  subst x
  exact funext (r.account bal)

variable (G q)

/-- Every legal prefix fits below the same vector of counts. -/
theorem bounded (bal : G.Balanced) (root : G.Rooted q) {D c x}
    (r : G.Topple q D c x) : ∀ i, x i ≤ G.counts q D i :=
  r.limited bal (G.least_ok q (G.barrier q root _)).1

/-- The least script is attained by a legal stabilization. -/
theorem stabilization (bal : G.Balanced) (root : G.Rooted q) (D : G.State) :
    G.Topple q D (G.settled q D) (G.counts q D) ∧ G.Stable q (G.settled q D) := by
  classical
  let N := ∑ i, G.counts q D i
  have e : ∃ b, ∃ c x, G.Topple q D c x ∧ N - (∑ i, x i) = b :=
    ⟨_,_,_,.start,rfl⟩
  obtain ⟨c,x,r,eq⟩ := Nat.find_spec e
  have stable : G.Stable q c := by
    intro i ne
    by_contra! legal
    have step := Topple.step r ne legal
    have lim : (∑ j, bump x i j) ≤ N :=
      Finset.sum_le_sum fun j _ => G.bounded q bal root step j
    have min := Nat.find_min' e ⟨_,_,step,rfl⟩
    rw [←eq] at min
    rw [bump_total] at min lim
    exact (show ∀ b a : ℕ, a+1 ≤ b → b-a ≤ b-(a+1) → False by omega) N (∑ j, x j) lim min
  obtain ⟨hx,hc⟩ := r.exact bal stable
  subst x c
  exact ⟨r,stable⟩

end ChipFiring.Ledger
