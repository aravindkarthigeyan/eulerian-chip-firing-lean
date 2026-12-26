import ChipFiring.Borrowing

/-! # Signed stabilization by exact duality -/
namespace ChipFiring.Ledger
open Potential
variable (G : Ledger)

abbrev opposite := { G with start := G.dual G.start }

inductive Fired : G.State → G.Script → Prop
  | start : Fired G.start (fun _ => 0)
  | step {c x i} : Fired c x → (G.degree i : ℤ) ≤ c i → Fired (G.fire c i) (bump x i)

def Quiet (c : G.State) := ∀ i, c i < (G.degree i : ℤ)
noncomputable def firedCount : G.Script := G.opposite.loans
noncomputable def quietState : G.State := G.dual G.opposite.assets

theorem dual_fire (c : G.State) (i : G.Vertex) :
    G.dual (G.fire c i) = G.opposite.borrow (G.dual c) i := by
  funext j
  change _ = G.borrow (G.dual c) i j
  simp only [dual,fire,borrow]
  omega

theorem dual_ready (c : G.State) (i : G.Vertex) :
    (G.degree i : ℤ) ≤ c i ↔ G.dual c i < 0 := by unfold dual; omega

theorem dual_quiet (c : G.State) :
    G.Quiet c ↔ ∀ i, 0 ≤ G.dual c i := by
  unfold Quiet dual
  apply forall_congr'
  intro i
  omega

theorem dual_loans {c : G.State} {x : G.Script} (r : G.Fired c x) :
    G.opposite.Borrow (G.dual c) x := by
  induction r with
  | start => exact .start
  | step _ legal ih => rw [dual_fire]; exact .step ih ((G.dual_ready _ _).mp legal)

theorem dual_run {c : G.opposite.State} {x : G.opposite.Script} (r : G.opposite.Borrow c x) :
    G.Fired (G.dual c) x := by
  induction r with
  | start =>
    change G.Fired (G.dual (G.dual G.start)) _
    rw [dual_dual]
    exact .start
  | @step c x i _ poor ih =>
    have eq := G.dual_fire (G.dual c) i
    rw [dual_dual] at eq
    rw [←eq,dual_dual]
    exact .step ih ((G.dual_ready _ _).mpr (by rw [dual_dual]; exact poor))

theorem fire_reach {c : G.State} : G.Reach c ↔ ∃ x, G.Fired c x := by
  constructor
  · intro r
    induction r with
    | start => exact ⟨_,.start⟩
    | step _ h ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.step t h⟩
  · rintro ⟨_,r⟩
    induction r with
    | start => exact .start
    | step _ h ih => exact .step ih h

theorem opposite_win (b : G.Balanced) : G.opposite.Winnable ↔ G.Halts := by
  constructor
  · intro h
    obtain ⟨r,s⟩ := G.opposite.legal_loans b h
    refine ⟨_,G.fire_reach.mpr ⟨_,G.dual_run r⟩,(G.dual_quiet _).mpr ?_⟩
    rwa [dual_dual]
  · rintro ⟨c,r,s⟩
    obtain ⟨_,p⟩ := G.fire_reach.mp r
    exact (G.dual_loans p).wins b ((G.dual_quiet _).mp s)

theorem fired_exact (b : G.Balanced) {c : G.State} {x : G.Script}
    (r : G.Fired c x) (s : G.Quiet c) :
    x = G.firedCount ∧ c = G.quietState := by
  obtain ⟨u,v⟩ := (G.dual_loans r).exact b ((G.dual_quiet _).mp s)
  exact ⟨u,by rw [quietState,←v,dual_dual]⟩

theorem signed_stabilization (b : G.Balanced) (h : G.Halts) :
    G.Fired G.quietState G.firedCount ∧ G.Quiet G.quietState := by
  obtain ⟨r,s⟩ := G.opposite.legal_loans b ((G.opposite_win b).mpr h)
  refine ⟨G.dual_run r,(G.dual_quiet _).mpr ?_⟩
  rwa [quietState,dual_dual]

/-- Infinite legal firing, with the literal signed threshold. -/
def Forever :=
  ∃ (c : ℕ → G.State) (v : ℕ → G.Vertex), c 0 = G.start ∧
    ∀ k, (G.degree (v k) : ℤ) ≤ c k (v k) ∧ c (k+1) = G.fire (c k) (v k)

theorem forever (h : ¬ G.Halts) : G.Forever := by
  obtain ⟨c,v,r,m⟩ := G.lift.endless_of_not (fun ok => h (G.halts_lift.mp ok))
  let y : ℕ → G.State := fun k i => (c k i : ℤ) - G.offset i
  have fit (k) : G.Represents (y k) (c k) := by intro i; simp [y]
  have unique (k) {b} (p : G.Represents b (c k)) : y k = b := by
    funext i
    have := p i
    unfold y
    omega
  refine ⟨y,v,unique _ (by rw [r]; exact G.initial),fun k =>
    ⟨(G.active (fit k) _).mp (m k).1,unique _ ?_⟩⟩
  rw [(m k).2]
  exact G.next (fit k) (m k).1

theorem halts_excludes_forever (b : G.Balanced) (h : G.Halts) : ¬ G.Forever := by
  rintro ⟨c,v,r,move⟩
  have run : ∀ k, ∃ x, G.Fired (c k) x ∧ ∑ i, x i = k := by
    intro k
    induction k with
    | zero => rw [r]; exact ⟨_,.start,by simp⟩
    | succ k ih =>
      obtain ⟨x,f,eq⟩ := ih
      rw [(move k).2]
      exact ⟨_,.step f (move k).1,(bump_total ..).trans (by rw [eq])⟩
  let N := ∑ i, G.firedCount i
  obtain ⟨x,s,e⟩ := run (N+1)
  have lim := (G.dual_loans s).limited b
    (G.opposite.least_loans b ((G.opposite_win b).mpr h)).1
  have le : (∑ i, x i) ≤ N := Finset.sum_le_sum fun i _ => lim i
  omega

end ChipFiring.Ledger
