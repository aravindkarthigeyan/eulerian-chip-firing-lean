import ChipFiring.Dynamics
import ChipFiring.System

/-! The Laplacian reduction. Balance is used only to rewrite the outgoing
coefficient as the sum of the incoming multiplicities. -/
namespace ChipFiring.Pile
open Potential

variable (G : Pile)

def inequality (i : G.Vertex) : Row G.n where
  weight j := G.arc j i
  rhs := if G.degree i = 0 then 0 else (G.degree i : ℤ) - G.initial i - 1

def system := System.plain G.pos G.inequality

theorem laplacian (bal : G.Balanced) (i : G.Vertex) (x : G.Config) :
    (∑ j, (G.arc j i : ℤ) * diff x i j) =
      (G.arrivals x i : ℤ) - G.degree i * (x i : ℤ) := by
  rw [bal i]
  simp only [diff,arrivals,incoming,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,
    Nat.cast_sum,Nat.cast_mul]

theorem row_spec (bal : G.Balanced) (i : G.Vertex) (x : G.Config) :
    (G.inequality i).holds (diff x i) ↔
    (0 < G.degree i → G.initial i + G.arrivals x i < G.degree i * (x i + 1)) := by
  unfold Row.holds inequality
  dsimp only
  rw [laplacian G bal,Nat.mul_succ]
  by_cases d : G.degree i = 0
  · have a : G.arrivals x i = 0 := by
      have z : G.incoming i = 0 := (bal i).symm.trans d
      unfold arrivals
      exact Finset.sum_eq_zero fun j _ => by
        have t : G.arc j i ≤ G.incoming i := Finset.single_le_sum
          (f := fun k => G.arc k i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [show G.arc j i = 0 by omega,zero_mul]
    simp [d,a]
  · rw [ite_eq_right d,← Nat.cast_mul]
    omega

theorem reduction (bal : G.Balanced) : G.system.problem.feasible ↔ G.Halts := by
  rw [system,System.plain_iff,halts_iff_stops]
  exact exists_congr fun x => forall_congr' fun i => G.row_spec bal i x

/-- The general height argument also bounds the *actual* length of
every legal play on a terminating balanced instance. -/
theorem run_bound (bal : G.Balanced) (h : G.Halts) (k : ℕ) (c : G.Config)
    (r : G.Run k c) : k ≤ G.n * limit G.n G.system.height := by
  obtain ⟨x,hb,hx⟩ := (G.reduction bal).mpr h
  have s : G.Stops x := fun i => (G.row_spec bal i x).mp (hx i (0 : Fin 1)).choose_spec
  have e := (G.stops_bounded s k c r).trans (Finset.sum_le_sum (fun i _ => hb i))
  simpa [System.problem,system,System.plain] using e

end ChipFiring.Pile
