import ChipFiring.Machine.Recovery
import ChipFiring.Prices

/-! Polynomial-time bounded feasibility for every uniformly decidable
family of downward tests on integer coordinate differences. -/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming.OracleSpec
open Potential

structure Problem where
  n : ℕ
  pos : 0 < n
  B : ℕ
  test : Test n
  down : Downward test

namespace Problem

def feasible (q : Problem) := Feasible q.test q.B

def search (q : Problem) : Search where
  n := q.n
  R := radius q.n q.B
  hn := q.pos
  hr := radius_pos ..
  goal := q.feasible
  ask := Answer q.test q.B

theorem correct (q : Problem) : q.search.Correct := by
  classical
  obtain ⟨c,b,t⟩ := explains q.down q.B
  exact ⟨c,b,fun i p h => (t i p h).trans decide_eq_true_iff⟩

end Problem

variable {X Y : Type} {e : X → Tape} {r : Y → Tape} {Q : X → Problem} {n : X → ℕ}

def VectorP (e : X → Tape) {n : X → ℕ} (v : ∀ x, Fin (n x) → ℤ) :=
  ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
    Poly a e j → Bin a (fun z => (i z).val) → Signed a (fun z => v (j z) (i z))

theorem VectorP.comp {v : ∀ x, Fin (n x) → ℤ} (p : VectorP e v) {j : Y → X}
    (h : Poly r e j) : VectorP r (fun y => v (j y)) :=
  fun l i a b => p (fun z => j (l z)) i (h.comp a) b

structure Access (e : X → Tape) (Q : X → Problem) : Prop where
  size : Unary e (fun x => (Q x).n)
  bound : Bin e (fun x => (Q x).B)
  run : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (Q (j z)).n)
    (v : ∀ z, Fin (Q (j z)).n → ℤ),
    Poly a e j → Bin a (fun z => (i z).val) → VectorP a v →
    Decides a (fun z => (Q (j z)).test (i z) (v z))

namespace Access
variable (g : Access e Q)
include g

theorem comp {j : Y → X} (h : Poly r e j) : Access r (fun y => Q (j y)) :=
  ⟨g.size.comp h,g.bound.comp h,
    fun l i v a b u => g.run (fun z => j (l z)) i v (h.comp a) b u⟩

theorem factor : Bin e (fun x => scale (Q x).n (Q x).B) :=
  (g.size.bits.mul (g.bound.add (num e 1))).add (num e 1)

theorem eval (i : ∀ x, Fin (Q x).n) (p : ∀ x, Fin (Q x).n → ℚ)
    (u : Bin e (fun x => (i x).val)) (a : Prices e p) :
    VectorP e (fun x => estimate (Q x).B (i x) (p x)) := by
  intro Z d j k h b
  have lo := a j k h b
  have hi := a j (fun z => i (j z)) h (u.comp h)
  have div := ((lo.pair hi).thenDo ratSub).pair ((g.factor.comp h).thenDo natToRat)
  exact ((div.thenDo ratDiv).thenDo ratFloor).opp

theorem service : Service e (fun x => (Q x).search) := by
  refine ⟨g.size,g.factor.mul (g.bound.add (num e 2)),?_⟩
  intro Z d j i p h b a
  have v : VectorP d (fun z => estimate (Q (j z)).B (i z) (p z)) := (g.comp h).eval i p b a
  refine (g.run j i (fun z => estimate (Q (j z)).B (i z) (p z)) h b v).conj ?_
  refine (g.size.comp h).allFin (fun z => (Q (j z)).pos) ?_
  intro W f l k r t
  exact (v l k r t).zle (((g.bound.comp h).comp r).int)

end Access

theorem bounded_feasibility {G : Tape → Problem} (g : Access id G)
    (esr : ExtremalSignRecovery) : Decides id (fun w => (G w).feasible) :=
  g.service.solve (fun w => (G w).correct) esr

end ChipFiring.Machine
