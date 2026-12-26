import ChipFiring.Height
import ChipFiring.Machine.Potentials

/-! Systems of local integer inequalities. For each center and clause
one may select any one of its alternative rows. All multiplicities and
right sides are binary. -/

namespace ChipFiring
open Potential Machine
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open OAI.Optimization.LinearProgramming.OracleSpec

structure System where
  n : ℕ
  m : ℕ
  k : ℕ
  hn : 0 < n
  hm : 0 < m
  hk : 0 < k
  row : Fin n → Fin m → Fin k → Row n

namespace System
variable (s : System)

def test : Test s.n := fun i z => ∀ a, ∃ b, (s.row i a b).holds z

def height := (∑ i, ∑ a, ∑ b, (s.row i a b).height) + 1

theorem controls : Controlled s.height s.test := by
  intro i u v preserve h a
  obtain ⟨b,hb⟩ := h a
  refine ⟨b,preserve _ ?_ hb⟩
  have t {l : ℕ} (f : Fin l → ℕ) (j : Fin l) : f j ≤ ∑ x, f x :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (t (fun j => (s.row i a j).height) b).trans
    ((t (fun u => ∑ j, (s.row i u j).height) a).trans
      ((t (fun v => ∑ u, ∑ j, (s.row v u j).height) i).trans (Nat.le_succ _)))

def problem : Problem :=
  ⟨s.n,s.hn,limit s.n s.height,s.test,s.controls.down⟩

def Satisfied (x : Fin s.n → ℤ) : Prop :=
  ∀ i a, ∃ b, (∑ j, ((s.row i a b).weight j : ℤ) * (x j - x i)) ≤ (s.row i a b).rhs

def Satisfiable := ∃ x, s.Satisfied x

theorem feasible_nat : s.problem.feasible ↔ ∃ x, Fits s.test x :=
  bounded_iff s.controls (Nat.succ_pos _)

theorem feasible_iff : s.problem.feasible ↔ s.Satisfiable := by
  rw [feasible_nat]
  constructor
  · rintro ⟨x,p⟩
    exact ⟨fun i => x i,p⟩
  · rintro ⟨x,p⟩
    obtain ⟨j,_,low⟩ := Finset.exists_min_image Finset.univ x
      ⟨⟨0,s.hn⟩,Finset.mem_univ _⟩
    let y := fun i => (x i - x j).toNat
    have cast (i : Fin s.n) : (y i : ℤ) = x i - x j :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (low i (Finset.mem_univ _)))
    refine ⟨y,fun i a => ?_⟩
    obtain ⟨b,hb⟩ := p i a
    refine ⟨b,?_⟩
    have eq : diff y i = fun k => x k - x i := by
      funext k
      unfold diff
      rw [cast,cast]
      omega
    rw [eq]
    exact hb

/-- The common single-row case. -/
def plain {n : ℕ} (hn : 0 < n) (f : Fin n → Row n) : System where
  n := n
  m := 1
  k := 1
  hn := hn
  hm := by decide
  hk := by decide
  row i _ _ := f i

theorem plain_iff {n : ℕ} (hn : 0 < n) (f : Fin n → Row n) :
    (plain hn f).problem.feasible ↔ ∃ x : Fin n → ℕ, ∀ i, (f i).holds (diff x i) := by
  rw [feasible_nat]
  exact ⟨fun ⟨x,h⟩ => ⟨x,fun i => (h i (0 : Fin 1)).choose_spec⟩,
    fun ⟨x,h⟩ => ⟨x,fun i _ => ⟨(0 : Fin 1),h i⟩⟩⟩

end System

namespace Machine
variable {X Y : Type} {e : X → Tape} {d : Y → Tape} {n : X → ℕ}
  {f : ∀ x, Row (n x)} {S : X → System}

structure RowP (e : X → Tape) {n : X → ℕ} (f : ∀ x, Row (n x)) : Prop where
  rhs : Signed e (fun x => (f x).rhs)
  weight : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
    Poly a e j → Bin a (fun z => (i z).val) → Bin a (fun z => (f (j z)).weight (i z))

theorem RowP.comp (g : RowP e f) {j : Y → X} (h : Poly d e j) :
    RowP d (fun y => f (j y)) :=
  ⟨g.rhs.comp h,fun l i a b => g.weight (fun z => j (l z)) i (h.comp a) b⟩

theorem RowP.height (g : RowP e f) (size : Unary e n) (pos : ∀ x, 0 < n x) :
    Bin e (fun x => (f x).height) :=
  ((size.sumFin pos (f := fun x => (f x).weight) g.weight).add g.rhs.abs).add (num e 2)

theorem RowP.check (g : RowP e f) (size : Unary e n) (pos : ∀ x, 0 < n x)
    {z : ∀ x, Fin (n x) → ℤ} (h : VectorP e z) :
    Decides e (fun x => (f x).holds (z x)) :=
  (size.sumZ pos (f := fun x i => ((f x).weight i : ℤ) * z x i)
    (fun j i p u => (g.weight j i p u).int.times (h j i p u))).zle g.rhs

structure SystemP (e : X → Tape) (S : X → System) : Prop where
  n : Unary e (fun x => (S x).n)
  m : Unary e (fun x => (S x).m)
  k : Unary e (fun x => (S x).k)
  row : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (S (j z)).n)
    (u : ∀ z, Fin (S (j z)).m) (v : ∀ z, Fin (S (j z)).k),
    Poly a e j → Bin a (fun z => (i z).val) → Bin a (fun z => (u z).val) →
    Bin a (fun z => (v z).val) → RowP a (fun z => (S (j z)).row (i z) (u z) (v z))

theorem plainP (size : Unary e n) (pos : ∀ x, 0 < n x)
    {f : ∀ x, Fin (n x) → Row (n x)}
    (g : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly a e j → Bin a (fun z => (i z).val) → RowP a (fun z => f (j z) (i z))) :
    SystemP e (fun x => System.plain (pos x) (f x)) :=
  ⟨size,tally e 1,tally e 1,fun j i _ _ p b _ _ => g j i p b⟩

namespace SystemP
variable (g : SystemP e S)
include g

theorem comp {j : Y → X} (h : Poly d e j) : SystemP d (fun y => S (j y)) :=
  ⟨g.n.comp h,g.m.comp h,g.k.comp h,
    fun l i u v a b c t => g.row (fun z => j (l z)) i u v (h.comp a) b c t⟩

theorem height : Bin e (fun x => (S x).height) := by
  refine Poly.add ?_ (num e 1)
  refine g.n.sumFin (fun x => (S x).hn)
    (f := fun x i => ∑ u, ∑ v, ((S x).row i u v).height) ?_
  intro Y a l i p b
  refine (g.m.comp p).sumFin (fun y => (S (l y)).hm)
    (f := fun y u => ∑ v, ((S (l y)).row (i y) u v).height) ?_
  intro Z f j u r c
  refine (g.k.comp (p.comp r)).sumFin (fun z => (S (l (j z))).hk)
    (f := fun z v => ((S (l (j z))).row (i (j z)) (u z) v).height) ?_
  intro W d k v t q
  have h := (p.comp r).comp t
  exact (g.row _ _ _ v h ((b.comp r).comp t) (c.comp t) q).height (g.n.comp h)
    (fun _ => (S _).hn)

theorem access : Access e (fun x => (S x).problem) := by
  refine ⟨g.n,(g.height.encoded.len.umul g.n).twoPow,?_⟩
  intro Y d j i z a b h
  refine (g.m.comp a).allFin (fun y => (S (j y)).hm)
    (A := fun y u => ∃ v, ((S (j y)).row (i y) u v).holds (z y)) ?_
  intro Z f l u p c
  refine (g.k.comp (a.comp p)).someFin (fun y => (S (j (l y))).hk)
    (A := fun y v => ((S (j (l y))).row (i (l y)) (u y) v).holds (z (l y))) ?_
  intro W r k v t q
  have w := (a.comp p).comp t
  exact (g.row _ _ _ v w ((b.comp p).comp t) (c.comp t) q).check (g.n.comp w)
    (fun _ => (S _).hn) (h.comp (p.comp t))

end SystemP
end Machine
end ChipFiring
