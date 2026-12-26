import ChipFiring.Machine.Arithmetic
import SSGinP.Machine.MachineProc
import SSGinP.Machine.MachineProcD2Driver
import SSGinP.Bridge.Simulate

/-!
# From extremal sign recovery to an ordinary finite machine

The oracle interface here requires a polynomial procedure answering every
query. The proof closes the oracle program with that procedure, accounts
for the entire interaction and simulates the closed program. The price
recovery theorem itself is supplied only at the top level.
-/
namespace ChipFiring.Machine
open OAI.Optimization.LinearProgramming.OracleSpec
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
open SSG28Machine SSG28MachineBound SSG28MachineElim

abbrev Query := ℕ × List ℚ
abbrev Indexed := Tape × Query
abbrev inputCode := prodCode (id : Tape → Tape) eqCode

structure Search where
  n : ℕ
  R : ℕ
  hn : 0 < n
  hr : 0 < R
  goal : Prop
  ask : Fin n → (Fin n → ℚ) → Prop

namespace Search
variable (s : Search)

def anchor : Fin s.n := ⟨0,s.hn⟩
def start := priceInput s.R s.anchor

def request (q : Query) :=
  s.ask ⟨q.1 % s.n, Nat.mod_lt _ s.hn⟩ (fun j => q.2.getD j.val 0)

theorem request_good (i : Fin s.n) (p : Fin s.n → ℚ) :
    s.request (i.val,List.ofFn p) ↔ s.ask i p := by
  have v : (fun j : Fin s.n => (List.ofFn p).getD j.val 0) = p := by
    funext j
    simp [List.getD_eq_getElem?_getD,j.isLt]
  unfold request
  dsimp only
  rw [v]
  simp [Nat.mod_eq_of_lt i.isLt]

open Classical in
def Correct := ∃ c : Fin s.n → ℕ, (∀ i, c i ≤ s.R) ∧
  ∀ i p, (∀ j, adjustedCost (decide s.goal) c p i ≤
    adjustedCost (decide s.goal) c p j) → (s.ask i p ↔ s.goal)

private theorem code_inj : Function.Injective eqCode := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  obtain ⟨a,b⟩ := SSG28Reply.encodeNat_append_inj h
  exact Prod.ext a (flatMap_encodeRat_inj' _ _ b)

open Classical in
theorem finish (ok : s.Correct) {h : Transcript} {out : Word}
    (post : pricePost s.R s.anchor h out)
    (answers : ∀ e ∈ h, e.2 = [decide (s.request (Function.invFun eqCode e.1))]) :
    out = [decide s.goal] := by
  obtain ⟨c,b,v⟩ := ok
  apply post.2.2 (decide s.goal) Set.univ c trivial (fun i _ => b i)
  intro i p a m _ t
  have u := answers _ m
  change a = [decide (s.request (Function.invFun eqCode (eqCode (i.val,List.ofFn p))))] at u
  rw [u,Function.leftInverse_invFun code_inj _]
  have iff := (s.request_good i p).trans (v i p (fun j => t j trivial))
  simp only [iff]

end Search

variable {X Y : Type} {e : X → Tape} {f : Y → Tape} {S : X → Search}

abbrev Rational (e : X → Tape) := Poly e ratCode

/-- Uniform random access to a price vector. -/
def Prices (e : X → Tape) {n : X → ℕ} (v : ∀ x, Fin (n x) → ℚ) :=
  ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
    Poly a e j → Bin a (fun z => (i z).val) → Rational a (fun z => v (j z) (i z))

structure Service (e : X → Tape) (S : X → Search) : Prop where
  size : Unary e (fun x => (S x).n)
  cost : Bin e (fun x => (S x).R)
  localP : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (S (j z)).n)
    (p : ∀ z, Fin (S (j z)).n → ℚ),
    Poly a e j → Bin a (fun z => (i z).val) → Prices a p →
    Decides a (fun z => (S (j z)).ask (i z) (p z))

namespace Service

theorem comp (g : Service e S) {j : Y → X} (h : Poly f e j) :
    Service f (fun y => S (j y)) :=
  ⟨g.size.comp h,g.cost.comp h,
    fun l i p a b u => g.localP (fun z => j (l z)) i p (h.comp a) b u⟩

theorem driver (g : Service e S) : WordP e (fun x => (S x).start) :=
  ((g.size.bits.thenDo SSG28MachineProcD2.encP).cat
    (g.cost.thenDo SSG28MachineProcD2.encP)).cat (literal e (encodeNat 0))

private theorem get_price (l : List ℚ) (i : ℕ) :
    (l.drop i).headD 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => simp

variable {D : Tape → Search}

theorem reply (g : Service id D) :
    Decides inputCode (fun x : Indexed => (D x.1).request x.2) := by
  have w := Poly.fstP (id : Tape → Tape) eqCode
  have q := (Poly.sndP (id : Tape → Tape) eqCode).thenDo SSG28MachineProc.parseQueryP
  have i := (Poly.fstP Nat.bits (listCode ratCode)).comp q
  have l := (Poly.sndP Nat.bits (listCode ratCode)).comp q
  refine g.localP Prod.fst (fun x => ⟨x.2.1 % (D x.1).n,Nat.mod_lt _ (D x.1).hn⟩)
    (fun x j => x.2.2.getD j.val 0) w (i.mod (g.size.bits.comp w)) ?_
  intro Z a j k p b
  exact ((b.pair (l.comp p)).thenDo (listGet ratCode 0)).congr fun _ => get_price _ _

/-- Binary output length of the budget and unary number of goods are
polynomial because the corresponding writing procedures are polynomial. -/
theorem clock (g : Service id D) (c d : ℕ) :
    ∃ k : ℕ, ∀ w : Tape, c * ((D w).n + ((D w).R + 1).log2 + 1) ^ d ≤
      (w.length + 2) ^ k := by
  obtain ⟨p⟩ := g.size.uadd (g.cost.add (num id 1)).encoded.len
  obtain ⟨k,b⟩ := poly_le p.bound
  refine ⟨c + (max 1 k + 1) * d,?_⟩
  intro w
  have t := p.output_length_le w
  simp only [unaryCode,List.length_replicate,id_eq,Nat.size_eq_bits_len] at t
  have m := (Nat.log2_lt (n := (D w).R+1) (by omega)).mpr (Nat.lt_size_self ((D w).R+1))
  have a : (D w).n + ((D w).R+1).log2 + 1 ≤ (w.length+2)^(max 1 k + 1) := by
    refine le_trans ?_ (add_pow_le w.length 1 k)
    rw [pow_one]
    have := b w.length
    omega
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul (le_pow_self _ _) (Nat.pow_le_pow_left a d)

/-- One closed machine, with no oracle left, for the whole language. -/
theorem solve (g : Service id D) (ok : ∀ w, (D w).Correct) (esr : ExtremalSignRecovery) :
    Decides id (fun w => (D w).goal) := by
  classical
  obtain ⟨drv⟩ := g.driver
  obtain ⟨rep⟩ := g.reply.flag
  obtain ⟨p,c,d,run⟩ := esr
  obtain ⟨hcl,hel⟩ := eliminate p drv rep
  obtain ⟨e,k,bnd⟩ := elimBound_le drv rep
  obtain ⟨a,clock⟩ := g.clock c d
  let E := e + a
  let deg := 7 + 2 * E + (E + 5) * k
  let M := closedProg p drv rep
  let ans := fun w => decide (D w).goal
  suffices r : ∀ w : Tape, SSG28Closed.DecidesWithin M w ((w.length+2)^deg) (ans w) from
    ⟨ans,⟨SSGinP.Simulate.toProcedure M hcl deg ans r⟩,fun _ => decide_eq_true_iff⟩
  intro w
  let s := D w
  let R : Word → Bool := fun u => decide (s.request (Function.invFun eqCode u))
  have agrees : ∀ q, R (eqCode q) = decide (s.request q) := by
    intro q
    unfold R
    rw [Function.leftInverse_invFun Search.code_inj q]
  have hop := run s.n s.R s.hn s.hr s.anchor (fun _ u => R u)
  have r := computesWithin_mono le_rfl
    (Q := fun h out => pricePost s.R s.anchor h out ∧ ∀ e ∈ h, ∃ q, e.1 = eqCode q)
    (fun h out hp => ⟨hp, fun e m => by
      obtain ⟨i,v,t⟩ := hp.1 e m
      exact ⟨(i.val,List.ofFn v),t⟩⟩) hop
  have z := hel w R agrees _ _ r
  have limit := bnd E (Nat.le_add_right ..) w.length _
    ((clock w).trans (pow_mono (Nat.le_add_left a e)))
  refine computesWithin_mono limit ?_ z
  rintro _ _ ⟨_,h,post,m⟩
  exact s.finish (ok w) post m

end Service
end ChipFiring.Machine
