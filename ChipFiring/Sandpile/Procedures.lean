import ChipFiring.Sandpile.Critical

/-! Bit procedures for the sink, the large offset and the normal forms. -/

namespace ChipFiring.Machine
open OAI.Optimization.LinearProgramming.OracleSpec

variable {X Y : Type} {e : X → Tape} {d : Y → Tape}
  {G : X → Ledger} {q : ∀ x, (G x).Vertex} {D : ∀ x, (G x).State}

theorem LedgerP.comp (p : LedgerP e G) {l : Y → X} (a : Poly d e l) :
    LedgerP d (fun y => G (l y)) :=
  ⟨p.size.comp a,fun j i b u => p.chips (fun z => l (j z)) i (a.comp b) u,
    fun j i k b u v => p.arc (fun z => l (j z)) i k (a.comp b) u v⟩

structure SinkP (e : X → Tape) (G : X → Ledger) (q : ∀ x, (G x).Vertex) : Prop where
  graph : LedgerP e G
  root : Bin e (fun x => (q x).val)

namespace SinkP
variable (p : SinkP e G q)
include p

theorem comp {l : Y → X} (a : Poly d e l) : SinkP d (fun y => G (l y)) (fun y => q (l y)) :=
  ⟨p.graph.comp a,p.root.comp a⟩

theorem degree (i : ∀ x, (G x).Vertex) (b : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (G x).degree (i x)) :=
  p.graph.size.sumFin (fun x => (G x).pos) (f := fun x j => (G x).arc (i x) j)
    (fun j k a c => p.graph.arc j _ k a (b.comp a) c)

theorem incoming (i : ∀ x, (G x).Vertex) (b : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (G x).incoming (i x)) :=
  p.graph.size.sumFin (fun x => (G x).pos) (f := fun x j => (G x).arc j (i x))
    (fun j k a c => p.graph.arc j k _ a c (b.comp a))

theorem field (h : VectorP e D) : WordP e (fun x => Wire.table fun i => signedCode (D x i)) :=
  p.graph.size.dump (fun x => (G x).pos) (f := fun x i => signedCode (D x i))
    (fun l i a b => (h l i a b).writeZ)

theorem dual (h : VectorP e D) : VectorP e (fun x => (G x).dual (D x)) := by
  intro Z r l i a b
  exact (((p.comp a).degree i b).int.minus (Poly.fixed r 1)).minus (h l i a b)

theorem delta (h : VectorP e D) : VectorP e (fun x => (G x).delta (D x)) := by
  intro Z r l i a b
  refine (p.graph.size.comp a).sumZ (fun z => (G (l z)).pos) (f := fun z j =>
    ((G (l z)).arc j (i z) : ℤ) * (D (l z) (i z) - D (l z) j)) ?_
  intro Y d k j u v
  exact (p.graph.arc _ j _ (a.comp u) v (b.comp u)).int.times
    (((h l i a b).comp u).minus (h _ j (a.comp u) v))

theorem grounded (h : VectorP e D) :
    SystemP e (fun x => (G x).grounded (q x) (D x)) := by
  refine plainP p.graph.size (fun x => (G x).pos)
    (f := fun x => (G x).constraintAt (q x) (D x)) ?_
  intro Z r l i a b
  have same := b.eq (p.root.comp a)
  constructor
  · apply (same.test (Poly.fixed r 0) (h l i a b)).congr
    intro z
    simp [Ledger.constraintAt,Fin.val_inj]
  · intro Y d k j u v
    apply ((same.comp u).test (num d 0) (p.graph.arc _ j _ (a.comp u) v (b.comp u))).congr
    intro y
    simp [Ledger.constraintAt,Fin.val_inj]

theorem rooted (esr : ExtremalSignRecovery) :
    Decides e (fun x => (G x).Rooted (q x)) := by
  have s := p.grounded (D := fun _ _ => -1) (fun _ _ _ _ => Poly.fixed _ (-1))
  exact (s.decide esr).ext fun x => (G x).root_iff (q x)

theorem mass (h : VectorP e D) : Bin e (fun x => (G x).mass (D x)) :=
  p.graph.size.sumFin (fun x => (G x).pos)
    (f := fun x i => (G x).incoming i + (D x i).natAbs + 1)
    (fun l i a b => (((p.comp a).incoming i b).add (h l i a b).abs).add (num _ 1))

theorem liftSize (h : VectorP e D) : Bin e (fun x => (G x).liftSize (D x)) :=
  (p.mass h).power p.graph.size

theorem shifted (h : VectorP e D) :
    VectorP e (fun x => (G x).shifted (q x) (D x)) :=
  fun l i a b => (h l i a b).minus
    ((p.graph.arc l _ i a (p.root.comp a) b).int.times ((p.liftSize h).comp a).int)

theorem script (h : VectorP e D) (esr : ExtremalSignRecovery) :
    VectorP e (fun x => (G x).script (q x) (D x)) := by
  intro Y d l i a b
  have k := ((p.grounded (D := fun x => (G x).shifted (q x) (D x)) (p.shifted h)).comp a).solveAt esr i b
  have add := (b.eq (p.root.comp a)).test ((p.liftSize h).comp a) (num _ 0)
  apply (k.add add).int.congr
  intro y
  simp [Ledger.script,Ledger.ints,Ledger.put,Ledger.least,Fin.val_inj]

theorem reduce (h : VectorP e D) (esr : ExtremalSignRecovery) :
    VectorP e (fun x => (G x).reduce (q x) (D x)) :=
  fun l i a b => (h l i a b).plus (p.delta (D := fun x => (G x).script (q x) (D x)) (p.script h esr) l i a b)

theorem represent (h : VectorP e D) (esr : ExtremalSignRecovery) :
    VectorP e (fun x => (G x).represent (q x) (D x)) :=
  p.dual (D := fun x => (G x).reduce (q x) ((G x).dual (D x)))
    (p.reduce (D := fun x => (G x).dual (D x)) (p.dual h) esr)

theorem identity (esr : ExtremalSignRecovery) :
    VectorP e (fun x => (G x).identity (q x)) :=
  p.represent (D := fun _ _ => 0) (fun _ _ _ _ => Poly.fixed _ 0) esr

theorem settled (h : VectorP e D) (esr : ExtremalSignRecovery) :
    VectorP e (fun x => (G x).settled (q x) (D x)) := by
  have c : VectorP e (fun x => (G x).ints ((G x).counts (q x) (D x))) :=
    fun l i a b => (((p.grounded (D := fun x => (G x).dual (D x)) (p.dual h)).comp a).solveAt esr i b).int
  intro Z d l i a b
  exact (h l i a b).minus
    (p.delta (D := fun x => (G x).ints ((G x).counts (q x) (D x))) c l i a b)

end SinkP
end ChipFiring.Machine
