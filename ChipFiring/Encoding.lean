import ChipFiring.Balance

/-! Self-delimiting binary multiplicities and chip counts. The number of
vertices is the only unary parameter. The parser is total and the language
requires an exact round trip, including all trailing bits. -/

namespace ChipFiring
open Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

namespace Pile

def encode (G : Pile) : Tape :=
  Wire.tag (G.n - 1) (Wire.table fun i =>
    Wire.pack (G.initial i).bits (Wire.table fun j => (G.arc i j).bits))

def readTable (n : ℕ) (w : Tape) : Pile where
  n := n + 1
  pos := Nat.succ_pos _
  initial i := binaryValue (Wire.fst (Wire.item w i.val))
  arc i j := binaryValue (Wire.item (Wire.snd (Wire.item w i.val)) j.val)

def parse (w : Tape) := readTable (Wire.read w) (Wire.body w)

@[simp] theorem parse_encode (G : Pile) : parse G.encode = G := by
  obtain ⟨n,h,a,b⟩ := G
  cases n with
  | zero => omega
  | succ n =>
    simp only [parse,encode,Nat.add_sub_cancel,Wire.read_tag,Wire.body_tag]
    simp [readTable,binaryValue_bits]

theorem injective : Function.Injective encode := Function.LeftInverse.injective parse_encode

def directed (w : Tape) := ∃ G : Pile, G.encode = w ∧ G.Balanced ∧ G.Halts
def undirected (w : Tape) := ∃ G : Pile, G.encode = w ∧ G.Symmetric ∧ G.Halts
def infinite (w : Tape) := ∃ G : Pile, G.encode = w ∧ G.Balanced ∧ G.Infinite

@[simp] theorem directed_encode (G : Pile) : directed G.encode ↔ G.Balanced ∧ G.Halts := by
  simp [directed,injective.eq_iff]

@[simp] theorem undirected_encode (G : Pile) : undirected G.encode ↔ G.Symmetric ∧ G.Halts := by
  simp [undirected,injective.eq_iff]

end Pile

namespace Machine

variable {X Y : Type} {e : X → Tape} {r : Y → Tape} {G : X → Pile}

structure PileP (e : X → Tape) (G : X → Pile) : Prop where
  size : Unary e (fun x => (G x).n)
  chips : ∀ {Z : Type} {d : Z → Tape} (l : Z → X) (i : ∀ z, (G (l z)).Vertex),
    Poly d e l → Bin d (fun z => (i z).val) → Bin d (fun z => (G (l z)).initial (i z))
  arc : ∀ {Z : Type} {d : Z → Tape} (l : Z → X) (i j : ∀ z, (G (l z)).Vertex),
    Poly d e l → Bin d (fun z => (i z).val) → Bin d (fun z => (j z).val) →
      Bin d (fun z => (G (l z)).arc (i z) (j z))

namespace PileP

theorem parsing {w : X → Tape} (q : WordP e w) : PileP e (fun x => Pile.parse (w x)) := by
  have s := q.readTag.uadd (tally e 1)
  refine ⟨s,?_,?_⟩
  · intro Z d l i h b
    have t := b.bounded (s.comp h) (fun z => (i z).isLt.le)
    exact ((q.tailTag.comp h).item t).leftWord.value
  · intro Z d l i j h b c
    have t := b.bounded (s.comp h) (fun z => (i z).isLt.le)
    have u := c.bounded (s.comp h) (fun z => (j z).isLt.le)
    exact (((q.tailTag.comp h).item t).rightWord.item u).value

variable (p : PileP e G)
include p

theorem comp {j : Y → X} (h : Poly r e j) : PileP r (fun y => G (j y)) :=
  ⟨p.size.comp h,fun l i a b => p.chips (fun z => j (l z)) i (h.comp a) b,
    fun l i k a b c => p.arc (fun z => j (l z)) i k (h.comp a) b c⟩

theorem writing : WordP e (fun x => (G x).encode) := by
  refine (p.size.usub (tally e 1)).tag ?_
  refine p.size.dump (fun x => (G x).pos) (f := fun x i =>
    Wire.pack ((G x).initial i).bits (Wire.table fun j => ((G x).arc i j).bits)) ?_
  intro Y r l i h b
  refine (p.chips l i h b).encoded.pack ?_
  refine (p.size.comp h).dump (fun y => (G (l y)).pos)
    (f := fun y j => ((G (l y)).arc (i y) j).bits) ?_
  intro Z d k j t c
  exact (p.arc _ _ j (h.comp t) (b.comp t) c).encoded

theorem output : Poly e Pile.encode G := Poly.of_encoded p.writing

theorem degree (i : ∀ x, (G x).Vertex) (b : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (G x).degree (i x)) :=
  p.size.sumFin (fun x => (G x).pos) (f := fun x j => (G x).arc (i x) j)
    (fun l j a c => p.arc l _ j a (b.comp a) c)

theorem incoming (i : ∀ x, (G x).Vertex) (b : Bin e (fun x => (i x).val)) :
    Bin e (fun x => (G x).incoming (i x)) :=
  p.size.sumFin (fun x => (G x).pos) (f := fun x j => (G x).arc j (i x))
    (fun l j a c => p.arc l j _ a c (b.comp a))

theorem balanced : Decides e (fun x => (G x).Balanced) := by
  refine p.size.allFin (fun x => (G x).pos)
    (A := fun x i => (G x).degree i = (G x).incoming i) ?_
  intro Y d l i h b
  exact Decides.of_flag (((p.comp h).degree i b).eq ((p.comp h).incoming i b))

theorem symmetric : Decides e (fun x => (G x).Symmetric) := by
  refine p.size.allFin (fun x => (G x).pos)
    (A := fun x i => ∀ j, (G x).arc i j = (G x).arc j i) ?_
  intro Y d l i h b
  refine (p.size.comp h).allFin (fun y => (G (l y)).pos)
    (A := fun y j => (G (l y)).arc (i y) j = (G (l y)).arc j (i y)) ?_
  intro Z f k j a c
  exact Decides.of_flag ((p.arc _ _ j (h.comp a) (b.comp a) c).eq
    (p.arc _ j _ (h.comp a) c (b.comp a)))

theorem system : SystemP e (fun x => (G x).system) := by
  refine plainP p.size (fun x => (G x).pos) (f := fun x => (G x).inequality) ?_
  intro Y d l i h b
  have deg := (p.comp h).degree i b
  have z := Poly.fixed d 0
  exact ⟨(deg.eq (num d 0)).test z
    ((deg.int.minus (p.chips l i h b).int).minus (Poly.fixed d 1)),
    fun k j a c => p.arc _ j _ (h.comp a) c (b.comp a)⟩

end PileP

theorem canonical {A : Type} {enc : A → Tape} {parse : Tape → A} {L : A → Prop}
    (inv : ∀ x, parse (enc x) = x) (recode : WordP id (fun w => enc (parse w)))
    (dec : Decides id (fun w => L (parse w))) : Decides id (language enc L) := by
  apply ((Decides.of_flag (recode.sameWord (Poly.self id))).conj dec).ext
  intro w
  constructor
  · exact fun h => ⟨parse w,h⟩
  · rintro ⟨x,rfl,t⟩
    simp only [inv,id_eq,t,and_self]

theorem rawPile : PileP id Pile.parse := PileP.parsing (Poly.self (id : Tape → Tape))

theorem directedP (esr : ExtremalSignRecovery) : Decides id Pile.directed := by
  refine canonical (L := fun G => G.Balanced ∧ G.Halts) Pile.parse_encode rawPile.writing ?_
  have p := bounded_feasibility rawPile.system.access esr
  exact (rawPile.balanced.conj p).ext fun w => and_congr_right (Pile.parse w).reduction

theorem undirectedP (esr : ExtremalSignRecovery) : Decides id Pile.undirected := by
  refine canonical (L := fun G => G.Symmetric ∧ G.Halts) Pile.parse_encode rawPile.writing ?_
  have p := bounded_feasibility rawPile.system.access esr
  exact (rawPile.symmetric.conj p).ext fun w =>
    and_congr_right (fun t => (Pile.parse w).reduction ((Pile.parse w).symmetric_balanced t))

theorem infiniteP (esr : ExtremalSignRecovery) : Decides id Pile.infinite := by
  refine canonical (L := fun G => G.Balanced ∧ G.Infinite) Pile.parse_encode rawPile.writing ?_
  have p := bounded_feasibility rawPile.system.access esr
  apply (rawPile.balanced.conj p.neg).ext
  intro w
  apply and_congr_right
  intro h
  rw [(Pile.parse w).reduction h, Pile.halts_iff_no_infinite, not_not]

end Machine
end ChipFiring
