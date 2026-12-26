import ChipFiring.SignedCode

/-! Public language for conjunctions of disjunctive weighted-difference
inequalities. Dimensions are positive. Trivial rows permit padding. -/

namespace ChipFiring
open Machine OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

namespace Row
variable {n : ℕ}

def encode (a : Row n) :=
  Wire.pack (signedCode a.rhs) (Wire.table fun j => (a.weight j).bits)

def parse (n : ℕ) (w : Tape) : Row n where
  rhs := readSigned (Wire.fst w)
  weight i := binaryValue (Wire.item (Wire.snd w) i.val)

@[simp] theorem parse_encode (a : Row n) : parse n a.encode = a := by
  simp [parse,encode,binaryValue_bits]

end Row

namespace System

def table (s : System) := Wire.table fun i =>
  Wire.table fun u => Wire.table fun v => (s.row i u v).encode

def encode (s : System) : Tape :=
  Wire.tag (s.n-1) (Wire.tag (s.m-1) (Wire.tag (s.k-1) s.table))

def readTable (n m k : ℕ) (w : Tape) : System where
  n := n+1
  m := m+1
  k := k+1
  hn := Nat.succ_pos _
  hm := Nat.succ_pos _
  hk := Nat.succ_pos _
  row i u v := Row.parse (n+1) (Wire.item (Wire.item (Wire.item w i.val) u.val) v.val)

def parse (w : Tape) :=
  readTable (Wire.read w) (Wire.read (Wire.body w)) (Wire.read (Wire.body (Wire.body w)))
    (Wire.body (Wire.body (Wire.body w)))

@[simp] theorem parse_encode (s : System) : parse s.encode = s := by
  obtain ⟨n,m,k,a,b,c,r⟩ := s
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt b)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c)
  simp only [parse,encode,Wire.read_tag,Wire.body_tag]
  simp [readTable,table]

def accepts (w : Tape) := ∃ s : System, s.encode = w ∧ s.Satisfiable

end System

namespace Machine
variable {X : Type} {e : X → Tape} {S : X → System} {n : X → ℕ} {f : ∀ x, Row (n x)}

theorem RowP.writing (p : RowP e f) (s : Unary e n) (pos : ∀ x, 0 < n x) :
    WordP e (fun x => (f x).encode) :=
  p.rhs.writeZ.pack (s.dump pos (f := fun x i => ((f x).weight i).bits)
    (fun j i a b => (p.weight j i a b).encoded))

theorem RowP.reading {w : X → Tape} (q : WordP e w) (s : Unary e n) :
    RowP e (fun x => Row.parse (n x) (w x)) :=
  ⟨q.leftWord.readZ,fun _ i a b =>
    ((q.rightWord.comp a).item (b.bounded (s.comp a) (fun z => (i z).isLt.le))).value⟩

theorem SystemP.writing (p : SystemP e S) : WordP e (fun x => (S x).encode) := by
  refine (p.n.usub (tally e 1)).tag ((p.m.usub (tally e 1)).tag
    ((p.k.usub (tally e 1)).tag ?_))
  refine p.n.dump (fun x => (S x).hn) (f := fun x i =>
    Wire.table fun u => Wire.table fun v => ((S x).row i u v).encode) ?_
  intro Y r j i a b
  refine (p.m.comp a).dump (fun y => (S (j y)).hm)
    (f := fun y u => Wire.table fun v => ((S (j y)).row (i y) u v).encode) ?_
  intro Z d l u h c
  refine (p.k.comp (a.comp h)).dump (fun z => (S (j (l z))).hk)
    (f := fun z v => ((S (j (l z))).row (i (l z)) (u z) v).encode) ?_
  intro W r' k v t q
  have w := (a.comp h).comp t
  exact (p.row _ _ _ v w ((b.comp h).comp t) (c.comp t) q).writing (p.n.comp w)
    (fun _ => (S _).hn)

theorem SystemP.raw : SystemP id System.parse := by
  have q := Poly.self (id : Tape → Tape)
  have n := q.readTag.uadd (tally id 1)
  have m := q.tailTag.readTag.uadd (tally id 1)
  have k := q.tailTag.tailTag.readTag.uadd (tally id 1)
  refine ⟨n,m,k,?_⟩
  intro Y r j i u v h a b c
  have ii := a.bounded (n.comp h) (fun y => (i y).isLt.le)
  have uu := b.bounded (m.comp h) (fun y => (u y).isLt.le)
  have vv := c.bounded (k.comp h) (fun y => (v y).isLt.le)
  exact RowP.reading ((((q.tailTag.tailTag.tailTag.comp h).item ii).item uu).item vv) (n.comp h)

theorem systemP (esr : ExtremalSignRecovery) : Decides id System.accepts := by
  refine canonical System.parse_encode SystemP.raw.writing ?_
  exact (bounded_feasibility SystemP.raw.access esr).ext fun w => (System.parse w).feasible_iff

/-- Calls on systems computed from a typed input can reuse the one
machine for the complete bit language. -/
theorem SystemP.decide (p : SystemP e S) (esr : ExtremalSignRecovery) :
    Decides e (fun x => (S x).problem.feasible) :=
  (bounded_feasibility SystemP.raw.access esr).reduce p.writing
    fun x => by rw [System.parse_encode]

end Machine
end ChipFiring
