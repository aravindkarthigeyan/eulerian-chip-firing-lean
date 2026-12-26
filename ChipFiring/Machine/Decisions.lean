-- Reused from the local ChordalMatching project, with renamed imports and namespace.
import ChipFiring.Machine.Words

/-!
# Decision procedures on typed records and on bit strings

A procedure on a typed encoding suffices for normal inputs. The
second construction also checks that an arbitrary word is the exact
encoding of some instance of the problem.
-/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

def Decides {X : Type} (e : X → Tape) (L : X → Prop) :=
  ∃ f : X → Bool, Flag e f ∧ ∀ x, f x = true ↔ L x

def InP {X : Type} (e : X → Tape) (L : X → Prop) :=
  ∃ f : X → Bool, (∀ x, f x = true ↔ L x) ∧
    ∃ M : Turing.TM2ComputableInPolyTime e Computability.encodeBool f,
      ∀ k, Finite (M.tm.Γ k)

def language {X : Type} (e : X → Tape) (L : X → Prop) (w : Tape) :=
  ∃ x, e x = w ∧ L x

def RawP (L : Tape → Prop) := InP id L

namespace Decides
variable {X Y : Type} {e : X → Tape} {d : Y → Tape} {L : X → Prop} {D : Y → Prop}

theorem machine (h : Decides e L) : InP e L := by
  obtain ⟨f,⟨p⟩,spec⟩ := h
  exact ⟨f,spec,p.toTM2,p.toTM2_finite⟩

theorem reduce {g : Y → X} (h : Decides e L) (p : Poly d e g)
    (spec : ∀ y, L (g y) ↔ D y) : Decides d D := by
  obtain ⟨f,k,t⟩ := h
  exact ⟨_,k.comp p,fun y => (t _).trans (spec y)⟩

theorem ext (h : Decides e L) {A : X → Prop} (s : ∀ x, L x ↔ A x) : Decides e A :=
  h.reduce (.self _) s

theorem raw (h : Decides e L) {g : Tape → X} (p : Poly id e g)
    (inv : ∀ x, g (e x) = x) : Decides id (language e L) := by
  obtain ⟨f,k,t⟩ := h
  refine ⟨_,(p.encoded.sameWord (Poly.self id)).and (k.comp p),?_⟩
  intro w
  rw [Bool.and_eq_true,decide_eq_true_eq,t]
  constructor
  · exact fun a => ⟨g w,a⟩
  · rintro ⟨x,rfl,q⟩
    rw [inv]
    exact ⟨rfl,q⟩

end Decides

end ChipFiring.Machine
