import ChipFiring.Output
import Mathlib.Data.Fin.VecNotation

/-!
# A four-vertex stress test

The path has multiplicities M, 1, M. From (M,M,0,0) it takes 2M+1
legal firings to stabilize. Adding a single chip at vertex 1 causes
nontermination. Neither theorem depends on a bounded computation.
-/
namespace ChipFiring.Examples
open Pile Potential

abbrev path (M extra : ℕ) : Pile where
  n := 4
  pos := by decide
  arc := ![![0,M,0,0], ![M,0,1,0], ![0,1,0,M], ![0,0,M,0]]
  initial := ![M,M+extra,0,0]

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private theorem sum4 (f : Fin 4 → ℕ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp

variable (M : ℕ)

theorem path_symmetric (e : ℕ) : (path M e).Symmetric := by
  intro i j
  rcases four i with rfl|rfl|rfl|rfl <;>
    rcases four j with rfl|rfl|rfl|rfl <;> rfl

private theorem degree (e : ℕ) :
    (path M e).degree = (![M,M+1,M+1,M] : Fin 4 → ℕ) := by
  funext i
  rcases four i with rfl|rfl|rfl|rfl <;> simp [Pile.degree,path,sum4,Nat.add_comm]

private theorem rounds (h : 0 < M) (k : ℕ) (hk : k ≤ M) :
    (path M 0).Counted (2*k) ![M,M-k,k,0] ![k,k,0,0] := by
  induction k with
  | zero =>
    have z : (![0,0,0,0] : Fin 4 → ℕ) = fun _ => 0 := by
      funext i
      rcases four i with rfl|rfl|rfl|rfl <;> rfl
    simp only [Nat.sub_zero,z,Nat.mul_zero]
    exact Counted.start
  | succ k ih =>
    let a : (path M 0).Vertex := (0 : Fin 4)
    let b : (path M 0).Vertex := (1 : Fin 4)
    have p : (path M 0).Active ![M,M-k,k,0] a := by
      simp [Active,degree,a,h]
    have first := Counted.step (ih (by omega)) p
    have e : (path M 0).fire ![M,M-k,k,0] a = ![0,M-k+M,k,0] := by
      funext i
      erw [Pile.fire,degree]
      rcases four i with rfl|rfl|rfl|rfl <;> simp [path,a]
    rw [e] at first
    have t : (path M 0).Active ![0,M-k+M,k,0] b := by
      simp [Active,degree,b]
      omega
    have second := Counted.step first t
    have g : (path M 0).fire ![0,M-k+M,k,0] b = ![M,M-(k+1),k+1,0] := by
      funext i
      erw [Pile.fire,degree]
      rcases four i with rfl|rfl|rfl|rfl <;> simp [path,b]
      omega
    have f : bump (bump ![k,k,0,0] a) b = ![k+1,k+1,0,0] := by
      funext i
      rcases four i with rfl|rfl|rfl|rfl <;> simp [a,b,bump]
    erw [g,f] at second
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact second

theorem path_stable (h : 0 < M) :
    (path M 0).Counted (2*M+1) ![0,M,M,0] ![M+1,M,0,0] ∧
    (path M 0).Stable ![0,M,M,0] := by
  have r := rounds M h M le_rfl
  rw [Nat.sub_self] at r
  let a : (path M 0).Vertex := (0 : Fin 4)
  have p : (path M 0).Active ![M,0,M,0] a := by simp [Active,degree,a,h]
  have s := Counted.step r p
  have e : (path M 0).fire ![M,0,M,0] a = ![0,M,M,0] := by
    funext i
    erw [Pile.fire,degree]
    rcases four i with rfl|rfl|rfl|rfl <;> simp [path,a]
  have b : bump ![M,M,0,0] a = ![M+1,M,0,0] := by
    funext i
    rcases four i with rfl|rfl|rfl|rfl <;> simp [bump,a]
  erw [e,b] at s
  refine ⟨s,fun i => ?_⟩
  rcases four i with rfl|rfl|rfl|rfl <;> simp [Active,degree,Nat.ne_of_gt h]

theorem path_output (h : 0 < M) :
    output (path M 0).encode =
      encodeOutcome (G := path M 0) (2*M+1) ![0,M,M,0] ![M+1,M,0,0] := by
  have b := (path M 0).symmetric_balanced (path_symmetric M 0)
  obtain ⟨r,s⟩ := path_stable M h
  have ok : (path M 0).Halts := ⟨_,_,((path M 0).counted_spec r).1,s⟩
  obtain ⟨u,v,t⟩ := (path M 0).counted_eq b r s
  rw [output,parse_encode]
  simp only [ok,b,and_self,↓reduceIte]
  rw [u,v,t]

theorem path_diverges (h : 0 < M) : (path M 1).Infinite := by
  apply (path M 1).endless_of_not
  intro ok
  obtain ⟨x,s⟩ := (path M 1).halts_stops ok
  have a := s (0 : Fin 4) (by simp [degree,h])
  have b := s (1 : Fin 4) (by simp [degree])
  have c := s (2 : Fin 4) (by simp [degree])
  have d := s (3 : Fin 4) (by simp [degree,h])
  simp [degree,arrivals,sum4,path,Nat.mul_succ,Nat.add_mul] at a b c d
  have ab : x 1 + 1 ≤ x 0 := by
    by_contra! bad
    have := Nat.mul_le_mul_left M (show x 0 ≤ x 1 by omega)
    omega
  have dc : x 2 ≤ x 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_left M (show x 3 + 1 ≤ x 2 by omega)
    rw [Nat.mul_succ] at this
    omega
  have u := Nat.mul_le_mul_left M ab
  have v := Nat.mul_le_mul_left M dc
  rw [Nat.mul_succ] at u
  omega

theorem path_infinite_output (h : 0 < M) :
    output (path M 1).encode = [false] := by
  have b := (path M 1).symmetric_balanced (path_symmetric M 1)
  have d := path_diverges M h
  rw [output,parse_encode]
  simp [b,Pile.halts_iff_no_infinite,d]

end ChipFiring.Examples
