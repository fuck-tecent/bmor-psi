import Conjectures.Goldbach.Ogp14SieveLimit.Avoid
import Conjectures.Goldbach.Ogp14SieveLimit.Points

open Filter WeierstrassCurve Affine
open scoped Classical
noncomputable section

namespace FiniteLevel

namespace Generic

/- Evaluate simultaneously over the rational numbers and over every prime
   field, so the generic branch is forced by the rational points. -/
structure Sample (W : WeierstrassCurve ℤ) where
  K : Type
  [fld : Field K]
  [deq : DecidableEq K]
  x : K
  y : K
  h : (model W K).Nonsingular x y

variable {W : WeierstrassCurve ℤ} {r : ℕ}

local instance (s : Sample W) : Field s.K := s.fld
local instance (s : Sample W) : DecidableEq s.K := s.deq

def ev (W : WeierstrassCurve ℤ) (i : Sample W) : RingW W →+* i.K :=
  evalAt i.h

def input (i : Sample W) : (model W i.K).Point := Point.some i.x i.y i.h

lemma cleanInput : Clean (W := W) (ev W) input := by
  constructor
  · exact (Stable.const False).congr fun i => by simp [input, Point.some_ne_zero]
  · have he : (fun i : Sample W => px (input i)) = fun i => ev W i (Xw W) :=
      funext fun i => (evalX i.h).symm
    rw [he]
    exact .ring _
  · have he : (fun i : Sample W => py (input i)) = fun i => ev W i (Yw W) :=
      funext fun i => (evalY i.h).symm
    rw [he]
    exact .ring _

def hits (P : Fin r → (Curve W).Point) (l : ℕ) (a : Fin r → ℕ) (i : Sample W) : Prop :=
  (∑ j, a j • specialize i.K (P j)) + l • input i = 0

lemma stableHits (P : Fin r → (Curve W).Point) (l : ℕ) (a : Fin r → ℕ) :
    Stable (ev W) (hits P l a) := by
  have hs : Clean (W := W) (ev W) (fun i => ∑ j, a j • specialize i.K (P j)) :=
    cleanSum (P := fun j (i : Sample W) => a j • specialize i.K (P j))
      (fun j => (cleanSpecialize (P j)).smul (a j))
  exact (hs.add (cleanInput.smul l)).z

lemma notGeneric (P : Fin r → (Curve W).Point) (hr : 1 ≤ r)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0)
    (l : ℕ) (hl : l ≠ 0) (a : Fin r → ℕ) :
    ∀ᶠ i in locus (ev W), ¬ hits P l a i := by
  apply (stableHits P l a).resolve_left
  rintro ⟨z,hz,h⟩
  obtain ⟨f,g,hf,hg,he⟩ := eliminate z hz
  obtain ⟨U,hU,hu,hn⟩ := avoid_fiber P hr hind l hl (∑ j, a j • P j) f g hf hg
  cases U with
  | zero => exact hU rfl
  | some x y hy =>
    let i : Sample W := ⟨ℚ,x,y,hy⟩
    have hh : hits P l a i := h i (fun h0 => hu (he hy h0))
    simp only [hits, input, i, specialize_rat] at hh
    exact hn hh

theorem almostDivision (P : Fin r → (Curve W).Point) (hr : 1 ≤ r)
    (hind : ∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) :
    AlmostDivision P := by
  intro l _ a
  let b := fun j => (a j).val
  obtain ⟨z,hz,h⟩ := notGeneric P hr hind l (NeZero.ne _) b
  obtain ⟨f,g,hf,hg,he⟩ := eliminate z hz
  refine ⟨Polynomial.X * f, Polynomial.X * g, mul_ne_zero Polynomial.X_ne_zero hf,
    mul_ne_zero Polynomial.X_ne_zero hg, Eventually.of_forall fun p U hu => ?_⟩
  cases U with
  | zero => simp [px, py]
  | some x y hy =>
    let i : Sample W := ⟨ZMod p.val,x,y,hy⟩
    have hh : hits P l b i := by
      simp only [hits, input, i, specialize_mod]
      exact hu
    have hz' : evalAt hy z = 0 := by
      by_contra hne
      exact h i hne hh
    obtain ⟨h1,h2⟩ := he hy hz'
    simp only [px,py,map_mul,h1,h2,mul_zero,and_self]

end Generic
end FiniteLevel
end
