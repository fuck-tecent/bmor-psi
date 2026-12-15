import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SixBoundary

namespace Chowla06.Dual.Frame
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

abbrev Cell := Finset R3 × Finset R3
variable (D : Frame)

/-- First choose a phase only from actual, compatible columns.
A cell with no compatible columns gives coefficient zero. -/
def occurs (Y : R3) (t : R3 × R3) (C : Cell) (z : ℂ) : Prop :=
  ∃ E F A, D.Valid Y E F A ∧ D.cell E F = C ∧ D.hit Y t E F ∧ D.front Y t E F A = z

def coeff (Y : R3) (t : R3 × R3) (C : Cell) : ℂ :=
  if h : ∃ z, D.occurs Y t C z then h.choose else 0

theorem coeff_bound (Y : R3) (t : R3 × R3) (C : Cell) : ‖D.coeff Y t C‖ ≤ 1 := by
  unfold coeff
  split
  next h =>
    obtain ⟨E,F,A,_,_,_,he⟩ := h.choose_spec
    rw [← he, front, crtFront_norm]
  next => simp

variable {Y E F A U I : R3} {t : R3 × R3} {S : Finset R3}

theorem coeff_on (hl : D.Limits Y t) (h : D.Valid Y E F A)
    (hy : Y ∣ basisValue E F t) :
    D.coeff Y t (D.cell E F) =
      if D.hit Y t E F then D.front Y t E F A else 0 := by
  unfold coeff
  split
  next hex =>
    obtain ⟨E',F',A',hv,hc,hh,he⟩ := hex.choose_spec
    obtain ⟨hh',hf⟩ := D.transport hl hv h hc hh hy
    rw [ite_eq_left hh', ← he, hf]
  next hn =>
    have hh : ¬D.hit Y t E F := fun ht => hn ⟨_,E,F,A,h,rfl,ht,rfl⟩
    rw [ite_eq_right hh]

def base : CrtBase :=
  crtPhaseBase (D.q^3*D.p^2*D.L^2*D.M^2) (W (D.M*D.L*D.p) (D.M*D.b-D.L*D.a))

def raw (Y I A E F : R3) (t : R3 × R3) : ℂ :=
  if D.hit Y t E F then basisPhase (W E F) Y D.M D.L D.a D.b D.p I A E F t else 0

def liftPair (U : R3) (t : R3 × R3) : R3 × R3 := (U*t.1,U*t.2)

/-- This equality also covers the off-support case. We extend the
row to the whole cell without assuming all Wronskians there are units. -/
theorem extend_row (hl : D.Limits Y (liftPair U t)) (h : D.Valid Y E F A)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hu : U.Monic) (hy : Y = U*(∏ P ∈ S,P)) (hc : IsCoprime (∏ P ∈ S,P) U)
    (hi : Y ∣ I*(D.q^3*(D.p*derivative Y)^2*(W E F)^2*D.L^2*D.M^2)-1) :
    D.raw Y I A E F (liftPair U t) =
      D.coeff Y (liftPair U t) (D.cell E F) * crtValue D.base S t E F := by
  by_cases hv : Y ∣ basisValue E F (liftPair U t)
  · rw [D.coeff_on hl h hv, raw]
    split
    · exact crtPhase_split hS hu hy hc hi hv D.a D.b A
    · exact (zero_mul _).symm
  · have hd : ¬(∏ P ∈ S,P) ∣ basisValue E F t :=
      mt (crtTrim_dvd hy hc E F t).mpr hv
    have hh : ¬D.hit Y (liftPair U t) E F :=
      fun ht => hv ((dvd_mul_left _ _).trans ht.1)
    rw [raw, ite_eq_right hh, crtPhase_zero hS hd, mul_zero]

/-- One extension can be used simultaneously on all pairs of fibers. -/
def series (S : Finset CrtIndex) (J : CrtIndex → Finset R3) (U : R3)
    (t : R3 × R3) : ℂ :=
  crtSeries D.base S J
    (fun i => D.coeff (U*i.2) (liftPair U i.1) (D.cell t.1 t.2)) t.1 t.2

theorem series_on {r v x y : ℕ} {T : Finset CrtIndex} {J : CrtIndex → Finset R3}
    (ht : ∀ i ∈ T, CrtValid r v x y D.base D.modulus i (J i)) (U B C : R3) :
    CrtSeriesOn r v x y D.l D.w D.δ D.modulus B C (D.series T J U) := by
  refine ⟨D.base,T,J,fun i => D.coeff (U*i.2) (liftPair U i.1) (D.cell B C),
    ht, fun _ _ => D.coeff_bound _ _ _,?_⟩
  intro E he F hf
  dsimp only [series]
  rw [D.cell_same he hf]

theorem series_eq {r v x y : ℕ} {T : Finset CrtIndex} {J : CrtIndex → Finset R3}
    (ht : ∀ i ∈ T, CrtValid r v x y D.base D.modulus i (J i))
    (hu : U.Monic) (inv aux : CrtIndex → R3)
    (hdata : ∀ i ∈ T, D.Limits (U*i.2) (liftPair U i.1) ∧
      D.Valid (U*i.2) E F (aux i) ∧ IsCoprime i.2 U ∧
      U*i.2 ∣ inv i*(D.q^3*(D.p*derivative (U*i.2))^2*(W E F)^2*D.L^2*D.M^2)-1) :
    D.series T J U (E,F) =
      ∑ i ∈ T, D.raw (U*i.2) (inv i) (aux i) E F (liftPair U i.1) := by
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl,hv,hc,hI⟩ := hdata i hi
  have hy := (ht i hi).hY
  exact (D.extend_row hl hv (S := J i)
    (fun P hp => ⟨((ht i hi).hp P hp).1,((ht i hi).hp P hp).2.1⟩) hu
    (congrArg (U*·) hy) (by rwa [← hy]) hI).symm

end
end Chowla06.Dual.Frame
