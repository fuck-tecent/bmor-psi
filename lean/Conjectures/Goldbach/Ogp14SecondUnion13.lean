import Mathlib
import Conjectures.Goldbach.Ogp14SecondUnion13.Whole

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Filter Real SecondUnion
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Ogp14SecondUnion13 : (by
  classical
  exact
    let W : WeierstrassCurve ℤ := ⟨0,0,1,-1387,68046⟩
    let E := W.map (Int.castRingHom ℚ)
    let generates := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ z : R.toAffine.Point, ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z
    let xy : Fin 6 → ℚ × ℚ := ![(-49, 135),(-47, 171),(-44, 209),(-16, 293),(13, 228),(21, 219)]
    ∀ P : Fin 6 → E.toAffine.Point, (∀ i, ∃ h : E.toAffine.Nonsingular (xy i).1 (xy i).2,
     P i = WeierstrassCurve.Affine.Point.some _ _ h) →
    ∀ T : Finset ℤ, T.card = 13 → (∀ a ∈ T, ∀ b ∈ T, a ≡ b [ZMOD 6]) →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter Nat.Prime
    c * S.card ≤ ((S.filter (fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 6, t^i.val • P i) p)).card : ℝ)) := by
  classical
  intro W₁ E₁ generates xy₁ P hP T hT h6
  have hind : Independent P := independent P hP
  have hsat := saturated P hP hind
  obtain ⟨H,hH,hw₀⟩ := ((eventually_gt_atTop 0).and (whole_bound P hP hind)).exists
  have hb := (sieve_bound P hP hind hsat T hT H hH).and
    ((geometric_bound P hP hind T hT H hH).and hw₀)
  have hmodel : (2661848 : ℝ) / 10^7 < (model T : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (model_gt T hT h6)
  let g := fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 6, t^i.val • P i) p
  suffices hw : ∀ᶠ X : ℕ in atTop, H / 1000 ≤ mass H X g by
    obtain ⟨c,hc,N,hN⟩ := positive_density g H hH hw
    refine ⟨c,hc,N,fun X hX => ?_⟩
    simpa [primes,g] using hN X hX
  filter_upwards [hb] with X hx
  have hi (p : ℕ) (hs : sift P T X p) (he : ¬ exceptional P T X p) : g p := by
    obtain ⟨hp,Q,hv,hs⟩ := hs
    have : Fact p.Prime := ⟨hp⟩
    have hf : Finite (Pt p) := ptFinite p
    have ha : safe T Q (cutoff X) := Classical.byContradiction fun h => he ⟨hp,Q,hv,h⟩
    obtain ⟨t,ht,hgen⟩ := survivor T hT Q (cutoff X) hs ha
    refine ⟨t, ht, hp, hv.1, fun _ => Q t, fun _ => hv.2 t ht, ?_⟩
    intro x
    obtain ⟨a,ha⟩ := hgen x
    exact ⟨fun _ => a, by rw [Fin.sum_univ_one]; exact ha⟩
  have hs := subtract_mass H X _ _ _ hi
  linarith only [hx.1, hx.2.1, hx.2.2, hs, mul_lt_mul_of_pos_right hmodel hH, hH]
