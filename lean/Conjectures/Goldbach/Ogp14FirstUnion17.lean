import Mathlib
import Main
import Conjectures.Goldbach.Ogp14FirstUnion17.SeWhole
import Conjectures.Goldbach.Ogp14FirstUnion17.SeGeo
import Conjectures.Goldbach.Ogp14FirstUnion17.SeSieve
import Conjectures.Goldbach.Ogp14FirstUnion17.SeSmall

open Finset Filter Real
open scoped Classical
open FirstUnion

-- Adapted from FirstUnion.positive_density in Ogp14FirstUnion13.Part1Base.
-- The available window mass is at least 0.00092 H.
private lemma density17 (g : ℕ → Prop) (H : ℝ) (hH : 0 < H)
    (hm : ∀ᶠ X : ℕ in atTop, H / 2000 ≤ mass H X g) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * (primes X).card ≤ (((primes X).filter g).card : ℝ) := by
  have hL : 0 < log 4 + 1 := by positivity
  refine ⟨H / 2000 / ((log 4 + 1) * exp H), by positivity, eventually_atTop.1 ?_⟩
  have hπ := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hm,hπ,eventually_ge_atTop 2] with X hm hπ hX
  rw [Nat.floor_natCast] at hπ
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hlog := log_pos hx
  rw [primes_card]
  calc
    _ ≤ H / 2000 / ((log 4 + 1) * exp H) * ((log 4 + 1) * X / log X) :=
      mul_le_mul_of_nonneg_left hπ (by positivity)
    _ ≤ (((primes X).filter g).card * (exp H * log X / X)) /
        ((log 4 + 1) * exp H) * ((log 4 + 1) * X / log X) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (hm.trans (weight_count H X hX g)) (by positivity)) (by positivity)
    _ = _ := by field_simp


-- The final window transfer follows Ogp14FirstUnion13. The thirteen
-- surviving parameters may depend on p, and all belong to the original T.
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Ogp14FirstUnion17 : (by
  classical
  exact
    let W : WeierstrassCurve ℤ := ⟨0,0,1,-277,4566⟩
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
    let xy : Fin 6 → ℚ × ℚ := ![(-21, 33),(1, 65),(5, 57),(19, 78),(21, 89),(22, 95)]
    ∀ P : Fin 6 → E.toAffine.Point, (∀ i, ∃ h : E.toAffine.Nonsingular (xy i).1 (xy i).2,
     P i = WeierstrassCurve.Affine.Point.some _ _ h) →
    ∀ T : Finset ℤ, T.card = 17 →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 2 X).filter Nat.Prime
    c * S.card ≤ ((S.filter (fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 6, t^i.val • P i) p)).card : ℝ)) := by
  classical
  intro W₁ E₁ generates xy₁ P hP T hT
  have hind : Independent P := independent P hP
  have hsat := saturated P hP hind
  obtain ⟨H,hH,hw₀⟩ := ((eventually_gt_atTop 0).and (Seventeen.whole_bound P hP hind)).exists
  have hsmall := Seventeen.small_bound P hP hind hsat T hT H hH
  have htail := Seventeen.sieve_tail P hP hind hsat T hT H hH
  have hgeo := Seventeen.geometric_bound P hP hind T H hH
  let g := fun p => ∃ t ∈ T, generates (fun _ : Fin 1 => ∑ i : Fin 6, t^i.val • P i) p
  suffices hw : ∀ᶠ X : ℕ in atTop, H / 2000 ≤ mass H X g by
    obtain ⟨c,hc,N,hN⟩ := density17 g H hH hw
    refine ⟨c,hc,N,fun X hX => ?_⟩
    simpa [primes,g] using hN X hX
  filter_upwards [hsmall,htail,hgeo,hw₀] with X hsX htX hgX hwX
  have hi (p : ℕ) (hs : Seventeen.sift17 P T X p) (he : ¬ exceptional P T X p) : g p := by
    obtain ⟨hp,Q,hv,U,hUT,hU,hs⟩ := hs
    have : Fact p.Prime := ⟨hp⟩
    have hf : Finite (Pt p) := ptFinite p
    have ha : safe T Q (cutoff X) := Classical.byContradiction fun h => he ⟨hp,Q,hv,h⟩
    obtain ⟨t,ht,hgen⟩ := Seventeen.survivor T U hUT hU.ge Q (cutoff X) hs ha
    refine ⟨t, ht, hp, hv.1, fun _ => Q t, fun _ => hv.2 t ht, ?_⟩
    intro x
    obtain ⟨a,ha⟩ := hgen x
    exact ⟨fun _ => a, by rw [Fin.sum_univ_one]; exact ha⟩
  have hs := subtract_mass H X _ _ _ hi
  linarith only [hsX, htX, hgX, hwX, hs, hH]
