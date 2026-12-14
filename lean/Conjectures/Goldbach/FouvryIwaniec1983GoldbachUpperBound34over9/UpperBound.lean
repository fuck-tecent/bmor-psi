import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperBlock
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperBrun
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperMass
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperSplit

/-!
# From the progression estimates to the Goldbach count

For an arbitrary even target we use the first dyadic block that covers
it. Each of the progression errors is bounded by one ten-thousandth of
the dyadic scale. The endpoints with a small prime contribute a term
of lower order, and all remaining primes have logarithm at least
0.9999 times the logarithm of the target.
-/

noncomputable section
namespace FIGold
open Filter Goldbach.Dyadic2k.HighModulus

private theorem upper_endpoint_loss :
    ∀ᶠ H : ℕ in atTop,
      5 * (H : ℝ) ^ (9999 / 10000 : ℝ) * (Real.log H) ^ 2 ≤ 1 / 2000 * H := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 1 - 9999 / 10000)).const_mul_left 5).bound
      (by norm_num : (0 : ℝ) < 1 / 2000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 0] with H hH hp
  have h0 : (0 : ℝ) < H := by exact_mod_cast hp
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos h0 (1 - 9999 / 10000))] at hH
  calc
    _ = 5 * (Real.log H)^2 * (H : ℝ) ^ (9999 / 10000 : ℝ) := by ring
    _ ≤ 1 / 2000 * (H : ℝ) ^ (1 - 9999 / 10000 : ℝ) * (H : ℝ) ^ (9999 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hH) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

private theorem upper_error_budget {H L M N S l r t : ℝ} (hH : 0 ≤ H) (hL : 0 < L)
    (hS : 1 ≤ S)
    (hmain : L * M ≤ 3776 / 1000 * S)
    (hsieve : N * (9999 / 10000 * L) ≤ H * M + (l + r) + t * (9999 / 10000 * L))
    (hl : l ≤ 1 / 5000 * (H / L))
    (hr : r ≤ 1 / 5000 * (H / L))
    (ht : t * L ^ 2 ≤ 1 / 2000 * H) :
    N ≤ 34 / 9 * S * H / L ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hL)]
  have h1 := mul_le_mul_of_nonneg_left hmain hH
  have h2 := mul_le_mul_of_nonneg_right hsieve hL.le
  have h3 := mul_le_mul_of_nonneg_right hl hL.le
  have h4 := mul_le_mul_of_nonneg_right hr hL.le
  have h5 := mul_le_mul_of_nonneg_right hS hH
  rw [mul_assoc _ (H / L), div_mul_cancel₀ _ hL.ne'] at h3 h4
  linarith only [h1, h2, h3, h4, h5, ht, hH]

private theorem upper_error_rescale {H k : ℕ} {e : ℝ} (hH : 1 < H) (h1 : 2 ^ k ≤ 2 * H)
    (h2 : H ≤ 2 ^ k) (he : |e| ≤ 1 / 10000 * scale k) :
    e ≤ 1 / 5000 * ((H : ℝ) / Real.log H) := by
  refine (le_abs_self _).trans (he.trans ?_)
  exact (mul_le_mul_of_nonneg_left (upper_scale_le hH h1 h2)
    (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans_eq (by ring)

theorem upper_bound (hg : DirichletGRH) (hl : LowStatement) (hh : HighStatement) :
    ∀ᶠ H : ℕ in atTop, Even H →
      ((goldPairs H).card : ℝ) ≤ (34 / 9 : ℝ) * sing H * H / (Real.log H) ^ 2 := by
  obtain ⟨η, hη, hη', hbrun⟩ := exists_upper_brun
  obtain ⟨J, hJ, hsplit⟩ := upper_splittings hη hη'
  have hsmall := hl hg J (1 / 10000) (by norm_num)
  have hlarge := hh hg J (1 / 10000) (by norm_num)
  have hbig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9999 / 10000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hbrun, upper_clog_tendsto.eventually hsplit, upper_clog_tendsto.eventually hsmall,
    upper_clog_tendsto.eventually hlarge, upper_mass hη hη', upper_endpoint_loss,
    eventually_gt_atTop 1, hbig.eventually_gt_atTop 2, upperZ_lt_D,
    (upper_floor_tendsto (by norm_num : (0 : ℝ) < 5299 / 10000)).eventually_gt_atTop 1]
    with H hs hsplitH hsmallH hlargeH hmass htail hH hb hlev hD
  intro heven
  obtain ⟨s, hs⟩ := hs
  obtain ⟨h1, h2⟩ := upper_clog_bounds hH
  have hspl := hsplitH H heven h1 h2 s hs
  have hbnd := upperW_bound hs hJ
  have hlo := hsmallH H heven h1 h2 (upperW η H s) (fun r _ => hbnd r)
  have hhi := hlargeH H heven h1 h2 (upperW η H s) ⟨fun r _ => hbnd r, hspl⟩
  have hc := goldPairs_log_le hs hH.le hb hD hlev (upperZ_small hη' hH.le)
  rw [upper_progression_identity hs hH.le h2] at hc
  exact upper_error_budget (Nat.cast_nonneg H) (Real.log_pos (by exact_mod_cast hH)) (sing_one H)
    (hmass s hs _ (upper_level hH.le h2)) hc
    (upper_error_rescale hH h1 h2 hlo) (upper_error_rescale hH h1 h2 hhi) htail

/-- The requested assertion, including its choice of decidability instances. -/
theorem upper_complete (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    (hl : LowStatement) (hh : HighStatement) : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (((34 : ℝ) / 9) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (FIGold.upper_bound hg hl hh)
  refine ⟨max 16 N, le_max_left _ _, ?_⟩
  intro H hH heven
  have hp := hN H ((le_max_right _ _).trans hH) (even_iff_two_dvd.mpr heven)
  have hS : 0 ≤ sing H := zero_le_one.trans (sing_one H)
  have hbound :
      ((goldPairs H).card : ℝ) ≤ ((34 / 9 : ℝ) + ε) * sing H * H / (Real.log H) ^ 2 := by
    refine hp.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hS) (Nat.cast_nonneg H))
      (sq_nonneg _)
  dsimp only [goldPairs, sing] at hbound ⊢
  convert hbound using 1 <;> congr!

end FIGold
