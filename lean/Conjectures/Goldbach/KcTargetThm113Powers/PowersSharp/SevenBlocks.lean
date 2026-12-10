import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.MinorReduction
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.ExplicitMajor
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.MangoldtCauchy

open Filter Finset KcThm26
noncomputable section
namespace GoldbachPowers113

def sevenTwist := majorTwist (1/100) (26/5) (869/200)
def sevenMoment := SharpMomentAt (1/1000) (99/100) (49/50) (99/100) (163/50) (869/200) (91105/4) 7 bump0 cutoff0

private theorem eventually_rough_cutoff {ζ δ : ℝ} (hζ : ζ < 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp ((Real.log (N:ℝ))^ζ) ≤ (N:ℝ)^δ := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hζ)).comp hl
  filter_upwards [hp.eventually_ge_atTop δ⁻¹,hl.eventually_gt_atTop 0,eventually_ge_atTop 2] with N h hx hN
  let L := Real.log (N:ℝ)
  change 0 < L at hx
  change δ⁻¹ ≤ L^(1-ζ) at h
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : L^(1-ζ)*L^ζ = L := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have hc := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le ζ)
  rw [he,← div_eq_inv_mul] at hc
  rw [Real.rpow_def_of_pos hNpos]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ hδ).mp hc)
/-- Total dyadic quadratic form, with explicit k=7 parameters, before imposing
the arithmetic bounds on the two coefficients and the finite-model moment. -/
theorem seven_blocks (hmo : sevenMoment) {δ ηc : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hηc : 0 < ηc) (hηc2 : ηc ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ lam : ℕ → ℝ, Family N 7 lam (91105/4) (1/1000) →
    ∀ M B a b u v : ℕ, Ranges N δ ηc M B a b u v →
    ∀ α β : ℕ → ℂ, Coeffs N (1/100) (99/100) a b u v α β →
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n →
      Real.exp ((Real.log (N:ℝ))^(99/100:ℝ)) < p) →
    CondM N (869/200) sevenTwist M α → HypP N (869/200) sevenTwist (lam 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AY N 7 lam Y).Nonempty →
      QY N 7 lam bump0 (Ioc a b) (Ioc u v) α β Y ≤
        K*((M:ℝ)*B)*Y*(Real.log (N:ℝ))^(-(26/5):ℝ) := by
  have hmi := MinRed.sharp_minor_of_moment (θ₂ := 1/1000) (ζ := 99/100) (ι := 49/50)
      (ϱ := 99/100) (C := 1/100) (E := 26/5) (E₀ := 163/50) (A₀ := 869/200)
      (k := 7) (B₀ := 91105/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isBump_bump0 isCutoff_cutoff0 hmo
  obtain ⟨Kmi,hKmi,Nmi,hmin⟩ := hmi δ ηc hδ hδ2 hηc hηc2
  obtain ⟨Kma,hKma,Nma,hmaj⟩ := explicitMajor (1/1000) (99/100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1/100) (26/5) (869/200) (by norm_num) (by norm_num)
      (by norm_num) bump0 cutoff0 isBump_bump0 isCutoff_cutoff0 7 (by norm_num) (91105/4)
      (by norm_num) (by norm_num [majorTwist]) δ ηc hδ hδ2 hηc hηc2
  refine ⟨Kmi+Kma,add_pos hKmi hKma,?_⟩
  filter_upwards [eventually_ge_atTop Nmi,eventually_ge_atTop Nma,eventually_ge_atTop 1,
    eventually_rough_cutoff (ζ := 99/100) (by norm_num) hδ] with N hNmi hNma hN hz
  have : NeZero N := ⟨by omega⟩
  intro lam hFam M B a b u v hRanges α β hCo hrough hCM hP Y hY hAY
  have hm := hmin N hNmi hz lam hFam M B a b u v hRanges α β hCo hrough Y hY hAY
  have ha := hmaj N hNma lam hFam M B a b u v hRanges α β hCo hCM hP Y hY hAY
  let Q := QY N 7 lam bump0 (Ioc a b) (Ioc u v) α β Y
  let T := QmajY N 7 lam bump0 cutoff0 (869/200) (Ioc a b) (Ioc u v) α β Y
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have h := (norm_add_le ((Q:ℂ)-T) T).trans (add_le_add hm ha)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hQ] at h
  exact h.trans_eq (by ring)

end GoldbachPowers113
