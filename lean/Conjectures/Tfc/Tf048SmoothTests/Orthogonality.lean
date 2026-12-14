import Mathlib
import Conjectures.Tfc.Tf048SmoothTests.Reduction

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TF049
open scoped ENNReal

noncomputable section
namespace TF048Smooth

/-! ### Part 1: Young's convolution inequality and `L^∞` bound on `K * |v|` -/

/-- Young's convolution inequality on `X N` for nonnegative measurable functions in `ℝ≥0∞`:
if `1 < p`, `1 < r`, `1 / q = 1 / p + 1 / r - 1` with `0 < 1 / q`, then
`∫⁻ x, (∫⁻ y, k (x - y) * g y) ^ q ≤ (∫⁻ z, k z ^ r) ^ (q / r) * (∫⁻ y, g y ^ p) ^ (q / p)`. -/
lemma lintegral_conv_rpow_le {N : ℕ} {p r q : ℝ}
    (hp : 1 < p) (hr : 1 < r) (hq : 1 < q)
    (hpqr : 1 / p + 1 / r = 1 + 1 / q)
    {k g : X N → ℝ≥0∞} (hk : Measurable k) (hg : Measurable g) :
    (∫⁻ x : X N, (∫⁻ y : X N, k (x - y) * g y) ^ q) ≤
      (∫⁻ z : X N, k z ^ r) ^ (q / r) * (∫⁻ y : X N, g y ^ p) ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  set p' : ℝ := p / (p - 1)
  set r' : ℝ := r / (r - 1)
  have hp' : 1 < p' := by
    rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hr' : 1 < r' := by
    rw [one_lt_div (sub_pos.mpr hr)]; linarith
  have hpp' : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr, by
    dsimp only [r']; field_simp [show r - 1 ≠ 0 by linarith]; ring⟩
  -- Exponent s for first Hölder: 1/s = 1/q + 1/p' = 1 - 1/r' = 1/r, Wait:
  -- 1/q + 1/p' = (1/p + 1/r - 1) + (1 - 1/p) = 1/r!
  -- So (r, r') are Hölder conjugates, and for the second Hölder we split r into (q/r, p'/r):
  -- (r/q) + (r/p') = r * (1/q + 1/p') = r * (1/r) = 1!
  have h1 : 1 / q + 1 / p' = 1 / r := by
    have := hpp'.inv_add_inv_eq_one
    simp only [one_div] at hpqr ⊢
    linarith
  have hqr_gt : 1 < q / r := by
    rw [one_lt_div hr0]
    have hp'_pos : 0 < 1 / p' := by positivity
    have : 1 / q < 1 / r := by linarith
    exact (one_div_lt_one_div hq0 hr0).mp this
  have hqp'_conj : (q / r).HolderConjugate (p' / r) := by
    refine Real.holderConjugate_iff.mpr ⟨hqr_gt, ?_⟩
    have : (q / r)⁻¹ + (p' / r)⁻¹ = r * (1 / q + 1 / p') := by
      field_simp [hq0.ne', hr0.ne', (show 0 < p' by linarith).ne']
    rw [this, h1]
    field_simp [hr0.ne']
  -- Pointwise Hölder in y for each x:
  have hpt : ∀ x : X N, (∫⁻ y : X N, k (x - y) * g y) ^ q ≤
      (∫⁻ y : X N, k (x - y) ^ r * g y ^ p) *
        (∫⁻ z : X N, k z ^ r) ^ (q / p') *
        (∫⁻ y : X N, g y ^ p) ^ (q / r') := by
    intro x
    have hk_x : Measurable (fun y : X N => k (x - y)) :=
      hk.comp (measurable_const.sub measurable_id)
    -- Rewrite k(x-y) * g(y) = ((k(x-y)^r * g(y)^p)^(1/q) * (k(x-y)^r)^(1/p')) * (g(y)^p)^(1/r')
    have hsplit : ∀ y : X N, k (x - y) * g y =
        ((k (x - y) ^ r * g y ^ p) ^ (1 / q) * (k (x - y) ^ r) ^ (1 / p')) *
          (g y ^ p) ^ (1 / r') := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hk_exp : r * (1 / q) + r * (1 / p') = 1 := by
        have := congrArg (r * ·) h1
        rw [mul_add, mul_one_div_cancel hr0.ne'] at this
        exact this
      have hg_exp : p * (1 / q) + p * (1 / r') = 1 := by
        have h2 : 1 / q + 1 / r' = 1 / p := by
          have := hrr'.inv_add_inv_eq_one
          simp only [one_div] at hpqr ⊢
          linarith
        have := congrArg (p * ·) h2
        rw [mul_add, mul_one_div_cancel hp0.ne'] at this
        exact this
      calc
        k (x - y) * g y = k (x - y) ^ (1 : ℝ) * g y ^ (1 : ℝ) := by simp
        _ = k (x - y) ^ (r * (1 / q) + r * (1 / p')) *
              g y ^ (p * (1 / q) + p * (1 / r')) := by rw [hk_exp, hg_exp]
        _ = (k (x - y) ^ (r * (1 / q)) * k (x - y) ^ (r * (1 / p'))) *
              (g y ^ (p * (1 / q)) * g y ^ (p * (1 / r'))) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
              ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        _ = ((k (x - y) ^ (r * (1 / q)) * g y ^ (p * (1 / q))) * k (x - y) ^ (r * (1 / p'))) *
              g y ^ (p * (1 / r')) := by ring
    simp_rw [hsplit]
    -- First Hölder with (r, r')
    have hH1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrr'
      (((hk_x.pow_const r).mul (hg.pow_const p)).pow_const (1 / q) |>.mul
        ((hk_x.pow_const r).pow_const (1 / p'))).aemeasurable
      ((hg.pow_const p).pow_const (1 / r')).aemeasurable
    -- Simplify the second factor of hH1: ((g^p)^(1/r'))^r' = g^p
    have hfac2 : (∫⁻ y : X N, ((g y ^ p) ^ (1 / r')) ^ r') ^ (1 / r') =
        (∫⁻ y : X N, g y ^ p) ^ (1 / r') := by
      congr 1; congr 1; funext y
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
    rw [hfac2] at hH1
    -- Second Hölder on the first factor with (q/r, p'/r)
    have hfac1 : (∫⁻ y : X N, (((k (x - y) ^ r * g y ^ p) ^ (1 / q) *
          (k (x - y) ^ r) ^ (1 / p')) ^ r)) ^ (1 / r) ≤
        (∫⁻ y : X N, k (x - y) ^ r * g y ^ p) ^ (1 / q) *
          (∫⁻ y : X N, k (x - y) ^ r) ^ (1 / p') := by
      have hrw : (fun y : X N => ((k (x - y) ^ r * g y ^ p) ^ (1 / q) *
            (k (x - y) ^ r) ^ (1 / p')) ^ r) =
          fun y : X N => (k (x - y) ^ r * g y ^ p) ^ (r / q) *
            (k (x - y) ^ r) ^ (r / p') := by
        funext y
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> ring
      rw [hrw]
      have hH2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqp'_conj
        (f := fun y => (k (x - y) ^ r * g y ^ p) ^ (r / q))
        (g := fun y => (k (x - y) ^ r) ^ (r / p'))
        (((hk_x.pow_const r).mul (hg.pow_const p)).pow_const (r / q)).aemeasurable
        ((hk_x.pow_const r).pow_const (r / p')).aemeasurable
      have hH2a : (∫⁻ y : X N, ((k (x - y) ^ r * g y ^ p) ^ (r / q)) ^ (q / r)) =
          ∫⁻ y : X N, k (x - y) ^ r * g y ^ p := by
        congr 1; funext y
        rw [← ENNReal.rpow_mul, show r / q * (q / r) = 1 by field_simp [hq0.ne', hr0.ne'],
          ENNReal.rpow_one]
      have hH2b : (∫⁻ y : X N, ((k (x - y) ^ r) ^ (r / p')) ^ (p' / r)) =
          ∫⁻ y : X N, k (x - y) ^ r := by
        congr 1; funext y
        rw [← ENNReal.rpow_mul, show r / p' * (p' / r) = 1 by
          field_simp [(show 0 < p' by linarith).ne', hr0.ne'], ENNReal.rpow_one]
      rw [hH2a, hH2b] at hH2
      calc
        (∫⁻ y : X N, (k (x - y) ^ r * g y ^ p) ^ (r / q) * (k (x - y) ^ r) ^ (r / p')) ^ (1 / r)
          ≤ ((∫⁻ y : X N, k (x - y) ^ r * g y ^ p) ^ (1 / (q / r)) *
              (∫⁻ y : X N, k (x - y) ^ r) ^ (1 / (p' / r))) ^ (1 / r) :=
            ENNReal.rpow_le_rpow hH2 (by positivity)
        _ = (∫⁻ y : X N, k (x - y) ^ r * g y ^ p) ^ (1 / q) *
              (∫⁻ y : X N, k (x - y) ^ r) ^ (1 / p') := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            congr 2
            · field_simp [hq0.ne', hr0.ne']
            · field_simp [(show 0 < p' by linarith).ne', hr0.ne']
    -- Shift invariance: ∫⁻ y, k (x - y) ^ r = ∫⁻ z, k z ^ r
    have hshift : (∫⁻ y : X N, k (x - y) ^ r) = ∫⁻ z : X N, k z ^ r := by
      have hm := Measure.measurePreserving_sub_left (volume : Measure (X N)) x
      exact hm.lintegral_comp (hk.pow_const r)
    rw [hshift] at hfac1
    have hcomb : (∫⁻ y : X N, ((k (x - y) ^ r * g y ^ p) ^ (1 / q) *
          (k (x - y) ^ r) ^ (1 / p')) * (g y ^ p) ^ (1 / r')) ≤
        (∫⁻ y : X N, k (x - y) ^ r * g y ^ p) ^ (1 / q) *
          (∫⁻ z : X N, k z ^ r) ^ (1 / p') *
          (∫⁻ y : X N, g y ^ p) ^ (1 / r') :=
      hH1.trans (mul_le_mul_left hfac1 _)
    calc
      (∫⁻ y : X N, ((k (x - y) ^ r * g y ^ p) ^ (1 / q) *
            (k (x - y) ^ r) ^ (1 / p')) * (g y ^ p) ^ (1 / r')) ^ q
        ≤ ((∫⁻ y : X N, k (x - y) ^ r * g y ^ p) ^ (1 / q) *
            (∫⁻ z : X N, k z ^ r) ^ (1 / p') *
            (∫⁻ y : X N, g y ^ p) ^ (1 / r')) ^ q :=
          ENNReal.rpow_le_rpow hcomb hq0.le
      _ = (∫⁻ y : X N, k (x - y) ^ r * g y ^ p) *
            (∫⁻ z : X N, k z ^ r) ^ (q / p') *
            (∫⁻ y : X N, g y ^ p) ^ (q / r') := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          congr 2 <;> ring
  -- Integrate hpt over x and use Tonelli!
  calc
    (∫⁻ x : X N, (∫⁻ y : X N, k (x - y) * g y) ^ q)
      ≤ ∫⁻ x : X N, (∫⁻ y : X N, k (x - y) ^ r * g y ^ p) *
          (∫⁻ z : X N, k z ^ r) ^ (q / p') *
          (∫⁻ y : X N, g y ^ p) ^ (q / r') := lintegral_mono hpt
    _ = (∫⁻ x : X N, ∫⁻ y : X N, k (x - y) ^ r * g y ^ p) *
          (∫⁻ z : X N, k z ^ r) ^ (q / p') *
          (∫⁻ y : X N, g y ^ p) ^ (q / r') := by
        rw [lintegral_mul_const _ (Measurable.mul_const _ _),
          lintegral_mul_const _ _]
        · exact ((hk.comp (measurable_fst.sub measurable_snd)).pow_const r |>.mul
            ((hg.comp measurable_snd).pow_const p)).lintegral_prod_right'
        · exact ((hk.comp (measurable_fst.sub measurable_snd)).pow_const r |>.mul
            ((hg.comp measurable_snd).pow_const p)).lintegral_prod_right'
    _ = (∫⁻ z : X N, k z ^ r) * (∫⁻ y : X N, g y ^ p) *
          (∫⁻ z : X N, k z ^ r) ^ (q / p') *
          (∫⁻ y : X N, g y ^ p) ^ (q / r') := by
        congr 2
        rw [lintegral_lintegral_swap ((hk.comp (measurable_fst.sub measurable_snd)).pow_const r |>.mul
          ((hg.comp measurable_snd).pow_const p)).aemeasurable]
        have hinner : ∀ y : X N, (∫⁻ x : X N, k (x - y) ^ r * g y ^ p) =
            (∫⁻ z : X N, k z ^ r) * g y ^ p := by
          intro y
          have hm1 : Measurable (fun x : X N => k (x - y) ^ r) :=
            (hk.comp (measurable_id.sub measurable_const)).pow_const r
          rw [lintegral_mul_const _ hm1]
          congr 1
          have hm := measurePreserving_sub_right (volume : Measure (X N)) y
          exact hm.lintegral_comp (hk.pow_const r)
        simp_rw [hinner]
        rw [lintegral_const_mul _ (hg.pow_const p)]
    _ = (∫⁻ z : X N, k z ^ r) ^ (q / r) * (∫⁻ y : X N, g y ^ p) ^ (q / p) := by
        have hk_exp : (1 : ℝ) + q / p' = q / r := by
          have := congrArg (q * ·) h1
          field_simp [hq0.ne', hr0.ne', (show 0 < p' by linarith).ne'] at this ⊢
          linarith
        have hg_exp : (1 : ℝ) + q / r' = q / p := by
          have h2 : 1 / q + 1 / r' = 1 / p := by
            have := hrr'.inv_add_inv_eq_one
            simp only [one_div] at hpqr ⊢
            linarith
          have := congrArg (q * ·) h2
          field_simp [hq0.ne', hp0.ne', (show 0 < r' by linarith).ne'] at this ⊢
          linarith
        calc
          (∫⁻ z : X N, k z ^ r) * (∫⁻ y : X N, g y ^ p) *
              (∫⁻ z : X N, k z ^ r) ^ (q / p') *
              (∫⁻ y : X N, g y ^ p) ^ (q / r')
            = ((∫⁻ z : X N, k z ^ r) ^ (1 : ℝ) * (∫⁻ z : X N, k z ^ r) ^ (q / p')) *
                ((∫⁻ y : X N, g y ^ p) ^ (1 : ℝ) * (∫⁻ y : X N, g y ^ p) ^ (q / r')) := by
              simp only [ENNReal.rpow_one]; ring
          _ = (∫⁻ z : X N, k z ^ r) ^ ((1 : ℝ) + q / p') *
                (∫⁻ y : X N, g y ^ p) ^ ((1 : ℝ) + q / r') := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
                ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
          _ = _ := by rw [hk_exp, hg_exp]

/-- `L^∞` bound on `K * |v|` and hence `|v x| ≤ M_∞ * ρ(x)^(1/2)` a.e. -/
lemma eigen_v_le_const_sqrt_rho {N : ℕ} {α : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hαb : α < bound N (4 / 3)) (hα4 : α < (N : ℝ) / 4)
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u)
    {S : TF046S.Schur N} (hSA : S.A = TF046S.weighted α (Wnorm N α (4 / 3) 4 u))
    {f : TF046.L N} (hf : S.operator f = f) :
    let W := Wnorm N α (4 / 3) 4 u
    let v : X N → ℝ := fun x => Real.sqrt (W x) * f x
    ∃ M_inf : ℝ, 0 < M_inf ∧ ∀ᵐ x ∂volume, |v x| ≤ M_inf * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) := by
  intro W v
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb bound_le_N
  obtain ⟨hv_int, hveq, hvabs⟩ := eigen_v_integrable hN hα hαb hα4 hu hSA hf
  obtain ⟨CW, hCW, hWle_rho⟩ := Wnorm_le_rho_pow hN hp hp2 hq hα hαb hu
  obtain ⟨KW, hKW, hWdec⟩ := Wnorm_decay_half_N hN hα hαb hu
  have hWpos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  have hWcont : Continuous W := Wnorm_continuous hN hp hp2 hq hα hαb hu
  have hWmeas : Measurable W := hWcont.measurable
  have hWle_KW : ∀ x, W x ≤ KW := fun x => by
    have h1 : (1 + ‖x‖) ^ (-((N : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
    nlinarith [hWdec x, hKW]
  -- Choose measurable representative g0 of |v| in ℝ≥0∞
  let f0 : X N → ℝ := f
  have hf0_meas : Measurable f0 := (Lp.stronglyMeasurable f).measurable
  have hf0_ae : f =ᵐ[volume] f0 := Filter.EventuallyEq.rfl
  let g : X N → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sqrt (W x) * |f0 x|)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (hWmeas.sqrt.mul hf0_meas.abs)
  have hg_ae : ∀ᵐ x ∂volume, g x = ENNReal.ofReal |v x| := by
    filter_upwards [hf0_ae] with x hx
    dsimp only [g, v]
    rw [← hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- Split K = K_near (‖z‖ ≤ 1) + K_far (‖z‖ > 1)
  let B1 : Set (X N) := {z : X N | ‖z‖ ≤ 1}
  have hB1 : MeasurableSet B1 := measurableSet_le measurable_norm measurable_const
  let kn : X N → ℝ≥0∞ := B1.indicator (fun z => ENNReal.ofReal (K N α z))
  have hkn_meas : Measurable kn :=
    (ENNReal.measurable_ofReal.comp (TF046S.riesz_meas N α)).indicator hB1
  -- Exponent r = (N - α/2) / (N - α) > 1
  set r : ℝ := ((N : ℝ) - α / 2) / ((N : ℝ) - α)
  have hr_gt : 1 < r := by
    rw [one_lt_div (sub_pos.mpr hαN)]; linarith
  have hr_pos : 0 < r := by linarith
  set δ : ℝ := 1 - 1 / r
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, div_lt_one hr_pos]; exact hr_gt
  have hkn_Lr : (∫⁻ z : X N, kn z ^ r) < ∞ := by
    have hcoeff_pos : 0 < TF046M.coeff N α := by
      unfold TF046M.coeff
      have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hpt : ∀ z : X N, kn z ^ r ≤
        B1.indicator (fun z => ENNReal.ofReal (TF046M.coeff N α ^ r) *
          ENNReal.ofReal (‖z‖ ^ ((α / 2) - (N : ℝ)))) z := by
      intro z
      by_cases hz : z ∈ B1
      · simp only [kn, Set.indicator_of_mem hz]
        rw [ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ K N α z from TF046S.riesz_pos hα hαN z) hr_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hz0 : z = 0
        · simp [hz0, K, TF046.riesz, Real.zero_rpow hr_pos.ne']
          positivity
        · have hKeq : K N α z = TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) := by
            unfold K TF046.riesz TF046M.coeff; simp [hz0]
          rw [hKeq, Real.mul_rpow hcoeff_pos.le (Real.rpow_nonneg (norm_nonneg z) _),
            ← Real.rpow_mul (norm_nonneg z)]
          have hexp : (α - (N : ℝ)) * r = α / 2 - (N : ℝ) := by
            dsimp only [r]
            field_simp [(sub_pos.mpr hαN).ne']; ring
          rw [hexp]
      · simp only [kn, Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hr_pos, le_refl]
    calc
      (∫⁻ z : X N, kn z ^ r)
        ≤ ∫⁻ z : X N, B1.indicator (fun z => ENNReal.ofReal (TF046M.coeff N α ^ r) *
            ENNReal.ofReal (‖z‖ ^ ((α / 2) - (N : ℝ)))) z := lintegral_mono hpt
      _ = ENNReal.ofReal (TF046M.coeff N α ^ r) *
            ∫⁻ z in B1, ENNReal.ofReal (‖z‖ ^ ((α / 2) - (N : ℝ))) := by
          rw [lintegral_indicator hB1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (TF046M.coeff N α ^ r) *
            ENNReal.ofReal (TF046M.area N * (1 : ℝ) ^ (α / 2) / (α / 2)) := by
          rw [lintegral_norm_rpow_Iic hN (half_pos hα) zero_lt_one]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Far bound: K_far(z) ≤ coeff N α
  have hcoeff_pos : 0 < TF046M.coeff N α := by
    unfold TF046M.coeff
    have h1 : 0 < Real.Gamma (((N : ℝ) - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  let M1 : ℝ := ∫ y : X N, |v y|
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
  let Cfar : ℝ := TF046M.coeff N α * M1
  have hCfar_nn : 0 ≤ Cfar := mul_nonneg hcoeff_pos.le hM1_nn
  -- Pointwise bound: ∀ᵐ x, g x ≤ ENNReal.ofReal (W x) * (∫⁻ y, kn (x - y) * g y + ENNReal.ofReal Cfar)
  have hK_split : ∀ z : X N, ENNReal.ofReal (K N α z) ≤ kn z + ENNReal.ofReal (TF046M.coeff N α) := by
    intro z
    by_cases hz : z ∈ B1
    · simp only [kn, Set.indicator_of_mem hz]; exact le_self_add
    · simp only [kn, Set.indicator_of_notMem hz, zero_add]
      apply ENNReal.ofReal_le_ofReal
      have hz1 : 1 < ‖z‖ := not_le.mp hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz1)
      have hKeq : K N α z = TF046M.coeff N α * ‖z‖ ^ (α - (N : ℝ)) := by
        unfold K TF046.riesz TF046M.coeff; simp [hz0]
      rw [hKeq]
      have h1 : ‖z‖ ^ (α - (N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hz1.le (by linarith)
      nlinarith [hcoeff_pos]
  have hg_step : ∀ᵐ x ∂volume, g x ≤
      ENNReal.ofReal (W x) * (∫⁻ y : X N, kn (x - y) * g y) +
      ENNReal.ofReal (W x * Cfar) := by
    filter_upwards [hg_ae, hvabs, S.A_int f] with x hgx hxv hint_x
    rw [hgx]
    have hint_v : Integrable (fun y => K N α (x - y) * |v y|) volume := by
      have h1 : (fun y => K N α (x - y) * |v y|) =
          fun y => (Real.sqrt (W x))⁻¹ * |S.A x y * f y| := by
        funext y
        rw [hSA]
        simp only [TF046S.weighted, v, K, abs_mul,
          abs_of_nonneg (TF046S.riesz_pos hα hαN _), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt (W x) ≠ 0 := (Real.sqrt_pos.mpr (hWpos x)).ne'
        field_simp [hsq]; dsimp only [W]; ring
      rw [h1]
      exact hint_x.abs.const_mul _
    have h1 : ENNReal.ofReal |v x| ≤
        ENNReal.ofReal (W x) * ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y)) * g y := by
      calc
        ENNReal.ofReal |v x|
          ≤ ENNReal.ofReal (W x * ∫ y : X N, K N α (x - y) * |v y|) := ENNReal.ofReal_le_ofReal hxv
        _ = ENNReal.ofReal (W x) * ENNReal.ofReal (∫ y : X N, K N α (x - y) * |v y|) :=
            ENNReal.ofReal_mul (hWpos x).le
        _ = ENNReal.ofReal (W x) * ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * |v y|) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_v
              (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _))]
        _ = ENNReal.ofReal (W x) * ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y)) * g y := by
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [hg_ae] with y hgy
            rw [hgy, ENNReal.ofReal_mul (TF046S.riesz_pos hα hαN _)]
    have h2 : (∫⁻ y : X N, ENNReal.ofReal (K N α (x - y)) * g y) ≤
        (∫⁻ y : X N, kn (x - y) * g y) + ENNReal.ofReal Cfar := by
      calc
        (∫⁻ y : X N, ENNReal.ofReal (K N α (x - y)) * g y)
          ≤ ∫⁻ y : X N, (kn (x - y) * g y + ENNReal.ofReal (TF046M.coeff N α) * g y) := by
            refine lintegral_mono fun y => ?_
            rw [← add_mul]
            exact mul_le_mul_left (hK_split (x - y)) _
        _ = (∫⁻ y : X N, kn (x - y) * g y) +
              ENNReal.ofReal (TF046M.coeff N α) * ∫⁻ y : X N, g y := by
            have hm1 : Measurable (fun y : X N => kn (x - y) * g y) :=
              (hkn_meas.comp (measurable_const.sub measurable_id)).mul hg_meas
            rw [lintegral_add_left hm1, lintegral_const_mul _ hg_meas]
        _ = (∫⁻ y : X N, kn (x - y) * g y) + ENNReal.ofReal Cfar := by
            congr 1
            rw [lintegral_congr_ae hg_ae,
              ← ofReal_integral_eq_lintegral_ofReal hv_int.abs (.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul hcoeff_pos.le]
    calc
      ENNReal.ofReal |v x|
        ≤ ENNReal.ofReal (W x) * ((∫⁻ y : X N, kn (x - y) * g y) + ENNReal.ofReal Cfar) :=
          h1.trans (mul_le_mul_right h2 _)
      _ = ENNReal.ofReal (W x) * (∫⁻ y : X N, kn (x - y) * g y) +
            ENNReal.ofReal (W x * Cfar) := by
          rw [mul_add, ← ENNReal.ofReal_mul (hWpos x).le]
  -- Base case: g ∈ L^2 (since g = √W |f| ≤ √KW |f| and f ∈ L²)
  have hg_L2 : (∫⁻ x : X N, g x ^ (2 : ℝ)) < ∞ := by
    have hf2 : Integrable (fun x : X N => (f x) ^ 2) volume :=
      (Lp.memLp f).integrable_sq
    have hle : (∫⁻ x : X N, g x ^ (2 : ℝ)) ≤
        ENNReal.ofReal KW * ∫⁻ x : X N, ENNReal.ofReal ((f x) ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hg_ae] with x hgx
      rw [hgx, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (v x)) (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul hKW.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [v]
      rw [Real.rpow_two, sq_abs, mul_pow, Real.sq_sqrt (hWpos x).le]
      exact mul_le_mul_of_nonneg_right (hWle_KW x) (sq_nonneg _)
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hf2 (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  -- Inductive bootstrap: for every k : ℕ with 1/2 - k * δ > 0, ∫⁻ g ^ (1 / (1/2 - k * δ)) < ∞
  have hboot : ∀ k : ℕ, 0 < (1 / 2 : ℝ) - (k : ℝ) * δ →
      (∫⁻ x : X N, g x ^ (1 / ((1 / 2 : ℝ) - (k : ℝ) * δ))) < ∞ := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hg_L2
    | succ k ih =>
      intro hk1
      have hk0 : 0 < (1 / 2 : ℝ) - (k : ℝ) * δ := by push_cast at hk1; linarith
      have hprev := ih hk0
      set p_k : ℝ := 1 / ((1 / 2 : ℝ) - (k : ℝ) * δ)
      set q_k : ℝ := 1 / ((1 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) * δ)
      have hpk_ge2 : 2 ≤ p_k := by
        dsimp only [p_k]; rw [le_div_iff₀ hk0]
        have : 0 ≤ (k : ℝ) * δ := by positivity
        linarith
      have hqk_gt2 : 2 < q_k := by
        dsimp only [q_k]; rw [lt_div_iff₀ hk1]
        have : 0 < ((k + 1 : ℕ) : ℝ) * δ := by positivity
        linarith
      have hpqr : 1 / p_k + 1 / r = 1 + 1 / q_k := by
        dsimp only [p_k, q_k, δ]
        rw [one_div_one_div, one_div_one_div]
        push_cast; ring
      have hyoung := lintegral_conv_rpow_le (p := p_k) (r := r) (q := q_k)
        (by linarith) hr_gt (by linarith) hpqr hkn_meas hg_meas
      have hconv_fin : (∫⁻ x : X N, (∫⁻ y : X N, kn (x - y) * g y) ^ q_k) < ∞ :=
        lt_of_le_of_lt hyoung (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hkn_Lr.ne)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hprev.ne))
      -- Also W * Cfar ∈ L^{q_k} since q_k > 2 ⇒ q_k * N / 2 > N
      have hW_Lq : (∫⁻ x : X N, ENNReal.ofReal (W x * Cfar) ^ q_k) < ∞ := by
        have hint_pow := integrable_one_add_norm_rpow hN (s := q_k * (N : ℝ) / 2) (by nlinarith)
        have hle : (∫⁻ x : X N, ENNReal.ofReal (W x * Cfar) ^ q_k) ≤
            ENNReal.ofReal ((KW * Cfar) ^ q_k) *
              ∫⁻ x : X N, ENNReal.ofReal ((1 + ‖x‖) ^ (-(q_k * (N : ℝ) / 2))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hWpos x).le hCfar_nn) (show 0 ≤ q_k by linarith)]
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h1x : 0 < 1 + ‖x‖ := by positivity
          calc
            (W x * Cfar) ^ q_k
              ≤ ((KW * (1 + ‖x‖) ^ (-((N : ℝ) / 2))) * Cfar) ^ q_k :=
                Real.rpow_le_rpow (mul_nonneg (hWpos x).le hCfar_nn)
                  (mul_le_mul_of_nonneg_right (hWdec x) hCfar_nn) (by linarith)
            _ = ((KW * Cfar) * (1 + ‖x‖) ^ (-((N : ℝ) / 2))) ^ q_k := by congr 1; ring
            _ = (KW * Cfar) ^ q_k * ((1 + ‖x‖) ^ (-((N : ℝ) / 2))) ^ q_k :=
                Real.mul_rpow (mul_nonneg hKW.le hCfar_nn) (Real.rpow_nonneg h1x.le _)
            _ = (KW * Cfar) ^ q_k * (1 + ‖x‖) ^ (-(q_k * (N : ℝ) / 2)) := by
                rw [← Real.rpow_mul h1x.le]; congr 2; ring
        refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
          (.of_forall fun _ => Real.rpow_nonneg (by positivity) _)]
        exact ENNReal.ofReal_lt_top
      -- Combine using (a + b)^q ≤ 2^q (a^q + b^q)
      have hpow_add : ∀ a b : ℝ≥0∞, (a + b) ^ q_k ≤
          (2 : ℝ≥0∞) ^ q_k * a ^ q_k + (2 : ℝ≥0∞) ^ q_k * b ^ q_k := fun a b => by
        have hmax : a + b ≤ 2 * max a b := by
          rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
        calc
          (a + b) ^ q_k ≤ (2 * max a b) ^ q_k := ENNReal.rpow_le_rpow hmax (by linarith)
          _ = (2 : ℝ≥0∞) ^ q_k * (max a b) ^ q_k :=
              ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
          _ ≤ (2 : ℝ≥0∞) ^ q_k * (a ^ q_k + b ^ q_k) := by
              refine mul_le_mul_right ?_ _
              rcases le_total a b with h | h
              · rw [max_eq_right h]; exact le_add_self
              · rw [max_eq_left h]; exact le_self_add
          _ = _ := mul_add _ _ _
      have hle_all : (∫⁻ x : X N, g x ^ q_k) ≤
          (2 : ℝ≥0∞) ^ q_k * ENNReal.ofReal KW ^ q_k *
            (∫⁻ x : X N, (∫⁻ y : X N, kn (x - y) * g y) ^ q_k) +
          (2 : ℝ≥0∞) ^ q_k * (∫⁻ x : X N, ENNReal.ofReal (W x * Cfar) ^ q_k) := by
        calc
          (∫⁻ x : X N, g x ^ q_k)
            ≤ ∫⁻ x : X N, ((2 : ℝ≥0∞) ^ q_k * ENNReal.ofReal KW ^ q_k *
                (∫⁻ y : X N, kn (x - y) * g y) ^ q_k +
                (2 : ℝ≥0∞) ^ q_k * ENNReal.ofReal (W x * Cfar) ^ q_k) := by
              refine lintegral_mono_ae ?_
              filter_upwards [hg_step] with x hx
              calc
                g x ^ q_k
                  ≤ (ENNReal.ofReal (W x) * (∫⁻ y : X N, kn (x - y) * g y) +
                      ENNReal.ofReal (W x * Cfar)) ^ q_k :=
                    ENNReal.rpow_le_rpow hx (by linarith)
                _ ≤ (2 : ℝ≥0∞) ^ q_k * (ENNReal.ofReal (W x) * (∫⁻ y : X N, kn (x - y) * g y)) ^ q_k +
                      (2 : ℝ≥0∞) ^ q_k * ENNReal.ofReal (W x * Cfar) ^ q_k := hpow_add _ _
                _ ≤ _ := by
                    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← mul_assoc]
                    gcongr
                    exact hWle_KW x
          _ = _ := by
              have hm2 : Measurable (fun x : X N => (2 : ℝ≥0∞) ^ q_k * ENNReal.ofReal (W x * Cfar) ^ q_k) :=
                ((ENNReal.measurable_ofReal.comp (hWmeas.mul measurable_const)).pow_const q_k).const_mul _
              rw [lintegral_add_right _ hm2,
                lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
                  (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)),
                lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
      refine lt_of_le_of_lt hle_all (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
            (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top))
          hconv_fin
      · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) hW_Lq
  -- Choose k = Nat.floor (1 / (2 * δ))? Specifically we want 0 < 1/2 - k*δ ≤ δ (so 1/(1/2 - k*δ) ≥ 1/δ = r')!
  set r' : ℝ := r / (r - 1)
  have hr'_eq : r' = 1 / δ := by
    dsimp only [r', δ]; field_simp [(sub_pos.mpr hr_gt).ne', hr_pos.ne']
  have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr_gt, by
    dsimp only [r']; field_simp [(sub_pos.mpr hr_gt).ne']; ring⟩
  have hg_Lr' : (∫⁻ x : X N, g x ^ r') < ∞ := by
    -- Pick k so that 0 < 1/2 - k * δ ≤ δ (or if 1/2 ≤ δ, k = 0 gives p = 2 ≥ r'!)
    by_cases hhalf : (1 / 2 : ℝ) ≤ δ
    · -- Then r' = 1/δ ≤ 2, so g^{r'} ≤ g + g^2
      have hr'_le2 : r' ≤ 2 := by rw [hr'_eq]; rw [div_le_iff₀ hδ_pos]; linarith
      have hr'_ge1 : 1 ≤ r' := by
        rw [hr'_eq, one_le_div hδ_pos]; dsimp only [δ]; linarith [show 0 < 1 / r by positivity]
      have hg_L1 : (∫⁻ x : X N, g x) < ∞ := by
        rw [lintegral_congr_ae hg_ae,
          ← ofReal_integral_eq_lintegral_ofReal hv_int.abs (.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_lt_top
      have hle : (∫⁻ x : X N, g x ^ r') ≤ (∫⁻ x : X N, g x) + (∫⁻ x : X N, g x ^ (2 : ℝ)) := by
        rw [← lintegral_add_left hg_meas]
        refine lintegral_mono fun x => ?_
        by_cases hx1 : g x ≤ 1
        · calc g x ^ r' = g x ^ ((1 : ℝ) + (r' - 1)) := by congr 1; ring
            _ = g x ^ (1 : ℝ) * g x ^ (r' - 1) :=
                ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)
            _ ≤ g x * 1 := by
                rw [ENNReal.rpow_one]
                exact mul_le_mul_right (ENNReal.rpow_le_one hx1 (by linarith)) _
            _ = g x := mul_one _
            _ ≤ g x + g x ^ (2 : ℝ) := le_self_add
        · push Not at hx1
          calc g x ^ r' ≤ g x ^ (2 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le hx1.le hr'_le2
            _ ≤ g x + g x ^ (2 : ℝ) := le_add_self
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hg_L1, hg_L2⟩)
    · push Not at hhalf
      -- Take k = ⌈1/(2*δ)⌉ - 1: then k*δ < 1/2 ≤ (k+1)*δ, so 0 < 1/2 - k*δ ≤ δ ⇒ r' ≤ 1/(1/2 - k*δ)
      let m : ℕ := Nat.ceil ((1 / 2 : ℝ) / δ)
      have hm_pos : 1 ≤ m := by
        have hgt : (1 : ℝ) < (1 / 2 : ℝ) / δ := (one_lt_div hδ_pos).mpr hhalf
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have h1 : (1 / 2 : ℝ) / δ ≤ (m : ℝ) := Nat.le_ceil _
          rw [h0] at h1; simp at h1; linarith)
      let k : ℕ := m - 1
      have hkm : (k : ℝ) < (1 / 2 : ℝ) / δ := by
        have hlt : k < m := Nat.sub_lt hm_pos zero_lt_one
        exact (Nat.lt_ceil).mp hlt
      have hkm1 : (1 / 2 : ℝ) / δ ≤ ((k + 1 : ℕ) : ℝ) := by
        have : k + 1 = m := Nat.sub_add_cancel hm_pos
        rw [this]; exact Nat.le_ceil _
      have hk_pos : 0 < (1 / 2 : ℝ) - (k : ℝ) * δ := by
        have := (lt_div_iff₀ hδ_pos).mp hkm; linarith
      have hk_le : (1 / 2 : ℝ) - (k : ℝ) * δ ≤ δ := by
        have := (div_le_iff₀ hδ_pos).mp hkm1; push_cast at this; linarith
      have hpk := hboot k hk_pos
      set p_k : ℝ := 1 / ((1 / 2 : ℝ) - (k : ℝ) * δ)
      have hr'_le_pk : r' ≤ p_k := by
        rw [hr'_eq]; exact one_div_le_one_div_of_le hk_pos hk_le
      have hr'_ge1 : 1 ≤ r' := by
        rw [hr'_eq, one_le_div hδ_pos]; dsimp only [δ]; linarith [show 0 < 1 / r by positivity]
      have hg_L1 : (∫⁻ x : X N, g x) < ∞ := by
        rw [lintegral_congr_ae hg_ae,
          ← ofReal_integral_eq_lintegral_ofReal hv_int.abs (.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_lt_top
      have hle : (∫⁻ x : X N, g x ^ r') ≤ (∫⁻ x : X N, g x) + (∫⁻ x : X N, g x ^ p_k) := by
        rw [← lintegral_add_left hg_meas]
        refine lintegral_mono fun x => ?_
        by_cases hx1 : g x ≤ 1
        · calc g x ^ r' = g x ^ ((1 : ℝ) + (r' - 1)) := by congr 1; ring
            _ = g x ^ (1 : ℝ) * g x ^ (r' - 1) :=
                ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)
            _ ≤ g x * 1 := by
                rw [ENNReal.rpow_one]
                exact mul_le_mul_right (ENNReal.rpow_le_one hx1 (by linarith)) _
            _ = g x := mul_one _
            _ ≤ g x + g x ^ p_k := le_self_add
        · push Not at hx1
          calc g x ^ r' ≤ g x ^ p_k := ENNReal.rpow_le_rpow_of_exponent_le hx1.le hr'_le_pk
            _ ≤ g x + g x ^ p_k := le_add_self
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hg_L1, hpk⟩)
  -- Now Hölder gives a uniform L^∞ bound on ∫⁻ y, kn (x - y) * g y!
  let B_near : ℝ≥0∞ := (∫⁻ z : X N, kn z ^ r) ^ (1 / r) * (∫⁻ y : X N, g y ^ r') ^ (1 / r')
  have hB_near_lt : B_near < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hkn_Lr.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hg_Lr'.ne)
  have hconv_le : ∀ x : X N, (∫⁻ y : X N, kn (x - y) * g y) ≤ B_near := by
    intro x
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrr'
      (f := fun y => kn (x - y)) (g := g)
      (hkn_meas.comp (measurable_const.sub measurable_id)).aemeasurable hg_meas.aemeasurable
    have hshift : (∫⁻ y : X N, kn (x - y) ^ r) = ∫⁻ z : X N, kn z ^ r := by
      have hm := Measure.measurePreserving_sub_left (volume : Measure (X N)) x
      exact hm.lintegral_comp (hkn_meas.pow_const r)
    simpa only [B_near, hshift, Pi.mul_apply] using hH
  let M_inf : ℝ := CW * (B_near.toReal + Cfar + 1)
  have hM_inf : 0 < M_inf := mul_pos hCW (by positivity)
  refine ⟨M_inf, hM_inf, ?_⟩
  filter_upwards [hg_ae, hg_step] with x hgx hxstep
  have h1 : ENNReal.ofReal |v x| ≤ ENNReal.ofReal (W x * (B_near.toReal + Cfar + 1)) := by
    rw [← hgx]
    calc
      g x ≤ ENNReal.ofReal (W x) * (∫⁻ y : X N, kn (x - y) * g y) + ENNReal.ofReal (W x * Cfar) := hxstep
      _ ≤ ENNReal.ofReal (W x) * B_near + ENNReal.ofReal (W x * Cfar) := by
          gcongr; exact hconv_le x
      _ = ENNReal.ofReal (W x * B_near.toReal) + ENNReal.ofReal (W x * Cfar) := by
          congr 1
          rw [ENNReal.ofReal_mul (hWpos x).le, ENNReal.ofReal_toReal hB_near_lt.ne]
      _ = ENNReal.ofReal (W x * (B_near.toReal + Cfar)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (hWpos x).le ENNReal.toReal_nonneg)
            (mul_nonneg (hWpos x).le hCfar_nn)]; congr 1; ring
      _ ≤ ENNReal.ofReal (W x * (B_near.toReal + Cfar + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [hWpos x]
  have h2 : |v x| ≤ W x * (B_near.toReal + Cfar + 1) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hWpos x).le (by linarith [ENNReal.toReal_nonneg (a := B_near)]))).mp h1
  have hexp : (2 : ℝ) - 2 / (4 / 3 : ℝ) = (1 : ℝ) / 2 := by norm_num
  have hWx : W x ≤ CW * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) := by
    simpa only [hexp] using hWle_rho x
  calc
    |v x| ≤ W x * (B_near.toReal + Cfar + 1) := h2
    _ ≤ (CW * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2)) * (B_near.toReal + Cfar + 1) :=
        mul_le_mul_of_nonneg_right hWx (by positivity)
    _ = M_inf * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) := by dsimp only [M_inf]; ring

/-! ### Part 2: Scaling-difference orthogonality (`eigen_orthogonality`) -/

private lemma rpow_half_taylor_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |a ^ ((1 : ℝ) / 2) - b ^ ((1 : ℝ) / 2) -
        ((1 : ℝ) / 2) * b ^ (-(1 : ℝ) / 2) * (a - b)| ≤
      (b - a) ^ 2 / (2 * b ^ ((3 : ℝ) / 2)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hsqa : a ^ ((1 : ℝ) / 2) = Real.sqrt a := (Real.sqrt_eq_rpow a).symm
  have hsqb : b ^ ((1 : ℝ) / 2) = Real.sqrt b := (Real.sqrt_eq_rpow b).symm
  have hinvb : b ^ (-(1 : ℝ) / 2) = (Real.sqrt b)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hb.le, hsqb]
  have hb32 : b ^ ((3 : ℝ) / 2) = b * Real.sqrt b := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hb, Real.rpow_one, hsqb]
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [hsqa, hsqb, hinvb, hb32]
  have hid : Real.sqrt a - Real.sqrt b - (1 / 2 : ℝ) * (Real.sqrt b)⁻¹ * (a - b) =
      -((Real.sqrt b - Real.sqrt a) ^ 2 / (2 * Real.sqrt b)) := by
    have hdiff : a - b = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by rw [ha_sq, hb_sq]
    rw [hdiff]
    field_simp [hsb_pos.ne']
    ring
  rw [hid, abs_neg, abs_of_nonneg (by positivity)]
  have hmul : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
    nlinarith [ha_sq, hb_sq]
  have hsum : Real.sqrt b ≤ Real.sqrt b + Real.sqrt a := by linarith
  have hle_diff : Real.sqrt b - Real.sqrt a ≤ (b - a) / Real.sqrt b := by
    rw [le_div_iff₀ hsb_pos]
    have hnn : 0 ≤ Real.sqrt b - Real.sqrt a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
    nlinarith [hmul, hsum]
  have hsq_le : (Real.sqrt b - Real.sqrt a) ^ 2 ≤ ((b - a) / Real.sqrt b) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hab)) hle_diff 2
  calc
    (Real.sqrt b - Real.sqrt a) ^ 2 / (2 * Real.sqrt b)
      ≤ ((b - a) / Real.sqrt b) ^ 2 / (2 * Real.sqrt b) :=
        div_le_div_of_nonneg_right hsq_le (by positivity)
    _ = (b - a) ^ 2 / (2 * (b * Real.sqrt b)) := by
        rw [div_pow, hb_sq]; ring

private def ballVol (N : ℕ) : ℝ :=
  Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1)

private lemma ballVol_pos (N : ℕ) : 0 < ballVol N := by
  unfold ballVol
  have : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma volume_closedBall_eq {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : X N) R) = ENNReal.ofReal (ballVol N * R ^ N) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_closedBall, ENNReal.ofReal_mul (ballVol_pos N).le,
    ENNReal.ofReal_pow hR]
  simp only [ballVol, Fintype.card_fin]
  have hpi : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [hpi, ENNReal.ofReal_div_of_pos (Real.Gamma_pos_of_pos (by positivity)), mul_comm]

private lemma pot_smul_eq {N : ℕ} {α : ℝ} (_hN : 2 ≤ N) (_hα : 0 < α) (_hαN : α < (N : ℝ))
    {u : X N → ℝ} {t : ℝ} (ht : 0 < t) (x : X N) :
    pot N α (4 / 3) 4 u (t • x) =
      t ^ α * ∫ y : X N, K N α (x - y) * TF046Ann.ρ (4 / 3) 4 u (t • y) := by
  unfold pot
  have hchg : (∫ y : X N, K N α (t • x - y) * TF046Ann.ρ (4 / 3) 4 u y) =
      t ^ (N : ℝ) * ∫ y : X N, K N α (t • x - t • y) * TF046Ann.ρ (4 / 3) 4 u (t • y) := by
    have h1 := Measure.integral_comp_smul (volume : Measure (X N))
      (fun y : X N => K N α (t • x - y) * TF046Ann.ρ (4 / 3) 4 u y) t
    have hdim : Module.finrank ℝ (X N) = N := by simp [X]
    rw [hdim] at h1
    have h2 : |(t ^ N)⁻¹| = t ^ (-(N : ℝ)) := by
      rw [abs_inv, abs_of_pos (pow_pos ht N), ← Real.rpow_natCast t N, ← Real.rpow_neg ht.le]
    have h3 : (∫ y : X N, K N α (t • x - t • y) * TF046Ann.ρ (4 / 3) 4 u (t • y)) =
        t ^ (-(N : ℝ)) * ∫ y : X N, K N α (t • x - y) * TF046Ann.ρ (4 / 3) 4 u y := by
      simpa [smul_eq_mul, h2] using h1
    rw [h3, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hchg]
  have hKscale : ∀ y : X N, K N α (t • x - t • y) = t ^ (α - (N : ℝ)) * K N α (x - y) := by
    intro y
    rw [← smul_sub]
    unfold K TF046.riesz
    by_cases hxy : x - y = 0
    · simp [hxy]
    · have htxy : t • (x - y) ≠ 0 := smul_ne_zero ht.ne' hxy
      simp only [hxy, htxy, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        Real.mul_rpow ht.le (norm_nonneg _)]
      ring
  simp_rw [hKscale, mul_assoc]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc, ← Real.rpow_add ht]
  congr 2; ring

private lemma radial_antitone_tail_tendsto_zero {N : ℕ} (hN : 2 ≤ N)
    {ρ : X N → ℝ} (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ volume)
    (hρ_mono : ∀ {x y : X N}, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      (∫ x in {x : X N | R < ‖x‖}, ρ x) < ε ∧
      ∀ x : X N, ‖x‖ = R → ρ x * (ballVol N * R ^ N) < ε := by
  intro ε hε
  -- For any R > 0 and x with ‖x‖ = R, ρ x * vol({R/2 < ‖y‖ ≤ R}) ≤ ∫_{R/2 < ‖y‖} ρ y
  -- Since vol({R/2 < ‖y‖ ≤ R}) = ballVol N * (1 - 2^(-N)) * R^N ≥ (1/2) * ballVol N * R^N
  have htail : Tendsto (fun R : ℝ => ∫ x in {x : X N | R < ‖x‖}, ρ x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => ∫ x : X N, ({x : X N | R < ‖x‖}).indicator ρ x) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : X N, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ρ x) ?_ ?_ hρ_int ?_
      · exact Eventually.of_forall fun R =>
          hρ_int.aestronglyMeasurable.indicator
            (measurableSet_lt measurable_const measurable_norm)
      · exact Eventually.of_forall fun R => Eventually.of_forall fun x => by
          by_cases hx : x ∈ {y : X N | R < ‖y‖}
          · simp [Set.indicator_of_mem hx, abs_of_pos (hρ_pos x)]
          · simp [Set.indicator_of_notMem hx, (hρ_pos x).le]
      · refine Eventually.of_forall fun x => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ‖x‖] with R hR
        have hx : x ∉ {y : X N | R < ‖y‖} := by simp; linarith
        simp [Set.indicator_of_notMem hx]
    simpa [integral_indicator (measurableSet_lt measurable_const measurable_norm)] using h1
  have hsmall := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
  rcases hsmall with ⟨R0, hR0⟩
  let R : ℝ := max (2 * max R0 1) 2
  have hR_pos : 0 < R := by positivity
  have hR_ge : R0 ≤ R := by
    have : R0 ≤ max R0 1 := le_max_left _ _
    have : 2 * max R0 1 ≤ R := le_max_left _ _
    linarith [le_max_right R0 1]
  have hR2_ge : R0 ≤ R / 2 := by
    have : R0 ≤ max R0 1 := le_max_left _ _
    have : 2 * max R0 1 ≤ R := le_max_left _ _
    linarith
  have htail_R : (∫ x in {x : X N | R < ‖x‖}, ρ x) < ε := by
    have h1 := hR0 R hR_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      (measurableSet_lt measurable_const measurable_norm) fun x _ => (hρ_pos x).le)] at h1
    linarith
  refine ⟨R, hR_pos, htail_R, fun x hx => ?_⟩
  have htail_R2 : (∫ y in {y : X N | R / 2 < ‖y‖}, ρ y) < ε / 2 := by
    have h1 := hR0 (R / 2) hR2_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      (measurableSet_lt measurable_const measurable_norm) fun y _ => (hρ_pos y).le)] at h1
    exact h1
  -- Annulus A = {R/2 < ‖y‖ ≤ R} ⊆ {R/2 < ‖y‖}
  let A : Set (X N) := {y : X N | R / 2 < ‖y‖ ∧ ‖y‖ ≤ R}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hA_sub : A ⊆ {y : X N | R / 2 < ‖y‖} := fun _ h => h.1
  have hA_vol : (volume A).toReal = ballVol N * (R ^ N - (R / 2) ^ N) := by
    have hdisj : Disjoint (Metric.closedBall (0 : X N) (R / 2)) A := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      simp only [Metric.mem_closedBall, dist_zero_right] at hy1
      linarith [hy2.1]
    have hunion : Metric.closedBall (0 : X N) (R / 2) ∪ A = Metric.closedBall (0 : X N) R := by
      ext y
      simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right, A, Set.mem_setOf_eq]
      constructor
      · rintro (h | ⟨_, h⟩); linarith; exact h
      · intro h; by_cases h2 : ‖y‖ ≤ R / 2; exact Or.inl h2; exact Or.inr ⟨by linarith, h⟩
    have hmeas_add : volume (Metric.closedBall (0 : X N) (R / 2)) + volume A =
        volume (Metric.closedBall (0 : X N) R) := by
      rw [← measure_union hdisj hA_meas, hunion]
    have hvol_R : volume (Metric.closedBall (0 : X N) R) = ENNReal.ofReal (ballVol N * R ^ N) :=
      volume_closedBall_eq hN hR_pos.le
    have hvol_R2 : volume (Metric.closedBall (0 : X N) (R / 2)) = ENNReal.ofReal (ballVol N * (R / 2) ^ N) :=
      volume_closedBall_eq hN (by positivity)
    have hA_fin : volume A ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume) (show A ⊆ Metric.closedBall 0 R from fun y hy => by
        simp [Metric.mem_closedBall, dist_zero_right, hy.2]))
      rw [hvol_R]; exact ENNReal.ofReal_ne_top
    have hto := congrArg ENNReal.toReal hmeas_add
    rw [ENNReal.toReal_add (by rw [hvol_R2]; exact ENNReal.ofReal_ne_top) hA_fin,
      hvol_R, hvol_R2,
      ENNReal.toReal_ofReal (mul_nonneg (ballVol_pos N).le (pow_nonneg hR_pos.le N)),
      ENNReal.toReal_ofReal (mul_nonneg (ballVol_pos N).le (pow_nonneg (by positivity) N))] at hto
    linarith
  have hhalf_vol : (1 / 2 : ℝ) * (ballVol N * R ^ N) ≤ (volume A).toReal := by
    rw [hA_vol]
    have hpow : (R / 2) ^ N ≤ (1 / 2 : ℝ) * R ^ N := by
      rw [div_pow]
      have h2N : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_nonneg hR_pos.le N]
    have hbv : 0 ≤ ballVol N := (ballVol_pos N).le
    nlinarith
  have hint_lower : ρ x * (volume A).toReal ≤ ∫ y in A, ρ y := by
    have hA_lt : volume A < ∞ := by
      refine lt_of_le_of_lt (measure_mono (μ := volume) (show A ⊆ Metric.closedBall 0 R from fun y hy => by
        simp [Metric.mem_closedBall, dist_zero_right, hy.2])) ?_
      rw [volume_closedBall_eq hN hR_pos.le]; exact ENNReal.ofReal_lt_top
    have h1 : (∫ _ in A, ρ x) ≤ ∫ y in A, ρ y := by
      refine setIntegral_mono_on (integrableOn_const (hs := hA_lt.ne))
        hρ_int.integrableOn hA_meas fun y hy => ?_
      exact hρ_mono (by linarith [hy.2, hx])
    simpa [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] using h1
  have hint_mono : (∫ y in A, ρ y) ≤ ∫ y in {y : X N | R / 2 < ‖y‖}, ρ y :=
    setIntegral_mono_set hρ_int.integrableOn (Eventually.of_forall fun y => (hρ_pos y).le)
      (Eventually.of_forall hA_sub)
  have hprod : (1 / 2 : ℝ) * (ρ x * (ballVol N * R ^ N)) ≤
      ∫ y in {y : X N | R / 2 < ‖y‖}, ρ y := by
    nlinarith [hρ_pos x, hhalf_vol, hint_lower, hint_mono]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Main orthogonality theorem for TF-048**:
    Every eigenfunction `S.operator f = f` satisfies the positive-weight orthogonality
    `∫ (θ/2 · ρ^{1/2} + 2(1-θ) · ρ^2) · v = 0`, proved via `t → 1⁺` spatial scaling
    differences without requiring `C¹` regularity of `u`. -/
theorem eigen_orthogonality {N : ℕ} {α : ℝ} (hN : 2 ≤ N)
    (hα : 0 < α) (hαb : α < bound N (4 / 3)) (hα4 : α < (N : ℝ) / 4)
    {u : X N → ℝ} (hu : actual N α (4 / 3) 4 u)
    {S : TF046S.Schur N}
    (hSA : S.A = TF046S.weighted α (Wnorm N α (4 / 3) 4 u))
    {f : TF046.L N} (hf : S.operator f = f) :
    let v : X N → ℝ := fun x => Real.sqrt (Wnorm N α (4 / 3) 4 u x) * f x
    (∫ x : X N,
      (TF046Ann.θ N (4 / 3) 4 α * ((1 : ℝ) / 2) * (TF046Ann.ρ (4 / 3) 4 u x) ^ ((1 : ℝ) / 2) +
        (1 - TF046Ann.θ N (4 / 3) 4 α) * 2 * (TF046Ann.ρ (4 / 3) 4 u x) ^ (2 : ℝ)) * v x) = 0 := by
  intro v
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hp2 : (4 / 3 : ℝ) < 2 := by norm_num
  have hq : 2 * (4 / 3 : ℝ) < 4 := by norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hαN : α < (N : ℝ) := hαb.trans_le bound_le_N
  set ρ : X N → ℝ := TF046Ann.ρ (4 / 3) 4 u
  set W : X N → ℝ := Wnorm N α (4 / 3) 4 u
  set C : ℝ := Cval N α (4 / 3) 4 u
  set θ : ℝ := TF046Ann.θ N (4 / 3) 4 α
  have hC_pos : 0 < C := actual_Cval_pos hN hp hp2 hq hα hαb hu
  have hθ_eq : θ = 1 / 2 + 3 * α / (2 * (N : ℝ)) := by
    dsimp only [θ, TF046Ann.θ]; field_simp [hNpos.ne']; ring
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  have hθ_lt1 : θ < 1 := by
    rw [hθ_eq]
    have : 3 * α / (2 * (N : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hρ_pos : ∀ x, 0 < ρ x := actual_rho_pos hN hp hp2 hq hu
  have hρ_cont : Continuous ρ := actual_rho_cont hN hp hp2 hq hu
  have hρ_int : Integrable ρ volume := actual_rho_integrable hN hp hp2 hq hα hαb hu
  have hρ_mono : ∀ {x y : X N}, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x :=
    fun hxy => actual_rho_mono hN hp hp2 hq hu hxy
  have hρ_le0 : ∀ x : X N, ρ x ≤ ρ 0 := fun x => hρ_mono (by simp)
  have hWpos : ∀ x, 0 < W x := Wnorm_pos hN hp hp2 hq hα hαb hu
  obtain ⟨hv_int, hveq, _⟩ := eigen_v_integrable hN hα hαb hα4 hu hSA hf
  obtain ⟨M_inf, hM_inf, hv_bound⟩ := eigen_v_le_const_sqrt_rho hN hα hαb hα4 hu hSA hf
  -- Define g(r) = C * (θ * r^(1/2) + (1-θ) * r^2) and g'(r) = C * (θ/2 * r^(-1/2) + 2(1-θ) * r)
  let g : ℝ → ℝ := fun r => C * (θ * r ^ ((1 : ℝ) / 2) + (1 - θ) * r ^ (2 : ℝ))
  let g' : ℝ → ℝ := fun r => C * (θ * ((1 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) + (1 - θ) * 2 * r)
  have hg_el : ∀ x : X N, g (ρ x) = pot N α (4 / 3) 4 u x := by
    intro x
    have hel := actual_pot_euler hN hp hp2 hq hα hαb hu x
    dsimp only [g, C, θ, ρ]
    rw [hel]
    have h1 : (2 : ℝ) / (4 / 3) - 1 = (1 : ℝ) / 2 := by norm_num
    have h2 : (4 : ℝ) / (4 / 3) - 1 = 2 := by norm_num
    rw [h1, h2]
  have hg'_W : ∀ x : X N, g' (ρ x) = (W x)⁻¹ := by
    intro x
    dsimp only [g', W, Wnorm, C, θ, ρ]
    rw [inv_inv]
    have h1 : (2 : ℝ) / (4 / 3) - 1 = (1 : ℝ) / 2 := by norm_num
    have h2 : (2 : ℝ) / (4 / 3) - 2 = -(1 : ℝ) / 2 := by norm_num
    have h3 : (4 : ℝ) / (4 / 3) - 1 = 2 := by norm_num
    have h4 : (4 : ℝ) / (4 / 3) - 2 = 1 := by norm_num
    rw [h1, h2, h3, h4, Real.rpow_one]
  have hKv_eq : ∀ᵐ x ∂volume, (∫ y : X N, K N α (x - y) * v y) = g' (ρ x) * v x := by
    filter_upwards [hveq] with x hx
    rw [hg'_W x]
    have hWne : W x ≠ 0 := (hWpos x).ne'
    have h1 : (W x)⁻¹ * v x = (W x)⁻¹ * (W x * ∫ y : X N, K N α (x - y) * v y) :=
      congrArg ((W x)⁻¹ * ·) hx
    have h2 : (W x)⁻¹ * (W x * ∫ y : X N, K N α (x - y) * v y) = ∫ y : X N, K N α (x - y) * v y := by
      rw [← mul_assoc, inv_mul_cancel₀ hWne, one_mul]
    rw [h2] at h1
    exact h1.symm
  -- Integrability of (x, y) ↦ K(x - y) * ρ(t • y) * v(x) for any t ≥ 1 (enables Fubini!)
  have hFub : ∀ t : ℝ, 1 ≤ t →
      (∫ x : X N, (∫ y : X N, K N α (x - y) * ρ (t • y)) * v x) =
        ∫ y : X N, ρ (t • y) * g' (ρ y) * v y := by
    intro t ht
    have hρt_le : ∀ y : X N, ρ (t • y) ≤ ρ y := fun y =>
      hρ_mono (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; nlinarith [norm_nonneg y])
    have hprod_int : Integrable (fun p : X N × X N => K N α (p.1 - p.2) * ρ (t • p.2) * v p.1)
        (volume.prod volume) := by
      have hK_m : Measurable (fun p : X N × X N => K N α (p.1 - p.2)) :=
        (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
      have hρ_m : Measurable (fun p : X N × X N => ρ (t • p.2)) :=
        (hρ_cont.comp (continuous_const_smul t)).measurable.comp measurable_snd
      have hmeas : AEStronglyMeasurable
          (fun p : X N × X N => K N α (p.1 - p.2) * ρ (t • p.2) * v p.1) (volume.prod volume) :=
        ((hK_m.aestronglyMeasurable.mul hρ_m.aestronglyMeasurable).mul
          (hv_int.aestronglyMeasurable.comp_fst))
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hmeas_n : AEMeasurable
          (fun a : X N × X N => ENNReal.ofReal ‖K N α (a.1 - a.2) * ρ (t • a.2) * v a.1‖)
          (volume.prod volume) :=
        ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable.norm
      rw [MeasureTheory.lintegral_prod _ hmeas_n]
      -- Bound inner lintegral over y by g(ρ 0) * |v x|
      have hinner : ∀ x : X N, (∫⁻ y : X N, ENNReal.ofReal ‖K N α (x - y) * ρ (t • y) * v x‖) ≤
          ENNReal.ofReal (g (ρ 0)) * ENNReal.ofReal |v x| := by
        intro x
        have hpot_int : Integrable (fun y : X N => K N α (x - y) * ρ y) volume := by
          by_contra hnot
          have h0 : pot N α (4 / 3) 4 u x = 0 := integral_undef hnot
          have hpos : 0 < pot N α (4 / 3) 4 u x := by
            rw [← hg_el x]; dsimp only [g]
            exact mul_pos hC_pos (add_pos
              (mul_pos hθ_pos (Real.rpow_pos_of_pos (hρ_pos x) _))
              (mul_pos (sub_pos.mpr hθ_lt1) (Real.rpow_pos_of_pos (hρ_pos x) _)))
          linarith
        have hKρ_m : Measurable (fun y : X N => ENNReal.ofReal (K N α (x - y) * ρ y)) :=
          ENNReal.measurable_ofReal.comp
            (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul hρ_cont.measurable)
        calc
          (∫⁻ y : X N, ENNReal.ofReal ‖K N α (x - y) * ρ (t • y) * v x‖)
            ≤ ∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * ρ y) * ENNReal.ofReal |v x| := by
              refine lintegral_mono fun y => ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (TF046S.riesz_pos hα hαN _) (hρ_pos y).le)]
              apply ENNReal.ofReal_le_ofReal
              rw [Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (TF046S.riesz_pos hα hαN _), abs_of_pos (hρ_pos (t • y))]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hρt_le y) (TF046S.riesz_pos hα hαN _)) (abs_nonneg _)
          _ = (∫⁻ y : X N, ENNReal.ofReal (K N α (x - y) * ρ y)) * ENNReal.ofReal |v x| :=
              lintegral_mul_const _ hKρ_m
          _ = ENNReal.ofReal (pot N α (4 / 3) 4 u x) * ENNReal.ofReal |v x| := by
              rw [← ofReal_integral_eq_lintegral_ofReal hpot_int
                (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (hρ_pos y).le)]
              rfl
          _ ≤ ENNReal.ofReal (g (ρ 0)) * ENNReal.ofReal |v x| := by
              rw [← hg_el x]
              gcongr
              dsimp only [g]
              have h1 : (ρ x) ^ ((1 : ℝ) / 2) ≤ (ρ 0) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (hρ_pos x).le (hρ_le0 x) (by norm_num)
              have h2 : (ρ x) ^ (2 : ℝ) ≤ (ρ 0) ^ (2 : ℝ) :=
                Real.rpow_le_rpow (hρ_pos x).le (hρ_le0 x) (by norm_num)
              have h1m : θ * (ρ x) ^ ((1 : ℝ) / 2) ≤ θ * (ρ 0) ^ ((1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left h1 hθ_pos.le
              have h2m : (1 - θ) * (ρ x) ^ (2 : ℝ) ≤ (1 - θ) * (ρ 0) ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ_lt1.le)
              exact mul_le_mul_of_nonneg_left (add_le_add h1m h2m) hC_pos.le
      calc
        (∫⁻ x : X N, ∫⁻ y : X N, ENNReal.ofReal ‖K N α (x - y) * ρ (t • y) * v x‖)
          ≤ ∫⁻ x : X N, ENNReal.ofReal (g (ρ 0)) * ENNReal.ofReal |v x| := lintegral_mono hinner
        _ = ENNReal.ofReal (g (ρ 0)) * ∫⁻ x : X N, ENNReal.ofReal |v x| :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
            rw [← ofReal_integral_eq_lintegral_ofReal hv_int.abs (.of_forall fun _ => abs_nonneg _)]
            exact ENNReal.ofReal_lt_top)
    calc
      (∫ x : X N, (∫ y : X N, K N α (x - y) * ρ (t • y)) * v x)
        = ∫ x : X N, ∫ y : X N, K N α (x - y) * ρ (t • y) * v x := by
          congr 1; funext x; rw [← MeasureTheory.integral_mul_const]
      _ = ∫ y : X N, ∫ x : X N, K N α (x - y) * ρ (t • y) * v x :=
          MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ y : X N, ρ (t • y) * ∫ x : X N, K N α (y - x) * v x := by
          congr 1; funext y
          have hsym : ∀ x : X N, K N α (x - y) * ρ (t • y) * v x =
              ρ (t • y) * (K N α (y - x) * v x) := fun x => by
            have hKsym : K N α (x - y) = K N α (y - x) := by
              unfold K TF046.riesz
              have h1 : (x - y = 0) ↔ (y - x = 0) := by rw [sub_eq_zero, sub_eq_zero, eq_comm]
              have h2 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
              by_cases h0 : x - y = 0
              · simp [h0, h1.mp h0]
              · simp [h0, mt h1.mpr h0, h2]
            rw [hKsym]; ring
          simp_rw [hsym]
          rw [MeasureTheory.integral_const_mul]
      _ = ∫ y : X N, ρ (t • y) * (g' (ρ y) * v y) := by
          refine integral_congr_ae ?_
          filter_upwards [hKv_eq] with y hy
          rw [hy]
      _ = ∫ y : X N, ρ (t • y) * g' (ρ y) * v y := by
          congr 1; funext y; ring
  have hg'_meas : Measurable (fun x : X N => g' (ρ x)) := by
    have h1 : Measurable (fun x : X N => (ρ x) ^ (-(1 : ℝ) / 2)) := hρ_cont.measurable.pow_const _
    have h2 : Measurable (fun x : X N => θ * ((1 : ℝ) / 2) * (ρ x) ^ (-(1 : ℝ) / 2) + (1 - θ) * 2 * ρ x) :=
      (measurable_const.mul h1).add (measurable_const.mul hρ_cont.measurable)
    exact measurable_const.mul h2
  have hg_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → g a ≤ g b := by
    intro a b ha hab
    dsimp only [g]
    have h1 : a ^ ((1 : ℝ) / 2) ≤ b ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow ha.le hab (by norm_num)
    have h2 : a ^ (2 : ℝ) ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow ha.le hab (by norm_num)
    have h3 : θ * a ^ ((1 : ℝ) / 2) + (1 - θ) * a ^ (2 : ℝ) ≤
        θ * b ^ ((1 : ℝ) / 2) + (1 - θ) * b ^ (2 : ℝ) := by
      gcongr
    exact mul_le_mul_of_nonneg_left h3 hC_pos.le
  -- Integrability of the dominant bound for RHS and LHS
  have hrhs_dom : Integrable (fun x : X N => ρ x * g' (ρ x) * |v x|) volume := by
    have hCdom : 0 ≤ C * M_inf * (θ * (1 / 2) + (1 - θ) * 2 * (ρ 0) ^ ((3 : ℝ) / 2)) := by
      have := hρ_pos 0; positivity
    refine (hρ_int.const_mul (C * M_inf * (θ * (1 / 2) + (1 - θ) * 2 * (ρ 0) ^ ((3 : ℝ) / 2)))).mono' ?_ ?_
    · exact ((hρ_cont.measurable.mul hg'_meas).aestronglyMeasurable.mul hv_int.abs.aestronglyMeasurable)
    · filter_upwards [hv_bound] with x hvx
      have hρx := hρ_pos x
      have hg'nn : 0 ≤ g' (ρ x) := by dsimp only [g']; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hρx.le hg'nn) (abs_nonneg _))]
      have h1 : ρ x * g' (ρ x) =
          C * (θ * (1 / 2) * (ρ x) ^ ((1 : ℝ) / 2) + (1 - θ) * 2 * (ρ x) ^ (2 : ℝ)) := by
        dsimp only [g']
        have hr1 : ρ x * (ρ x) ^ (-(1 : ℝ) / 2) = (ρ x) ^ ((1 : ℝ) / 2) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (ρ x)]
          rw [← Real.rpow_add hρx]; congr 1; norm_num
        have hr2 : ρ x * ρ x = (ρ x) ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq]
        calc
          ρ x * (C * (θ * (1 / 2) * (ρ x) ^ (-(1 : ℝ) / 2) + (1 - θ) * 2 * ρ x))
            = C * (θ * (1 / 2) * (ρ x * (ρ x) ^ (-(1 : ℝ) / 2)) + (1 - θ) * 2 * (ρ x * ρ x)) := by ring
          _ = _ := by rw [hr1, hr2]
      rw [h1]
      have hmul : C * (θ * (1 / 2) * (ρ x) ^ ((1 : ℝ) / 2) + (1 - θ) * 2 * (ρ x) ^ (2 : ℝ)) * |v x| ≤
          C * (θ * (1 / 2) * (ρ x) ^ ((1 : ℝ) / 2) + (1 - θ) * 2 * (ρ x) ^ (2 : ℝ)) *
            (M_inf * (ρ x) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hvx (by positivity)
      have hr_a : (ρ x) ^ ((1 : ℝ) / 2) * (ρ x) ^ ((1 : ℝ) / 2) = ρ x := by
        rw [← Real.rpow_add hρx]; norm_num
      have hr_b : (ρ x) ^ (2 : ℝ) * (ρ x) ^ ((1 : ℝ) / 2) = (ρ x) ^ ((3 : ℝ) / 2) * ρ x := by
        rw [← Real.rpow_add hρx]
        conv_rhs => arg 2; rw [← Real.rpow_one (ρ x)]
        rw [← Real.rpow_add hρx]; congr 1; norm_num
      have hr_c : (ρ x) ^ ((3 : ℝ) / 2) ≤ (ρ 0) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hρx.le (hρ_le0 x) (by norm_num)
      calc
        C * (θ * (1 / 2) * (ρ x) ^ ((1 : ℝ) / 2) + (1 - θ) * 2 * (ρ x) ^ (2 : ℝ)) * |v x|
          ≤ C * M_inf * (θ * (1 / 2) * ((ρ x) ^ ((1 : ℝ) / 2) * (ρ x) ^ ((1 : ℝ) / 2)) +
              (1 - θ) * 2 * ((ρ x) ^ (2 : ℝ) * (ρ x) ^ ((1 : ℝ) / 2))) := by linarith [hmul]
        _ = C * M_inf * (θ * (1 / 2) + (1 - θ) * 2 * (ρ x) ^ ((3 : ℝ) / 2)) * ρ x := by
            rw [hr_a, hr_b]; ring
        _ ≤ C * M_inf * (θ * (1 / 2) + (1 - θ) * 2 * (ρ 0) ^ ((3 : ℝ) / 2)) * ρ x := by
            gcongr
  -- Exact identity for every t > 1:
  -- ∫ (g(ρ(t•x)) - g(ρ x) - g'(ρ x) * (ρ(t•x) - ρ x)) * v x = (t^α - 1) * ∫ ρ(t•x) * g'(ρ x) * v x
  have hident : ∀ t : ℝ, 1 < t →
      (∫ x : X N, (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x) =
        (t ^ α - 1) * ∫ x : X N, ρ (t • x) * g' (ρ x) * v x := by
    intro t ht
    have hρt_le : ∀ x : X N, ρ (t • x) ≤ ρ x := fun x =>
      hρ_mono (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [norm_nonneg x])
    have hg_int : Integrable (fun x : X N => g (ρ x) * v x) volume := by
      refine (hv_int.abs.const_mul (g (ρ 0))).mono'
        (((hρ_cont.measurable.pow_const _ |>.const_mul θ |>.add
          (hρ_cont.measurable.pow_const _ |>.const_mul (1 - θ)) |>.const_mul C).aestronglyMeasurable).mul
          hv_int.aestronglyMeasurable)
        (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp only [g]; have := hρ_pos x; positivity)]
      exact mul_le_mul_of_nonneg_right (hg_mono (hρ_pos x) (hρ_le0 x)) (abs_nonneg _)
    have hgt_int : Integrable (fun x : X N => g (ρ (t • x)) * v x) volume := by
      have hρt_cont : Continuous (fun x : X N => ρ (t • x)) := hρ_cont.comp (continuous_const_smul t)
      refine (hv_int.abs.const_mul (g (ρ 0))).mono'
        (((hρt_cont.measurable.pow_const _ |>.const_mul θ |>.add
          (hρt_cont.measurable.pow_const _ |>.const_mul (1 - θ)) |>.const_mul C).aestronglyMeasurable).mul
          hv_int.aestronglyMeasurable)
        (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by dsimp only [g]; have := hρ_pos (t • x); positivity)]
      exact mul_le_mul_of_nonneg_right (hg_mono (hρ_pos _) (hρ_le0 _)) (abs_nonneg _)
    have hrt_int : Integrable (fun x : X N => ρ (t • x) * g' (ρ x) * v x) volume := by
      refine hrhs_dom.mono' ?_ (.of_forall fun x => ?_)
      · exact (((hρ_cont.comp (continuous_const_smul t)).measurable.mul hg'_meas).aestronglyMeasurable.mul
          hv_int.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (hρ_pos (t • x)), abs_of_nonneg (by dsimp only [g']; have := hρ_pos x; positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hρt_le x) (by dsimp only [g']; have := hρ_pos x; positivity))
          (abs_nonneg _)
    have hr1_int : Integrable (fun x : X N => ρ x * g' (ρ x) * v x) volume := by
      refine hrhs_dom.mono' ?_ (.of_forall fun x => ?_)
      · exact ((hρ_cont.measurable.mul hg'_meas).aestronglyMeasurable.mul hv_int.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (hρ_pos x), abs_of_nonneg (by dsimp only [g']; have := hρ_pos x; positivity)]
    have hgt_eq : (∫ x : X N, g (ρ (t • x)) * v x) =
        t ^ α * ∫ y : X N, ρ (t • y) * g' (ρ y) * v y := by
      have hpt : ∀ x : X N, g (ρ (t • x)) * v x =
          t ^ α * ((∫ y : X N, K N α (x - y) * ρ (t • y)) * v x) := fun x => by
        rw [hg_el (t • x), pot_smul_eq hN hα hαN (by linarith) x]; ring
      simp_rw [hpt]
      rw [MeasureTheory.integral_const_mul, hFub t ht.le]
    have hg1_eq : (∫ x : X N, g (ρ x) * v x) = ∫ y : X N, ρ y * g' (ρ y) * v y := by
      have h1 := hFub 1 le_rfl
      simp only [one_smul] at h1
      simpa only [hg_el, pot] using h1
    have hlin : (fun x : X N => (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x) =
        fun x => (g (ρ (t • x)) * v x - g (ρ x) * v x) -
          (ρ (t • x) * g' (ρ x) * v x - ρ x * g' (ρ x) * v x) := by
      funext x; ring
    have hsub1 := integral_sub (hgt_int.sub hg_int) (hrt_int.sub hr1_int)
    have hsub2 := integral_sub hgt_int hg_int
    have hsub3 := integral_sub hrt_int hr1_int
    simp only [Pi.sub_apply] at hsub1 hsub2 hsub3
    rw [hlin, hsub1, hsub2, hsub3, hgt_eq, hg1_eq]
    ring
  -- Step A: RHS / (t - 1) → α * ∫ ρ * g'(ρ) * v as t → 1⁺
  let I_val : ℝ := ∫ x : X N, ρ x * g' (ρ x) * v x
  have hRHS_lim : Tendsto (fun t : ℝ => ((t ^ α - 1) / (t - 1)) * ∫ x : X N, ρ (t • x) * g' (ρ x) * v x)
      (𝓝[>] (1 : ℝ)) (𝓝 (α * I_val)) := by
    have hpow_lim : Tendsto (fun t : ℝ => (t ^ α - 1) / (t - 1)) (𝓝[>] (1 : ℝ)) (𝓝 α) := by
      have hd : HasDerivAt (fun t : ℝ => t ^ α) (α * (1 : ℝ) ^ (α - 1)) 1 :=
        Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      simp only [Real.one_rpow, mul_one] at hd
      have h2 := hd.tendsto_slope.mono_left
        (nhdsWithin_mono 1 (show Set.Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ from
          fun t (ht : 1 < t) => Set.mem_compl_singleton_iff.mpr ht.ne'))
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      simp [slope_def_field, Real.one_rpow, div_eq_inv_mul]
    have hint_lim : Tendsto (fun t : ℝ => ∫ x : X N, ρ (t • x) * g' (ρ x) * v x)
        (𝓝[>] (1 : ℝ)) (𝓝 I_val) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ρ x * g' (ρ x) * |v x|) ?_ ?_ hrhs_dom ?_
      · exact Eventually.of_forall fun t =>
          (((hρ_cont.comp (continuous_const_smul t)).measurable.mul hg'_meas).aestronglyMeasurable.mul
            hv_int.aestronglyMeasurable)
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
        refine Eventually.of_forall fun x => ?_
        have hρt_le : ρ (t • x) ≤ ρ x :=
          hρ_mono (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [norm_nonneg x])
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (hρ_pos (t • x)), abs_of_nonneg (by dsimp only [g']; have := hρ_pos x; positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hρt_le (by dsimp only [g']; have := hρ_pos x; positivity))
          (abs_nonneg _)
      · refine Eventually.of_forall fun x => ?_
        have hc : ContinuousAt (fun t : ℝ => ρ (t • x) * g' (ρ x) * v x) 1 := by
          have h1 : ContinuousAt (fun t : ℝ => ρ (t • x)) 1 :=
            hρ_cont.continuousAt.comp ((continuous_id.smul continuous_const).continuousAt)
          exact (h1.mul continuousAt_const).mul continuousAt_const
        simpa [one_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hpow_lim.mul hint_lim
  -- Step B: LHS / (t - 1) → 0 as t → 1⁺
  have hLHS_lim : Tendsto (fun t : ℝ =>
      (∫ x : X N, (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x) / (t - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K_tay : ℝ := C * M_inf * (θ / 2 + (1 - θ) * (ρ 0) ^ ((3 : ℝ) / 2))
    have hK_tay : 0 < K_tay := by
      have := hρ_pos 0; positivity
    let Mρ : ℝ := ∫ x : X N, ρ x
    have hMρ_nn : 0 ≤ Mρ := integral_nonneg fun x => (hρ_pos x).le
    -- Choose ε₁ > 0 small enough
    let ε₁ : ℝ := ε / (8 * K_tay * (N : ℝ) * (Mρ + 1))
    have hε₁ : 0 < ε₁ := by positivity
    -- Choose R > 0 such that tail integral < ε₁ and ρ(x) * ballVol N * R^N < ε₁ for ‖x‖ = R
    obtain ⟨R, hR_pos, htail_R, hbd_R⟩ := radial_antitone_tail_tendsto_zero hN hρ_pos hρ_int hρ_mono ε₁ hε₁
    -- Find a point xR with ‖xR‖ = R to get m_R = ρ(xR) > 0
    let e0 : X N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let xR : X N := R • e0
    have hxR : ‖xR‖ = R := by rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hmR_pos : 0 < ρ xR := hρ_pos xR
    have hρ_ge_mR : ∀ x : X N, ‖x‖ ≤ R → ρ xR ≤ ρ x := fun x hx => hρ_mono (by linarith [hxR])
    -- Uniform continuity of ρ on compact ball {‖y‖ ≤ 2 * R}
    have huc : UniformContinuousOn ρ (Metric.closedBall (0 : X N) (2 * R)) :=
      (isCompact_closedBall (0 : X N) (2 * R)).uniformContinuousOn_of_continuous hρ_cont.continuousOn
    rcases Metric.uniformContinuousOn_iff.mp huc (ε₁ * ρ xR) (mul_pos hε₁ hmR_pos) with ⟨δ_u, hδ_u, huc_δ⟩
    -- Choose t_max > 1 close enough to 1
    -- We need: t < 2, (t - 1) * R < δ_u, (1 - t^(-N)) / (t - 1) ≤ 2 * N, (t^N - 1) / (t - 1) ≤ 2 * N
    have hlim_neg : Tendsto (fun t : ℝ => (1 - t ^ (-(N : ℝ))) / (t - 1)) (𝓝[>] (1 : ℝ)) (𝓝 (N : ℝ)) := by
      have hd : HasDerivAt (fun t : ℝ => t ^ (-(N : ℝ))) ((-(N : ℝ)) * (1 : ℝ) ^ (-(N : ℝ) - 1)) 1 :=
        Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      simp only [Real.one_rpow, mul_one] at hd
      have h1 := (hd.tendsto_slope.mono_left
        (nhdsWithin_mono 1 (show Set.Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ from
          fun t (ht : 1 < t) => Set.mem_compl_singleton_iff.mpr ht.ne'))).neg
      have h1' : Tendsto (fun t : ℝ => -slope (fun s : ℝ => s ^ (-(N : ℝ))) 1 t)
          (𝓝[>] (1 : ℝ)) (𝓝 (N : ℝ)) := by
        simpa [neg_neg] using h1
      refine h1'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      simp [slope_def_field, div_eq_inv_mul]; ring
    have hlim_pos : Tendsto (fun t : ℝ => (t ^ (N : ℝ) - 1) / (t - 1)) (𝓝[>] (1 : ℝ)) (𝓝 (N : ℝ)) := by
      have hd : HasDerivAt (fun t : ℝ => t ^ (N : ℝ)) ((N : ℝ) * (1 : ℝ) ^ ((N : ℝ) - 1)) 1 :=
        Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      simp only [Real.one_rpow, mul_one] at hd
      have h1 := hd.tendsto_slope.mono_left
        (nhdsWithin_mono 1 (show Set.Ioi (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ from
          fun t (ht : 1 < t) => Set.mem_compl_singleton_iff.mpr ht.ne'))
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      simp [slope_def_field, div_eq_inv_mul]
    have hev1 : ∀ᶠ t in 𝓝[>] (1 : ℝ), (1 - t ^ (-(N : ℝ))) / (t - 1) < 2 * (N : ℝ) :=
      hlim_neg.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ t in 𝓝[>] (1 : ℝ), (t ^ (N : ℝ) - 1) / (t - 1) < 2 * (N : ℝ) :=
      hlim_pos.eventually (gt_mem_nhds (by linarith))
    have hev3 : ∀ᶠ t in 𝓝[>] (1 : ℝ), t < min 2 (1 + δ_u / R) :=
      eventually_nhdsWithin_of_eventually_nhds
        (Iio_mem_nhds (lt_min (by norm_num) (by linarith [div_pos hδ_u hR_pos])))
    filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev3] with t (ht : 1 < t) hneg_bd hpos_bd ht_small
    have ht2 : t < 2 := lt_of_lt_of_le ht_small (min_le_left _ _)
    have htδ : (t - 1) * R < δ_u := by
      have h1 : t < 1 + δ_u / R := lt_of_lt_of_le ht_small (min_le_right _ _)
      have h2 : t - 1 < δ_u / R := by linarith
      exact (lt_div_iff₀ hR_pos).mp h2
    have htm1_pos : 0 < t - 1 := sub_pos.mpr ht
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htm1_pos]
    -- Pointwise Taylor bound for a.e. x:
    -- |(g(ρ(t•x)) - g(ρ x) - g'(ρ x)(ρ(t•x) - ρ x)) * v x| ≤ K_tay * (ρ x - ρ(t•x)) * ((ρ x - ρ(t•x)) / ρ x)
    have hpt_tay : ∀ᵐ x ∂volume,
        |(g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x| ≤
          K_tay * ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x)) := by
      filter_upwards [hv_bound] with x hvx
      have ha := hρ_pos (t • x)
      have hb := hρ_pos x
      have hab : ρ (t • x) ≤ ρ x :=
        hρ_mono (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [norm_nonneg x])
      have hrem_split : g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x) =
          C * θ * ((ρ (t • x)) ^ ((1 : ℝ) / 2) - (ρ x) ^ ((1 : ℝ) / 2) -
              ((1 : ℝ) / 2) * (ρ x) ^ (-(1 : ℝ) / 2) * (ρ (t • x) - ρ x)) +
            C * (1 - θ) * ((ρ x - ρ (t • x)) ^ 2) := by
        dsimp only [g, g']
        rw [Real.rpow_two, Real.rpow_two]
        ring
      have hhalf := rpow_half_taylor_bound ha hab
      have hrem_abs : |g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)| ≤
          C * θ * ((ρ x - ρ (t • x)) ^ 2 / (2 * (ρ x) ^ ((3 : ℝ) / 2))) +
            C * (1 - θ) * (ρ x - ρ (t • x)) ^ 2 := by
        rw [hrem_split]
        calc
          |_ + _| ≤ |C * θ * _| + |C * (1 - θ) * _| := abs_add_le _ _
          _ = C * θ * |(ρ (t • x)) ^ ((1 : ℝ) / 2) - (ρ x) ^ ((1 : ℝ) / 2) -
                  ((1 : ℝ) / 2) * (ρ x) ^ (-(1 : ℝ) / 2) * (ρ (t • x) - ρ x)| +
                C * (1 - θ) * (ρ x - ρ (t • x)) ^ 2 := by
              rw [abs_mul, abs_of_pos (mul_pos hC_pos hθ_pos),
                abs_mul, abs_of_pos (mul_pos hC_pos (sub_pos.mpr hθ_lt1)),
                abs_of_nonneg (sq_nonneg (ρ x - ρ (t • x)))]
          _ ≤ _ := by gcongr
      rw [abs_mul]
      have hmul1 : |g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)| * |v x| ≤
          (C * θ * ((ρ x - ρ (t • x)) ^ 2 / (2 * (ρ x) ^ ((3 : ℝ) / 2))) +
            C * (1 - θ) * (ρ x - ρ (t • x)) ^ 2) * (M_inf * (ρ x) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul hrem_abs hvx (abs_nonneg _) (by positivity)
      have hdiv_simp : (ρ x) ^ ((1 : ℝ) / 2) / (ρ x) ^ ((3 : ℝ) / 2) = (ρ x)⁻¹ := by
        rw [← Real.rpow_sub hb, show ((1 : ℝ) / 2 - (3 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
      have hsq_simp : (ρ x) ^ ((1 : ℝ) / 2) = (ρ x) ^ ((3 : ℝ) / 2) / ρ x := by
        rw [eq_div_iff hb.ne', ← Real.rpow_add_one hb.ne']; congr 1; norm_num
      have hpow32 : (ρ x) ^ ((3 : ℝ) / 2) ≤ (ρ 0) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hb.le (hρ_le0 x) (by norm_num)
      calc
        |g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)| * |v x|
          ≤ C * M_inf * (θ / 2 * ((ρ x - ρ (t • x)) ^ 2 * ((ρ x) ^ ((1 : ℝ) / 2) / (ρ x) ^ ((3 : ℝ) / 2))) +
              (1 - θ) * ((ρ x - ρ (t • x)) ^ 2 * (ρ x) ^ ((1 : ℝ) / 2))) := by
            have := hmul1; ring_nf at this ⊢; linarith
        _ = C * M_inf * (θ / 2 * ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x)) +
              (1 - θ) * (ρ x) ^ ((3 : ℝ) / 2) * ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x))) := by
            rw [hdiv_simp, hsq_simp]; ring
        _ ≤ K_tay * ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x)) := by
            dsimp only [K_tay]
            have hnn : 0 ≤ (ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x) :=
              mul_nonneg (sub_nonneg.mpr hab) (div_nonneg (sub_nonneg.mpr hab) hb.le)
            have hfac : θ / 2 + (1 - θ) * (ρ x) ^ ((3 : ℝ) / 2) ≤ θ / 2 + (1 - θ) * (ρ 0) ^ ((3 : ℝ) / 2) := by
              gcongr
            have hfac2 : C * M_inf * (θ / 2 + (1 - θ) * (ρ x) ^ ((3 : ℝ) / 2)) ≤
                C * M_inf * (θ / 2 + (1 - θ) * (ρ 0) ^ ((3 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
            have hrew : C * M_inf * (θ / 2 * ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x)) +
                (1 - θ) * (ρ x) ^ ((3 : ℝ) / 2) * ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x))) =
                (C * M_inf * (θ / 2 + (1 - θ) * (ρ x) ^ ((3 : ℝ) / 2))) *
                  ((ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x)) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hfac2 hnn
    -- Split into B_R = {‖x‖ ≤ R} and B_Rᶜ = {R < ‖x‖}
    let BR : Set (X N) := {x : X N | ‖x‖ ≤ R}
    have hBR_meas : MeasurableSet BR := measurableSet_le measurable_norm measurable_const
    have hρt_int : Integrable (fun x : X N => ρ (t • x)) volume :=
      hρ_int.comp_smul (by linarith : t ≠ 0)
    have hdiff_int : Integrable (fun x : X N => ρ x - ρ (t • x)) volume := hρ_int.sub hρt_int
    -- Majorize the integrand by K_tay * (ε₁ * (ρ x - ρ(t•x)) + BRᶜ.indicator (ρ - ρ_t) x)
    have hdom_pt : ∀ᵐ x ∂volume,
        |(g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x| ≤
          K_tay * (ε₁ * (ρ x - ρ (t • x)) + BRᶜ.indicator (fun y => ρ y - ρ (t • y)) x) := by
      filter_upwards [hpt_tay] with x hx
      refine hx.trans ?_
      apply mul_le_mul_of_nonneg_left _ hK_tay.le
      have ha := hρ_pos (t • x)
      have hb := hρ_pos x
      have hab : ρ (t • x) ≤ ρ x :=
        hρ_mono (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [norm_nonneg x])
      by_cases hxR : x ∈ BR
      · have hdist : dist (t • x) x < δ_u := by
          rw [dist_eq_norm, show t • x - x = (t - 1) • x by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, abs_of_pos htm1_pos]
          have : (t - 1) * ‖x‖ ≤ (t - 1) * R := mul_le_mul_of_nonneg_left hxR htm1_pos.le
          linarith
        have hx_in : x ∈ Metric.closedBall (0 : X N) (2 * R) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          have : ‖x‖ ≤ R := hxR
          linarith
        have htx_in : t • x ∈ Metric.closedBall (0 : X N) (2 * R) := by
          simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith : 0 < t)]
          have : ‖x‖ ≤ R := hxR
          nlinarith [ht2, norm_nonneg x]
        have hρdiff : |ρ (t • x) - ρ x| < ε₁ * ρ xR := by
          simpa [Real.dist_eq] using huc_δ (t • x) htx_in x hx_in hdist
        have hratio : (ρ x - ρ (t • x)) / ρ x ≤ ε₁ := by
          rw [div_le_iff₀ hb]
          have h1 : ρ x - ρ (t • x) < ε₁ * ρ xR := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hρdiff; exact hρdiff
          have h2 : ε₁ * ρ xR ≤ ε₁ * ρ x := mul_le_mul_of_nonneg_left (hρ_ge_mR x hxR) hε₁.le
          linarith
        have hmul := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hab)
        have hind_nn : 0 ≤ BRᶜ.indicator (fun y => ρ y - ρ (t • y)) x :=
          Set.indicator_nonneg (fun y _ => sub_nonneg.mpr (hρ_mono (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [norm_nonneg y]))) x
        linarith
      · have hratio : (ρ x - ρ (t • x)) / ρ x ≤ 1 := by
          rw [div_le_one hb]; linarith [ha]
        have h1 : (ρ x - ρ (t • x)) * ((ρ x - ρ (t • x)) / ρ x) ≤ ρ x - ρ (t • x) := by
          nlinarith [sub_nonneg.mpr hab, hratio]
        rw [Set.indicator_of_mem hxR]
        nlinarith [hε₁, sub_nonneg.mpr hab]
    have hdom_int : Integrable (fun x : X N =>
        K_tay * (ε₁ * (ρ x - ρ (t • x)) + BRᶜ.indicator (fun y => ρ y - ρ (t • y)) x)) volume :=
      ((hdiff_int.const_mul ε₁).add (hdiff_int.indicator hBR_meas.compl)).const_mul K_tay
    have habs_int : |∫ x : X N, (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x| ≤
        K_tay * (ε₁ * (∫ x : X N, (ρ x - ρ (t • x))) +
          ∫ x in BRᶜ, (ρ x - ρ (t • x))) := by
      have h1 : |∫ x : X N, (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x| ≤
          ∫ x : X N, |(g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x| :=
        abs_integral_le_integral_abs
      have h2 : (∫ x : X N, |(g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x|) ≤
          ∫ x : X N, K_tay * (ε₁ * (ρ x - ρ (t • x)) + BRᶜ.indicator (fun y => ρ y - ρ (t • y)) x) := by
        refine integral_mono_ae ?_ hdom_int hdom_pt
        -- integrability of |...| follows from hdom_int and hdom_pt!
        refine hdom_int.mono' ?_ ?_
        · have hρt_m : Measurable (fun x : X N => ρ (t • x)) :=
            (hρ_cont.comp (continuous_const_smul t)).measurable
          have hg_m : Measurable g := by
            have h1 : Measurable (fun r : ℝ => θ * r ^ ((1 : ℝ) / 2)) :=
              (measurable_id.pow_const ((1 : ℝ) / 2)).const_mul θ
            have h2 : Measurable (fun r : ℝ => (1 - θ) * r ^ (2 : ℝ)) :=
              (measurable_id.pow_const (2 : ℝ)).const_mul (1 - θ)
            exact (h1.add h2).const_mul C
          have hgm : Measurable (fun x : X N => g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) :=
            ((hg_m.comp hρt_m).sub (hg_m.comp hρ_cont.measurable)).sub
              (hg'_meas.mul (hρt_m.sub hρ_cont.measurable))
          exact continuous_abs.comp_aestronglyMeasurable
            (hgm.aestronglyMeasurable.mul hv_int.aestronglyMeasurable)
        · filter_upwards [hdom_pt] with x hx
          rwa [Real.norm_eq_abs, abs_abs]
      have h3 : (∫ x : X N, K_tay * (ε₁ * (ρ x - ρ (t • x)) + BRᶜ.indicator (fun y => ρ y - ρ (t • y)) x)) =
          K_tay * (ε₁ * (∫ x : X N, (ρ x - ρ (t • x))) + ∫ x in BRᶜ, (ρ x - ρ (t • x))) := by
        rw [MeasureTheory.integral_const_mul, integral_add (hdiff_int.const_mul ε₁)
          (hdiff_int.indicator hBR_meas.compl), MeasureTheory.integral_const_mul,
          integral_indicator hBR_meas.compl]
      linarith
    -- Compute ∫ (ρ x - ρ(t•x)) = (1 - t^(-N)) * Mρ
    have hglobal_diff : (∫ x : X N, (ρ x - ρ (t • x))) = (1 - t ^ (-(N : ℝ))) * Mρ := by
      rw [integral_sub hρ_int hρt_int]
      have hchg := Measure.integral_comp_smul (volume : Measure (X N)) ρ t
      have hdim : Module.finrank ℝ (X N) = N := by simp [X]
      rw [hdim] at hchg
      have h2 : |(t ^ N)⁻¹| = t ^ (-(N : ℝ)) := by
        rw [abs_inv, abs_of_pos (pow_pos (by linarith) N), ← Real.rpow_natCast t N, ← Real.rpow_neg (by linarith)]
      rw [h2] at hchg
      have h3 : (∫ x : X N, ρ (t • x)) = t ^ (-(N : ℝ)) * Mρ := by simpa [smul_eq_mul, Mρ] using hchg
      rw [h3]; ring
    -- Bound ∫_{BRᶜ} (ρ x - ρ(t•x)) ≤ (1 - t^(-N)) * ∫_{R < ‖x‖} ρ + ρ(xR) * ballVol N * R^N * (t^N - 1)
    have htail_diff : (∫ x in BRᶜ, (ρ x - ρ (t • x))) ≤
        (1 - t ^ (-(N : ℝ))) * (∫ x in {x : X N | R < ‖x‖}, ρ x) +
          (t ^ (N : ℝ) - 1) * (ρ xR * (ballVol N * R ^ N)) := by
      have hBRc_eq : BRᶜ = {x : X N | R < ‖x‖} := by ext x; simp [BR]
      rw [hBRc_eq, integral_sub hρ_int.integrableOn hρt_int.integrableOn]
      -- Change of variables on ∫_{R < ‖x‖} ρ(t•x) = t^(-N) * ∫_{t*R < ‖y‖} ρ y
      have hchg_tail : (∫ x in {x : X N | R < ‖x‖}, ρ (t • x)) =
          t ^ (-(N : ℝ)) * ∫ y in {y : X N | t * R < ‖y‖}, ρ y := by
        have ht0 : 0 < t := by linarith
        have h1 : (fun x : X N => ({x : X N | R < ‖x‖}).indicator (fun z => ρ (t • z)) x) =
            fun x => ({y : X N | t * R < ‖y‖}).indicator ρ (t • x) := by
          funext x
          by_cases hx : x ∈ {z : X N | R < ‖z‖}
          · have hx' : R < ‖x‖ := hx
            have htx : t • x ∈ {y : X N | t * R < ‖y‖} := by
              show t * R < ‖t • x‖
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
              exact mul_lt_mul_of_pos_left hx' ht0
            simp [Set.indicator_of_mem hx, Set.indicator_of_mem htx]
          · have hx' : ‖x‖ ≤ R := not_lt.mp hx
            have htx : t • x ∉ {y : X N | t * R < ‖y‖} := by
              show ¬ t * R < ‖t • x‖
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, not_lt]
              exact mul_le_mul_of_nonneg_left hx' ht0.le
            simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem htx]
        rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm), h1]
        have hchg := Measure.integral_comp_smul (volume : Measure (X N))
          (({y : X N | t * R < ‖y‖}).indicator ρ) t
        have hdim : Module.finrank ℝ (X N) = N := by simp [X]
        rw [hdim] at hchg
        have h2 : |(t ^ N)⁻¹| = t ^ (-(N : ℝ)) := by
          rw [abs_inv, abs_of_pos (pow_pos ht0 N), ← Real.rpow_natCast t N, ← Real.rpow_neg ht0.le]
        rw [h2] at hchg
        simpa [smul_eq_mul, integral_indicator (measurableSet_lt measurable_const measurable_norm)] using hchg
      rw [hchg_tail]
      -- Split {R < ‖y‖} = {R < ‖y‖ ≤ t*R} ∪ {t*R < ‖y‖}
      let S_ann : Set (X N) := {y : X N | R < ‖y‖ ∧ ‖y‖ ≤ t * R}
      have hS_meas : MeasurableSet S_ann :=
        (measurableSet_lt measurable_const measurable_norm).inter
          (measurableSet_le measurable_norm measurable_const)
      have hdisj : Disjoint S_ann {y : X N | t * R < ‖y‖} := by
        rw [Set.disjoint_left]; intro y hy1 hy2; exact not_lt.mpr hy1.2 hy2
      have hunion : S_ann ∪ {y : X N | t * R < ‖y‖} = {y : X N | R < ‖y‖} := by
        ext y
        constructor
        · rintro (⟨h, _⟩ | h); exact h; show R < ‖y‖; have : t * R < ‖y‖ := h; nlinarith [ht, hR_pos]
        · intro h; by_cases h2 : ‖y‖ ≤ t * R; exact Or.inl ⟨h, h2⟩; exact Or.inr (lt_of_not_ge h2)
      have hsplit : (∫ y in {y : X N | R < ‖y‖}, ρ y) =
          (∫ y in S_ann, ρ y) + ∫ y in {y : X N | t * R < ‖y‖}, ρ y := by
        rw [← hunion, setIntegral_union hdisj (measurableSet_lt measurable_const measurable_norm)
          hρ_int.integrableOn hρ_int.integrableOn]
      have hvol_S : (volume S_ann).toReal = (t ^ (N : ℝ) - 1) * (ballVol N * R ^ N) := by
        have hdisj2 : Disjoint (Metric.closedBall (0 : X N) R) S_ann := by
          rw [Set.disjoint_left]; intro y hy1 hy2
          simp only [Metric.mem_closedBall, dist_zero_right] at hy1; linarith [hy2.1]
        have hunion2 : Metric.closedBall (0 : X N) R ∪ S_ann = Metric.closedBall (0 : X N) (t * R) := by
          ext y
          simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right]
          constructor
          · rintro (h | ⟨_, h⟩); nlinarith [ht, hR_pos]; exact h
          · intro h; by_cases h2 : ‖y‖ ≤ R; exact Or.inl h2; exact Or.inr ⟨lt_of_not_ge h2, h⟩
        have hma : volume (Metric.closedBall (0 : X N) R) + volume S_ann =
            volume (Metric.closedBall (0 : X N) (t * R)) := by
          rw [← measure_union hdisj2 hS_meas, hunion2]
        have hv1 : volume (Metric.closedBall (0 : X N) R) = ENNReal.ofReal (ballVol N * R ^ N) :=
          volume_closedBall_eq hN hR_pos.le
        have hv2 : volume (Metric.closedBall (0 : X N) (t * R)) =
            ENNReal.ofReal (ballVol N * (t * R) ^ N) := volume_closedBall_eq hN (by positivity)
        have hS_fin : volume S_ann ≠ ∞ := ne_top_of_le_ne_top (by rw [hv2]; exact ENNReal.ofReal_ne_top)
          (measure_mono (μ := volume) fun y hy => by simp [Metric.mem_closedBall, dist_zero_right, hy.2])
        have hto := congrArg ENNReal.toReal hma
        rw [ENNReal.toReal_add (by rw [hv1]; exact ENNReal.ofReal_ne_top) hS_fin, hv1, hv2,
          ENNReal.toReal_ofReal (mul_nonneg (ballVol_pos N).le (pow_nonneg hR_pos.le N)),
          ENNReal.toReal_ofReal (mul_nonneg (ballVol_pos N).le (pow_nonneg (by positivity) N)), mul_pow,
          ← Real.rpow_natCast t N] at hto
        linarith
      have hS_le : (∫ y in S_ann, ρ y) ≤ ρ xR * (volume S_ann).toReal := by
        have hS_lt : volume S_ann < ∞ := by
          refine lt_of_le_of_lt (measure_mono (μ := volume) (show S_ann ⊆ Metric.closedBall 0 (t * R) from fun y hy => by
            simp [Metric.mem_closedBall, dist_zero_right, hy.2])) ?_
          rw [volume_closedBall_eq hN (by positivity)]; exact ENNReal.ofReal_lt_top
        have h1 : (∫ y in S_ann, ρ y) ≤ ∫ _ in S_ann, ρ xR := by
          refine setIntegral_mono_on hρ_int.integrableOn (integrableOn_const (hs := hS_lt.ne))
            hS_meas fun y hy => hρ_mono (by linarith [hy.1, hxR])
        simpa [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] using h1
      have htN_le1 : t ^ (-(N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith)
      have hS_nn : 0 ≤ ∫ y in S_ann, ρ y :=
        setIntegral_nonneg hS_meas fun y _ => (hρ_pos y).le
      rw [hvol_S] at hS_le
      nlinarith [hsplit, hS_le, htN_le1, hS_nn]
    -- Combine bounds and divide by (t - 1)
    have hdiv_le : |∫ x : X N, (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x| / (t - 1) ≤
        K_tay * (ε₁ * ((1 - t ^ (-(N : ℝ))) / (t - 1)) * Mρ +
          ((1 - t ^ (-(N : ℝ))) / (t - 1)) * (∫ x in {x : X N | R < ‖x‖}, ρ x) +
          ((t ^ (N : ℝ) - 1) / (t - 1)) * (ρ xR * (ballVol N * R ^ N))) := by
      rw [div_le_iff₀ htm1_pos]
      have h1 : K_tay * (ε₁ * (∫ x : X N, (ρ x - ρ (t • x))) + ∫ x in BRᶜ, (ρ x - ρ (t • x))) ≤
          K_tay * (ε₁ * ((1 - t ^ (-(N : ℝ))) * Mρ) +
            ((1 - t ^ (-(N : ℝ))) * (∫ x in {x : X N | R < ‖x‖}, ρ x) +
              (t ^ (N : ℝ) - 1) * (ρ xR * (ballVol N * R ^ N)))) := by
        rw [hglobal_diff]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_diff) hK_tay.le
      have h2 : K_tay * (ε₁ * ((1 - t ^ (-(N : ℝ))) / (t - 1)) * Mρ +
          ((1 - t ^ (-(N : ℝ))) / (t - 1)) * (∫ x in {x : X N | R < ‖x‖}, ρ x) +
          ((t ^ (N : ℝ) - 1) / (t - 1)) * (ρ xR * (ballVol N * R ^ N))) * (t - 1) =
          K_tay * (ε₁ * ((1 - t ^ (-(N : ℝ))) * Mρ) +
            ((1 - t ^ (-(N : ℝ))) * (∫ x in {x : X N | R < ‖x‖}, ρ x) +
              (t ^ (N : ℝ) - 1) * (ρ xR * (ballVol N * R ^ N)))) := by
        field_simp [htm1_pos.ne']; ring
      linarith [habs_int, h1, h2]
    have hbd_xR := hbd_R xR hxR
    have htail_nn : 0 ≤ ∫ x in {x : X N | R < ‖x‖}, ρ x :=
      setIntegral_nonneg (measurableSet_lt measurable_const measurable_norm) fun x _ => (hρ_pos x).le
    have hbd_nn : 0 ≤ ρ xR * (ballVol N * R ^ N) :=
      mul_nonneg (hρ_pos xR).le (mul_nonneg (ballVol_pos N).le (pow_nonneg hR_pos.le N))
    have hneg_nn : 0 ≤ (1 - t ^ (-(N : ℝ))) / (t - 1) :=
      div_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith))) htm1_pos.le
    have hpos_nn : 0 ≤ (t ^ (N : ℝ) - 1) / (t - 1) :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_rpow ht.le (by positivity))) htm1_pos.le
    have hsum_lt : ε₁ * ((1 - t ^ (-(N : ℝ))) / (t - 1)) * Mρ +
        ((1 - t ^ (-(N : ℝ))) / (t - 1)) * (∫ x in {x : X N | R < ‖x‖}, ρ x) +
        ((t ^ (N : ℝ) - 1) / (t - 1)) * (ρ xR * (ballVol N * R ^ N)) <
        6 * (N : ℝ) * ε₁ * (Mρ + 1) := by
      have hA : ε₁ * ((1 - t ^ (-(N : ℝ))) / (t - 1)) * Mρ ≤ 2 * (N : ℝ) * ε₁ * Mρ := by
        calc ε₁ * ((1 - t ^ (-(N : ℝ))) / (t - 1)) * Mρ
            ≤ ε₁ * (2 * (N : ℝ)) * Mρ := by gcongr
          _ = 2 * (N : ℝ) * ε₁ * Mρ := by ring
      have hB : ((1 - t ^ (-(N : ℝ))) / (t - 1)) * (∫ x in {x : X N | R < ‖x‖}, ρ x) < 2 * (N : ℝ) * ε₁ := by
        calc _ ≤ (2 * (N : ℝ)) * (∫ x in {x : X N | R < ‖x‖}, ρ x) := mul_le_mul_of_nonneg_right hneg_bd.le htail_nn
          _ < 2 * (N : ℝ) * ε₁ := mul_lt_mul_of_pos_left htail_R (by positivity)
      have hC : ((t ^ (N : ℝ) - 1) / (t - 1)) * (ρ xR * (ballVol N * R ^ N)) < 2 * (N : ℝ) * ε₁ := by
        calc _ ≤ (2 * (N : ℝ)) * (ρ xR * (ballVol N * R ^ N)) := mul_le_mul_of_nonneg_right hpos_bd.le hbd_nn
          _ < 2 * (N : ℝ) * ε₁ := mul_lt_mul_of_pos_left hbd_xR (by positivity)
      have h2N : 0 ≤ 4 * (N : ℝ) * ε₁ * Mρ := by positivity
      have h2N2 : 0 ≤ 2 * (N : ℝ) * ε₁ := by positivity
      linarith
    have hfinal : K_tay * (6 * (N : ℝ) * ε₁ * (Mρ + 1)) = (3 / 4 : ℝ) * ε := by
      dsimp only [ε₁]
      field_simp [hK_tay.ne', hNpos.ne', (show (0 : ℝ) < Mρ + 1 by linarith).ne']
      ring
    nlinarith [hdiv_le, hsum_lt, hfinal, hK_tay, hε]
  -- Step C: Combine via hident → α * I_val = 0 → I_val = 0 → target integral = 0
  have heq_ev : (fun t : ℝ =>
      (∫ x : X N, (g (ρ (t • x)) - g (ρ x) - g' (ρ x) * (ρ (t • x) - ρ x)) * v x) / (t - 1)) =ᶠ[𝓝[>] (1 : ℝ)]
      fun t : ℝ => ((t ^ α - 1) / (t - 1)) * ∫ x : X N, ρ (t • x) * g' (ρ x) * v x := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    rw [hident t ht, mul_div_right_comm]
  have hzero : α * I_val = 0 := tendsto_nhds_unique (hRHS_lim.congr' heq_ev.symm) hLHS_lim
  have hI_zero : I_val = 0 := (mul_eq_zero.mp hzero).resolve_left hα.ne'
  -- Rewrite I_val = C * target
  have hI_eq : I_val = C * ∫ x : X N,
      (θ * ((1 : ℝ) / 2) * (ρ x) ^ ((1 : ℝ) / 2) + (1 - θ) * 2 * (ρ x) ^ (2 : ℝ)) * v x := by
    rw [← MeasureTheory.integral_const_mul]
    dsimp only [I_val]
    congr 1; funext x
    dsimp only [g']
    have hρx := hρ_pos x
    have hr1 : ρ x * (ρ x) ^ (-(1 : ℝ) / 2) = (ρ x) ^ ((1 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (ρ x)]
      rw [← Real.rpow_add hρx]; congr 1; norm_num
    have hr2 : ρ x * ρ x = (ρ x) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    calc
      ρ x * (C * (θ * (1 / 2) * (ρ x) ^ (-(1 : ℝ) / 2) + (1 - θ) * 2 * ρ x)) * v x
        = C * ((θ * (1 / 2) * (ρ x * (ρ x) ^ (-(1 : ℝ) / 2)) + (1 - θ) * 2 * (ρ x * ρ x)) * v x) := by ring
      _ = _ := by rw [hr1, hr2]
  rw [hI_eq] at hI_zero
  exact (mul_eq_zero.mp hI_zero).resolve_left hC_pos.ne'

end TF048Smooth
end
