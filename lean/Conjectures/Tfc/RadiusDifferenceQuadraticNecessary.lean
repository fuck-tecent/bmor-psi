import Mathlib

open MeasureTheory Set Filter

namespace RadiusDiff

private theorem scalar_gain {x M : ℝ} (hx : 0 < x) (hM : 0 < M)
    (hxM : x ≤ M) (hpow : 5 ≤ x^4) :
    M⁻¹ - (M^5)⁻¹ ≤ x⁻¹ - (x^5)⁻¹ := by
  let r := x/M
  have hr0 : 0 ≤ r := div_nonneg hx.le hM.le
  have hr1 : r ≤ 1 := (div_le_one hM).2 hxM
  have hpn (n : ℕ) : r^n ≤ 1 := by simpa using pow_le_pow_left₀ hr0 hr1 n
  have hp : 0 ≤ x^4 - (1+r+r^2+r^3+r^4) := by linarith [hpn 2, hpn 3, hpn 4]
  have h := mul_nonneg (div_nonneg (sub_nonneg.mpr hr1) (by positivity : 0 ≤ x^5)) hp
  have hid : (1-r)/(x^5)*(x^4-(1+r+r^2+r^3+r^4)) =
      (x⁻¹-(x^5)⁻¹) - (M⁻¹-(M^5)⁻¹) := by
    dsimp [r]
    field_simp [hx.ne',hM.ne']
    <;> ring
  rwa [hid, sub_nonneg] at h

private theorem secant_bound (x y : ℝ)
    (hx : Real.rpow 5 (1/4:ℝ) ≤ x) (hy : Real.rpow 5 (1/4:ℝ) ≤ y)
    (hxM : x ≤ (391/200:ℝ)^2) (hyM : y ≤ (391/200:ℝ)^2) :
    (173/1000:ℝ) ≤ (x+y)*(1-((x*y)^2)⁻¹)/(x^2+x*y+y^2) := by
  let L := Real.rpow 5 (1/4:ℝ)
  let M := (391/200:ℝ)^2
  let c := (173/1000:ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have hM : 0 < M := by norm_num [M]
  have hL4 : L^4 = 5 := by
    dsimp [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have h0 (t : ℝ) (ht : t ∈ Icc L M) : 0 < t := hL.trans_le ht.1
  have hscalar (t : ℝ) (ht : t ∈ Icc L M) :
      (3/2:ℝ)*c ≤ t⁻¹ - (t^5)⁻¹ := by
    have h4 := pow_le_pow_left₀ hL.le ht.1 4
    rw [hL4] at h4
    exact (by norm_num [M,c] : 3/2*c ≤ M⁻¹-(M^5)⁻¹).trans
      (scalar_gain (h0 t ht) hM ht.2 h4)
  let F : ℝ → ℝ := fun t => t^2 + (t^2)⁻¹ - c*t^3
  have hder (t : ℝ) (ht : t ∈ Icc L M) :
      HasDerivAt F (2*t^2*(t⁻¹-(t^5)⁻¹-3/2*c)) t := by
    have ht0 := (h0 t ht).ne'
    have h1 := (hasDerivAt_id t).pow 2
    have h2 := (hasDerivAt_id t).pow 3
    have h3 := h1.inv (pow_ne_zero 2 ht0)
    convert (h1.add h3).sub (h2.const_mul c) using 1
    · rfl
    · simp only [id_eq,Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      field_simp [ht0]
      <;> ring
  have hmono : MonotoneOn F (Icc L M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc L M)
    · exact fun t ht => (hder t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hder t ht').deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hscalar t ht'))
  have ordered (u v : ℝ) (hu : u ∈ Icc L M) (hv : v ∈ Icc L M) (huv : u ≤ v) :
      c ≤ (u+v)*(1-((u*v)^2)⁻¹)/(u^2+u*v+v^2) := by
    have hu0 := h0 u hu
    have hv0 := h0 v hv
    rcases eq_or_lt_of_le huv with h | h
    · subst v
      have hf := hscalar u hu
      apply (le_div_iff₀ (by positivity)).2
      have hh := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hf)
      have hform : u^2*(u⁻¹-(u^5)⁻¹-3/2*c) = u*(1-((u*u)^2)⁻¹)-(3/2*c)*u^2 := by
        field_simp [hu0.ne']
        <;> ring
      rw [hform] at hh
      nlinarith only [hh]
    · have hf := hmono hu hv h.le
      have hf' : c*(v^3-u^3) ≤ v^2+(v^2)⁻¹-(u^2+(u^2)⁻¹) := by
        dsimp [F] at hf
        linarith only [hf]
      have hfactor : v^2+(v^2)⁻¹-(u^2+(u^2)⁻¹) =
          (v-u)*((u+v)*(1-((u*v)^2)⁻¹)) := by
        field_simp [hu0.ne',hv0.ne']
        <;> ring
      rw [hfactor, show v^3-u^3 = (v-u)*(u^2+u*v+v^2) by ring,←mul_assoc,mul_comm c (v-u),mul_assoc] at hf'
      exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_iff_of_pos_left (sub_pos.mpr h)).1 hf')
  rcases le_total x y with h | h
  · exact ordered x y ⟨hx,hxM⟩ ⟨hy,hyM⟩ h
  · have ht := ordered y x ⟨hy,hyM⟩ ⟨hx,hxM⟩ h
    convert ht using 1
    ring

end RadiusDiff

theorem Conjectures.Tfc.RadiusDifferenceQuadraticNecessary : (by
    classical
    exact
      ∀ (R : ℝ) (x y z K Tz : ℝ → ℝ),
        let I := Set.Ioo (0 : ℝ) 1
        let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict I
        let L := Real.rpow 5 (1 / 4 : ℝ)
        let M := (391 / 200 : ℝ) ^ 2
        let m := fun t => (x t + y t) * (1 - ((x t * y t) ^ 2)⁻¹) /
          (x t ^ 2 + x t * y t + y t ^ 2)
        let φ₁ := fun (t : ℝ) => t *
          (347758 - 234360 * t ^ 2 - 24444 * t ^ 4 + 113256 * t ^ 6 - 72930 * t ^ 8) / 128000
        let φ₂ := fun (t : ℝ) => t *
          (-931747 + 4047380 * t ^ 2 - 5278266 * t ^ 4 + 3083652 * t ^ 6 - 790075 * t ^ 8) / 128000
        let c := if R ≤ (43 / 50 : ℝ) then 197 / 1000 else (172 / 1000 : ℝ)
        let γ₁ := if R ≤ (43 / 50 : ℝ) then 303 / 1000 else (329 / 1000 : ℝ)
        let γ₂ := if R ≤ (43 / 50 : ℝ) then 0 else (26 / 1000 : ℝ)
        let d := fun t => m t / R - c
        let norm := ∫ t, z t ^ 2 ∂μ
        let row₁ := ∫ t, φ₁ t * z t ∂μ
        let row₂ := ∫ t, φ₂ t * z t ∂μ
        0 < R → R ≤ (917 / 1000 : ℝ) → Measurable x → Measurable y →
        (∀ t ∈ I, L ≤ x t ∧ x t ≤ M ∧ L ≤ y t ∧ y t ≤ M) →
        MeasureTheory.MemLp z 2 μ → MeasureTheory.MemLp K 2 μ →
        (∀ᵐ t ∂μ, m t / R * z t - Tz t = -K t) →
        (∫ t, Tz t * z t ∂μ) ≤ (197 / 1000 : ℝ) * norm + (303 / 1000 : ℝ) * row₁ ^ 2 →
        (∫ t, Tz t * z t ∂μ) ≤ (172 / 1000 : ℝ) * norm + (329 / 1000 : ℝ) * row₁ ^ 2 +
          (26 / 1000 : ℝ) * row₂ ^ 2 →
        (∀ t ∈ I, (1 / 250 : ℝ) < d t) ∧
        (∫ t, d t * z t ^ 2 ∂μ) + (∫ t, K t * z t ∂μ) - γ₁ * row₁ ^ 2 - γ₂ * row₂ ^ 2 ≤ 0) := by
  classical
  intro R x y z K Tz I μ L M m φ₁ φ₂ c γ₁ γ₂ d nz row₁ row₂ hR hRmax hxm hym hxy hz hK he hsmall hlarge
  have hL : 1 ≤ L := Real.one_le_rpow (by norm_num) (by norm_num)
  have hmlo (t : ℝ) (ht : t ∈ I) : (173/1000:ℝ) ≤ m t := by
    obtain ⟨hx,hxM,hy,hyM⟩ := hxy t ht
    exact RadiusDiff.secant_bound (x t) (y t) hx hy hxM hyM
  have hdlo (t : ℝ) (ht : t ∈ I) : (1/250:ℝ) < d t := by
    dsimp only [d,c]
    split_ifs with hb
    · have ht' : (201/1000:ℝ) < m t / R := by
        apply (lt_div_iff₀ hR).2
        have hh := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 201/1000)
        linarith only [hh, hmlo t ht]
      linarith only [ht']
    · have ht' : (176/1000:ℝ) < m t / R := by
        apply (lt_div_iff₀ hR).2
        have hh := mul_le_mul_of_nonneg_left hRmax (by norm_num : (0:ℝ) ≤ 176/1000)
        linarith only [hh, hmlo t ht]
      linarith only [ht']
  have hmc : Measurable m := by dsimp only [m]; fun_prop
  have hdc : Measurable d := (hmc.div_const R).sub measurable_const
  have hcn : 0 ≤ c := by dsimp only [c]; split_ifs <;> norm_num
  have hdub : ∀ᵐ t ∂μ, ‖d t‖ ≤ (2*M)/R := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) measurableSet_Ioo] with t ht
    obtain ⟨hx,hxM,hy,hyM⟩ := hxy t ht
    have hx1 : 1 ≤ x t := hL.trans hx
    have hy1 : 1 ≤ y t := hL.trans hy
    have hden : 1 ≤ x t^2 + x t*y t + y t^2 := by
      have hxs : 1 ≤ x t^2 := by nlinarith [sq_nonneg (x t-1)]
      have hnon : 0 ≤ x t*y t := mul_nonneg (by linarith) (by linarith)
      linarith [sq_nonneg (y t)]
    have hmup : m t ≤ 2*M := by
      dsimp only [m]
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
      have hp1 : (x t+y t)*(1-((x t*y t)^2)⁻¹) ≤ x t+y t := by
        calc
          _ ≤ (x t+y t)*1 := mul_le_mul_of_nonneg_left
            (sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))) (by linarith)
          _ = _ := mul_one _
      have hM0 : 0 ≤ 2*M := by dsimp only [M]; positivity
      have hp2 : 2*M ≤ (2*M)*(x t^2+x t*y t+y t^2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hM0
      exact hp1.trans ((by linarith only [hxM,hyM] : x t+y t ≤ 2*M).trans hp2)
    rw [Real.norm_of_nonneg (by linarith [hdlo t ht])]
    change m t/R-c ≤ _
    linarith [div_le_div_of_nonneg_right hmup hR.le]
  have hdz := hz.integrable_sq.bdd_mul hdc.aestronglyMeasurable hdub
  have hKz : Integrable (fun t => K t*z t) μ := hK.integrable_mul hz
  have hcz := hz.integrable_sq.const_mul c
  have hInt : (∫ t, Tz t*z t ∂μ) =
      (∫ t, d t*z t^2 ∂μ)+(∫ t, K t*z t ∂μ)+c*nz := by
    calc
      _ = ∫ t, (d t*z t^2+K t*z t)+(c*z t^2) ∂μ := by
        apply integral_congr_ae
        filter_upwards [he] with t ht
        have hT : Tz t = m t/R*z t + K t := by linarith only [ht]
        rw [hT]
        dsimp only [d]
        ring
      _ = _ := by
        have hadd : Integrable (fun t => d t*z t^2 + K t*z t) μ := hdz.add hKz
        rw [integral_add hadd hcz, integral_add hdz hKz, integral_const_mul]
  refine ⟨hdlo, ?_⟩
  by_cases hb : R ≤ (43/50:ℝ)
  · simp only [c,γ₁,γ₂,ite_eq_left hb,zero_mul,sub_zero] at hInt ⊢
    linarith only [hInt,hsmall]
  · simp only [c,γ₁,γ₂,ite_eq_right hb] at hInt ⊢
    linarith only [hInt,hlarge]
