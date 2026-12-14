import Conjectures.Tfc.Tf049

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.RadialBoundary
open scoped ENNReal

noncomputable section
namespace TF050

private lemma rpow_one_add_le_quadratic {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (htlo : -(1 / 2 : ℝ) ≤ t) (hthi : t ≤ 1 / 2) :
    (1 + t) ^ (1 + s) ≤ 1 + (1 + s) * t + 2 * s * t ^ 2 := by
  let φ : ℝ → ℝ := fun x => 1 + (1 + s) * x + 2 * s * x ^ 2 - (1 + x) ^ (1 + s)
  let φ' : ℝ → ℝ := fun x => (1 + s) + 4 * s * x - (1 + s) * (1 + x) ^ s
  let φ'' : ℝ → ℝ := fun x => 4 * s - (1 + s) * s * (1 + x) ^ (s - 1)
  have hderiv1 : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → HasDerivAt φ (φ' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 + (1 + s) * y) (1 + s) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 + s)).const_add 1
    have hsq : HasDerivAt (fun y : ℝ => 2 * s * y ^ 2) (4 * s * x) x := by
      have h1 := ((hasDerivAt_pow 2 x).const_mul (2 * s))
      convert h1 using 1
      ring
    have hrp : HasDerivAt (fun y : ℝ => (1 + y) ^ (1 + s)) ((1 + s) * (1 + x) ^ s) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 := h1.rpow_const (p := 1 + s) (Or.inl hpos.ne')
      convert h2 using 1
      have hsub : 1 + s - 1 = s := by ring
      rw [hsub]
      ring
    exact (hlin.add hsq).sub hrp
  have hderiv2 : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → HasDerivAt φ' (φ'' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith
    have hlin : HasDerivAt (fun y : ℝ => (1 + s) + 4 * s * y) (4 * s) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 * s)).const_add (1 + s)
    have hrp : HasDerivAt (fun y : ℝ => (1 + s) * (1 + y) ^ s)
        ((1 + s) * s * (1 + x) ^ (s - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 := (h1.rpow_const (p := s) (Or.inl hpos.ne')).const_mul (1 + s)
      convert h2 using 1
      ring
    exact hlin.sub hrp
  have hφ''_nn : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ φ'' x := by
    intro x hx
    have h1 : (1 / 2 : ℝ) ≤ 1 + x := by linarith [hx.1]
    have hpow1 : (1 + x) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)
    have hpow2 : (1 / 2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (1 - s) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hpow3 : (2 : ℝ) ^ (1 - s) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hpow : (1 + x) ^ (s - 1) ≤ 2 := hpow1.trans (hpow2.trans_le hpow3)
    have hpow_nn : 0 ≤ (1 + x) ^ (s - 1) := Real.rpow_nonneg (by linarith) _
    have hprod : (1 + s) * (1 + x) ^ (s - 1) ≤ 4 := by
      calc
        (1 + s) * (1 + x) ^ (s - 1) ≤ 2 * 2 :=
          mul_le_mul (by linarith) hpow hpow_nn (by norm_num)
        _ = 4 := by norm_num
    change 0 ≤ 4 * s - (1 + s) * s * (1 + x) ^ (s - 1)
    nlinarith
  have hφ'_mono : MonotoneOn φ' (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      exact (hderiv2 x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv2 x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := interior_subset hx
      rw [(hderiv2 x hx'.1).deriv]
      exact hφ''_nn x hx'
  have hφ'0 : φ' 0 = 0 := by
    simp only [φ', mul_zero, add_zero, Real.one_rpow, mul_one, sub_self]
  have hφ0 : φ 0 = 0 := by
    simp only [φ, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      Real.one_rpow, sub_self]
  have hφ_nn : 0 ≤ φ t := by
    by_cases ht0 : 0 ≤ t
    · have hmono : MonotoneOn φ (Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          exact (hderiv1 x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          exact (hderiv1 x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hx
          rw [(hderiv1 x (by linarith [hx'.1])).deriv, ← hφ'0]
          exact hφ'_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx'.1], hx'.2⟩ hx'.1
      rw [← hφ0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, hthi⟩ ht0
    · push Not at ht0
      have hanti : AntitoneOn φ (Icc (-(1 / 2 : ℝ)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          exact (hderiv1 x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          exact (hderiv1 x (interior_subset hx).1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Icc (-(1 / 2 : ℝ)) 0 := interior_subset hx
          rw [(hderiv1 x hx'.1).deriv, ← hφ'0]
          exact hφ'_mono ⟨hx'.1, by linarith [hx'.2]⟩ ⟨by norm_num, by norm_num⟩ hx'.2
      rw [← hφ0]
      exact hanti ⟨htlo, ht0.le⟩ ⟨by norm_num, le_rfl⟩ ht0.le
  linarith [show φ t = 1 + (1 + s) * t + 2 * s * t ^ 2 - (1 + t) ^ (1 + s) from rfl]

private lemma rpow_one_add_le_linear {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 ≤ t) :
    (1 + t) ^ s ≤ 1 + s * t := by
  let ψ : ℝ → ℝ := fun x => 1 + s * x - (1 + x) ^ s
  let ψ' : ℝ → ℝ := fun x => s - s * (1 + x) ^ (s - 1)
  have hderiv : ∀ x : ℝ, 0 ≤ x → HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 + s * y) s x := by
      simpa using ((hasDerivAt_id x).const_mul s).const_add 1
    have hrp : HasDerivAt (fun y : ℝ => (1 + y) ^ s) (s * (1 + x) ^ (s - 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 := h1.rpow_const (p := s) (Or.inl hpos.ne')
      convert h2 using 1
      ring
    exact hlin.sub hrp
  have hmono : MonotoneOn ψ (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      have hpow : (1 + x) ^ (s - 1) ≤ (1 : ℝ) ^ (s - 1) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
      rw [Real.one_rpow] at hpow
      change 0 ≤ s - s * (1 + x) ^ (s - 1)
      nlinarith
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, mul_zero, add_zero, Real.one_rpow, sub_self]
  have hψ_nn : 0 ≤ ψ t := by
    rw [← hψ0]
    exact hmono (mem_Ici.mpr le_rfl) ht0 ht0
  linarith [show ψ t = 1 + s * t - (1 + t) ^ s from rfl]

private lemma symm_rpow_1d_le {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ (1 + s) + (1 - t) ^ (1 + s) - 2 ≤ 8 * s * t ^ 2 := by
  by_cases hth : t ≤ 1 / 2
  · have hp := rpow_one_add_le_quadratic hs0 hs1 (by linarith : -(1 / 2 : ℝ) ≤ t) hth
    have hm := rpow_one_add_le_quadratic hs0 hs1
      (by linarith : -(1 / 2 : ℝ) ≤ -t) (by linarith : -t ≤ 1 / 2)
    have hsub : 1 + -t = 1 - t := by ring
    have hsq : (-t) ^ 2 = t ^ 2 := by ring
    rw [hsub, hsq] at hm
    have hst_nn : 0 ≤ s * t ^ 2 := by positivity
    linarith only [hp, hm, hst_nn]
  · push Not at hth
    have hlin : (1 + t) ^ s ≤ 1 + s * t := rpow_one_add_le_linear hs0 hs1 ht0
    have h1pt : (1 + t) ^ (1 + s) ≤ 1 + t + s * t + s * t ^ 2 := by
      have hpos : 0 < 1 + t := by linarith
      calc
        (1 + t) ^ (1 + s) = (1 + t) ^ (1 : ℝ) * (1 + t) ^ s := Real.rpow_add hpos 1 s
        _ = (1 + t) * (1 + t) ^ s := by rw [Real.rpow_one]
        _ ≤ (1 + t) * (1 + s * t) := mul_le_mul_of_nonneg_left hlin hpos.le
        _ = 1 + t + s * t + s * t ^ 2 := by ring
    have h1mt : (1 - t) ^ (1 + s) ≤ 1 - t := by
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · rw [sub_self, Real.zero_rpow (by linarith : (1 + s) ≠ 0)]
      · calc
          (1 - t) ^ (1 + s) ≤ (1 - t) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
          _ = 1 - t := Real.rpow_one _
    have ht_sq : t ≤ 2 * t ^ 2 := by nlinarith
    have hquad : s * t + s * t ^ 2 ≤ 8 * s * t ^ 2 := by nlinarith
    linarith only [h1pt, h1mt, hquad]

private lemma rpow_prod_le_weighted_arith {eA eB k A B : ℝ}
    (heA : 0 < eA) (heB : 0 < eB) (hsum : eA + eB = k) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ eA * B ^ eB ≤ ((eA * A / 2 + eB * B / 2) / (k / 2)) ^ k := by
  have hk_pos : 0 < k := by linarith
  let τ : ℝ := eA / k
  have hτ_pos : 0 < τ := div_pos heA hk_pos
  have h1mτ_eq : 1 - τ = eB / k := by
    unfold τ
    field_simp [hk_pos.ne']
    linarith
  have h1mτ_pos : 0 < 1 - τ := by
    rw [h1mτ_eq]
    exact div_pos heB hk_pos
  have hτ_mul : τ * k = eA := div_mul_cancel₀ eA hk_pos.ne'
  have h1mτ_mul : (1 - τ) * k = eB := by
    rw [h1mτ_eq]
    exact div_mul_cancel₀ eB hk_pos.ne'
  have hpow : (A ^ τ * B ^ (1 - τ)) ^ k = A ^ eA * B ^ eB := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB, hτ_mul, h1mτ_mul]
  have hamgm : A ^ τ * B ^ (1 - τ) ≤ τ * A + (1 - τ) * B :=
    Real.geom_mean_le_arith_mean2_weighted hτ_pos.le h1mτ_pos.le hA hB (by ring)
  have hbase : τ * A + (1 - τ) * B = (eA * A / 2 + eB * B / 2) / (k / 2) := by
    rw [h1mτ_eq]
    unfold τ
    field_simp [hk_pos.ne']
  rw [← hpow, ← hbase]
  exact Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
    hamgm hk_pos.le

private lemma lattice_pointwise_identity (a b a' b' : ℝ) :
    max a b * max a' b' + min a b * min a' b' - a * a' - b * b' =
      max (a - b) 0 * max (-(a' - b')) 0 + max (-(a - b)) 0 * max (a' - b') 0 := by
  rcases le_total a b with hab | hba <;> rcases le_total a' b' with hab' | hba'
  · rw [max_eq_right hab, min_eq_left hab, max_eq_right hab', min_eq_left hab',
      max_eq_right (sub_nonpos.mpr hab), max_eq_left (by linarith : 0 ≤ -(a - b)),
      max_eq_right (sub_nonpos.mpr hab'), max_eq_left (by linarith : 0 ≤ -(a' - b'))]
    ring
  · rw [max_eq_right hab, min_eq_left hab, max_eq_left hba', min_eq_right hba',
      max_eq_right (sub_nonpos.mpr hab), max_eq_left (by linarith : 0 ≤ -(a - b)),
      max_eq_left (sub_nonneg.mpr hba'), max_eq_right (by linarith : -(a' - b') ≤ 0)]
    ring
  · rw [max_eq_left hba, min_eq_right hba, max_eq_right hab', min_eq_left hab',
      max_eq_left (sub_nonneg.mpr hba), max_eq_right (by linarith : -(a - b) ≤ 0),
      max_eq_right (sub_nonpos.mpr hab'), max_eq_left (by linarith : 0 ≤ -(a' - b'))]
    ring
  · rw [max_eq_left hba, min_eq_right hba, max_eq_left hba', min_eq_right hba',
      max_eq_left (sub_nonneg.mpr hba), max_eq_right (by linarith : -(a - b) ≤ 0),
      max_eq_left (sub_nonneg.mpr hba'), max_eq_right (by linarith : -(a' - b') ≤ 0)]
    ring

private lemma lattice_mono_max_min {G : ℝ → ℝ} (hG : MonotoneOn G (Ici (0 : ℝ)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G (max a b) = ((G a + G b) + |G a - G b|) / 2 ∧
    G (min a b) = ((G a + G b) - |G a - G b|) / 2 := by
  rcases le_total a b with hab | hba
  · have hle : G a ≤ G b := hG ha hb hab
    rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hle)]
    constructor <;> ring
  · have hle : G b ≤ G a := hG hb ha hba
    rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hle)]
    constructor <;> ring

private lemma entropy_lipschitz {G G' : ℝ → ℝ} {H K_g : ℝ}
    (hG_mono : MonotoneOn G (Ici (0 : ℝ)))
    (hG_deriv : ∀ z : ℝ, 0 < z → HasDerivAt G (G' z) z)
    (hG'_le : ∀ z : ℝ, 0 < z → z ≤ H → G' z ≤ K_g)
    {x y : ℝ} (hx0 : 0 < x) (hxH : x ≤ H) (hy0 : 0 < y) (hyH : y ≤ H) :
    |G x - G y| ≤ K_g * |x - y| := by
  suffices h : ∀ a b : ℝ, 0 < a → a < b → b ≤ H → G b - G a ≤ K_g * (b - a) by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hle : G x ≤ G y := hG_mono hx0.le hy0.le hxy.le
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy.le)]
      simpa [neg_sub] using h x y hx0 hxy hyH
    · simp
    · have hle : G y ≤ G x := hG_mono hy0.le hx0.le hyx.le
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      exact h y x hy0 hyx hxH
  intro a b ha hab hbH
  have hcont : ContinuousOn G (Icc a b) := fun t ht =>
    (hG_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Ioo a b, HasDerivAt G (G' t) t := fun t ht =>
    hG_deriv t (by linarith [ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G G' hab hcont hd
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hval : G b - G a = G' c * (b - a) := by
    have := (eq_div_iff hba_pos.ne').mp hslope
    linarith
  rw [hval]
  exact mul_le_mul_of_nonneg_right (hG'_le c (by linarith [hc.1]) (by linarith [hc.2])) hba_pos.le

private lemma scalar_entropy_moment_bound {N : ℕ} {p q α K_g : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p) (hαhalf : α / (N : ℝ) ≤ 1 / 2)
    (hKg : 0 < K_g)
    {u₁ u₂ : TF049.X N → ℝ} (hu₁ : TF049.actual N α p q u₁) (hu₂ : TF049.actual N α p q u₂)
    (hg1 : TF046Ann.θ N p q α * (TF046Ann.ρ p q u₁ 0) ^ (2 / p - 1) +
           (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u₁ 0) ^ (q / p - 1) ≤ K_g)
    (hg2 : TF046Ann.θ N p q α * (TF046Ann.ρ p q u₂ 0) ^ (2 / p - 1) +
           (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u₂ 0) ^ (q / p - 1) ≤ K_g) :
    let params : Parameters := ⟨N, α, p, q⟩
    let w₁ := normalizedProfile params u₁
    let w₂ := normalizedProfile params u₂
    let u_vee := fun x => max (w₁ x) (w₂ x)
    let u_wedge := fun x => min (w₁ x) (w₂ x)
    let M := ∫ x, |TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x|
    momentProduct params u_vee + momentProduct params u_wedge - 2 ≤
      8 * (α / (N : ℝ)) * (K_g * M) ^ 2 := by
  dsimp only
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hp, hq]
  have hq2 : 0 < q - 2 := by linarith only [hp, hq]
  have hm_gt : 1 < 2 / p := (one_lt_div hp0).mpr hp2
  have hn_gt : 1 < q / p := by
    have h2 : 2 < q / p := (lt_div_iff₀ hp0).mpr hq
    linarith only [h2]
  let params : Parameters := ⟨N, α, p, q⟩
  have hparams : params.IsAdmissible := TF049.admissible_of_lt_bound hN hp hq hα hαb
  let a : TF049.X N → ℝ := TF046Ann.ρ p q u₁
  let b : TF049.X N → ℝ := TF046Ann.ρ p q u₂
  let a_vee : TF049.X N → ℝ := fun x => max (a x) (b x)
  let a_wedge : TF049.X N → ℝ := fun x => min (a x) (b x)
  let M : ℝ := ∫ x : TF049.X N, |a x - b x|
  obtain ⟨hs₁, -, ha_unit_m, ha_unit_n⟩ := TF049.actual_scale_length_pos hN hp hp2 hq hu₁
  obtain ⟨hs₂, -, hb_unit_m, hb_unit_n⟩ := TF049.actual_scale_length_pos hN hp hp2 hq hu₂
  have ha_pos : ∀ x, 0 < a x := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := TF049.actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := TF049.actual_rho_cont hN hp hp2 hq hu₂
  have hInt₁ : Integrable a volume := TF049.actual_rho_integrable hN hp hp2 hq hα hαb hu₁
  have hInt₂ : Integrable b volume := TF049.actual_rho_integrable hN hp hp2 hq hα hαb hu₂
  have hv_abs_int : Integrable (fun x : TF049.X N => |a x - b x|) volume := (hInt₁.sub hInt₂).abs
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let eA : ℝ := massExponent params
  let eB : ℝ := localExponent params
  have heA_pos : 0 < eA := massExponent_pos hparams
  have heB_pos : 0 < eB := localExponent_pos hparams
  let s : ℝ := α / (N : ℝ)
  let k : ℝ := 1 + s
  have hs0 : 0 < s := div_pos hα hNpos
  have hs1 : s < 1 := lt_of_le_of_lt hαhalf (by norm_num)
  have hk_pos : 0 < k := by unfold k; linarith only [hs0]
  have he_sum : eA + eB = k := by
    have hd := exponents_dilation hparams
    dsimp only [eA, eB, k, s, params] at hd ⊢
    field_simp [hNpos.ne']
    linarith only [hd]
  have hθ_eq : eA / 2 * (2 / p) = TF046Ann.θ N p q α := by
    unfold eA massExponent TF046Ann.θ
    dsimp only [params]
    field_simp [hNpos.ne', hp0.ne', hq2.ne']
  have h1mθ_eq : eB / 2 * (q / p) = 1 - TF046Ann.θ N p q α := by
    unfold eB localExponent TF046Ann.θ
    dsimp only [params]
    field_simp [hNpos.ne', hp0.ne', hq2.ne']
    ring
  have hθ_pos : 0 < TF046Ann.θ N p q α := by
    rw [← hθ_eq]
    positivity
  have h1mθ_pos : 0 < 1 - TF046Ann.θ N p q α := by
    rw [← h1mθ_eq]
    positivity
  let G : ℝ → ℝ := fun z => eA * z ^ (2 / p) / 2 + eB * z ^ (q / p) / 2
  let G' : ℝ → ℝ := fun z =>
    TF046Ann.θ N p q α * z ^ (2 / p - 1) + (1 - TF046Ann.θ N p q α) * z ^ (q / p - 1)
  have hG_nn : ∀ z : ℝ, 0 ≤ z → 0 ≤ G z := by
    intro z hz
    have h1 : 0 ≤ z ^ (2 / p) := Real.rpow_nonneg hz _
    have h2 : 0 ≤ z ^ (q / p) := Real.rpow_nonneg hz _
    unfold G
    positivity
  have hG_mono : MonotoneOn G (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    have h1 : x ^ (2 / p) ≤ y ^ (2 / p) := Real.rpow_le_rpow hx hxy (by positivity)
    have h2 : x ^ (q / p) ≤ y ^ (q / p) := Real.rpow_le_rpow hx hxy (by positivity)
    have h3 : eA * x ^ (2 / p) / 2 ≤ eA * y ^ (2 / p) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 heA_pos.le) (by norm_num)
    have h4 : eB * x ^ (q / p) / 2 ≤ eB * y ^ (q / p) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 heB_pos.le) (by norm_num)
    unfold G
    linarith only [h3, h4]
  have hG_deriv : ∀ z : ℝ, 0 < z → HasDerivAt G (G' z) z := by
    intro z hz
    have h1 : HasDerivAt (fun y : ℝ => eA * y ^ (2 / p) / 2)
        (TF046Ann.θ N p q α * z ^ (2 / p - 1)) z := by
      have hd : HasDerivAt (fun y : ℝ => eA * y ^ (2 / p) / 2)
          (eA * (1 * (2 / p) * z ^ (2 / p - 1)) / 2) z := by
        simpa only [id_eq] using
          (((hasDerivAt_id z).rpow_const (p := 2 / p) (Or.inl hz.ne')).const_mul eA).div_const 2
      have heq : TF046Ann.θ N p q α * z ^ (2 / p - 1) =
          eA * (1 * (2 / p) * z ^ (2 / p - 1)) / 2 := by
        rw [← hθ_eq]
        ring
      rwa [heq]
    have h2 : HasDerivAt (fun y : ℝ => eB * y ^ (q / p) / 2)
        ((1 - TF046Ann.θ N p q α) * z ^ (q / p - 1)) z := by
      have hd : HasDerivAt (fun y : ℝ => eB * y ^ (q / p) / 2)
          (eB * (1 * (q / p) * z ^ (q / p - 1)) / 2) z := by
        simpa only [id_eq] using
          (((hasDerivAt_id z).rpow_const (p := q / p) (Or.inl hz.ne')).const_mul eB).div_const 2
      have heq : (1 - TF046Ann.θ N p q α) * z ^ (q / p - 1) =
          eB * (1 * (q / p) * z ^ (q / p - 1)) / 2 := by
        rw [← h1mθ_eq]
        ring
      rwa [heq]
    exact h1.add h2
  let H : ℝ := max (a 0) (b 0)
  have hG'_H : G' H ≤ K_g := by
    rcases le_total (a 0) (b 0) with h | h
    · rw [show H = b 0 from max_eq_right h]
      exact hg2
    · rw [show H = a 0 from max_eq_left h]
      exact hg1
  have hG'_le : ∀ z : ℝ, 0 < z → z ≤ H → G' z ≤ K_g := by
    intro z hz hzH
    have h1 : z ^ (2 / p - 1) ≤ H ^ (2 / p - 1) :=
      Real.rpow_le_rpow hz.le hzH (sub_nonneg.mpr hm_gt.le)
    have h2 : z ^ (q / p - 1) ≤ H ^ (q / p - 1) :=
      Real.rpow_le_rpow hz.le hzH (sub_nonneg.mpr hn_gt.le)
    have h3 : G' z ≤ G' H := by
      unfold G'
      have ha' := mul_le_mul_of_nonneg_left h1 hθ_pos.le
      have hb' := mul_le_mul_of_nonneg_left h2 h1mθ_pos.le
      linarith only [ha', hb']
    exact h3.trans hG'_H
  have ha_le_H : ∀ x : TF049.X N, a x ≤ H := fun x =>
    (TF049.actual_rho_mono hN hp hp2 hq hu₁ (x := 0) (y := x)
      (by rw [norm_zero]; exact norm_nonneg x)).trans (le_max_left _ _)
  have hb_le_H : ∀ x : TF049.X N, b x ≤ H := fun x =>
    (TF049.actual_rho_mono hN hp hp2 hq hu₂ (x := 0) (y := x)
      (by rw [norm_zero]; exact norm_nonneg x)).trans (le_max_right _ _)
  have ha_m_int : Integrable (fun x : TF049.X N => (a x) ^ (2 / p)) volume :=
    integrable_of_integral_eq_one ha_unit_m
  have hb_m_int : Integrable (fun x : TF049.X N => (b x) ^ (2 / p)) volume :=
    integrable_of_integral_eq_one hb_unit_m
  have ha_n_int : Integrable (fun x : TF049.X N => (a x) ^ (q / p)) volume :=
    integrable_of_integral_eq_one ha_unit_n
  have hb_n_int : Integrable (fun x : TF049.X N => (b x) ^ (q / p)) volume :=
    integrable_of_integral_eq_one hb_unit_n
  have hGa_int : Integrable (fun x : TF049.X N => G (a x)) volume :=
    ((ha_m_int.const_mul eA).div_const 2).add ((ha_n_int.const_mul eB).div_const 2)
  have hGb_int : Integrable (fun x : TF049.X N => G (b x)) volume :=
    ((hb_m_int.const_mul eA).div_const 2).add ((hb_n_int.const_mul eB).div_const 2)
  have hsum_G_int : Integrable (fun x : TF049.X N => G (a x) + G (b x)) volume :=
    hGa_int.add hGb_int
  have hdiff_G_int : Integrable (fun x : TF049.X N => |G (a x) - G (b x)|) volume :=
    (hGa_int.sub hGb_int).abs
  let G₀ : ℝ := k / 2
  have hG₀_pos : 0 < G₀ := by unfold G₀; linarith only [hk_pos]
  have hG₀_half : (1 / 2 : ℝ) ≤ G₀ := by unfold G₀ k; linarith only [hs0]
  have hGa_val : (∫ x : TF049.X N, G (a x)) = G₀ := by
    unfold G
    rw [integral_add ((ha_m_int.const_mul eA).div_const 2) ((ha_n_int.const_mul eB).div_const 2),
      integral_div, integral_div, integral_const_mul, integral_const_mul,
      ha_unit_m, ha_unit_n]
    unfold G₀
    linarith only [he_sum]
  have hGb_val : (∫ x : TF049.X N, G (b x)) = G₀ := by
    unfold G
    rw [integral_add ((hb_m_int.const_mul eA).div_const 2) ((hb_n_int.const_mul eB).div_const 2),
      integral_div, integral_div, integral_const_mul, integral_const_mul,
      hb_unit_m, hb_unit_n]
    unfold G₀
    linarith only [he_sum]
  let ΔG : ℝ := (1 / 2) * ∫ x : TF049.X N, |G (a x) - G (b x)|
  have hΔG_nn : 0 ≤ ΔG :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  have hGvee_val : (∫ x : TF049.X N, G (a_vee x)) = G₀ + ΔG := by
    have hcongr : (fun x : TF049.X N => G (a_vee x)) =
        fun x : TF049.X N => ((G (a x) + G (b x)) + |G (a x) - G (b x)|) / 2 := funext fun x =>
      (lattice_mono_max_min hG_mono (ha_pos x).le (hb_pos x).le).1
    rw [hcongr, integral_div, integral_add hsum_G_int hdiff_G_int,
      integral_add hGa_int hGb_int, hGa_val, hGb_val]
    unfold ΔG
    ring
  have hGwedge_val : (∫ x : TF049.X N, G (a_wedge x)) = G₀ - ΔG := by
    have hcongr : (fun x : TF049.X N => G (a_wedge x)) =
        fun x : TF049.X N => ((G (a x) + G (b x)) - |G (a x) - G (b x)|) / 2 := funext fun x =>
      (lattice_mono_max_min hG_mono (ha_pos x).le (hb_pos x).le).2
    rw [hcongr, integral_div, integral_sub hsum_G_int hdiff_G_int,
      integral_add hGa_int hGb_int, hGa_val, hGb_val]
    unfold ΔG
    ring
  have hΔG_le_G₀ : ΔG ≤ G₀ := by
    have hnn : 0 ≤ ∫ x : TF049.X N, G (a_wedge x) :=
      integral_nonneg fun x => hG_nn _ (lt_min (ha_pos x) (hb_pos x)).le
    linarith only [hGwedge_val, hnn]
  have hΔG_le_M : ΔG ≤ (K_g / 2) * M := by
    have hint : (∫ x : TF049.X N, |G (a x) - G (b x)|) ≤ K_g * M := by
      unfold M
      rw [← integral_const_mul]
      exact integral_mono hdiff_G_int (hv_abs_int.const_mul K_g) fun x =>
        entropy_lipschitz hG_mono hG_deriv hG'_le (ha_pos x) (ha_le_H x) (hb_pos x) (hb_le_H x)
    unfold ΔG
    linarith only [hint]
  let t : ℝ := ΔG / G₀
  have ht0 : 0 ≤ t := div_nonneg hΔG_nn hG₀_pos.le
  have ht1 : t ≤ 1 := (div_le_one hG₀_pos).mpr hΔG_le_G₀
  have ht_le_KM : t ≤ K_g * M := by
    rw [div_le_iff₀ hG₀_pos]
    have h1 := mul_le_mul_of_nonneg_left hG₀_half (mul_nonneg hKg.le hM_nn)
    linarith only [hΔG_le_M, h1]
  -- Relate massL2 and localLq of u_vee, u_wedge to integrals of G
  let w₁ : TF049.X N → ℝ := normalizedProfile params u₁
  let w₂ : TF049.X N → ℝ := normalizedProfile params u₂
  let u_vee : TF049.X N → ℝ := fun x => max (w₁ x) (w₂ x)
  let u_wedge : TF049.X N → ℝ := fun x => min (w₁ x) (w₂ x)
  have hw₁_eq : ∀ x, w₁ x = TF046Ann.scale q u₁ * u₁ (TF046Ann.length q u₁ • x) :=
    TF046Ann.norm_eq hu₁.2.2.1
  have hw₂_eq : ∀ x, w₂ x = TF046Ann.scale q u₂ * u₂ (TF046Ann.length q u₂ • x) :=
    TF046Ann.norm_eq hu₂.2.2.1
  have hw₁_pos : ∀ x, 0 < w₁ x := fun x => by
    rw [hw₁_eq x]; exact mul_pos hs₁ (hu₁.2.2.1 _)
  have hw₂_pos : ∀ x, 0 < w₂ x := fun x => by
    rw [hw₂_eq x]; exact mul_pos hs₂ (hu₂.2.2.1 _)
  have hu_vee_pos : ∀ x, 0 < u_vee x := fun x => lt_max_of_lt_left (hw₁_pos x)
  have hu_wedge_pos : ∀ x, 0 < u_wedge x := fun x => lt_min (hw₁_pos x) (hw₂_pos x)
  have hvee_pow_eq : ∀ (r : ℝ) (x : TF049.X N), (u_vee x) ^ r = (a_vee x) ^ (r / p) := by
    intro r x
    have h1 : (u_vee x) ^ p = a_vee x := by
      unfold u_vee a_vee a b
      rw [show TF046Ann.ρ p q u₁ x = (w₁ x) ^ p from by rw [hw₁_eq x]; rfl,
        show TF046Ann.ρ p q u₂ x = (w₂ x) ^ p from by rw [hw₂_eq x]; rfl]
      rcases le_total (w₁ x) (w₂ x) with h | h
      · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (hw₁_pos x).le h hp0.le)]
      · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (hw₂_pos x).le h hp0.le)]
    rw [← h1, ← Real.rpow_mul (hu_vee_pos x).le, mul_div_cancel₀ r hp0.ne']
  have hwedge_pow_eq : ∀ (r : ℝ) (x : TF049.X N), (u_wedge x) ^ r = (a_wedge x) ^ (r / p) := by
    intro r x
    have h1 : (u_wedge x) ^ p = a_wedge x := by
      unfold u_wedge a_wedge a b
      rw [show TF046Ann.ρ p q u₁ x = (w₁ x) ^ p from by rw [hw₁_eq x]; rfl,
        show TF046Ann.ρ p q u₂ x = (w₂ x) ^ p from by rw [hw₂_eq x]; rfl]
      rcases le_total (w₁ x) (w₂ x) with h | h
      · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow (hw₁_pos x).le h hp0.le)]
      · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow (hw₂_pos x).le h hp0.le)]
    rw [← h1, ← Real.rpow_mul (hu_wedge_pos x).le, mul_div_cancel₀ r hp0.ne']
  have hpow_vee_int : ∀ {j : ℝ}, 0 < j →
      Integrable (fun x : TF049.X N => (a x) ^ j) volume →
      Integrable (fun x : TF049.X N => (b x) ^ j) volume →
      Integrable (fun x : TF049.X N => (a_vee x) ^ j) volume := by
    intro j hj hia hib
    refine (hia.add hib).mono'
      ((ha_cont.max hb_cont).rpow_const fun x =>
        Or.inl (lt_max_of_lt_left (ha_pos x)).ne').aestronglyMeasurable ?_
    filter_upwards with x
    have hnn : 0 ≤ (a_vee x) ^ j := Real.rpow_nonneg (lt_max_of_lt_left (ha_pos x)).le j
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [a_vee, Pi.add_apply]
    rcases le_total (a x) (b x) with h | h
    · rw [max_eq_right h]
      linarith only [Real.rpow_nonneg (ha_pos x).le j]
    · rw [max_eq_left h]
      linarith only [Real.rpow_nonneg (hb_pos x).le j]
  have hpow_wedge_int : ∀ {j : ℝ}, 0 < j →
      Integrable (fun x : TF049.X N => (a x) ^ j) volume →
      Integrable (fun x : TF049.X N => (a_wedge x) ^ j) volume := by
    intro j hj hia
    refine hia.mono'
      ((ha_cont.min hb_cont).rpow_const fun x =>
        Or.inl (lt_min (ha_pos x) (hb_pos x)).ne').aestronglyMeasurable ?_
    filter_upwards with x
    have hnn : 0 ≤ (a_wedge x) ^ j := Real.rpow_nonneg (lt_min (ha_pos x) (hb_pos x)).le j
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact Real.rpow_le_rpow (lt_min (ha_pos x) (hb_pos x)).le (min_le_left _ _) hj.le
  have ha_vee_m_int := hpow_vee_int (by positivity : 0 < 2 / p) ha_m_int hb_m_int
  have ha_vee_n_int := hpow_vee_int (by positivity : 0 < q / p) ha_n_int hb_n_int
  have ha_wedge_m_int := hpow_wedge_int (by positivity : 0 < 2 / p) ha_m_int
  have ha_wedge_n_int := hpow_wedge_int (by positivity : 0 < q / p) ha_n_int
  have hmass_vee_eq : massL2 u_vee = ∫ x : TF049.X N, (a_vee x) ^ (2 / p) := by
    unfold massL2 lebesgue
    congr 1; funext x
    rw [abs_of_pos (hu_vee_pos x), ← Real.rpow_two, hvee_pow_eq 2 x]
  have hloc_vee_eq : localLq q u_vee = ∫ x : TF049.X N, (a_vee x) ^ (q / p) := by
    unfold localLq absPow lebesgue
    congr 1; funext x
    rw [abs_of_pos (hu_vee_pos x), hvee_pow_eq q x]
  have hmass_wedge_eq : massL2 u_wedge = ∫ x : TF049.X N, (a_wedge x) ^ (2 / p) := by
    unfold massL2 lebesgue
    congr 1; funext x
    rw [abs_of_pos (hu_wedge_pos x), ← Real.rpow_two, hwedge_pow_eq 2 x]
  have hloc_wedge_eq : localLq q u_wedge = ∫ x : TF049.X N, (a_wedge x) ^ (q / p) := by
    unfold localLq absPow lebesgue
    congr 1; funext x
    rw [abs_of_pos (hu_wedge_pos x), hwedge_pow_eq q x]
  have hGvee_lin : eA * massL2 u_vee / 2 + eB * localLq q u_vee / 2 = G₀ + ΔG := by
    rw [hmass_vee_eq, hloc_vee_eq, ← hGvee_val]
    unfold G
    rw [integral_add ((ha_vee_m_int.const_mul eA).div_const 2)
        ((ha_vee_n_int.const_mul eB).div_const 2),
      integral_div, integral_div, integral_const_mul, integral_const_mul]
  have hGwedge_lin : eA * massL2 u_wedge / 2 + eB * localLq q u_wedge / 2 = G₀ - ΔG := by
    rw [hmass_wedge_eq, hloc_wedge_eq, ← hGwedge_val]
    unfold G
    rw [integral_add ((ha_wedge_m_int.const_mul eA).div_const 2)
        ((ha_wedge_n_int.const_mul eB).div_const 2),
      integral_div, integral_div, integral_const_mul, integral_const_mul]
  have hmom_vee : momentProduct params u_vee ≤ (1 + t) ^ k := by
    have hA_nn : 0 ≤ massL2 u_vee := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 2
    have hB_nn : 0 ≤ localLq q u_vee := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q
    have h1 := rpow_prod_le_weighted_arith heA_pos heB_pos he_sum hA_nn hB_nn
    have h2 : (eA * massL2 u_vee / 2 + eB * localLq q u_vee / 2) / (k / 2) = 1 + t := by
      rw [hGvee_lin]
      change (G₀ + ΔG) / G₀ = 1 + ΔG / G₀
      field_simp [hG₀_pos.ne']
    rw [h2] at h1
    simpa only [momentProduct, eA, eB, params] using h1
  have hmom_wedge : momentProduct params u_wedge ≤ (1 - t) ^ k := by
    have hA_nn : 0 ≤ massL2 u_wedge := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 2
    have hB_nn : 0 ≤ localLq q u_wedge := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q
    have h1 := rpow_prod_le_weighted_arith heA_pos heB_pos he_sum hA_nn hB_nn
    have h2 : (eA * massL2 u_wedge / 2 + eB * localLq q u_wedge / 2) / (k / 2) = 1 - t := by
      rw [hGwedge_lin]
      change (G₀ - ΔG) / G₀ = 1 - ΔG / G₀
      field_simp [hG₀_pos.ne']
    rw [h2] at h1
    simpa only [momentProduct, eA, eB, params] using h1
  have h1d : (1 + t) ^ k + (1 - t) ^ k - 2 ≤ 8 * s * t ^ 2 :=
    symm_rpow_1d_le hs0 hs1 ht0 ht1
  have ht_sq : t ^ 2 ≤ (K_g * M) ^ 2 := pow_le_pow_left₀ ht0 ht_le_KM 2
  have hfinal : 8 * s * t ^ 2 ≤ 8 * s * (K_g * M) ^ 2 :=
    mul_le_mul_of_nonneg_left ht_sq (by positivity)
  linarith only [hmom_vee, hmom_wedge, h1d, hfinal]

theorem uniform_lattice_upper {N : ℕ} {p q α K_g : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p) (hαhalf : α / (N : ℝ) ≤ 1 / 2)
    (hKg : 0 < K_g)
    {u₁ u₂ : TF049.X N → ℝ} (hu₁ : TF049.actual N α p q u₁) (hu₂ : TF049.actual N α p q u₂)
    (hC2 : TF049.Cval N α p q u₁ ≤ 2)
    (hg1 : TF046Ann.θ N p q α * (TF046Ann.ρ p q u₁ 0) ^ (2 / p - 1) +
           (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u₁ 0) ^ (q / p - 1) ≤ K_g)
    (hg2 : TF046Ann.θ N p q α * (TF046Ann.ρ p q u₂ 0) ^ (2 / p - 1) +
           (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u₂ 0) ^ (q / p - 1) ≤ K_g) :
    let v := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
    let vp := fun x => max (v x) 0
    let vm := fun x => max (-v x) 0
    let M := ∫ x, |v x|
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * vm y * vp x)) ≤
      ENNReal.ofReal ((8 * K_g ^ 2 / (N : ℝ)) * α * M ^ 2) := by
  dsimp only
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith only [hp]
  have hαN : α < (N : ℝ) := lt_of_lt_of_le hαb TF049.bound_le_N
  let v : TF049.X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
  let vp : TF049.X N → ℝ := fun x => max (v x) 0
  let vm : TF049.X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  let a : TF049.X N → ℝ := TF046Ann.ρ p q u₁
  let b : TF049.X N → ℝ := TF046Ann.ρ p q u₂
  let a_vee : TF049.X N → ℝ := fun x => max (a x) (b x)
  let a_wedge : TF049.X N → ℝ := fun x => min (a x) (b x)
  let params : Parameters := ⟨N, α, p, q⟩
  have hparams : params.IsAdmissible := TF049.admissible_of_lt_bound hN hp hq hα hαb
  have hg₁ : IsGroundState params u₁ :=
    (TF049.targetGround_iff_isGroundState hN hp hq hα hαb u₁).mp hu₁.1
  have hg₂ : IsGroundState params u₂ :=
    (TF049.targetGround_iff_isGroundState hN hp hq hα hαb u₂).mp hu₂.1
  obtain ⟨hs₁, -, -, -⟩ := TF049.actual_scale_length_pos hN hp hp2 hq hu₁
  obtain ⟨hs₂, -, -, -⟩ := TF049.actual_scale_length_pos hN hp hp2 hq hu₂
  have ha_pos : ∀ x, 0 < a x := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := TF049.actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := TF049.actual_rho_cont hN hp hp2 hq hu₂
  let w₁ : TF049.X N → ℝ := normalizedProfile params u₁
  let w₂ : TF049.X N → ℝ := normalizedProfile params u₂
  have hw₁_adm : AdmissibleFunction params w₁ :=
    normalizedProfile_admissible hg₁.isAdmissible
      hg₁.isPohozaevCompetitor.1 hg₁.isPohozaevCompetitor.2.1
  have hw₂_adm : AdmissibleFunction params w₂ :=
    normalizedProfile_admissible hg₂.isAdmissible
      hg₂.isPohozaevCompetitor.1 hg₂.isPohozaevCompetitor.2.1
  have hw₁_eq : ∀ x, w₁ x = TF046Ann.scale q u₁ * u₁ (TF046Ann.length q u₁ • x) :=
    TF046Ann.norm_eq hu₁.2.2.1
  have hw₂_eq : ∀ x, w₂ x = TF046Ann.scale q u₂ * u₂ (TF046Ann.length q u₂ • x) :=
    TF046Ann.norm_eq hu₂.2.2.1
  have hw₁_pos : ∀ x, 0 < w₁ x := fun x => by
    rw [hw₁_eq x]; exact mul_pos hs₁ (hu₁.2.2.1 _)
  have hw₂_pos : ∀ x, 0 < w₂ x := fun x => by
    rw [hw₂_eq x]; exact mul_pos hs₂ (hu₂.2.2.1 _)
  have hw₁_cont : Continuous w₁ := by
    have heq : w₁ = fun x => TF046Ann.scale q u₁ * u₁ (TF046Ann.length q u₁ • x) := funext hw₁_eq
    rw [heq]
    exact continuous_const.mul (hu₁.2.1.comp (continuous_const_smul _))
  have hw₂_cont : Continuous w₂ := by
    have heq : w₂ = fun x => TF046Ann.scale q u₂ * u₂ (TF046Ann.length q u₂ • x) := funext hw₂_eq
    rw [heq]
    exact continuous_const.mul (hu₂.2.1.comp (continuous_const_smul _))
  have hw₁_pow : ∀ x, (w₁ x) ^ p = a x := fun x => by
    rw [hw₁_eq x]; rfl
  have hw₂_pow : ∀ x, (w₂ x) ^ p = b x := fun x => by
    rw [hw₂_eq x]; rfl
  have habsPow_w₁ : absPow p w₁ = a := by
    funext x
    unfold absPow
    rw [abs_of_pos (hw₁_pos x), hw₁_pow x]
  have habsPow_w₂ : absPow p w₂ = b := by
    funext x
    unfold absPow
    rw [abs_of_pos (hw₂_pos x), hw₂_pow x]
  let u_vee : TF049.X N → ℝ := fun x => max (w₁ x) (w₂ x)
  let u_wedge : TF049.X N → ℝ := fun x => min (w₁ x) (w₂ x)
  have hu_vee_pos : ∀ x, 0 < u_vee x := fun x => lt_max_of_lt_left (hw₁_pos x)
  have hu_wedge_pos : ∀ x, 0 < u_wedge x := fun x => lt_min (hw₁_pos x) (hw₂_pos x)
  have hu_vee_adm : AdmissibleFunction params u_vee := by
    have hsum2 : MemLp (fun x => w₁ x + w₂ x) 2 (lebesgue N) := hw₁_adm.1.add hw₂_adm.1
    have hsumq : MemLp (fun x => w₁ x + w₂ x) (ENNReal.ofReal q) (lebesgue N) :=
      hw₁_adm.2.add hw₂_adm.2
    have hmeas : AEStronglyMeasurable u_vee (lebesgue N) :=
      (hw₁_cont.max hw₂_cont).aestronglyMeasurable
    have hdom : ∀ᵐ x ∂lebesgue N, ‖u_vee x‖ ≤ ‖w₁ x + w₂ x‖ := .of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hu_vee_pos x),
        abs_of_pos (add_pos (hw₁_pos x) (hw₂_pos x))]
      exact max_le (by linarith only [hw₂_pos x]) (by linarith only [hw₁_pos x])
    exact ⟨hsum2.mono hmeas hdom, hsumq.mono hmeas hdom⟩
  have hu_wedge_adm : AdmissibleFunction params u_wedge := by
    have hmeas : AEStronglyMeasurable u_wedge (lebesgue N) :=
      (hw₁_cont.min hw₂_cont).aestronglyMeasurable
    have hdom : ∀ᵐ x ∂lebesgue N, ‖u_wedge x‖ ≤ ‖w₁ x‖ := .of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hu_wedge_pos x),
        abs_of_pos (hw₁_pos x)]
      exact min_le_left _ _
    exact ⟨hw₁_adm.1.mono hmeas hdom, hw₁_adm.2.mono hmeas hdom⟩
  have habsPow_vee : absPow p u_vee = a_vee := by
    funext x
    unfold absPow u_vee a_vee
    rw [abs_of_pos (lt_max_of_lt_left (hw₁_pos x)), ← hw₁_pow x, ← hw₂_pow x]
    rcases le_total (w₁ x) (w₂ x) with h | h
    · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow (hw₁_pos x).le h hp0.le)]
    · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (hw₂_pos x).le h hp0.le)]
  have habsPow_wedge : absPow p u_wedge = a_wedge := by
    funext x
    unfold absPow u_wedge a_wedge
    rw [abs_of_pos (lt_min (hw₁_pos x) (hw₂_pos x)), ← hw₁_pow x, ← hw₂_pow x]
    rcases le_total (w₁ x) (w₂ x) with h | h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow (hw₁_pos x).le h hp0.le)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow (hw₂_pos x).le h hp0.le)]
  -- Double Coulomb integrability and bilinear expansion
  let μ₂ : Measure (TF049.X N × TF049.X N) := volume.prod volume
  have hK_eq : rieszKernel N α = TF049.K N α := by
    funext x
    unfold rieszKernel rieszKernelWithOrigin rieszConstant TF049.K TF046.riesz
    split_ifs <;> rfl
  have hvee_coulomb : Integrable (fun z : TF049.X N × TF049.X N =>
      a_vee z.1 * (TF049.K N α (z.1 - z.2) * a_vee z.2)) μ₂ := by
    have hraw := hu_vee_adm.coulomb_integrable hparams
    simpa only [habsPow_vee, hK_eq, params, lebesgue, μ₂] using hraw
  have hK_nn : ∀ z : TF049.X N, 0 ≤ TF049.K N α z := fun z => TF046S.riesz_pos hα hαN z
  have hK_meas : Measurable (fun z : TF049.X N × TF049.X N => TF049.K N α (z.1 - z.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hdom_int : ∀ {f g : TF049.X N → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ a_vee x) →
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ a_vee x) →
      Integrable (fun z : TF049.X N × TF049.X N =>
        f z.1 * (TF049.K N α (z.1 - z.2) * g z.2)) μ₂ := by
    intro f g hf hg hf0 hfa hg0 hga
    refine hvee_coulomb.mono'
      (((hf.measurable.comp measurable_fst).mul
        (hK_meas.mul (hg.measurable.comp measurable_snd))).aestronglyMeasurable) ?_
    filter_upwards with z
    have hnn : 0 ≤ f z.1 * (TF049.K N α (z.1 - z.2) * g z.2) :=
      mul_nonneg (hf0 z.1) (mul_nonneg (hK_nn _) (hg0 z.2))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul (hfa z.1)
      (mul_le_mul_of_nonneg_left (hga z.2) (hK_nn _))
      (mul_nonneg (hK_nn _) (hg0 z.2)) (lt_max_of_lt_left (ha_pos z.1)).le
  have ha_wedge_cont : Continuous a_wedge := ha_cont.min hb_cont
  have hvp_cont : Continuous vp := (ha_cont.sub hb_cont).max continuous_const
  have hvm_cont : Continuous vm := (ha_cont.sub hb_cont).neg.max continuous_const
  have hvp_nn : ∀ x, 0 ≤ vp x := fun x => le_max_right _ _
  have hvm_nn : ∀ x, 0 ≤ vm x := fun x => le_max_right _ _
  have hvp_le : ∀ x, vp x ≤ a_vee x := fun x =>
    max_le (by linarith only [hb_pos x, le_max_left (a x) (b x)])
      (lt_max_of_lt_left (ha_pos x)).le
  have hvm_le : ∀ x, vm x ≤ a_vee x := fun x =>
    max_le (by linarith only [ha_pos x, le_max_right (a x) (b x)])
      (lt_max_of_lt_left (ha_pos x)).le
  have hwedge_coulomb : Integrable (fun z : TF049.X N × TF049.X N =>
      a_wedge z.1 * (TF049.K N α (z.1 - z.2) * a_wedge z.2)) μ₂ :=
    hdom_int ha_wedge_cont ha_wedge_cont
      (fun x => (lt_min (ha_pos x) (hb_pos x)).le)
      (fun x => (min_le_left _ _).trans (le_max_left _ _))
      (fun x => (lt_min (ha_pos x) (hb_pos x)).le)
      (fun x => (min_le_left _ _).trans (le_max_left _ _))
  have ha_coulomb : Integrable (fun z : TF049.X N × TF049.X N =>
      a z.1 * (TF049.K N α (z.1 - z.2) * a z.2)) μ₂ :=
    hdom_int ha_cont ha_cont (fun x => (ha_pos x).le) (fun x => le_max_left _ _)
      (fun x => (ha_pos x).le) (fun x => le_max_left _ _)
  have hb_coulomb : Integrable (fun z : TF049.X N × TF049.X N =>
      b z.1 * (TF049.K N α (z.1 - z.2) * b z.2)) μ₂ :=
    hdom_int hb_cont hb_cont (fun x => (hb_pos x).le) (fun x => le_max_right _ _)
      (fun x => (hb_pos x).le) (fun x => le_max_right _ _)
  have hvpvm_int : Integrable (fun z : TF049.X N × TF049.X N =>
      vp z.1 * (TF049.K N α (z.1 - z.2) * vm z.2)) μ₂ :=
    hdom_int hvp_cont hvm_cont hvp_nn hvp_le hvm_nn hvm_le
  have hvmvp_int : Integrable (fun z : TF049.X N × TF049.X N =>
      vm z.1 * (TF049.K N α (z.1 - z.2) * vp z.2)) μ₂ :=
    hdom_int hvm_cont hvp_cont hvm_nn hvm_le hvp_nn hvp_le
  have hI_vee : interaction params u_vee =
      ∫ z, a_vee z.1 * (TF049.K N α (z.1 - z.2) * a_vee z.2) ∂μ₂ := by
    simpa only [habsPow_vee, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hu_vee_adm.interaction_eq_coulomb hparams
  have hI_wedge : interaction params u_wedge =
      ∫ z, a_wedge z.1 * (TF049.K N α (z.1 - z.2) * a_wedge z.2) ∂μ₂ := by
    simpa only [habsPow_wedge, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hu_wedge_adm.interaction_eq_coulomb hparams
  have hI_w₁ : interaction params w₁ =
      ∫ z, a z.1 * (TF049.K N α (z.1 - z.2) * a z.2) ∂μ₂ := by
    simpa only [habsPow_w₁, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hw₁_adm.interaction_eq_coulomb hparams
  have hI_w₂ : interaction params w₂ =
      ∫ z, b z.1 * (TF049.K N α (z.1 - z.2) * b z.2) ∂μ₂ := by
    simpa only [habsPow_w₂, hK_eq, params, zeroParameters, lebesgue, μ₂] using
      hw₂_adm.interaction_eq_coulomb hparams
  have hswap : (∫ z, vm z.1 * (TF049.K N α (z.1 - z.2) * vp z.2) ∂μ₂) =
      ∫ z, vp z.1 * (TF049.K N α (z.1 - z.2) * vm z.2) ∂μ₂ := by
    rw [integral_prod _ hvmvp_int, integral_integral_swap hvmvp_int, integral_prod _ hvpvm_int]
    refine integral_congr_ae (.of_forall fun y => ?_)
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    unfold TF049.K
    rw [TF046S.riesz_sym α x y]
    ring
  have hbilin : interaction params u_vee + interaction params u_wedge -
      interaction params w₁ - interaction params w₂ =
      2 * ∫ z, TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂ := by
    have hsum12 : Integrable (fun z : TF049.X N × TF049.X N =>
        a_vee z.1 * (TF049.K N α (z.1 - z.2) * a_vee z.2) +
          a_wedge z.1 * (TF049.K N α (z.1 - z.2) * a_wedge z.2)) μ₂ :=
      hvee_coulomb.add hwedge_coulomb
    have hsub1 : Integrable (fun z : TF049.X N × TF049.X N =>
        a_vee z.1 * (TF049.K N α (z.1 - z.2) * a_vee z.2) +
          a_wedge z.1 * (TF049.K N α (z.1 - z.2) * a_wedge z.2) -
          a z.1 * (TF049.K N α (z.1 - z.2) * a z.2)) μ₂ :=
      hsum12.sub ha_coulomb
    rw [hI_vee, hI_wedge, hI_w₁, hI_w₂]
    rw [← integral_add hvee_coulomb hwedge_coulomb,
      ← integral_sub hsum12 ha_coulomb,
      ← integral_sub hsub1 hb_coulomb]
    have hpt : (fun z : TF049.X N × TF049.X N =>
        a_vee z.1 * (TF049.K N α (z.1 - z.2) * a_vee z.2) +
          a_wedge z.1 * (TF049.K N α (z.1 - z.2) * a_wedge z.2) -
          a z.1 * (TF049.K N α (z.1 - z.2) * a z.2) -
          b z.1 * (TF049.K N α (z.1 - z.2) * b z.2)) =
        fun z : TF049.X N × TF049.X N =>
          vp z.1 * (TF049.K N α (z.1 - z.2) * vm z.2) +
            vm z.1 * (TF049.K N α (z.1 - z.2) * vp z.2) := by
      funext z
      have hid := lattice_pointwise_identity (a z.1) (b z.1) (a z.2) (b z.2)
      have hmul := congrArg (fun r => TF049.K N α (z.1 - z.2) * r) hid
      dsimp only [a_vee, a_wedge, vp, vm, v]
      linear_combination hmul
    rw [hpt, integral_add hvpvm_int hvmvp_int, hswap]
    have hcomm : (fun z : TF049.X N × TF049.X N =>
        vp z.1 * (TF049.K N α (z.1 - z.2) * vm z.2)) =
        fun z : TF049.X N × TF049.X N => TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 := by
      funext z; ring
    rw [hcomm]
    ring
  -- Quotient comparison and scalar entropy moment bound
  let C₀ : ℝ := TF049.Cval N α p q u₁
  have hC₀_pos : 0 < C₀ := TF049.actual_Cval_pos hN hp hp2 hq hα hαb hu₁
  have hC₀_eq_I₁ : interaction params w₁ = C₀ :=
    (TF049.actual_Cval_eq_interaction hN hp hp2 hq hu₁).symm
  have hC₀_eq_I₂ : interaction params w₂ = C₀ :=
    (TF049.actual_Cval_eq_interaction hN hp hp2 hq hu₂).symm.trans
      (TF049.actual_Cval_eq hN hp hp2 hq hα hαb hu₁ hu₂).symm
  have hC₀_eq_Q : quotient params u₁ = C₀ :=
    (TF049.actual_Cval_eq_quotient hN hp hp2 hq hα hαb hu₁).symm
  have hbound_vee : interaction params u_vee ≤ C₀ * momentProduct params u_vee := by
    have h1 := ground_quotient_bound hg₁ hu_vee_adm
    rwa [hC₀_eq_Q] at h1
  have hbound_wedge : interaction params u_wedge ≤ C₀ * momentProduct params u_wedge := by
    have h1 := ground_quotient_bound hg₁ hu_wedge_adm
    rwa [hC₀_eq_Q] at h1
  have hmom_sum : momentProduct params u_vee + momentProduct params u_wedge - 2 ≤
      8 * (α / (N : ℝ)) * (K_g * M) ^ 2 :=
    scalar_entropy_moment_bound hN hp hp2 hq hα hαb hαhalf hKg hu₁ hu₂ hg1 hg2
  have hquad_bochner : (∫ z, TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
      (8 * K_g ^ 2 / (N : ℝ)) * α * M ^ 2 := by
    have hstep1 : 2 * (∫ z, TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
        C₀ * (momentProduct params u_vee + momentProduct params u_wedge - 2) := by
      rw [← hbilin, hC₀_eq_I₁, hC₀_eq_I₂]
      linarith only [hbound_vee, hbound_wedge]
    have hstep2 : C₀ * (momentProduct params u_vee + momentProduct params u_wedge - 2) ≤
        2 * (8 * (α / (N : ℝ)) * (K_g * M) ^ 2) := by
      have h8_nn : 0 ≤ 8 * (α / (N : ℝ)) * (K_g * M) ^ 2 := by positivity
      calc
        C₀ * (momentProduct params u_vee + momentProduct params u_wedge - 2) ≤
            C₀ * (8 * (α / (N : ℝ)) * (K_g * M) ^ 2) :=
          mul_le_mul_of_nonneg_left hmom_sum hC₀_pos.le
        _ ≤ 2 * (8 * (α / (N : ℝ)) * (K_g * M) ^ 2) := mul_le_mul_of_nonneg_right hC2 h8_nn
    have hstep3 : (∫ z, TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) ≤
        8 * (α / (N : ℝ)) * (K_g * M) ^ 2 := by
      linarith only [hstep1, hstep2]
    have halg : 8 * (α / (N : ℝ)) * (K_g * M) ^ 2 = (8 * K_g ^ 2 / (N : ℝ)) * α * M ^ 2 := by
      ring
    linarith only [hstep3, halg]
  have hF_int : Integrable (fun z : TF049.X N × TF049.X N =>
      TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1) μ₂ := by
    refine hvpvm_int.congr (.of_forall fun z => ?_)
    ring
  have hF_nn : ∀ z : TF049.X N × TF049.X N,
      0 ≤ TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 := fun z =>
    mul_nonneg (mul_nonneg (hK_nn _) (hvm_nn z.2)) (hvp_nn z.1)
  have hF_meas : Measurable (fun z : TF049.X N × TF049.X N =>
      ENNReal.ofReal (TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1)) :=
    ENNReal.measurable_ofReal.comp
      ((hK_meas.mul (hvm_cont.measurable.comp measurable_snd)).mul
        (hvp_cont.measurable.comp measurable_fst))
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * vm y * vp x)) =
        ∫⁻ z, ENNReal.ofReal (TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1) ∂μ₂ :=
      (lintegral_prod _ hF_meas.aemeasurable).symm
    _ = ENNReal.ofReal (∫ z, TF049.K N α (z.1 - z.2) * vm z.2 * vp z.1 ∂μ₂) :=
      (ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)).symm
    _ ≤ ENNReal.ofReal ((8 * K_g ^ 2 / (N : ℝ)) * α * M ^ 2) :=
      ENNReal.ofReal_le_ofReal hquad_bochner

end TF050
end
