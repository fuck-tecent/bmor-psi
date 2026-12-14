import Conjectures.Tfc.Tf049

open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero
open scoped ENNReal

noncomputable section
namespace TF050

/-! ### Part 1: Elementary scalar secant, MVT, and uniform theta helpers -/

private def gFn (θ m n t : ℝ) : ℝ :=
  θ * t ^ (m - 1) + (1 - θ) * t ^ (n - 1)

private def dgFn (θ m n t : ℝ) : ℝ :=
  θ * (m - 1) * t ^ (m - 2) + (1 - θ) * (n - 1) * t ^ (n - 2)

private lemma hasDerivAt_gFn {θ m n t : ℝ} (ht : 0 < t) :
    HasDerivAt (gFn θ m n) (dgFn θ m n t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (m - 1)) ((m - 1) * t ^ (m - 2)) t := by
    simpa [show m - 1 - 1 = m - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (n - 1)) ((n - 1) * t ^ (n - 2)) t := by
    simpa [show n - 1 - 1 = n - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := n - 1) (Or.inl ht.ne')
  have h3 := (h1.const_mul θ).add (h2.const_mul (1 - θ))
  have hfn : (fun y : ℝ => θ * y ^ (m - 1)) + (fun y : ℝ => (1 - θ) * y ^ (n - 1)) = gFn θ m n := rfl
  rw [hfn] at h3
  convert h3 using 1
  unfold dgFn
  ring

private lemma exists_secant_point {θ m n s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ ξ : ℝ, min s t ≤ ξ ∧ ξ ≤ max s t ∧
      gFn θ m n s - gFn θ m n t = dgFn θ m n ξ * (s - t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hc : ContinuousOn (gFn θ m n) (Icc s t) := fun x hx =>
      (hasDerivAt_gFn (hs.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo s t, HasDerivAt (gFn θ m n) (dgFn θ m n x) x :=
      fun x hx => hasDerivAt_gFn (hs.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gFn θ m n) (dgFn θ m n) hst hc hd
    refine ⟨ξ, (min_eq_left hst.le).symm ▸ hξ.1.le, (max_eq_right hst.le).symm ▸ hξ.2.le, ?_⟩
    have hne : t - s ≠ 0 := (sub_pos.mpr hst).ne'
    have hmul : gFn θ m n t - gFn θ m n s = dgFn θ m n ξ * (t - s) := by
      rw [hslope, div_mul_cancel₀ _ hne]
    linarith only [hmul]
  · exact ⟨s, by simp, by simp, by ring⟩
  · have hc : ContinuousOn (gFn θ m n) (Icc t s) := fun x hx =>
      (hasDerivAt_gFn (ht.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo t s, HasDerivAt (gFn θ m n) (dgFn θ m n x) x :=
      fun x hx => hasDerivAt_gFn (ht.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (gFn θ m n) (dgFn θ m n) hts hc hd
    refine ⟨ξ, (min_eq_right hts.le).symm ▸ hξ.1.le, (max_eq_left hts.le).symm ▸ hξ.2.le, ?_⟩
    have hne : s - t ≠ 0 := (sub_pos.mpr hts).ne'
    rw [hslope, div_mul_cancel₀ _ hne]

private def secVal (θ m n s t : ℝ) : ℝ :=
  if s = t then dgFn θ m n s else (gFn θ m n s - gFn θ m n t) / (s - t)

private lemma secVal_eq_dgFn {θ m n s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ ξ : ℝ, min s t ≤ ξ ∧ ξ ≤ max s t ∧ secVal θ m n s t = dgFn θ m n ξ := by
  by_cases hst : s = t
  · subst hst
    exact ⟨s, by simp, by simp, by simp [secVal]⟩
  · obtain ⟨ξ, h1, h2, heq⟩ := exists_secant_point (θ := θ) (m := m) (n := n) hs ht
    refine ⟨ξ, h1, h2, ?_⟩
    unfold secVal
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), heq,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hst)]

private lemma secVal_mul_sub {θ m n s t : ℝ} :
    gFn θ m n s - gFn θ m n t = secVal θ m n s t * (s - t) := by
  by_cases hst : s = t
  · subst hst; simp
  · unfold secVal
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), div_mul_cancel₀ _ (sub_ne_zero.mpr hst)]

private lemma dgFn_lower {θ m n ξ : ℝ} (hθ1 : θ ≤ 1)
    (hn1 : 1 < n) (hξ : 0 < ξ) :
    θ * (m - 1) * ξ ^ (m - 2) ≤ dgFn θ m n ξ := by
  unfold dgFn
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have h2 : 0 ≤ n - 1 := by linarith
  have h3 : 0 ≤ ξ ^ (n - 2) := Real.rpow_nonneg hξ.le _
  have hnn : 0 ≤ (1 - θ) * (n - 1) * ξ ^ (n - 2) := by positivity
  linarith only [hnn]

private lemma secVal_lower_max {θ m n s t : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hm1 : 1 < m) (hm2 : m < 2) (hn1 : 1 < n) (hs : 0 < s) (ht : 0 < t) :
    θ * (m - 1) * (max s t) ^ (m - 2) ≤ secVal θ m n s t := by
  obtain ⟨ξ, hmin, hmax, hsec⟩ := secVal_eq_dgFn (θ := θ) (m := m) (n := n) hs ht
  have hξ : 0 < ξ := (lt_min hs ht).trans_le hmin
  rw [hsec]
  refine le_trans ?_ (dgFn_lower hθ1 hn1 hξ)
  have hpow : (max s t) ^ (m - 2) ≤ ξ ^ (m - 2) :=
    Real.rpow_le_rpow_of_nonpos hξ hmax (by linarith)
  have hc : 0 ≤ θ * (m - 1) := mul_nonneg hθ.le (by linarith)
  exact mul_le_mul_of_nonneg_left hpow hc

private def powSec (m s t : ℝ) : ℝ :=
  if s = t then m * s ^ (m - 1) else (s ^ m - t ^ m) / (s - t)

private lemma powSec_mul_sub {m s t : ℝ} :
    s ^ m - t ^ m = powSec m s t * (s - t) := by
  by_cases hst : s = t
  · subst hst; simp
  · unfold powSec
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), div_mul_cancel₀ _ (sub_ne_zero.mpr hst)]

private lemma powSec_le_upper {m s t : ℝ} (hm1 : 1 < m) (hs : 0 < s) (ht : 0 < t)
    (hs2 : s ≤ 2) (ht2 : t ≤ 2) :
    powSec m s t ≤ m * (2 : ℝ) ^ (m - 1) := by
  have hm0 : 0 ≤ m - 1 := by linarith
  by_cases hst : s = t
  · subst hst
    unfold powSec
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hs2 hm0) (by linarith)
  · rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hc : ContinuousOn (fun x : ℝ => x ^ m) (Icc s t) := fun x hx =>
        (Real.hasDerivAt_rpow_const (p := m) (Or.inl (hs.trans_le hx.1).ne')).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo s t, HasDerivAt (fun z : ℝ => z ^ m) (m * x ^ (m - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (p := m) (Or.inl (hs.trans hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ m)
        (fun x => m * x ^ (m - 1)) hlt hc hd
      unfold powSec
      rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
      have heq : (s ^ m - t ^ m) / (s - t) = (t ^ m - s ^ m) / (t - s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq, ← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hs.trans hξ.1).le (hξ.2.le.trans ht2) hm0) (by linarith)
    · have hc : ContinuousOn (fun x : ℝ => x ^ m) (Icc t s) := fun x hx =>
        (Real.hasDerivAt_rpow_const (p := m) (Or.inl (ht.trans_le hx.1).ne')).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Ioo t s, HasDerivAt (fun z : ℝ => z ^ m) (m * x ^ (m - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (p := m) (Or.inl (ht.trans hx.1).ne')
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ m)
        (fun x => m * x ^ (m - 1)) hgt hc hd
      unfold powSec
      rw [ite_eq_right_iff.mpr (fun h => (hst h).elim), ← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ht.trans hξ.1).le (hξ.2.le.trans hs2) hm0) (by linarith)

private lemma powSec_ge_max {m s t : ℝ} (hm1 : 1 < m) (hs : 0 < s) (ht : 0 < t) :
    (max s t) ^ (m - 1) ≤ powSec m s t := by
  have hm0 : 0 < m - 1 := by linarith
  by_cases hst : s = t
  · subst hst
    unfold powSec
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), max_self]
    have hnn : 0 ≤ s ^ (m - 1) := Real.rpow_nonneg hs.le _
    nlinarith only [hm1, hnn]
  · unfold powSec
    rw [ite_eq_right_iff.mpr (fun h => (hst h).elim)]
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [max_eq_right hlt.le]
      have heq : (s ^ m - t ^ m) / (s - t) = (t ^ m - s ^ m) / (t - s) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq, le_div_iff₀ (sub_pos.mpr hlt)]
      have htm : t ^ m = t ^ (m - 1) * t := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      have hsm : s ^ m = s ^ (m - 1) * s := by
        rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
      have hpow : s ^ (m - 1) ≤ t ^ (m - 1) := Real.rpow_le_rpow hs.le hlt.le hm0.le
      have hmul : s ^ (m - 1) * s ≤ t ^ (m - 1) * s := mul_le_mul_of_nonneg_right hpow hs.le
      rw [htm, hsm]
      linarith only [hmul]
    · rw [max_eq_left hgt.le, le_div_iff₀ (sub_pos.mpr hgt)]
      have hsm : s ^ m = s ^ (m - 1) * s := by
        rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
      have htm : t ^ m = t ^ (m - 1) * t := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      have hpow : t ^ (m - 1) ≤ s ^ (m - 1) := Real.rpow_le_rpow ht.le hgt.le hm0.le
      have hmul : t ^ (m - 1) * t ≤ s ^ (m - 1) * t := mul_le_mul_of_nonneg_right hpow ht.le
      rw [hsm, htm]
      linarith only [hmul]

private lemma mass_pos_of_lt {N : ℕ} {α : ℝ} (hN : 2 ≤ N) (hα : 0 < α) (hαN : α < (N : ℝ)) :
    0 < TF046M.mass N α := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold TF046M.mass
  have h1 := Real.Gamma_pos_of_pos (show 0 < ((N : ℝ) - α) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < (N : ℝ) / 2 by positivity)
  have h3 := Real.Gamma_pos_of_pos (show 0 < α / 2 + 1 by positivity)
  positivity

private lemma theta_uniform_lower {N : ℕ} {p q₀ q α : ℝ}
    (hNpos : 0 < (N : ℝ)) (hp : 1 < p) (hq₀ : 2 * p < q₀) (hq_ge : q₀ ≤ q)
    (hα : 0 < α) (hαβ : α < (N : ℝ) * (p - 1)) :
    (q₀ - 2 * p) / (p * (q₀ - 2)) ≤ TF046Ann.θ N p q α ∧ TF046Ann.θ N p q α ≤ 1 := by
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hp0 : 0 < p := by linarith
  have hq₀2 : 0 < q₀ - 2 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  obtain ⟨_, hθ_lo, hθ_hi⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hmono : (q₀ - 2 * p) / (p * (q₀ - 2)) ≤ (q - 2 * p) / (p * (q - 2)) := by
    rw [div_le_div_iff₀ (mul_pos hp0 hq₀2) (mul_pos hp0 hq2)]
    have hdiff : (q - 2 * p) * (p * (q₀ - 2)) - (q₀ - 2 * p) * (p * (q - 2)) =
        2 * p * (p - 1) * (q - q₀) := by ring
    have hnn : 0 ≤ 2 * p * (p - 1) * (q - q₀) := by
      have hp1 : 0 ≤ p - 1 := by linarith
      have hqq : 0 ≤ q - q₀ := sub_nonneg.mpr hq_ge
      positivity
    linarith only [hdiff, hnn]
  exact ⟨hmono.trans hθ_lo, hθ_hi⟩

private lemma theta_mul_sub_eq {N : ℕ} {p q α : ℝ}
    (hNpos : 0 < (N : ℝ)) (hp0 : 0 < p) (hq2 : 0 < q - 2) :
    TF046Ann.θ N p q α * (q / p - 2 / p) =
      (2 / p / 2) * ((q / p) * (1 + α / (N : ℝ)) - 2) := by
  unfold TF046Ann.θ
  have hq2ne : q - 2 ≠ 0 := hq2.ne'
  field_simp [hNpos.ne', hp0.ne', hq2ne]

private lemma theta_uniform_upper {N : ℕ} {p q α : ℝ}
    (hNpos : 0 < (N : ℝ)) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα_θ : α ≤ (N : ℝ) * (2 - 2 / p) / (4 * (2 / p))) :
    TF046Ann.θ N p q α ≤ (3 * (2 / p) + 2) / 8 := by
  have hp0 : 0 < p := by linarith
  have hq2 : 0 < q - 2 := by linarith
  let m : ℝ := 2 / p
  let n : ℝ := q / p
  have hm0 : 0 < m := by unfold m; positivity
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hn2 : 2 < n := (lt_div_iff₀ hp0).mpr hq
  have hnm : 0 < n - m := by linarith
  have hmul := theta_mul_sub_eq (N := N) (α := α) hNpos hp0 hq2
  have hαN : 4 * m * (α / (N : ℝ)) ≤ 2 - m := by
    have h1 : α / (N : ℝ) ≤ (2 - m) / (4 * m) := by
      rw [div_le_iff₀ hNpos]
      have heq : (2 - m) / (4 * m) * (N : ℝ) = (N : ℝ) * (2 - m) / (4 * m) := by ring
      rw [heq]
      exact hα_θ
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * m by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  have hineq : 4 * m * (n * (1 + α / (N : ℝ)) - 2) ≤ (3 * m + 2) * (n - m) := by
    have hdiff : (3 * m + 2) * (n - m) - 4 * m * (n * (1 + α / (N : ℝ)) - 2) =
        n * ((2 - m) - 4 * m * (α / (N : ℝ))) + 3 * m * (2 - m) := by ring
    have h1 : 0 ≤ n * ((2 - m) - 4 * m * (α / (N : ℝ))) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hαN)
    have h2 : 0 ≤ 3 * m * (2 - m) := by
      have : 0 ≤ 2 - m := by linarith
      positivity
    linarith only [hdiff, h1, h2]
  have hθmul : 8 * (TF046Ann.θ N p q α * (n - m)) = 4 * m * (n * (1 + α / (N : ℝ)) - 2) := by
    change 8 * (TF046Ann.θ N p q α * (q / p - 2 / p)) = _
    rw [hmul]
    change 8 * (m / 2 * (n * (1 + α / (N : ℝ)) - 2)) = _
    ring
  have hle : TF046Ann.θ N p q α * (n - m) ≤ ((3 * m + 2) / 8) * (n - m) := by
    linarith only [hineq, hθmul]
  exact le_of_mul_le_mul_right hle hnm

private lemma theta_deriv_at_one_eq {N : ℕ} {p q α : ℝ}
    (hNpos : 0 < (N : ℝ)) (hp0 : 0 < p) (hq2 : 0 < q - 2) :
    let m : ℝ := 2 / p
    let n : ℝ := q / p
    let θ : ℝ := TF046Ann.θ N p q α
    θ * (m - 1) + (1 - θ) * (n - 1) =
      1 + ((2 - m) * (n - 2) - m * n * (α / (N : ℝ))) / 2 := by
  intro m n θ
  have hmul : θ * (n - m) = (m / 2) * (n * (1 + α / (N : ℝ)) - 2) :=
    theta_mul_sub_eq (N := N) (α := α) hNpos hp0 hq2
  have h1 : θ * (m - 1) + (1 - θ) * (n - 1) = (n - 1) - θ * (n - m) := by ring
  rw [h1, hmul]
  ring

/-! ### Part 2: Uniform inner-bulk derivative lower bounds -/

private lemma dgFn_lower_large_n {m n θ L₀ L₁ e r ξ : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) (hL₀ : 0 < L₀) (hL₁ : L₁ < L₀)
    (hθ_pos : 0 < θ) (hθ_up : θ ≤ (3 * m + 2) / 8)
    (he_pos : 0 < e) (he_m : e ≤ (2 - m) / 16)
    (hn2 : 2 < n) (hn_big : 1 + 16 * L₀ / (2 - m) ≤ n)
    (hr_pos : 0 < r) (hrξ : r ≤ ξ) (hr_hi : r < 1 + e) (hgr : 1 - e < gFn θ m n r) :
    L₁ ≤ dgFn θ m n ξ := by
  let θ_max : ℝ := (3 * m + 2) / 8
  have hθ_lt1 : θ_max < 1 := by unfold θ_max; linarith
  have hθ1 : θ ≤ 1 := hθ_up.trans hθ_lt1.le
  have hξ_pos : 0 < ξ := hr_pos.trans_le hrξ
  have hr_pow_m : r ^ (m - 1) ≤ 1 + e := by
    calc
      r ^ (m - 1) ≤ (1 + e) ^ (m - 1) :=
        Real.rpow_le_rpow hr_pos.le hr_hi.le (by linarith)
      _ ≤ (1 + e) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 + e := Real.rpow_one _
  have hθ_term : θ * r ^ (m - 1) ≤ θ_max * (1 + e) :=
    mul_le_mul hθ_up hr_pow_m (Real.rpow_nonneg hr_pos.le _) (by unfold θ_max; linarith)
  have hgap : (2 - m) / 4 ≤ (1 - e) - θ_max * (1 + e) := by
    have hdiff : (1 - e) - θ_max * (1 + e) = 3 * (2 - m) / 8 - (1 + θ_max) * e := by
      unfold θ_max; ring
    have he2 : (1 + θ_max) * e ≤ 2 * ((2 - m) / 16) := by
      have h1 : 1 + θ_max ≤ 2 := by linarith
      exact mul_le_mul h1 he_m he_pos.le (by norm_num)
    linarith only [hdiff, he2]
  have hr_tail : (2 - m) / 4 ≤ (1 - θ) * r ^ (n - 1) := by
    unfold gFn at hgr
    linarith only [hgr, hθ_term, hgap]
  have hdg_ge : (1 - θ) * (n - 1) * r ^ (n - 2) ≤ dgFn θ m n ξ := by
    unfold dgFn
    have hfirst_nn : 0 ≤ θ * (m - 1) * ξ ^ (m - 2) := by
      have hm1p : 0 ≤ m - 1 := by linarith
      have hrp : 0 ≤ ξ ^ (m - 2) := Real.rpow_nonneg hξ_pos.le _
      positivity
    have hrpow : r ^ (n - 2) ≤ ξ ^ (n - 2) :=
      Real.rpow_le_rpow hr_pos.le hrξ (by linarith)
    have hcoeff_nn : 0 ≤ (1 - θ) * (n - 1) := mul_nonneg (sub_nonneg.mpr hθ1) (by linarith)
    have hsec : (1 - θ) * (n - 1) * r ^ (n - 2) ≤ (1 - θ) * (n - 1) * ξ ^ (n - 2) :=
      mul_le_mul_of_nonneg_left hrpow hcoeff_nn
    linarith only [hfirst_nn, hsec]
  have hrew : (1 - θ) * (n - 1) * r ^ (n - 2) = ((n - 1) / r) * ((1 - θ) * r ^ (n - 1)) := by
    have hrn : r ^ (n - 1) = r ^ (n - 2) * r := by
      rw [← Real.rpow_add_one hr_pos.ne']
      congr 1; ring
    rw [hrn]
    field_simp [hr_pos.ne']
  have hratio : 8 * L₀ / (2 - m) ≤ (n - 1) / r := by
    rw [le_div_iff₀ hr_pos]
    have hr2 : r ≤ 2 := by linarith
    have hpos8 : 0 ≤ 8 * L₀ / (2 - m) := div_nonneg (by positivity) (by linarith)
    have hmul : (8 * L₀ / (2 - m)) * r ≤ (8 * L₀ / (2 - m)) * 2 :=
      mul_le_mul_of_nonneg_left hr2 hpos8
    have h2 : (8 * L₀ / (2 - m)) * 2 = 16 * L₀ / (2 - m) := by ring
    linarith only [hmul, h2, hn_big]
  have hprod : 2 * L₀ ≤ ((n - 1) / r) * ((1 - θ) * r ^ (n - 1)) := by
    have h2m : 0 < 2 - m := sub_pos.mpr hm2
    have hmul := mul_le_mul hratio hr_tail (by positivity) (div_nonneg (by linarith) hr_pos.le)
    have hsimp : (8 * L₀ / (2 - m)) * ((2 - m) / 4) = 2 * L₀ := by
      field_simp [h2m.ne']; ring
    linarith only [hmul, hsimp]
  rw [hrew] at hdg_ge
  linarith only [hprod, hdg_ge, hL₀, hL₁]

private lemma dgFn_lower_bounded_n {N : ℕ} {p q₀ q α N_big e ξ : ℝ}
    (hNpos : 0 < (N : ℝ)) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀) (hq_ge : q₀ ≤ q)
    (hα : 0 < α) (hθ_pos : 0 < TF046Ann.θ N p q α) (hθ1 : TF046Ann.θ N p q α ≤ 1)
    (hN_big_pos : 0 < N_big) (hn_lt : q / p < N_big)
    (hα_lin : α ≤ (N : ℝ) * ((1 + (2 - 2 / p) * (q₀ / p - 2) / 2) -
        (1 + (1 + (2 - 2 / p) * (q₀ / p - 2) / 2)) / 2) / ((2 / p) * N_big))
    (he_pos : 0 < e) (he_qtr : e ≤ 1 / 4)
    (he_inv : e ≤ (((1 + (2 - 2 / p) * (q₀ / p - 2) / 2) +
        (1 + (1 + (2 - 2 / p) * (q₀ / p - 2) / 2)) / 2) / 2) /
        ((1 + (1 + (2 - 2 / p) * (q₀ / p - 2) / 2)) / 2) - 1)
    (he_pow : e ≤ 1 - (((1 + (1 + (2 - 2 / p) * (q₀ / p - 2) / 2)) / 2) /
        (((1 + (2 - 2 / p) * (q₀ / p - 2) / 2) +
          (1 + (1 + (2 - 2 / p) * (q₀ / p - 2) / 2)) / 2) / 2)) ^ (1 / N_big))
    (hξ_lo : 1 - e < ξ) (hξ_hi : ξ < 1 + e) :
    (1 + (1 + (2 - 2 / p) * (q₀ / p - 2) / 2)) / 2 ≤
      dgFn (TF046Ann.θ N p q α) (2 / p) (q / p) ξ := by
  have hp0 : 0 < p := by linarith
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  have hq2 : 0 < q - 2 := by linarith
  let m : ℝ := 2 / p
  let n₀ : ℝ := q₀ / p
  let n : ℝ := q / p
  let θ : ℝ := TF046Ann.θ N p q α
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hn₀2 : 2 < n₀ := (lt_div_iff₀ hp0).mpr hq₀
  have hn_ge : n₀ ≤ n := div_le_div_of_nonneg_right hq_ge hp0.le
  have hn2 : 2 < n := hn₀2.trans_le hn_ge
  let L₀ : ℝ := 1 + (2 - m) * (n₀ - 2) / 2
  let L₁ : ℝ := (1 + L₀) / 2
  let L_mid : ℝ := (L₀ + L₁) / 2
  let ratio : ℝ := L₁ / L_mid
  have hL₀ : 1 < L₀ := by
    unfold L₀
    have : 0 < (2 - m) * (n₀ - 2) / 2 := by
      have : 0 < 2 - m := sub_pos.mpr hm2
      have : 0 < n₀ - 2 := sub_pos.mpr hn₀2
      positivity
    linarith
  have hL₁_gt1 : 1 < L₁ := by unfold L₁; linarith
  have hL₁_lt : L₁ < L₀ := by unfold L₁; linarith
  have hLmid_gt : L₁ < L_mid := by unfold L_mid; linarith
  have hLmid_pos : 0 < L_mid := by linarith
  have hL₁_pos : 0 < L₁ := by linarith
  have hratio_pos : 0 < ratio := div_pos hL₁_pos hLmid_pos
  have hξ_pos : 0 < ξ := by linarith
  have hξ_m : ratio ≤ ξ ^ (m - 2) := by
    have he_inv' : e ≤ L_mid / L₁ - 1 := he_inv
    have h1 : 1 + e ≤ L_mid / L₁ := by linarith only [he_inv']
    have hinv : ratio ≤ (1 + e)⁻¹ := by
      have hr_eq : ratio = (L_mid / L₁)⁻¹ := by unfold ratio; rw [inv_div]
      rw [hr_eq]
      exact inv_anti₀ (by linarith) h1
    have hpow1 : (1 + e)⁻¹ ≤ (1 + e) ^ (m - 2) := by
      rw [← Real.rpow_neg_one (1 + e)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpow2 : (1 + e) ^ (m - 2) ≤ ξ ^ (m - 2) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ_hi.le (by linarith)
    exact hinv.trans (hpow1.trans hpow2)
  have hξ_n : ratio ≤ ξ ^ (n - 2) := by
    have he_pow' : e ≤ 1 - ratio ^ (1 / N_big) := he_pow
    have h1 : ratio ^ (1 / N_big) ≤ 1 - e := by linarith only [he_pow']
    have hpow1 : ratio ≤ (1 - e) ^ N_big := by
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hratio_pos.le _) h1 hN_big_pos.le
      rwa [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hN_big_pos.ne', Real.rpow_one] at hrp
    have hpow2 : (1 - e) ^ N_big ≤ (1 - e) ^ (n - 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
    have hpow3 : (1 - e) ^ (n - 2) ≤ ξ ^ (n - 2) :=
      Real.rpow_le_rpow (by linarith) hξ_lo.le (by linarith)
    exact hpow1.trans (hpow2.trans hpow3)
  have hlin_ge : L_mid ≤ θ * (m - 1) + (1 - θ) * (n - 1) := by
    have hid := theta_deriv_at_one_eq (N := N) (α := α) hNpos hp0 hq2
    change θ * (m - 1) + (1 - θ) * (n - 1) =
      1 + ((2 - m) * (n - 2) - m * n * (α / (N : ℝ))) / 2 at hid
    have hterm1 : (2 - m) * (n₀ - 2) ≤ (2 - m) * (n - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hterm2 : m * n * (α / (N : ℝ)) ≤ L₀ - L₁ := by
      have hm0 : 0 < m := by linarith
      have hαN_pos : 0 ≤ α / (N : ℝ) := div_nonneg hα.le hNpos.le
      have hmn : m * n * (α / (N : ℝ)) ≤ m * N_big * (α / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_lt.le hm0.le) hαN_pos
      have hα_bd : m * N_big * (α / (N : ℝ)) ≤ L₀ - L₁ := by
        have h1 : α / (N : ℝ) ≤ (L₀ - L₁) / (m * N_big) := by
          rw [div_le_iff₀ hNpos]
          have heq : (L₀ - L₁) / (m * N_big) * (N : ℝ) = (N : ℝ) * (L₀ - L₁) / (m * N_big) := by ring
          rw [heq]
          exact hα_lin
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ m * N_big by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at h2
      exact hmn.trans hα_bd
    unfold L_mid L₀ at *
    linarith only [hid, hterm1, hterm2]
  have h1 : θ * (m - 1) * ratio ≤ θ * (m - 1) * ξ ^ (m - 2) :=
    mul_le_mul_of_nonneg_left hξ_m (mul_nonneg hθ_pos.le (by linarith))
  have h2 : (1 - θ) * (n - 1) * ratio ≤ (1 - θ) * (n - 1) * ξ ^ (n - 2) :=
    mul_le_mul_of_nonneg_left hξ_n (mul_nonneg (sub_nonneg.mpr hθ1) (by linarith))
  have hdg : ratio * (θ * (m - 1) + (1 - θ) * (n - 1)) ≤ dgFn θ m n ξ := by
    unfold dgFn
    linarith only [h1, h2]
  have hfin : L₁ ≤ ratio * (θ * (m - 1) + (1 - θ) * (n - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hlin_ge hratio_pos.le
    have hsimp : ratio * L_mid = L₁ := div_mul_cancel₀ L₁ hLmid_pos.ne'
    linarith only [hmul, hsimp]
  exact hfin.trans hdg

/-! ### Part 3: Nonnegative Tonelli helpers in ℝ≥0∞ -/

private lemma lintegral_kernel_operator_le {N : ℕ} {α B : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ))
    {w f : TF049.X N → ℝ} (hwm : Measurable w) (hfm : Measurable f)
    (hwnn : ∀ x, 0 ≤ w x)
    (hcol : ∀ y : TF049.X N, (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x)) ≤ ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * f y))) ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) := by
  have hKm : Measurable (fun p : TF049.X N × TF049.X N => TF049.K N α (p.1 - p.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hFmeas : Measurable (fun p : TF049.X N × TF049.X N =>
      ENNReal.ofReal (TF049.K N α (p.1 - p.2) * w p.1) * ENNReal.ofReal (f p.2)) :=
    ((hKm.mul (hwm.comp measurable_fst)).ennreal_ofReal).mul
      ((hfm.comp measurable_snd).ennreal_ofReal)
  have hlhs : (∫⁻ x, ENNReal.ofReal (w x) * (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * f y))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * w x) * ENNReal.ofReal (f y) := by
    refine lintegral_congr fun x => ?_
    have hm1 : Measurable (fun y : TF049.X N => ENNReal.ofReal (TF049.K N α (x - y) * f y)) :=
      (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul hfm).ennreal_ofReal
    rw [← lintegral_const_mul _ hm1]
    refine lintegral_congr fun y => ?_
    have hk : 0 ≤ TF049.K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
    rw [← ENNReal.ofReal_mul (hwnn x), ← ENNReal.ofReal_mul (mul_nonneg hk (hwnn x))]
    congr 1
    ring
  rw [hlhs, lintegral_lintegral_swap hFmeas.aemeasurable]
  calc
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x) * ENNReal.ofReal (f y))
      = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x)) * ENNReal.ofReal (f y) := by
        refine lintegral_congr fun y => ?_
        have hm2 : Measurable (fun x : TF049.X N => ENNReal.ofReal (TF049.K N α (x - y) * w x)) :=
          (((TF046S.riesz_meas N α).comp (measurable_id.sub measurable_const)).mul hwm).ennreal_ofReal
        rw [lintegral_mul_const _ hm2]
    _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (f y) := by
        refine lintegral_mono fun y => mul_le_mul_of_nonneg_right (hcol y) zero_le
    _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) :=
        lintegral_const_mul _ (hfm.ennreal_ofReal)

private lemma lintegral_comm_operator_le {N : ℕ} {α B : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ))
    {w f χ : TF049.X N → ℝ} (hwm : Measurable w) (hfm : Measurable f) (hχm : Measurable χ)
    (hwnn : ∀ x, 0 ≤ w x)
    (hcomm : ∀ y : TF049.X N,
      (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x * |χ x - χ y|)) ≤ ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal (w x) *
        (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |χ x - χ y| * f y))) ≤
      ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) := by
  have hKm : Measurable (fun p : TF049.X N × TF049.X N => TF049.K N α (p.1 - p.2)) :=
    (TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)
  have hχdiff : Measurable (fun p : TF049.X N × TF049.X N => |χ p.1 - χ p.2|) :=
    ((hχm.comp measurable_fst).sub (hχm.comp measurable_snd)).abs
  have hFmeas : Measurable (fun p : TF049.X N × TF049.X N =>
      ENNReal.ofReal (TF049.K N α (p.1 - p.2) * w p.1 * |χ p.1 - χ p.2|) *
        ENNReal.ofReal (f p.2)) :=
    (((hKm.mul (hwm.comp measurable_fst)).mul hχdiff).ennreal_ofReal).mul
      ((hfm.comp measurable_snd).ennreal_ofReal)
  have hlhs : (∫⁻ x, ENNReal.ofReal (w x) *
      (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |χ x - χ y| * f y))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * w x * |χ x - χ y|) *
        ENNReal.ofReal (f y) := by
    refine lintegral_congr fun x => ?_
    have hm1 : Measurable (fun y : TF049.X N =>
        ENNReal.ofReal (TF049.K N α (x - y) * |χ x - χ y| * f y)) :=
      ((((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
        (measurable_const.sub hχm).abs).mul hfm).ennreal_ofReal
    rw [← lintegral_const_mul _ hm1]
    refine lintegral_congr fun y => ?_
    have hk : 0 ≤ TF049.K N α (x - y) := TF046S.riesz_pos hα hαN (x - y)
    have hd : 0 ≤ |χ x - χ y| := abs_nonneg _
    have hkw : 0 ≤ TF049.K N α (x - y) * w x * |χ x - χ y| := mul_nonneg (mul_nonneg hk (hwnn x)) hd
    rw [← ENNReal.ofReal_mul (hwnn x), ← ENNReal.ofReal_mul hkw]
    congr 1
    ring
  rw [hlhs, lintegral_lintegral_swap hFmeas.aemeasurable]
  calc
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x * |χ x - χ y|) * ENNReal.ofReal (f y))
      = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x * |χ x - χ y|)) *
          ENNReal.ofReal (f y) := by
        refine lintegral_congr fun y => ?_
        have hm2 : Measurable (fun x : TF049.X N =>
            ENNReal.ofReal (TF049.K N α (x - y) * w x * |χ x - χ y|)) :=
          ((((TF046S.riesz_meas N α).comp (measurable_id.sub measurable_const)).mul hwm).mul
            (hχm.sub measurable_const).abs).ennreal_ofReal
        rw [lintegral_mul_const _ hm2]
    _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (f y) := by
        refine lintegral_mono fun y => mul_le_mul_of_nonneg_right (hcomm y) zero_le
    _ = ENNReal.ofReal B * ∫⁻ y, ENNReal.ofReal (f y) :=
        lintegral_const_mul _ (hfm.ennreal_ofReal)

/-! ### Part 4: Global sign mass and off-collar localization steps -/

private lemma global_sign_masses_step {N : ℕ} {α p q CW Kw K₁ η : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p)
    (hCW : 0 < CW) (hKw : 0 < Kw) (hK₁ : 0 < K₁) (hη : 0 < η)
    (hmass2 : TF046M.mass N α ≤ 2) (hK1α : K₁ * α ≤ 1 / 4)
    (hη_bound : 2 * (CW * η ^ ((2 - 2 / p) / (2 / p - 1))) ≤ 1 / 4)
    {u₁ u₂ : TF049.X N → ℝ} (hu₁ : TF049.actual N α p q u₁) (hu₂ : TF049.actual N α p q u₂)
    (hint₁ : Integrable (TF046Ann.ρ p q u₁) volume) (hint₂ : Integrable (TF046Ann.ρ p q u₂) volume)
    (ha_le2 : ∀ x, TF046Ann.ρ p q u₁ x ≤ 2) (hb_le2 : ∀ x, TF046Ann.ρ p q u₂ x ≤ 2)
    {Wp : TF049.X N → ℝ} (hWp_meas : Measurable Wp) (hWp_pos : ∀ x, 0 < Wp x)
    (hWp_max : ∀ x, Wp x ≤ CW * (max (TF046Ann.ρ p q u₁ x) (TF046Ann.ρ p q u₂ x)) ^ (2 - 2 / p))
    (hWp_decay : ∀ x, Wp x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))))
    (hKa_int : ∀ x, Integrable (fun y => TF049.K N α (x - y) * TF046Ann.ρ p q u₁ y) volume)
    (hKb_int : ∀ x, Integrable (fun y => TF049.K N α (x - y) * TF046Ann.ρ p q u₂ y) volume)
    (hv_abs_le : ∀ x, |TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x| ≤
      Wp x * ∫ y, TF049.K N α (x - y) * |TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y|)
    (hcol_α : ∀ (w : TF049.X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1)))) →
      ∀ y : TF049.X N, (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x)) ≤
        ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α)) :
    let m : ℝ := 2 / p
    let Km : ℝ := m * (2 : ℝ) ^ (m - 1)
    let v : TF049.X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
    (η / (4 * Km)) * (∫ x, |v x|) ≤ (∫ x, max (v x) 0) ∧
    (η / (4 * Km)) * (∫ x, |v x|) ≤ (∫ x, max (-v x) 0) := by
  intro m Km v
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
  have hmass_pos : 0 < TF046M.mass N α := mass_pos_of_lt hN hα hαN
  let γ : ℝ := (2 - m) / (m - 1)
  have hKm : 0 < Km := by unfold Km; positivity
  let a : TF049.X N → ℝ := TF046Ann.ρ p q u₁
  let b : TF049.X N → ℝ := TF046Ann.ρ p q u₂
  let vp : TF049.X N → ℝ := fun x => max (v x) 0
  let vm : TF049.X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := TF049.actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := TF049.actual_rho_cont hN hp hp2 hq hu₂
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let Am : TF049.X N → ℝ := fun x => powSec m (a x) (b x)
  have hAm_meas : Measurable Am := by
    unfold Am powSec
    refine Measurable.ite (measurableSet_eq_fun ha_cont.measurable hb_cont.measurable) ?_ ?_
    · exact measurable_const.mul (ha_cont.measurable.pow_const (m - 1))
    · exact ((ha_cont.measurable.pow_const m).sub (hb_cont.measurable.pow_const m)).div
        (ha_cont.measurable.sub hb_cont.measurable)
  have hAm_ge : ∀ x, (max (a x) (b x)) ^ (m - 1) ≤ Am x :=
    fun x => powSec_ge_max hm1 (ha_pos x) (hb_pos x)
  have hAm_le : ∀ x, Am x ≤ Km :=
    fun x => powSec_le_upper hm1 (ha_pos x) (hb_pos x) (ha_le2 x) (hb_le2 x)
  have hAm_nn : ∀ x, 0 ≤ Am x := fun x =>
    (Real.rpow_nonneg (le_max_of_le_left (ha_pos x).le) _).trans (hAm_ge x)
  let Eη : Set (TF049.X N) := {x : TF049.X N | Am x ≤ η}
  have hEη_meas : MeasurableSet Eη := measurableSet_le hAm_meas measurable_const
  let wE : TF049.X N → ℝ := Eη.indicator Wp
  have hwE_meas : Measurable wE := hWp_meas.indicator hEη_meas
  have hwE_nn : ∀ x, 0 ≤ wE x := fun x => Set.indicator_nonneg (fun y _ => (hWp_pos y).le) x
  have hwE_decay : ∀ x, wE x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))) := fun x => by
    dsimp only [wE]
    by_cases hx : x ∈ Eη
    · rw [Set.indicator_of_mem hx]; exact hWp_decay x
    · rw [Set.indicator_of_notMem hx]; positivity
  have hwE_sup : ∀ x, wE x ≤ CW * η ^ γ := fun x => by
    dsimp only [wE]
    by_cases hx : x ∈ Eη
    · rw [Set.indicator_of_mem hx]
      have h1 : (max (a x) (b x)) ^ (m - 1) ≤ η := (hAm_ge x).trans hx
      have hmp : 0 < max (a x) (b x) := lt_max_of_lt_left (ha_pos x)
      have hm1p : 0 < m - 1 := by linarith
      have h2 : max (a x) (b x) ≤ η ^ (1 / (m - 1)) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hmp.le _) h1 (by positivity : 0 ≤ 1 / (m - 1))
        rwa [← Real.rpow_mul hmp.le, mul_one_div_cancel hm1p.ne', Real.rpow_one] at hpow
      have h3 : (max (a x) (b x)) ^ (2 - m) ≤ η ^ γ := by
        calc
          (max (a x) (b x)) ^ (2 - m) ≤ (η ^ (1 / (m - 1))) ^ (2 - m) :=
            Real.rpow_le_rpow hmp.le h2 (sub_pos.mpr hm2).le
          _ = η ^ γ := by
            rw [← Real.rpow_mul hη.le]
            congr 1; unfold γ; ring
      exact (hWp_max x).trans (mul_le_mul_of_nonneg_left h3 hCW.le)
    · rw [Set.indicator_of_notMem hx]; positivity
  have hB_nn : 0 ≤ TF046M.mass N α * (CW * η ^ γ) + K₁ * α := by positivity
  have hEη_int_le : (∫ x in Eη, |v x|) ≤ (1 / 2) * M := by
    have hcolE := hcol_α wE (CW * η ^ γ) (by positivity) hwE_meas hwE_nn hwE_sup hwE_decay
    have hton := lintegral_kernel_operator_le hα hαN hwE_meas
      (ha_cont.sub hb_cont).abs.measurable hwE_nn hcolE
    have hpt : ∀ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x) ≤
        ENNReal.ofReal (wE x) * (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |v y|)) := by
      intro x
      by_cases hx : x ∈ Eη
      · rw [Set.indicator_of_mem hx]
        have h1 : wE x = Wp x := Set.indicator_of_mem hx Wp
        rw [h1]
        have hKv_abs_int : Integrable (fun y => TF049.K N α (x - y) * |v y|) volume := by
          refine ((hKa_int x).add (hKb_int x)).mono'
            (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
              (ha_cont.sub hb_cont).abs.measurable).aestronglyMeasurable (.of_forall fun y => ?_)
          have hk := TF046S.riesz_pos hα hαN (x - y)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (abs_nonneg _))]
          have hab : |v y| ≤ a y + b y := by
            have := abs_sub (a y) (b y)
            rwa [abs_of_pos (ha_pos y), abs_of_pos (hb_pos y)] at this
          calc
            TF049.K N α (x - y) * |v y| ≤ TF049.K N α (x - y) * (a y + b y) :=
              mul_le_mul_of_nonneg_left hab hk
            _ = TF049.K N α (x - y) * a y + TF049.K N α (x - y) * b y := by ring
        rw [← ofReal_integral_eq_lintegral_ofReal hKv_abs_int
            (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)),
          ← ENNReal.ofReal_mul (hWp_pos x).le]
        exact ENNReal.ofReal_le_ofReal (hv_abs_le x)
      · rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]; exact zero_le
    have hlin : ∫⁻ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x) ≤
        ENNReal.ofReal ((TF046M.mass N α * (CW * η ^ γ) + K₁ * α) * M) := by
      calc
        ∫⁻ x, ENNReal.ofReal (Eη.indicator (fun z => |v z|) x)
          ≤ ∫⁻ x, ENNReal.ofReal (wE x) *
              (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |v y|)) := lintegral_mono hpt
        _ ≤ ENNReal.ofReal (TF046M.mass N α * (CW * η ^ γ) + K₁ * α) *
            ∫⁻ y, ENNReal.ofReal |v y| := hton
        _ = ENNReal.ofReal ((TF046M.mass N α * (CW * η ^ γ) + K₁ * α) * M) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hv_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul hB_nn]
    have hsub : Integrable (Eη.indicator (fun z => |v z|)) volume :=
      hv_abs_int.indicator hEη_meas
    rw [← ofReal_integral_eq_lintegral_ofReal hsub
      (.of_forall fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x)] at hlin
    rw [integral_indicator hEη_meas] at hlin
    have hreal : (∫ x in Eη, |v x|) ≤ (TF046M.mass N α * (CW * η ^ γ) + K₁ * α) * M :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB_nn hM_nn)).mp hlin
    have hcoeff : TF046M.mass N α * (CW * η ^ γ) + K₁ * α ≤ 1 / 2 := by
      have hm_mul : TF046M.mass N α * (CW * η ^ γ) ≤ 2 * (CW * η ^ γ) :=
        mul_le_mul_of_nonneg_right hmass2 (by positivity)
      linarith only [hm_mul, hη_bound, hK1α]
    exact hreal.trans (mul_le_mul_of_nonneg_right hcoeff hM_nn)
  have hAm_abs_int : Integrable (fun x => Am x * |v x|) volume :=
    (hv_abs_int.const_mul Km).mono' (hAm_meas.aestronglyMeasurable.mul hv_abs_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (abs_nonneg _))
  have hAm_vp_int : Integrable (fun x => Am x * vp x) volume :=
    (hvp_int.const_mul Km).mono' (hAm_meas.aestronglyMeasurable.mul hvp_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  have hAm_vm_int : Integrable (fun x => Am x * vm x) volume :=
    (hvm_int.const_mul Km).mono' (hAm_meas.aestronglyMeasurable.mul hvm_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  have hAm_abs_ge : η * (1 / 2) * M ≤ ∫ x, Am x * |v x| := by
    have hsplit : (∫ x in Eη, |v x|) + (∫ x in Eηᶜ, |v x|) = M :=
      integral_add_compl hEη_meas hv_abs_int
    have hcompl : (1 / 2) * M ≤ ∫ x in Eηᶜ, |v x| := by linarith only [hsplit, hEη_int_le]
    calc
      η * (1 / 2) * M = η * ((1 / 2) * M) := by ring
      _ ≤ η * ∫ x in Eηᶜ, |v x| := mul_le_mul_of_nonneg_left hcompl hη.le
      _ = ∫ x in Eηᶜ, η * |v x| := (integral_const_mul _ _).symm
      _ ≤ ∫ x in Eηᶜ, Am x * |v x| := by
        refine setIntegral_mono_on (hv_abs_int.integrableOn.const_mul η) hAm_abs_int.integrableOn
          hEη_meas.compl fun x hx => ?_
        have hgt : η < Am x := lt_of_not_ge hx
        exact mul_le_mul_of_nonneg_right hgt.le (abs_nonneg _)
      _ ≤ ∫ x, Am x * |v x| :=
        setIntegral_le_integral hAm_abs_int (.of_forall fun x => mul_nonneg (hAm_nn x) (abs_nonneg _))
  have hAm_bal : (∫ x, Am x * vp x) = ∫ x, Am x * vm x := by
    have h1 := (TF049.actual_scale_length_pos hN hp hp2 hq hu₁).2.2.1
    have h2 := (TF049.actual_scale_length_pos hN hp hp2 hq hu₂).2.2.1
    have hi1 : Integrable (fun x => (a x) ^ m) volume := integrable_of_integral_eq_one h1
    have hi2 : Integrable (fun x => (b x) ^ m) volume := integrable_of_integral_eq_one h2
    have hzero : (∫ x, ((a x) ^ m - (b x) ^ m)) = 0 := by
      rw [integral_sub hi1 hi2, h1, h2, sub_self]
    have hpt : (fun x => (a x) ^ m - (b x) ^ m) = (fun x => Am x * vp x - Am x * vm x) := by
      funext x
      have h1' := powSec_mul_sub (m := m) (s := a x) (t := b x)
      have hv_split : v x = vp x - vm x := by
        unfold vp vm; rcases le_total (v x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      change (a x) ^ m - (b x) ^ m = Am x * vp x - Am x * vm x
      rw [h1']
      change Am x * v x = _
      rw [hv_split]; ring
    rw [hpt, integral_sub hAm_vp_int hAm_vm_int] at hzero
    linarith only [hzero]
  have hAm_sum : (∫ x, Am x * vp x) + (∫ x, Am x * vm x) = ∫ x, Am x * |v x| := by
    rw [← integral_add hAm_vp_int hAm_vm_int]
    congr 1; funext x
    have habs : |v x| = vp x + vm x := by
      unfold vp vm; rcases le_total (v x) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    rw [habs]; ring
  constructor
  · have h1 : (η / 4) * M ≤ ∫ x, Am x * vp x := by linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vp x) ≤ Km * ∫ x, vp x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vp_int (hvp_int.const_mul Km) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    have h3 : (η / 4) * M ≤ Km * ∫ x, vp x := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h3]
  · have h1 : (η / 4) * M ≤ ∫ x, Am x * vm x := by linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vm x) ≤ Km * ∫ x, vm x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vm_int (hvm_int.const_mul Km) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    have h3 : (η / 4) * M ≤ Km * ∫ x, vm x := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h3]

private lemma off_collar_localization_step {N : ℕ} {α p q δ Kw K₁ K₂ κ' κ'' : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p) (hδ : 0 < δ)
    (hKw : 0 < Kw) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hκ'_pos : 0 < κ') (hκ''_lt : κ'' < 1)
    (hcontr : TF046M.mass N α * κ' + K₁ * α ≤ κ'')
    {u₁ u₂ : TF049.X N → ℝ} (hu₁ : TF049.actual N α p q u₁) (hu₂ : TF049.actual N α p q u₂)
    (hint₁ : Integrable (TF046Ann.ρ p q u₁) volume) (hint₂ : Integrable (TF046Ann.ρ p q u₂) volume)
    {Wp : TF049.X N → ℝ} (hWp_meas : Measurable Wp) (hWp_pos : ∀ x, 0 < Wp x)
    (hWp_decay : ∀ x, Wp x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))))
    (hWp_away : ∀ x, TF046M.away (TF046Ann.R N) (δ / 2) x → Wp x ≤ κ')
    (hKa_int : ∀ x, Integrable (fun y => TF049.K N α (x - y) * TF046Ann.ρ p q u₁ y) volume)
    (hKb_int : ∀ x, Integrable (fun y => TF049.K N α (x - y) * TF046Ann.ρ p q u₂ y) volume)
    (hv_eq : ∀ x, TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x =
      Wp x * ∫ y, TF049.K N α (x - y) * (TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y))
    (hcol_α : ∀ (w : TF049.X N → ℝ) (Mw : ℝ), 0 ≤ Mw → Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Mw) → (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1)))) →
      ∀ y : TF049.X N, (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x)) ≤
        ENNReal.ofReal (TF046M.mass N α * Mw + K₁ * α))
    (hcomm_α : ∀ (w : TF049.X N → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1)))) →
      ∀ y : TF049.X N, (∫⁻ x, ENNReal.ofReal (TF049.K N α (x - y) * w x *
        |TF046M.cut (TF046Ann.R N) δ x - TF046M.cut (TF046Ann.R N) δ y|)) ≤
        ENNReal.ofReal (K₂ * (1 / δ + 1) * α)) :
    let v : TF049.X N → ℝ := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
    (∫ x in (TF049.collar N δ)ᶜ, |v x|) ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * (∫ x, |v x|) := by
  intro v
  have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
  have hmass_pos : 0 < TF046M.mass N α := mass_pos_of_lt hN hα hαN
  let a : TF049.X N → ℝ := TF046Ann.ρ p q u₁
  let b : TF049.X N → ℝ := TF046Ann.ρ p q u₂
  let M : ℝ := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := TF049.actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := TF049.actual_rho_cont hN hp hp2 hq hu₂
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let χ : TF049.X N → ℝ := TF046M.cut (TF046Ann.R N) δ
  have hχ_meas : Measurable χ := by unfold χ TF046M.cut; fun_prop
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => TF046M.cut_01 (TF046Ann.R N) δ x
  let Qset : Set (TF049.X N) := {x : TF049.X N | TF046M.away (TF046Ann.R N) (δ / 2) x}
  have hQset_meas : MeasurableSet Qset := by
    unfold Qset TF046M.away
    exact measurableSet_le measurable_const ((measurable_norm.sub measurable_const).abs)
  let wQ : TF049.X N → ℝ := Qset.indicator Wp
  have hwQ_meas : Measurable wQ := hWp_meas.indicator hQset_meas
  have hwQ_nn : ∀ x, 0 ≤ wQ x := fun x => Set.indicator_nonneg (fun y _ => (hWp_pos y).le) x
  have hwQ_decay : ∀ x, wQ x ≤ Kw * (1 + ‖x‖) ^ (-((N : ℝ) * (p - 1))) := fun x => by
    dsimp only [wQ]
    by_cases hx : x ∈ Qset
    · rw [Set.indicator_of_mem hx]; exact hWp_decay x
    · rw [Set.indicator_of_notMem hx]; positivity
  have hwQ_sup : ∀ x, wQ x ≤ κ' := fun x => by
    dsimp only [wQ]
    by_cases hx : x ∈ Qset
    · rw [Set.indicator_of_mem hx]; exact hWp_away x hx
    · rw [Set.indicator_of_notMem hx]; exact hκ'_pos.le
  let f : TF049.X N → ℝ := fun x => χ x * v x
  have hf_meas : Measurable f := hχ_meas.mul (ha_cont.sub hb_cont).measurable
  have hf_abs_int : Integrable (fun x => |f x|) volume :=
    hv_abs_int.mono' hf_meas.abs.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hχ_01 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 x).2)
  have hf_pt : ∀ x, ENNReal.ofReal |f x| ≤
      ENNReal.ofReal (wQ x) * (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |f y|)) +
      ENNReal.ofReal (Wp x) *
        (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |χ x - χ y| * |v y|)) := by
    intro x
    by_cases hx : x ∈ Qset
    · have hwQx : wQ x = Wp x := Set.indicator_of_mem hx Wp
      rw [hwQx]
      have hKab_int : Integrable (fun y => TF049.K N α (x - y) * (a y + b y)) volume := by
        have : (fun y => TF049.K N α (x - y) * (a y + b y)) =
            (fun y => TF049.K N α (x - y) * a y + TF049.K N α (x - y) * b y) := by funext y; ring
        rw [this]
        exact (hKa_int x).add (hKb_int x)
      have hKf_int : Integrable (fun y => TF049.K N α (x - y) * |f y|) volume :=
        hKab_int.mono' (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
          hf_meas.abs).aestronglyMeasurable (.of_forall fun y => by
          have hk := TF046S.riesz_pos hα hαN (x - y)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (abs_nonneg _))]
          have h1 : |f y| ≤ |v y| := by
            simp only [f, abs_mul, abs_of_nonneg (hχ_01 y).1]
            exact mul_le_of_le_one_left (abs_nonneg _) (hχ_01 y).2
          have h2 : |v y| ≤ a y + b y := by
            have := abs_sub (a y) (b y)
            rwa [abs_of_pos (ha_pos y), abs_of_pos (hb_pos y)] at this
          exact mul_le_mul_of_nonneg_left (h1.trans h2) hk)
      have hKcomm_int : Integrable (fun y => TF049.K N α (x - y) * |χ x - χ y| * |v y|) volume :=
        hKab_int.mono' ((((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
          (measurable_const.sub hχ_meas).abs).mul
            (ha_cont.sub hb_cont).abs.measurable).aestronglyMeasurable
          (.of_forall fun y => by
          have hk := TF046S.riesz_pos hα hαN (x - y)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hχd : |χ x - χ y| ≤ 1 := by
            obtain ⟨h1, h2⟩ := hχ_01 x
            obtain ⟨h3, h4⟩ := hχ_01 y
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |v y| ≤ a y + b y := by
            have := abs_sub (a y) (b y)
            rwa [abs_of_pos (ha_pos y), abs_of_pos (hb_pos y)] at this
          calc
            TF049.K N α (x - y) * |χ x - χ y| * |v y| ≤ TF049.K N α (x - y) * 1 * (a y + b y) := by
              rw [mul_one]
              exact mul_le_mul (mul_le_of_le_one_right hk hχd) h2 (abs_nonneg _) hk
            _ = TF049.K N α (x - y) * (a y + b y) := by ring)
      have hreal : |f x| ≤ Wp x * (∫ y, TF049.K N α (x - y) * |f y|) +
          Wp x * (∫ y, TF049.K N α (x - y) * |χ x - χ y| * |v y|) := by
        have hfx : f x = Wp x * ∫ y, TF049.K N α (x - y) * (χ x * v y) := by
          dsimp only [f, v]
          rw [hv_eq x]
          have hmul : χ x * (Wp x * ∫ y, TF049.K N α (x - y) *
                (TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y)) =
              Wp x * (χ x * ∫ y, TF049.K N α (x - y) *
                (TF046Ann.ρ p q u₁ y - TF046Ann.ρ p q u₂ y)) := by ring
          rw [hmul, ← integral_const_mul]
          congr 1
          apply integral_congr_ae
          filter_upwards with y
          ring
        rw [hfx, abs_mul, abs_of_pos (hWp_pos x), ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hWp_pos x).le
        have htri : |∫ y, TF049.K N α (x - y) * (χ x * v y)| ≤
            ∫ y, (TF049.K N α (x - y) * |f y| + TF049.K N α (x - y) * |χ x - χ y| * |v y|) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hKf_int.add hKcomm_int) (.of_forall fun y => ?_)
          have hk := TF046S.riesz_pos hα hαN (x - y)
          change ‖TF049.K N α (x - y) * (χ x * v y)‖ ≤
            TF049.K N α (x - y) * |f y| + TF049.K N α (x - y) * |χ x - χ y| * |v y|
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
          have hsplit : χ x * v y = f y + (χ x - χ y) * v y := by dsimp only [f]; ring
          have hle : |χ x * v y| ≤ |f y| + |χ x - χ y| * |v y| := by
            rw [hsplit]
            calc
              |f y + (χ x - χ y) * v y| ≤ |f y| + |(χ x - χ y) * v y| := abs_add_le _ _
              _ = |f y| + |χ x - χ y| * |v y| := by rw [abs_mul (χ x - χ y)]
          calc
            TF049.K N α (x - y) * |χ x * v y| ≤
                TF049.K N α (x - y) * (|f y| + |χ x - χ y| * |v y|) :=
              mul_le_mul_of_nonneg_left hle hk
            _ = _ := by ring
        rw [integral_add hKf_int hKcomm_int] at htri
        exact htri
      rw [← ofReal_integral_eq_lintegral_ofReal hKf_int
            (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)),
          ← ofReal_integral_eq_lintegral_ofReal hKcomm_int
            (.of_forall fun y => by have := TF046S.riesz_pos hα hαN (x - y); positivity),
          ← ENNReal.ofReal_mul (hWp_pos x).le, ← ENNReal.ofReal_mul (hWp_pos x).le,
          ← ENNReal.ofReal_add (mul_nonneg (hWp_pos x).le (integral_nonneg fun _ =>
            mul_nonneg (TF046S.riesz_pos hα hαN _) (abs_nonneg _)))
            (mul_nonneg (hWp_pos x).le (integral_nonneg fun y => by
              have := TF046S.riesz_pos hα hαN (x - y); positivity))]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hχ0 : χ x = 0 := TF046M.cut_zero hδ x hx
      simp only [f, hχ0, zero_mul, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hcolQ := hcol_α wQ κ' hκ'_pos.le hwQ_meas hwQ_nn hwQ_sup hwQ_decay
  have hcommW := hcomm_α Wp hWp_meas (fun x => (hWp_pos x).le) hWp_decay
  have htonQ := lintegral_kernel_operator_le hα hαN hwQ_meas hf_meas.abs hwQ_nn hcolQ
  have htonC := lintegral_comm_operator_le hα hαN hWp_meas (ha_cont.sub hb_cont).abs.measurable
    hχ_meas (fun x => (hWp_pos x).le) hcommW
  have hB1_nn : 0 ≤ TF046M.mass N α * κ' + K₁ * α := by positivity
  have hB2_nn : 0 ≤ K₂ * (1 / δ + 1) * α := by positivity
  have hf_int_nn : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
  have hf_int_bound : (∫ x, |f x|) ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * M := by
    have hprod_m : Measurable (fun z : TF049.X N × TF049.X N =>
        ENNReal.ofReal (TF049.K N α (z.1 - z.2) * |f z.2|)) :=
      (((TF046S.riesz_meas N α).comp (measurable_fst.sub measurable_snd)).mul
        (hf_meas.abs.comp measurable_snd)).ennreal_ofReal
    have hm1' : Measurable (fun x => ENNReal.ofReal (wQ x) *
        ∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |f y|)) :=
      hwQ_meas.ennreal_ofReal.mul hprod_m.lintegral_prod_right'
    have hlin : (∫⁻ x, ENNReal.ofReal |f x|) ≤
        ENNReal.ofReal ((TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
          (K₂ * (1 / δ + 1) * α) * M) := by
      calc
        (∫⁻ x, ENNReal.ofReal |f x|)
          ≤ ∫⁻ x, (ENNReal.ofReal (wQ x) *
                (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |f y|)) +
              ENNReal.ofReal (Wp x) *
                (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |χ x - χ y| * |v y|))) :=
            lintegral_mono hf_pt
        _ = (∫⁻ x, ENNReal.ofReal (wQ x) *
                (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |f y|))) +
            (∫⁻ x, ENNReal.ofReal (Wp x) *
                (∫⁻ y, ENNReal.ofReal (TF049.K N α (x - y) * |χ x - χ y| * |v y|))) :=
            lintegral_add_left hm1' _
        _ ≤ ENNReal.ofReal (TF046M.mass N α * κ' + K₁ * α) * (∫⁻ y, ENNReal.ofReal |f y|) +
            ENNReal.ofReal (K₂ * (1 / δ + 1) * α) * (∫⁻ y, ENNReal.ofReal |v y|) :=
            by exact add_le_add htonQ htonC
        _ = ENNReal.ofReal ((TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
              (K₂ * (1 / δ + 1) * α) * M) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hf_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ofReal_integral_eq_lintegral_ofReal hv_abs_int (.of_forall fun _ => abs_nonneg _),
              ← ENNReal.ofReal_mul hB1_nn, ← ENNReal.ofReal_mul hB2_nn,
              ← ENNReal.ofReal_add (mul_nonneg hB1_nn hf_int_nn) (mul_nonneg hB2_nn hM_nn)]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_abs_int (.of_forall fun _ => abs_nonneg _)] at hlin
    have hreal : (∫ x, |f x|) ≤ (TF046M.mass N α * κ' + K₁ * α) * (∫ x, |f x|) +
        (K₂ * (1 / δ + 1) * α) * M :=
      (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hB1_nn hf_int_nn)
        (mul_nonneg hB2_nn hM_nn))).mp hlin
    have hstep : (1 - κ'') * (∫ x, |f x|) ≤ (K₂ * (1 / δ + 1) * α) * M := by
      have hm := mul_le_mul_of_nonneg_right hcontr hf_int_nn
      linarith only [hreal, hm]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hκ''_lt)]
    linarith only [hstep]
  have hcollar_meas : MeasurableSet (TF049.collar N δ) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have h1 : (∫ x in (TF049.collar N δ)ᶜ, |v x|) ≤ ∫ x in (TF049.collar N δ)ᶜ, |f x| := by
    refine setIntegral_mono_on hv_abs_int.integrableOn hf_abs_int.integrableOn
      hcollar_meas.compl fun x hx => ?_
    have haway : TF046M.away (TF046Ann.R N) δ x := by
      unfold TF046M.away
      unfold TF049.collar at hx
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with hlo | hhi
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp only [f, χ, TF046M.cut_one hδ x haway, one_mul, le_rfl]
  calc
    (∫ x in (TF049.collar N δ)ᶜ, |v x|) ≤ ∫ x in (TF049.collar N δ)ᶜ, |f x| := h1
    _ ≤ ∫ x, |f x| := setIntegral_le_integral hf_abs_int (.of_forall fun _ => abs_nonneg _)
    _ ≤ (K₂ * (1 / δ + 1) / (1 - κ'')) * α * M := hf_int_bound

/-! ### Part 5: Main uniform-in-q localization theorem (`uniform_collar_sign_masses`) -/

theorem uniform_collar_sign_masses {N : ℕ} {p q₀ : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p < q₀)
    (hCpk : ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
      ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
        TF049.actual N α p q u →
        |TF049.Cval N α p q u - 1| < e ∧ |TF046Ann.ρ p q u 0 - 1| < e)
    (hann : ∀ δ : ℝ, 0 < δ → δ < TF046Ann.R N / 4 → ∀ e : ℝ, 0 < e →
      ∃ d : ℝ, 0 < d ∧ d ≤ TF049.bound N p ∧
        ∀ α q : ℝ, 0 < α → α < d → q₀ ≤ q → ∀ u : TF049.X N → ℝ,
          TF049.actual N α p q u →
          (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - δ →
            |TF046Ann.ρ p q u x - 1| < e ∧
            |TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) +
              (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1) - 1| < e) ∧
          (∀ x : TF049.X N, TF046Ann.R N + δ ≤ ‖x‖ → |TF046Ann.ρ p q u x| < e)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ δ : ℝ, 0 < δ → δ < TF046Ann.R N / 4 →
      ∃ d_loc : ℝ, 0 < d_loc ∧ d_loc ≤ TF049.bound N p ∧
        ∀ α q : ℝ, 0 < α → α < d_loc → q₀ ≤ q → ∀ u₁ u₂ : TF049.X N → ℝ,
          TF049.actual N α p q u₁ → TF049.actual N α p q u₂ →
          let v := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
          let vp := fun x => max (v x) 0
          let vm := fun x => max (-v x) 0
          let M := ∫ x, |v x|
          c₀ * M ≤ (∫ x in TF049.collar N δ, vp x) ∧
          c₀ * M ≤ (∫ x in TF049.collar N δ, vm x) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hq₀2 : 0 < q₀ - 2 := by linarith
  let m : ℝ := 2 / p
  let n₀ : ℝ := q₀ / p
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hm0 : 0 < m := by linarith
  have h2m_pos : 0 < 2 - m := sub_pos.mpr hm2
  have hn₀2 : 2 < n₀ := (lt_div_iff₀ hp0).mpr hq₀
  let β : ℝ := (N : ℝ) * (p - 1)
  have hβ0 : 0 < β := mul_pos hNpos (sub_pos.mpr hp)
  have hβN : β < (N : ℝ) := by unfold β; nlinarith only [hNpos, hp2]
  let tmin₀ : ℝ := (q₀ - 2 * p) / (p * (q₀ - 2))
  have htmin₀ : 0 < tmin₀ := div_pos (by linarith) (mul_pos hp0 hq₀2)
  let CW : ℝ := (1 / 2 * (tmin₀ * (m - 1)))⁻¹
  have hCW : 0 < CW :=
    inv_pos.mpr (mul_pos (by norm_num) (mul_pos htmin₀ (sub_pos.mpr hm1)))
  let Bvol : ℝ := volume.real (Metric.closedBall (0 : TF049.X N) 1)
  have hBvol : 0 < Bvol := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  let Ctail : ℝ := ((2 : ℝ) ^ N * ((2 : ℝ) ^ m + 1 / Bvol)) ^ (p - 1)
  have hCtail : 0 < Ctail := by unfold Ctail; positivity
  let Kw : ℝ := CW * Ctail
  have hKw : 0 < Kw := mul_pos hCW hCtail
  obtain ⟨K₁, hK₁, hcol_bound⟩ := TF049.column_bound hN hβ0 hβN hKw
  obtain ⟨K₂, hK₂, hcomm_bound⟩ := TF049.comm_column_bound hN hβ0 hβN hKw
  let γ : ℝ := (2 - m) / (m - 1)
  have hγ : 0 < γ := div_pos h2m_pos (sub_pos.mpr hm1)
  let η : ℝ := min 1 ((1 / (8 * CW)) ^ (1 / γ))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_bound : 2 * (CW * η ^ γ) ≤ 1 / 4 := by
    have hle : η ≤ (1 / (8 * CW)) ^ (1 / γ) := min_le_right _ _
    have hpow : η ^ γ ≤ 1 / (8 * CW) := by
      calc
        η ^ γ ≤ ((1 / (8 * CW)) ^ (1 / γ)) ^ γ := Real.rpow_le_rpow hη.le hle hγ.le
        _ = 1 / (8 * CW) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg zero_le_two hCW.le)
    have hsimp : 2 * CW * (1 / (8 * CW)) = 1 / 4 := by field_simp [hCW.ne']; ring
    linarith only [hmul, hsimp]
  let Km : ℝ := m * (2 : ℝ) ^ (m - 1)
  have hKm : 0 < Km := by unfold Km; positivity
  let c_sign : ℝ := η / (4 * Km)
  have hc_sign : 0 < c_sign := div_pos hη (by positivity)
  let c₀ : ℝ := c_sign / 2
  have hc₀ : 0 < c₀ := half_pos hc_sign
  let L₀ : ℝ := 1 + (2 - m) * (n₀ - 2) / 2
  have hL₀_gt1 : 1 < L₀ := by
    unfold L₀
    have : 0 < (2 - m) * (n₀ - 2) / 2 := by
      have : 0 < n₀ - 2 := sub_pos.mpr hn₀2
      positivity
    linarith
  have hL₀_pos : 0 < L₀ := by linarith
  let L₁ : ℝ := (1 + L₀) / 2
  have hL₁_gt1 : 1 < L₁ := by unfold L₁; linarith
  have hL₁_lt : L₁ < L₀ := by unfold L₁; linarith
  have hL₁_pos : 0 < L₁ := by linarith
  let L_mid : ℝ := (L₀ + L₁) / 2
  have hLmid_gt : L₁ < L_mid := by unfold L_mid; linarith
  have hLmid_pos : 0 < L_mid := by linarith
  let κ_u : ℝ := (1 / L₁ + 1) / 2
  have h1L₁_lt1 : 1 / L₁ < 1 := (div_lt_one hL₁_pos).mpr hL₁_gt1
  have hκu_gt : 1 / L₁ < κ_u := by unfold κ_u; linarith
  have hκu_lt1 : κ_u < 1 := by unfold κ_u; linarith
  have hκu_pos : 0 < κ_u := by
    have : 0 < 1 / L₁ := div_pos zero_lt_one hL₁_pos
    linarith
  let κ'' : ℝ := (κ_u + 1) / 2
  have hκ''_lt : κ'' < 1 := by unfold κ''; linarith
  have hκu_lt_κ'' : κ_u < κ'' := by unfold κ''; linarith
  let N_big : ℝ := max n₀ (1 + 16 * L₀ / (2 - m))
  have hN_big_pos : 0 < N_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hκL_gt1 : 1 < κ_u * L₁ := by
    have := mul_lt_mul_of_pos_right hκu_gt hL₁_pos
    rwa [one_div_mul_cancel hL₁_pos.ne'] at this
  let e_C : ℝ := min (1 / 2) (1 - 1 / (κ_u * L₁))
  have he_C : 0 < e_C := lt_min (by norm_num) (sub_pos.mpr ((div_lt_one (by positivity)).mpr hκL_gt1))
  let ratio : ℝ := L₁ / L_mid
  have hratio_pos : 0 < ratio := div_pos hL₁_pos hLmid_pos
  have hratio_lt1 : ratio < 1 := (div_lt_one hLmid_pos).mpr hLmid_gt
  have hinv_pos : 0 < L_mid / L₁ - 1 := sub_pos.mpr ((one_lt_div hL₁_pos).mpr hLmid_gt)
  have hpow_pos : 0 < 1 - ratio ^ (1 / N_big) :=
    sub_pos.mpr (Real.rpow_lt_one hratio_pos.le hratio_lt1 (div_pos zero_lt_one hN_big_pos))
  let e_ann : ℝ := min (1 / 4) (min ((2 - m) / 16)
    (min ((κ_u / CW) ^ (1 / (2 - m))) (min (L_mid / L₁ - 1) (1 - ratio ^ (1 / N_big)))))
  have he_ann : 0 < e_ann := by unfold e_ann; positivity
  let d_θ : ℝ := (N : ℝ) * (2 - m) / (4 * m)
  have hd_θ : 0 < d_θ := by unfold d_θ; positivity
  let d_lin : ℝ := (N : ℝ) * (L₀ - L₁) / (m * N_big)
  have hd_lin : 0 < d_lin := by
    unfold d_lin
    have : 0 < L₀ - L₁ := sub_pos.mpr hL₁_lt
    positivity
  obtain ⟨d_mass, hd_mass, hmass_le⟩ :=
    Metric.eventually_nhds_iff.mp
      ((TF046M.mass_at_zero hN).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨d_C, hd_C, _, hC_near⟩ := hCpk e_C he_C
  have htend_contr : Tendsto (fun α : ℝ => TF046M.mass N α * κ_u + K₁ * α) (𝓝 0) (𝓝 κ_u) := by
    simpa using ((TF046M.mass_at_zero hN).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul tendsto_id)
  obtain ⟨d_contr, hd_contr, hcontr_le⟩ :=
    Metric.eventually_nhds_iff.mp (htend_contr.eventually (gt_mem_nhds hκu_lt_κ''))
  refine ⟨c₀, hc₀, ?_⟩
  intro δ hδ hδR
  obtain ⟨d_ann, hd_ann, _, hann_near⟩ := hann (δ / 2) (by positivity)
    (show δ / 2 < TF046Ann.R N / 4 by linarith) e_ann he_ann
  let L_loc : ℝ := K₂ * (1 / δ + 1) / (1 - κ'')
  have hL_loc : 0 < L_loc := div_pos (mul_pos hK₂ (by positivity)) (sub_pos.mpr hκ''_lt)
  let d_loc : ℝ := min (TF049.bound N p) (min (β / 2) (min d_mass (min d_C
    (min (1 / (4 * K₁)) (min d_θ (min d_lin (min d_ann (min d_contr (c₀ / L_loc)))))))))
  have hd_loc_pos : 0 < d_loc := by
    unfold d_loc
    have hbp := TF049.bound_pos hN hp
    positivity
  refine ⟨d_loc, hd_loc_pos, min_le_left _ _, ?_⟩
  intro α q hα hα_loc hq_ge u₁ u₂ hu₁ hu₂
  have hq : 2 * p < q := hq₀.trans_le hq_ge
  let n : ℝ := q / p
  have hn2 : 2 < n := (lt_div_iff₀ hp0).mpr hq
  have hn1 : 1 < n := by linarith
  have hα_b : α < TF049.bound N p := lt_of_lt_of_le hα_loc (min_le_left _ _)
  have h1 := lt_of_lt_of_le hα_loc (min_le_right _ _)
  have hα_β2 : α ≤ β / 2 := (lt_of_lt_of_le h1 (min_le_left _ _)).le
  have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hα_mass : α < d_mass := lt_of_lt_of_le h2 (min_le_left _ _)
  have h3 := lt_of_lt_of_le h2 (min_le_right _ _)
  have hα_C : α < d_C := lt_of_lt_of_le h3 (min_le_left _ _)
  have h4 := lt_of_lt_of_le h3 (min_le_right _ _)
  have hα_K1 : α < 1 / (4 * K₁) := lt_of_lt_of_le h4 (min_le_left _ _)
  have h5 := lt_of_lt_of_le h4 (min_le_right _ _)
  have hα_θ : α < d_θ := lt_of_lt_of_le h5 (min_le_left _ _)
  have h6 := lt_of_lt_of_le h5 (min_le_right _ _)
  have hα_lin : α < d_lin := lt_of_lt_of_le h6 (min_le_left _ _)
  have h7 := lt_of_lt_of_le h6 (min_le_right _ _)
  have hα_ann : α < d_ann := lt_of_lt_of_le h7 (min_le_left _ _)
  have h8 := lt_of_lt_of_le h7 (min_le_right _ _)
  have hα_contr : α < d_contr := lt_of_lt_of_le h8 (min_le_left _ _)
  have hα_Lloc : α < c₀ / L_loc := lt_of_lt_of_le h8 (min_le_right _ _)
  have hαN : α < (N : ℝ) := hα_b.trans_le TF049.bound_le_N
  have hαβ : α < β := hα_b.trans_le TF049.bound_le_beta
  have hmass2 : TF046M.mass N α ≤ 2 :=
    (hmass_le (show dist α 0 < d_mass by simpa [Real.dist_eq, abs_of_pos hα] using hα_mass)).le
  have hK1α : K₁ * α ≤ 1 / 4 := by
    have := mul_lt_mul_of_pos_left hα_K1 hK₁
    have hsimp : K₁ * (1 / (4 * K₁)) = 1 / 4 := by field_simp [hK₁.ne']
    linarith only [this, hsimp]
  have hcontr : TF046M.mass N α * κ_u + K₁ * α ≤ κ'' :=
    (hcontr_le (show dist α 0 < d_contr by simpa [Real.dist_eq, abs_of_pos hα] using hα_contr)).le
  have hLloc_le : L_loc * α ≤ c₀ := by
    have := mul_lt_mul_of_pos_left hα_Lloc hL_loc
    rw [mul_div_cancel₀ _ hL_loc.ne'] at this
    exact this.le
  have hint₁ : Integrable (TF046Ann.ρ p q u₁) volume :=
    TF049.actual_rho_integrable hN hp hp2 hq hα hα_b hu₁
  have hint₂ : Integrable (TF046Ann.ρ p q u₂) volume :=
    TF049.actual_rho_integrable hN hp hp2 hq hα hα_b hu₂
  let a : TF049.X N → ℝ := TF046Ann.ρ p q u₁
  let b : TF049.X N → ℝ := TF046Ann.ρ p q u₂
  let v : TF049.X N → ℝ := fun x => a x - b x
  let vp : TF049.X N → ℝ := fun x => max (v x) 0
  let vm : TF049.X N → ℝ := fun x => max (-v x) 0
  let M : ℝ := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := TF049.actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := TF049.actual_rho_cont hN hp hp2 hq hu₂
  have hv_int : Integrable v volume := hint₁.sub hint₂
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hCeq : TF049.Cval N α p q u₁ = TF049.Cval N α p q u₂ :=
    TF049.actual_Cval_eq hN hp hp2 hq hα hα_b hu₁ hu₂
  let C₀ : ℝ := TF049.Cval N α p q u₁
  have hC₀_pos : 0 < C₀ := TF049.actual_Cval_pos hN hp hp2 hq hα hα_b hu₁
  have hCpk1 := hC_near α q hα hα_C hq_ge u₁ hu₁
  have hCpk2 := hC_near α q hα hα_C hq_ge u₂ hu₂
  have he_C_half : e_C ≤ 1 / 2 := min_le_left _ _
  have he_C_κ : e_C ≤ 1 - 1 / (κ_u * L₁) := min_le_right _ _
  have hC₀_half : 1 / 2 ≤ C₀ := by
    linarith only [(abs_lt.mp hCpk1.1).1, he_C_half]
  have hC₀_κ : 1 / (κ_u * L₁) ≤ C₀ := by
    linarith only [(abs_lt.mp hCpk1.1).1, he_C_κ]
  have ha0_le2 : a 0 ≤ 2 := by
    linarith only [(abs_lt.mp hCpk1.2).2, he_C_half]
  have hb0_le2 : b 0 ≤ 2 := by
    linarith only [(abs_lt.mp hCpk2.2).2, he_C_half]
  have ha_le2 : ∀ x, a x ≤ 2 := fun x =>
    (TF049.actual_rho_mono hN hp hp2 hq hu₁ (by simp : ‖(0 : TF049.X N)‖ ≤ ‖x‖)).trans ha0_le2
  have hb_le2 : ∀ x, b x ≤ 2 := fun x =>
    (TF049.actual_rho_mono hN hp hp2 hq hu₂ (by simp : ‖(0 : TF049.X N)‖ ≤ ‖x‖)).trans hb0_le2
  let θ0 : ℝ := TF046Ann.θ N p q α
  obtain ⟨hθ_lo, hθ_hi⟩ := theta_uniform_lower hNpos hp hq₀ hq_ge hα hαβ
  have hθ_pos : 0 < θ0 := htmin₀.trans_le hθ_lo
  have hθ_up : θ0 ≤ (3 * m + 2) / 8 := theta_uniform_upper hNpos hp hp2 hq hα_θ.le
  let S : TF049.X N → ℝ := fun x => secVal θ0 m n (a x) (b x)
  let Wp : TF049.X N → ℝ := fun x => (C₀ * S x)⁻¹
  have hS_meas : Measurable S := by
    unfold S secVal gFn dgFn
    refine Measurable.ite (measurableSet_eq_fun ha_cont.measurable hb_cont.measurable) ?_ ?_
    · exact (measurable_const.mul (ha_cont.measurable.pow_const (m - 2))).add
        (measurable_const.mul (ha_cont.measurable.pow_const (n - 2)))
    · exact (((measurable_const.mul (ha_cont.measurable.pow_const (m - 1))).add
        (measurable_const.mul (ha_cont.measurable.pow_const (n - 1)))).sub
        ((measurable_const.mul (hb_cont.measurable.pow_const (m - 1))).add
        (measurable_const.mul (hb_cont.measurable.pow_const (n - 1))))).div
        (ha_cont.measurable.sub hb_cont.measurable)
  have hWp_meas : Measurable Wp := (measurable_const.mul hS_meas).inv
  have hS_lower : ∀ x, tmin₀ * (m - 1) * (max (a x) (b x)) ^ (m - 2) ≤ S x := by
    intro x
    have h1' := secVal_lower_max hθ_pos hθ_hi hm1 hm2 hn1 (ha_pos x) (hb_pos x)
    have h2' : tmin₀ * (m - 1) * (max (a x) (b x)) ^ (m - 2) ≤
        θ0 * (m - 1) * (max (a x) (b x)) ^ (m - 2) := by
      have hm1p : 0 ≤ m - 1 := by linarith
      have hrp : 0 ≤ (max (a x) (b x)) ^ (m - 2) :=
        Real.rpow_nonneg (le_max_of_le_left (ha_pos x).le) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_lo hm1p) hrp
    exact h2'.trans h1'
  have hS_pos : ∀ x, 0 < S x := fun x => by
    have hm1p : 0 < m - 1 := by linarith
    have hmp : 0 < max (a x) (b x) := lt_max_of_lt_left (ha_pos x)
    exact lt_of_lt_of_le (by positivity) (hS_lower x)
  have hWp_pos : ∀ x, 0 < Wp x := fun x => inv_pos.mpr (mul_pos hC₀_pos (hS_pos x))
  have hWp_max : ∀ x, Wp x ≤ CW * (max (a x) (b x)) ^ (2 - m) := by
    intro x
    have hmp : 0 < max (a x) (b x) := lt_max_of_lt_left (ha_pos x)
    have hm1p : 0 < m - 1 := by linarith
    have hden : 1 / 2 * (tmin₀ * (m - 1)) * (max (a x) (b x)) ^ (m - 2) ≤ C₀ * S x := by
      have h1' : 1 / 2 * (tmin₀ * (m - 1) * (max (a x) (b x)) ^ (m - 2)) ≤ C₀ * S x :=
        mul_le_mul hC₀_half (hS_lower x) (by positivity) hC₀_pos.le
      linarith only [h1']
    calc
      Wp x = (C₀ * S x)⁻¹ := rfl
      _ ≤ (1 / 2 * (tmin₀ * (m - 1)) * (max (a x) (b x)) ^ (m - 2))⁻¹ :=
        inv_anti₀ (by positivity) hden
      _ = CW * (max (a x) (b x)) ^ (2 - m) := by
        unfold CW
        rw [mul_inv, ← Real.rpow_neg hmp.le, show -(m - 2) = 2 - m by ring]
  have hWp_decay : ∀ x, Wp x ≤ Kw * (1 + ‖x‖) ^ (-β) := by
    intro x
    have ha_tail := TF046.rho_tail hp ha_pos (fun y z h => TF049.actual_rho_mono hN hp hp2 hq hu₁ h)
      (TF049.actual_scale_length_pos hN hp hp2 hq hu₁).2.2.1 ha0_le2 x
    have hb_tail := TF046.rho_tail hp hb_pos (fun y z h => TF049.actual_rho_mono hN hp hp2 hq hu₂ h)
      (TF049.actual_scale_length_pos hN hp hp2 hq hu₂).2.2.1 hb0_le2 x
    have hmax_tail : (max (a x) (b x)) ^ (2 - m) ≤ Ctail * (1 + ‖x‖) ^ (-β) := by
      rcases le_total (a x) (b x) with hab | hba
      · rw [max_eq_right hab]
        simpa only [m, β, Ctail, Bvol, neg_mul] using hb_tail
      · rw [max_eq_left hba]
        simpa only [m, β, Ctail, Bvol, neg_mul] using ha_tail
    exact (hWp_max x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmax_tail hCW.le)
  have hKa_int : ∀ x, Integrable (fun y => TF049.K N α (x - y) * a y) volume := by
    intro x
    by_contra hnot
    have h0 : TF049.pot N α p q u₁ x = 0 := integral_undef hnot
    have heu := TF049.actual_pot_euler hN hp hp2 hq hα hα_b hu₁ x
    rw [h0] at heu
    have hpos : 0 < C₀ * gFn θ0 m n (a x) := by
      have : 0 < a x := ha_pos x
      have h1' : 0 ≤ 1 - θ0 := sub_nonneg.mpr hθ_hi
      unfold gFn; positivity
    exact hpos.ne heu
  have hKb_int : ∀ x, Integrable (fun y => TF049.K N α (x - y) * b y) volume := by
    intro x
    by_contra hnot
    have h0 : TF049.pot N α p q u₂ x = 0 := integral_undef hnot
    have heu := TF049.actual_pot_euler hN hp hp2 hq hα hα_b hu₂ x
    rw [h0] at heu
    have hpos : 0 < TF049.Cval N α p q u₂ * gFn θ0 m n (b x) := by
      have : 0 < b x := hb_pos x
      have h1' : 0 ≤ 1 - θ0 := sub_nonneg.mpr hθ_hi
      have hC2p := TF049.actual_Cval_pos hN hp hp2 hq hα hα_b hu₂
      unfold gFn; positivity
    exact hpos.ne heu
  have hv_eq : ∀ x, v x = Wp x * ∫ y, TF049.K N α (x - y) * v y := by
    intro x
    have hsub : (∫ y, TF049.K N α (x - y) * v y) =
        TF049.pot N α p q u₁ x - TF049.pot N α p q u₂ x := by
      unfold TF049.pot v
      rw [← integral_sub (hKa_int x) (hKb_int x)]
      congr 1; funext y; ring
    rw [hsub, TF049.actual_pot_euler hN hp hp2 hq hα hα_b hu₁ x,
      TF049.actual_pot_euler hN hp hp2 hq hα hα_b hu₂ x, ← hCeq]
    have hdiff : C₀ * gFn θ0 m n (a x) - C₀ * gFn θ0 m n (b x) = C₀ * S x * v x := by
      have hs := secVal_mul_sub (θ := θ0) (m := m) (n := n) (s := a x) (t := b x)
      calc
        C₀ * gFn θ0 m n (a x) - C₀ * gFn θ0 m n (b x) =
            C₀ * (gFn θ0 m n (a x) - gFn θ0 m n (b x)) := by ring
        _ = C₀ * (S x * v x) := by rw [hs]
        _ = C₀ * S x * v x := by ring
    change v x = (C₀ * S x)⁻¹ * (C₀ * gFn θ0 m n (a x) - C₀ * gFn θ0 m n (b x))
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ (mul_pos hC₀_pos (hS_pos x)).ne', one_mul]
  have hv_abs_le : ∀ x, |v x| ≤ Wp x * ∫ y, TF049.K N α (x - y) * |v y| := by
    intro x
    rw [hv_eq x, abs_mul, abs_of_pos (hWp_pos x)]
    refine mul_le_mul_of_nonneg_left ?_ (hWp_pos x).le
    have h1' := norm_integral_le_integral_norm (μ := volume) (f := fun y => TF049.K N α (x - y) * v y)
    refine h1'.trans (le_of_eq ?_)
    congr 1; funext y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN (x - y))]
  have hWp_away : ∀ x, TF046M.away (TF046Ann.R N) (δ / 2) x → Wp x ≤ κ_u := by
    intro x hx
    have hann1 := hann_near α q hα hα_ann hq_ge u₁ hu₁
    have hann2 := hann_near α q hα hα_ann hq_ge u₂ hu₂
    have he_qtr : e_ann ≤ 1 / 4 := min_le_left _ _
    have he_m : e_ann ≤ (2 - m) / 16 := (min_le_right _ _).trans (min_le_left _ _)
    have he_ext : e_ann ≤ (κ_u / CW) ^ (1 / (2 - m)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have he_inv : e_ann ≤ L_mid / L₁ - 1 :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have he_pow : e_ann ≤ 1 - ratio ^ (1 / N_big) :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    change δ / 2 ≤ |‖x‖ - TF046Ann.R N| at hx
    rcases le_abs.mp hx with hfar | hnear
    · have hx_far : TF046Ann.R N + δ / 2 ≤ ‖x‖ := by linarith
      have ha_s : a x < e_ann := by
        have h := hann1.2 x hx_far
        rwa [abs_of_pos (ha_pos x)] at h
      have hb_s : b x < e_ann := by
        have h := hann2.2 x hx_far
        rwa [abs_of_pos (hb_pos x)] at h
      have hmax_le : max (a x) (b x) ≤ (κ_u / CW) ^ (1 / (2 - m)) :=
        (max_lt ha_s hb_s).le.trans he_ext
      have hpow : (max (a x) (b x)) ^ (2 - m) ≤ κ_u / CW := by
        calc
          (max (a x) (b x)) ^ (2 - m) ≤ ((κ_u / CW) ^ (1 / (2 - m))) ^ (2 - m) :=
            Real.rpow_le_rpow (le_max_of_le_left (ha_pos x).le) hmax_le h2m_pos.le
          _ = κ_u / CW := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2m_pos.ne', Real.rpow_one]
      calc
        Wp x ≤ CW * (max (a x) (b x)) ^ (2 - m) := hWp_max x
        _ ≤ CW * (κ_u / CW) := mul_le_mul_of_nonneg_left hpow hCW.le
        _ = κ_u := mul_div_cancel₀ κ_u hCW.ne'
    · have hx_in : ‖x‖ ≤ TF046Ann.R N - δ / 2 := by linarith
      obtain ⟨ha_1, hg_1⟩ := hann1.1 x hx_in
      obtain ⟨hb_1, hg_2⟩ := hann2.1 x hx_in
      obtain ⟨ξ, hmin, hmax, hsec⟩ := secVal_eq_dgFn (θ := θ0) (m := m) (n := n) (ha_pos x) (hb_pos x)
      have hS_ge : L₁ ≤ S x := by
        change L₁ ≤ secVal θ0 m n (a x) (b x)
        rw [hsec]
        rcases le_or_gt N_big n with hbig | hbdd
        · let r : ℝ := min (a x) (b x)
          have hr_pos : 0 < r := lt_min (ha_pos x) (hb_pos x)
          have hr_hi : r < 1 + e_ann :=
            lt_of_le_of_lt (min_le_left _ _) (by linarith only [(abs_lt.mp ha_1).2])
          have hgr : 1 - e_ann < gFn θ0 m n r := by
            rcases le_total (a x) (b x) with hab | hba
            · have hr_eq : r = a x := min_eq_left hab
              rw [hr_eq]
              have h := (abs_lt.mp hg_1).1
              unfold gFn θ0 m n; linarith only [h]
            · have hr_eq : r = b x := min_eq_right hba
              rw [hr_eq]
              have h := (abs_lt.mp hg_2).1
              unfold gFn θ0 m n; linarith only [h]
          have hn_big : 1 + 16 * L₀ / (2 - m) ≤ n := (le_max_right _ _).trans hbig
          exact dgFn_lower_large_n hm1 hm2 hL₀_pos hL₁_lt hθ_pos hθ_up he_ann he_m
            hn2 hn_big hr_pos hmin hr_hi hgr
        · have hξ_lo : 1 - e_ann < ξ := by
            have h1' : 1 - e_ann < a x := by linarith only [(abs_lt.mp ha_1).1]
            have h2' : 1 - e_ann < b x := by linarith only [(abs_lt.mp hb_1).1]
            exact (lt_min h1' h2').trans_le hmin
          have hξ_hi : ξ < 1 + e_ann := by
            have h1' : a x < 1 + e_ann := by linarith only [(abs_lt.mp ha_1).2]
            have h2' : b x < 1 + e_ann := by linarith only [(abs_lt.mp hb_1).2]
            exact hmax.trans_lt (max_lt h1' h2')
          exact dgFn_lower_bounded_n hNpos hp hp2 hq₀ hq_ge hα hθ_pos hθ_hi hN_big_pos
            hbdd hα_lin.le he_ann he_qtr he_inv he_pow hξ_lo hξ_hi
      have hden : 1 / κ_u ≤ C₀ * S x := by
        have hmul := mul_le_mul hC₀_κ hS_ge hL₁_pos.le hC₀_pos.le
        have hsimp : (1 / (κ_u * L₁)) * L₁ = 1 / κ_u := by
          field_simp [hκu_pos.ne', hL₁_pos.ne']
        linarith only [hmul, hsimp]
      calc
        Wp x = (C₀ * S x)⁻¹ := rfl
        _ ≤ (1 / κ_u)⁻¹ := inv_anti₀ (div_pos zero_lt_one hκu_pos) hden
        _ = κ_u := by rw [one_div, inv_inv]
  obtain ⟨hvp_global, hvm_global⟩ := global_sign_masses_step hN hp hp2 hq hα hα_b
    hCW hKw hK₁ hη hmass2 hK1α hη_bound hu₁ hu₂ hint₁ hint₂ ha_le2 hb_le2
    hWp_meas hWp_pos hWp_max hWp_decay hKa_int hKb_int hv_abs_le
    (hcol_bound α hα hα_β2)
  have hcompl_raw := off_collar_localization_step hN hp hp2 hq hα hα_b hδ
    hKw hK₁ hK₂ hκu_pos hκ''_lt hcontr hu₁ hu₂ hint₁ hint₂
    hWp_meas hWp_pos hWp_decay hWp_away hKa_int hKb_int hv_eq
    (hcol_bound α hα hα_β2) (hcomm_bound α hα hα_β2 δ hδ)
  have hcompl_le : (∫ x in (TF049.collar N δ)ᶜ, |v x|) ≤ c₀ * M :=
    hcompl_raw.trans (mul_le_mul_of_nonneg_right hLloc_le hM_nn)
  have hcollar_meas : MeasurableSet (TF049.collar N δ) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  constructor
  · have hsp : (∫ x in TF049.collar N δ, vp x) + (∫ x in (TF049.collar N δ)ᶜ, vp x) =
        ∫ x, vp x := integral_add_compl hcollar_meas hvp_int
    have hle : (∫ x in (TF049.collar N δ)ᶜ, vp x) ≤ ∫ x in (TF049.collar N δ)ᶜ, |v x| :=
      setIntegral_mono_on hvp_int.integrableOn hv_abs_int.integrableOn hcollar_meas.compl
        fun x _ => max_le (le_abs_self _) (abs_nonneg _)
    change c₀ * M ≤ _
    unfold c₀ c_sign at *
    linarith only [hsp, hle, hcompl_le, hvp_global]
  · have hsp : (∫ x in TF049.collar N δ, vm x) + (∫ x in (TF049.collar N δ)ᶜ, vm x) =
        ∫ x, vm x := integral_add_compl hcollar_meas hvm_int
    have hle : (∫ x in (TF049.collar N δ)ᶜ, vm x) ≤ ∫ x in (TF049.collar N δ)ᶜ, |v x| :=
      setIntegral_mono_on hvm_int.integrableOn hv_abs_int.integrableOn hcollar_meas.compl
        fun x _ => max_le (neg_le_abs _) (abs_nonneg _)
    change c₀ * M ≤ _
    unfold c₀ c_sign at *
    linarith only [hsp, hle, hcompl_le, hvm_global]

end TF050
end
