import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFa
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFd

/-!
H3 analytic part: integrability of rational functions and the Fujiwara root bound.
-/

open MeasureTheory
open scoped ENNReal

namespace ArakDeg

noncomputable section

/-! ### root bound -/

lemma half_pow_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - j) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n + 1 - j) =
        (1 / 2) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := (Finset.mem_range.mp hj).le
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
      ring
    rw [h1, ih, show n + 1 - n = 1 by omega]
    ring

lemma root_bound_real (f : Polynomial ℂ) (hf : f.Monic) (y : ℂ) (hy : f.eval y = 0)
    (hn : 0 < f.natDegree) :
    ‖y‖ ≤ 2 * (Finset.range f.natDegree).sup'
      (Finset.nonempty_range_iff.mpr hn.ne')
      (fun j => ‖f.coeff j‖ ^ (((f.natDegree - j : ℕ) : ℝ))⁻¹) := by
  set n := f.natDegree with hndef
  set M := (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne')
      (fun j => ‖f.coeff j‖ ^ (((n - j : ℕ) : ℝ))⁻¹) with hM
  have hM0 : 0 ≤ M := by
    have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
    exact le_trans (Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.le_sup' (fun j => ‖f.coeff j‖ ^ (((n - j : ℕ) : ℝ))⁻¹) h0)
  have hcoef : ∀ j ∈ Finset.range n, ‖f.coeff j‖ ≤ M ^ (n - j) := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hc : ‖f.coeff j‖ ^ (((n - j : ℕ) : ℝ))⁻¹ ≤ M :=
      Finset.le_sup' (fun j => ‖f.coeff j‖ ^ (((n - j : ℕ) : ℝ))⁻¹) hj
    calc ‖f.coeff j‖ = (‖f.coeff j‖ ^ (((n - j : ℕ) : ℝ))⁻¹) ^ (n - j) :=
          (Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)).symm
      _ ≤ M ^ (n - j) := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hc _
  by_contra hlt
  push Not at hlt
  set ρ := ‖y‖ with hρ
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hlt
  have hMρ : M ≤ ρ / 2 := by linarith
  have hsum : y ^ n = -∑ i ∈ Finset.range n, f.coeff i * y ^ i := by
    have h := hf.as_sum
    rw [h] at hy
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hy
    rw [← hndef] at hy
    linear_combination hy
  have h1 : ρ ^ n ≤ ∑ i ∈ Finset.range n, ‖f.coeff i‖ * ρ ^ i := by
    rw [hρ, ← norm_pow, hsum, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, norm_pow]
  have h2 : ∑ i ∈ Finset.range n, ‖f.coeff i‖ * ρ ^ i ≤
      ∑ i ∈ Finset.range n, ρ ^ n * (1 / 2 : ℝ) ^ (n - i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    calc ‖f.coeff i‖ * ρ ^ i ≤ M ^ (n - i) * ρ ^ i :=
          mul_le_mul_of_nonneg_right (hcoef i hi) (by positivity)
      _ ≤ (ρ / 2) ^ (n - i) * ρ ^ i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0 hMρ _) (by positivity)
      _ = ρ ^ n * (1 / 2 : ℝ) ^ (n - i) := by
          rw [div_pow, ← mul_one_div, mul_comm, ← mul_assoc, ← pow_add,
            show i + (n - i) = n by omega, one_div_pow]
  rw [← Finset.mul_sum, half_pow_sum] at h2
  have h3 : 0 < ρ ^ n * (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

theorem root_bound (f : Polynomial ℂ) (hf : f.Monic) (y : ℂ) (hy : f.eval y = 0) (r : ℝ) (hr : 0 ≤ r) :
    ‖y‖ₑ ^ r ≤ 2 ^ r * ∑ j ∈ Finset.range f.natDegree, ‖f.coeff j‖ₑ ^ (r / ((f.natDegree - j : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hn
  · exfalso
    have h1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf h0
    rw [h1, Polynomial.eval_one] at hy
    exact one_ne_zero hy
  have hne : (Finset.range f.natDegree).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  obtain ⟨j0, hj0, hj0eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun j => ‖f.coeff j‖ ^ (((f.natDegree - j : ℕ) : ℝ))⁻¹)
  have hyb := root_bound_real f hf y hy hn
  rw [hj0eq] at hyb
  set n := f.natDegree with hndef
  have hreal : ‖y‖ ^ r ≤ 2 ^ r * ‖f.coeff j0‖ ^ (r / ((n - j0 : ℕ) : ℝ)) := by
    calc ‖y‖ ^ r ≤ (2 * ‖f.coeff j0‖ ^ (((n - j0 : ℕ) : ℝ))⁻¹) ^ r :=
          Real.rpow_le_rpow (norm_nonneg _) hyb hr
      _ = 2 ^ r * ‖f.coeff j0‖ ^ (r / ((n - j0 : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), inv_mul_eq_div]
  have hE : ‖y‖ₑ ^ r ≤ 2 ^ r * ‖f.coeff j0‖ₑ ^ (r / ((n - j0 : ℕ) : ℝ)) := by
    have hdiv : 0 ≤ r / ((n - j0 : ℕ) : ℝ) := by positivity
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hdiv,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hr,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine hE.trans ?_
  gcongr
  exact Finset.single_le_sum (f := fun j => ‖f.coeff j‖ₑ ^ (r / ((n - j : ℕ) : ℝ)))
    (fun _ _ => zero_le) hj0

/-! ### integrability of rational functions -/

section Integ

open Metric Set Filter

lemma rpow_bound_aux {a C u e p : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : a ≤ C * u ^ (-e)) : a ^ p ≤ C ^ p * u ^ (-(e * p)) := by
  calc a ^ p ≤ (C * u ^ (-e)) ^ p := Real.rpow_le_rpow ha h hp
    _ = C ^ p * u ^ (-(e * p)) := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg hu _), ← Real.rpow_mul hu, neg_mul]

lemma poly_upper (p : Polynomial ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℂ, 1 ≤ ‖x‖ →
    ‖p.eval x‖ ≤ A * ‖x‖ ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖, by positivity, fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)

lemma poly_lower (p : Polynomial ℂ) (hp : p ≠ 0) : ∃ B : ℝ, 0 < B ∧ ∃ R : ℝ, 1 ≤ R ∧
    ∀ x : ℂ, R ≤ ‖x‖ → B * ‖x‖ ^ p.natDegree ≤ ‖p.eval x‖ := by
  set n := p.natDegree with hn
  set L := ‖p.leadingCoeff‖ with hLdef
  have hL : 0 < L := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  set S := ∑ i ∈ Finset.range n, ‖p.coeff i‖ with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨L / 2, by positivity, max 1 (2 * S / L), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxS : 2 * S / L ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hxS' : 2 * S ≤ L * ‖x‖ := by
    rw [div_le_iff₀ hL] at hxS; linarith
  have heval : p.eval x = p.leadingCoeff * x ^ n + ∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hsmall : ‖∑ i ∈ Finset.range n, p.coeff i * x ^ i‖ ≤ L / 2 * ‖x‖ ^ n := by
    refine (norm_sum_le _ _).trans ?_
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; simp; positivity
    have h1 : ∑ i ∈ Finset.range n, ‖p.coeff i * x ^ i‖ ≤ S * ‖x‖ ^ (n - 1) := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx1 (by have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)
    refine h1.trans ?_
    have hxn : ‖x‖ ^ n = ‖x‖ * ‖x‖ ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hxn]
    have : 0 ≤ ‖x‖ ^ (n - 1) := by positivity
    nlinarith
  have hlead : ‖p.leadingCoeff * x ^ n‖ = L * ‖x‖ ^ n := by rw [norm_mul, norm_pow]
  have htri : ‖p.leadingCoeff * x ^ n‖ ≤ ‖p.eval x‖ + ‖∑ i ∈ Finset.range n, p.coeff i * x ^ i‖ := by
    have := norm_sub_le (p.eval x) (∑ i ∈ Finset.range n, p.coeff i * x ^ i)
    rw [heval, add_sub_cancel_right] at this
    rw [heval]
    exact this
  linarith

lemma pow_div_le_aux (u : ℝ) (hu : 1 ≤ u) (a b c : ℕ) (h : a + c ≤ b) :
    u ^ a / u ^ b ≤ 2 ^ c * ((1 + u) ^ c)⁻¹ := by
  have h1 : u ^ a * u ^ c ≤ u ^ b := by rw [← pow_add]; exact pow_le_pow_right₀ hu h
  have h2 : (1 + u) ^ c ≤ 2 ^ c * u ^ c := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) c
  have hpos : 0 < (1 + u) ^ c := by positivity
  have hub : 0 < u ^ b := by positivity
  rw [div_le_iff₀ hub, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hpos]
  have hua : 0 ≤ u ^ a := by positivity
  calc u ^ a * (1 + u) ^ c ≤ u ^ a * (2 ^ c * u ^ c) := mul_le_mul_of_nonneg_left h2 hua
    _ = 2 ^ c * (u ^ a * u ^ c) := by ring
    _ ≤ 2 ^ c * u ^ b := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma pow_div_le_aux' (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (n d : ℕ) :
    t ^ n / t ^ d ≤ t ^ (-((d - n : ℕ) : ℝ)) := by
  have h1 : t ^ n * t ^ (d - n) ≤ t ^ d := by
    rw [← pow_add]; exact pow_le_pow_of_le_one ht0.le ht1 (by omega)
  rw [Real.rpow_neg ht0.le, Real.rpow_natCast, div_le_iff₀ (pow_pos ht0 d), inv_mul_eq_div,
    le_div_iff₀ (pow_pos ht0 _)]
  exact h1

lemma sep_radius (S : Finset ℂ) (α : ℂ) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ β ∈ S, β ≠ α → δ < ‖β - α‖ := by
  have hcl : IsClosed ((S.erase α : Finset ℂ) : Set ℂ) := (S.erase α).finite_toSet.isClosed
  have hmem : α ∈ (((S.erase α : Finset ℂ) : Set ℂ))ᶜ := by simp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl α hmem
  refine ⟨min (ε / 2) (1 / 2), by positivity, by
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun β hβ hne => ?_⟩
  have hβ' : β ∉ ball α ε := by
    intro hb
    have := hball hb
    simp [hβ, hne] at this
  rw [mem_ball, dist_eq_norm, not_lt] at hβ'
  exact lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hβ'

lemma ratfun_integrable_real (N D : Polynomial ℂ) (hN : N ≠ 0) (hD : D ≠ 0) (k : ℕ) (hk : 0 < k)
    (hloc : ∀ α : ℂ, D.rootMultiplicity α < N.rootMultiplicity α + k)
    (hinf : N.natDegree + k < D.natDegree) :
    Integrable (fun x : ℂ => (‖N.eval x‖ / ‖D.eval x‖) ^ (2 / k : ℝ)) := by
  set g : ℂ → ℝ := fun x => (‖N.eval x‖ / ‖D.eval x‖) ^ (2 / k : ℝ) with hg
  have hgm : Measurable g := by
    have h1 : Measurable fun x : ℂ => ‖N.eval x‖ := N.continuous.norm.measurable
    have h2 : Measurable fun x : ℂ => ‖D.eval x‖ := D.continuous.norm.measurable
    exact (h1.div h2).pow_const _
  have hgs : AEStronglyMeasurable g volume := hgm.aestronglyMeasurable
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.rpow_nonneg (by positivity) _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) ≤ 2 / k := by positivity
  set S := D.roots.toFinset with hSdef
  have hmemS : ∀ x, x ∈ S ↔ D.eval x = 0 := by
    intro x; simp [hSdef, Polynomial.mem_roots hD]
  choose δ hδ0 hδ1 hδsep using sep_radius S
  -- local pieces
  have hlocal : ∀ α ∈ S, IntegrableOn g (ball α (δ α)) := by
    intro α hα
    have hDα : D.eval α = 0 := (hmemS α).mp hα
    obtain ⟨D', hD', hD'α⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD α
    obtain ⟨N', hN', -⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd N hN α
    have hD'ne : ∀ x ∈ closedBall α (δ α), D'.eval x ≠ 0 := by
      intro x hx h0
      have hDx : D.eval x = 0 := by rw [hD', Polynomial.eval_mul, h0, mul_zero]
      by_cases hxa : x = α
      · subst hxa
        exact hD'α (Polynomial.dvd_iff_isRoot.mpr h0)
      · have := hδsep α x ((hmemS x).mpr hDx) hxa
        rw [mem_closedBall, dist_eq_norm] at hx
        linarith
    obtain ⟨M, hM⟩ := (isCompact_closedBall α (δ α)).exists_bound_of_continuousOn
      (f := fun x => N'.eval x / D'.eval x)
      (ContinuousOn.div N'.continuous.continuousOn D'.continuous.continuousOn hD'ne)
    set e : ℝ := ((D.rootMultiplicity α - N.rootMultiplicity α : ℕ) : ℝ) with he
    have he2 : e * (2 / k) < (Module.finrank ℝ ℂ : ℝ) := by
      rw [Complex.finrank_real_complex]
      have h1 := hloc α
      have h2 : D.rootMultiplicity α - N.rootMultiplicity α + 1 ≤ k := by omega
      have h3 : e + 1 ≤ (k : ℝ) := by rw [he]; exact_mod_cast h2
      rw [mul_div_assoc', div_lt_iff₀ hkpos]
      push_cast
      nlinarith
    set C := max M 0 ^ (2 / k : ℝ)
    have hbd : ∀ x ∈ ball α (δ α), g x ≤ C * ‖x - α‖ ^ (-(e * (2 / k))) := by
      intro x hx
      by_cases hxa : x = α
      · subst hxa
        have : g x = 0 := by
          simp only [hg, hDα, norm_zero, div_zero]
          exact Real.zero_rpow (by positivity)
        rw [this]
        exact mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (Real.rpow_nonneg (norm_nonneg _) _)
      have ht0 : 0 < ‖x - α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      have ht1 : ‖x - α‖ ≤ 1 := by
        rw [mem_ball, dist_eq_norm] at hx; linarith [hδ1 α]
      refine rpow_bound_aux (by positivity) (le_max_right _ _) ht0.le hp ?_
      have hq : ‖N'.eval x‖ / ‖D'.eval x‖ ≤ max M 0 := by
        rw [← norm_div]; exact (hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      have hpow := pow_div_le_aux' ‖x - α‖ ht0 ht1 (N.rootMultiplicity α) (D.rootMultiplicity α)
      have hexp : ‖N.eval x‖ / ‖D.eval x‖ = (‖x - α‖ ^ N.rootMultiplicity α /
          ‖x - α‖ ^ D.rootMultiplicity α) * (‖N'.eval x‖ / ‖D'.eval x‖) := by
        conv_lhs => rw [hN', hD']
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_pow]
        rw [mul_div_mul_comm]
      rw [hexp, mul_comm (max M 0)]
      exact mul_le_mul hpow hq (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    -- translate to the origin
    set h : ℂ → ℝ := fun y => g (y + α) with hh
    have hhs : AEStronglyMeasurable h volume :=
      (hgm.comp (measurable_add_const α)).aestronglyMeasurable
    have hon : IntegrableOn h (ball 0 (δ α)) := by
      refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := C) (α := e * (2 / k))
        (by rw [Complex.finrank_real_complex]; norm_num) he2 ?_ hhs
      refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
      have hy' : y + α ∈ ball α (δ α) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball, dist_zero_right] at hy
      rw [Real.norm_of_nonneg (hg0 _)]
      have := hbd (y + α) hy'
      rwa [add_sub_cancel_right] at this
    have hI := ((integrable_indicator_iff measurableSet_ball).mpr hon).comp_sub_right α
    rw [← integrable_indicator_iff measurableSet_ball]
    convert hI using 1
    funext x
    simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero, hh, sub_add_cancel]
  -- the far piece
  obtain ⟨A, hA0, hA⟩ := poly_upper N
  obtain ⟨B, hB0, R, hR1, hB⟩ := poly_lower D hD
  have hfar : IntegrableOn g (closedBall (0 : ℂ) R)ᶜ := by
    set c : ℝ := ((k + 1 : ℕ) : ℝ) with hc
    have hcr : (Module.finrank ℝ ℂ : ℝ) < c * (2 / k) := by
      rw [Complex.finrank_real_complex, hc, mul_div_assoc', lt_div_iff₀ hkpos]
      push_cast; nlinarith
    have hint := (integrable_one_add_norm (E := ℂ) (μ := volume) hcr).const_mul
      ((A / B * 2 ^ (k + 1)) ^ (2 / k : ℝ))
    refine hint.integrableOn.mono' hgs.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_closedBall.compl fun x hx => ?_
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    have hx1 : 1 ≤ ‖x‖ := by linarith
    rw [Real.norm_of_nonneg (hg0 _)]
    refine rpow_bound_aux (by positivity) (by positivity) (by positivity) hp ?_
    have hDpos : 0 < B * ‖x‖ ^ D.natDegree := by positivity
    calc ‖N.eval x‖ / ‖D.eval x‖ ≤ (A * ‖x‖ ^ N.natDegree) / (B * ‖x‖ ^ D.natDegree) :=
          div_le_div₀ (by positivity) (hA x hx1) hDpos (hB x hx.le)
      _ = A / B * (‖x‖ ^ N.natDegree / ‖x‖ ^ D.natDegree) := by rw [mul_div_mul_comm]
      _ ≤ A / B * (2 ^ (k + 1) * ((1 + ‖x‖) ^ (k + 1))⁻¹) :=
          mul_le_mul_of_nonneg_left (pow_div_le_aux ‖x‖ hx1 _ _ _ (by omega)) (by positivity)
      _ = A / B * 2 ^ (k + 1) * (1 + ‖x‖) ^ (-c) := by
          rw [hc, Real.rpow_neg (by positivity), Real.rpow_natCast]; ring
  -- the compact middle piece
  set K := closedBall (0 : ℂ) R \ ⋃ α ∈ S, ball α (δ α) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 R).diff (isOpen_biUnion fun α _ => isOpen_ball)
  have hDK : ∀ x ∈ K, D.eval x ≠ 0 := by
    intro x hx h0
    apply hx.2
    exact mem_biUnion ((hmemS x).mpr h0) (mem_ball_self (hδ0 x))
  have hgK : IntegrableOn g K := by
    refine ContinuousOn.integrableOn_compact hKc ?_
    refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr hp)
    exact N.continuous.norm.continuousOn.div D.continuous.norm.continuousOn
      (fun x hx => norm_ne_zero_iff.mpr (hDK x hx))
  have hall := ((integrableOn_finset_iUnion.mpr hlocal).union hgK).union hfar
  rw [← integrableOn_univ]
  refine hall.mono_set fun x _ => ?_
  by_cases h1 : x ∈ ⋃ α ∈ S, ball α (δ α)
  · exact Or.inl (Or.inl h1)
  by_cases h2 : x ∈ closedBall (0 : ℂ) R
  · exact Or.inl (Or.inr ⟨h2, h1⟩)
  · exact Or.inr h2

theorem ratfun_integrable (N D : Polynomial ℂ) (hD : D ≠ 0) (k : ℕ) (hk : 0 < k)
    (hloc : ∀ α : ℂ, D.rootMultiplicity α < N.rootMultiplicity α + k)
    (hinf : N.natDegree + k < D.natDegree) :
    ∫⁻ x : ℂ, (‖N.eval x‖ₑ / ‖D.eval x‖ₑ) ^ (2 / k : ℝ) < ⊤ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hN : N = 0
  · have : ∀ x : ℂ, (‖N.eval x‖ₑ / ‖D.eval x‖ₑ) ^ (2 / k : ℝ) = 0 := by
      intro x
      rw [hN, Polynomial.eval_zero, eNorm_zero, ENNReal.zero_div]
      exact ENNReal.zero_rpow_of_pos (by positivity)
    simp [this]
  have hI := ratfun_integrable_real N D hN hD k hk hloc hinf
  have hfin : ({x : ℂ | D.eval x = 0}).Finite := by
    refine (D.roots.toFinset.finite_toSet).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp [Polynomial.mem_roots hD, hx]
  have h0 : volume {x : ℂ | D.eval x = 0} = 0 := hfin.measure_zero _
  have hae : (fun x => (‖N.eval x‖ₑ / ‖D.eval x‖ₑ) ^ (2 / k : ℝ)) =ᵐ[volume]
      fun x => ENNReal.ofReal ((‖N.eval x‖ / ‖D.eval x‖) ^ (2 / k : ℝ)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
    have hDx : 0 < ‖D.eval x‖ := norm_pos_iff.mpr hx
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos hDx,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  rw [lintegral_congr_ae hae]
  exact hI.lintegral_lt_top

end Integ

/-! ### algebraic order bounds for the minimal polynomial -/

section MinpolyLocal

open PluriRank Polynomial

variable {K : Type} [Field K]

lemma vs_combine {R : ValuationSubring K} {s w X x ϖ y : K} {m r n : ℕ} (hm : 1 ≤ m) (hnr : n ≤ r)
    (hA : (w ^ m)⁻¹ * s ∈ R) (hw0 : w ≠ 0) (hϖ0 : ϖ ≠ 0) (hϖR : ϖ ∈ R)
    (hu : (ϖ ^ n)⁻¹ * x ∈ R) (hiv : x⁻¹ * ϖ ^ n ∈ R) (hy : y ∈ R)
    (hwX : w * X = y * ϖ * ((ϖ ^ n)⁻¹ * x)) :
    (s * X ^ m) ^ r * x⁻¹ ∈ R := by
  have h1 : s * X ^ m = (w ^ m)⁻¹ * s * (y * ((ϖ ^ n)⁻¹ * x)) ^ m * ϖ ^ m := by
    have hs : s = w ^ m * ((w ^ m)⁻¹ * s) := (mul_inv_cancel_left₀ (pow_ne_zero m hw0) s).symm
    calc s * X ^ m = w ^ m * ((w ^ m)⁻¹ * s) * X ^ m := by rw [← hs]
      _ = (w ^ m)⁻¹ * s * (w * X) ^ m := by ring
      _ = _ := by rw [hwX]; ring
  have h2 : x⁻¹ = (x⁻¹ * ϖ ^ n) * (ϖ ^ n)⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hϖ0), mul_one]
  have h3 : ϖ ^ (m * r) = ϖ ^ (m * r - n) * ϖ ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (by nlinarith)]
  have h4 : (s * X ^ m) ^ r * x⁻¹ = ((w ^ m)⁻¹ * s) ^ r * (y * ((ϖ ^ n)⁻¹ * x)) ^ (m * r) *
      (x⁻¹ * ϖ ^ n) * ϖ ^ (m * r - n) := by
    have e1 : (s * X ^ m) ^ r = ((w ^ m)⁻¹ * s) ^ r * (y * ((ϖ ^ n)⁻¹ * x)) ^ (m * r) *
        ϖ ^ (m * r) := by
      rw [h1, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [e1, h3]
    nth_rewrite 1 [h2]
    have hc : ϖ ^ n * (ϖ ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n hϖ0)
    linear_combination (((w ^ m)⁻¹ * s) ^ r * (y * ((ϖ ^ n)⁻¹ * x)) ^ (m * r) *
      ϖ ^ (m * r - n) * x⁻¹ * ϖ ^ n) * hc
  rw [h4]
  have hyu : y * ((ϖ ^ n)⁻¹ * x) ∈ R := R.mul_mem _ _ hy hu
  exact R.mul_mem _ _ (R.mul_mem _ _ (R.mul_mem _ _ (R.pow_mem hA _) (R.pow_mem hyu _)) hiv)
    (R.pow_mem hϖR _)

lemma dvr_data {R : ValuationSubring K} (hdvr : IsDiscreteValuationRing R) {x : K}
    (hxR : x ∈ R.nonunits) (hx0 : x ≠ 0) :
    ∃ ϖ : K, ϖ ≠ 0 ∧ ϖ ∈ R.nonunits ∧ (∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R) ∧
      ∃ n : ℕ, 1 ≤ n ∧ (ϖ ^ n)⁻¹ * x ∈ R ∧ x⁻¹ * ϖ ^ n ∈ R := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hsp := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := by
    intro h0; exact hϖ.ne_zero (Subtype.ext h0)
  have hϖn : (ϖ : K) ∈ R.nonunits := by
    rw [ValuationSubring.coe_mem_nonunits_iff, hsp]
    exact Ideal.mem_span_singleton_self _
  refine ⟨ϖ, hϖ0, hϖn, ?_, ?_⟩
  · intro z hz
    have hzR : z ∈ R := vs_nonunits_mem hz
    have : (⟨z, hzR⟩ : R) ∈ IsLocalRing.maximalIdeal R :=
      ValuationSubring.coe_mem_nonunits_iff.1 hz
    rw [hsp, Ideal.mem_span_singleton'] at this
    obtain ⟨c, hc⟩ := this
    have hc' : (c : K) * ϖ = z := congrArg Subtype.val hc
    rw [← hc']
    convert c.2 using 1
    field_simp
  · have hxR' : x ∈ R := vs_nonunits_mem hxR
    have hx' : (⟨x, hxR'⟩ : R) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx' hϖ
    have hxK : x = ((u : R) : K) * (ϖ : K) ^ n := congrArg Subtype.val hu
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := congrArg Subtype.val u.mul_inv
    have hu0 : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨n, ?_, ?_, ?_⟩
    · by_contra h
      have hn0 : n = 0 := by omega
      rw [hn0, pow_zero, mul_one] at hu
      have hmem : (⟨x, hxR'⟩ : R) ∈ IsLocalRing.maximalIdeal R :=
        ValuationSubring.coe_mem_nonunits_iff.1 hxR
      rw [hu] at hmem
      exact (IsLocalRing.mem_maximalIdeal _).1 hmem u.isUnit
    · rw [hxK, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hϖ0), mul_one]
      exact (u : R).2
    · have : x⁻¹ * (ϖ : K) ^ n = (((u⁻¹ : Rˣ) : R) : K) := by
        rw [hxK, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), mul_one]
        exact (inv_eq_of_mul_eq_one_right h1)
      rw [this]
      exact ((u⁻¹ : Rˣ) : R).2

lemma poly_div_pow_mem {k : Type} [Field k] [Algebra k K] {R : ValuationSubring K}
    (hk : ∀ a : k, algebraMap k K a ∈ R) {z : K} (hz0 : z ≠ 0) (hzinv : z⁻¹ ∈ R) (p : k[X]) :
    aeval z p * (z ^ p.natDegree)⁻¹ ∈ R := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Subring.sum_mem R.toSubring fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : p.coeff i • z ^ i * (z ^ p.natDegree)⁻¹ =
      algebraMap k K (p.coeff i) * z⁻¹ ^ (p.natDegree - i) := by
    have hzd : z ^ p.natDegree = z ^ (p.natDegree - i) * z ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [Algebra.smul_def, hzd, mul_inv, inv_pow]
    field_simp
  rw [this]
  exact R.mul_mem _ _ (hk _) (R.pow_mem hzinv _)

end MinpolyLocal

section MinpolySetting

open PluriRank PluriRank.FFaAux Polynomial

variable {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] [Algebra (RatFunc E) K]
  [IsScalarTower E (RatFunc E) K] [FiniteDimensional (RatFunc E) K]
  [Algebra.IsSeparable (RatFunc E) K]

lemma fin_local (hS : FFSetting E K) {m : ℕ} (hm : 1 ≤ m) {s : K}
    (hsM : ∀ R : ValuationSubring K, PlA E[X] R → (wR E K R ^ m)⁻¹ * s ∈ R)
    (R : ValuationSubring K) (hR : PlA E[X] R) (q : E[X]) (hq : Irreducible q)
    (hqP : aeval (tt E K) q ∈ R.nonunits) :
    ∃ n : ℕ, ∀ r, n ≤ r → (s * aeval (tt E K) q ^ m) ^ r * (aeval (tt E K) q)⁻¹ ∈ R := by
  set S := integralClosure E[X] K
  obtain ⟨⟨hk, hRtop⟩, ht⟩ := (plA_poly_iff R).1 hR
  have hPl : IsPlace E K R := ⟨hk, hRtop⟩
  obtain ⟨hπR, hgen, hπw, hw0⟩ := FFP_piR hS R hPl
  have hx0 : aeval (tt E K) q ≠ 0 := by
    rw [← algebraMap_poly_K]; intro h0
    exact hq.ne_zero (algebraMap_poly_K_injective (h0.trans (map_zero _).symm))
  obtain ⟨ϖ, hϖ0, hϖ, hϖu, n, hn, hx1, hx2⟩ := dvr_data (FFP_dvr hS R hPl) hqP hx0
  have hres := residue_sep S hR hk ht ⟨q, hq.ne_zero, hqP⟩ (fun a => ⟨a, 1, by
      rw [map_one]; exact vs_one_not_mem_nonunits R, by rw [map_one, mul_one]; exact algebraMap_poly_K a⟩)
  have hDπ : KaehlerDifferential.D E K (piR E K R) ≠ 0 := by
    rw [hπw]; exact smul_ne_zero hw0 hS.dt_ne
  obtain ⟨r0, hr0, hr0', hrϖ⟩ := diff_unif_unit R hk _ hπR hgen hDπ hϖ hϖu hϖ0 hres
  have hg : KaehlerDifferential.D E K (aeval (tt E K) q) =
      aeval (tt E K) (derivative q) • KaehlerDifferential.D E K (tt E K) := by
    rw [Derivation.map_aeval]
  obtain ⟨c, hc, hc', hgc⟩ := diff_order R hk _ hgen hϖ hϖ0 hr0 hr0' hrϖ (tt E K) (wR E K R) hπw
    hS.dt_ne _ hx0 n hn hx1 hx2 _ hg
  have hgR : aeval (tt E K) (derivative q) ∈ R := aeval_mem_of hk ht _
  obtain ⟨hc0, hcinv⟩ := vs_unit_of_mem_not_nonunits hc hc'
  have e1 : ϖ ^ (n - 1) * wR E K R = aeval (tt E K) (derivative q) * c⁻¹ := by
    rw [hgc]; field_simp
  refine ⟨n, fun r hrn => ?_⟩
  refine vs_combine (y := ϖ ^ (n - 1) * wR E K R) hm hrn (hsM R hR) hw0 hϖ0 (vs_nonunits_mem hϖ)
    hx1 hx2 (by rw [e1]; exact R.mul_mem _ _ hgR hcinv) ?_
  have hpow : ϖ ^ n = ϖ ^ (n - 1) * ϖ := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp

lemma inf_local (hS : FFSetting E K) {m : ℕ} (hm : 1 ≤ m) {s : K}
    (hsN : ∀ R : ValuationSubring K, PlA (Oinf E) R → (wR E K R ^ m)⁻¹ * s ∈ R)
    (R : ValuationSubring K) (hR : PlA (Oinf E) R) :
    ∃ n : ℕ, ∀ r, n ≤ r → (s * tt E K ^ m) ^ r * tt E K ∈ R := by
  set S := integralClosure (Oinf E) K
  obtain ⟨⟨hk, hRtop⟩, ht⟩ := (plA_Oinf_iff R).1 hR
  have hPl : IsPlace E K R := ⟨hk, hRtop⟩
  obtain ⟨hπR, hgen, hπw, hw0⟩ := FFP_piR hS R hPl
  have ht0 : tt E K ≠ 0 := by intro h; rw [h] at ht; exact ht R.zero_mem
  have hx0 : (tt E K)⁻¹ ≠ 0 := inv_ne_zero ht0
  have hxn : (tt E K)⁻¹ ∈ R.nonunits := vs_inv_mem_nonunits ht
  obtain ⟨ϖ, hϖ0, hϖ, hϖu, n, hn, hx1, hx2⟩ := dvr_data (FFP_dvr hS R hPl) hxn hx0
  have hres := residue_sep S hR hk (vs_nonunits_mem hxn) ⟨X, X_ne_zero, by rw [aeval_X]; exact hxn⟩
    (fun a => by
      obtain ⟨P, Q, hQ0, he⟩ := oinf_frac (K := K) (a : RatFunc E) a.2
      refine ⟨P, Q, ?_, he⟩
      intro hcon
      have hsplit : aeval (tt E K)⁻¹ Q =
          algebraMap E K (Q.coeff 0) + aeval (tt E K)⁻¹ Q.divX * (tt E K)⁻¹ := by
        conv_lhs => rw [← divX_mul_X_add Q]
        rw [map_add, map_mul, aeval_X, aeval_C, add_comm]
      rw [hsplit] at hcon
      have h1 : algebraMap E K (Q.coeff 0) ∈ R.nonunits := by
        have := R.nonunits.sub_mem hcon
          (vs_mul_mem_nonunits (aeval_mem_of hk (vs_nonunits_mem hxn) Q.divX) hxn)
        simpa using this
      have h2 := vs_mul_mem_nonunits (hk (Q.coeff 0)⁻¹) h1
      rw [← map_mul, inv_mul_cancel₀ hQ0, map_one] at h2
      exact vs_one_not_mem_nonunits R h2)
  have hDπ : KaehlerDifferential.D E K (piR E K R) ≠ 0 := by
    rw [hπw]; exact smul_ne_zero hw0 hS.dt_ne
  obtain ⟨r0, hr0, hr0', hrϖ⟩ := diff_unif_unit R hk _ hπR hgen hDπ hϖ hϖu hϖ0 hres
  have hg : KaehlerDifferential.D E K (tt E K)⁻¹ =
      (-(tt E K)⁻¹ ^ 2) • KaehlerDifferential.D E K (tt E K) := by
    rw [Derivation.leibniz_inv]
  obtain ⟨c, hc, hc', hgc⟩ := diff_order R hk _ hgen hϖ hϖ0 hr0 hr0' hrϖ (tt E K) (wR E K R) hπw
    hS.dt_ne _ hx0 n hn hx1 hx2 _ hg
  obtain ⟨hc0, hcinv⟩ := vs_unit_of_mem_not_nonunits hc hc'
  have e1 : ϖ ^ (n - 1) * (wR E K R * tt E K ^ 2) = -c⁻¹ := by
    have : ϖ ^ (n - 1) * wR E K R = -(tt E K)⁻¹ ^ 2 * c⁻¹ := by rw [hgc]; field_simp
    rw [← mul_assoc, this]; field_simp
  refine ⟨n, fun r hrn => ?_⟩
  have key := vs_combine (X := tt E K) (y := ϖ ^ (n - 1) * (wR E K R * tt E K ^ 2)) hm hrn
    (hsN R hR) hw0 hϖ0 (vs_nonunits_mem hϖ) hx1 hx2 (by rw [e1]; exact R.neg_mem _ hcinv) ?_
  · rwa [inv_inv] at key
  · have hpow : ϖ ^ n = ϖ ^ (n - 1) * ϖ := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow]
    field_simp

end MinpolySetting

section MinpolyCore

open PluriRank PluriRank.FFaAux Polynomial

variable {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] [Algebra (RatFunc E) K]
  [IsScalarTower E (RatFunc E) K] [FiniteDimensional (RatFunc E) K]
  [Algebra.IsSeparable (RatFunc E) K]

lemma aeval_tt_ne_zero {p : E[X]} (hp : p ≠ 0) : aeval (tt E K) p ≠ 0 := by
  rw [← algebraMap_poly_K]; intro h0
  exact hp (algebraMap_poly_K_injective (h0.trans (map_zero _).symm))

lemma exists_irred_below (R : ValuationSubring K) (hR : PlA E[X] R) (P : E[X])
    (hP : aeval (tt E K) P ∈ R.nonunits) :
    ∃ q : E[X], Irreducible q ∧ q ∣ P ∧ aeval (tt E K) q ∈ R.nonunits := by
  set S := integralClosure E[X] K
  haveI := primeOf_isPrime (S := S) hR
  set p := (primeOf S R hR).under E[X] with hpdef
  haveI : p.IsPrime := Ideal.IsPrime.under E[X] _
  have hmem : ∀ a : E[X], a ∈ p ↔ aeval (tt E K) a ∈ R.nonunits := by
    intro a
    show algebraMap E[X] S a ∈ primeOf S R hR ↔ _
    rw [mem_primeOf, ← IsScalarTower.algebraMap_apply, algebraMap_poly_K]
  have hp : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot (primeOf_ne_bot hR)
  set q := Submodule.IsPrincipal.generator p
  have hpq : p = Ideal.span {q} := (Ideal.span_singleton_generator p).symm
  have hq0 : q ≠ 0 := by
    intro h0; apply hp; rw [hpq, h0, Ideal.span_singleton_eq_bot]
  have hqirr : Irreducible q := by
    have : (Ideal.span {q}).IsPrime := hpq ▸ inferInstance
    exact ((Ideal.span_singleton_prime hq0).1 this).irreducible
  have hPp : P ∈ p := (hmem P).2 hP
  rw [hpq, Ideal.mem_span_singleton] at hPp
  exact ⟨q, hqirr, hPp, (hmem q).1 (Submodule.IsPrincipal.generator_mem p)⟩

lemma core_setting (hS : FFSetting E K) {m : ℕ} (hm : 1 ≤ m) {s : K}
    (hsM : ∀ R : ValuationSubring K, PlA E[X] R → (wR E K R ^ m)⁻¹ * s ∈ R)
    (hsN : ∀ R : ValuationSubring K, PlA (Oinf E) R → (wR E K R ^ m)⁻¹ * s ∈ R) :
    ∃ f : Polynomial (RatFunc E), f.Monic ∧ aeval s f = 0 ∧
      ∀ j < f.natDegree, f.coeff j = 0 ∨ ∃ N D Q : Polynomial E, D ≠ 0 ∧ Squarefree Q ∧
        D ∣ Q ^ (m * (f.natDegree - j) - 1) ∧ N.natDegree + m * (f.natDegree - j) < D.natDegree ∧
        f.coeff j = algebraMap (Polynomial E) (RatFunc E) N /
          algebraMap (Polynomial E) (RatFunc E) D := by
  classical
  have ht0 : tt E K ≠ 0 := by
    intro h
    have : (RatFunc.X : RatFunc E) = 0 :=
      (algebraMap (RatFunc E) K).injective (h.trans (map_zero _).symm)
    exact RatFunc.X_ne_zero this
  -- a polynomial multiple of s is integral over E[X]
  obtain ⟨P, hP0, hPint⟩ := exists_integral_multiples E[X] (RatFunc E) (L := K) {s}
  have hPint' : IsIntegral E[X] (P • s) := hPint s (Finset.mem_singleton_self s)
  have hPs : P • s = aeval (tt E K) P * s := by rw [Algebra.smul_def, algebraMap_poly_K]
  have hPt0 : aeval (tt E K) P ≠ 0 := aeval_tt_ne_zero hP0
  have hsP : ∀ R : ValuationSubring K, PlA E[X] R → aeval (tt E K) P * s ∈ R := by
    intro R hR
    rw [← hPs]
    exact mem_of_isIntegral_of_le hR.2 _ hPint'
  set Q0 := UniqueFactorizationMonoid.radical P with hQ0def
  have hQ00 : Q0 ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  set d0 := Q0.natDegree with hd0
  -- local exponents
  have hloc : ∀ R : ValuationSubring K, ∃ n : ℕ, ∀ r, n ≤ r → 1 ≤ r →
      (PlA E[X] R → aeval (tt E K) P ∈ R.nonunits →
        s ^ r * aeval (tt E K) Q0 ^ (m * r - 1) ∈ R) ∧
      (PlA (Oinf E) R → (s * tt E K ^ m) ^ r * tt E K ∈ R) := by
    intro R
    by_cases hRf : PlA E[X] R ∧ aeval (tt E K) P ∈ R.nonunits
    · obtain ⟨⟨hk, -⟩, ht⟩ := (plA_poly_iff R).1 hRf.1
      obtain ⟨q, hq, hqP, hqn⟩ := exists_irred_below R hRf.1 P hRf.2
      obtain ⟨n, hn⟩ := fin_local hS hm hsM R hRf.1 q hq hqn
      have hqQ : q ∣ Q0 := (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hq hP0).2 hqP
      obtain ⟨Q1, hQ1⟩ := hqQ
      refine ⟨n, fun r hr hr1 => ⟨fun _ _ => ?_, fun hRi => ?_⟩⟩
      · have hq0 : aeval (tt E K) q ≠ 0 := aeval_tt_ne_zero hq.ne_zero
        have hmr : 1 ≤ m * r := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have heq : s ^ r * aeval (tt E K) Q0 ^ (m * r - 1) =
            (s * aeval (tt E K) q ^ m) ^ r * (aeval (tt E K) q)⁻¹ * aeval (tt E K) Q1 ^ (m * r - 1) := by
          have hpw : aeval (tt E K) q ^ (m * r) = aeval (tt E K) q ^ (m * r - 1) * aeval (tt E K) q := by
            rw [← pow_succ, Nat.sub_add_cancel hmr]
          rw [hQ1, map_mul, mul_pow (aeval (tt E K) q), mul_pow s, ← pow_mul, hpw]
          field_simp
        rw [heq]
        exact R.mul_mem _ _ (hn r hr) (R.pow_mem (aeval_mem_of hk ht Q1) _)
      · exact absurd ht ((plA_Oinf_iff R).1 hRi).2
    · by_cases hRi : PlA (Oinf E) R
      · obtain ⟨n, hn⟩ := inf_local hS hm hsN R hRi
        exact ⟨n, fun r hr _ => ⟨fun hRf' hPn => absurd ⟨hRf', hPn⟩ hRf, fun _ => hn r hr⟩⟩
      · exact ⟨0, fun r _ _ => ⟨fun hRf' hPn => absurd ⟨hRf', hPn⟩ hRf, fun h => absurd h hRi⟩⟩
  choose nf hnf using hloc
  have hF1 := finite_PlA_mem (K := K) (A := E[X]) (integralClosure E[X] K) P
    (by rw [algebraMap_poly_K]; exact hPt0)
  have hpiInf : algebraMap (Oinf E) K piInf = (tt E K)⁻¹ := by
    show algebraMap (RatFunc E) K RatFunc.X⁻¹ = _
    rw [map_inv₀]; rfl
  have hF2 := finite_PlA_mem (K := K) (A := Oinf E) (integralClosure (Oinf E) K) piInf
    (by rw [hpiInf]; exact inv_ne_zero ht0)
  set T := hF1.toFinset ∪ hF2.toFinset with hT
  set r := 1 + ∑ R ∈ T, nf R with hrdef
  have hr1 : 1 ≤ r := by omega
  have hnr : ∀ R ∈ T, nf R ≤ r := fun R hR =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hR).trans (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, m * r = a + 1 := ⟨m * r - 1, by
    have : 1 ≤ m * r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  have hmr1 : m * r - 1 = a := by omega
  -- the integral element u
  set u : K := s ^ r * aeval (tt E K) Q0 ^ a with hudef
  have hu_fin : ∀ R : ValuationSubring K, PlA E[X] R → u ∈ R := by
    intro R hR
    obtain ⟨⟨hk, -⟩, ht⟩ := (plA_poly_iff R).1 hR
    by_cases hPn : aeval (tt E K) P ∈ R.nonunits
    · have hRT : R ∈ T := by
        rw [hT, Finset.mem_union, Set.Finite.mem_toFinset]
        left; exact ⟨hR, by rw [algebraMap_poly_K]; exact hPn⟩
      have := (hnf R r (hnr R hRT) hr1).1 hR hPn
      rwa [hmr1] at this
    · have hinv : (aeval (tt E K) P)⁻¹ ∈ R := vs_unit_of_not_nonunits hPt0 hPn
      have hsR : s ∈ R := by
        have := R.mul_mem _ _ hinv (hsP R hR)
        rwa [← mul_assoc, inv_mul_cancel₀ hPt0, one_mul] at this
      exact R.mul_mem _ _ (R.pow_mem hsR _) (R.pow_mem (aeval_mem_of hk ht Q0) _)
  have hu_int : IsIntegral E[X] u := by
    obtain ⟨y, hy⟩ := mem_S_of_forall_PlA (A := E[X]) (S := integralClosure E[X] K) u hu_fin
    rw [← hy]
    exact y.2
  -- the twist at infinity
  set c : RatFunc E := RatFunc.X ^ (a + 2) * (RatFunc.X ^ (d0 * a))⁻¹ with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
    (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero))
  have hcK : algebraMap (RatFunc E) K c = tt E K ^ (a + 2) * (tt E K ^ (d0 * a))⁻¹ := by
    rw [hcdef, map_mul, map_inv₀, map_pow, map_pow]; rfl
  have hu'_inf : ∀ R : ValuationSubring K, PlA (Oinf E) R → c • u ∈ R := by
    intro R hR
    obtain ⟨⟨hk, -⟩, ht⟩ := (plA_Oinf_iff R).1 hR
    have hxn : (tt E K)⁻¹ ∈ R.nonunits := vs_inv_mem_nonunits ht
    have hRT : R ∈ T := by
      rw [hT, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      right; exact ⟨hR, by rw [hpiInf]; exact hxn⟩
    have hyR := (hnf R r (hnr R hRT) hr1).2 hR
    have hQR := poly_div_pow_mem hk ht0 (vs_nonunits_mem hxn) Q0
    have heq : c • u = (s * tt E K ^ m) ^ r * tt E K *
        (aeval (tt E K) Q0 * (tt E K ^ d0)⁻¹) ^ a := by
      rw [Algebra.smul_def, hcK, hudef, mul_pow s, ← pow_mul, ha]
      field_simp
      have h1 : tt E K ^ (a * d0) * (tt E K)⁻¹ ^ (a * d0) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
      linear_combination (-(tt E K ^ 2 * tt E K ^ a * s ^ r * aeval (tt E K) Q0 ^ a)) * h1
    rw [heq]
    exact R.mul_mem _ _ hyR (R.pow_mem hQR _)
  have hu'_int : IsIntegral (Oinf E) (c • u) := by
    obtain ⟨y, hy⟩ := mem_S_of_forall_PlA (A := Oinf E) (S := integralClosure (Oinf E) K) (c • u)
      hu'_inf
    rw [← hy]
    exact y.2
  -- minimal polynomials
  have hint_rat : IsIntegral (RatFunc E) u := Algebra.IsIntegral.isIntegral u
  set G := minpoly (RatFunc E) u with hGdef
  have hGmap : G = (minpoly E[X] u).map (algebraMap E[X] (RatFunc E)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc E) hu_int
  have hG' : minpoly (RatFunc E) (c • u) = G.scaleRoots c :=
    IsIntegrallyClosed.minpoly_smul hc0 hint_rat
  have hG'map : minpoly (RatFunc E) (c • u) =
      (minpoly (Oinf E) (c • u)).map (algebraMap (Oinf E) (RatFunc E)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc E) hu'_int
  have hcoefP : ∀ k, G.coeff k = algebraMap E[X] (RatFunc E) ((minpoly E[X] u).coeff k) := by
    intro k; rw [hGmap, coeff_map]
  have hcoefO : ∀ k, G.coeff k * c ^ (G.natDegree - k) ∈ Oinf E := by
    intro k
    rw [← coeff_scaleRoots, ← hG', hG'map, coeff_map]
    exact ((minpoly (Oinf E) (c • u)).coeff k).2
  -- the polynomial f
  set β : RatFunc E := algebraMap E[X] (RatFunc E) Q0 ^ a with hβ
  have hQ0R : algebraMap E[X] (RatFunc E) Q0 ≠ 0 := by
    intro h0
    exact hQ00 ((IsFractionRing.injective E[X] (RatFunc E)) (h0.trans (map_zero _).symm))
  have hβ0 : β ≠ 0 := pow_ne_zero _ hQ0R
  have hrpos : 0 < r := by omega
  set H := G.scaleRoots β⁻¹ with hH
  refine ⟨expand (RatFunc E) r H, ?_, ?_, ?_⟩
  · rw [monic_expand_iff hrpos, hH, monic_scaleRoots_iff]
    exact minpoly.monic hint_rat
  · rw [expand_aeval]
    have hsr : s ^ r = algebraMap (RatFunc E) K β⁻¹ * u := by
      have hQK : algebraMap (RatFunc E) K (algebraMap E[X] (RatFunc E) Q0) = aeval (tt E K) Q0 := by
        rw [← IsScalarTower.algebraMap_apply, algebraMap_poly_K]
      have hQK0 : aeval (tt E K) Q0 ≠ 0 := aeval_tt_ne_zero hQ00
      rw [hβ, map_inv₀, map_pow, hQK, hudef]
      field_simp
    rw [hsr]
    exact scaleRoots_aeval_eq_zero (minpoly.aeval _ _)
  · intro j hj
    rw [natDegree_expand, hH, natDegree_scaleRoots] at hj ⊢
    rw [coeff_expand hrpos]
    split_ifs with hrj
    · obtain ⟨k, rfl⟩ := hrj
      rw [Nat.mul_div_cancel_left k hrpos, coeff_scaleRoots]
      set n' := G.natDegree with hn'
      have hk' : k < n' := by
        by_contra hcon
        push Not at hcon
        have : n' * r ≤ r * k := by rw [mul_comm]; exact Nat.mul_le_mul_left r hcon
        omega
      obtain ⟨i, hi⟩ : ∃ i, n' = k + (i + 1) := ⟨n' - k - 1, by omega⟩
      have hnk : n' - k = i + 1 := by omega
      have hidx : n' * r - r * k = r * (i + 1) := by
        rw [hi]
        have : (k + (i + 1)) * r = r * k + r * (i + 1) := by ring
        rw [this, Nat.add_sub_cancel_left]
      rw [hidx, hnk]
      by_cases hg0 : (minpoly E[X] u).coeff k = 0
      · left; rw [hcoefP, hg0, map_zero, zero_mul]
      right
      refine ⟨(minpoly E[X] u).coeff k, Q0 ^ (a * (i + 1)), Q0, pow_ne_zero _ hQ00,
        UniqueFactorizationMonoid.squarefree_radical, ?_, ?_, ?_⟩
      · apply pow_dvd_pow
        have : m * (r * (i + 1)) = (a + 1) * (i + 1) := by rw [← mul_assoc, ha]
        rw [this]
        have : (a + 1) * (i + 1) = a * (i + 1) + i + 1 := by ring
        omega
      · rw [natDegree_pow]
        have hO := hcoefO k
        rw [hcoefP, hnk] at hO
        set g := (minpoly E[X] u).coeff k
        have hgR : algebraMap E[X] (RatFunc E) g ≠ 0 := by
          intro h0
          exact hg0 ((IsFractionRing.injective E[X] (RatFunc E)) (h0.trans (map_zero _).symm))
        have hcpow : c ^ (i + 1) = RatFunc.X ^ ((a + 2) * (i + 1)) *
            (RatFunc.X ^ (d0 * a * (i + 1)))⁻¹ := by
          rw [hcdef, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
        have hX1 : (RatFunc.X ^ ((a + 2) * (i + 1)) : RatFunc E) ≠ 0 :=
          pow_ne_zero _ RatFunc.X_ne_zero
        have hX2 : (RatFunc.X ^ (d0 * a * (i + 1)) : RatFunc E)⁻¹ ≠ 0 :=
          inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
        rcases (mem_Oinf_iff_deg _).1 hO with h0 | hdeg
        · exfalso
          rw [hcpow] at h0
          exact mul_ne_zero hgR (mul_ne_zero hX1 hX2) h0
        rw [hcpow, RatFunc.intDegree_mul hgR (mul_ne_zero hX1 hX2), RatFunc.intDegree_mul hX1 hX2,
          RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, intDegree_X_pow', intDegree_X_pow'] at hdeg
        have hm' : m * (r * (i + 1)) = (a + 1) * (i + 1) := by rw [← mul_assoc, ha]
        rw [hm']
        push_cast at hdeg
        have h1 : (0 : ℤ) ≤ i := by positivity
        have h2 : ((g.natDegree + (a + 1) * (i + 1) : ℕ) : ℤ) < ((a * (i + 1) * d0 : ℕ) : ℤ) := by
          push_cast; nlinarith
        exact_mod_cast h2
      · rw [hcoefP, div_eq_mul_inv, map_pow, hβ, inv_pow, ← pow_mul]
    · left; rfl

end MinpolyCore

/-- finiteness over the image of RatFunc, transported from the adjoined subfield -/
lemma fin_transfer {E K : Type} [Field E] [Field K] [Algebra E K] (φ : RatFunc E →+* K)
    (hφ : ∀ e : E, φ (algebraMap E (RatFunc E) e) = algebraMap E K e)
    (ht : Transcendental E (φ RatFunc.X))
    (hfin : FiniteDimensional (IntermediateField.adjoin E {φ RatFunc.X}) K) :
    letI : Algebra (RatFunc E) K := φ.toAlgebra
    FiniteDimensional (RatFunc E) K := by
  letI : Algebra (RatFunc E) K := φ.toAlgebra
  set L := IntermediateField.adjoin E {φ RatFunc.X}
  let e : RatFunc E ≃ₐ[E] L := RatFunc.algEquivOfTranscendental (φ RatFunc.X) ht
  let g : RatFunc E →+* K := (algebraMap L K).comp e.toRingHom
  have hpoly : g.comp (algebraMap (Polynomial E) (RatFunc E)) =
      φ.comp (algebraMap (Polynomial E) (RatFunc E)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, g, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hφ]
      show algebraMap L K (e (algebraMap E (RatFunc E) a)) = _
      rw [e.commutes]
      rfl
    · simp only [RingHom.comp_apply, g, RatFunc.algebraMap_X]
      exact RatFunc.algEquivOfTranscendental_X (φ RatFunc.X) ht
  have hg : g = φ := by
    ext c
    rw [← RatFunc.num_div_denom c, map_div₀, map_div₀]
    congr 1
    · exact DFunLike.congr_fun hpoly _
    · exact DFunLike.congr_fun hpoly _
  letI algL : Algebra (RatFunc E) L := e.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc E) L K :=
    IsScalarTower.of_algebraMap_eq (fun c => (DFunLike.congr_fun hg c).symm)
  haveI : Module.Finite (RatFunc E) L := by
    have := e.toRingEquiv.finite
    exact this
  exact Module.Finite.trans L K

/-- core of `minpoly_bounds`, with the conclusions of `coord_of_transcendental` as hypotheses -/
theorem minpoly_bounds_core {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    (hK : PluriRank.FFHyp E K) (φ : RatFunc E →+* K)
    (hφ : ∀ e : E, φ (algebraMap E (RatFunc E) e) = algebraMap E K e)
    (ht : Transcendental E (φ RatFunc.X)) (m : ℕ) (hm : 0 < m) (s : K)
    (hs : s • PiTensorProduct.tprod K (fun _ : Fin m => KaehlerDifferential.D E K (φ RatFunc.X)) ∈
      PluriRank.ffPluri E K m)
    (hfin : FiniteDimensional (IntermediateField.adjoin E {φ RatFunc.X}) K)
    (hdt : KaehlerDifferential.D E K (φ RatFunc.X) ≠ 0) :
    ∃ f : Polynomial (RatFunc E), f.Monic ∧ Polynomial.eval₂ φ s f = 0 ∧
      ∀ j < f.natDegree, f.coeff j = 0 ∨ ∃ N D Q : Polynomial E, D ≠ 0 ∧ Squarefree Q ∧
        D ∣ Q ^ (m * (f.natDegree - j) - 1) ∧ N.natDegree + m * (f.natDegree - j) < D.natDegree ∧
        f.coeff j = algebraMap (Polynomial E) (RatFunc E) N / algebraMap (Polynomial E) (RatFunc E) D := by
  letI : Algebra (RatFunc E) K := φ.toAlgebra
  haveI : IsScalarTower E (RatFunc E) K := IsScalarTower.of_algebraMap_eq (fun e => (hφ e).symm)
  haveI : FiniteDimensional (RatFunc E) K := fin_transfer φ hφ ht hfin
  have hS : PluriRank.FFSetting E K :=
    ⟨inferInstance, inferInstance, hdt, hK.const, fun R hR => hK.local_gen R hR.1 hR.2⟩
  haveI : CharZero (RatFunc E) := RatFunc.instCharZero
  haveI : Algebra.IsSeparable (RatFunc E) K := Algebra.IsSeparable.of_integral _ _
  have hs' : s • PluriRank.FFaAux.dtm E K m ∈ PluriRank.ffPluri E K m := hs
  rw [PluriRank.FFaAux.ffPluri_eq hS m] at hs'
  obtain ⟨h, hh, hhe⟩ := hs'
  have hhs : h = s := PluriRank.FFaAux.Phi_injective hS m
    (hhe.trans (PluriRank.FFaAux.Phi_apply m s).symm)
  subst hhs
  obtain ⟨hM, hN⟩ := Submodule.mem_inf.mp hh
  have hsM : ∀ R : ValuationSubring K, PluriRank.PlA (Polynomial E) R →
      (PluriRank.wR E K R ^ m)⁻¹ * h ∈ R := by
    intro R hR
    have := (PluriRank.mem_Mm (m : ℤ) h).1 hM R hR
    simpa only [zpow_natCast] using this
  have hsN : ∀ R : ValuationSubring K, PluriRank.PlA (PluriRank.Oinf E) R →
      (PluriRank.wR E K R ^ m)⁻¹ * h ∈ R := by
    intro R hR
    have := (PluriRank.mem_Nm (m : ℤ) h).1 hN R hR
    simpa only [zpow_natCast] using this
  exact core_setting hS hm hsM hsN

/-! ### finiteness of the fibre integral of a regular pluriform -/

section BFin

lemma ratfunc_hom_ext {E F : Type} [Field E] [Field F] (ψ₁ ψ₂ : RatFunc E →+* F)
    (h1 : ∀ a : E, ψ₁ (algebraMap E (RatFunc E) a) = ψ₂ (algebraMap E (RatFunc E) a))
    (h2 : ψ₁ RatFunc.X = ψ₂ RatFunc.X) : ψ₁ = ψ₂ := by
  have hpoly : ψ₁.comp (algebraMap (Polynomial E) (RatFunc E)) =
      ψ₂.comp (algebraMap (Polynomial E) (RatFunc E)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact h1 a
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
      exact h2
  ext c
  rw [← RatFunc.num_div_denom c, map_div₀, map_div₀]
  congr 1
  · exact DFunLike.congr_fun hpoly _
  · exact DFunLike.congr_fun hpoly _

lemma psi_poly {E : Type} [Field E] (σ : E →+* ℂ) (ψ : RatFunc E →+* ℂ)
    (hψ : ∀ a : E, ψ (algebraMap E (RatFunc E) a) = σ a) (N : Polynomial E) :
    ψ (algebraMap (Polynomial E) (RatFunc E) N) = (N.map σ).eval (ψ RatFunc.X) := by
  have h : ψ.comp (algebraMap (Polynomial E) (RatFunc E)) =
      (Polynomial.evalRingHom (ψ RatFunc.X)).comp (Polynomial.mapRingHom σ) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hψ,
        Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    · simp [RatFunc.algebraMap_X]
  exact DFunLike.congr_fun h N

lemma rootMult_pow_le (Q : Polynomial ℂ) (hQ : Q ≠ 0) (h1 : ∀ x, Q.rootMultiplicity x ≤ 1)
    (x : ℂ) (k : ℕ) : (Q ^ k).rootMultiplicity x ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hQ) hQ)]
    have := h1 x
    omega

/-- one coefficient term of the root bound is dominated by an integrable rational function -/
lemma coeff_term {E : Type} [Field E] [CharZero E] (σ : E →+* ℂ) (m i : ℕ) (hm : 0 < m)
    (hi : 0 < i) (a : RatFunc E)
    (ha : a = 0 ∨ ∃ N D Q : Polynomial E, D ≠ 0 ∧ Squarefree Q ∧
        D ∣ Q ^ (m * i - 1) ∧ N.natDegree + m * i < D.natDegree ∧
        a = algebraMap (Polynomial E) (RatFunc E) N / algebraMap (Polynomial E) (RatFunc E) D) :
    ∃ h : ℂ → ℝ≥0∞, Measurable h ∧ ∫⁻ T, h T < ⊤ ∧
      ∀ ψ : RatFunc E →+* ℂ, (∀ e : E, ψ (algebraMap E (RatFunc E) e) = σ e) →
        ‖ψ a‖ₑ ^ ((2 / m : ℝ) / (i : ℝ)) ≤ h (ψ RatFunc.X) := by
  have hexp : (2 / m : ℝ) / (i : ℝ) = (2 / ((m * i : ℕ) : ℝ)) := by
    push_cast; rw [div_div]
  have hpos : (0 : ℝ) < (2 / m : ℝ) / (i : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < i := by exact_mod_cast hi
    positivity
  rcases ha with h0 | ⟨N, D, Q, hD, hQ, hDQ, hdeg, heq⟩
  · refine ⟨fun _ => 0, measurable_const, by simp, fun ψ _ => ?_⟩
    rw [h0, map_zero, enorm_zero, ENNReal.zero_rpow_of_pos hpos]
  set k := m * i with hk
  have hk0 : 0 < k := Nat.mul_pos hm hi
  have hσinj : Function.Injective σ := σ.injective
  have hDσ : D.map σ ≠ 0 := (Polynomial.map_ne_zero_iff hσinj).2 hD
  refine ⟨fun T => (‖(N.map σ).eval T‖ₑ / ‖(D.map σ).eval T‖ₑ) ^ (2 / k : ℝ), ?_, ?_, ?_⟩
  · fun_prop
  · refine ratfun_integrable (N.map σ) (D.map σ) hDσ k hk0 (fun α => ?_) ?_
    · have hQ0 : Q ≠ 0 := hQ.ne_zero
      have hQσ0 : Q.map σ ≠ 0 := (Polynomial.map_ne_zero_iff hσinj).2 hQ0
      have hsep : (Q.map σ).Separable := (PerfectField.separable_iff_squarefree.2 hQ).map
      have h1 : ∀ x, (Q.map σ).rootMultiplicity x ≤ 1 :=
        fun x => Polynomial.rootMultiplicity_le_one_of_separable hsep x
      have hdvd : D.map σ ∣ (Q.map σ) ^ (k - 1) := by
        rw [← Polynomial.map_pow]; exact Polynomial.map_dvd σ hDQ
      have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
        (pow_ne_zero _ hQσ0) hdvd α
      have := rootMult_pow_le (Q.map σ) hQσ0 h1 α (k - 1)
      omega
    · rw [Polynomial.natDegree_map, Polynomial.natDegree_map]; exact hdeg
  · intro ψ hψ
    rw [hexp, heq, map_div₀, psi_poly σ ψ hψ, psi_poly σ ψ hψ]
    have hDT : (D.map σ).eval (ψ RatFunc.X) ≠ 0 := by
      rw [← psi_poly σ ψ hψ]
      intro h0
      apply hD
      have := (map_eq_zero_iff ψ ψ.injective).1 h0
      exact (IsFractionRing.injective (Polynomial E) (RatFunc E)) (this.trans (map_zero _).symm)
    rw [← ofReal_norm, norm_div, ENNReal.ofReal_div_of_pos (norm_pos_iff.2 hDT), ofReal_norm,
      ofReal_norm]

/-- core of `B_fin` (the integral is `Igen` unfolded), with the conclusions of
`coord_of_transcendental` as hypotheses -/
theorem B_fin_core {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K]
    (hK : PluriRank.FFHyp E K)
    (σ : E →+* ℂ) (t : K) (ht : Transcendental E t)
    (m : ℕ) (hm : 0 < m) (s : K)
    (hs : s • PiTensorProduct.tprod K (fun _ : Fin m => KaehlerDifferential.D E K t) ∈
      PluriRank.ffPluri E K m)
    (hfin : FiniteDimensional (IntermediateField.adjoin E {t}) K)
    (hdt : KaehlerDifferential.D E K t ≠ 0) :
    ∫⁻ T : ℂ, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
      ‖τ.1 s‖ₑ ^ (2 / m : ℝ) < ⊤ := by
  set L := IntermediateField.adjoin E {t} with hL
  let e : RatFunc E ≃ₐ[E] L := RatFunc.algEquivOfTranscendental t ht
  let φ : RatFunc E →+* K := (algebraMap L K).comp e.toRingHom
  have hφX : φ RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  have hφ : ∀ a : E, φ (algebraMap E (RatFunc E) a) = algebraMap E K a := by
    intro a
    show algebraMap L K (e (algebraMap E (RatFunc E) a)) = _
    rw [e.commutes]
    rfl
  have ht' : Transcendental E (φ RatFunc.X) := by rw [hφX]; exact ht
  have hs' : s • PiTensorProduct.tprod K
      (fun _ : Fin m => KaehlerDifferential.D E K (φ RatFunc.X)) ∈ PluriRank.ffPluri E K m := by
    rw [hφX]; exact hs
  have hfin' : FiniteDimensional (IntermediateField.adjoin E {φ RatFunc.X}) K := by
    rw [hφX]; exact hfin
  have hdt' : KaehlerDifferential.D E K (φ RatFunc.X) ≠ 0 := by rw [hφX]; exact hdt
  obtain ⟨f, hfmon, hfroot, hfcoef⟩ := minpoly_bounds_core hK φ hφ ht' m hm s hs' hfin' hdt'
  letI : Algebra (RatFunc E) K := φ.toAlgebra
  haveI : FiniteDimensional (RatFunc E) K := fin_transfer φ hφ ht' hfin'
  set n := f.natDegree with hn
  set p : ℝ := 2 / m with hp
  have hp0 : 0 ≤ p := by positivity
  have hterm : ∀ j, ∃ h : ℂ → ℝ≥0∞, Measurable h ∧ ∫⁻ T, h T < ⊤ ∧ (j < n →
      ∀ ψ : RatFunc E →+* ℂ, (∀ a : E, ψ (algebraMap E (RatFunc E) a) = σ a) →
        ‖ψ (f.coeff j)‖ₑ ^ (p / ((n - j : ℕ) : ℝ)) ≤ h (ψ RatFunc.X)) := by
    intro j
    by_cases hj : j < n
    · obtain ⟨h, h1, h2, h3⟩ := coeff_term σ m (n - j) hm (by omega) (f.coeff j) (hfcoef j hj)
      exact ⟨h, h1, h2, fun _ => h3⟩
    · exact ⟨fun _ => 0, measurable_const, by simp, fun h => absurd h hj⟩
  choose hf hfm hfint hfb using hterm
  set C : ℝ≥0∞ := (Module.finrank (RatFunc E) K : ℝ≥0∞) * 2 ^ p with hC
  have hCtop : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.rpow_ne_top_of_nonneg hp0 (by simp))
  have hpt : ∀ T : ℂ, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
      ‖τ.1 s‖ₑ ^ p ≤ C * ∑ j ∈ Finset.range n, hf j T := by
    intro T
    by_cases hne : Nonempty {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T}
    swap
    · rw [not_nonempty_iff] at hne
      simp
    obtain ⟨τ0, hτ0σ, hτ0t⟩ := hne.some
    set ψ : RatFunc E →+* ℂ := τ0.comp φ with hψdef
    have hψσ : ∀ a : E, ψ (algebraMap E (RatFunc E) a) = σ a := by
      intro a
      show τ0 (φ _) = _
      rw [hφ]
      exact DFunLike.congr_fun hτ0σ a
    have hψX : ψ RatFunc.X = T := by
      show τ0 (φ RatFunc.X) = T
      rw [hφX, hτ0t]
    have hcomp : ∀ τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
        τ.1.comp φ = ψ := by
      intro τ
      refine ratfunc_hom_ext _ _ (fun a => ?_) ?_
      · show τ.1 (φ _) = τ0 (φ _)
        rw [hφ]
        exact (DFunLike.congr_fun τ.2.1 a).trans (DFunLike.congr_fun hτ0σ a).symm
      · show τ.1 (φ _) = τ0 (φ _)
        rw [hφX, τ.2.2, hτ0t]
    have hbound : ∀ τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
        ‖τ.1 s‖ₑ ^ p ≤ 2 ^ p * ∑ j ∈ Finset.range n, hf j T := by
      intro τ
      have hmon : (f.map ψ).Monic := hfmon.map ψ
      have hdeg : (f.map ψ).natDegree = n := hfmon.natDegree_map ψ
      have hroot : (f.map ψ).eval (τ.1 s) = 0 := by
        rw [Polynomial.eval_map, ← hcomp τ, ← Polynomial.hom_eval₂, hfroot, map_zero]
      have hrb := root_bound (f.map ψ) hmon (τ.1 s) hroot p hp0
      rw [hdeg] at hrb
      refine hrb.trans (mul_le_mul_right (Finset.sum_le_sum fun j hj => ?_) _)
      rw [Polynomial.coeff_map]
      have := hfb j (Finset.mem_range.1 hj) ψ hψσ
      rwa [hψX] at this
    letI : Algebra (RatFunc E) ℂ := ψ.toAlgebra
    let ι : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T} → (K →ₐ[RatFunc E] ℂ) :=
      fun τ => { τ.1 with commutes' := fun c => DFunLike.congr_fun (hcomp τ) c }
    have hι : Function.Injective ι := by
      intro a b hab
      apply Subtype.ext
      ext x
      exact DFunLike.congr_fun hab x
    haveI : Finite {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T} :=
      Finite.of_injective ι hι
    have hcard : Nat.card {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T} ≤
        Module.finrank (RatFunc E) K :=
      (Nat.card_le_card_of_injective ι hι).trans (card_algHom_le_finrank (RatFunc E) K ℂ)
    letI := Fintype.ofFinite {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T}
    rw [tsum_fintype]
    calc ∑ τ, ‖τ.1 s‖ₑ ^ p ≤ ∑ _τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
          2 ^ p * ∑ j ∈ Finset.range n, hf j T := Finset.sum_le_sum fun τ _ => hbound τ
      _ = (Fintype.card {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T} : ℝ≥0∞) *
          (2 ^ p * ∑ j ∈ Finset.range n, hf j T) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Module.finrank (RatFunc E) K : ℝ≥0∞) * (2 ^ p * ∑ j ∈ Finset.range n, hf j T) := by
          gcongr
          rw [← Nat.card_eq_fintype_card]
          exact_mod_cast hcard
      _ = C * ∑ j ∈ Finset.range n, hf j T := by rw [hC, mul_assoc]
  calc ∫⁻ T : ℂ, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
        ‖τ.1 s‖ₑ ^ (2 / m : ℝ) ≤ ∫⁻ T, C * ∑ j ∈ Finset.range n, hf j T := lintegral_mono hpt
    _ = C * ∑ j ∈ Finset.range n, ∫⁻ T, hf j T := by
        rw [lintegral_const_mul' _ _ hCtop, lintegral_finsetSum _ (fun j _ => hfm j)]
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hCtop)
        (ENNReal.sum_lt_top.2 fun j _ => hfint j)

end BFin

end

end ArakDeg
