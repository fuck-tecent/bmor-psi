import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.PrimeDistribution.ExplicitFormula

namespace QB113
open LixiangAnalyticNumberTheory.PrimeDistribution Finset

noncomputable def rr (y : ℝ) : ℂ := (1/2:ℂ) + Complex.I*y
noncomputable def mz (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rr y)

lemma rr_re (y : ℝ) : (rr y).re = 1/2 := by simp [rr]
lemma rr_im (y : ℝ) : (rr y).im = y := by simp [rr]
lemma rr_inj : Function.Injective rr := by
  intro a b h
  have := congrArg Complex.im h
  rwa [rr_im, rr_im] at this

lemma zero_of_pos {y : ℝ} (h : 0 < mz y) : riemannZeta (rr y) = 0 := by
  have h1 : 0 < (rr y).re := by rw [rr_re]; norm_num
  have h2 : (rr y).re < 1 := by rw [rr_re]; norm_num
  exact (zeroMultiplicity_pos_iff h1 h2).mp h

lemma strip_fiber : ∃ C > 0, ∀ (τ : ℝ) (F : Finset ℝ), (∀ z ∈ F, 0 < mz z ∧ |z - τ| ≤ 2) →
    (∑ z ∈ F, (mz z : ℝ)) ≤ C * Real.log (|τ| + 2) := by
  obtain ⟨C, hC, h⟩ := sum_zeroMultiplicity_strip_le
  refine ⟨C, hC, fun τ F hF => ?_⟩
  have hS := h τ (F.image rr) (by
    intro ρ hρ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨h1, h2⟩ := hF z hz
    refine ⟨zero_of_pos h1, by rw [rr_re]; norm_num, by rw [rr_re]; norm_num, by rw [rr_im]; exact h2⟩)
  rw [Finset.sum_image (fun a _ b _ hab => rr_inj hab)] at hS
  exact hS

lemma total_count : ∃ C > 0, ∀ T : ℝ, 2 ≤ T → ∀ Γ : Finset ℝ,
    (∀ y ∈ Γ, 0 < mz y ∧ 0 < y ∧ y ≤ T) → (∑ y ∈ Γ, (mz y : ℝ)) ≤ C * T * Real.log T := by
  obtain ⟨C, hC, h⟩ := sum_zeroMultiplicity_nontrivialZerosUpTo_le
  refine ⟨C, hC, fun T hT Γ hΓ => ?_⟩
  refine le_trans ?_ (h T hT)
  change (∑ y ∈ Γ, (zeroMultiplicity (rr y) : ℝ)) ≤ _
  rw [← Finset.sum_image (f := fun ρ => (zeroMultiplicity ρ : ℝ)) (fun a _ b _ hab => rr_inj hab)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hρ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨h1, h2, h3⟩ := hΓ z hz
    rw [mem_nontrivialZerosUpTo, rr_re, rr_im, abs_of_pos h2]
    exact ⟨zero_of_pos h1, by norm_num, by norm_num, h3⟩
  · intro _ _ _; positivity

lemma harm (J : ℕ) : ∑ j ∈ range J, 1/(1+(j:ℝ)^2) ≤ 4 - 4/((J:ℝ)+1) := by
  induction J with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1/(1+(n:ℝ)^2) ≤ 4/((n:ℝ)+1) - 4/(((n+1:ℕ):ℝ)+1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma inner_bound {C : ℝ} (hC : 0 < C)
    (hstrip : ∀ (τ : ℝ) (F : Finset ℝ), (∀ z ∈ F, 0 < mz z ∧ |z - τ| ≤ 2) →
      (∑ z ∈ F, (mz z : ℝ)) ≤ C * Real.log (|τ| + 2))
    {T : ℝ} (hT : 1 ≤ T) (Γ : Finset ℝ) (hΓ : ∀ z ∈ Γ, 0 < mz z ∧ 0 < z ∧ z ≤ T)
    {y : ℝ} (hy0 : 0 < y) (hyT : y ≤ T) :
    (∑ z ∈ Γ, (mz z : ℝ) * (4/(4+(y-z)^2))) ≤ 8 * C * Real.log (2*T+6) := by
  classical
  set J := ⌊T/2⌋₊ + 1 with hJ
  let g : ℝ → ℕ := fun z => ⌊|y - z|/2⌋₊
  have hmaps : ∀ z ∈ Γ, g z ∈ range J := by
    intro z hz
    obtain ⟨_, hz0, hzT⟩ := hΓ z hz
    rw [Finset.mem_range, hJ, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have : |y - z| ≤ T := by rw [abs_le]; constructor <;> linarith
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hL : 0 ≤ Real.log (2*T+6) := Real.log_nonneg (by linarith)
  have hfib : ∀ j ∈ range J, (∑ z ∈ Γ with g z = j, (mz z : ℝ) * (4/(4+(y-z)^2))) ≤
      (2 * C * Real.log (2*T+6)) * (1/(1+(j:ℝ)^2)) := by
    intro j _
    have hw : ∀ z ∈ Γ.filter (fun z => g z = j), (mz z : ℝ) * (4/(4+(y-z)^2)) ≤
        (mz z : ℝ) * (1/(1+(j:ℝ)^2)) := by
      intro z hz
      obtain ⟨_, hgz⟩ := Finset.mem_filter.mp hz
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hj : (j:ℝ) ≤ |y - z|/2 := by
        rw [← hgz]; exact Nat.floor_le (by positivity)
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have hsq : 4 * (j:ℝ)^2 ≤ (y-z)^2 := by
        have : (2*(j:ℝ))^2 ≤ |y-z|^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [sq_abs] at this; nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (Finset.sum_le_sum hw).trans ?_
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun z => y ≤ z)]
    have hfacts : ∀ z ∈ Γ.filter (fun z => g z = j),
        0 < mz z ∧ (j:ℝ)*2 ≤ |y - z| ∧ |y - z| < (j:ℝ)*2 + 2 ∧ |y - z| ≤ T := by
      intro z hz
      obtain ⟨hzΓ, hgz⟩ := Finset.mem_filter.mp hz
      obtain ⟨hm, hz0, hzT⟩ := hΓ z hzΓ
      have h1 : (j:ℝ) ≤ |y - z|/2 := by rw [← hgz]; exact Nat.floor_le (by positivity)
      have h2 : |y - z|/2 < (j:ℝ) + 1 := by rw [← hgz]; exact Nat.lt_floor_add_one _
      have h3 : |y - z| ≤ T := by rw [abs_le]; constructor <;> linarith
      exact ⟨hm, by linarith, by linarith, h3⟩
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hjT : (j:ℝ)*2 ≤ T ∨ Γ.filter (fun z => g z = j) = ∅ := by
      by_cases he : Γ.filter (fun z => g z = j) = ∅
      · exact Or.inr he
      · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr he
        obtain ⟨_, h1, _, h3⟩ := hfacts z hz
        exact Or.inl (by linarith)
    rcases hjT with hjT | hjT
    · have hup := hstrip (y + (j:ℝ)*2 + 1) ((Γ.filter (fun z => g z = j)).filter (fun z => y ≤ z)) (by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨hm, h1, h2, _⟩ := hfacts z hz1
        rw [abs_of_nonpos (by linarith)] at h1 h2
        refine ⟨hm, ?_⟩
        rw [abs_le]; constructor <;> linarith)
      have hdn := hstrip (y - (j:ℝ)*2 - 1) ((Γ.filter (fun z => g z = j)).filter (fun z => ¬ y ≤ z)) (by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        obtain ⟨hm, h1, h2, _⟩ := hfacts z hz1
        rw [abs_of_pos (by linarith)] at h1 h2
        refine ⟨hm, ?_⟩
        rw [abs_le]; constructor <;> linarith)
      have hl1 : Real.log (|y + (j:ℝ)*2 + 1| + 2) ≤ Real.log (2*T+6) := by
        apply Real.log_le_log (by positivity)
        rw [abs_of_pos (by linarith)]; linarith
      have hl2 : Real.log (|y - (j:ℝ)*2 - 1| + 2) ≤ Real.log (2*T+6) := by
        apply Real.log_le_log (by positivity)
        have : |y - (j:ℝ)*2 - 1| ≤ T + 1 := by rw [abs_le]; constructor <;> linarith
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hl1 hC.le, mul_le_mul_of_nonneg_left hl2 hC.le]
    · rw [hjT]; simp only [Finset.filter_empty, Finset.sum_empty, add_zero]; positivity
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hh := harm J
  have hJ0 : 0 < 4/((J:ℝ)+1) := by positivity
  have hpos : 0 ≤ 2 * C * Real.log (2*T+6) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hpos]

lemma P_bound : ∃ CP > 0, ∀ T : ℝ, 6 ≤ T → ∀ Γ : Finset ℝ,
    (∀ y ∈ Γ, 0 < mz y ∧ 0 < y ∧ y ≤ T) → ∀ x : ℝ,
    |∑ y ∈ Γ, ∑ z ∈ Γ, (mz y:ℝ) * mz z * (4/(4+(y-z)^2)) * Real.cos ((y-z)*Real.log x)| ≤
      CP * T * Real.log T ^ 2 := by
  obtain ⟨C, hC, hstrip⟩ := strip_fiber
  obtain ⟨C', hC', hcount⟩ := total_count
  refine ⟨16 * C * C', by positivity, fun T hT Γ hΓ x => ?_⟩
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2 : Real.log (2*T+6) ≤ 2 * Real.log T := by
    have he : Real.log (T^2) = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← he]
    apply Real.log_le_log (by linarith)
    nlinarith
  have h1 : |∑ y ∈ Γ, ∑ z ∈ Γ, (mz y:ℝ) * mz z * (4/(4+(y-z)^2)) * Real.cos ((y-z)*Real.log x)| ≤
      ∑ y ∈ Γ, (mz y:ℝ) * ∑ z ∈ Γ, (mz z:ℝ) * (4/(4+(y-z)^2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [abs_mul]
    have hc := Real.abs_cos_le_one ((y-z)*Real.log x)
    have hn : 0 ≤ (mz y:ℝ) * mz z * (4/(4+(y-z)^2)) := by positivity
    rw [abs_of_nonneg hn]
    nlinarith
  refine h1.trans ?_
  have h2 : ∀ y ∈ Γ, (mz y:ℝ) * ∑ z ∈ Γ, (mz z:ℝ) * (4/(4+(y-z)^2)) ≤
      (mz y:ℝ) * (8 * C * Real.log (2*T+6)) := by
    intro y hy
    obtain ⟨_, hy0, hyT⟩ := hΓ y hy
    exact mul_le_mul_of_nonneg_left (inner_bound hC hstrip (by linarith) Γ hΓ hy0 hyT)
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  have h3 := hcount T (by linarith) Γ hΓ
  have h4 : 8 * C * Real.log (2*T+6) ≤ 16 * C * Real.log T := by nlinarith
  have h5 : 0 ≤ ∑ y ∈ Γ, (mz y : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  calc (∑ y ∈ Γ, (mz y : ℝ)) * (8 * C * Real.log (2*T+6))
      ≤ (C' * T * Real.log T) * (16 * C * Real.log T) :=
        mul_le_mul h3 h4 (by have := Real.log_nonneg (show (1:ℝ) ≤ 2*T+6 by linarith); positivity)
          (by have : 0 ≤ T := by linarith
              positivity)
    _ = 16 * C * C' * T * Real.log T ^ 2 := by ring

noncomputable def ax (x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n))

lemma ax_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ ax x n := by
  unfold ax
  apply mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
  apply le_min (Real.sqrt_nonneg _)
  exact mul_nonneg (div_nonneg hx (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

lemma tail_pt {x u : ℝ} (hx : 1 ≤ x) (hu : x^16 ≤ u) :
    Real.log u * ((x/u) * Real.sqrt (x/u)) ≤ 32 * (u^(9/8:ℝ))⁻¹ := by
  have hu1 : 1 ≤ u := le_trans (one_le_pow₀ hx) hu
  have hu0 : 0 < u := by linarith
  set v := u^((32:ℕ)⁻¹ : ℝ) with hvdef
  have hvu : v^32 = u := Real.rpow_inv_natCast_pow hu0.le (by norm_num)
  have hv1 : 1 ≤ v := Real.one_le_rpow hu1 (by positivity)
  have hv0 : 0 < v := by linarith
  have hxv : x ≤ v^2 := by
    have h : x^16 ≤ (v^2)^16 := by rw [← pow_mul, show 2*16 = 32 by norm_num, hvu]; exact hu
    exact (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num)).mp h
  have hlog : Real.log u ≤ 32 * v := by
    rw [← hvu, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hv0
    push_cast; linarith
  have hr : x/u ≤ 1/v^30 := by
    rw [← hvu, div_le_div_iff₀ (by positivity) (by positivity)]
    have : v^32 = v^2 * v^30 := by ring
    rw [this]; nlinarith [pow_pos hv0 30]
  have hr0 : 0 ≤ x/u := by positivity
  have hs : Real.sqrt (x/u) ≤ 1/v^15 := by
    rw [show (1:ℝ)/v^30 = (1/v^15)^2 by field_simp] at hr
    calc Real.sqrt (x/u) ≤ Real.sqrt ((1/v^15)^2) := Real.sqrt_le_sqrt hr
      _ = 1/v^15 := Real.sqrt_sq (by positivity)
  have hpow : u^(9/8:ℝ) = v^36 := by
    rw [← hvu, ← Real.rpow_natCast v 32, ← Real.rpow_mul hv0.le]
    rw [show ((32:ℕ):ℝ) * (9/8) = ((36:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  calc Real.log u * ((x/u) * Real.sqrt (x/u)) ≤ (32 * v) * ((1/v^30) * (1/v^15)) := by
        apply mul_le_mul hlog (mul_le_mul hr hs (Real.sqrt_nonneg _) (by positivity))
          (by positivity) (by positivity)
    _ = 32 * (1/v^44) := by field_simp
    _ ≤ 32 * (v^36)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [one_div]
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ hv1 (by norm_num)

lemma ax_tail {x : ℝ} (hx : 1 ≤ x) (m : ℕ) (hm : x^16 ≤ m) :
    ax x m ≤ 32 * (((m:ℝ))^(9/8:ℝ))⁻¹ := by
  have hm1 : (1:ℝ) ≤ m := le_trans (one_le_pow₀ hx) hm
  unfold ax
  have hf : 0 ≤ ((x/m)*Real.sqrt (x/m)) := by positivity
  calc ArithmeticFunction.vonMangoldt m * min (Real.sqrt (m/x)) ((x/m)*Real.sqrt (x/m))
      ≤ Real.log m * ((x/m)*Real.sqrt (x/m)) :=
        mul_le_mul ArithmeticFunction.vonMangoldt_le_log (min_le_right _ _)
          (le_min (Real.sqrt_nonneg _) hf) (Real.log_nonneg hm1)
    _ ≤ _ := tail_pt hx hm

lemma ax_mid {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (h1 : x/4 < n) (h2 : (n:ℝ) ≤ x) :
    (if n.Prime then Real.log n else 0)/2 ≤ ax x n := by
  have hn0 : (0:ℝ) < n := by linarith
  have hmin : 1/2 ≤ min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n)) := by
    apply le_min
    · rw [show (1:ℝ)/2 = Real.sqrt (1/4) by
          rw [show (1:ℝ)/4 = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ (by linarith)]; linarith
    · have h3 : 1 ≤ x/n := by rw [le_div_iff₀ hn0]; linarith
      have h4 : 1 ≤ Real.sqrt (x/n) := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h3
      nlinarith
  unfold ax
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
    nlinarith
  · have := ax_nonneg (by linarith : (0:ℝ) ≤ x) n
    unfold ax at this
    linarith

lemma theta_diff {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x - Chebyshev.theta (x/4) =
      ∑ n ∈ Ioc ⌊x/4⌋₊ ⌊x⌋₊, if n.Prime then Real.log n else 0 := by
  unfold Chebyshev.theta
  rw [Finset.sum_filter, Finset.sum_filter]
  have hle : ⌊x/4⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by linarith)
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle]
  ring

lemma theta_lower {x : ℝ} (hx : 10^9 ≤ x) : x/5 ≤ Chebyshev.theta x - Chebyshev.theta (x/4) := by
  have hx0 : 0 < x := by linarith
  have h1 := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  have h2 := Chebyshev.theta_le_log4_mul_x (show 0 ≤ x/4 by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set q := Real.sqrt (Real.sqrt x) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q^4 = x := by
    rw [show q^4 = (q^2)^2 by ring, hq2, Real.sq_sqrt hx0.le]
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hq4; norm_num at hq4; linarith
  have hlogx : Real.log x < 4 * q := by
    rw [← hq4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hqpos
    push_cast; linarith
  have hq177 : 177 ≤ q := by
    by_contra hc
    push Not at hc
    have : q^4 < 177^4 := pow_lt_pow_left₀ hc hq0 (by norm_num)
    rw [hq4] at this; norm_num at this; linarith
  have hlogx2 : Real.log (x+2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) hx0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt x * Real.log x ≤ q^2 * (4*q) := by
    rw [← hq2]; exact mul_le_mul_of_nonneg_left hlogx.le (by positivity)
  have hbig : 2 + 4*q + 8*q^3 ≤ (1/10) * q^4 := by
    have hq3 : 177 * q^3 ≤ q^4 := by
      have : q^4 = q * q^3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hq177 (by positivity)
    have hqq : 4*q + 2 ≤ q^3 := by nlinarith
    nlinarith
  rw [hq4] at hbig
  nlinarith

noncomputable def KK : ℝ := ∑' n : ℕ, (((n:ℝ)+1)^(9/8:ℝ))⁻¹

lemma KK_summable : Summable (fun n : ℕ => (((n:ℝ)+1)^(9/8:ℝ))⁻¹) := by
  have h := (Real.summable_nat_rpow_inv (p := 9/8)).mpr (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h
  convert h2 using 2 with n
  push_cast; ring_nf

lemma KK_nonneg : 0 ≤ KK := tsum_nonneg (fun n => by positivity)

lemma M_facts {x : ℝ} (hx : 1 ≤ x) :
    x^16 ≤ ((⌈x⌉₊^16 : ℕ) : ℝ) ∧ Real.log ((⌈x⌉₊^16 : ℕ) : ℝ) ≤ 16 * Real.log (x+1) := by
  have hx0 : 0 ≤ x := by linarith
  constructor
  · push_cast
    exact pow_le_pow_left₀ hx0 (Nat.le_ceil x) 16
  · push_cast
    rw [Real.log_pow]; push_cast
    have hc1 : (1:ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
    have : Real.log (⌈x⌉₊:ℝ) ≤ Real.log (x+1) :=
      Real.log_le_log (by linarith) (Nat.ceil_lt_add_one hx0).le
    linarith

lemma re_lower {x : ℝ} (hx : 1 ≤ x) (hsum : Summable (fun n => ax x n)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * (16 * Real.log (x+1)) ≤ 1) (M : ℕ) (hMx : x^16 ≤ (M:ℝ))
    (hlogM : Real.log M ≤ 16 * Real.log (x+1)) :
    (1/2) * (∑ n ∈ range M, ax x n) - 32 * KK ≤
      ∑' n, ax x n * Real.cos (t * Real.log n) := by
  have hx0 : 0 ≤ x := by linarith
  have hf : Summable (fun n => ax x n * Real.cos (t * Real.log n)) := by
    refine Summable.of_norm_bounded hsum (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ax_nonneg hx0 n)]
    exact mul_le_of_le_one_right (ax_nonneg hx0 n) (Real.abs_cos_le_one _)
  rw [← hf.sum_add_tsum_nat_add M]
  have h1 : (1/2) * (∑ n ∈ range M, ax x n) ≤ ∑ n ∈ range M, ax x n * Real.cos (t * Real.log n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hcos : 1/2 ≤ Real.cos (t * Real.log n) := by
      have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have hln : Real.log n ≤ Real.log M := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
          exact Real.log_natCast_nonneg M
        · exact Real.log_le_log (by exact_mod_cast hpos)
            (by exact_mod_cast (Finset.mem_range.mp hn).le)
      have hu : t * Real.log n ≤ 1 := by
        calc t * Real.log n ≤ t * (16 * Real.log (x+1)) :=
              mul_le_mul_of_nonneg_left (hln.trans hlogM) ht0
          _ ≤ 1 := ht
      have hu0 : 0 ≤ t * Real.log n := mul_nonneg ht0 hl0
      have := Real.one_sub_sq_div_two_le_cos (x := t * Real.log n)
      nlinarith
    have := ax_nonneg hx0 n
    nlinarith
  have hg := KK_summable
  have h2 : -(32 * KK) ≤ ∑' i, ax x (i + M) * Real.cos (t * Real.log ((i + M : ℕ) : ℝ)) := by
    rw [KK, ← tsum_mul_left, ← tsum_neg]
    refine Summable.tsum_le_tsum (fun i => ?_) (hg.mul_left 32).neg
      ((summable_nat_add_iff (f := fun n : ℕ => ax x n * Real.cos (t * Real.log n)) M).mpr hf)
    have hm : x^16 ≤ ((i + M : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have ht1 := ax_tail hx (i + M) hm
    have hM1 : (1:ℝ) ≤ M := le_trans (one_le_pow₀ hx) hMx
    have hcmp : ((((i + M : ℕ) : ℝ))^(9/8:ℝ))⁻¹ ≤ (((i:ℝ)+1)^(9/8:ℝ))⁻¹ := by
      apply inv_anti₀ (by positivity)
      apply Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by norm_num)
    have hc := Real.neg_one_le_cos (t * Real.log ((i + M : ℕ) : ℝ))
    have hpos := ax_nonneg hx0 (i + M)
    nlinarith
  linarith

lemma sum_main {x : ℝ} (hx : 10^9 ≤ x) (M : ℕ) (hM : ⌊x⌋₊ < M) :
    x/10 ≤ ∑ n ∈ range M, ax x n := by
  have hx0 : 0 ≤ x := by linarith
  have hsub : Ioc ⌊x/4⌋₊ ⌊x⌋₊ ⊆ range M := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_range]; omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ax_nonneg hx0 n)
  have h2 : (∑ n ∈ Ioc ⌊x/4⌋₊ ⌊x⌋₊, (if n.Prime then Real.log n else 0)/2) ≤
      ∑ n ∈ Ioc ⌊x/4⌋₊ ⌊x⌋₊, ax x n := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    apply ax_mid (by linarith)
    · have := Nat.lt_floor_add_one (x/4)
      have h' : ((⌊x/4⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
      push_cast at h'
      linarith
    · exact le_trans (by exact_mod_cast hn.2) (Nat.floor_le hx0)
  rw [← Finset.sum_div, ← theta_diff hx0] at h2
  have h3 := theta_lower hx
  linarith

lemma ceil_facts {x : ℝ} (hx : 10^9 ≤ x) : ⌊x⌋₊ < ⌈x⌉₊^16 := by
  have h2 : 2 ≤ ⌈x⌉₊ := by
    have : (2:ℝ) ≤ ⌈x⌉₊ := le_trans (by linarith) (Nat.le_ceil x)
    exact_mod_cast this
  calc ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
    _ = ⌈x⌉₊^1 := (pow_one _).symm
    _ < ⌈x⌉₊^16 := Nat.pow_lt_pow_right (by omega) (by norm_num)

lemma V_lower {x : ℝ} (hx : 10^9 ≤ x) (hxK : 3200 * KK ≤ x)
    (hsum : ∀ t : ℝ, Summable (fun n : ℕ => (ax x n : ℂ) *
      Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t * (16 * Real.log (x+1)) ≤ 1) :
    (x/25)^2 ≤ ‖∑' n : ℕ, (ax x n : ℂ) * Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))‖^2 := by
  have hx1 : 1 ≤ x := by linarith
  have hreal : Summable (fun n => ax x n) := by
    have h0 := hsum 0
    have heq : (fun n : ℕ => (ax x n : ℂ) * Complex.exp (Complex.I * ((-0 * Real.log n : ℝ) : ℂ))) =
        (fun n : ℕ => ((ax x n : ℝ) : ℂ)) := by
      funext n; simp
    rw [heq] at h0
    exact Complex.summable_ofReal.mp h0
  have hre : (∑' n : ℕ, (ax x n : ℂ) * Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))).re =
      ∑' n, ax x n * Real.cos (t * Real.log n) := by
    rw [Complex.re_tsum (hsum t)]
    congr 1
    funext n
    rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
  obtain ⟨hMx, hlogM⟩ := M_facts hx1
  have hlow := re_lower hx1 hreal ht0 ht _ hMx hlogM
  have hmain := sum_main hx _ (ceil_facts hx)
  have hK := KK_nonneg
  have hpos : x/25 ≤ (∑' n : ℕ, (ax x n : ℂ) * Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))).re := by
    rw [hre]; linarith
  have hab := Complex.abs_re_le_norm (∑' n : ℕ, (ax x n : ℂ) * Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ)))
  have hx25 : 0 ≤ x/25 := by linarith
  have := le_trans hpos (le_trans (le_abs_self _) hab)
  exact pow_le_pow_left₀ hx25 this 2

lemma int_lower {x T : ℝ} (hx : 10^9 ≤ x) (hxK : 3200 * KK ≤ x) (hT : 1 ≤ T)
    (hsum : ∀ t : ℝ, Summable (fun n : ℕ => (ax x n : ℂ) *
      Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))))
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ =>
      ‖∑' n : ℕ, (ax x n : ℂ) * Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))‖^2)
      (Set.Icc 0 T)) :
    (1/(16 * Real.log (x+1))) * (x/25)^2 ≤
      ∫ t in Set.Icc (0:ℝ) T, ‖∑' n : ℕ, (ax x n : ℂ) *
        Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ))‖^2 := by
  set L := Real.log (x+1) with hL
  have hL0 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  set δ := 1/(16 * L) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ T := by
    rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  have hsub : Set.Icc (0:ℝ) δ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl hδ1
  have h1 := MeasureTheory.setIntegral_mono_set hint
    (MeasureTheory.ae_of_all _ (fun t => by positivity))
    (Filter.Eventually.of_forall (fun t ht => hsub ht))
  refine le_trans ?_ h1
  have h2 := MeasureTheory.setIntegral_mono_on
    (f := fun _ : ℝ => (x/25)^2)
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    (hint.mono_set hsub) measurableSet_Icc (fun t ht => by
      obtain ⟨ht0, htδ⟩ := ht
      apply V_lower hx hxK hsum ht0
      calc t * (16 * L) ≤ δ * (16 * L) := mul_le_mul_of_nonneg_right htδ (by positivity)
        _ = 1 := by rw [hδ]; field_simp)
  refine le_trans (le_of_eq ?_) h2
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hδ0, smul_eq_mul, sub_zero]

lemma final {B CP Pv Iv : ℝ} (hB40 : 40 ≤ B) (hCP : 0 < CP) (hBC : 20000*(1+7*CP)+1 ≤ B)
    (hP : |Pv| ≤ CP * Real.exp B * Real.log (Real.exp B) ^ 2)
    (hI : (1/(16 * Real.log (Real.exp B * B^4 + 1))) * ((Real.exp B * B^4)/25)^2 ≤ Iv)
    (hbd : |2*Real.pi*Pv - Iv/(Real.exp B * B^4)| ≤ (Real.exp B)^(2/3:ℝ)) : False := by
  set T := Real.exp B with hT
  have hT0 : 0 < T := Real.exp_pos B
  have hlogT : Real.log T = B := Real.log_exp B
  rw [hlogT] at hP
  have hB0 : 0 < B := by linarith
  have h6 := Real.pow_div_factorial_le_exp B hB0.le 6
  rw [← hT] at h6
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at h6
  have hB4 : B^4 + 1 ≤ T := by
    have h1 : B^6 = B^4 * B^2 := by ring
    have h2 : 1600 ≤ B^2 := by nlinarith
    have h3 : 1 ≤ B^4 := one_le_pow₀ (by linarith)
    have h4 : 2 * B^4 ≤ B^6/720 := by
      rw [le_div_iff₀ (by norm_num), h1]; nlinarith
    linarith
  set x := T * B^4 with hx
  have hx0 : 0 < x := by positivity
  have hxT : x + 1 ≤ T^2 := by
    have : T * B^4 + 1 ≤ T * B^4 + T := by
      have : (1:ℝ) ≤ T := by linarith [pow_nonneg hB0.le 4]
      linarith
    nlinarith
  have hlogx : Real.log (x+1) ≤ 2 * B := by
    have := Real.log_le_log (by positivity) hxT
    rw [Real.log_pow, hlogT] at this
    push_cast at this; linarith
  have hlogx0 : 0 < Real.log (x+1) := Real.log_pos (by linarith)
  have hI2 : x^2 / (20000 * B) ≤ Iv := by
    refine le_trans ?_ hI
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (1/(16 * Real.log (x+1))) * (x^2/25^2) * (20000 * B) =
        x^2 * (20000 * B) / (16 * 625 * Real.log (x+1)) := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    have hx2 : 0 ≤ x^2 := sq_nonneg x
    nlinarith
  have hIx : T * B^3 / 20000 ≤ Iv / x := by
    rw [le_div_iff₀ hx0]
    have : T * B^3 / 20000 * x = x^2 / (20000 * B) := by rw [hx]; field_simp
    rw [this]; exact hI2
  have hT23 : T^(2/3:ℝ) ≤ T := by
    have h1 : (1:ℝ) ≤ T := by linarith [pow_nonneg hB0.le 4]
    calc T^(2/3:ℝ) ≤ T^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = T := Real.rpow_one T
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hab := (abs_le.mp hbd).1
  have hPv := (abs_le.mp hP).2
  have h2pP : 2*Real.pi*Pv ≤ 7 * (CP * T * B^2) := by
    have : 0 ≤ CP * T * B^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hPv (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  have hmain : T * B^3 / 20000 ≤ T + 7 * (CP * T * B^2) := by linarith
  have hmain2 : B^3 ≤ 20000 * (1 + 7 * CP * B^2) := by
    have : T * B^3 ≤ T * (20000 * (1 + 7 * CP * B^2)) := by nlinarith
    exact le_of_mul_le_mul_left this hT0
  have hB1 : 1 ≤ B^2 := by nlinarith
  have hmain3 : B^3 ≤ 20000 * (1 + 7 * CP) * B^2 := by nlinarith
  have : B ≤ 20000 * (1 + 7 * CP) := by
    have hB2 : 0 < B^2 := by positivity
    have : B * B^2 ≤ (20000 * (1 + 7 * CP)) * B^2 := by nlinarith
    exact le_of_mul_le_mul_right this hB2
  linarith

end QB113

theorem Conjectures.Cuts.Refute317043dc71c776e5e5675a81 : ¬ (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

let P : Finset ℝ → ℝ → ℝ := fun Γ x => ∑ y ∈ Γ, ∑ z ∈ Γ,
 (m y:ℝ)*m z * (4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)
let e := fun u : ℝ => Complex.exp (Complex.I*u)
let a := fun (x : ℝ) (n : ℕ) =>
 ArithmeticFunction.vonMangoldt n * min (Real.sqrt (n/x)) ((x/n)*Real.sqrt (x/n))

∀ A : ℝ, 0 < A → ∃ U : ℝ, 3 ≤ U ∧ ∀ T : ℝ, U ≤ T →
 ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧
 ∀ x : ℝ, T ≤ x → x ≤ T*(Real.log T)^A →
 let d := fun (t : ℝ) (n : ℕ) => (a x n:ℂ)*e (-t*Real.log n)
 let V := fun t : ℝ => ‖∑' n, d t n‖^2
 (∀ t : ℝ, Summable (d t)) ∧ IntegrableOn V (Set.Icc 0 T) ∧
 |2*Real.pi*P Γ x - (∫ t in Set.Icc (0:ℝ) T, V t)/x| ≤ T^(2/3:ℝ)) := by
  intro h
  obtain ⟨CP, hCP, hPb⟩ := QB113.P_bound
  obtain ⟨U, hU3, hU⟩ := h riemannHypothesis 4 (by norm_num)
  have hK := QB113.KK_nonneg
  set B : ℝ := max (max 40 (20000*(1+7*CP)+1)) (max |U| (max (10^9) (3200*QB113.KK))) with hB
  have hB40 : 40 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBC : 20000*(1+7*CP)+1 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hBU : |U| ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB9 : 10^9 ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hBK : 3200*QB113.KK ≤ B :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hTB : B + 1 ≤ Real.exp B := Real.add_one_le_exp B
  have hlogT : Real.log (Real.exp B) = B := Real.log_exp B
  have hUT : U ≤ Real.exp B := by have := le_abs_self U; linarith
  obtain ⟨Γ, hfull, hx⟩ := hU (Real.exp B) hUT
  have hpow : Real.log (Real.exp B) ^ (4:ℝ) = B^4 := by
    rw [hlogT, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hB4 : 1 ≤ B^4 := one_le_pow₀ (by linarith)
  have hT0 : 0 < Real.exp B := Real.exp_pos B
  have hTx : Real.exp B ≤ Real.exp B * Real.log (Real.exp B) ^ (4:ℝ) := by
    rw [hpow]; nlinarith
  obtain ⟨hsum, hint, hbd⟩ := hx (Real.exp B * Real.log (Real.exp B) ^ (4:ℝ)) hTx le_rfl
  rw [hpow] at hsum hint hbd
  have hx9 : 10^9 ≤ Real.exp B * B^4 := by nlinarith
  have hxK : 3200 * QB113.KK ≤ Real.exp B * B^4 := by nlinarith
  have hIL := QB113.int_lower hx9 hxK (by linarith : 1 ≤ Real.exp B) hsum hint
  have hΓ : ∀ y ∈ Γ, 0 < QB113.mz y ∧ 0 < y ∧ y ≤ Real.exp B := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hfull y).mp hy
    exact ⟨h3, h1, h2⟩
  have hP := hPb (Real.exp B) (by linarith) Γ hΓ (Real.exp B * B^4)
  exact QB113.final hB40 hCP hBC hP hIL hbd

