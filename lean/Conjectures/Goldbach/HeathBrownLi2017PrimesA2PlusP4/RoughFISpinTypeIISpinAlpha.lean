import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISpinSingle

/-!
# TypeIIAlphaSpec Power-Saving Spin Bound in APs and Sectors (Pod 4)

Proves `typeIIAlphaSpec_spin_congr_sector_bound` for ANY `TypeIIAlphaSpec X M α`
(both Case P and Case C).
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Real (pi sqrt exp)
open GaussianChen (gnorm gSquarefree gDivisors gMu gTau gLambda gPrimaryBall primary)

private lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ z.norm :=
  GaussianChen.gnorm_nonneg_int z

private lemma nat_log2_succ_le_alpha {D : ℕ} (hD : 1 ≤ D) :
    ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2 * Real.log (D : ℝ) + 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 D) ≤ (D : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : D ≠ 0)
  have hlog : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log (D : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1; exact h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnl_nn : (0 : ℝ) ≤ (Nat.log 2 D : ℝ) := Nat.cast_nonneg _
  have h2 : (Nat.log 2 D : ℝ) / 2 ≤ Real.log (D : ℝ) := by nlinarith
  push_cast; linarith

private lemma isPrimitive_of_sqf_norm_spin {w : GaussianInt} (hsqf : Squarefree w.norm.natAbs) :
    IsPrimitive w := by
  unfold IsPrimitive
  by_contra hne
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hq_re : (q : ℤ) ∣ w.re := (Int.ofNat_dvd.mpr hq_dvd).trans (Int.gcd_dvd_left w.re w.im)
  have hq_im : (q : ℤ) ∣ w.im := (Int.ofNat_dvd.mpr hq_dvd).trans (Int.gcd_dvd_right w.re w.im)
  rcases hq_re with ⟨a, ha⟩
  rcases hq_im with ⟨b, hb⟩
  have hq2_int : ((q * q : ℕ) : ℤ) ∣ w.norm := by
    refine ⟨a ^ 2 + b ^ 2, ?_⟩
    rw [gnorm_eq, ha, hb]; push_cast; ring
  have hq2_nat : q * q ∣ w.norm.natAbs :=
    Int.ofNat_dvd.mp (by rwa [Int.natAbs_of_nonneg (gnorm_nonneg w)])
  exact hq_pr.ne_one (Nat.isUnit_iff.mp (hsqf q hq2_nat))

private lemma rpow_mul_rpow_le_spin {Y : ℝ} (hY1 : 1 ≤ Y) {a b c : ℝ} (habc : a + b ≤ c) :
    Y ^ a * Y ^ b ≤ Y ^ c := by
  have hYpos : 0 < Y := by linarith
  rw [← Real.rpow_add hYpos]
  exact Real.rpow_le_rpow_of_exponent_le hY1 habc

private lemma ceil_div_le_nat_iff {A p v : ℕ} (hp : 1 ≤ p) :
    (A + p - 1) / p ≤ v ↔ A ≤ p * v := by
  constructor
  · intro h
    have h1 : A + p - 1 < ((A + p - 1) / p + 1) * p := by
      have := Nat.lt_div_mul_add (a := A + p - 1) (b := p) (by omega)
      nlinarith
    have h2 : (A + p - 1) / p * p ≤ v * p := Nat.mul_le_mul_right p h
    have h3 : ((A + p - 1) / p + 1) * p = (A + p - 1) / p * p + p := by ring
    have h4 : A + p - 1 < v * p + p := by omega
    have h5 : p * v = v * p := mul_comm p v
    omega
  · intro h
    refine (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr ?_
    have h5 : v * p = p * v := mul_comm v p
    omega

private lemma log_pow_le_rpow_eventually (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 1000 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (Real.log (2 * (M : ℝ)) + 2) ^ k ≤ (M : ℝ) ^ δ := by
  have hlim : Filter.Tendsto (fun x : ℝ => (Real.log (2 * x) + 2) ^ k / x ^ δ) Filter.atTop (nhds 0) := by
    have hpos_k : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hδk : 0 < δ / ((k + 1 : ℕ) : ℝ) := div_pos hδ hpos_k
    have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x) / x ^ (δ / ((k + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hδk).tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun x : ℝ => (Real.log (2 * x) + 2) / x ^ (δ / ((k + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have hlog2 : Filter.Tendsto (fun x : ℝ => (Real.log 2 + 2) / x ^ (δ / ((k + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδk)
      have hsum := h1.add hlog2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.log_mul (by norm_num) hx.ne']
      ring
    have hpow := h2.pow k
    rw [zero_pow_eq] at hpow
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (Real.log (2 * x) + 2) ^ k / x ^ δ ∧
        (Real.log (2 * x) + 2) ^ k / x ^ δ ≤
          ((Real.log (2 * x) + 2) / x ^ (δ / ((k + 1 : ℕ) : ℝ))) ^ k := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log (2 * x) + 2 := by
        have : 1 ≤ 2 * x := by linarith
        linarith [Real.log_nonneg this]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]
      refine div_le_div_of_nonneg_left (pow_nonneg hlog_nn k) (Real.rpow_pos_of_pos hxpos _) ?_
      refine Real.rpow_le_rpow_of_exponent_le hx ?_
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : (δ / ((k + 1 : ℕ) : ℝ)) * (k : ℝ) = δ * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring
      rw [this]
      exact mul_le_of_le_one_right hδ.le ((div_le_one hpos_k).mpr hk_le)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero]
      exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)
    · simp only [hk_pos.ne', ↓reduceIte] at hpow
      exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hpow
  have hev := (hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1000 (Nat.ceil R + 1), le_max_left _ _, fun M hM => ?_⟩
  have hMR : R ≤ (M : ℝ) := by
    have h1 : Nat.ceil R + 1 ≤ M := (le_max_right _ _).trans hM
    have h2 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h3 : (Nat.ceil R : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil R ≤ M)
    linarith
  have hlt := hR (M : ℝ) hMR
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdiv : (Real.log (2 * (M : ℝ)) + 2) ^ k / (M : ℝ) ^ δ ≤ 1 := hlt.le
  exact (div_le_one (Real.rpow_pos_of_pos hMpos δ)).mp hdiv

private lemma eventually_rpow_ge (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 1000 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → C ≤ (M : ℝ) ^ δ := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hδ).eventually (Filter.eventually_ge_atTop C))
  refine ⟨max 1000 (Nat.ceil R + 1), le_max_left _ _, fun M hM => ?_⟩
  have hMR : R ≤ (M : ℝ) := by
    have h1 : Nat.ceil R + 1 ≤ M := (le_max_right _ _).trans hM
    have h2 : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
    have h3 : (Nat.ceil R : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil R ≤ M)
    linarith
  exact hR (M : ℝ) hMR

private lemma floor_rpow_bounds_spin {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (Nat.floor x : ℝ) ∧ (Nat.floor x : ℝ) ≤ x := by
  have h1 : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
  exact ⟨by linarith, Nat.floor_le (by linarith)⟩

private lemma caseP_spin_congr_sector_bound :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ 10000 ≤ M₀ ∧
      ∀ {M M_lo M_hi M_a M_b Q : ℕ} {α : ℕ → ℝ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ},
        M₀ ≤ M → M ≤ M_lo → M_lo ≤ M_hi → M_hi ≤ 2 * M →
        M ≤ M_a → M_a ≤ M_b → M_b ≤ 2 * M → 1 ≤ Q →
        (∀ d : ℕ, α d = if d ∈ (Finset.Icc M_lo M_hi).filter Nat.Prime then 1 else 0) →
        ‖∑ w ∈ (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b),
            (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w‖ ≤
          C * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by
  obtain ⟨C₀, hC₀, hsingle⟩ := single_base_prime_spin_bound
  obtain ⟨M_log, _, hM_log⟩ := log_pow_le_rpow_eventually 4 (show (0 : ℝ) < 1 / 10000 by norm_num)
  obtain ⟨M_c, _, hM_c⟩ := eventually_rpow_ge 100 (show (0 : ℝ) < 1 / 200 by norm_num)
  refine ⟨100 * C₀, max (max M_log M_c) 10000, by positivity, by omega,
    fun {M M_lo M_hi M_a M_b Q α a₀ b₀ θ₁ θ₂} hM hMlo hlo_hi hhi hMa hab hb hQ hα => ?_⟩
  have hM_log' : M_log ≤ M := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hM
  have hM_c' : M_c ≤ M := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hM
  have hM10000 : 10000 ≤ M := (le_max_right _ _).trans hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  set L' := max M_lo M_a
  set R' := min M_hi M_b
  by_cases hLR : L' ≤ R'
  · have hrew :
        (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b),
            (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w) =
        ∑ p ∈ (Finset.Icc L' R').filter (fun p => p.Prime ∧ Odd p),
          ∑ π ∈ primPrimary p, gSpinCS Q a₀ b₀ θ₁ θ₂ (1 * π) := by
      have hdisj : ((Finset.Icc L' R').filter (fun p => p.Prime ∧ Odd p) : Set ℕ).PairwiseDisjoint primPrimary := by
        intro p₁ _ p₂ _ hne
        change Disjoint (primPrimary p₁) (primPrimary p₂)
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        have h1 := (mem_primPrimary_iff.mp hw₁).2.2
        have h2 := (mem_primPrimary_iff.mp hw₂).2.2
        exact hne (by exact_mod_cast h1.symm.trans h2)
      rw [← Finset.sum_biUnion hdisj]
      have hlhs :
          (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b),
              (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w) =
          ∑ w ∈ ((primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b)).filter
              (fun w => w.norm.natAbs ∈ (Finset.Icc M_lo M_hi).filter Nat.Prime),
            gSpinCS Q a₀ b₀ θ₁ θ₂ w := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hα]; split_ifs <;> simp
      rw [hlhs]
      symm
      refine Finset.sum_bij (fun w _ => w) ?_ ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨p, hp, hw_p⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_Icc, hp_pr, _⟩
        rcases Finset.mem_Icc.mp hp_Icc with ⟨hpL, hpR⟩
        rcases mem_primPrimary_iff.mp hw_p with ⟨hw_prim, hw_pr, hw_n⟩
        have hwn : w.norm.natAbs = p := by
          have := congrArg Int.natAbs hw_n; simpa using this
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_primaryPrimitiveSet_iff.mpr
          ⟨by omega, by omega, hw_prim, hw_pr⟩, by omega, by omega⟩, ?_⟩
        rw [hwn]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) hpL,
          le_trans hpR (min_le_left _ _)⟩, hp_pr⟩
      · intro _ _ _ _ h; exact h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hw_f, hw_pr_mem⟩
        rcases Finset.mem_filter.mp hw_f with ⟨hw_ps, hwa, hwb⟩
        rcases mem_primaryPrimitiveSet_iff.mp hw_ps with ⟨_, _, hw_prim, hw_pr⟩
        rcases Finset.mem_filter.mp hw_pr_mem with ⟨hw_Icc, hw_np⟩
        rcases Finset.mem_Icc.mp hw_Icc with ⟨hw_lo, hw_hi⟩
        have hw_odd : Odd w.norm.natAbs := by
          have ho := odd_norm_of_isPrimary hw_prim
          have hc : (w.norm.natAbs : ℤ) = w.norm := Int.natAbs_of_nonneg (gnorm_nonneg w)
          rcases ho with ⟨k, hk⟩; exact ⟨w.norm.natAbs / 2, by omega⟩
        refine ⟨w, Finset.mem_biUnion.mpr ⟨w.norm.natAbs, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨max_le hw_lo hwa, le_min hw_hi hwb⟩, hw_np, hw_odd⟩,
          mem_primPrimary_iff.mpr ⟨hw_prim, hw_pr, (Int.natAbs_of_nonneg (gnorm_nonneg w)).symm⟩⟩, rfl⟩
      · intro w _
        rw [one_mul]
    rw [hrew]
    set U_V := Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 10))
    set K₂ := Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 200))
    have hM200_ge : (100 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 200) := hM_c M hM_c'
    have hM10_ge : (100 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 10) :=
      hM200_ge.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
    have hUV_bd := floor_rpow_bounds_spin (by linarith : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 10))
    have hK2_bd := floor_rpow_bounds_spin (by linarith : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 200))
    have hUV2 : 2 ≤ U_V := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (U_V : ℝ))
    have hK2_1 : 1 ≤ K₂ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K₂ : ℝ))
    have hUV_lt_M : U_V < M := by
      have h1 : (U_V : ℝ) < (M : ℝ) := by
        have hlt : (M : ℝ) ^ ((1 : ℝ) / 10) < (M : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < M)) (by norm_num)
        rw [Real.rpow_one] at hlt
        exact hUV_bd.2.trans_lt hlt
      exact_mod_cast h1
    have hUV_lt_L' : U_V < L' := hUV_lt_M.trans_le (le_trans hMlo (le_max_left _ _))
    have hUV_sq_le : U_V * U_V ≤ 2 * M := by
      have h1 : ((U_V * U_V : ℕ) : ℝ) ≤ (2 * M : ℝ) := by
        push_cast
        have h2 : (U_V : ℝ) * (U_V : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 10) * (M : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul hUV_bd.2 hUV_bd.2 (by positivity) (by positivity)
        have h3 : (M : ℝ) ^ ((1 : ℝ) / 10) * (M : ℝ) ^ ((1 : ℝ) / 10) ≤ (M : ℝ) ^ (1 : ℝ) :=
          rpow_mul_rpow_le_spin hM1 (by norm_num)
        rw [Real.rpow_one] at h3
        linarith
      exact_mod_cast h1
    have h1prim : IsPrimary (1 : GaussianInt) := isPrimary_one
    have h1pr : IsPrimitive (1 : GaussianInt) := by unfold IsPrimitive; simp
    have h1norm : (1 : GaussianInt).norm.toNat = 1 := by simp [Zsqrtd.norm_one]
    have hR'_le : (1 : GaussianInt).norm.toNat * R' ≤ 2 * M := by
      rw [h1norm, one_mul]; exact (min_le_left _ _).trans hhi
    have hbd := hsingle (D₁ := 2 * M) (Q := Q) (U_V := U_V) (K₂ := K₂) (L' := L') (R' := R')
      (z₀ := 1) (a₀ := a₀) (b₀ := b₀) (θ₁ := θ₁) (θ₂ := θ₂)
      h1prim h1pr (by omega) hQ hUV2 hK2_1 hUV_lt_L' hLR hUV_sq_le hR'_le
    have hlog_bd : (Real.log ((2 * M : ℕ) : ℝ) + 2) ^ 4 ≤ (M : ℝ) ^ ((1 : ℝ) / 10000) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hM_log M hM_log'
    have h2M_rpow : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ((2 * M : ℕ) : ℝ) ^ a ≤ 2 * (M : ℝ) ^ a := by
      intro a ha0 ha1
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hMpos.le]
      have h2a : (2 : ℝ) ^ a ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha1
      exact mul_le_mul_of_nonneg_right h2a (by positivity)
    have ht1 : sqrt ((2 * M : ℕ) : ℝ) ≤ 2 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      rw [Real.sqrt_eq_rpow]
      calc ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) :=
            h2M_rpow _ (by norm_num) (by norm_num)
        _ ≤ 2 * (M : ℝ) ^ ((1 : ℝ) + (-(3 : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)) (by norm_num)
        _ = 2 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
            rw [Real.rpow_add hMpos, Real.rpow_one]; ring
    have ht2 : (U_V : ℝ) ^ 2 * ((2 * M : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤
        2 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      have hU2 : (U_V : ℝ) ^ 2 ≤ (M : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [sq]
        exact (mul_le_mul hUV_bd.2 hUV_bd.2 (by positivity) (by positivity)).trans
          (rpow_mul_rpow_le_spin hM1 (by norm_num))
      calc _ ≤ (M : ℝ) ^ ((1 : ℝ) / 5) * (2 * (M : ℝ) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul hU2 (h2M_rpow _ (by norm_num) (by norm_num)) (by positivity) (by positivity)
        _ = 2 * ((M : ℝ) ^ ((1 : ℝ) / 5) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by ring
        _ ≤ 2 * (M : ℝ) ^ ((1 : ℝ) + (-(3 : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_spin hM1 (by norm_num)) (by norm_num)
        _ = 2 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
            rw [Real.rpow_add hMpos, Real.rpow_one]; ring
    have ht3 : (Q : ℝ) * ((1 : GaussianInt).norm : ℝ) * (U_V : ℝ) ^ 4 * ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
        2 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      have h1n : ((1 : GaussianInt).norm : ℝ) = 1 := by simp [Zsqrtd.norm_one]
      rw [h1n, mul_one]
      have hQle : (Q : ℝ) ≤ (Q : ℝ) ^ 4 := le_self_pow₀ hQ1 (by norm_num)
      have hU4 : (U_V : ℝ) ^ 4 ≤ (M : ℝ) ^ ((2 : ℝ) / 5) := by
        have h1 : (U_V : ℝ) ^ 4 ≤ ((M : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hUV_bd.2 4
        have h2 : ((M : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 = (M : ℝ) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; congr 1; norm_num
        linarith
      calc _ ≤ (Q : ℝ) ^ 4 * (M : ℝ) ^ ((2 : ℝ) / 5) * (2 * (M : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul (mul_le_mul hQle hU4 (by positivity) (by positivity))
              (h2M_rpow _ (by norm_num) (by norm_num)) (by positivity) (by positivity)
        _ = 2 * (Q : ℝ) ^ 4 * ((M : ℝ) ^ ((2 : ℝ) / 5) * (M : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ ≤ 2 * (Q : ℝ) ^ 4 * (M : ℝ) ^ ((1 : ℝ) + (-(3 : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_spin hM1 (by norm_num)) (by positivity)
        _ = 2 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
            rw [Real.rpow_add hMpos, Real.rpow_one]; ring
    have ht4 : ((2 * M : ℕ) : ℝ) / (K₂ : ℝ) ≤ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      have h1 : ((2 * M : ℕ) : ℝ) / (K₂ : ℝ) ≤ (2 * (M : ℝ)) / ((M : ℝ) ^ ((1 : ℝ) / 200) / 2) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hK2_bd.1
      have h2 : (2 * (M : ℝ)) / ((M : ℝ) ^ ((1 : ℝ) / 200) / 2) =
          4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 200) := by
        rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring, Real.rpow_neg hMpos.le]
        field_simp [Real.rpow_pos_of_pos hMpos _]; ring
      rw [h2] at h1
      have h3 : (M : ℝ) ^ (-(1 : ℝ) / 200) ≤ (M : ℝ) ^ (-(3 : ℝ) / 10000) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have ht5 : ((2 * M : ℕ) : ℝ) / sqrt (U_V : ℝ) ≤ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      have hsq_lo : (M : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ sqrt (U_V : ℝ) := by
        have h1 : (M : ℝ) ^ ((1 : ℝ) / 20) / sqrt 2 ≤ sqrt (U_V : ℝ) := by
          have := Real.sqrt_le_sqrt hUV_bd.1
          rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos.le] at this
          convert this using 2; norm_num
        have h2 : sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h3 : (M : ℝ) ^ ((1 : ℝ) / 20) / 2 ≤ (M : ℝ) ^ ((1 : ℝ) / 20) / sqrt 2 :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) h2
        exact h3.trans h1
      have h1 : ((2 * M : ℕ) : ℝ) / sqrt (U_V : ℝ) ≤ (2 * (M : ℝ)) / ((M : ℝ) ^ ((1 : ℝ) / 20) / 2) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lo
      have h2 : (2 * (M : ℝ)) / ((M : ℝ) ^ ((1 : ℝ) / 20) / 2) =
          4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 20) := by
        rw [show -(1 : ℝ) / 20 = -((1 : ℝ) / 20) by ring, Real.rpow_neg hMpos.le]
        field_simp [Real.rpow_pos_of_pos hMpos _]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)) (by positivity))
    have ht6 : (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * ((2 * M : ℕ) : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8)) ≤
        4 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      have hK2_sq : (K₂ : ℝ) ^ 2 ≤ (M : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [sq]
        exact (mul_le_mul hK2_bd.2 hK2_bd.2 (by positivity) (by positivity)).trans
          (rpow_mul_rpow_le_spin hM1 (by norm_num))
      have hUV_neg : (U_V : ℝ) ^ (-(1 : ℝ) / 8) ≤ 2 * (M : ℝ) ^ (-(1 : ℝ) / 80) := by
        have h1 : ((M : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ (-(1 : ℝ) / 8) ≥ (U_V : ℝ) ^ (-(1 : ℝ) / 8) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hUV_bd.1 (by norm_num)
        have h2 : ((M : ℝ) ^ ((1 : ℝ) / 10) / 2) ^ (-(1 : ℝ) / 8) =
            (2 : ℝ) ^ ((1 : ℝ) / 8) * (M : ℝ) ^ (-(1 : ℝ) / 80) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hMpos.le,
              show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
          congr 2; norm_num
        have h28 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 8 ≤ 1)
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h28 (by positivity))
      rw [Nat.cast_mul, Nat.cast_ofNat]
      calc _ ≤ (Q : ℝ) ^ 4 * (M : ℝ) ^ ((1 : ℝ) / 100) * (2 * (M : ℝ)) * (2 * (M : ℝ) ^ (-(1 : ℝ) / 80)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2_sq (by positivity)) (by positivity))
              hUV_neg (by positivity) (by positivity)
        _ = 4 * (Q : ℝ) ^ 4 * (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 100) * (M : ℝ) ^ (-(1 : ℝ) / 80)) := by ring
        _ ≤ 4 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) :=
            mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_spin hM1 (by norm_num)) (by positivity)
    have hQ4_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQ1
    have hsum6 :
        sqrt ((2 * M : ℕ) : ℝ) +
        (U_V : ℝ) ^ 2 * ((2 * M : ℕ) : ℝ) ^ ((3 : ℝ) / 4) +
        (Q : ℝ) * ((1 : GaussianInt).norm : ℝ) * (U_V : ℝ) ^ 4 * ((2 * M : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        ((2 * M : ℕ) : ℝ) / (K₂ : ℝ) + ((2 * M : ℕ) : ℝ) / sqrt (U_V : ℝ) +
        (Q : ℝ) ^ 4 * (K₂ : ℝ) ^ 2 * ((2 * M : ℕ) : ℝ) * ((U_V : ℝ) ^ (-(1 : ℝ) / 8)) ≤
        18 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by
      have hnn : 0 ≤ (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by positivity
      have h18 : (12 : ℝ) * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) ≤
          12 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000) := by nlinarith
      linarith
    have hcomb : C₀ * (Real.log ((2 * M : ℕ) : ℝ) + 2) ^ 4 *
        (18 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000)) ≤
        100 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by
      calc _ ≤ C₀ * (M : ℝ) ^ ((1 : ℝ) / 10000) *
              (18 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(3 : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd hC₀.le) (by positivity)
        _ = 18 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 10000) * (M : ℝ) ^ (-(3 : ℝ) / 10000)) := by ring
        _ ≤ 18 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) :=
            mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_spin hM1 (by norm_num)) (by positivity)
        _ ≤ 100 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by
            have : 0 ≤ C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by positivity
            nlinarith
    exact hbd.trans ((mul_le_mul_of_nonneg_left hsum6 (by positivity)).trans hcomb)
  · have hzero : ∀ w ∈ (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b),
        (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w = 0 := by
      intro w hw
      have hbounds := (Finset.mem_filter.mp hw).2
      have hnot : w.norm.natAbs ∉ (Finset.Icc M_lo M_hi).filter Nat.Prime := by
        intro hm
        have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have : L' ≤ R' := le_min (le_trans (max_le hIcc.1 hbounds.1) hIcc.2)
          (le_trans (max_le hIcc.1 hbounds.1) hbounds.2)
        exact hLR this
      rw [hα, ite_eq_right (fun h => absurd h hnot)]; simp
    rw [Finset.sum_eq_zero hzero, norm_zero]
    positivity

set_option maxHeartbeats 800000 in
private lemma caseC_spin_congr_sector_bound :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ 100000 ≤ X₀ ∧
      ∀ {X M M_a M_b P_lo P_hi Q : ℕ} {U_set : Finset ℕ} {α : ℕ → ℝ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ},
        X₀ ≤ X →
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2)) →
        M ≤ M_a → M_a ≤ M_b → M_b ≤ 2 * M → 1 ≤ Q →
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ P_lo → P_lo ≤ P_hi →
        (∀ u ∈ U_set, Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200)) ≤ u ∧ u ≤ 2 * M ∧
          Odd u ∧ Squarefree u ∧ u.primeFactors.card ≤ 99 ∧
          ∀ q ∈ u.primeFactors, P_hi < q) →
        (∀ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∀ u ∈ U_set,
          M ≤ p * u ∧ p * u ≤ 2 * M) →
        (∀ d : ℕ, α d = if ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = d then 1 else 0) →
        ‖∑ w ∈ (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b),
            (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w‖ ≤
          C * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by
  obtain ⟨C₀, hC₀, hbil⟩ := bilinear_gSpin_congr_sector_bound
  obtain ⟨M_log, _, hM_log⟩ := log_pow_le_rpow_eventually 4 (show (0 : ℝ) < 1 / 20000 by norm_num)
  obtain ⟨M_c, _, hM_c⟩ := eventually_rpow_ge 100 (show (0 : ℝ) < 1 / 4000 by norm_num)
  obtain ⟨X_m, _, hX_m⟩ := eventually_rpow_ge (max (max (M_log : ℝ) (M_c : ℝ)) 100000 * 4)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨500 * C₀, max X_m 100000, by positivity, le_max_right _ _,
    fun {X M M_a M_b P_lo P_hi Q U_set α a₀ b₀ θ₁ θ₂}
      hX hMlo_X hMhi_X hMa hab hb hQ hPlo hPlo_hi hU_spec hPU_bounds hα => ?_⟩
  have hX_m' : X_m ≤ X := (le_max_left _ _).trans hX
  have hX100 : 100000 ≤ X := (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX14_ge : max (max (M_log : ℝ) (M_c : ℝ)) 100000 * 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := hX_m X hX_m'
  have hM_ge_halfX14 : (X : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (M : ℝ) := by
    have hfl := floor_rpow_bounds_spin (by linarith [le_max_right (max (M_log : ℝ) (M_c : ℝ)) 100000] :
      (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    exact hfl.1.trans (by exact_mod_cast hMlo_X)
  have hM_le_X12 : (M : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    (by exact_mod_cast hMhi_X : (M : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2)) : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hM_log' : M_log ≤ M := by
    have : (M_log : ℝ) ≤ (M : ℝ) := by
      have h1 : (M_log : ℝ) ≤ max (max (M_log : ℝ) (M_c : ℝ)) 100000 :=
        (le_max_left _ _).trans (le_max_left _ _)
      linarith
    exact_mod_cast this
  have hM_c' : M_c ≤ M := by
    have : (M_c : ℝ) ≤ (M : ℝ) := by
      have h1 : (M_c : ℝ) ≤ max (max (M_log : ℝ) (M_c : ℝ)) 100000 :=
        (le_max_right _ _).trans (le_max_left _ _)
      linarith
    exact_mod_cast this
  have hM10000 : 10000 ≤ M := by
    have : (10000 : ℝ) ≤ (M : ℝ) := by
      have h1 : (100000 : ℝ) ≤ max (max (M_log : ℝ) (M_c : ℝ)) 100000 := le_max_right _ _
      linarith
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hz1_ge_M100 : (M : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (z₁ : ℝ) := by
    have hM100_le : (M : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      calc (M : ℝ) ^ ((1 : ℝ) / 100) ≤ ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 100) :=
            Real.rpow_le_rpow hMpos.le hM_le_X12 (by norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 200) := by rw [← Real.rpow_mul hXpos.le]; congr 1; norm_num
    have hX200_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have h1 : (100 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4000) := hM_c M hM_c'
      have h2 : (M : ℝ) ^ ((1 : ℝ) / 4000) ≤ (M : ℝ) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      linarith
    exact (div_le_div_of_nonneg_right hM100_le (by norm_num)).trans (floor_rpow_bounds_spin hX200_ge2).1
  have hz1_ge50 : 50 ≤ z₁ := by
    have h1 : (100 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4000) := hM_c M hM_c'
    have h2 : (M : ℝ) ^ ((1 : ℝ) / 4000) ≤ (M : ℝ) ^ ((1 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    exact_mod_cast (by linarith : (50 : ℝ) ≤ (z₁ : ℝ))
  set P_set := (Finset.Icc P_lo P_hi).filter Nat.Prime
  set W_filt := (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b)
  set P_G := P_set.biUnion primPrimary
  set U_G := U_set.biUnion primPrimary
  -- Step 1: Unique Gaussian factorization bijection `(π, v) ↦ π * v` between `P_G × U_G` and `W_filt`
  have hbij :
      (∑ w ∈ W_filt, (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w) =
      ∑ π ∈ P_G, ∑ v ∈ U_G,
        if M_a ≤ (π * v).norm.natAbs ∧ (π * v).norm.natAbs ≤ M_b then
          gSpinCS Q a₀ b₀ θ₁ θ₂ (π * v) else 0 := by
    have hlhs :
        (∑ w ∈ W_filt, (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w) =
        ∑ w ∈ W_filt.filter (fun w => ∃ p ∈ P_set, ∃ u ∈ U_set, p * u = w.norm.natAbs),
          gSpinCS Q a₀ b₀ θ₁ θ₂ w := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hα]; split_ifs <;> simp
    rw [hlhs, ← Finset.sum_product']
    rw [← Finset.sum_filter (p := fun pv : GaussianInt × GaussianInt =>
      M_a ≤ (pv.1 * pv.2).norm.natAbs ∧ (pv.1 * pv.2).norm.natAbs ≤ M_b)]
    symm
    refine Finset.sum_bij (fun pv _ => pv.1 * pv.2) ?_ ?_ ?_ ?_
    · rintro ⟨π, v⟩ hpv
      rcases Finset.mem_filter.mp hpv with ⟨hpv_prod, hma, hmb⟩
      rcases Finset.mem_product.mp hpv_prod with ⟨hπ, hv⟩
      rcases Finset.mem_biUnion.mp hπ with ⟨p, hp_mem, hπ_p⟩
      rcases Finset.mem_biUnion.mp hv with ⟨u, hu_mem, hv_u⟩
      rcases mem_primPrimary_iff.mp hπ_p with ⟨hπ_prim, _, hπ_n⟩
      rcases mem_primPrimary_iff.mp hv_u with ⟨hv_prim, _, hv_n⟩
      have hpu_bd := hPU_bounds p hp_mem u hu_mem
      have hnorm_eq : (π * v).norm = ((p * u : ℕ) : ℤ) := by
        rw [Zsqrtd.norm_mul, hπ_n, hv_n]; push_cast; rfl
      have hnorm_na : (π * v).norm.natAbs = p * u := by
        have := congrArg Int.natAbs hnorm_eq
        simpa only [Int.natAbs_natCast] using this
      have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
      have hp_le_Phi : p ≤ P_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
      have hu_s := hU_spec u hu_mem
      have hcop : Nat.Coprime p u := by
        refine hp_pr.coprime_iff_not_dvd.mpr (fun hd => ?_)
        have hmem_pf : p ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩
        have := hu_s.2.2.2.2.2 p hmem_pf; omega
      have hsqf_pu : Squarefree (p * u) :=
        (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, hu_s.2.2.2.1⟩
      have hprim_pv : IsPrimitive (π * v) := isPrimitive_of_sqf_norm_spin (by rwa [hnorm_na])
      have hM_le_n : (M : ℤ) ≤ (π * v).norm := by rw [hnorm_eq]; exact_mod_cast hpu_bd.1
      have hn_le_2M : (π * v).norm ≤ (2 * M : ℤ) := by rw [hnorm_eq]; exact_mod_cast hpu_bd.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_primaryPrimitiveSet_iff.mpr
        ⟨hM_le_n, hn_le_2M, isPrimary_mul hπ_prim hv_prim, hprim_pv⟩, hma, hmb⟩,
        ⟨p, hp_mem, u, hu_mem, hnorm_na.symm⟩⟩
    · rintro ⟨π₁, v₁⟩ hpv₁ ⟨π₂, v₂⟩ hpv₂ heq
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hpv₁).1 with ⟨hπ₁, hv₁⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hpv₂).1 with ⟨hπ₂, hv₂⟩
      rcases Finset.mem_biUnion.mp hπ₁ with ⟨p₁, hp₁, hπ₁p⟩
      rcases Finset.mem_biUnion.mp hv₁ with ⟨u₁, hu₁, hv₁u⟩
      rcases Finset.mem_biUnion.mp hπ₂ with ⟨p₂, hp₂, hπ₂p⟩
      rcases Finset.mem_biUnion.mp hv₂ with ⟨u₂, hu₂, hv₂u⟩
      rcases mem_primPrimary_iff.mp hπ₁p with ⟨hπ₁_prim, _, hπ₁_n⟩
      rcases mem_primPrimary_iff.mp hv₁u with ⟨hv₁_prim, _, hv₁_n⟩
      rcases mem_primPrimary_iff.mp hπ₂p with ⟨hπ₂_prim, _, hπ₂_n⟩
      rcases mem_primPrimary_iff.mp hv₂u with ⟨hv₂_prim, _, hv₂_n⟩
      have hnorm_eq : p₁ * u₁ = p₂ * u₂ := by
        have h := congrArg Zsqrtd.norm heq
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hπ₁_n, hv₁_n, hπ₂_n, hv₂_n] at h
        exact_mod_cast h
      have hp₁_pr : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁).2
      have hp₂_pr : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂).2
      have hp₁_le : p₁ ≤ P_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
      have hu₂_s := hU_spec u₂ hu₂
      have hp₁_not_u₂ : ¬ p₁ ∣ u₂ := fun hd => by
        have := hu₂_s.2.2.2.2.2 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_pr, hd, by omega⟩); omega
      have hp₁_eq_p₂ : p₁ = p₂ := by
        have hd : p₁ ∣ p₂ * u₂ := ⟨u₁, hnorm_eq.symm⟩
        rcases hp₁_pr.dvd_mul.mp hd with h12 | h1u
        · exact (Nat.prime_dvd_prime_iff_eq hp₁_pr hp₂_pr).mp h12
        · exact absurd h1u hp₁_not_u₂
      have hcop : Nat.Coprime p₁ u₁ := hp₁_pr.coprime_iff_not_dvd.mpr fun hd => by
        have hu₁_s := hU_spec u₁ hu₁
        have := hu₁_s.2.2.2.2.2 p₁ (Nat.mem_primeFactors.mpr ⟨hp₁_pr, hd, by omega⟩); omega
      have hsqf : Squarefree (π₁ * v₁).norm.natAbs := by
        have hn : (π₁ * v₁).norm.natAbs = p₁ * u₁ := by
          have h : (π₁ * v₁).norm = ((p₁ * u₁ : ℕ) : ℤ) := by rw [Zsqrtd.norm_mul, hπ₁_n, hv₁_n]; push_cast; rfl
          have := congrArg Int.natAbs h; simpa only [Int.natAbs_natCast] using this
        rw [hn]; exact (Nat.squarefree_mul hcop).mpr ⟨hp₁_pr.squarefree, (hU_spec u₁ hu₁).2.2.2.1⟩
      have hprim_pv : IsPrimitive (π₁ * v₁) := isPrimitive_of_sqf_norm_spin hsqf
      have hodd_pv : Odd (π₁ * v₁).norm := odd_norm_of_isPrimary (isPrimary_mul hπ₁_prim hv₁_prim)
      have hdvd_n : p₁ ∣ (π₁ * v₁).norm.natAbs := by
        refine ⟨u₁, ?_⟩
        have h : (π₁ * v₁).norm = ((p₁ * u₁ : ℕ) : ℤ) := by rw [Zsqrtd.norm_mul, hπ₁_n, hv₁_n]; push_cast; rfl
        have := congrArg Int.natAbs h; simpa only [Int.natAbs_natCast] using this
      obtain ⟨w₀, _, huniq⟩ := exists_unique_primary_dvd_of_dvd_norm hprim_pv hodd_pv hdvd_n
      have hπ₁_eq : π₁ = w₀ := huniq π₁ ⟨hπ₁_prim, dvd_mul_right π₁ v₁, hπ₁_n⟩
      have hπ₂_eq : π₂ = w₀ := huniq π₂ ⟨hπ₂_prim, ⟨v₂, heq⟩, by rw [hπ₂_n, ← hp₁_eq_p₂]⟩
      have hπ_eq : π₁ = π₂ := hπ₁_eq.trans hπ₂_eq.symm
      have hπ_ne : π₁ ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hπ₁_prim)
      have hv_eq : v₁ = v₂ := mul_left_cancel₀ hπ_ne (by rwa [← hπ_eq] at heq)
      exact Prod.ext hπ_eq hv_eq
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_f, ⟨p, hp_mem, u, hu_mem, hpu_eq⟩⟩
      rcases Finset.mem_filter.mp hw_f with ⟨hw_ps, hma, hmb⟩
      rcases mem_primaryPrimitiveSet_iff.mp hw_ps with ⟨_, _, hw_prim, hw_pr⟩
      have hw_odd : Odd w.norm := odd_norm_of_isPrimary hw_prim
      obtain ⟨π, ⟨hπ_prim, hπ_dvd, hπ_n⟩, _⟩ :=
        exists_unique_primary_dvd_of_dvd_norm hw_pr hw_odd ⟨u, hpu_eq.symm⟩
      rcases hπ_dvd with ⟨v, hv_eq⟩
      have hv_prim : IsPrimary v := isPrimary_of_mul_right hπ_prim (by rwa [← hv_eq])
      have hv_n : v.norm = (u : ℤ) := by
        have h1 : (p : ℤ) * v.norm = (p : ℤ) * (u : ℤ) := by
          calc (p : ℤ) * v.norm = π.norm * v.norm := by rw [hπ_n]
            _ = w.norm := by rw [← Zsqrtd.norm_mul, ← hv_eq]
            _ = (w.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg (gnorm_nonneg w)).symm
            _ = ((p * u : ℕ) : ℤ) := by rw [hpu_eq]
            _ = (p : ℤ) * (u : ℤ) := by push_cast; rfl
        have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.ne_zero
        exact mul_left_cancel₀ hp_ne h1
      have hπ_pr : IsPrimitive π := isPrimitive_of_sqf_norm_spin (by
        have hna : π.norm.natAbs = p := by have := congrArg Int.natAbs hπ_n; simpa using this
        rw [hna]; exact (Finset.mem_filter.mp hp_mem).2.squarefree)
      have hv_pr : IsPrimitive v := isPrimitive_of_sqf_norm_spin (by
        have hna : v.norm.natAbs = u := by have := congrArg Int.natAbs hv_n; simpa using this
        rw [hna]; exact (hU_spec u hu_mem).2.2.2.1)
      refine ⟨(π, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hp_mem, mem_primPrimary_iff.mpr ⟨hπ_prim, hπ_pr, hπ_n⟩⟩,
         Finset.mem_biUnion.mpr ⟨u, hu_mem, mem_primPrimary_iff.mpr ⟨hv_prim, hv_pr, hv_n⟩⟩⟩,
        by rwa [← hv_eq], by rwa [← hv_eq]⟩, hv_eq.symm⟩
    · rintro ⟨π, v⟩ _
      rfl
  rw [hbij]
  -- Step 2: Dyadic decomposition of `p ∈ P_set` into `J = Nat.log 2 (2 * M) + 1` blocks
  set J := Nat.log 2 (2 * M) + 1
  let P_blk (j : ℕ) : Finset ℕ := P_set.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))
  by_cases hU_emp : U_set = ∅
  · have hUG_emp : U_G = ∅ := by simp [U_G, hU_emp]
    simp only [hUG_emp, Finset.sum_empty, Finset.sum_const_zero, norm_zero]
    positivity
  · have hU_ne : U_set.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_emp
    have hP_disj : (Finset.range J : Set ℕ).PairwiseDisjoint (fun j => (P_blk j).biUnion primPrimary) := by
      intro j₁ _ j₂ _ hne
      change Disjoint ((P_blk j₁).biUnion primPrimary) ((P_blk j₂).biUnion primPrimary)
      rw [Finset.disjoint_left]
      intro π h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨p₁, hp₁, hπ₁⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨p₂, hp₂, hπ₂⟩
      have hp_eq : p₁ = p₂ := by
        exact_mod_cast (mem_primPrimary_iff.mp hπ₁).2.2.symm.trans (mem_primPrimary_iff.mp hπ₂).2.2
      subst hp_eq
      have hb₁ := (Finset.mem_filter.mp hp₁).2
      have hb₂ := (Finset.mem_filter.mp hp₂).2
      have hlt : j₁ < j₂ ∨ j₂ < j₁ := lt_or_gt_of_ne hne
      rcases hlt with h | h
      · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) h
        omega
      · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) h
        omega
    have hPG_eq : P_G = (Finset.range J).biUnion (fun j => (P_blk j).biUnion primPrimary) := by
      ext π
      simp only [P_G, Finset.mem_biUnion, Finset.mem_range, P_blk, Finset.mem_filter]
      constructor
      · rintro ⟨p, hp, hπp⟩
        rcases hU_ne with ⟨u₀, hu₀⟩
        have hp_le : p ≤ 2 * M := by
          have h1 := (hPU_bounds p hp u₀ hu₀).2
          have hu1 : 1 ≤ u₀ := by have := (hU_spec u₀ hu₀).1; omega
          nlinarith
        have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
        exact ⟨Nat.log 2 p, Nat.lt_succ_of_le (Nat.log_mono_right hp_le), p,
          ⟨hp, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) p⟩, hπp⟩
      · rintro ⟨_, _, p, ⟨hp, _, _⟩, hπp⟩
        exact ⟨p, hp, hπp⟩
    rw [hPG_eq, Finset.sum_biUnion hP_disj]
    refine (norm_sum_le _ _).trans ?_
    set K_cut := Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 4000))
    have hM4000 : (100 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4000) := hM_c M hM_c'
    have hK_bd := floor_rpow_bounds_spin (by linarith : (2 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4000))
    have hK1 : 1 ≤ K_cut := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (K_cut : ℝ))
    have hblk_bd : ∀ j ∈ Finset.range J,
        ‖∑ π ∈ (P_blk j).biUnion primPrimary, ∑ v ∈ U_G,
          if M_a ≤ (π * v).norm.natAbs ∧ (π * v).norm.natAbs ≤ M_b then
            gSpinCS Q a₀ b₀ θ₁ θ₂ (π * v) else 0‖ ≤
          100 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) * (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by
      intro j _
      by_cases hne : (P_blk j).Nonempty
      · rcases hne with ⟨p₀, hp₀⟩
        have hp₀_set : p₀ ∈ P_set := (Finset.mem_filter.mp hp₀).1
        have hp₀_lo : z₁ ≤ p₀ := le_trans hPlo (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀_set).1).1
        have hp₀_blk := (Finset.mem_filter.mp hp₀).2
        set M_j := 2 ^ (j + 1)
        set N_j := 2 * M / 2 ^ j
        have hMj_ge_z1 : z₁ ≤ M_j := by omega
        have hMj2 : 2 ≤ M_j := by omega
        have hNj_ge_z1 : z₁ ≤ N_j := by
          rcases hU_ne with ⟨u₀, hu₀⟩
          have h1 := (hPU_bounds p₀ hp₀_set u₀ hu₀).2
          have hu_z1 : z₁ ≤ u₀ := (hU_spec u₀ hu₀).1
          have h2 : 2 ^ j * u₀ ≤ 2 * M := by nlinarith
          exact hu_z1.trans ((Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith))
        have hNj2 : 2 ≤ N_j := by omega
        have hMjNj_le : (M_j : ℝ) * (N_j : ℝ) ≤ 4 * (M : ℝ) := by
          have h1 : 2 ^ j * N_j ≤ 2 * M := Nat.mul_div_le (2 * M) (2 ^ j)
          have h2 : M_j * N_j = 2 * (2 ^ j * N_j) := by dsimp only [M_j]; ring
          have h3 : M_j * N_j ≤ 4 * M := by omega
          exact_mod_cast h3
        have hmin_ge : (M : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ ((min M_j N_j : ℕ) : ℝ) := by
          have hle : z₁ ≤ min M_j N_j := le_min hMj_ge_z1 hNj_ge_z1
          exact hz1_ge_M100.trans (by exact_mod_cast hle)
        -- Rewrite inner sum to match `bilinear_gSpin_congr_sector_bound`
        set U_j := (P_blk j).biUnion primPrimary
        set V_j := U_G
        have hUj_spec : ∀ π ∈ U_j, IsPrimary π ∧ IsPrimitive π ∧ π.norm ≤ (M_j : ℤ) := by
          intro π hπ
          rcases Finset.mem_biUnion.mp hπ with ⟨p, hp, hπp⟩
          rcases mem_primPrimary_iff.mp hπp with ⟨h1, h2, h3⟩
          have hp_lt := (Finset.mem_filter.mp hp).2.2
          exact ⟨h1, h2, by omega⟩
        have hVj_spec : ∀ v ∈ V_j, IsPrimary v ∧ IsPrimitive v ∧ v.norm ≤ (N_j : ℤ) := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvu⟩
          rcases mem_primPrimary_iff.mp hvu with ⟨h1, h2, h3⟩
          have hprod_le := (hPU_bounds p₀ hp₀_set u hu).2
          have hu_le : u ≤ N_j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
          exact ⟨h1, h2, by omega⟩
        let L_fn (π : GaussianInt) : ℕ := (M_a + π.norm.natAbs - 1) / π.norm.natAbs
        let R_fn (π : GaussianInt) : ℕ := M_b / π.norm.natAbs
        have hsum_eq :
            (∑ π ∈ U_j, ∑ v ∈ V_j,
              if M_a ≤ (π * v).norm.natAbs ∧ (π * v).norm.natAbs ≤ M_b then
                gSpinCS Q a₀ b₀ θ₁ θ₂ (π * v) else 0) =
            ∑ π ∈ U_j, ∑ v ∈ V_j,
              if (L_fn π : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn π : ℤ) ∧
                 (Q : ℤ) ∣ ((π * v).re - a₀) ∧ (Q : ℤ) ∣ ((π * v).im - b₀) ∧
                 θ₁ ≤ Complex.arg (gToComplex (π * v)) ∧ Complex.arg (gToComplex (π * v)) ≤ θ₂
              then (1 : ℂ) * (1 : ℂ) * (gSpin (π * v) : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun v hv => ?_
          have hπ_n_pos : 1 ≤ π.norm.natAbs := by
            rcases Finset.mem_biUnion.mp hπ with ⟨p, hp, hπp⟩
            have hna : π.norm.natAbs = p := by
              have := congrArg Int.natAbs (mem_primPrimary_iff.mp hπp).2.2; simpa using this
            rw [hna]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le
          have hmul_na : (π * v).norm.natAbs = π.norm.natAbs * v.norm.natAbs := by
            rw [Zsqrtd.norm_mul, Int.natAbs_mul]
          have hv_nn : 0 ≤ v.norm := gnorm_nonneg v
          have hv_cast : (v.norm.natAbs : ℤ) = v.norm := Int.natAbs_of_nonneg hv_nn
          have hiff_rad : (M_a ≤ (π * v).norm.natAbs ∧ (π * v).norm.natAbs ≤ M_b) ↔
              ((L_fn π : ℤ) ≤ v.norm ∧ v.norm ≤ (R_fn π : ℤ)) := by
            dsimp only [L_fn, R_fn]
            rw [hmul_na, ← hv_cast, Int.natAbs_natCast, Nat.cast_le, Nat.cast_le,
              ceil_div_le_nat_iff hπ_n_pos, Nat.le_div_iff_mul_le (by omega), mul_comm v.norm.natAbs]
          unfold gSpinCS
          split_ifs with h1 h2 h3 h4 h5
          · ring
          · exfalso; exact h3 ⟨(hiff_rad.mp h1).1, (hiff_rad.mp h1).2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
          · exfalso; exact h2 ⟨h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2⟩
          · rfl
          · exfalso; exact h1 (hiff_rad.mpr ⟨h5.1, h5.2.1⟩)
          · rfl
        rw [hsum_eq]
        have hcall := hbil (M := M_j) (N := N_j) (Q := Q) (K_rad := K_cut) (K_ang := K_cut)
          (a₀ := a₀) (b₀ := b₀) (θ₁ := θ₁) (θ₂ := θ₂)
          (U := U_j) (V := V_j) (L_fn := L_fn) (R_fn := R_fn) (a := fun _ => 1) (b := fun _ => 1)
          hMj2 hNj2 hQ hK1 hK1 hUj_spec hVj_spec (fun _ _ => by simp) (fun _ _ => by simp)
        -- Bound each of the 3 terms in `hcall`
        have hlogMN : Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2 ≤ 2 * (Real.log (2 * (M : ℝ)) + 2) := by
          have h1 : Real.log ((M_j : ℝ) * (N_j : ℝ)) ≤ Real.log (4 * (M : ℝ)) :=
            Real.log_le_log (by positivity) hMjNj_le
          have h2 : Real.log (4 * (M : ℝ)) = Real.log 2 + Real.log (2 * (M : ℝ)) := by
            rw [show 4 * (M : ℝ) = 2 * (2 * (M : ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
          have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have h4 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
          linarith
        have hterm1 : (M_j : ℝ) * (N_j : ℝ) * ((1 : ℝ) / (K_cut : ℝ) + (1 : ℝ) / (K_cut : ℝ)) ≤
            16 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) := by
          have hinv : (1 : ℝ) / (K_cut : ℝ) ≤ 2 * (M : ℝ) ^ (-(1 : ℝ) / 4000) := by
            have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hK_bd.1
            have h2 : (1 : ℝ) / ((M : ℝ) ^ ((1 : ℝ) / 4000) / 2) = 2 * (M : ℝ) ^ (-(1 : ℝ) / 4000) := by
              rw [show -(1 : ℝ) / 4000 = -((1 : ℝ) / 4000) by ring, Real.rpow_neg hMpos.le]
              field_simp [Real.rpow_pos_of_pos hMpos _]
            linarith
          calc _ ≤ (4 * (M : ℝ)) * (4 * (M : ℝ) ^ (-(1 : ℝ) / 4000)) :=
                mul_le_mul hMjNj_le (by linarith) (by positivity) (by positivity)
            _ = 16 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) := by ring
        have hterm2 : (M_j : ℝ) * sqrt (N_j : ℝ) ≤ 8 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) := by
          have hNj_lo : (M : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (N_j : ℝ) :=
            hmin_ge.trans (by exact_mod_cast min_le_right M_j N_j)
          have hsq_lo : (M : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ sqrt (N_j : ℝ) := by
            have h1 := Real.sqrt_le_sqrt hNj_lo
            rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos.le] at h1
            have h2 : sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have h3 : (M : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ (M : ℝ) ^ ((1 : ℝ) / 200) / sqrt 2 :=
              div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) h2
            calc _ ≤ (M : ℝ) ^ ((1 : ℝ) / 200) / sqrt 2 := h3
              _ = (M : ℝ) ^ ((1 : ℝ) / 100 * ((1 : ℝ) / 2)) / sqrt 2 := by congr 2; norm_num
              _ ≤ sqrt (N_j : ℝ) := h1
          have hrew2 : (M_j : ℝ) * sqrt (N_j : ℝ) = ((M_j : ℝ) * (N_j : ℝ)) / sqrt (N_j : ℝ) := by
            have hpos_sq : 0 < sqrt (N_j : ℝ) := Real.sqrt_pos.mpr (by positivity)
            field_simp [hpos_sq.ne']
            rw [Real.sq_sqrt (by positivity)]
          rw [hrew2]
          have h1 : ((M_j : ℝ) * (N_j : ℝ)) / sqrt (N_j : ℝ) ≤
              (4 * (M : ℝ)) / ((M : ℝ) ^ ((1 : ℝ) / 200) / 2) :=
            div_le_div₀ (by positivity) hMjNj_le (by positivity) hsq_lo
          have h2 : (4 * (M : ℝ)) / ((M : ℝ) ^ ((1 : ℝ) / 200) / 2) =
              8 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 200) := by
            rw [show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring, Real.rpow_neg hMpos.le]
            field_simp [Real.rpow_pos_of_pos hMpos _]; ring
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)) (by positivity))
        have hterm3 : (Q : ℝ) ^ 4 * (K_cut : ℝ) * (K_cut : ℝ) * (M_j : ℝ) * (N_j : ℝ) *
            ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 ≤
            32 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) * (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by
          have hmin_neg : ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤ 2 * (M : ℝ) ^ (-(1 : ℝ) / 800) := by
            have h1 : ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) ≤
                ((M : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ (-(1 : ℝ) / 8) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hmin_ge (by norm_num)
            have h2 : ((M : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ (-(1 : ℝ) / 8) =
                (2 : ℝ) ^ ((1 : ℝ) / 8) * (M : ℝ) ^ (-(1 : ℝ) / 800) := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hMpos.le,
                  show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring,
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
              congr 2; norm_num
            have h28 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 8 ≤ 1)
            rw [h2] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right h28 (by positivity))
          have hK2 : (K_cut : ℝ) * (K_cut : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2000) :=
            (mul_le_mul hK_bd.2 hK_bd.2 (by positivity) (by positivity)).trans
              (rpow_mul_rpow_le_spin hM1 (by norm_num))
          have hlog2_sq : (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 ≤
              4 * (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by
            have hnn1 : 0 ≤ Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2 := by
              have : (1 : ℝ) ≤ (M_j : ℝ) * (N_j : ℝ) := by
                have h1 : (1 : ℝ) ≤ (M_j : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_j)
                have h2 : (1 : ℝ) ≤ (N_j : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_j)
                nlinarith
              linarith [Real.log_nonneg this]
            have := pow_le_pow_left₀ hnn1 hlogMN 2
            linarith [show (2 * (Real.log (2 * (M : ℝ)) + 2)) ^ 2 = 4 * (Real.log (2 * (M : ℝ)) + 2) ^ 2 by ring]
          have h1 : (Q : ℝ) ^ 4 * (K_cut : ℝ) * (K_cut : ℝ) * (M_j : ℝ) * (N_j : ℝ) *
              ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 =
              (Q : ℝ) ^ 4 * ((K_cut : ℝ) * (K_cut : ℝ)) * ((M_j : ℝ) * (N_j : ℝ)) *
              ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 := by ring
          rw [h1]
          calc _ ≤ (Q : ℝ) ^ 4 * (M : ℝ) ^ ((1 : ℝ) / 2000) * (4 * (M : ℝ)) *
                (2 * (M : ℝ) ^ (-(1 : ℝ) / 800)) * (4 * (Real.log (2 * (M : ℝ)) + 2) ^ 2) := by
                refine mul_le_mul ?_ hlog2_sq (by positivity) (by positivity)
                refine mul_le_mul ?_ hmin_neg (by positivity) (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hK2 (by positivity)) hMjNj_le (by positivity) (by positivity)
            _ = 32 * (Q : ℝ) ^ 4 * (M : ℝ) *
                ((M : ℝ) ^ ((1 : ℝ) / 2000) * (M : ℝ) ^ (-(1 : ℝ) / 800)) *
                (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by ring
            _ ≤ 32 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) *
                (Real.log (2 * (M : ℝ)) + 2) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_spin hM1 (by norm_num)) (by positivity))
                  (by positivity)
        have hQ4_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ hQ1
        have hlog_ge1 : (1 : ℝ) ≤ (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by
          have : (1 : ℝ) ≤ Real.log (2 * (M : ℝ)) + 2 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (M : ℝ))]
          exact one_le_pow₀ this
        have hcomb3 :
            (M_j : ℝ) * (N_j : ℝ) * ((1 : ℝ) / (K_cut : ℝ) + (1 : ℝ) / (K_cut : ℝ)) +
            (M_j : ℝ) * sqrt (N_j : ℝ) +
            (Q : ℝ) ^ 4 * (K_cut : ℝ) * (K_cut : ℝ) * (M_j : ℝ) * (N_j : ℝ) *
              ((min M_j N_j : ℕ) : ℝ) ^ (-(1 : ℝ) / 8) * (Real.log ((M_j : ℝ) * (N_j : ℝ)) + 2) ^ 2 ≤
            100 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) * (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by
          have hnn : 0 ≤ (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) := by positivity
          have h24 : 24 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) ≤
              24 * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) * (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by
            have hq_l : (1 : ℝ) ≤ (Q : ℝ) ^ 4 * (Real.log (2 * (M : ℝ)) + 2) ^ 2 := by nlinarith
            nlinarith
          linarith
        exact hcall.trans ((mul_le_mul_of_nonneg_left hcomb3 hC₀.le).trans_eq (by ring))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, Finset.biUnion_empty, Finset.sum_empty, norm_zero]
        positivity
    have hsum_J : (∑ j ∈ Finset.range J,
        ‖∑ π ∈ (P_blk j).biUnion primPrimary, ∑ v ∈ U_G,
          if M_a ≤ (π * v).norm.natAbs ∧ (π * v).norm.natAbs ≤ M_b then
            gSpinCS Q a₀ b₀ θ₁ θ₂ (π * v) else 0‖) ≤
        (J : ℝ) * (100 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) *
          (Real.log (2 * (M : ℝ)) + 2) ^ 2) := by
      calc _ ≤ ∑ _j ∈ Finset.range J,
              (100 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) *
                (Real.log (2 * (M : ℝ)) + 2) ^ 2) := Finset.sum_le_sum hblk_bd
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hJ_le : (J : ℝ) ≤ 2 * (Real.log (2 * (M : ℝ)) + 2) := by
      have h1 := nat_log2_succ_le_alpha (D := 2 * M) (by omega)
      have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
      have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; rfl
      rw [hcast] at h1
      dsimp only [J]; linarith
    have hlog3_le : (Real.log (2 * (M : ℝ)) + 2) ^ 3 ≤ (M : ℝ) ^ ((1 : ℝ) / 20000) := by
      have hge1 : (1 : ℝ) ≤ Real.log (2 * (M : ℝ)) + 2 := by
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (M : ℝ))]
      have h34 : (Real.log (2 * (M : ℝ)) + 2) ^ 3 ≤ (Real.log (2 * (M : ℝ)) + 2) ^ 4 :=
        pow_le_pow_right₀ hge1 (by norm_num)
      exact h34.trans (hM_log M hM_log')
    refine hsum_J.trans ?_
    calc _ ≤ (2 * (Real.log (2 * (M : ℝ)) + 2)) *
            (100 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4000) *
              (Real.log (2 * (M : ℝ)) + 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 200 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) *
          ((M : ℝ) ^ (-(1 : ℝ) / 4000) * (Real.log (2 * (M : ℝ)) + 2) ^ 3) := by ring
      _ ≤ 200 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) *
          ((M : ℝ) ^ (-(1 : ℝ) / 4000) * (M : ℝ) ^ ((1 : ℝ) / 20000)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog3_le (by positivity)) (by positivity)
      _ ≤ 200 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) :=
          mul_le_mul_of_nonneg_left (rpow_mul_rpow_le_spin hM1 (by norm_num)) (by positivity)
      _ ≤ 500 * C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by
          have : 0 ≤ C₀ * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by positivity
          nlinarith

/-- **Unified Power-Saving Gaussian Spin Bound for ANY `TypeIIAlphaSpec X M α`**
(both Case P and Case C): for all `X ≥ X₀`, `M ∈ [⌊X^(1/4)⌋₊, ⌊X^(1/2)⌋₊]`,
radial subinterval `[M_a, M_b] ⊆ [M, 2 M]`, congruence `(Q, a₀, b₀)` with `Q ≥ 1`,
and angular sector `[θ₁, θ₂]`,
`‖∑_{w ∈ primaryPrimitiveSet M, M_a ≤ w.norm ≤ M_b} α(w.norm) * gSpinCS Q a₀ b₀ θ₁ θ₂ w‖`
`≤ C * Q^4 * M^(1 - 1/5000)`. -/
theorem typeIIAlphaSpec_spin_congr_sector_bound :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ 100000 ≤ X₀ ∧
      ∀ {X M M_a M_b Q : ℕ} {α : ℕ → ℝ} {a₀ b₀ : ℤ} {θ₁ θ₂ : ℝ},
        X₀ ≤ X →
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤ M →
        M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2)) →
        M ≤ M_a → M_a ≤ M_b → M_b ≤ 2 * M →
        1 ≤ Q →
        TypeIIAlphaSpec X M α →
        ‖∑ w ∈ (primaryPrimitiveSet M).filter (fun w => M_a ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M_b),
            (α w.norm.natAbs : ℂ) * gSpinCS Q a₀ b₀ θ₁ θ₂ w‖ ≤
          C * (Q : ℝ) ^ 4 * (M : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 5000) := by
  obtain ⟨C_P, M₀_P, hCP, _, hP⟩ := caseP_spin_congr_sector_bound
  obtain ⟨C_C, X₀_C, hCC, hXC100, hC⟩ := caseC_spin_congr_sector_bound
  obtain ⟨X_P, _, hXP⟩ := eventually_rpow_ge (4 * (M₀_P : ℝ) + 4) (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨max C_P C_C, max X₀_C X_P, lt_of_lt_of_le hCP (le_max_left _ _),
    hXC100.trans (le_max_left _ _),
    fun {X M M_a M_b Q α a₀ b₀ θ₁ θ₂} hX hMlo hMhi hMa hab hb hQ hα => ?_⟩
  rcases hα with ⟨M_lo, M_hi, hMlo', hlo_hi, hhi, hdef⟩ | ⟨P_lo, P_hi, U_set, hPlo, hPlo_hi, hUs, hPUs, hdef⟩
  · have hM_ge_MP : M₀_P ≤ M := by
      have h1 : 4 * (M₀_P : ℝ) + 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := hXP X ((le_max_right _ _).trans hX)
      have h2 := floor_rpow_bounds_spin (by linarith [Nat.cast_nonneg (α := ℝ) M₀_P] :
        (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
      have h3 : (M₀_P : ℝ) ≤ (M : ℝ) := by
        have : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMlo
        linarith
      exact_mod_cast h3
    exact (hP hM_ge_MP hMlo' hlo_hi hhi hMa hab hb hQ hdef).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left C_P C_C) (by positivity)) (by positivity)) (by positivity))
  · exact (hC ((le_max_left _ _).trans hX) hMlo hMhi hMa hab hb hQ hPlo hPlo_hi hUs hPUs hdef).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right C_P C_C) (by positivity)) (by positivity)) (by positivity))

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
