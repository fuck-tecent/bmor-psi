import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DFreq

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Non-Stationary 1D Rational-Phase IBP Killing & Master Frequency Reduction (`ScsPoisson2DNonstat`).

Kills every frequency shell with `F₀ > x^(5 * δ₀)` where either `sk * sl = -1` (opposite signs)
or `T₀' = (L_r * C_r) / (K_r * B_r) ∉ [1/6, 6]`, via exact 2-step linear substitution (`z = v / y`,
Fubini, `y = B_r * u`) + arbitrary-order `ibp_compact_1d` on `φ(u) = A_p * u + B_p / u`.

Exports:
- `scs_nonstat_rat_ibp_decay`
- `scsFhat2D_sub_nonstat_le`
- `scsShellSum_nonstat_le`
- `scs_box_freq_reduction`
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus

/-! ### 1. Derivatives of `u ↦ (c₁ - c₂ / u^2)⁻¹` and Arbitrary-Order Rational-Phase IBP -/

/-- Closed-form `r`-th derivative of `u ↦ u⁻¹` on `u > 0`: `(-1)^r * r! * (u^(r+1))⁻¹`. -/
private theorem iteratedDeriv_inv_pos (r : ℕ) :
    ∀ u : ℝ, 0 < u → iteratedDeriv r (fun t : ℝ => t⁻¹) u = (-1 : ℝ) ^ r * (r.factorial : ℝ) * (u ^ (r + 1))⁻¹ := by
  induction r with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ => t⁻¹) =ᶠ[𝓝 u]
        fun t : ℝ => (-1 : ℝ) ^ k * (k.factorial : ℝ) * (t ^ (k + 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds hu] with t ht using ih t ht
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ => (t ^ (k + 1))⁻¹) (-(((k + 1 : ℕ) : ℝ) * u ^ k) / (u ^ (k + 1)) ^ 2) u :=
      (hasDerivAt_pow (k + 1) u).inv (pow_ne_zero _ hu.ne')
    rw [(hd.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))).deriv]
    have hpow : (u ^ (k + 1)) ^ 2 = u ^ k * u ^ (k + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow, Nat.factorial_succ]
    push_cast
    field_simp [hu.ne', pow_ne_zero k hu.ne', pow_ne_zero (k + 2) hu.ne']
    ring

/-- Closed-form `r`-th derivative of `u ↦ (u^2)⁻¹` on `u > 0`. -/
private theorem iteratedDeriv_inv_sq_pos (r : ℕ) :
    ∀ u : ℝ, 0 < u →
      iteratedDeriv r (fun t : ℝ => (t ^ 2)⁻¹) u = (-1 : ℝ) ^ r * ((r + 1).factorial : ℝ) * (u ^ (r + 2))⁻¹ := by
  intro u hu
  have heq : (fun t : ℝ => (t ^ 2)⁻¹) =ᶠ[𝓝 u] fun t : ℝ => - deriv (fun w : ℝ => w⁻¹) t := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    have hd := (hasDerivAt_inv (Set.mem_Ioi.mp ht).ne').deriv
    rw [hd]; ring
  rw [heq.iteratedDeriv_eq r,
    show (fun t : ℝ => -deriv (fun w : ℝ => w⁻¹) t) = -(fun t : ℝ => deriv (fun w : ℝ => w⁻¹) t) from rfl,
    iteratedDeriv_neg, ← iteratedDeriv_succ', iteratedDeriv_inv_pos (r + 1) u hu]
  rw [pow_succ]; ring

/-- Uniform derivative bound on `(c₁ - c₂ / u^2)⁻¹` on `[3/4, 4/3]` when `|c₁| ≤ 1, |c₂| ≤ 1, |ψ u| ≥ 1/4`. -/
private theorem scs_inv_rat_deriv_bound (r : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {c₁ c₂ u : ℝ},
      |c₁| ≤ 1 → |c₂| ≤ 1 → u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) →
      (1 / 4 : ℝ) ≤ |c₁ - c₂ / u ^ 2| →
      |iteratedDeriv r (fun t : ℝ => (c₁ - c₂ / t ^ 2)⁻¹) u| ≤ D := by
  -- First prove uniform bound on `|iteratedDeriv k ψ u|` for all `k`!
  have hψ_bd : ∀ (k : ℕ) {c₁ c₂ u : ℝ}, |c₁| ≤ 1 → |c₂| ≤ 1 → u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) →
      |iteratedDeriv k (fun t : ℝ => c₁ - c₂ / t ^ 2) u| ≤ 2 * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 2) := by
    intro k c₁ c₂ u hc₁ hc₂ hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hinv_le : (u ^ (k + 2))⁻¹ ≤ (2 : ℝ) ^ (k + 2) := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hu_pos (by norm_num)).mpr (by linarith [hu.1])) _
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [iteratedDeriv_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
      have hsq : (u ^ 2)⁻¹ ≤ 4 := by
        calc (u ^ 2)⁻¹ ≤ (2 : ℝ) ^ 2 := hinv_le
          _ = 4 := by norm_num
      calc |c₁ - c₂ / u ^ 2| ≤ |c₁| + |c₂ / u ^ 2| := abs_sub _ _
        _ = |c₁| + |c₂| * (u ^ 2)⁻¹ := by rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hu_pos 2))]
        _ ≤ 1 + 1 * 4 := by gcongr
        _ ≤ 2 * (2 : ℝ) ^ 2 := by norm_num
    · have hev : (fun t : ℝ => c₁ - c₂ / t ^ 2) =ᶠ[𝓝 u] fun t : ℝ => c₁ + (-c₂) * (t ^ 2)⁻¹ := by
        filter_upwards with t; ring
      rw [hev.iteratedDeriv_eq k]
      have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => (-c₂) * (t ^ 2)⁻¹) u :=
        contDiffAt_const.mul ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hu_pos.ne'))
      rw [show (fun t : ℝ => c₁ + (-c₂) * (t ^ 2)⁻¹) = (fun _ => c₁) + fun t : ℝ => (-c₂) * (t ^ 2)⁻¹ from rfl,
        iteratedDeriv_add (contDiffAt_const.of_le (WithTop.coe_le_coe.mpr le_top)) (hcd.of_le (WithTop.coe_le_coe.mpr le_top))]
      have hc0 : iteratedDeriv k (fun _ : ℝ => c₁) u = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℝ => c₁) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
        rw [h0]
        have hz : ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) t = 0 := fun j => by
          induction j with
          | zero => intro _; simp
          | succ j' ih => intro t; rw [iteratedDeriv_succ, show iteratedDeriv j' (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih, deriv_const]
        exact hz m u
      rw [hc0, zero_add, iteratedDeriv_const_mul_field, iteratedDeriv_inv_sq_pos k u hu_pos,
        abs_mul, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1).factorial : ℝ)),
        abs_of_pos (inv_pos.mpr (pow_pos hu_pos _))]
      calc |c₂| * (((k + 1).factorial : ℝ) * (u ^ (k + 2))⁻¹)
          ≤ 1 * (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 2)) := by gcongr
        _ ≤ 2 * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 2) := by
            nlinarith [show (0 : ℝ) ≤ ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 2) by positivity]
  -- Strong induction on `r` using Leibniz on `ψ * ψ⁻¹ = 1`!
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨4, by norm_num, fun {c₁ c₂ u} _ _ _ hlb => ?_⟩
      simp only [iteratedDeriv_zero, abs_inv]
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    · choose D' hD'_pos hD' using fun i (hi : i < n) => ih i hi
      let D_n : ℝ := 4 * ∑ i ∈ Finset.Icc 1 n,
        (n.choose i : ℝ) * (2 * ((i + 1).factorial : ℝ) * (2 : ℝ) ^ (i + 2)) *
        (if hi : n - i < n then D' (n - i) hi else 0) + 1
      have hDn_pos : 0 < D_n := by
        have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 n,
            (n.choose i : ℝ) * (2 * ((i + 1).factorial : ℝ) * (2 : ℝ) ^ (i + 2)) *
            (if hi : n - i < n then D' (n - i) hi else 0) :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with hi
            · have := hD'_pos (n - i) hi; positivity
            · simp
        dsimp only [D_n]; linarith
      refine ⟨D_n, hDn_pos, fun {c₁ c₂ u} hc₁ hc₂ hu hlb => ?_⟩
      have hu_pos : 0 < u := by linarith [hu.1]
      let ψ : ℝ → ℝ := fun t => c₁ - c₂ / t ^ 2
      have hψ_ne : ψ u ≠ 0 := by intro h0; dsimp only [ψ] at h0; rw [h0, abs_zero] at hlb; linarith
      have hψ_sm : ContDiffAt ℝ ∞ ψ u :=
        contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hu_pos.ne'))
      have hinv_sm : ContDiffAt ℝ ∞ (fun t => (ψ t)⁻¹) u := hψ_sm.inv hψ_ne
      have hprod1 : (fun t => ψ t * (ψ t)⁻¹) =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        have hne_ev : ∀ᶠ t in 𝓝 u, ψ t ≠ 0 := hψ_sm.continuousAt.eventually_ne hψ_ne
        filter_upwards [hne_ev] with t ht using mul_inv_cancel₀ ht
      have h0 : iteratedDeriv n (fun t => ψ t * (ψ t)⁻¹) u = 0 := by
        rw [hprod1.iteratedDeriv_eq n]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        rw [iteratedDeriv_succ']
        have h0' : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
        rw [h0']
        have hz : ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) t = 0 := fun j => by
          induction j with
          | zero => intro _; simp
          | succ j' ih' => intro t; rw [iteratedDeriv_succ, show iteratedDeriv j' (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih', deriv_const]
        exact hz m u
      have hleib := iteratedDeriv_mul (n := n) (x := u)
        (hψ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) (hinv_sm.of_le (WithTop.coe_le_coe.mpr le_top))
      change iteratedDeriv n (ψ * fun t => (ψ t)⁻¹) u = 0 at h0
      rw [hleib, Finset.sum_range_succ'] at h0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at h0
      have hsolve : ψ u * iteratedDeriv n (fun t => (ψ t)⁻¹) u =
          - ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) ψ u *
              iteratedDeriv (n - (k + 1)) (fun t => (ψ t)⁻¹) u := by linarith
      have habs_eq : |ψ u| * |iteratedDeriv n (fun t => (ψ t)⁻¹) u| =
          |∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) ψ u *
              iteratedDeriv (n - (k + 1)) (fun t => (ψ t)⁻¹) u| := by
        rw [← abs_mul, hsolve, abs_neg]
      have hsum_le : |∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) ψ u *
            iteratedDeriv (n - (k + 1)) (fun t => (ψ t)⁻¹) u| ≤
          ∑ i ∈ Finset.Icc 1 n,
            (n.choose i : ℝ) * (2 * ((i + 1).factorial : ℝ) * (2 : ℝ) ^ (i + 2)) *
            (if hi : n - i < n then D' (n - i) hi else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hbij : (∑ k ∈ Finset.range n, |(n.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) ψ u *
              iteratedDeriv (n - (k + 1)) (fun t => (ψ t)⁻¹) u|) =
            ∑ i ∈ Finset.Icc 1 n, |(n.choose i : ℝ) * iteratedDeriv i ψ u *
              iteratedDeriv (n - i) (fun t => (ψ t)⁻¹) u| := by
          refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ _ _ h => by omega) (fun i hi => ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega), by have := Finset.mem_Icc.mp hi; omega⟩)
            (fun _ _ => rfl)
        rw [hbij]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hsub_lt : n - i < n := by omega
        rw [dite_eq_left hsub_lt, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_bd i hc₁ hc₂ hu) (Nat.cast_nonneg _))
          (hD' (n - i) hsub_lt hc₁ hc₂ hu hlb) (abs_nonneg _) (by positivity)
      have h1 : (1 / 4 : ℝ) * |iteratedDeriv n (fun t => (ψ t)⁻¹) u| ≤
          |ψ u| * |iteratedDeriv n (fun t => (ψ t)⁻¹) u| :=
        mul_le_mul_of_nonneg_right hlb (abs_nonneg _)
      dsimp only [D_n]; linarith

set_option maxHeartbeats 800000 in
/-- **Arbitrary-Order Rational-Phase Non-Stationary IBP Decay** on `[a, b] ⊆ [3/4, 4/3]`:
bounds `‖∫ u in a..b, g u * exp (I * (A_p * u + B_p / u))‖` by `C_K * M_g * max(|A_p|, |B_p|)^(-K)`. -/
theorem scs_nonstat_rat_ibp_decay (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {a b A_p B_p M_g : ℝ} {g : ℝ → ℂ},
      (3 / 4 : ℝ) ≤ a → a ≤ b → b ≤ 4 / 3 → 0 ≤ M_g →
      let M_ab := max |A_p| |B_p|
      1 ≤ M_ab →
      (∀ u ∈ Set.Icc a b, M_ab / 4 ≤ |A_p - B_p / u ^ 2|) →
      ContDiff ℝ ∞ g → Function.support g ⊆ Set.Icc a b →
      (∀ j ≤ K, ∀ u, ‖iteratedDeriv j g u‖ ≤ M_g) →
      ‖∫ u in a..b, g u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ))‖ ≤
        C_K * M_g * M_ab ^ (-(K : ℤ)) := by
  induction K with
  | zero =>
    refine ⟨1, by norm_num, fun {a b A_p B_p M_g g} ha hab hb hMg => ?_⟩
    intro M_ab hM1 hlb hg hsupp hbd
    have hcont : ContinuousOn (fun u : ℝ => g u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ))) (Set.Icc a b) := by
      refine hg.continuous.continuousOn.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)))
      exact (continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.div continuousOn_id fun u hu => by change u ≠ 0; linarith [hu.1, ha])
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_g) fun u hu => ?_).trans ?_
    · rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa only [iteratedDeriv_zero] using hbd 0 le_rfl u
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), Int.ofNat_zero, neg_zero, zpow_zero, one_mul, mul_one]
      have hlen : b - a ≤ 1 := by linarith
      nlinarith only [hlen, hMg]
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    choose D hD_pos hD using scs_inv_rat_deriv_bound
    let Dmax : ℝ := (∑ i ∈ Finset.range (k + 2), D i) + 1
    have hDmax_pos : 0 < Dmax := by
      have hnn : 0 ≤ ∑ i ∈ Finset.range (k + 2), D i := Finset.sum_nonneg fun i _ => (hD_pos i).le
      dsimp only [Dmax]; linarith
    let Cstep : ℝ := (2 : ℝ) ^ (k + 1) * Dmax
    refine ⟨Ck * Cstep, by dsimp only [Cstep]; positivity,
      fun {a b A_p B_p M_g g} ha hab hb hMg => ?_⟩
    intro M_ab hM1 hlb hg hsupp hbd
    have hM_pos : 0 < M_ab := lt_of_lt_of_le zero_lt_one hM1
    -- Smooth compactly-cutoff phase `φ(u) = scsBumpPos (1/2) 2 u * (A_p * u + B_p / u)` agreeing with `A_p * u + B_p / u` near `[3/4, 4/3]`!
    let φ : ℝ → ℝ := fun u => scsBumpPos (1 / 2) 2 u * (A_p * u + B_p / u)
    have hφ_sm : ContDiff ℝ ∞ φ := by
      rw [contDiff_iff_contDiffAt]; intro u
      by_cases hu : (1 / 8 : ℝ) < u
      · exact (scsBumpPos_contDiff _ _).contDiffAt.mul
          ((contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.div contDiffAt_id (by linarith)))
      · have hev : φ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (by linarith : u < 1 / 4)] with w hw
          dsimp only [φ]
          rw [scsBumpPos_eq_zero_of_not_mem (by norm_num) (by norm_num) (fun h => not_lt.mpr h.1 (by linarith [Set.mem_Iio.mp hw])), zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hφ_eq : ∀ u ∈ Set.Icc a b, φ =ᶠ[𝓝 u] fun w => A_p * w + B_p / w := fun u hu => by
      filter_upwards [Ioo_mem_nhds (by linarith [ha, hu.1] : (1 / 2 : ℝ) < u) (by linarith [hb, hu.2] : u < 2)] with w hw
      dsimp only [φ]
      rw [scsBumpPos_eq_one (by norm_num) (by norm_num) hw.1.le hw.2.le, one_mul]
    have hφ'_eq : ∀ u ∈ Set.Icc a b, deriv φ =ᶠ[𝓝 u] fun w => A_p - B_p / w ^ 2 := fun u hu => by
      filter_upwards [Ioo_mem_nhds (by linarith [ha, hu.1] : (1 / 2 : ℝ) < u) (by linarith [hb, hu.2] : u < 2)] with w hw
      have hw_pos : 0 < w := by linarith [hw.1]
      have hloc : φ =ᶠ[𝓝 w] fun t => A_p * t + B_p / t := by
        filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht
        dsimp only [φ]; rw [scsBumpPos_eq_one (by norm_num) (by norm_num) ht.1.le ht.2.le, one_mul]
      rw [hloc.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => A_p * t) A_p w := by
        simpa only [mul_one] using ((hasDerivAt_id' w).const_mul A_p)
      have h2 : HasDerivAt (fun t : ℝ => B_p / t) (- B_p / w ^ 2) w := by
        have h := (hasDerivAt_inv hw_pos.ne').const_mul B_p
        have heq : (fun t : ℝ => B_p * t⁻¹) = fun t : ℝ => B_p / t := funext fun t => (div_eq_mul_inv B_p t).symm
        rw [heq] at h; simpa [div_eq_mul_inv, neg_mul] using h
      rw [show (fun t : ℝ => A_p * t + B_p / t) = (fun t => A_p * t) + fun t => B_p / t from rfl,
        (h1.add h2).deriv]; ring
    have hφ'_ne : ∀ u ∈ Set.Icc a b, deriv φ u ≠ 0 := fun u hu => by
      rw [(hφ'_eq u hu).eq_of_nhds]
      intro h0; have := hlb u hu; rw [h0, abs_zero] at this; linarith
    have hibp := ibp_compact_1d hab (hg.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp
      (hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) hφ'_ne
    have hmatch : (∫ u in a..b, g u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ))) =
        ∫ u in a..b, g u * Complex.exp (I * ((φ u : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu_icc : u ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hu
      rw [(hφ_eq u hu_icc).eq_of_nhds]
    let g_next : ℝ → ℂ := fun u => I * deriv (fun w => g w / ((deriv φ w : ℝ) : ℂ)) u
    have hmatch2 : (∫ u in a..b, g_next u * Complex.exp (I * ((φ u : ℝ) : ℂ))) =
        ∫ u in a..b, g_next u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu_icc : u ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at hu
      rw [(hφ_eq u hu_icc).eq_of_nhds]
    rw [hmatch, hibp, hmatch2]
    have hg_next_supp : Function.support g_next ⊆ Set.Icc a b := fun u hu => by
      by_contra hnot
      have hopen : (Set.Icc a b)ᶜ ∈ 𝓝 u := isClosed_Icc.isOpen_compl.mem_nhds hnot
      have hev : (fun w => g w / ((deriv φ w : ℝ) : ℂ)) =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
        filter_upwards [hopen] with w hw
        have hg0 : g w = 0 := by by_contra hne; exact hw (hsupp hne)
        rw [hg0, zero_div]
      apply hu; dsimp only [g_next]; rw [hev.deriv_eq, deriv_const, mul_zero]
    have hg_next_sm : ContDiff ℝ ∞ g_next := by
      rw [contDiff_iff_contDiffAt]; intro u
      by_cases hu : u ∈ Set.Icc a b
      · have hq_sm : ContDiffAt ℝ ∞ (fun w => g w / ((deriv φ w : ℝ) : ℂ)) u := by
          have hd_sm : ContDiffAt ℝ ∞ (deriv φ) u := ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp hφ_sm).2.2.contDiffAt
          have hd_inv : ContDiffAt ℝ ∞ (fun w => ((deriv φ w)⁻¹ : ℝ)) u := hd_sm.inv (hφ'_ne u hu)
          have hd_c : ContDiffAt ℝ ∞ (fun w => (((deriv φ w)⁻¹ : ℝ) : ℂ)) u :=
            (Complex.ofRealCLM.contDiff.contDiffAt (x := (deriv φ u)⁻¹)).comp u hd_inv
          have hrew_div : (fun w => g w / ((deriv φ w : ℝ) : ℂ)) = fun w => g w * (((deriv φ w)⁻¹ : ℝ) : ℂ) := by
            funext w; rw [div_eq_mul_inv, Complex.ofReal_inv]
          rw [hrew_div]
          exact hg.contDiffAt.mul hd_c
        rw [contDiffAt_infty]
        intro n
        have hq_n : ContDiffAt ℝ (n + 1 : ℕ) (fun w => g w / ((deriv φ w : ℝ) : ℂ)) u :=
          hq_sm.of_le (WithTop.coe_le_coe.mpr le_top)
        obtain ⟨s, hs, hcd⟩ := hq_n.contDiffOn (m := (n + 1 : ℕ)) le_rfl (by simp)
        have hs_nhds : interior s ∈ 𝓝 u := interior_mem_nhds.mpr hs
        have hd_cd : ContDiffOn ℝ n (deriv (fun w => g w / ((deriv φ w : ℝ) : ℂ))) (interior s) :=
          (hcd.mono interior_subset).deriv_of_isOpen isOpen_interior (m := n) (by simp)
        exact contDiffAt_const.mul (hd_cd.contDiffAt hs_nhds)
      · have hopen : (Set.Icc a b)ᶜ ∈ 𝓝 u := isClosed_Icc.isOpen_compl.mem_nhds hu
        have hev : g_next =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
          filter_upwards [hopen] with w hw
          by_contra hne; exact hw (hg_next_supp hne)
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_next_bd : ∀ j ≤ k, ∀ u, ‖iteratedDeriv j g_next u‖ ≤ (Cstep * M_g / M_ab) := fun j hj u => by
      by_cases hu : u ∈ Set.Icc a b
      · have hu_std : u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := ⟨ha.trans hu.1, hu.2.trans hb⟩
        let c₁ : ℝ := A_p / M_ab
        let c₂ : ℝ := B_p / M_ab
        have hc₁ : |c₁| ≤ 1 := by
          dsimp only [c₁]; rw [abs_div, abs_of_pos hM_pos]
          exact (div_le_one hM_pos).mpr (le_max_left _ _)
        have hc₂ : |c₂| ≤ 1 := by
          dsimp only [c₂]; rw [abs_div, abs_of_pos hM_pos]
          exact (div_le_one hM_pos).mpr (le_max_right _ _)
        have hψ_lb : (1 / 4 : ℝ) ≤ |c₁ - c₂ / u ^ 2| := by
          have h1 : A_p - B_p / u ^ 2 = M_ab * (c₁ - c₂ / u ^ 2) := by
            dsimp only [c₁, c₂]; field_simp [hM_pos.ne']
          have h2 := hlb u hu
          rw [h1, abs_mul, abs_of_pos hM_pos] at h2
          nlinarith only [h2, hM_pos]
        have hev : g_next =ᶠ[𝓝 u] fun w =>
            (I * ((M_ab⁻¹ : ℝ) : ℂ)) * deriv (fun t => g t * (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) w := by
          have hq_ev : (fun t => g t / ((deriv φ t : ℝ) : ℂ)) =ᶠ[𝓝 u]
              fun t => ((M_ab⁻¹ : ℝ) : ℂ) * (g t * (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) := by
            filter_upwards [hφ'_eq u hu] with t ht
            rw [ht]
            have h1 : A_p - B_p / t ^ 2 = M_ab * (c₁ - c₂ / t ^ 2) := by
              dsimp only [c₁, c₂]; field_simp [hM_pos.ne']
            rw [h1, div_eq_mul_inv, Complex.ofReal_mul, mul_inv, Complex.ofReal_inv, Complex.ofReal_inv]; ring
          filter_upwards [hq_ev.eventuallyEq_nhds] with w hw
          dsimp only [g_next]
          rw [hw.deriv_eq, deriv_const_mul_field]; ring
        rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
        have hu_pos : 0 < u := by linarith [hu_std.1]
        have hψ_ne : c₁ - c₂ / u ^ 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hψ_lb; linarith
        have hinv_sm_r : ContDiffAt ℝ ∞ (fun t : ℝ => (c₁ - c₂ / t ^ 2)⁻¹) u :=
          ((contDiffAt_const (c := c₁)).sub ((contDiffAt_const (c := c₂)).div
            ((contDiffAt_id (x := u)).pow 2) (pow_ne_zero 2 hu_pos.ne'))).inv hψ_ne
        have hinv_sm : ContDiffAt ℝ ∞ (fun t : ℝ => (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) u :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp u hinv_sm_r
        have hleib := iteratedDeriv_mul (n := j + 1) (x := u)
          (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (hinv_sm.of_le (WithTop.coe_le_coe.mpr le_top))
        change M_ab⁻¹ * ‖iteratedDeriv (j + 1) (g * fun t => (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) u‖ ≤ _
        rw [hleib]
        have hsum_le : ‖∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℂ) * iteratedDeriv i g u *
            iteratedDeriv (j + 1 - i) (fun t => (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) u‖ ≤ Cstep * M_g := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ i ∈ Finset.range (j + 2),
              ‖((j + 1).choose i : ℂ) * iteratedDeriv i g u *
                iteratedDeriv (j + 1 - i) (fun t => (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) u‖ ≤
              ((j + 1).choose i : ℝ) * M_g * Dmax := fun i hi => by
            have hi_le : i ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi_k1 : i ≤ k + 1 := hi_le.trans (Nat.succ_le_succ hj)
            have hsub_lt : j + 1 - i < k + 2 := by omega
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            have hof : ‖iteratedDeriv (j + 1 - i) (fun t => (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) u‖ ≤ Dmax := by
              have hclm : iteratedDeriv (j + 1 - i) (fun t => (((c₁ - c₂ / t ^ 2)⁻¹ : ℝ) : ℂ)) u =
                  ((iteratedDeriv (j + 1 - i) (fun t => (c₁ - c₂ / t ^ 2)⁻¹) u : ℝ) : ℂ) := by
                have hiter_ofReal : ∀ (m n : ℕ) {f : ℝ → ℝ} {x : ℝ}, n ≤ m → ContDiffAt ℝ m f x →
                    iteratedDeriv n (fun t : ℝ => (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
                  intro m n
                  induction n generalizing m with
                  | zero => intro f x _ _; simp
                  | succ n' ihn =>
                    intro f x hnm hf
                    have hf_n : ContDiffAt ℝ ((n' + 1 : ℕ) : WithTop ℕ∞) f x :=
                      hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hnm))
                    obtain ⟨s, hs_nhds, hcd⟩ := hf_n.contDiffOn (m := (n' + 1 : ℕ)) le_rfl (by simp)
                    have hs_int : interior s ∈ 𝓝 x := interior_mem_nhds.mpr hs_nhds
                    have hcd_deriv : ContDiffOn ℝ (n' : ℕ) (deriv f) (interior s) :=
                      (hcd.mono interior_subset).deriv_of_isOpen isOpen_interior (m := n') (by simp)
                    have hev' : deriv (fun t : ℝ => (f t : ℂ)) =ᶠ[𝓝 x]
                        fun t => ((deriv f t : ℝ) : ℂ) := by
                      filter_upwards [hs_int] with t ht
                      have hdf_t : DifferentiableAt ℝ f t :=
                        ((hcd.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt (by simp)
                      exact (hdf_t.hasDerivAt.ofReal_comp).deriv
                    rw [iteratedDeriv_succ', hev'.iteratedDeriv_eq n', iteratedDeriv_succ']
                    exact ihn n' le_rfl (hcd_deriv.contDiffAt hs_int)
                exact hiter_ofReal (j + 1 - i) (j + 1 - i) le_rfl (hinv_sm_r.of_le (WithTop.coe_le_coe.mpr le_top))
              rw [hclm, Complex.norm_real, Real.norm_eq_abs]
              have h1 := hD (j + 1 - i) hc₁ hc₂ hu_std hψ_lb
              have h2 := Finset.single_le_sum (f := D) (fun r _ => (hD_pos r).le) (Finset.mem_range.mpr hsub_lt)
              dsimp only [Dmax]; linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hbd i hi_k1 u) (Nat.cast_nonneg _))
              hof (norm_nonneg _) (by positivity)
          calc _ ≤ ∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℝ) * (M_g * Dmax) := by
                refine Finset.sum_le_sum fun i hi => (hterm i hi).trans_eq (by ring)
            _ = (∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℝ)) * (M_g * Dmax) := by rw [← Finset.sum_mul]
            _ = (2 : ℝ) ^ (j + 1) * (M_g * Dmax) := by
                have hbin : (∑ i ∈ Finset.range (j + 2), ((j + 1).choose i : ℝ)) = (2 : ℝ) ^ (j + 1) := by
                  exact_mod_cast Nat.sum_range_choose (j + 1)
                rw [hbin]
            _ ≤ Cstep * M_g := by
                dsimp only [Cstep]
                have h2le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj)
                have hnn : 0 ≤ M_g * Dmax := mul_nonneg hMg hDmax_pos.le
                nlinarith only [h2le, hnn]
        calc M_ab⁻¹ * ‖∑ i ∈ Finset.range (j + 2), _‖ ≤ M_ab⁻¹ * (Cstep * M_g) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = Cstep * M_g / M_ab := by ring
      · have hopen : (Set.Icc a b)ᶜ ∈ 𝓝 u := isClosed_Icc.isOpen_compl.mem_nhds hu
        have hev : g_next =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
          filter_upwards [hopen] with w hw
          by_contra hne; exact hw (hg_next_supp hne)
        rw [hev.iteratedDeriv_eq j]
        have hz : ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun _ : ℝ => (0 : ℂ)) t = 0 := fun r => by
          induction r with
          | zero => intro _; simp
          | succ r' ihr => intro t; rw [iteratedDeriv_succ, show iteratedDeriv r' (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext ihr, deriv_const]
        rw [hz j u, norm_zero]; dsimp only [Cstep]; positivity
    have hrec := hCk ha hab hb (show 0 ≤ Cstep * M_g / M_ab by dsimp only [Cstep]; positivity)
      hM1 hlb hg_next_sm hg_next_supp hg_next_bd
    refine hrec.trans_eq ?_
    have hzpow : M_ab ^ (-((k + 1 : ℕ) : ℤ)) = M_ab⁻¹ * M_ab ^ (-(k : ℤ)) := by
      rw [Nat.cast_succ, neg_add, zpow_add₀ hM_pos.ne', zpow_neg_one]; ring
    rw [hzpow]; ring

/-! ### 2. 2-Step Linear Substitution (`z = v / y`, `y = B_r * u`) & Non-Stationary `scsFhat2D` Killing -/

set_option maxHeartbeats 2400000 in
/-- Uniform derivative bound on `t ↦ f (v₀ / t)` for `v₀ ∈ [9/16, 16/9]` and `u ∈ [3/4, 4/3]`. -/
private theorem iteratedDeriv_comp_div_bound (n : ℕ) :
    ∃ B_n : ℝ, 0 < B_n ∧ ∀ j ≤ n, ∀ {v₀ u M : ℝ} {f : ℝ → ℝ},
      v₀ ∈ Set.Icc (9 / 16 : ℝ) (16 / 9) → u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) →
      0 ≤ M → ContDiff ℝ ∞ f → (∀ r ≤ n, ∀ w, |iteratedDeriv r f w| ≤ M) →
      |iteratedDeriv j (fun t : ℝ => f (v₀ / t)) u| ≤ B_n * M := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, fun j hj {v₀ u M f} _ _ _ _ hf => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simpa [iteratedDeriv_zero] using hf 0 le_rfl (v₀ / u)
  | succ k ihk =>
    obtain ⟨Bk, hBk_pos, hBk⟩ := ihk
    set Ck : ℝ := 2 * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 2)
    set B_next : ℝ := max Bk ((2 : ℝ) ^ k * (Ck * Bk))
    have hBnext_pos : 0 < B_next := lt_of_lt_of_le hBk_pos (le_max_left _ _)
    refine ⟨B_next, hBnext_pos, fun j hj {v₀ u M f} hv₀ hu hM hf hbd => ?_⟩
    by_cases hjk : j ≤ k
    · exact (hBk j hjk hv₀ hu hM hf (fun r hr => hbd r (hr.trans (Nat.le_succ k)))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      have hu_pos : 0 < u := by linarith [hu.1]
      have hderiv_ev : deriv (fun t : ℝ => f (v₀ / t)) =ᶠ[𝓝 u]
          fun t : ℝ => ((-v₀) * (t ^ 2)⁻¹) * (deriv f (v₀ / t)) := by
        filter_upwards [Ioi_mem_nhds hu_pos] with t ht
        have h1 : HasDerivAt (fun w : ℝ => v₀ / w) (-v₀ / t ^ 2) t := by
          have h := (hasDerivAt_inv ht.ne').const_mul v₀
          have heq : (fun w : ℝ => v₀ * w⁻¹) = fun w : ℝ => v₀ / w := funext fun w => (div_eq_mul_inv v₀ w).symm
          rw [heq] at h; simpa [div_eq_mul_inv, neg_mul] using h
        have h2 : HasDerivAt f (deriv f (v₀ / t)) (v₀ / t) := (hf.differentiable (by simp) _).hasDerivAt
        rw [show (fun w : ℝ => f (v₀ / w)) = f ∘ (fun w : ℝ => v₀ / w) from rfl, (h2.comp t h1).deriv]; ring
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq k]
      have hcd1 : ContDiffAt ℝ ∞ (fun t : ℝ => (-v₀) * (t ^ 2)⁻¹) u :=
        contDiffAt_const.mul ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hu_pos.ne'))
      have hdf_sm : ContDiff ℝ ∞ (deriv f) := ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp hf).2.2
      have hcd2 : ContDiffAt ℝ ∞ (fun t : ℝ => deriv f (v₀ / t)) u :=
        hdf_sm.contDiffAt.comp u (contDiffAt_const.div contDiffAt_id hu_pos.ne')
      have hleib := iteratedDeriv_mul (n := k) (x := u)
        (hcd1.of_le (WithTop.coe_le_coe.mpr le_top)) (hcd2.of_le (WithTop.coe_le_coe.mpr le_top))
      change |iteratedDeriv k ((fun t : ℝ => (-v₀) * (t ^ 2)⁻¹) * fun t : ℝ => deriv f (v₀ / t)) u| ≤ _
      rw [hleib]
      have h1_bd : ∀ i ≤ k, |iteratedDeriv i (fun t : ℝ => (-v₀) * (t ^ 2)⁻¹) u| ≤ Ck := fun i hi => by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_sq_pos i u hu_pos,
          abs_mul, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((i + 1).factorial : ℝ)),
          abs_of_pos (inv_pos.mpr (pow_pos hu_pos _))]
        have hv_le : |v₀| ≤ 2 := by rw [abs_of_pos (by linarith [hv₀.1])]; linarith [hv₀.2]
        have hinv_le : (u ^ (i + 2))⁻¹ ≤ (2 : ℝ) ^ (i + 2) := by
          rw [← inv_pow]
          exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hu_pos (by norm_num)).mpr (by linarith [hu.1])) _
        have hfac : ((i + 1).factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hi)
        have h2le : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hinv_le' : (u ^ (i + 2))⁻¹ ≤ (2 : ℝ) ^ (k + 2) := hinv_le.trans h2le
        calc |v₀| * (((i + 1).factorial : ℝ) * (u ^ (i + 2))⁻¹)
            ≤ 2 * (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k + 2)) := by gcongr
          _ = Ck := by dsimp only [Ck]; ring
      have hdf_bd : ∀ r ≤ k, ∀ w, |iteratedDeriv r (deriv f) w| ≤ M := fun r hr w => by
        rw [← iteratedDeriv_succ']; exact hbd (r + 1) (Nat.succ_le_succ hr) w
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ i ∈ Finset.range (k + 1), |(k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => (-v₀) * (t ^ 2)⁻¹) u *
              iteratedDeriv (k - i) (fun t : ℝ => deriv f (v₀ / t)) u|)
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Ck * (Bk * M)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (h1_bd i hi_le) (hBk (k - i) (Nat.sub_le k i) hv₀ hu hM hdf_sm hdf_bd)
                (abs_nonneg _) (by dsimp only [Ck]; positivity)) (Nat.cast_nonneg _)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (Ck * (Bk * M)) := by rw [← Finset.sum_mul]
        _ = ((2 : ℝ) ^ k * (Ck * Bk)) * M := by
            have hbin : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
              exact_mod_cast Nat.sum_range_choose k
            rw [hbin]; ring
        _ ≤ B_next * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM

set_option maxHeartbeats 2400000 in
/-- Non-stationary decay of `scsFhat2D (scsBoxSubF x p ry rz a q')` when `F₀ ≥ 2` and
either `sk * sl = -1` (opposite signs) or `T₀' ∉ [1/6, 6]`. -/
theorem scsFhat2D_sub_nonstat_le (K : ℕ) :
    ∃ C_ns : ℝ, 0 < C_ns ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {K_d L_d : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3}
        {a q' k l : ℕ},
        2 ^ 18 ≤ x → 1 ≤ a → 1 ≤ q' → p.Q₀ / 2 ≤ (q' : ℝ) → (q' : ℝ) ≤ 2 * p.Q₀ →
        1 ≤ K_d → 1 ≤ L_d → |sk| = 1 → |sl| = 1 →
        let B_r := scsSubCenter ry * p.B
        let C_r := scsSubCenter rz * p.C
        let K_r := scsSubCenter rk * K_d
        let L_r := scsSubCenter rl * L_d
        let T₀' := (L_r * C_r) / (K_r * B_r)
        let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
        (k : ℝ) ∈ Set.Icc (3 / 4 * K_r) (4 / 3 * K_r) →
        (l : ℝ) ∈ Set.Icc (3 / 4 * L_r) (4 / 3 * L_r) →
        2 ≤ F₀ → (sk * sl = -1 ∨ T₀' < 1 / 6 ∨ 6 < T₀') →
        ‖scsFhat2D (scsBoxSubF x p ry rz a q')
          (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ))‖ ≤
          C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := scs_nonstat_rat_ibp_decay K
  obtain ⟨B_K, hBK_pos, hBK⟩ := iteratedDeriv_comp_div_bound K
  choose Ms hMs_pos hMs using scsSubW_iteratedDeriv_bound
  set M_sw : ℝ := (∑ r ∈ Finset.range (K + 1), Ms r) + 1
  have hMsw_pos : 0 < M_sw := by
    have hnn : 0 ≤ ∑ r ∈ Finset.range (K + 1), Ms r := Finset.sum_nonneg fun r _ => (hMs_pos r).le
    dsimp only [M_sw]; linarith
  set C_inv : ℝ := (K.factorial : ℝ) * (2 : ℝ) ^ (K + 1)
  set M_g : ℝ := (2 : ℝ) ^ (2 * K) * C_inv * M_sw * (B_K * M_sw) + 1
  have hMg_pos : 0 < M_g := by dsimp only [M_g, C_inv]; positivity
  refine ⟨2 * C_K * M_g * (2 : ℝ) ^ K, by positivity,
    fun {x h} p {K_d L_d sk sl ry rz rk rl a q' k l} hx ha hq' hq'_lo hq'_hi hKd hLd hsk hsl => ?_⟩
  intro B_r C_r K_r L_r T₀' F₀ hk_mem hl_mem hF₀2 hnonstat
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_pos : 0 < p.B := lt_of_lt_of_le hA_pos p.hAB
  have hC_pos : 0 < p.C := lt_of_lt_of_le hB_pos p.hBC
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hBr_pos : 0 < B_r := mul_pos (scsSubCenter_pos ry) hB_pos
  have hCr_pos : 0 < C_r := mul_pos (scsSubCenter_pos rz) hC_pos
  have hKr_pos : 0 < K_r := mul_pos (scsSubCenter_pos rk) (by linarith)
  have hLr_pos : 0 < L_r := mul_pos (scsSubCenter_pos rl) (by linarith)
  have hF₀_pos : 0 < F₀ := by linarith
  set ξ : ℝ := ((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)
  set η : ℝ := ((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)
  -- Step 1: 2-step 1D linear change of variables `z = v / y`, Fubini, `y = B_r * u`!
  let tailV : ℝ → ℂ := fun v =>
    ((scsCutP p.P ((a : ℝ) * v / p.Z₀) *
      (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v / ((q' : ℝ) * Real.sqrt x)) else 1) : ℝ) : ℂ)
  have htailV_le1 : ∀ v : ℝ, ‖tailV v‖ ≤ 1 := fun v => by
    dsimp only [tailV]; rw [Complex.norm_real, Real.norm_eq_abs]
    have h4n : 0 ≤ (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v / ((q' : ℝ) * Real.sqrt x)) else 1) := by
      split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
    have h4l : (if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
      split_ifs; exact scsDyadStep_le_one _; exact le_rfl
    rw [abs_of_nonneg (mul_nonneg (scsCutP_nonneg _ _) h4n)]
    exact (mul_le_mul (scsCutP_le_one _ _) h4l h4n zero_le_one).trans_eq (one_mul 1)
  have hF_split : ∀ {y v : ℝ}, 0 < y →
      scsBoxSubF x p ry rz a q' y (v / y) * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * (v / y) : ℝ) : ℂ)) =
      tailV v * (((scsSubW ry (y / B_r) * scsSubW rz (v / (y * C_r)) : ℝ) : ℂ) *
        Complex.exp (I * (((-2 * Real.pi * ξ) * y + (-2 * Real.pi * η * v) / y : ℝ) : ℂ))) := fun {y v} hy => by
    unfold scsBoxSubF; dsimp only [tailV, B_r, C_r]
    have h1 : (a : ℝ) * y * (v / y) / p.Z₀ = (a : ℝ) * v / p.Z₀ := by field_simp [hy.ne']
    have h2 : 2 * ((p.j * a : ℕ) : ℝ) * y * (v / y) / ((q' : ℝ) * Real.sqrt x) =
        2 * ((p.j * a : ℕ) : ℝ) * v / ((q' : ℝ) * Real.sqrt x) := by field_simp [hy.ne']
    have h3 : (v / y) / (scsSubCenter rz * p.C) = v / (y * (scsSubCenter rz * p.C)) := by rw [div_div]
    have h4 : -2 * (Real.pi : ℂ) * I * ((ξ * y + η * (v / y) : ℝ) : ℂ) =
        I * (((-2 * Real.pi * ξ) * y + (-2 * Real.pi * η * v) / y : ℝ) : ℂ) := by
      push_cast; field_simp [hy.ne']; ring
    rw [h1, h2, h3, h4]; push_cast; ring
  have hcov : scsFhat2D (scsBoxSubF x p ry rz a q') ξ η =
      ∫ v in Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r)),
        tailV v * ∫ u : ℝ,
          (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
            Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))) := by
    unfold scsFhat2D
    -- Step 1a: For each `y`, rewrite `∫ z, ...` using `z = v / y` (only nonzero for `y ∈ [3/4 B_r, 4/3 B_r]`).
    let K_yv : ℝ → ℝ → ℂ := fun y v =>
      if 0 < y then
        ((y⁻¹ : ℝ) : ℂ) * scsBoxSubF x p ry rz a q' y (v / y) *
          Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * (v / y) : ℝ) : ℂ))
      else 0
    have hstep_z : ∀ y : ℝ,
        (∫ z : ℝ, scsBoxSubF x p ry rz a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) =
        ∫ v : ℝ, K_yv y v := fun y => by
      by_cases hy : y ∈ Set.Icc (3 / 4 * B_r) (4 / 3 * B_r)
      · have hy_pos : 0 < y := by linarith [hy.1]
        have hsub := Measure.integral_comp_mul_left
          (g := fun z : ℝ => scsBoxSubF x p ry rz a q' y z *
            Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) y⁻¹
        have h1 : (∫ v : ℝ, scsBoxSubF x p ry rz a q' y (v / y) *
            Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * (v / y) : ℝ) : ℂ))) =
            y • ∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
              Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ)) := by
          have heq_f : (fun v : ℝ => scsBoxSubF x p ry rz a q' y (v / y) *
              Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * (v / y) : ℝ) : ℂ))) =
              fun v : ℝ => scsBoxSubF x p ry rz a q' y (y⁻¹ * v) *
                Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * (y⁻¹ * v) : ℝ) : ℂ)) := by
            funext v; simp only [div_eq_inv_mul]
          rw [heq_f, hsub, inv_inv, abs_of_pos hy_pos]
        calc (∫ z : ℝ, scsBoxSubF x p ry rz a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ)))
            = ((y⁻¹ : ℝ) : ℂ) * (y • ∫ z : ℝ, scsBoxSubF x p ry rz a q' y z *
                Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) := by
              rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hy_pos.ne', Complex.ofReal_one, one_mul]
          _ = ((y⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, scsBoxSubF x p ry rz a q' y (v / y) *
                Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * (v / y) : ℝ) : ℂ)) := by rw [← h1]
          _ = ∫ v : ℝ, K_yv y v := by
              rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
              dsimp only [K_yv]; rw [ite_eq_left hy_pos]; ring
      · have hy0 : ∀ z : ℝ, scsBoxSubF x p ry rz a q' y z = 0 := fun z => by
          unfold scsBoxSubF
          have hnot : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem => hy
            ⟨(le_div_iff₀ hBr_pos).mp hmem.1 |>.trans_eq (by ring),
             ((div_le_iff₀ hBr_pos).mp hmem.2).trans_eq (by ring)⟩
          rw [scsSubW_zero_of_not_mem ry hnot, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero]
        have hl : (∫ z : ℝ, scsBoxSubF x p ry rz a q' y z * Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * y + η * z : ℝ) : ℂ))) = 0 := by
          simp only [hy0, zero_mul, integral_zero]
        have hr : (∫ v : ℝ, K_yv y v) = 0 := by
          have : (fun v : ℝ => K_yv y v) = fun _ => 0 := funext fun v => by
            dsimp only [K_yv]; split_ifs <;> simp [hy0]
          rw [this, integral_zero]
        rw [hl, hr]
    simp_rw [hstep_z]
    -- Step 1b: Fubini swap `∫ y, ∫ v, K_yv y v = ∫ v, ∫ y, K_yv y v` (compactly supported continuous function on `ℝ × ℝ`)!
    have hKyv_supp : ∀ y v : ℝ,
        (y ∉ Set.Icc (3 / 4 * B_r) (4 / 3 * B_r) ∨ v ∉ Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r))) →
        K_yv y v = 0 := fun y v h => by
      dsimp only [K_yv]
      split_ifs with hy_pos
      · unfold scsBoxSubF
        rcases h with hy | hv
        · have hnot : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem => hy
            ⟨(le_div_iff₀ hBr_pos).mp hmem.1 |>.trans_eq (by ring),
             ((div_le_iff₀ hBr_pos).mp hmem.2).trans_eq (by ring)⟩
          rw [scsSubW_zero_of_not_mem ry hnot, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
        · by_cases hy' : y ∈ Set.Icc (3 / 4 * B_r) (4 / 3 * B_r)
          · have hnot : (v / y) / C_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem => by
              apply hv
              have h1 : 3 / 4 * C_r ≤ v / y := ((le_div_iff₀ hCr_pos).mp hmem.1).trans_eq (by ring)
              have h2 : v / y ≤ 4 / 3 * C_r := ((div_le_iff₀ hCr_pos).mp hmem.2).trans_eq (by ring)
              have h1' : 3 / 4 * C_r * y ≤ v := (le_div_iff₀ hy_pos).mp h1
              have h2' : v ≤ 4 / 3 * C_r * y := (div_le_iff₀ hy_pos).mp h2
              exact ⟨by nlinarith [hy'.1, hBr_pos, hCr_pos], by nlinarith [hy'.2, hBr_pos, hCr_pos]⟩
            rw [scsSubW_zero_of_not_mem rz hnot, mul_zero, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
          · have hnot : y / B_r ∉ Set.Icc (3 / 4 : ℝ) (4 / 3) := fun hmem => hy'
              ⟨(le_div_iff₀ hBr_pos).mp hmem.1 |>.trans_eq (by ring),
               ((div_le_iff₀ hBr_pos).mp hmem.2).trans_eq (by ring)⟩
            rw [scsSubW_zero_of_not_mem ry hnot, zero_mul, zero_mul, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
      · rfl
    have hKyv_cont : Continuous (Function.uncurry K_yv) := by
      rw [continuous_iff_continuousAt]; intro ⟨y, v⟩
      by_cases hy : (1 / 2 * B_r) < y
      · have hev : Function.uncurry K_yv =ᶠ[𝓝 (y, v)] fun p' : ℝ × ℝ =>
            ((p'.1⁻¹ : ℝ) : ℂ) * scsBoxSubF x p ry rz a q' p'.1 (p'.2 / p'.1) *
              Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * p'.1 + η * (p'.2 / p'.1) : ℝ) : ℂ)) := by
          filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hy] with p' hp'
          dsimp only [Function.uncurry, K_yv]
          rw [if_pos (by have hp1 : 1 / 2 * B_r < p'.1 := hp'; linarith)]
        refine ContinuousAt.congr ?_ hev.symm
        have hp1_ne : y ≠ 0 := by linarith
        have hdiv : ContinuousAt (fun p' : ℝ × ℝ => p'.2 / p'.1) (y, v) := continuousAt_snd.div continuousAt_fst hp1_ne
        have h1 : ContinuousAt (fun p' : ℝ × ℝ => ((p'.1⁻¹ : ℝ) : ℂ)) (y, v) :=
          Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.inv₀ hp1_ne)
        have h2 : ContinuousAt (fun p' : ℝ × ℝ => scsBoxSubF x p ry rz a q' p'.1 (p'.2 / p'.1)) (y, v) := by
          unfold scsBoxSubF
          have ha1 : ContinuousAt (fun p' : ℝ × ℝ => scsSubW ry (p'.1 / (scsSubCenter ry * p.B))) (y, v) :=
            (scsSubW_contDiff ry).continuous.continuousAt.comp (continuousAt_fst.div_const _)
          have ha2 : ContinuousAt (fun p' : ℝ × ℝ => scsSubW rz ((p'.2 / p'.1) / (scsSubCenter rz * p.C))) (y, v) :=
            (scsSubW_contDiff rz).continuous.continuousAt.comp (hdiv.div_const _)
          have ha3 : ContinuousAt (fun p' : ℝ × ℝ => scsCutP p.P ((a : ℝ) * p'.1 * (p'.2 / p'.1) / p.Z₀)) (y, v) :=
            (scsCutP_contDiff p.P).continuous.continuousAt.comp (((continuousAt_const.mul continuousAt_fst).mul hdiv).div_const _)
          have ha4 : ContinuousAt (fun p' : ℝ × ℝ =>
              if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * p'.1 * (p'.2 / p'.1) / ((q' : ℝ) * Real.sqrt x)) else 1) (y, v) := by
            cases p.isSum2
            · simpa using continuousAt_const
            · simpa [Function.comp_def] using scsDyadStep_contDiff.continuous.continuousAt.comp
                (((continuousAt_const.mul continuousAt_fst).mul hdiv).div_const _)
          exact Complex.continuous_ofReal.continuousAt.comp (((ha1.mul ha2).mul ha3).mul ha4)
        have h3 : ContinuousAt (fun p' : ℝ × ℝ =>
            Complex.exp (-2 * (Real.pi : ℂ) * I * ((ξ * p'.1 + η * (p'.2 / p'.1) : ℝ) : ℂ))) (y, v) :=
          Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_const.mul continuousAt_fst).add (continuousAt_const.mul hdiv))))
        exact (h1.mul h2).mul h3
      · have hev : Function.uncurry K_yv =ᶠ[𝓝 (y, v)] fun _ => (0 : ℂ) := by
          filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (by linarith : y < 3 / 4 * B_r)] with p' hp'
          exact hKyv_supp p'.1 p'.2 (Or.inl fun h => not_lt.mpr h.1 (Set.mem_Iio.mp hp'))
        exact continuousAt_const.congr hev.symm
    have hKyv_int : Integrable (Function.uncurry K_yv) (volume.prod volume) :=
      hKyv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc) fun p' hp' => by
          by_contra hnot; apply hp'
          rw [Set.mem_prod, not_and_or] at hnot
          exact hKyv_supp p'.1 p'.2 hnot)
    rw [MeasureTheory.integral_integral_swap hKyv_int]
    -- Restrict `v` to `[9/16 B_r C_r, 16/9 B_r C_r]` and substitute `y = B_r * u` inside!
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r))
    · rw [Set.indicator_of_mem hv]
      have hsub_y := Measure.integral_comp_mul_left (g := fun y : ℝ => K_yv y v) B_r
      have h1 : (∫ u : ℝ, K_yv (B_r * u) v) = B_r⁻¹ • ∫ y : ℝ, K_yv y v := by
        simpa [abs_of_pos hBr_pos] using hsub_y
      calc (∫ y : ℝ, K_yv y v) = ((B_r : ℝ) : ℂ) * (B_r⁻¹ • ∫ y : ℝ, K_yv y v) := by
            rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hBr_pos.ne', Complex.ofReal_one, one_mul]
        _ = ((B_r : ℝ) : ℂ) * ∫ u : ℝ, K_yv (B_r * u) v := by rw [← h1]
        _ = ∫ u : ℝ, ((B_r : ℝ) : ℂ) * K_yv (B_r * u) v := (integral_const_mul _ _).symm
        _ = ∫ u : ℝ, tailV v *
              (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
                Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))) := by
            refine integral_congr_ae (Eventually.of_forall fun u => ?_)
            by_cases hu : u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3)
            · have hu_pos : 0 < u := by linarith [hu.1]
              have hBu_pos : 0 < B_r * u := mul_pos hBr_pos hu_pos
              dsimp only [K_yv]; rw [ite_eq_left hBu_pos]
              have hsp := hF_split (y := B_r * u) (v := v) hBu_pos
              rw [mul_assoc, hsp]
              have ha1 : B_r * u / B_r = u := mul_div_cancel_left₀ u hBr_pos.ne'
              have ha2 : v / (B_r * u * C_r) = (v / (B_r * C_r)) / u := by field_simp [hBr_pos.ne', hCr_pos.ne', hu_pos.ne']
              have ha3 : (-2 * Real.pi * ξ) * (B_r * u) + (-2 * Real.pi * η * v) / (B_r * u) =
                  (-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u := by field_simp [hBr_pos.ne', hu_pos.ne']
              have ha4 : (B_r : ℝ) * (B_r * u)⁻¹ = u⁻¹ := by field_simp [hBr_pos.ne', hu_pos.ne']
              rw [ha1, ha2, ha3]
              let E_term : ℂ := ((scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
                Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))
              rw [← mul_assoc]
              calc ((B_r : ℝ) : ℂ) * (((B_r * u)⁻¹ : ℝ) : ℂ) * (tailV v * E_term)
                  = tailV v * ((((B_r : ℝ) * (B_r * u)⁻¹ : ℝ) : ℂ) * E_term) := by push_cast; ring
                _ = tailV v * (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
                      Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))) := by
                    rw [ha4]; dsimp only [E_term]; push_cast; ring
            · have h0r : scsSubW ry u = 0 := scsSubW_zero_of_not_mem ry hu
              have h0l : K_yv (B_r * u) v = 0 := hKyv_supp (B_r * u) v (Or.inl fun hmem => hu
                ⟨by nlinarith [hmem.1, hBr_pos], by nlinarith [hmem.2, hBr_pos]⟩)
              dsimp only
              rw [h0l, mul_zero, h0r, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul, mul_zero]
        _ = tailV v * ∫ u : ℝ,
              (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
                Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))) :=
            integral_const_mul _ _
    · rw [Set.indicator_of_notMem hv]
      dsimp only
      have : (fun y : ℝ => K_yv y v) = fun _ => 0 := funext fun y => hKyv_supp y v (Or.inr hv)
      rw [this, integral_zero]
  rw [hcov]
  -- Step 2: Bound the inner `u`-integral for EVERY `v ∈ [9/16 B_r C_r, 16/9 B_r C_r]` by `C_K * M_g * (F₀ / 2)^(-K)`!
  have hinner_bd : ∀ v ∈ Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r)),
      ‖∫ u : ℝ,
          (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
            Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ)))‖ ≤
        C_K * M_g * (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ)) := fun v hv => by
    set v₀ : ℝ := v / (B_r * C_r)
    have hv₀_mem : v₀ ∈ Set.Icc (9 / 16 : ℝ) (16 / 9) := by
      dsimp only [v₀]
      exact ⟨(le_div_iff₀ (mul_pos hBr_pos hCr_pos)).mpr (by linarith [hv.1]),
        (div_le_iff₀ (mul_pos hBr_pos hCr_pos)).mpr (by linarith [hv.2])⟩
    set a_v : ℝ := max (3 / 4 : ℝ) (3 / 4 * v₀)
    set b_v : ℝ := min (4 / 3 : ℝ) (4 / 3 * v₀)
    let g_v : ℝ → ℂ := fun u => ((u⁻¹ * scsSubW ry u * scsSubW rz (v₀ / u) : ℝ) : ℂ)
    set A_p : ℝ := -2 * Real.pi * ξ * B_r
    set B_p : ℝ := -2 * Real.pi * η * v / B_r
    have hgv_supp : Function.support g_v ⊆ Set.Icc a_v b_v := fun u hu => by
      have hu1 : u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
        by_contra hnot; apply hu; dsimp only [g_v]; rw [scsSubW_zero_of_not_mem ry hnot, mul_zero, zero_mul, Complex.ofReal_zero]
      have hu_pos : 0 < u := by linarith [hu1.1]
      have hu2 : v₀ / u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
        by_contra hnot; apply hu; dsimp only [g_v]; rw [scsSubW_zero_of_not_mem rz hnot, mul_zero, Complex.ofReal_zero]
      refine ⟨max_le hu1.1 ?_, le_min hu1.2 ?_⟩
      · have h1 := (div_le_iff₀ hu_pos).mp hu2.2; linarith
      · have h2 := (le_div_iff₀ hu_pos).mp hu2.1; linarith
    by_cases hab : a_v ≤ b_v
    · have ha_ge : (3 / 4 : ℝ) ≤ a_v := le_max_left _ _
      have hb_le : b_v ≤ 4 / 3 := min_le_left _ _
      have hint_eq : (∫ u : ℝ, g_v u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ))) =
          ∫ u in a_v..b_v, g_v u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Set.Icc a_v b_v
        · rw [Set.indicator_of_mem hu]
        · dsimp only; rw [Set.indicator_of_notMem hu, show g_v u = 0 by by_contra hne; exact hu (hgv_supp hne), zero_mul]
      rw [hint_eq]
      have hgv_sm : ContDiff ℝ ∞ g_v := by
        rw [contDiff_iff_contDiffAt]; intro u
        by_cases hu : (1 / 2 : ℝ) < u
        · have hu_ne : u ≠ 0 := by linarith
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp u
            (((contDiffAt_id.inv hu_ne).mul (scsSubW_contDiff ry).contDiffAt).mul
              ((scsSubW_contDiff rz).contDiffAt.comp u (contDiffAt_const.div contDiffAt_id hu_ne)))
        · have hev : g_v =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
            filter_upwards [Iio_mem_nhds (by linarith : u < 3 / 4)] with w hw
            dsimp only [g_v]; rw [scsSubW_zero_of_not_mem ry (fun h => not_lt.mpr h.1 (Set.mem_Iio.mp hw)), mul_zero, zero_mul, Complex.ofReal_zero]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hgv_bd : ∀ j ≤ K, ∀ u, ‖iteratedDeriv j g_v u‖ ≤ M_g := fun j hj u => by
        by_cases hu : u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3)
        · have hu_pos : 0 < u := by linarith [hu.1]
          have hreal_sm : ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹ * scsSubW ry t * scsSubW rz (v₀ / t)) u :=
            ((contDiffAt_id.inv hu_pos.ne').mul (scsSubW_contDiff ry).contDiffAt).mul
              ((scsSubW_contDiff rz).contDiffAt.comp u (contDiffAt_const.div contDiffAt_id hu_pos.ne'))
          have hclm : iteratedDeriv j g_v u = ((iteratedDeriv j (fun t : ℝ => t⁻¹ * scsSubW ry t * scsSubW rz (v₀ / t)) u : ℝ) : ℂ) := by
            have hsm_r : ContDiff ℝ ∞ (fun t : ℝ => t⁻¹ * scsSubW ry t * scsSubW rz (v₀ / t)) := by
              rw [contDiff_iff_contDiffAt]; intro w
              by_cases hw : (1 / 2 : ℝ) < w
              · exact ((contDiffAt_id.inv (by linarith [hw] : w ≠ 0)).mul (scsSubW_contDiff ry).contDiffAt).mul
                  ((scsSubW_contDiff rz).contDiffAt.comp w (contDiffAt_const.div contDiffAt_id (by linarith [hw] : w ≠ 0)))
              · have hev : (fun t : ℝ => t⁻¹ * scsSubW ry t * scsSubW rz (v₀ / t)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
                  filter_upwards [Iio_mem_nhds (by linarith : w < 3 / 4)] with t ht
                  rw [scsSubW_zero_of_not_mem ry (fun h => not_lt.mpr h.1 (Set.mem_Iio.mp ht)), mul_zero, zero_mul]
                exact contDiffAt_const.congr_of_eventuallyEq hev
            exact iteratedDeriv_ofReal_smooth j hsm_r u
          rw [hclm, Complex.norm_real, Real.norm_eq_abs]
          have hMs_le : ∀ r ≤ K, ∀ w, |iteratedDeriv r (scsSubW rz) w| ≤ M_sw := fun r hr w => by
            have h1 := hMs r rz w
            have h2 := Finset.single_le_sum (f := Ms) (fun i _ => (hMs_pos i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
            dsimp only [M_sw]; linarith
          have hMs_y : ∀ r ≤ K, ∀ w, |iteratedDeriv r (scsSubW ry) w| ≤ M_sw := fun r hr w => by
            have h1 := hMs r ry w
            have h2 := Finset.single_le_sum (f := Ms) (fun i _ => (hMs_pos i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
            dsimp only [M_sw]; linarith
          have h1_bd : ∀ i ≤ K, |iteratedDeriv i (fun t : ℝ => t⁻¹) u| ≤ C_inv := fun i hi => by
            rw [iteratedDeriv_inv_pos i u hu_pos, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i.factorial : ℝ)),
              abs_of_pos (inv_pos.mpr (pow_pos hu_pos _))]
            have hinv_le : (u ^ (i + 1))⁻¹ ≤ (2 : ℝ) ^ (i + 1) := by
              rw [← inv_pow]
              exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ hu_pos (by norm_num)).mpr (by linarith [hu.1])) _
            have hfac : (i.factorial : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
            have h2le : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hi)
            dsimp only [C_inv]
            calc (i.factorial : ℝ) * (u ^ (i + 1))⁻¹
                ≤ (K.factorial : ℝ) * (2 : ℝ) ^ (i + 1) := mul_le_mul hfac hinv_le (by positivity) (by positivity)
              _ ≤ (K.factorial : ℝ) * (2 : ℝ) ^ (K + 1) := mul_le_mul_of_nonneg_left h2le (by positivity)
          have hcd_inv : ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹) u := contDiffAt_id.inv hu_pos.ne'
          have hcd_wy : ContDiffAt ℝ ∞ (scsSubW ry) u := (scsSubW_contDiff ry).contDiffAt
          have hcd_wz : ContDiffAt ℝ ∞ (fun t : ℝ => scsSubW rz (v₀ / t)) u :=
            (scsSubW_contDiff rz).contDiffAt.comp u (contDiffAt_const.div contDiffAt_id hu_pos.ne')
          -- Two-step Leibniz at `u`!
          have hleib1 : ∀ r ≤ j, |iteratedDeriv r (fun t : ℝ => t⁻¹ * scsSubW ry t) u| ≤ (2 : ℝ) ^ r * (C_inv * M_sw) := fun r hr => by
            have hl := iteratedDeriv_mul (n := r) (x := u)
              (hcd_inv.of_le (WithTop.coe_le_coe.mpr le_top)) (hcd_wy.of_le (WithTop.coe_le_coe.mpr le_top))
            change |iteratedDeriv r ((fun t : ℝ => t⁻¹) * scsSubW ry) u| ≤ _
            rw [hl]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (C_inv * M_sw) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul (h1_bd i (hi_le.trans (hr.trans hj)))
                    (hMs_y (r - i) ((Nat.sub_le r i).trans (hr.trans hj)) u) (abs_nonneg _) (by dsimp only [C_inv]; positivity))
                    (Nat.cast_nonneg _)
              _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * (C_inv * M_sw) := by rw [← Finset.sum_mul]
              _ = (2 : ℝ) ^ r * (C_inv * M_sw) := by
                  have hbin : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = (2 : ℝ) ^ r := by exact_mod_cast Nat.sum_range_choose r
                  rw [hbin]
          have hl2 := iteratedDeriv_mul (n := j) (x := u)
            ((hcd_inv.mul hcd_wy).of_le (WithTop.coe_le_coe.mpr le_top)) (hcd_wz.of_le (WithTop.coe_le_coe.mpr le_top))
          change |iteratedDeriv j ((fun t : ℝ => t⁻¹ * scsSubW ry t) * fun t : ℝ => scsSubW rz (v₀ / t)) u| ≤ _
          rw [hl2]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (((2 : ℝ) ^ K * (C_inv * M_sw)) * (B_K * M_sw)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
                have h2le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (hi_le.trans hj)
                have hA1 : |iteratedDeriv i (fun t : ℝ => t⁻¹ * scsSubW ry t) u| ≤ (2 : ℝ) ^ K * (C_inv * M_sw) :=
                  (hleib1 i hi_le).trans (mul_le_mul_of_nonneg_right h2le (by dsimp only [C_inv]; positivity))
                have hA2 := hBK (j - i) ((Nat.sub_le j i).trans hj) hv₀_mem hu hMsw_pos.le (scsSubW_contDiff rz) hMs_le
                exact mul_le_mul_of_nonneg_left (mul_le_mul hA1 hA2 (abs_nonneg _) (by dsimp only [C_inv]; positivity))
                  (Nat.cast_nonneg _)
            _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (((2 : ℝ) ^ K * (C_inv * M_sw)) * (B_K * M_sw)) := by
                rw [← Finset.sum_mul]
            _ = (2 : ℝ) ^ j * (((2 : ℝ) ^ K * (C_inv * M_sw)) * (B_K * M_sw)) := by
                have hbin : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
                rw [hbin]
            _ ≤ (2 : ℝ) ^ K * (((2 : ℝ) ^ K * (C_inv * M_sw)) * (B_K * M_sw)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by dsimp only [C_inv]; positivity)
            _ ≤ M_g := by
                dsimp only [M_g]; rw [show (2 : ℝ) ^ (2 * K) = (2 : ℝ) ^ K * (2 : ℝ) ^ K by rw [two_mul, pow_add]]
                linarith [show (2 : ℝ) ^ K * (((2 : ℝ) ^ K * (C_inv * M_sw)) * (B_K * M_sw)) =
                  (2 : ℝ) ^ K * (2 : ℝ) ^ K * C_inv * M_sw * (B_K * M_sw) by ring]
        · have hev : g_v =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
            have hhor : u < 3 / 4 ∨ 4 / 3 < u := by simp only [Set.mem_Icc, not_and_or, not_le] at hu; exact hu
            rcases hhor with hlo | hhi
            · filter_upwards [Iio_mem_nhds hlo] with w hw
              dsimp only [g_v]; rw [scsSubW_zero_of_not_mem ry (fun h => not_lt.mpr h.1 (Set.mem_Iio.mp hw)), mul_zero, zero_mul, Complex.ofReal_zero]
            · filter_upwards [Ioi_mem_nhds hhi] with w hw
              dsimp only [g_v]; rw [scsSubW_zero_of_not_mem ry (fun h => not_lt.mpr h.2 (Set.mem_Ioi.mp hw)), mul_zero, zero_mul, Complex.ofReal_zero]
          rw [hev.iteratedDeriv_eq j]
          have hz : ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun _ : ℝ => (0 : ℂ)) t = 0 := fun r => by
            induction r with
            | zero => intro _; simp
            | succ r' ihr => intro t; rw [iteratedDeriv_succ, show iteratedDeriv r' (fun _ : ℝ => (0 : ℂ)) = fun _ => 0 from funext ihr, deriv_const]
          rw [hz j u, norm_zero]; exact hMg_pos.le
      -- Compute `|A_p|`, `|B_p|`, lower bound `M_ab ≥ F₀ / 2 ≥ 1`, and verify `|A_p - B_p / u^2| ≥ M_ab / 4`!
      set M_ab : ℝ := max |A_p| |B_p|
      have hsk_R : |(sk : ℝ)| = 1 := by exact_mod_cast hsk
      have hsl_R : |(sl : ℝ)| = 1 := by exact_mod_cast hsl
      have hAp_abs : |A_p| = 2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ)) := by
        dsimp only [A_p, ξ]; rw [Int.cast_mul, Int.cast_natCast]
        have : -2 * Real.pi * ((sk : ℝ) * (k : ℝ) / (q' : ℝ)) * B_r = (- (sk : ℝ)) * (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) := by ring
        rw [this, abs_mul, abs_neg, hsk_R, one_mul, abs_of_nonneg (by positivity)]
      have hBp_abs : |B_p| = 2 * Real.pi * ((l : ℝ) * C_r / (q' : ℝ)) * v₀ := by
        dsimp only [B_p, η, v₀]; rw [Int.cast_mul, Int.cast_natCast]
        have : -2 * Real.pi * ((sl : ℝ) * (l : ℝ) / (q' : ℝ)) * v / B_r =
            (- (sl : ℝ)) * (2 * Real.pi * ((l : ℝ) * C_r / (q' : ℝ)) * (v / (B_r * C_r))) := by
          field_simp [hBr_pos.ne', hCr_pos.ne', hq'_pos.ne']
        have hv0 : 0 ≤ v / (B_r * C_r) := div_nonneg (by nlinarith [hv.1, hBr_pos, hCr_pos]) (mul_pos hBr_pos hCr_pos).le
        rw [this, abs_mul, abs_neg, hsl_R, one_mul, abs_of_nonneg (by positivity)]
      have hMab_ge : F₀ / 2 ≤ M_ab := by
        have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h1 : K_r * B_r / p.Q₀ / 2 ≤ |A_p| := by
          rw [hAp_abs]
          have hq_inv : 1 / (2 * p.Q₀) ≤ 1 / (q' : ℝ) := div_le_div_of_nonneg_left zero_le_one hq'_pos hq'_hi
          calc K_r * B_r / p.Q₀ / 2 = 1 * (K_r * B_r * (1 / (2 * p.Q₀))) := by ring
            _ ≤ (2 * Real.pi * (3 / 4)) * (K_r * B_r * (1 / (2 * p.Q₀))) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
            _ = 2 * Real.pi * ((3 / 4 * K_r) * B_r * (1 / (2 * p.Q₀))) := by ring
            _ ≤ 2 * Real.pi * ((k : ℝ) * B_r * (1 / (q' : ℝ))) := by gcongr; exact hk_mem.1
            _ = 2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ)) := by ring
        have h2 : L_r * C_r / p.Q₀ / 2 ≤ |B_p| := by
          rw [hBp_abs]
          have hq_inv : 1 / (2 * p.Q₀) ≤ 1 / (q' : ℝ) := div_le_div_of_nonneg_left zero_le_one hq'_pos hq'_hi
          calc L_r * C_r / p.Q₀ / 2 = 1 * (L_r * C_r * (1 / (2 * p.Q₀))) := by ring
            _ ≤ (2 * Real.pi * (3 / 4) * (9 / 16)) * (L_r * C_r * (1 / (2 * p.Q₀))) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
            _ = 2 * Real.pi * ((3 / 4 * L_r) * C_r * (1 / (2 * p.Q₀))) * (9 / 16) := by ring
            _ ≤ 2 * Real.pi * ((l : ℝ) * C_r * (1 / (q' : ℝ))) * v₀ := by gcongr; exact hl_mem.1; exact hv₀_mem.1
            _ = 2 * Real.pi * ((l : ℝ) * C_r / (q' : ℝ)) * v₀ := by ring
        dsimp only [F₀, M_ab]
        have hmax_div : max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀) / 2 =
            max (K_r * B_r / p.Q₀ / 2) (L_r * C_r / p.Q₀ / 2) := by
          rcases le_total (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀) with h | h
          · rw [max_eq_right h, max_eq_right (by linarith)]
          · rw [max_eq_left h, max_eq_left (by linarith)]
        rw [hmax_div]
        exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
      have hMab_ge1 : 1 ≤ M_ab := by linarith
      have hlb : ∀ u ∈ Set.Icc a_v b_v, M_ab / 4 ≤ |A_p - B_p / u ^ 2| := fun u hu => by
        have hu1 : u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := ⟨ha_ge.trans hu.1, hu.2.trans hb_le⟩
        have hu_pos : 0 < u := by linarith [hu1.1]
        have hv0u_lo : (3 / 4 : ℝ) ≤ v₀ / u := by
          rw [le_div_iff₀ hu_pos]; have h := hu.2.trans (min_le_right _ _); linarith
        have hv0u_hi : v₀ / u ≤ 4 / 3 := by
          rw [div_le_iff₀ hu_pos]; have h := (le_max_right _ _).trans hu.1; linarith
        have hu2_lo : (9 / 16 : ℝ) ≤ u ^ 2 := by nlinarith [hu1.1]
        have hu2_hi : u ^ 2 ≤ 16 / 9 := by nlinarith [hu1.2]
        have hv0_u2_lo : (9 / 16 : ℝ) ≤ v₀ / u ^ 2 := by
          rw [show v₀ / u ^ 2 = (v₀ / u) / u by ring]
          calc (9 / 16 : ℝ) = (3 / 4 : ℝ) / (4 / 3) := by norm_num
            _ ≤ (3 / 4 : ℝ) / u := div_le_div_of_nonneg_left (by norm_num) hu_pos hu1.2
            _ ≤ (v₀ / u) / u := div_le_div_of_nonneg_right hv0u_lo hu_pos.le
        have hv0_u2_hi : v₀ / u ^ 2 ≤ 16 / 9 := by
          rw [show v₀ / u ^ 2 = (v₀ / u) / u by ring]
          calc (v₀ / u) / u ≤ (4 / 3 : ℝ) / u := div_le_div_of_nonneg_right hv0u_hi hu_pos.le
            _ ≤ (4 / 3 : ℝ) / (3 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu1.1
            _ = 16 / 9 := by norm_num
        have hrat_lo : (81 / 256 : ℝ) * T₀' * |A_p| ≤ |B_p| / u ^ 2 := by
          rw [hAp_abs, hBp_abs]
          have hlk : (9 / 16 : ℝ) * (L_r / K_r) ≤ (l : ℝ) / (k : ℝ) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [hk_mem.1]
            calc (9 / 16 : ℝ) * (L_r / K_r) = (3 / 4 * L_r) / (4 / 3 * K_r) := by ring
              _ ≤ (l : ℝ) / (k : ℝ) := div_le_div₀ (by positivity) hl_mem.1 hk_pos hk_mem.2
          have hrew1 : 2 * Real.pi * ((l : ℝ) * C_r / (q' : ℝ)) * v₀ / u ^ 2 =
              (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) * (((l : ℝ) / (k : ℝ)) * (C_r / B_r)) * (v₀ / u ^ 2) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [hk_mem.1]
            field_simp [hk_pos.ne', hBr_pos.ne', hq'_pos.ne', hu_pos.ne']
          have hrew2 : (81 / 256 : ℝ) * T₀' * (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) =
              (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) * (((9 / 16 : ℝ) * (L_r / K_r)) * (C_r / B_r)) * (9 / 16) := by
            dsimp only [T₀']; field_simp [hKr_pos.ne', hBr_pos.ne']; ring
          rw [hrew1, hrew2]; gcongr
        have hrat_hi : |B_p| / u ^ 2 ≤ (256 / 81 : ℝ) * T₀' * |A_p| := by
          rw [hAp_abs, hBp_abs]
          have hlk : (l : ℝ) / (k : ℝ) ≤ (16 / 9 : ℝ) * (L_r / K_r) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [hk_mem.1]
            calc (l : ℝ) / (k : ℝ) ≤ (4 / 3 * L_r) / (3 / 4 * K_r) :=
                  div_le_div₀ (by positivity) hl_mem.2 (by positivity) hk_mem.1
              _ = (16 / 9 : ℝ) * (L_r / K_r) := by ring
          have hrew1 : 2 * Real.pi * ((l : ℝ) * C_r / (q' : ℝ)) * v₀ / u ^ 2 =
              (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) * (((l : ℝ) / (k : ℝ)) * (C_r / B_r)) * (v₀ / u ^ 2) := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith [hk_mem.1]
            field_simp [hk_pos.ne', hBr_pos.ne', hq'_pos.ne', hu_pos.ne']
          have hrew2 : (256 / 81 : ℝ) * T₀' * (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) =
              (2 * Real.pi * ((k : ℝ) * B_r / (q' : ℝ))) * (((16 / 9 : ℝ) * (L_r / K_r)) * (C_r / B_r)) * (16 / 9) := by
            dsimp only [T₀']; field_simp [hKr_pos.ne', hBr_pos.ne']; ring
          rw [hrew1, hrew2]; gcongr
        rcases hnonstat with hopp | hTlo | hThi
        · -- Case A: `sk * sl = -1` ⇒ `A_p` and `-B_p` have the SAME sign, so `|A_p - B_p / u^2| = |A_p| + |B_p| / u^2`!
          have hsgn_neg : (sk : ℝ) * (sl : ℝ) = -1 := by exact_mod_cast hopp
          have hprod_neg : A_p * B_p ≤ 0 := by
            dsimp only [A_p, B_p, ξ, η]; rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
            have hrew : (-2 * Real.pi * ((sk : ℝ) * (k : ℝ) / (q' : ℝ)) * B_r) *
                (-2 * Real.pi * ((sl : ℝ) * (l : ℝ) / (q' : ℝ)) * v / B_r) =
                ((sk : ℝ) * (sl : ℝ)) * (4 * Real.pi ^ 2 * (k : ℝ) * (l : ℝ) * v / (q' : ℝ) ^ 2) := by
              field_simp [hBr_pos.ne', hq'_pos.ne']; ring
            rw [hrew, hsgn_neg]
            have hnn_num : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) * (l : ℝ) * v / (q' : ℝ) ^ 2 := by
              have hv0 : 0 ≤ v := by nlinarith [hv.1, hBr_pos, hCr_pos]
              positivity
            linarith
          have habs_add : |A_p - B_p / u ^ 2| = |A_p| + |B_p| / u ^ 2 := by
            have h1 : 0 ≤ A_p * (-(B_p / u ^ 2)) := by
              have : A_p * (-(B_p / u ^ 2)) = -(A_p * B_p) / u ^ 2 := by ring
              rw [this]; exact div_nonneg (by linarith) (sq_pos_of_pos hu_pos).le
            have hsame := mul_nonneg_iff.mp h1
            have habs : |A_p + -(B_p / u ^ 2)| = |A_p| + |-(B_p / u ^ 2)| := by
              rcases hsame with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
              · rw [abs_of_nonneg ha0, abs_of_nonneg hb0, abs_of_nonneg (add_nonneg ha0 hb0)]
              · rw [abs_of_nonpos ha0, abs_of_nonpos hb0, abs_of_nonpos (add_nonpos ha0 hb0), neg_add]
            rw [sub_eq_add_neg, habs, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
          rw [habs_add]
          have hB_div : (9 / 16 : ℝ) * |B_p| ≤ |B_p| / u ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]; nlinarith [hu2_hi, abs_nonneg B_p]
          have hA_le : M_ab / 4 ≤ |A_p| + |B_p| / u ^ 2 := by
            dsimp only [M_ab]
            rcases le_total |A_p| |B_p| with h | h
            · rw [max_eq_right h]; linarith [abs_nonneg A_p, abs_nonneg B_p]
            · rw [max_eq_left h]; linarith [abs_nonneg A_p, abs_nonneg B_p]
          exact hA_le
        · -- Case B: `T₀' < 1 / 6` ⇒ `|B_p| / u^2 ≤ (128/243) |A_p|` AND `|B_p| ≤ |A_p|`!
          have h1 : |B_p| / u ^ 2 ≤ (128 / 243 : ℝ) * |A_p| :=
            hrat_hi.trans (by nlinarith [hTlo, abs_nonneg A_p])
          have hB_le_A : |B_p| ≤ |A_p| := by
            have h2 := (div_le_iff₀ (sq_pos_of_pos hu_pos)).mp h1
            nlinarith [hu2_hi, abs_nonneg A_p]
          have hM_eq : M_ab = |A_p| := max_eq_left hB_le_A
          have hrev : |A_p| - |B_p| / u ^ 2 ≤ |A_p - B_p / u ^ 2| := by
            have h := abs_sub_abs_le_abs_sub A_p (B_p / u ^ 2)
            rw [abs_div, abs_of_pos (sq_pos_of_pos hu_pos)] at h; exact h
          rw [hM_eq]; linarith
        · -- Case C: `6 < T₀'` ⇒ `|B_p| / u^2 ≥ (243/128) |A_p|` AND `|A_p| ≤ |B_p|`!
          have h1 : (243 / 128 : ℝ) * |A_p| ≤ |B_p| / u ^ 2 :=
            (by nlinarith [hThi, abs_nonneg A_p] : (243 / 128 : ℝ) * |A_p| ≤ (81 / 256 : ℝ) * T₀' * |A_p|).trans hrat_lo
          have hA_le_B : |A_p| ≤ |B_p| := by
            have h2 := (le_div_iff₀ (sq_pos_of_pos hu_pos)).mp h1
            nlinarith [hu2_lo, abs_nonneg A_p, abs_nonneg B_p]
          have hM_eq : M_ab = |B_p| := max_eq_right hA_le_B
          have hrev : |B_p| / u ^ 2 - |A_p| ≤ |A_p - B_p / u ^ 2| := by
            have h := abs_sub_abs_le_abs_sub (B_p / u ^ 2) A_p
            rw [abs_sub_comm, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)] at h; exact h
          have hB_div : (9 / 16 : ℝ) * |B_p| ≤ |B_p| / u ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]; nlinarith [hu2_hi, abs_nonneg B_p]
          rw [hM_eq]; linarith
      have hibp_bd := hCK ha_ge hab hb_le hMg_pos.le hMab_ge1 hlb hgv_sm hgv_supp hgv_bd
      refine hibp_bd.trans ?_
      have hpow_le : M_ab ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ)) := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        have h1 : (F₀ / 2) ^ K ≤ M_ab ^ K := pow_le_pow_left₀ (by positivity) hMab_ge K
        calc (M_ab ^ K)⁻¹ ≤ ((F₀ / 2) ^ K)⁻¹ := inv_anti₀ (by positivity) h1
          _ = (2 : ℝ) ^ K * (F₀ ^ K)⁻¹ := by rw [div_pow, inv_div]; ring
      calc C_K * M_g * M_ab ^ (-(K : ℤ)) ≤ C_K * M_g * ((2 : ℝ) ^ K * F₀ ^ (-(K : ℤ))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C_K * M_g * (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ)) := by ring
    · -- `b_v < a_v` ⇒ `g_v ≡ 0` identically!
      have hzero : ∀ u : ℝ, g_v u = 0 := fun u => by
        by_contra hne
        have hmem := hgv_supp hne
        exact hab (hmem.1.trans hmem.2)
      have : (∫ u : ℝ, g_v u * Complex.exp (I * ((A_p * u + B_p / u : ℝ) : ℂ))) = 0 := by
        simp only [hzero, zero_mul, integral_zero]
      rw [this, norm_zero]; positivity
  -- Step 3: Integrate `hinner_bd` over `v ∈ [9/16 B_r C_r, 16/9 B_r C_r]` (length `≤ 2 B_r C_r`)!
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmeas : MeasurableSet (Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r))) := measurableSet_Icc
  have hbd_const : ∀ v ∈ Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r)),
      ‖tailV v * ∫ u : ℝ,
          (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
            Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ)))‖ ≤
        C_K * M_g * (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ)) := fun v hv => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (htailV_le1 v)).trans (hinner_bd v hv)
  have hle_int : (∫ v in Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r)),
      ‖tailV v * ∫ u : ℝ,
          (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
            Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ)))‖) ≤
      ∫ _v in Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r)), (C_K * M_g * (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ))) := by
    refine setIntegral_mono_on ?_ continuousOn_const.integrableOn_Icc hmeas hbd_const
    -- Integrability of `v ↦ ‖...‖` on compact `Icc`: bounded + continuous (or AEStronglyMeasurable)!
    have hint_g : Integrable (fun v : ℝ => tailV v * ∫ u : ℝ,
        (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
          Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))))
        (volume.restrict (Set.Icc (9 / 16 * (B_r * C_r)) (16 / 9 * (B_r * C_r)))) := by
      -- Continuous on `Icc` by `continuous_of_dominated` in `u` on `[3/4, 4/3]`!
      have htail_cont : Continuous tailV := by
        unfold tailV
        have h1 : Continuous (fun v : ℝ => scsCutP p.P ((a : ℝ) * v / p.Z₀)) :=
          (scsCutP_contDiff p.P).continuous.comp ((continuous_const.mul continuous_id).div_const _)
        have h2 : Continuous (fun v : ℝ =>
            if p.isSum2 then scsDyadStep (2 * ((p.j * a : ℕ) : ℝ) * v / ((q' : ℝ) * Real.sqrt x)) else 1) := by
          cases p.isSum2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact continuous_const
          · simp only [↓reduceIte]
            exact scsDyadStep_contDiff.continuous.comp ((continuous_const.mul continuous_id).div_const _)
        exact Complex.continuous_ofReal.comp (h1.mul h2)
      have hinner_cont : Continuous (fun v : ℝ => ∫ u : ℝ,
          (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
            Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ)))) := by
        have hrew : (fun v : ℝ => ∫ u : ℝ,
            (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
              Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ)))) =
            fun v : ℝ => ∫ u in Set.Icc (3 / 4 : ℝ) (4 / 3),
              (((u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u) : ℝ) : ℂ) *
                Complex.exp (I * (((-2 * Real.pi * ξ * B_r) * u + (-2 * Real.pi * η * v / B_r) / u : ℝ) : ℂ))) := by
          funext v; rw [← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Set.Icc (3 / 4 : ℝ) (4 / 3)
          · rw [Set.indicator_of_mem hu]
          · dsimp only; rw [Set.indicator_of_notMem hu, scsSubW_zero_of_not_mem ry hu, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul]
        rw [hrew]
        refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => (2 : ℝ)) ?_ ?_ continuousOn_const.integrableOn_Icc ?_
        · intro v
          refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc)
          refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (Complex.continuous_exp.comp_continuousOn ?_)
          · refine ((continuousOn_id.inv₀ fun u hu => by change u ≠ 0; linarith [hu.1]).mul
              (scsSubW_contDiff ry).continuous.continuousOn).mul
              ((scsSubW_contDiff rz).continuous.comp_continuousOn
                (continuousOn_const.div continuousOn_id fun u hu => by change u ≠ 0; linarith [hu.1]))
          · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              ((continuousOn_const.mul continuousOn_id).add
                (continuousOn_const.div continuousOn_id fun u hu => by change u ≠ 0; linarith [hu.1])))
        · intro v; filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hu_pos : 0 < u := by linarith [hu.1]
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hu_pos.le) (scsSubW_nonneg _ _)) (scsSubW_nonneg _ _))]
          calc u⁻¹ * scsSubW ry u * scsSubW rz ((v / (B_r * C_r)) / u)
              ≤ (4 / 3 : ℝ) * 1 * 1 :=
                mul_le_mul (mul_le_mul ((inv_le_comm₀ hu_pos (by norm_num)).mpr (by linarith [hu.1])) (scsSubW_le_one _ _)
                  (scsSubW_nonneg _ _) (by norm_num)) (scsSubW_le_one _ _) (scsSubW_nonneg _ _) (by norm_num)
            _ ≤ 2 := by norm_num
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with u _hu
          refine (Complex.continuous_ofReal.comp
            (continuous_const.mul ((scsSubW_contDiff rz).continuous.comp
              ((continuous_id.div_const _).div_const u)))).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.add (((continuous_const.mul continuous_id).div_const B_r).div_const u)))))
      exact (htail_cont.mul hinner_cont).continuousOn.integrableOn_Icc
    exact hint_g.norm
  refine hle_int.trans ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by nlinarith [hBr_pos, hCr_pos]), smul_eq_mul]
  have hlen : 16 / 9 * (B_r * C_r) - 9 / 16 * (B_r * C_r) ≤ 2 * (B_r * C_r) := by nlinarith [hBr_pos, hCr_pos]
  calc (16 / 9 * (B_r * C_r) - 9 / 16 * (B_r * C_r)) * (C_K * M_g * (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ)))
      ≤ (2 * (B_r * C_r)) * (C_K * M_g * (2 : ℝ) ^ K * F₀ ^ (-(K : ℤ))) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = (2 * C_K * M_g * (2 : ℝ) ^ K) * (B_r * C_r) * F₀ ^ (-(K : ℤ)) := by ring

/-! ### 3. Shell-Level Non-Stationary Killing & Master Frequency Reduction -/

/-- Kills any single `scsShellSum` with `2 * x^(5 * δ₀) < F₀` and `(sk * sl = -1 ∨ T₀' ∉ [1/6, 6])`. -/
theorem scsShellSum_nonstat_le {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 100) :
    ∃ C_ns : ℝ, 0 < C_ns ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {K_d L_d : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3},
        2 ^ 18 ≤ x → 1 ≤ K_d → 1 ≤ L_d →
        K_d * p.B ≤ p.Q₀ * p.P * x ^ (4 * δ₀) → L_d * p.C ≤ p.Q₀ * p.P * x ^ (4 * δ₀) →
        |sk| = 1 → |sl| = 1 →
        let B_r := scsSubCenter ry * p.B
        let C_r := scsSubCenter rz * p.C
        let K_r := scsSubCenter rk * K_d
        let L_r := scsSubCenter rl * L_d
        let T₀' := (L_r * C_r) / (K_r * B_r)
        let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
        2 * x ^ (5 * δ₀) < F₀ → (sk * sl = -1 ∨ T₀' < 1 / 6 ∨ 6 < T₀') →
        ‖scsShellSum x p K_d L_d sk sl ry rz rk rl‖ ≤ C_ns * x ^ ((8 : ℝ) / 9) := by
  set K : ℕ := Nat.ceil (12 / (5 * δ₀)) + 1
  obtain ⟨C_ns, hCns_pos, hns⟩ := scsFhat2D_sub_nonstat_le K
  refine ⟨10 ^ 6 * C_ns, by positivity,
    fun {x h} p {K_d L_d sk sl ry rz rk rl} hx hKd hLd hKB hLC hsk hsl => ?_⟩
  intro B_r C_r K_r L_r T₀' F₀ hF₀_big hnonstat
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hA_pos : 0 < p.A := lt_of_lt_of_le zero_lt_one p.hA_ge
  have hB_ge1 : 1 ≤ p.B := p.hA_ge.trans p.hAB
  have hB_pos : 0 < p.B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hC_ge1 : 1 ≤ p.C := hB_ge1.trans p.hBC
  have hC_pos : 0 < p.C := lt_of_lt_of_le zero_lt_one hC_ge1
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hKr_pos : 0 < K_r := mul_pos (scsSubCenter_pos rk) (by linarith)
  have hLr_pos : 0 < L_r := mul_pos (scsSubCenter_pos rl) (by linarith)
  have hBr_pos : 0 < B_r := mul_pos (scsSubCenter_pos ry) hB_pos
  have hCr_pos : 0 < C_r := mul_pos (scsSubCenter_pos rz) hC_pos
  have hx5d_ge1 : (1 : ℝ) ≤ x ^ (5 * δ₀) := Real.one_le_rpow hx1 (by positivity)
  have hF₀_ge2 : 2 ≤ F₀ := by linarith
  have hF₀_pos : 0 < F₀ := by linarith
  unfold scsShellSum
  refine (norm_sum_le _ _).trans ?_
  have hq'_term : ∀ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
      ‖((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
        ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊2 * K_d⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊,
            ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
              scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ) *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0‖ ≤
      (2 / p.Q₀) * (2 * p.A) * (2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ))) := fun q' hq' => by
    have hq'I := (Finset.mem_filter.mp hq').1
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'I).1
    have hq'_hi : (q' : ℝ) ≤ 2 * p.Q₀ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq'I).2).trans (Nat.floor_le (by positivity))
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    by_cases hq'_lo : p.Q₀ / 2 ≤ (q' : ℝ)
    · have : NeZero q' := ⟨by omega⟩
      have hWq_le : ‖((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        unfold ScsSmoothBoxParams.Wq
        rw [abs_of_nonneg (mul_nonneg (scsDyadW0_nonneg _) (scsHypW_nonneg _))]
        exact (mul_le_mul (scsDyadW0_le_one _) (scsHypW_le_one _) (scsHypW_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hq2_norm : ‖((q' : ℂ) ^ 2)⁻¹‖ = ((q' : ℝ) ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow, Complex.norm_natCast]
      have ha_term : ∀ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc 1 ⌊2 * K_d⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊,
              ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
                scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ) *
              scsFhat2D (scsBoxSubF x p ry rz a q')
                (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
              if hq' : 0 < q' then
                have : NeZero q' := ⟨hq'.ne'⟩
                kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                  (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
              else 0‖ ≤
          (2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ)) := fun a ha => by
        have haI := (Finset.mem_filter.mp ha).1
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
        have hwa_le : ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsDyadW0_nonneg _)]
          exact scsDyadW0_le_one _
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hwa_le).trans ?_
        refine (norm_sum_le _ _).trans ?_
        have hk_term : ∀ k ∈ Finset.Icc 1 ⌊2 * K_d⌋₊,
            ‖∑ l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊,
              ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
                scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ) *
              scsFhat2D (scsBoxSubF x p ry rz a q')
                (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
              if hq' : 0 < q' then
                have : NeZero q' := ⟨hq'.ne'⟩
                kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                  (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
              else 0‖ ≤
            (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ)) := fun k _ => by
          refine (norm_sum_le _ _).trans ?_
          have hl_term : ∀ l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊,
              ‖((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
                scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ) *
              scsFhat2D (scsBoxSubF x p ry rz a q')
                (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
              if hq' : 0 < q' then
                have : NeZero q' := ⟨hq'.ne'⟩
                kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                  (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
              else 0‖ ≤
              C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ) := fun l _ => by
            rw [dite_eq_left (by omega : 0 < q')]
            by_cases hk_mem : (k : ℝ) ∈ Set.Icc (3 / 4 * K_r) (4 / 3 * K_r)
            · by_cases hl_mem : (l : ℝ) ∈ Set.Icc (3 / 4 * L_r) (4 / 3 * L_r)
              · have hw_le : ‖((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
                    scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ)‖ ≤ 1 := by
                  rw [Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg (mul_nonneg (scsSubW_nonneg _ _) (scsSubW_nonneg _ _))]
                  exact (mul_le_mul (scsSubW_le_one _ _) (scsSubW_le_one _ _) (scsSubW_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
                have hf_le := hns p hx ha1 hq'1 hq'_lo hq'_hi hKd hLd hsk hsl hk_mem hl_mem hF₀_ge2 hnonstat
                have hkl_le : ‖kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                    (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))‖ ≤ (q' : ℝ) :=
                  norm_kloostermanSum_le_self _ _
                rw [norm_mul, norm_mul]
                calc _ ≤ 1 * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ))) * (q' : ℝ) :=
                      mul_le_mul (mul_le_mul hw_le hf_le (norm_nonneg _) zero_le_one) hkl_le (norm_nonneg _) (by positivity)
                  _ = _ := by ring
              · have h0 : scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) = 0 := by
                  refine scsSubW_zero_of_not_mem rl fun hmem => hl_mem ?_
                  exact ⟨((le_div_iff₀ hLr_pos).mp hmem.1).trans_eq (by ring),
                    ((div_le_iff₀ hLr_pos).mp hmem.2).trans_eq (by ring)⟩
                rw [h0, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
                positivity
            · have h0 : scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) = 0 := by
                refine scsSubW_zero_of_not_mem rk fun hmem => hk_mem ?_
                exact ⟨((le_div_iff₀ hKr_pos).mp hmem.1).trans_eq (by ring),
                  ((div_le_iff₀ hKr_pos).mp hmem.2).trans_eq (by ring)⟩
              rw [h0, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
              positivity
          have hcard_l : ((Finset.Icc 1 ⌊2 * L_d⌋₊).card : ℝ) ≤ 2 * L_d := by
            rw [Nat.card_Icc, show ⌊2 * L_d⌋₊ + 1 - 1 = ⌊2 * L_d⌋₊ by omega]
            exact Nat.floor_le (by positivity)
          calc _ ≤ ∑ _l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊, (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ)) :=
                Finset.sum_le_sum hl_term
            _ = ((Finset.Icc 1 ⌊2 * L_d⌋₊).card : ℝ) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_l (by positivity)
        have hcard_k : ((Finset.Icc 1 ⌊2 * K_d⌋₊).card : ℝ) ≤ 2 * K_d := by
          rw [Nat.card_Icc, show ⌊2 * K_d⌋₊ + 1 - 1 = ⌊2 * K_d⌋₊ by omega]
          exact Nat.floor_le (by positivity)
        calc _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊2 * K_d⌋₊, ((2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ))) :=
              Finset.sum_le_sum hk_term
          _ = ((Finset.Icc 1 ⌊2 * K_d⌋₊).card : ℝ) * ((2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * K_d) * ((2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_k (by positivity)
          _ = _ := by ring
      have hcard_a : (((Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q')).card : ℝ) ≤ 2 * p.A := by
        have h1 : ((Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q')).card ≤ (Finset.Icc 1 ⌊2 * p.A⌋₊).card :=
          Finset.card_filter_le _ _
        have h2 : ((Finset.Icc 1 ⌊2 * p.A⌋₊).card : ℝ) ≤ 2 * p.A := by
          rw [Nat.card_Icc, show ⌊2 * p.A⌋₊ + 1 - 1 = ⌊2 * p.A⌋₊ by omega]
          exact Nat.floor_le (by positivity)
        exact (Nat.cast_le.mpr h1).trans h2
      have hsum_a : ‖∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊2 * K_d⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊,
            ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
              scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ) *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0‖ ≤
          (2 * p.A) * ((2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ))) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ha_term).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_a (by positivity)
      have hq_inv : ((q' : ℝ) ^ 2)⁻¹ * (q' : ℝ) ≤ 2 / p.Q₀ := by
        have h1 : ((q' : ℝ) ^ 2)⁻¹ * (q' : ℝ) = (q' : ℝ)⁻¹ := by field_simp [hq'_pos.ne']
        rw [h1, show 2 / p.Q₀ = (p.Q₀ / 2)⁻¹ by field_simp [hQ₀_pos.ne']]
        exact inv_anti₀ (by positivity) hq'_lo
      rw [norm_mul, norm_mul, hq2_norm]
      calc _ ≤ 1 * ((q' : ℝ) ^ 2)⁻¹ * ((2 * p.A) * ((2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)) * (q' : ℝ)))) :=
            mul_le_mul (mul_le_mul hWq_le le_rfl (by positivity) zero_le_one) hsum_a (norm_nonneg _) (by positivity)
        _ = (((q' : ℝ) ^ 2)⁻¹ * (q' : ℝ)) * ((2 * p.A) * (2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)))) := by ring
        _ ≤ (2 / p.Q₀) * ((2 * p.A) * (2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)))) :=
            mul_le_mul_of_nonneg_right hq_inv (by positivity)
        _ = _ := by ring
    · push Not at hq'_lo
      have h0 : p.Wq ((q' : ℝ) / p.Q₀) = 0 := by
        unfold ScsSmoothBoxParams.Wq
        have hlt : (q' : ℝ) / p.Q₀ ≤ 1 / 2 := (div_le_iff₀ hQ₀_pos).mpr (by linarith)
        rw [scsDyadW0_zero_of_le_half hlt, zero_mul]
      rw [h0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
      positivity
  have hcard_q : (((Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j)).card : ℝ) ≤ 2 * p.Q₀ := by
    have h1 : ((Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j)).card ≤
        (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).card := Finset.card_filter_le _ _
    have h2 : ((Finset.Icc 1 ⌊2 * p.Q₀⌋₊).card : ℝ) ≤ 2 * p.Q₀ := by
      rw [Nat.card_Icc, show ⌊2 * p.Q₀⌋₊ + 1 - 1 = ⌊2 * p.Q₀⌋₊ by omega]
      exact Nat.floor_le (by positivity)
    exact (Nat.cast_le.mpr h1).trans h2
  have hsum_q : (∑ q' ∈ (Finset.Icc 1 ⌊2 * p.Q₀⌋₊).filter (fun q' => q'.Coprime p.h₁ ∧ q'.Coprime p.j),
      ‖((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
        ∑ a ∈ (Finset.Icc 1 ⌊2 * p.A⌋₊).filter (fun a => a.Coprime q'),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc 1 ⌊2 * K_d⌋₊, ∑ l ∈ Finset.Icc 1 ⌊2 * L_d⌋₊,
            ((scsSubW rk ((k : ℝ) / (scsSubCenter rk * K_d)) *
              scsSubW rl ((l : ℝ) / (scsSubCenter rl * L_d)) : ℝ) : ℂ) *
            scsFhat2D (scsBoxSubF x p ry rz a q')
              (((sk * (k : ℤ) : ℤ) : ℝ) / (q' : ℝ)) (((sl * (l : ℤ) : ℤ) : ℝ) / (q' : ℝ)) *
            if hq' : 0 < q' then
              have : NeZero q' := ⟨hq'.ne'⟩
              kloostermanSum q' ((sk * (k : ℤ) : ℤ) : ZMod q')
                (-(((sl * (l : ℤ) : ℤ) : ZMod q') * (p.h₁ : ZMod q') * (((p.j * a : ℕ) : ZMod q')⁻¹)))
            else 0‖) ≤
      (2 * p.Q₀) * ((2 / p.Q₀) * (2 * p.A) * (2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)))) := by
    refine (Finset.sum_le_sum hq'_term).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_q (by positivity)
  have hclean : (2 * p.Q₀) * ((2 / p.Q₀) * (2 * p.A) * (2 * K_d) * (2 * L_d) * (C_ns * (B_r * C_r) * F₀ ^ (-(K : ℤ)))) =
      32 * C_ns * (p.A * B_r * C_r) * K_d * L_d * F₀ ^ (-(K : ℤ)) := by
    field_simp [hQ₀_pos.ne']; ring
  have hABC_x : p.A * B_r * C_r ≤ 64 * x := by
    have hgj1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
    have h1 : p.A * p.B * p.C ≤ 16 * x :=
      p.hABC_hi.trans (mul_le_mul_of_nonneg_left (div_le_self hx_pos.le hgj1) (by norm_num))
    have hBr_le : B_r ≤ 2 * p.B := mul_le_mul_of_nonneg_right ((scsSubCenter_le ry).trans (by norm_num)) hB_pos.le
    have hCr_le : C_r ≤ 2 * p.C := mul_le_mul_of_nonneg_right ((scsSubCenter_le rz).trans (by norm_num)) hC_pos.le
    calc p.A * B_r * C_r ≤ p.A * (2 * p.B) * (2 * p.C) := by gcongr
      _ = 4 * (p.A * p.B * p.C) := by ring
      _ ≤ 4 * (16 * x) := by linarith
      _ = 64 * x := by ring
  have hQP4 : p.Q₀ * p.P * x ^ (4 * δ₀) ≤ 8 * x := by
    have hQ₀_le : p.Q₀ ≤ 8 * Real.sqrt x :=
      (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
    have hP_le : p.P * x ^ (4 * δ₀) ≤ Real.sqrt x := by
      unfold ScsSmoothBoxParams.P
      rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc p.Q₀ * p.P * x ^ (4 * δ₀) = p.Q₀ * (p.P * x ^ (4 * δ₀)) := by ring
      _ ≤ (8 * Real.sqrt x) * Real.sqrt x :=
          mul_le_mul hQ₀_le hP_le (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (by positivity)) (by positivity)
      _ = 8 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 8 * x := by rw [Real.mul_self_sqrt hx_pos.le]
  have hKd_le : K_d ≤ 8 * x := (le_mul_of_one_le_right (by linarith) hB_ge1).trans (hKB.trans hQP4)
  have hLd_le : L_d ≤ 8 * x := (le_mul_of_one_le_right (by linarith) hC_ge1).trans (hLC.trans hQP4)
  have hF0_pow : F₀ ^ (-(K : ℤ)) ≤ x ^ (-12 : ℝ) := by
    rw [zpow_neg, zpow_natCast]
    have h1 : (x ^ (5 * δ₀)) ^ K ≤ F₀ ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    have h2 : (F₀ ^ K)⁻¹ ≤ ((x ^ (5 * δ₀)) ^ K)⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : ((x ^ (5 * δ₀)) ^ K)⁻¹ = x ^ (-(K : ℝ) * (5 * δ₀)) := by
      rw [← Real.rpow_natCast (x ^ (5 * δ₀)) K, ← Real.rpow_mul hx_pos.le, ← Real.rpow_neg hx_pos.le]
      congr 1; ring
    have hK_ge : 12 / (5 * δ₀) ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h5d_pos : 0 < 5 * δ₀ := by positivity
    have hK5 : 12 ≤ (K : ℝ) * (5 * δ₀) := (div_le_iff₀ h5d_pos).mp hK_ge
    exact h2.trans (h3 ▸ Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hx_pow : x ^ 3 * x ^ (-12 : ℝ) ≤ x ^ ((8 : ℝ) / 9) := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx_pos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc _ ≤ 32 * C_ns * (p.A * B_r * C_r) * K_d * L_d * F₀ ^ (-(K : ℤ)) := hsum_q.trans_eq hclean
    _ ≤ 32 * C_ns * (64 * x) * (8 * x) * (8 * x) * x ^ (-12 : ℝ) := by gcongr
    _ = 131072 * C_ns * (x ^ 3 * x ^ (-12 : ℝ)) := by ring
    _ ≤ 10 ^ 6 * C_ns * x ^ ((8 : ℝ) / 9) := by gcongr; norm_num

end Bfi47Scs
