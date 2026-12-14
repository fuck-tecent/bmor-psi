import Mathlib

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabFunction

open Set Filter MeasureTheory

open scoped Topology

namespace LiLiuPrereqBuchstab

noncomputable def approx : ℕ → ℝ → ℝ
  | 0, u => 1 / max 1 u
  | n + 1, u =>
      (1 + ∫ t in (2 : ℝ)..max 2 u, approx n (t - 1)) / max 1 u

theorem continuous_approx (n : ℕ) : Continuous (approx n) := by
  have hd : Continuous (fun u : ℝ => max 1 u) := continuous_const.max continuous_id
  have hn : ∀ u : ℝ, max 1 u ≠ 0 := by
    intro u
    have h := le_max_left (1 : ℝ) u
    linarith
  induction n with
  | zero => exact continuous_const.div hd hn
  | succ n ih =>
      have hc : Continuous (fun t : ℝ => approx n (t - 1)) :=
        ih.comp (continuous_id.sub continuous_const)
      have hp : Continuous (fun u : ℝ => ∫ t in (2 : ℝ)..u, approx n (t - 1)) :=
        continuous_iff_continuousAt.mpr
          (fun u => (hc.integral_hasStrictDerivAt 2 u).hasDerivAt.continuousAt)
      exact (continuous_const.add
        (hp.comp (continuous_const.max continuous_id))).div hd hn

theorem approx_succ_eq (n : ℕ) (u : ℝ) (hu : u ≤ (n : ℝ) + 2) :
    approx (n + 1) u = approx n u := by
  induction n generalizing u with
  | zero =>
      have hu' : u ≤ 2 := by simpa using hu
      simp [approx, max_eq_left hu']
  | succ n ih =>
      have hi :
          (∫ t in (2 : ℝ)..max 2 u, approx (n + 1) (t - 1)) =
            ∫ t in (2 : ℝ)..max 2 u, approx n (t - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_max_left (2 : ℝ) u)] at ht
        apply ih
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hm : max 2 u ≤ (n : ℝ) + 3 := by
          apply max_le
          · linarith
          · push_cast at hu
            linarith
        linarith [ht.2]
      simpa only [approx] using congrArg (fun z : ℝ => (1 + z) / max 1 u) hi

theorem approx_eq_of_le {n m : ℕ} (hnm : n ≤ m) (u : ℝ)
    (hu : u ≤ (n : ℝ) + 2) : approx m u = approx n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
      rw [approx_succ_eq m u (by linarith), ih]

noncomputable def buchstab (u : ℝ) : ℝ := approx ⌈u⌉₊ u

theorem buchstab_eq_approx (n : ℕ) (u : ℝ) (hu : u ≤ (n : ℝ) + 2) :
    buchstab u = approx n u := by
  unfold buchstab
  rcases le_total n ⌈u⌉₊ with h | h
  · exact approx_eq_of_le h u hu
  · symm
    apply approx_eq_of_le h
    have hceil : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
    linarith

theorem buchstab_eventuallyEq_approx (n : ℕ) (u : ℝ) (hu : u < (n : ℝ) + 2) :
    buchstab =ᶠ[𝓝 u] approx n := by
  filter_upwards [eventually_lt_nhds hu] with x hx
  exact buchstab_eq_approx n x hx.le

theorem continuous_buchstab : Continuous buchstab := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact (continuous_approx n).continuousAt.congr_of_eventuallyEq
    (buchstab_eventuallyEq_approx n u (by linarith))

theorem continuousOn_buchstab : ContinuousOn buchstab (Ici 1) :=
  continuous_buchstab.continuousOn

theorem buchstab_eq_one_div {u : ℝ} (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) :
    buchstab u = 1 / u := by
  rw [buchstab_eq_approx 0 u (by simpa using hu₂)]
  simp [approx, max_eq_right hu₁]

theorem mul_buchstab_eq_integral {u : ℝ} (hu : 2 ≤ u) :
    u * buchstab u = 1 + ∫ t in (2 : ℝ)..u, buchstab (t - 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have hi :
      (∫ t in (2 : ℝ)..u, approx n (t - 1)) =
        ∫ t in (2 : ℝ)..u, buchstab (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at ht
    exact (buchstab_eq_approx n (t - 1) (by linarith [ht.2])).symm
  have hstage : u ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    push_cast
    linarith
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : u ≠ 0 := by linarith
  rw [buchstab_eq_approx (n + 1) u hstage, approx,
    max_eq_right hu, max_eq_right hu₁, hi]
  field_simp

theorem hasDerivAt_mul_buchstab {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v : ℝ => v * buchstab v) (buchstab (u - 1)) u := by
  have hc : Continuous (fun t : ℝ => buchstab (t - 1)) :=
    continuous_buchstab.comp (continuous_id.sub continuous_const)
  have hd := ((hc.integral_hasStrictDerivAt 2 u).hasDerivAt).const_add 1
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hu] with v hv
  exact mul_buchstab_eq_integral hv.le

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabIntegral

open Set MeasureTheory

namespace LiLiuPrereqBuchstab

theorem hasDerivAt_buchstab_log_primitive {L t : ℝ}
    (ht : 1 < t) (hLt : 2 < L / Real.log t) :
    HasDerivAt
      (fun s : ℝ => -((L / Real.log s) * buchstab (L / Real.log s)) / L)
      (buchstab (L / Real.log t - 1) / (t * (Real.log t) ^ 2)) t := by
  have ht₀ : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hL : L ≠ 0 := by
    have := (lt_div_iff₀ hlog).mp hLt
    nlinarith
  have hd := (hasDerivAt_const t L).div (Real.hasDerivAt_log ht₀) hlog.ne'
  have hc := (((hasDerivAt_mul_buchstab hLt).comp t hd).neg).div_const L
  have he : -(buchstab (L / Real.log t - 1) *
      ((0 * Real.log t - L * t⁻¹) / (Real.log t) ^ 2)) / L =
      buchstab (L / Real.log t - 1) / (t * (Real.log t) ^ 2) := by
    field_simp
    ring
  rw [he] at hc
  exact hc

theorem intervalIntegrable_buchstab_log_kernel {a b : ℝ} (L : ℝ)
    (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => buchstab (L / Real.log t - 1) / (t * (Real.log t) ^ 2))
      volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  have ht₁ : 1 < t := lt_of_lt_of_le ha ht.1
  have ht₀ : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht₁)
  have hl₀ : Real.log t ≠ 0 := (Real.log_pos ht₁).ne'
  have hl : ContinuousAt Real.log t := Real.continuousAt_log ht₀
  have hv : ContinuousAt (fun s : ℝ => L / Real.log s) t :=
    continuousAt_const.div hl hl₀
  exact ((continuous_buchstab.continuousAt.comp (hv.sub continuousAt_const)).div
    (continuousAt_id.mul (hl.pow 2)) (mul_ne_zero ht₀ (pow_ne_zero 2 hl₀))).continuousWithinAt

theorem integral_buchstab_log_kernel {a b L : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hLb : L / Real.log b = 2) :
    (∫ t in a..b, buchstab (L / Real.log t - 1) / (t * (Real.log t) ^ 2)) =
      ((L / Real.log a) * buchstab (L / Real.log a) - 1) / L := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hL : L = 2 * Real.log b := (div_eq_iff hlogb.ne').mp hLb
  have hcont : ContinuousOn
      (fun t : ℝ => -((L / Real.log t) * buchstab (L / Real.log t)) / L)
      (Icc a b) := by
    intro t ht
    have ht₁ : 1 < t := lt_of_lt_of_le ha ht.1
    have hl : ContinuousAt Real.log t :=
      Real.continuousAt_log (ne_of_gt (lt_trans zero_lt_one ht₁))
    have hv : ContinuousAt (fun s : ℝ => L / Real.log s) t :=
      continuousAt_const.div hl (Real.log_pos ht₁).ne'
    exact ((hv.mul (continuous_buchstab.continuousAt.comp hv)).neg.div_const L).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt
        (fun s : ℝ => -((L / Real.log s) * buchstab (L / Real.log s)) / L)
        (buchstab (L / Real.log t - 1) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht₁ : 1 < t := lt_trans ha ht.1
    apply hasDerivAt_buchstab_log_primitive ht₁
    apply (lt_div_iff₀ (Real.log_pos ht₁)).mpr
    have hlt := Real.log_lt_log (lt_trans zero_lt_one ht₁) ht.2
    nlinarith
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (intervalIntegrable_buchstab_log_kernel L ha hab)
  rw [hLb, buchstab_eq_one_div (by norm_num : (1 : ℝ) ≤ 2) le_rfl] at he
  calc
    _ = -(2 * (1 / 2)) / L -
        -((L / Real.log a) * buchstab (L / Real.log a)) / L := he
    _ = _ := by ring

theorem log_div_log_sqrt {x : ℝ} (hx : 1 < x) :
    Real.log x / Real.log (Real.sqrt x) = 2 := by
  have hx₀ : 0 ≤ x := (lt_trans zero_lt_one hx).le
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_sqrt hx₀]
  field_simp

theorem integral_buchstab_log_kernel_sqrt {x y : ℝ}
    (hy : 1 < y) (hxy : y ^ 2 ≤ x) :
    (∫ t in y..Real.sqrt x,
      buchstab (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2)) =
      ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1) /
        Real.log x := by
  have hx : 1 < x := by nlinarith
  exact integral_buchstab_log_kernel hy (Real.le_sqrt_of_sq_le hxy)
    (log_div_log_sqrt hx)

theorem mul_integral_buchstab_log_kernel_sqrt {x y : ℝ}
    (hy : 1 < y) (hxy : y ^ 2 ≤ x) :
    x * (∫ t in y..Real.sqrt x,
      buchstab (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2)) =
      x / Real.log x *
        ((Real.log x / Real.log y) * buchstab (Real.log x / Real.log y) - 1) := by
  rw [integral_buchstab_log_kernel_sqrt hy hxy]
  ring

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabBounds

open Set Filter MeasureTheory

open scoped Topology

namespace LiLiuPrereqBuchstab

private theorem wu602_buchstab_bounds_initial {u : ℝ} (hu : 1 ≤ u) (hu₂ : u ≤ 2) :
    1 / 2 ≤ buchstab u ∧ buchstab u ≤ 1 := by
  rw [buchstab_eq_one_div hu hu₂]
  have hu₀ : 0 < u := by linarith
  constructor
  · apply (le_div_iff₀ hu₀).mpr
    linarith
  · apply (div_le_iff₀ hu₀).mpr
    linarith

private theorem wu602_buchstab_bounds_on_stage (n : ℕ) :
    ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 →
      1 / 2 ≤ buchstab u ∧ buchstab u ≤ 1 := by
  induction n with
  | zero =>
      intro u hu hu₂
      exact wu602_buchstab_bounds_initial hu (by simpa using hu₂)
  | succ n ih =>
      intro u hu hupper
      by_cases hu₂ : u ≤ 2
      · exact wu602_buchstab_bounds_initial hu hu₂
      have h₂ : 2 ≤ u := le_of_lt (lt_of_not_ge hu₂)
      have hu₀ : 0 < u := by linarith
      have hi : IntervalIntegrable (fun t : ℝ => buchstab (t - 1)) volume 2 u :=
        (continuous_buchstab.comp (continuous_id.sub continuous_const)).intervalIntegrable 2 u
      have hb : ∀ t ∈ Icc (2 : ℝ) u,
          1 / 2 ≤ buchstab (t - 1) ∧ buchstab (t - 1) ≤ 1 := by
        intro t ht
        apply ih (t - 1)
        · linarith [ht.1]
        · push_cast at hupper
          linarith [ht.2]
      have hlo := intervalIntegral.integral_mono_on h₂
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 2 u)
        hi (fun t ht => (hb t ht).1)
      have hhi := intervalIntegral.integral_mono_on h₂ hi
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 2 u)
        (fun t ht => (hb t ht).2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
      have he := mul_buchstab_eq_integral h₂
      constructor
      · apply (mul_le_mul_iff_left₀ hu₀).mp
        nlinarith
      · apply (mul_le_mul_iff_left₀ hu₀).mp
        nlinarith

theorem buchstab_bounds {u : ℝ} (hu : 1 ≤ u) :
    1 / 2 ≤ buchstab u ∧ buchstab u ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt u
  exact wu602_buchstab_bounds_on_stage n u hu (by linarith)

theorem one_half_le_buchstab {u : ℝ} (hu : 1 ≤ u) :
    1 / 2 ≤ buchstab u :=
  (buchstab_bounds hu).1

theorem buchstab_le_one {u : ℝ} (hu : 1 ≤ u) :
    buchstab u ≤ 1 :=
  (buchstab_bounds hu).2

theorem buchstab_pos {u : ℝ} (hu : 1 ≤ u) : 0 < buchstab u := by
  have h := one_half_le_buchstab hu
  linarith

theorem buchstab_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ buchstab u :=
  (buchstab_pos hu).le

theorem hasDerivAt_buchstab {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstab ((buchstab (u - 1) - buchstab u) / u) u := by
  have hu₀ : 0 < u := by linarith
  have hd₀ := (hasDerivAt_mul_buchstab hu).div (hasDerivAt_id u) hu₀.ne'
  have he : (buchstab (u - 1) * u - (u * buchstab u) * 1) / u ^ 2 =
      (buchstab (u - 1) - buchstab u) / u := by
    field_simp
  have hd : HasDerivAt (fun v : ℝ => (v * buchstab v) / v)
      ((buchstab (u - 1) - buchstab u) / u) u := by
    change HasDerivAt (fun v : ℝ => (v * buchstab v) / v)
      ((buchstab (u - 1) * u - (u * buchstab u) * 1) / u ^ 2) u at hd₀
    rwa [he] at hd₀
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hu₀] with v hv
  field_simp

theorem deriv_buchstab {u : ℝ} (hu : 2 < u) :
    deriv buchstab u = (buchstab (u - 1) - buchstab u) / u :=
  (hasDerivAt_buchstab hu).deriv

theorem abs_deriv_buchstab_le {u : ℝ} (hu : 2 < u) :
    |deriv buchstab u| ≤ 1 / (2 * u) := by
  have hu₀ : 0 < u := by linarith
  have hb := buchstab_bounds (by linarith : 1 ≤ u)
  have hd := buchstab_bounds (by linarith : 1 ≤ u - 1)
  have hdiff : |buchstab (u - 1) - buchstab u| ≤ 1 / 2 := by
    apply abs_le.mpr
    constructor <;> linarith [hb.1, hb.2, hd.1, hd.2]
  calc
    |deriv buchstab u| = |buchstab (u - 1) - buchstab u| / u := by
      rw [deriv_buchstab hu, abs_div, abs_of_pos hu₀]
    _ ≤ (1 / 2) / u := div_le_div_of_nonneg_right hdiff hu₀.le
    _ = 1 / (2 * u) := by ring

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabCount

open scoped BigOperators

namespace LiLiuPrereqBuchstab

def Rough (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)

noncomputable def roughNumbers (x z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter
    (fun n => 0 < n ∧ (n : ℝ) ≤ x ∧ Rough z n)

noncomputable def roughCount (x z : ℝ) : ℕ := (roughNumbers x z).card

@[simp] theorem mem_roughNumbers {x z : ℝ} {n : ℕ} :
    n ∈ roughNumbers x z ↔ 0 < n ∧ (n : ℝ) ≤ x ∧ Rough z n := by
  classical
  simp only [roughNumbers, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor h.2.1), h⟩

theorem rough_iff_no_small_prime {z : ℝ} {n : ℕ} :
    Rough z n ↔ ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬p ∣ n := by
  constructor
  · intro h p hp hpz hpn
    exact (not_lt_of_ge (h p hp hpn)) hpz
  · intro h p hp hpn
    exact le_of_not_gt (fun hpz => h p hp hpz hpn)

theorem rough_one (z : ℝ) : Rough z 1 := by
  intro p hp hp1
  exact (hp.ne_one (Nat.dvd_one.mp hp1)).elim

@[simp] theorem one_mem_roughNumbers {x z : ℝ} :
    1 ∈ roughNumbers x z ↔ 1 ≤ x := by
  simp [rough_one]

theorem rough_mono {y z : ℝ} (hyz : y ≤ z) {n : ℕ}
    (hn : Rough z n) : Rough y n :=
  fun p hp hpn => hyz.trans (hn p hp hpn)

theorem roughNumbers_mono {x y z : ℝ} (hyz : y ≤ z) :
    roughNumbers x z ⊆ roughNumbers x y := by
  intro n hn
  obtain ⟨hn, hnx, hr⟩ := mem_roughNumbers.mp hn
  exact mem_roughNumbers.mpr ⟨hn, hnx, rough_mono hyz hr⟩

theorem rough_iff_minFac {z : ℝ} {n : ℕ} (hn : n ≠ 1) :
    Rough z n ↔ z ≤ (n.minFac : ℝ) := by
  constructor
  · intro h
    exact h n.minFac (Nat.minFac_prime hn) (Nat.minFac_dvd n)
  · intro h p hp hpn
    exact h.trans (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpn)

theorem rough_mul_prime {p m : ℕ} (hp : p.Prime) (hm : Rough (p : ℝ) m) :
    Rough (p : ℝ) (p * m) := by
  intro q hq hqpm
  rcases hq.dvd_mul.mp hqpm with hqp | hqm
  · have hqp' : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
    exact_mod_cast hqp'.ge
  · exact hm q hq hqm

theorem minFac_mul_of_rough {p m : ℕ} (hp : p.Prime)
    (hm : Rough (p : ℝ) m) : (p * m).minFac = p := by
  have hne : p * m ≠ 1 := by
    intro h
    exact hp.ne_one (Nat.eq_one_of_dvd_one (h ▸ dvd_mul_right p m))
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)
  · exact_mod_cast (rough_iff_minFac hne).mp (rough_mul_prime hp hm)

theorem rough_of_dvd {z : ℝ} {m n : ℕ} (hmn : m ∣ n) (hn : Rough z n) :
    Rough z m :=
  fun p hp hpm => hn p hp (dvd_trans hpm hmn)

noncomputable def sievingPrimes (x y z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊x⌋₊ + 1)).filter
    (fun p => p.Prime ∧ (p : ℝ) ≤ x ∧ y ≤ (p : ℝ) ∧ (p : ℝ) < z)

@[simp] theorem mem_sievingPrimes {x y z : ℝ} {p : ℕ} :
    p ∈ sievingPrimes x y z ↔
      p.Prime ∧ (p : ℝ) ≤ x ∧ y ≤ (p : ℝ) ∧ (p : ℝ) < z := by
  classical
  simp only [sievingPrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_iff.mpr (Nat.le_floor h.2.1), h⟩

theorem removed_ne_one {x y z : ℝ} {n : ℕ}
    (hn : n ∈ roughNumbers x y \ roughNumbers x z) : n ≠ 1 := by
  classical
  obtain ⟨hy, hz⟩ := Finset.mem_sdiff.mp hn
  intro he
  subst n
  exact hz (one_mem_roughNumbers.mpr (one_mem_roughNumbers.mp hy))

theorem minFac_mem_sievingPrimes {x y z : ℝ} {n : ℕ}
    (hn : n ∈ roughNumbers x y \ roughNumbers x z) :
    n.minFac ∈ sievingPrimes x y z := by
  classical
  have hn1 := removed_ne_one hn
  obtain ⟨hy, hz⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hn0, hnx, hry⟩ := mem_roughNumbers.mp hy
  have hminn : (n.minFac : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd hn0 (Nat.minFac_dvd n)
  have hmin : (n.minFac : ℝ) ≤ x := hminn.trans hnx
  refine mem_sievingPrimes.mpr
    ⟨Nat.minFac_prime hn1, hmin, (rough_iff_minFac hn1).mp hry, ?_⟩
  by_contra h
  exact hz (mem_roughNumbers.mpr
    ⟨hn0, hnx, (rough_iff_minFac hn1).mpr (le_of_not_gt h)⟩)

theorem card_leastFactor_fiber {x y z : ℝ} {p : ℕ}
    (hp : p.Prime) (hyp : y ≤ (p : ℝ)) (hpz : (p : ℝ) < z) :
    ((roughNumbers x y \ roughNumbers x z).filter
      (fun n => n.minFac = p)).card = roughCount (x / p) p := by
  classical
  symm
  unfold roughCount
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply Finset.card_bij (fun m _ => p * m)
  · intro m hm
    obtain ⟨hm0, hmx, hrm⟩ := mem_roughNumbers.mp hm
    have hpm0 : 0 < p * m := Nat.mul_pos hp.pos hm0
    have hpmx : ((p * m : ℕ) : ℝ) ≤ x := by
      push_cast
      nlinarith [(le_div_iff₀ hp0).mp hmx]
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
      minFac_mul_of_rough hp hrm⟩
    · exact mem_roughNumbers.mpr
        ⟨hpm0, hpmx, rough_mono hyp (rough_mul_prime hp hrm)⟩
    · intro hz
      have h := (mem_roughNumbers.mp hz).2.2 p hp (dvd_mul_right p m)
      exact (not_le_of_gt hpz) h
  · intro m₁ _ m₂ _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro n hn
    obtain ⟨hnmem, hmin⟩ := Finset.mem_filter.mp hn
    have hn1 := removed_ne_one hnmem
    have hpd : p ∣ n := hmin ▸ Nat.minFac_dvd n
    obtain ⟨hn0, hnx, _⟩ :=
      mem_roughNumbers.mp (Finset.mem_sdiff.mp hnmem).1
    have hrn : Rough (p : ℝ) n :=
      (rough_iff_minFac hn1).mpr (by rw [hmin])
    rcases hpd with ⟨m, rfl⟩
    have hm0 : 0 < m := by
      by_contra h
      have : m = 0 := by omega
      simp [this] at hn0
    refine ⟨m, mem_roughNumbers.mpr ⟨hm0, ?_,
      rough_of_dvd (dvd_mul_left m p) hrn⟩, rfl⟩
    apply (le_div_iff₀ hp0).mpr
    simpa only [Nat.cast_mul, mul_comm] using hnx

theorem roughCount_buchstab {x y z : ℝ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z +
      ∑ p ∈ sievingPrimes x y z, roughCount (x / p) p := by
  classical
  have hf :
      (roughNumbers x y \ roughNumbers x z).card =
        ∑ p ∈ sievingPrimes x y z,
          ((roughNumbers x y \ roughNumbers x z).filter
            (fun n => n.minFac = p)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun _ hn => minFac_mem_sievingPrimes hn)
  have hc := Finset.card_sdiff_add_card_eq_card (roughNumbers_mono (x := x) hyz)
  unfold roughCount
  rw [← hc, hf, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp, _, hyp, hpz⟩ := mem_sievingPrimes.mp hp
  exact card_leastFactor_fiber hp hyp hpz

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabBase

namespace LiLiuPrereqBuchstab

theorem rough_prime_iff {z : ℝ} {p : ℕ} (hp : p.Prime) :
    Rough z p ↔ z ≤ (p : ℝ) := by
  rw [rough_iff_minFac hp.ne_one, hp.minFac_eq]

theorem sq_le_of_rough_composite {z : ℝ} {n : ℕ} (hz : 0 ≤ z)
    (hn0 : 0 < n) (hn1 : n ≠ 1) (hnp : ¬n.Prime) (hr : Rough z n) :
    z ^ 2 ≤ (n : ℝ) := by
  have hmin := (rough_iff_minFac hn1).mp hr
  have hs : (n.minFac : ℝ) ^ 2 ≤ n := by
    exact_mod_cast Nat.minFac_sq_le_self hn0 hnp
  nlinarith

theorem rough_composite_at_sq {x z : ℝ} {n : ℕ} (hz : 0 ≤ z)
    (hx : x ≤ z ^ 2) (hn : n ∈ roughNumbers x z)
    (hn1 : n ≠ 1) (hnp : ¬n.Prime) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) = z ∧ n = p ^ 2 ∧ x = z ^ 2 := by
  obtain ⟨hn0, hnx, hr⟩ := mem_roughNumbers.mp hn
  have hmin := (rough_iff_minFac hn1).mp hr
  have hs : (n.minFac : ℝ) ^ 2 ≤ n := by
    exact_mod_cast Nat.minFac_sq_le_self hn0 hnp
  have hpz : (n.minFac : ℝ) = z := by
    nlinarith [sq_nonneg ((n.minFac : ℝ) - z)]
  have hnz : (n : ℝ) = z ^ 2 := by
    nlinarith
  refine ⟨n.minFac, Nat.minFac_prime hn1, hpz, ?_, by linarith⟩
  exact_mod_cast (show (n : ℝ) = (n.minFac : ℝ) ^ 2 by rw [hpz, hnz])

theorem rough_below_sq_iff {x z : ℝ} (hz : 0 ≤ z) (hx : x < z ^ 2) {n : ℕ} :
    n ∈ roughNumbers x z ↔
      (n = 1 ∧ 1 ≤ x) ∨ (n.Prime ∧ z ≤ (n : ℝ) ∧ (n : ℝ) ≤ x) := by
  constructor
  · intro hn
    by_cases hn1 : n = 1
    · subst n
      exact Or.inl ⟨rfl, one_mem_roughNumbers.mp hn⟩
    · obtain ⟨hn0, hnx, hr⟩ := mem_roughNumbers.mp hn
      have hnp : n.Prime := by
        by_contra h
        have := sq_le_of_rough_composite hz hn0 hn1 h hr
        linarith
      exact Or.inr ⟨hnp, (rough_prime_iff hnp).mp hr, hnx⟩
  · rintro (⟨rfl, hx⟩ | ⟨hnp, hzn, hnx⟩)
    · exact one_mem_roughNumbers.mpr hx
    · exact mem_roughNumbers.mpr ⟨hnp.pos, hnx, (rough_prime_iff hnp).mpr hzn⟩

noncomputable def primeNumbers (x z : ℝ) : Finset ℕ :=
  (roughNumbers x z).filter Nat.Prime

@[simp] theorem mem_primeNumbers {x z : ℝ} {n : ℕ} :
    n ∈ primeNumbers x z ↔ n.Prime ∧ z ≤ (n : ℝ) ∧ (n : ℝ) ≤ x := by
  simp only [primeNumbers, Finset.mem_filter, mem_roughNumbers]
  constructor
  · rintro ⟨⟨_, hnx, hr⟩, hp⟩
    exact ⟨hp, (rough_prime_iff hp).mp hr, hnx⟩
  · rintro ⟨hp, hzn, hnx⟩
    exact ⟨⟨hp.pos, hnx, (rough_prime_iff hp).mpr hzn⟩, hp⟩

theorem roughNumbers_prime_sq {p : ℕ} (hp : p.Prime) :
    roughNumbers ((p : ℝ) ^ 2) p =
      insert 1 (insert (p ^ 2) (primeNumbers ((p : ℝ) ^ 2) p)) := by
  classical
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  ext n
  simp only [Finset.mem_insert, mem_primeNumbers]
  constructor
  · intro hn
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · by_cases hnp : n.Prime
      · obtain ⟨_, hnx, hr⟩ := mem_roughNumbers.mp hn
        exact Or.inr (Or.inr ⟨hnp, (rough_prime_iff hnp).mp hr, hnx⟩)
      · obtain ⟨q, _, hqp, hnq, _⟩ :=
          rough_composite_at_sq hp0 le_rfl hn hn1 hnp
        have hqp' : q = p := by exact_mod_cast hqp
        exact Or.inr (Or.inl (hqp' ▸ hnq))
  · rintro (rfl | rfl | ⟨hnp, hpn, hnx⟩)
    · exact one_mem_roughNumbers.mpr (by nlinarith)
    · refine mem_roughNumbers.mpr ⟨pow_pos hp.pos 2, by simp, ?_⟩
      simpa [pow_two] using rough_mul_prime hp ((rough_prime_iff hp).mpr le_rfl)
    · exact mem_roughNumbers.mpr ⟨hnp.pos, hnx, (rough_prime_iff hnp).mpr hpn⟩

theorem roughCount_prime_sq {p : ℕ} (hp : p.Prime) :
    roughCount ((p : ℝ) ^ 2) p = 2 + (primeNumbers ((p : ℝ) ^ 2) p).card := by
  classical
  have hp1 : p ^ 2 ≠ 1 := by nlinarith [hp.two_le]
  have hnp : ¬(p ^ 2).Prime := by
    intro h
    have hd : p ∣ p ^ 2 := by exact ⟨p, by ring⟩
    have he : p = p ^ 2 := (Nat.dvd_prime h).mp hd |>.resolve_left hp.ne_one
    nlinarith [hp.two_le]
  have hs : p ^ 2 ∉ primeNumbers ((p : ℝ) ^ 2) p := by simp [hnp]
  have h1 : 1 ∉ insert (p ^ 2) (primeNumbers ((p : ℝ) ^ 2) p) := by
    simp [Ne.symm hp1, Nat.not_prime_one]
  rw [roughCount, roughNumbers_prime_sq hp, Finset.card_insert_of_notMem h1,
    Finset.card_insert_of_notMem hs]
  omega

theorem roughCount_le_sq_no_square {x z : ℝ} (hz : 0 ≤ z)
    (hx1 : 1 ≤ x) (hx : x ≤ z ^ 2)
    (hnsq : ¬∃ p : ℕ, p.Prime ∧ (p : ℝ) = z ∧ x = z ^ 2) :
    roughCount x z = 1 + (primeNumbers x z).card := by
  classical
  have he : roughNumbers x z = insert 1 (primeNumbers x z) := by
    ext n
    simp only [Finset.mem_insert, mem_primeNumbers]
    constructor
    · intro hn
      by_cases hn1 : n = 1
      · exact Or.inl hn1
      · by_cases hnp : n.Prime
        · obtain ⟨_, hnx, hr⟩ := mem_roughNumbers.mp hn
          exact Or.inr ⟨hnp, (rough_prime_iff hnp).mp hr, hnx⟩
        · obtain ⟨p, hp, hpz, _, hxz⟩ := rough_composite_at_sq hz hx hn hn1 hnp
          exact (hnsq ⟨p, hp, hpz, hxz⟩).elim
    · rintro (rfl | ⟨hnp, hzn, hnx⟩)
      · exact one_mem_roughNumbers.mpr hx1
      · exact mem_roughNumbers.mpr ⟨hnp.pos, hnx, (rough_prime_iff hnp).mpr hzn⟩
  have hn : 1 ∉ primeNumbers x z := by simp [Nat.not_prime_one]
  rw [roughCount, he, Finset.card_insert_of_notMem hn, Nat.add_comm]

noncomputable def squareCorrection (x z : ℝ) : ℕ := by
  classical
  exact if ∃ p : ℕ, p.Prime ∧ (p : ℝ) = z ∧ x = z ^ 2 then 1 else 0

theorem roughCount_le_sq {x z : ℝ} (hz : 0 ≤ z)
    (hx1 : 1 ≤ x) (hx : x ≤ z ^ 2) :
    roughCount x z = 1 + (primeNumbers x z).card + squareCorrection x z := by
  classical
  unfold squareCorrection
  split_ifs with h
  · obtain ⟨p, hp, rfl, rfl⟩ := h
    rw [roughCount_prime_sq hp]
    omega
  · rw [roughCount_le_sq_no_square hz hx1 hx h, Nat.add_zero]

theorem primeNumbers_eq_sdiff {x z : ℝ} (hx : 0 ≤ x) :
    primeNumbers x z = (⌊x⌋₊ + 1).primesBelow \ (⌈z⌉₊).primesBelow := by
  classical
  ext n
  simp only [mem_primeNumbers, Finset.mem_sdiff, Nat.mem_primesBelow,
    Nat.lt_succ_iff, Nat.le_floor_iff hx, Nat.lt_ceil]
  constructor
  · rintro ⟨hp, hzn, hnx⟩
    exact ⟨⟨hnx, hp⟩, fun h => (not_lt_of_ge hzn) h.1⟩
  · rintro ⟨⟨hnx, hp⟩, h⟩
    exact ⟨hp, le_of_not_gt (fun hnz => h ⟨hnz, hp⟩), hnx⟩

theorem card_primeNumbers {x z : ℝ} (hx : 0 ≤ x) (hzx : z ≤ x) :
    (primeNumbers x z).card =
      Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting' ⌈z⌉₊ := by
  classical
  have hs : (⌈z⌉₊).primesBelow ⊆ (⌊x⌋₊ + 1).primesBelow := by
    intro p hp
    obtain ⟨hpz, hp⟩ := Nat.mem_primesBelow.mp hp
    have hpx : (p : ℝ) ≤ x := ((Nat.lt_ceil.mp hpz).trans_le hzx).le
    exact Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hpx), hp⟩
  rw [primeNumbers_eq_sdiff hx, Finset.card_sdiff_of_subset hs,
    Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_card_eq_primeCounting',
    Nat.primeCounting_eq_primeCounting'_succ]

theorem roughCount_le_sq_primeCounting {x z : ℝ} (hz : 0 ≤ z)
    (hx1 : 1 ≤ x) (hzx : z ≤ x) (hx : x ≤ z ^ 2) :
    roughCount x z = 1 +
      (Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting' ⌈z⌉₊) + squareCorrection x z := by
  rw [roughCount_le_sq hz hx1 hx, card_primeNumbers (by linarith) hzx]

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FirstFeedbackTriangle

namespace Wu2008DoubleSieve

open Set MeasureTheory Real

open scoped Interval

theorem firstFeedback_triangle_left_slice {a c d u : ℝ} (hu : u ∈ Icc a (c + d))
    (F : ℝ → ℝ) :
    (∫ x in Icc (a - d) c, (if u ≤ x + d then F x else 0)) =
      ∫ x in (u - d)..c, F x := by
  have heq : (fun x => if u ≤ x + d then F x else 0) = (Ici (u - d)).indicator F := by
    ext x
    simp only [indicator_apply, mem_Ici]
    congr 1
    apply propext
    constructor <;> intro h <;> linarith
  rw [heq, setIntegral_indicator measurableSet_Ici]
  have hs : Icc (a - d) c ∩ Ici (u - d) = Icc (u - d) c := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · tauto
    · rintro ⟨hx, hxc⟩
      exact ⟨⟨by linarith [hu.1], hxc⟩, hx⟩
  rw [hs, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith [hu.2])]

theorem firstFeedback_triangle_right_slice {a c d x : ℝ} (hx : x ∈ Icc (a - d) c)
    (F : ℝ → ℝ) :
    (∫ u in Icc a (c + d), (if u ≤ x + d then F u else 0)) =
      ∫ u in a..(x + d), F u := by
  change (∫ u in Icc a (c + d), (Iic (x + d)).indicator F u) = _
  rw [setIntegral_indicator measurableSet_Iic]
  have hs : Icc a (c + d) ∩ Iic (x + d) = Icc a (x + d) := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor
    · tauto
    · rintro ⟨hu, hux⟩
      exact ⟨⟨hu, by linarith [hx.2]⟩, hux⟩
  rw [hs, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith [hx.1])]

theorem firstFeedback_triangle_mask_integrable {a c d : ℝ} {f : ℝ → ℝ}
    {k : ℝ → ℝ → ℝ} (ha : a ≤ c + d)
    (hf : IntervalIntegrable f volume (a - d) c)
    (hk : ContinuousOn (Function.uncurry k) (Icc a (c + d) ×ˢ Icc (a - d) c)) :
    Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 + d then f p.2 * k p.1 p.2 else 0)
      ((volume.restrict (Icc a (c + d))).prod (volume.restrict (Icc (a - d) c))) := by
  have hfi : IntegrableOn f (Icc (a - d) c) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : a - d ≤ c)).mp hf
  have hp := hfi.comp_snd (volume.restrict (Icc a (c + d)))
  rw [Measure.prod_restrict] at hp ⊢
  have hmul := IntegrableOn.mul_continuousOn hp hk (isCompact_Icc.prod isCompact_Icc)
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 + d} :=
    isClosed_le continuous_fst (continuous_snd.add continuous_const) |>.measurableSet
  exact hmul.indicator hs

theorem firstFeedback_triangle {a c d : ℝ} {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (ha : a ≤ c + d) (hf : IntervalIntegrable f volume (a - d) c)
    (hk : ContinuousOn (Function.uncurry k) (Icc a (c + d) ×ˢ Icc (a - d) c)) :
    IntervalIntegrable (fun u => ∫ x in (u - d)..c, f x * k u x) volume a (c + d) ∧
    IntervalIntegrable (fun x => ∫ u in a..(x + d), f x * k u x) volume (a - d) c ∧
    (∫ u in a..(c + d), ∫ x in (u - d)..c, f x * k u x) =
      ∫ x in (a - d)..c, ∫ u in a..(x + d), f x * k u x := by
  have hmask := firstFeedback_triangle_mask_integrable ha hf hk
  have hl := hmask.integral_prod_left
  have hr := hmask.integral_prod_right
  have hle : a - d ≤ c := by linarith
  have hl' : IntegrableOn (fun u => ∫ x in (u - d)..c, f x * k u x) (Icc a (c + d)) := by
    apply hl.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact firstFeedback_triangle_left_slice hu _
  have hr' : IntegrableOn (fun x => ∫ u in a..(x + d), f x * k u x) (Icc (a - d) c) := by
    apply hr.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact firstFeedback_triangle_right_slice hx _
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr hl',
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hr', ?_⟩
  rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ u in Icc a (c + d), ∫ x in Icc (a - d) c,
        (if u ≤ x + d then f x * k u x else 0) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      exact (firstFeedback_triangle_left_slice hu _).symm
    _ = ∫ x in Icc (a - d) c, ∫ u in Icc a (c + d),
        (if u ≤ x + d then f x * k u x else 0) := integral_integral_swap hmask
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact firstFeedback_triangle_right_slice hx _

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff

noncomputable section

open Set

open scoped ContDiff SchwartzMap FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x

theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff

theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg

theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one

theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith

theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport

def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)

theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)

theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _

theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _

theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩

theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂

theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)

def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)

@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl

def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))

@[simp]
theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl

theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]

theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson

noncomputable section

open scoped SchwartzMap FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm

theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring

theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)

theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)

theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)

def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2

theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha

def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)

theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, ite_eq_right hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring

theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one, add_sub_cancel_left, dyadicCutoffPoissonRemainder]

theorem scaledDyadicCutoff_poisson_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M D : ℝ, 0 < M → 0 < D → ∀ b : ℝ,
      ‖(∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
          (M / D) • (𝓕 dyadicCutoffSchwartz) 0‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  refine ⟨C, hC, fun M D hM hD b ↦ ?_⟩
  rw [scaledDyadicCutoff_poisson_mainTerm hM hD]
  exact (hbound (M / D) (div_pos hM hD) (b / D)).2

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

def progressionMass (N : Finset ℕ) (β : ℕ → ℝ) (a : ℤ) (q m : ℕ) : ℝ :=
  ∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then β n else 0

def coprimeMass (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q then β n else 0

def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)

def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)

def signedError (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, c q * bilinearDiscrepancy M N α β a q

def progressionRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * progressionMass N β a q m else 0

def principalRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * coprimeMass N β q / (q.totient : ℝ) else 0

theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn

theorem progressionMass_eq_zero_of_not_coprime
    (N : Finset ℕ) (β : ℕ → ℝ) {a : ℤ} {q m : ℕ}
    (ha : Int.gcd a q = 1) (hm : ¬m.Coprime q) :
    progressionMass N β a q m = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  exact ite_eq_right (fun h => hm (coprime_of_product_congruent ha h).1)

theorem sum_coprime_product_factor (N : Finset ℕ) (α β : ℕ → ℝ) (m q : ℕ) :
    (∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) =
      if m.Coprime q then α m * coprimeMass N β q else 0 := by
  by_cases hm : m.Coprime q
  · simp only [Nat.coprime_mul_iff_left, Nat.Coprime, hm, true_and, ite_true,
      coprimeMass, Finset.mul_sum, mul_ite, mul_zero]
  · simp [Nat.coprime_mul_iff_left, hm]

theorem bilinearDiscrepancy_eq_rows
    (M N : Finset ℕ) (α β : ℕ → ℝ) {a : ℤ} {q : ℕ}
    (ha : Int.gcd a q = 1) :
    bilinearDiscrepancy M N α β a q =
      ∑ m ∈ M, α m * (if m.Coprime q then
        progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ)
        else 0) := by
  have hp (m : ℕ) :
      (∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) =
        α m * progressionMass N β a q m := by
    simp [progressionMass, Finset.mul_sum, mul_ite]
  simp_rw [bilinearDiscrepancy, hp, sum_coprime_product_factor]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.Coprime q
  · simp only [ite_eq_left hm]
    ring
  · simp [hm, progressionMass_eq_zero_of_not_coprime N β ha hm]

theorem signedError_eq_rows
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a =
      ∑ m ∈ M, α m * (progressionRow N Q β c a m - principalRow N Q β c a m) := by
  calc
    _ = ∑ q ∈ reducedModuli Q a, ∑ m ∈ M, α m *
        (if m.Coprime q then c q *
          (progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ))
          else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [bilinearDiscrepancy_eq_rows M N α β (Finset.mem_filter.mp hq).2,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · simp only [ite_eq_left hm]
        ring
      · simp only [ite_eq_right hm, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold progressionRow principalRow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hm : m.Coprime q
      · simp only [ite_eq_left hm]
        ring
      · simp only [ite_eq_right hm, sub_self]

def dispersionW (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m ^ 2

def dispersionV (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m * principalRow N Q β c a m

def dispersionU (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * principalRow N Q β c a m ^ 2

theorem dispersion_identity
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    (∑ m ∈ S, w m * (progressionRow N Q β c a m - principalRow N Q β c a m) ^ 2) =
      dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
        dispersionU S N Q w β c a := by
  unfold dispersionW dispersionV dispersionU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem signedError_sq_le_dispersion
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW M N Q (fun _ => 1) β c a -
          2 * dispersionV M N Q (fun _ => 1) β c a +
          dispersionU M N Q (fun _ => 1) β c a) := by
  rw [signedError_eq_rows, ← dispersion_identity]
  simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq M α
    (fun m => progressionRow N Q β c a m - principalRow N Q β c a m)

theorem signedError_sq_le_smoothed_dispersion
    (M S N Q : Finset ℕ) (α β c w : ℕ → ℝ) (a : ℤ)
    (hMS : M ⊆ S) (hw : ∀ m ∈ S, 0 ≤ w m) (hmajor : ∀ m ∈ M, 1 ≤ w m) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
          dispersionU S N Q w β c a) := by
  apply (signedError_sq_le_dispersion M N Q α β c a).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← dispersion_identity, ← dispersion_identity]
  apply (Finset.sum_le_sum (s := M) (fun m hm =>
    mul_le_mul_of_nonneg_right (hmajor m hm) (sq_nonneg _))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg hMS
    (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h

theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]

theorem coprime_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) :
    (∑ m ∈ S, if m.Coprime q then w m else 0) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m then w m else 0 := by
  calc
    _ = ∑ m ∈ S,
        (∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) *
          w m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← coprime_indicator_eq_moebius hq]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp

private theorem wu1455_weighted_row_product
    (S Q : Finset ℕ) (w : ℕ → ℝ) (F G : ℕ → ℕ → ℝ) :
    (∑ m ∈ S, w m * (∑ q ∈ Q, F q m) * (∑ r ∈ Q, G r m)) =
      ∑ q ∈ Q, ∑ r ∈ Q, ∑ m ∈ S, w m * F q m * G r m := by
  simp_rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

theorem dispersionU_eq_double_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionU S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
          coprimeMass N β q * coprimeMass N β r *
            ∑ m ∈ S, if m.Coprime (q * r) then w m else 0 := by
  unfold dispersionU principalRow
  simp_rw [pow_two, ← mul_assoc]
  rw [wu1455_weighted_row_product]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Nat.coprime_mul_iff_right]
  by_cases hq : m.Coprime q <;> by_cases hr : m.Coprime r
  all_goals
    simp only [Nat.Coprime] at hq hr ⊢
    simp [hq, hr, div_eq_mul_inv, mul_inv_rev]
  ring

theorem dispersionV_eq_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionV S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          ∑ n ∈ N, β n * ∑ m ∈ S,
            if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
              then w m else 0 := by
  unfold dispersionV progressionRow principalRow
  rw [wu1455_weighted_row_product]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  have ha : Int.gcd a q = 1 := (Finset.mem_filter.mp hq).2
  calc
    _ = ∑ m ∈ S, ∑ n ∈ N,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          (β n * (if n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a then w m else 0)) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · rw [ite_eq_left hm]
        unfold progressionMass
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hmn : Int.ModEq q ((m : ℤ) * n) a
        · have hn : n.Coprime q := (coprime_of_product_congruent ha hmn).2
          by_cases hr : m.Coprime r
          · have hc : n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a := ⟨hn, hr, hmn⟩
            simp only [ite_eq_left hmn, ite_eq_left hr, ite_eq_left hc]
            ring
          · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a) := fun h => hr h.2.1
            simp only [ite_eq_left hmn, ite_eq_right hr, ite_eq_right hc, mul_zero]
        · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a) := fun h => hmn h.2.2
          simp only [ite_eq_right hmn, ite_eq_right hc, mul_zero, zero_mul]
      · rw [ite_eq_right hm, mul_zero, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro n _
        have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
            Int.ModEq q ((m : ℤ) * n) a) :=
          fun h => hm (coprime_of_product_congruent ha h.2.2).1
        simp only [ite_eq_right hc, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum, Finset.mul_sum]

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimeCount

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

def coprimePrefix (H q : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 H, if m.Coprime q then 1 else 0

theorem coprimePrefix_eq_divisor_sum (H : ℕ) {q : ℕ} (hq : q ≠ 0) :
    coprimePrefix H q =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (H / d : ℕ) := by
  rw [coprimePrefix, coprime_weight_eq_moebius (Ioc 0 H) (fun _ => 1) hq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]

theorem coprimePrefix_period (q : ℕ) :
    coprimePrefix q q = (q.totient : ℝ) := by
  have hI : Ioc 0 q = Ico 1 (1 + q) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold coprimePrefix
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter, hI]
  simp [Nat.filter_coprime_Ico_eq_totient]

theorem moebius_density {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (q.totient : ℝ) / (q : ℝ) := by
  rw [← coprimePrefix_period, coprimePrefix_eq_divisor_sum q hq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp

def uModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
    coprimeMass N β q * coprimeMass N β r

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson

noncomputable section

open scoped SchwartzMap FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))

theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)

theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))

theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, ite_eq_left, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg

theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a

def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re

theorem scaledDyadicCutoff_finset_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      |(∑ m ∈ S, if Int.ModEq q (m : ℤ) a then scaledDyadicCutoff M m else 0) -
          (M / q) * dyadicCutoffMass| ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_poisson_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq a ↦ ?_⟩
  have h := hbound M q hM (by exact_mod_cast hq) a
  rw [← scaledDyadicCutoff_finset_progression_eq_tsum hM S hS hq a] at h
  apply (Complex.abs_re_le_norm _).trans h |>.trans_eq'
  congr 1
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, dyadicCutoffMass]

theorem scaledDyadicCutoff_finset_multiples_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ d : ℕ, 0 < d →
      |(∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS d hd ↦ ?_⟩
  simpa only [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
    using hbound M hM S hS d hd 0

theorem scaledDyadicCutoff_finset_coprime_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, q ≠ 0 →
      |(∑ m ∈ S, if m.Coprime q then scaledDyadicCutoff M m else 0) -
          (M * dyadicCutoffMass) * (q.totient : ℝ) / q| ≤ C * q.divisors.card := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_multiples_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq ↦ ?_⟩
  calc
    _ = |∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := by
      rw [coprime_weight_eq_moebius S _ hq, mul_div_assoc, ← moebius_density hq,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, C := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu (hbound M hM S hS d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]

theorem exists_progression_for_divisor_congruence {q d n : ℕ}
    (hd : d.Coprime q) (hn : n.Coprime q) (a : ℤ) :
    ∃ b : ℤ, ∀ m : ℕ,
      (d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a) ↔ Int.ModEq (q * d : ℕ) (m : ℤ) b := by
  obtain ⟨y, hy⟩ := Int.mod_coprime (Nat.coprime_mul_iff_left.mpr ⟨hd, hn⟩)
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  let b : ℤ := d * y * a
  have hb : Int.ModEq q (b * n) a := by
    simpa only [b, Nat.cast_mul, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm]
      using hy.mul_right a
  have hb0 : Int.ModEq d b 0 := Int.modEq_zero_iff_dvd.mpr ⟨y * a, by dsimp [b]; ring⟩
  refine ⟨b, fun m ↦ ?_⟩
  have hc : Int.ModEq q ((m : ℤ) * n) a ↔ Int.ModEq q (m : ℤ) b := by
    constructor
    · intro h
      have h' := (h.trans hb.symm).mul_right v
      have hm' : Int.ModEq q ((m : ℤ) * n * v) m := by
        simpa only [mul_assoc, mul_one] using hv.mul_left (m : ℤ)
      have hb' : Int.ModEq q (b * n * v) b := by
        simpa only [mul_assoc, mul_one] using hv.mul_left b
      exact hm'.symm.trans (h'.trans hb')
    · intro h
      exact (h.mul_right n).trans hb
  have hd' : d ∣ m ↔ Int.ModEq d (m : ℤ) b := by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hb0.symm, fun h ↦ h.trans hb0⟩
  rw [hc, hd', and_comm]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hd.symm)

theorem scaledDyadicCutoff_finset_divisor_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q d n : ℕ, 0 < q → 0 < d → d.Coprime q → n.Coprime q → ∀ a : ℤ,
      |(∑ m ∈ S,
          if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) / d| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q d n hq hd hdq hn a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_progression_for_divisor_congruence hdq hn a
  have h := hbound M hM S hS (q * d) (Nat.mul_pos hq hd) b
  simp_rw [← hb] at h
  have he : (M * dyadicCutoffMass / q) / d = M / (q * d : ℕ) * dyadicCutoffMass := by
    push_cast
    ring
  rw [he]
  exact h

theorem coprime_product_progression_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n : ℕ} (hr : r ≠ 0)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) =
      ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
  classical
  calc
    _ = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
      simp only [ite_and]
      exact coprime_weight_eq_moebius S
        (fun m ↦ if Int.ModEq q ((m : ℤ) * n) a then w m else 0) hr
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdq : d.Coprime q
      · simp only [ite_eq_left hdq]
      · rw [ite_eq_right hdq]
        have hz : (∑ m ∈ S,
            if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply ite_eq_right
          intro hm
          exact hdq (Nat.Coprime.of_dvd_left hm.1 (coprime_of_product_congruent ha hm.2).1)
        rw [hz, mul_zero]

theorem scaledDyadicCutoff_finset_coprime_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q r n : ℕ, 0 < q → r ≠ 0 → n.Coprime q → ∀ a : ℤ, Int.gcd a q = 1 →
      |(∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
          then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d| ≤ C * r.divisors.card := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_divisor_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q r n hq hr hn a ha ↦ ?_⟩
  calc
    _ = |∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| := by
      rw [coprime_product_progression_weight_eq_moebius S _ hr ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        |(ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ r.divisors.filter (fun d ↦ d.Coprime q), C := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr, hdq⟩ := Finset.mem_filter.mp hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu
        (hbound M hM S hS q d n hq (Nat.pos_of_mem_divisors hdr) hdq hn a)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = C * (r.divisors.filter (fun d ↦ d.Coprime q)).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le r.divisors (fun d ↦ d.Coprime q)) hC.le

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothMainTerm

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

private theorem wu1458_totient_real_prod (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_natCast, map_mul, map_sub, map_one, map_inv₀, map_prod] using h

theorem restricted_moebius_density_prod (q : ℕ) {r : ℕ} (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) =
        ∏ p ∈ r.primeFactors.filter (fun p ↦ p.Coprime q), (1 - (p : ℝ)⁻¹) := by
  let t := r.primeFactors.filter (fun p ↦ p.Coprime q)
  let k := ∏ p ∈ t, p
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hkr : k ∣ r :=
    (Finset.prod_dvd_prod_of_subset t r.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r)
  have hkq : k.Coprime q :=
    Nat.Coprime.prod_left fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub : k.divisors ⊆ r.divisors.filter (fun d ↦ d.Coprime q) := by
    intro d hd
    have hdk := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdk.trans hkr, hr⟩, hkq.of_dvd_left hdk⟩
  have hsum :
      (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) / d) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdk
    have hsf : ¬Squarefree d := by
      intro hsf
      apply hdk
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hk⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            hpd.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), hr⟩,
          (Finset.mem_filter.mp hd).2.of_dvd_left hpd⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum, moebius_density hk, wu1458_totient_real_prod, Nat.primeFactors_prod ht]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact mul_div_cancel_left₀ _ hkR

theorem restricted_moebius_density {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) / q =
        ((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ)) := by
  have hfilter : r.primeFactors.filter (fun p ↦ p.Coprime q) =
      r.primeFactors \ q.primeFactors := by
    ext p
    by_cases hp : p ∈ r.primeFactors
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hp, true_and,
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd,
        Nat.mem_primeFactors_of_ne_zero hq, Nat.prime_of_mem_primeFactors hp]
    · simp [hp]
  have hprod :
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ (q * r).primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [Nat.primeFactors_mul hq hr, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd ↦ (Finset.mem_sdiff.mp hpd).2 hp),
      Finset.union_sdiff_self_eq_union]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqrR : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hphi : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  rw [restricted_moebius_density_prod q hr, hfilter]
  apply (div_eq_div_iff hqR (mul_ne_zero hphi hqrR)).mpr
  rw [wu1458_totient_real_prod q, wu1458_totient_real_prod (q * r)]
  calc
    _ = ((q : ℝ) * (q * r : ℕ)) *
        ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
    _ = _ := by rw [hprod]; ring

def smoothUMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    uModulusCoefficient N β c q r *
      ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ))

def vModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / (r.totient : ℝ)) * coprimeMass N β r

def smoothVZeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    vModulusCoefficient N β c q r *
      (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
        ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
          (ArithmeticFunction.moebius d : ℝ) / d))

theorem smoothVZeroMode_eq_smoothUMain
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothVZeroMode M N Q β c a = smoothUMain M N Q β c a := by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have hd :
      (M * dyadicCutoffMass / q) *
          (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d) =
        (M * dyadicCutoffMass) *
          (((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ))) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, restricted_moebius_density
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1)]
  rw [hd]
  simp only [vModulusCoefficient, uModulusCoefficient, div_eq_mul_inv, mul_inv_rev]
  ring

def smoothUErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |uModulusCoefficient N β c q r| * ((q * r).divisors.card : ℝ)

def smoothVErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |vModulusCoefficient N β c q r| *
      coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)

theorem smoothUErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothUErrorEnvelope N Q β c a := by
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem smoothVErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothVErrorEnvelope N Q β c a := by
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity

theorem dispersionU_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionU S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothUErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionU_eq_double_sum]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ∑ m ∈ S, if m.Coprime (q * r) then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ)))| ≤ _
  conv_rhs => simp only [smoothUErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ |uModulusCoefficient N β c q r| * (C * ((q * r).divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (hbound M hM S hS (q * r)
          (mul_ne_zero (hQ q (Finset.mem_filter.mp hq).1)
            (hQ r (Finset.mem_filter.mp hr).1))) (abs_nonneg _)
    _ = _ := by ring

theorem dispersionV_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionV S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothVErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionV_eq_progression_sum, ← smoothVZeroMode_eq_smoothUMain M N Q β c a hQ]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        ∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d)))| ≤ _
  conv_rhs => simp only [smoothVErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  let z := (M * dyadicCutoffMass / q) *
    ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) / d
  have hinner :
      |(∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - coprimeMass N β q * z| ≤
        C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ) := by
    unfold coprimeMass
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ N, |β n *
          (∑ m ∈ S, if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (if n.Coprime q then β n else 0) * z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ N, C * (if n.Coprime q then |β n| else 0) * (r.divisors.card : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n.Coprime q
        · simp only [Nat.Coprime] at hn ⊢
          simp only [hn, true_and, ite_true]
          rw [← mul_sub, abs_mul]
          calc
            _ ≤ |β n| * (C * (r.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (hbound M hM S hS q r n
                  (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
                  (hQ r (Finset.mem_filter.mp hr).1) hn a (Finset.mem_filter.mp hq).2)
                (abs_nonneg _)
            _ = _ := by ring
        · simp only [Nat.Coprime] at hn ⊢
          simp [hn]
      _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ |vModulusCoefficient N β c q r| *
        (C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = _ := by ring

theorem signedError_sq_le_dyadicCutoff_dispersion
    {M : ℝ} (hM : 0 < M) (A N Q : Finset ℕ)
    (α β c : ℕ → ℝ) (a : ℤ)
    (hA : ∀ m ∈ A, (m : ℝ) ∈ Set.Icc M (2 * M)) :
    signedError A N Q α β c a ^ 2 ≤
      (∑ m ∈ A, α m ^ 2) *
        (dispersionW (dyadicCutoffNatSupport M) N Q
            (fun m ↦ scaledDyadicCutoff M m) β c a -
          2 * dispersionV (dyadicCutoffNatSupport M) N Q
            (fun m ↦ scaledDyadicCutoff M m) β c a +
          dispersionU (dyadicCutoffNatSupport M) N Q
            (fun m ↦ scaledDyadicCutoff M m) β c a) := by
  apply signedError_sq_le_smoothed_dispersion
  · intro m hm
    apply scaledDyadicCutoff_mem_natSupport hM
    rw [scaledDyadicCutoff_eq_one hM (hA m hm)]
    exact one_ne_zero
  · intro m _
    exact scaledDyadicCutoff_nonneg M m
  · intro m hm
    exact (scaledDyadicCutoff_eq_one hM (hA m hm)).ge

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb

theorem product_congruences_compatible {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a m : ℤ} (ha : Int.gcd a q = 1)
    (h₁ : Int.ModEq q (m * n₁) a) (h₂ : Int.ModEq r (m * n₂) a) :
    Nat.ModEq (q.gcd r) n₁ n₂ := by
  have hdq : (q.gcd r : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q r
  have hdr : (q.gcd r : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_right q r
  have hag : Int.gcd a (q.gcd r) = 1 :=
    Nat.dvd_one.mp (ha ▸ Int.gcd_dvd_gcd_of_dvd_right a hdq)
  have hcross : Int.ModEq (q.gcd r) (a * n₁) (a * n₂) := by
    have hleft := (h₂.of_dvd hdr).mul_right (n₁ : ℤ)
    have hright := (h₁.of_dvd hdq).mul_right (n₂ : ℤ)
    exact hleft.symm.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hright)
  have hgpos : (0 : ℤ) < q.gcd r := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r hq
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.gcd_comm (q.gcd r : ℤ) a, hag, Nat.cast_one, Int.ediv_one]
    using hcross.cancel_left_div_gcd hgpos

theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))

def productProgressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ)
    (q r n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ S, if Int.ModEq q ((m : ℤ) * n₁) a ∧
    Int.ModEq r ((m : ℤ) * n₂) a then w m else 0

theorem productProgressionWeight_eq_zero_of_incompatible
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a : ℤ} (ha : Int.gcd a q = 1) (hc : ¬Nat.ModEq (q.gcd r) n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  exact ite_eq_right fun h ↦ hc (product_congruences_compatible hq ha h.1 h.2)

private theorem wu1459_progressionRow_eq_unrestricted (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) :
    progressionRow N Q β c a m =
      ∑ q ∈ reducedModuli Q a, c q * progressionMass N β a q m := by
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hm : m.Coprime q
  · simp only [ite_eq_left hm]
  · rw [ite_eq_right hm, progressionMass_eq_zero_of_not_coprime N β
      (Finset.mem_filter.mp hq).2 hm, mul_zero]

theorem dispersionW_eq_product_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if n₁.Coprime q ∧ n₂.Coprime r then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  unfold dispersionW
  simp_rw [wu1459_progressionRow_eq_unrestricted, pow_two, Finset.sum_mul_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [progressionMass, mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hn : n₁.Coprime q ∧ n₂.Coprime r
  · rw [ite_eq_left hn]
    unfold productProgressionWeight
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
    ring
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro m _
    have hc : ¬(Int.ModEq q ((m : ℤ) * n₁) a ∧
        Int.ModEq r ((m : ℤ) * n₂) a) := fun h ↦ hn
      ⟨(coprime_of_product_congruent (Finset.mem_filter.mp hq).2 h.1).2,
        (coprime_of_product_congruent (Finset.mem_filter.mp hr).2 h.2).2⟩
    split_ifs <;> simp_all

def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂

instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))

def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0

theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dite_eq_left hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)

theorem productProgressionWeight_eq_crt_progression
    (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S, if Int.ModEq (q.lcm r) (m : ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0 := by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]

theorem dispersionW_eq_compatible_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  classical
  rw [dispersionW_eq_product_progression_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
  · simp only [WCompatible, hc, and_true]
  · rw [productProgressionWeight_eq_zero_of_incompatible S w
      (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
      (Finset.mem_filter.mp hq).2 hc]
    simp [WCompatible, hc]

theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h

theorem productProgressionWeight_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re := by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _

def smoothWMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  (M * dyadicCutoffMass) *
    ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      (c q * c r / (q.lcm r : ℝ)) *
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0

def smoothWNonzeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    ∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then
        (c q * c r * β n₁ * β n₂) * (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re
      else 0

theorem smoothWMain_eq_compatible_sum
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWMain M N Q β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * ((M / (q.lcm r)) * dyadicCutoffMass)
          else 0 := by
  classical
  unfold smoothWMain
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  split_ifs <;> ring

theorem dispersionW_eq_smoothWMain_add_nonzeroMode
    {M : ℝ} (hM : 0 < M) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW (dyadicCutoffNatSupport M) N Q
        (fun m ↦ scaledDyadicCutoff M m) β c a =
      smoothWMain M N Q β c a + smoothWNonzeroMode M N Q β c a := by
  classical
  rw [dispersionW_eq_compatible_sum _ _ _ _ _ _ _ hQ,
    smoothWMain_eq_compatible_sum]
  unfold smoothWNonzeroMode
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : WCompatible q r n₁ n₂
  · simp only [ite_eq_left hc]
    rw [productProgressionWeight_eq_main_add_fourier hM a
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1) hc]
    ring
  · simp only [ite_eq_right hc, add_zero]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail

noncomputable section

open scoped FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h

theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, ite_eq_left hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, ite_eq_right hh, dyadicCutoffPoissonRemainder,
        ite_eq_right hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, ite_eq_right hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, ite_eq_right hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, ite_eq_left hh]

theorem wPoissonFrequency_truncation_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ q r : ℕ, q ≠ 0 → r ≠ 0 →
      ∀ a : ℤ, ∀ n₁ n₂ H : ℕ,
      ‖(∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h) -
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, wPoissonFrequency M a q r n₁ n₂ h‖ ≤
        C / (1 + (M / (q.lcm r : ℝ)) * H) ^ k := by
  obtain ⟨C, hC, htail⟩ := dyadicPoissonTail_uniform k
  refine ⟨C, hC, fun M hM q r hq hr a n₁ n₂ H ↦ ?_⟩
  have ht : 0 < M / (q.lcm r : ℝ) :=
    div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)))
  unfold wPoissonFrequency
  rw [dyadicPoissonRemainder_eq_truncation ht, add_sub_cancel_left]
  exact (htail _ ht _ H).2

def truncatedWNonzeroMode (M : ℝ) (H : ℕ → ℕ → ℕ)
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    ∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then
        (c q * c r * β n₁ * β n₂) *
          (∑ h ∈ Finset.Icc (-(H q r : ℤ)) (H q r),
            wPoissonFrequency M a q r n₁ n₂ h).re
      else 0

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase

noncomputable section

open scoped FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m

theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith

theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhaseThreeFactor

noncomputable section

open scoped FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1471_wPhase_three_congruences
    (d d₁ D k₁ k₂ n₁ n₂ a b A B C : ℤ)
    (hA : Int.ModEq D (k₁ * k₂ * A) 1)
    (hB : Int.ModEq (d * d₁ * D) (n₁ * k₁ * k₂ * B) 1)
    (hC : Int.ModEq (n₁ * k₂) (d * d₁ * D * n₂ * k₁ * C) 1)
    (hb₁ : Int.ModEq k₁ (b * (d * d₁ * n₁)) a)
    (hb₂ : Int.ModEq k₂ (b * (d * n₂)) a) :
    let Z := b * A * d * d₁ * n₁ * k₁ * k₂ -
      a * B * n₁ * k₁ * k₂ + a +
        a * (d₁ * n₁ - n₂) * C * (d * d₁ * D) * k₁
    Int.ModEq (d * d₁ * D) (b * (d * d₁ * n₁)) Z ∧
      Int.ModEq k₁ (b * (d * d₁ * n₁)) Z ∧
      Int.ModEq (n₁ * k₂) (b * (d * d₁ * n₁)) Z := by
  obtain ⟨zA, hzA⟩ := hA.dvd
  obtain ⟨zB, hzB⟩ := hB.dvd
  obtain ⟨zC, hzC⟩ := hC.dvd
  obtain ⟨z₁, hz₁⟩ := hb₁.dvd
  obtain ⟨z₂, hz₂⟩ := hb₂.dvd
  dsimp
  refine ⟨Int.modEq_iff_dvd.mpr ?_, Int.modEq_iff_dvd.mpr ?_,
    Int.modEq_iff_dvd.mpr ?_⟩
  · refine ⟨-b * n₁ * zA + a * zB + a * (d₁ * n₁ - n₂) * C * k₁, ?_⟩
    linear_combination -b * d * d₁ * n₁ * hzA + a * hzB
  · refine ⟨b * A * d * d₁ * n₁ * k₂ - a * B * n₁ * k₂ +
      z₁ + a * (d₁ * n₁ - n₂) * C * (d * d₁ * D), ?_⟩
    linear_combination hz₁
  · refine ⟨b * A * d * d₁ * k₁ - a * B * k₁ +
      (a - b * d * d₁ * n₁) * zC + d₁ * z₂ * C * (d * d₁ * D) * k₁, ?_⟩
    linear_combination (a - b * d * d₁ * n₁) * hzC +
      d₁ * n₁ * C * (d * d₁ * D) * k₁ * hz₂

theorem productCRTResidue_phase_threeFactor
    {q r d d₁ D k₁ k₂ n₁ n₂ : ℕ}
    (hd : 0 < d) (hd₁ : 0 < d₁) (hDpos : 0 < D)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hn₁ : 0 < n₁)
    (hL : q.lcm r = D * k₁ * k₂) (hk₁q : k₁ ∣ q) (hk₂r : k₂ ∣ r)
    (hD : (k₁ * k₂).Coprime D)
    (hD' : (n₁ * k₁ * k₂).Coprime (d * d₁ * D))
    (hk : k₁.Coprime (n₁ * k₂)) (hn₂ : n₂.Coprime (n₁ * k₂))
    (hc : WCompatible q r (d * d₁ * n₁) (d * n₂)) (a : ℤ) :
    let D' := d * d₁ * D
    let b := productCRTResidue q r (d * d₁ * n₁) (d * n₂) a
    (((b : ℝ) / (q.lcm r) : ℝ) : UnitAddCircle) =
      (((b : ℝ) * wPhaseInverse (k₁ * k₂) D / D -
        (a : ℝ) * wPhaseInverse (n₁ * k₁ * k₂) D' / D' : ℝ) : UnitAddCircle) +
      (((a : ℝ) / ((n₁ : ℝ) * k₁ * k₂ * D') : ℝ) : UnitAddCircle) +
      (((a : ℝ) * ((d₁ : ℝ) * n₁ - n₂) *
        wPhaseInverse (D' * n₂ * k₁) (n₁ * k₂) / ((n₁ : ℝ) * k₂) : ℝ) :
          UnitAddCircle) := by
  dsimp only
  let b := productCRTResidue q r (d * d₁ * n₁) (d * n₂) a
  let A := wPhaseInverse (k₁ * k₂) D
  let B := wPhaseInverse (n₁ * k₁ * k₂) (d * d₁ * D)
  let C := wPhaseInverse (d * d₁ * D * n₂ * k₁) (n₁ * k₂)
  let Z : ℤ := b * A * d * d₁ * n₁ * k₁ * k₂ -
    a * B * n₁ * k₁ * k₂ + a +
      a * ((d₁ : ℤ) * n₁ - n₂) * C * (d * d₁ * D : ℕ) * k₁
  have hVD : (n₁ * k₂).Coprime (d * d₁ * D) :=
    hD'.of_dvd_left ⟨k₁, by ring⟩
  have hU : (d * d₁ * D * n₂ * k₁).Coprime (n₁ * k₂) :=
    (hVD.symm.mul_left hn₂).mul_left hk
  have hb := productCRTResidue_spec a hc
  have hb₁ := hb.1.of_dvd (by exact_mod_cast hk₁q : (k₁ : ℤ) ∣ q)
  have hb₂ := hb.2.1.of_dvd (by exact_mod_cast hk₂r : (k₂ : ℤ) ∣ r)
  have ht := wu1471_wPhase_three_congruences d d₁ D k₁ k₂ n₁ n₂ a b A B C
    (by simpa only [Nat.cast_mul] using wPhaseInverse_spec hD)
    (by simpa only [Nat.cast_mul] using wPhaseInverse_spec hD')
    (by simpa only [Nat.cast_mul] using wPhaseInverse_spec hU)
    (by simpa only [Nat.cast_mul] using hb₁)
    (by simpa only [Nat.cast_mul] using hb₂)
  change Int.ModEq (d * d₁ * D : ℕ) (b * (d * d₁ * n₁ : ℕ)) Z ∧
    Int.ModEq k₁ (b * (d * d₁ * n₁ : ℕ)) Z ∧
    Int.ModEq (n₁ * k₂ : ℕ) (b * (d * d₁ * n₁ : ℕ)) Z at ht
  have hKV := (Int.modEq_and_modEq_iff_modEq_mul
    (by simpa only [Int.natAbs_natCast] using hk :
      (k₁ : ℤ).natAbs.Coprime (n₁ * k₂ : ℕ))).mp ⟨ht.2.1, ht.2.2⟩
  have hDK : (d * d₁ * D).Coprime (k₁ * (n₁ * k₂)) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hD'.symm
  have hAll := (Int.modEq_and_modEq_iff_modEq_mul
    (by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hDK)).mp ⟨ht.1, hKV⟩
  have hAll' : Int.ModEq ((d * d₁ * D) * (k₁ * (n₁ * k₂)) : ℕ)
      (b * (d * d₁ * n₁ : ℕ)) Z := by
    simpa only [Nat.cast_mul] using hAll
  have hphase := wPhase_circle_eq_of_modEq
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hd₁) hDpos)
      (Nat.mul_pos hk₁ (Nat.mul_pos hn₁ hk₂))) hAll'
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have hd₁R : (d₁ : ℝ) ≠ 0 := by positivity
  have hDR : (D : ℝ) ≠ 0 := by positivity
  have hk₁R : (k₁ : ℝ) ≠ 0 := by positivity
  have hk₂R : (k₂ : ℝ) ≠ 0 := by positivity
  have hn₁R : (n₁ : ℝ) ≠ 0 := by positivity
  have hleft : (b * (d * d₁ * n₁ : ℕ) : ℤ) /
      (((d * d₁ * D) * (k₁ * (n₁ * k₂)) : ℕ) : ℝ) =
      (b : ℝ) / (q.lcm r : ℝ) := by
    rw [hL]
    push_cast
    field_simp
  rw [hleft] at hphase
  rw [hphase, ← AddCircle.coe_add, ← AddCircle.coe_add]
  congr 1
  dsimp [Z, A, B, C]
  push_cast
  field_simp
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGcdMean

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

theorem gcd_le_divisor_sum {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    a.gcd n ≤ ∑ d ∈ a.divisors, if d ∣ n then d else 0 := by
  have hg : a.gcd n ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left a n, ha⟩
  calc
    a.gcd n = (if a.gcd n ∣ n then a.gcd n else 0) := by
      rw [ite_eq_left (Nat.gcd_dvd_right a n)]
    _ ≤ ∑ d ∈ a.divisors, if d ∣ n then d else 0 :=
      Finset.single_le_sum (f := fun d => if d ∣ n then d else 0)
        (fun _ _ => Nat.zero_le _) hg

theorem sum_divisor_majorant (a N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ a.divisors, if d ∣ n then d else 0) =
      ∑ d ∈ a.divisors, d * (N / d) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div, Nat.mul_comm]

theorem sum_gcd_le_divisor_floor {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a.gcd n) ≤ ∑ d ∈ a.divisors, d * (N / d) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ a.divisors, if d ∣ n then d else 0 :=
      Finset.sum_le_sum (fun n _ => gcd_le_divisor_sum ha n)
    _ = _ := sum_divisor_majorant a N

theorem sum_gcd_le {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a.gcd n) ≤ N * a.divisors.card := by
  calc
    _ ≤ ∑ d ∈ a.divisors, d * (N / d) := sum_gcd_le_divisor_floor ha N
    _ ≤ ∑ _d ∈ a.divisors, N :=
      Finset.sum_le_sum (fun d _ => Nat.mul_div_le N d)
    _ = _ := by simp [Nat.mul_comm]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end
