import Mathlib
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4SmallAndMinor
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4EulerA
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Pretentious
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4RoughConv

/-!
# PROB-L4 Module 5: Elementary Periodic Rough Convolution & Major-Arc Assembly (`L4PeriodicMajor`)

Proves `CalNonsmallMajorHyp` unconditionally from `HalaszMeanValueHyp` using Astra's elementary
periodic rough-convolution factorization (`h = k * R` with `R` strictly `P₀`-periodic), discrete
oscillatory Abel summation, discrete block-sum comparison (zero Lebesgue integrals), and
smooth-rough assembly on major arcs.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Primorial Period `primorial4Y`, Roughness Periodicity, and Periodic Means -/

/-- Primorial of all primes `≤ 4 * calY X`. -/
def primorial4Y (X : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 ⌊4 * calY X⌋₊).filter Nat.Prime, p

lemma primorial4Y_pos (X : ℕ) : 0 < primorial4Y X :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

lemma two_dvd_primorial4Y {X : ℕ} (hY4 : 4 ≤ calY X) : 2 ∣ primorial4Y X := by
  unfold primorial4Y
  refine Finset.dvd_prod_of_mem _ ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_two⟩

lemma primorial4Y_le_exp {X : ℕ} (hY4 : 4 ≤ calY X) :
    (primorial4Y X : ℝ) ≤ Real.exp (8 * calY X) := by
  have hpos : (0 : ℝ) < (primorial4Y X : ℝ) := by exact_mod_cast primorial4Y_pos X
  rw [← Real.log_le_iff_le_exp hpos]
  unfold primorial4Y
  rw [Nat.cast_prod, Real.log_prod]
  · calc ∑ p ∈ (Finset.Icc 2 ⌊4 * calY X⌋₊).filter Nat.Prime, Real.log (p : ℝ)
        ≤ 2 * (⌊4 * calY X⌋₊ : ℝ) := chebyshev_theta_le_two _
      _ ≤ 2 * (4 * calY X) := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num)
      _ = 8 * calY X := by ring
  · intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- For positive `n` and `4Y`-smooth positive `Q`, `calRough X n ↔ Nat.Coprime n (Q * primorial4Y X)`. -/
lemma calRough_iff_coprime_mul_primorial4Y {X Q n : ℕ} (hQ_pos : 0 < Q)
    (hQ : ∀ p ∈ Q.primeFactors, (p : ℝ) ≤ 4 * calY X) (hn : 0 < n) :
    calRough X n ↔ Nat.Coprime n (Q * primorial4Y X) := by
  constructor
  · intro hr
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd n Q).minFac
      have hp := Nat.minFac_prime hne
      have hpd := Nat.minFac_dvd (Nat.gcd n Q)
      have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hn.ne'⟩
      have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), hQ_pos.ne'⟩
      exact not_lt.mpr (hQ p hpQ) (hr p hpn)
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd n (primorial4Y X)).minFac
      have hp := Nat.minFac_prime hne
      have hpd := Nat.minFac_dvd (Nat.gcd n (primorial4Y X))
      have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hn.ne'⟩
      have hpP : p ∣ primorial4Y X := hpd.trans (Nat.gcd_dvd_right _ _)
      unfold primorial4Y at hpP
      have hdvd_mem : ∀ S : Finset ℕ, p ∣ ∏ r ∈ S, r → ∃ r ∈ S, p ∣ r := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hp.ne_one
        | @insert a s has ih =>
          intro h; rw [Finset.prod_insert has] at h
          rcases hp.dvd_mul.mp h with ha | hs
          · exact ⟨a, Finset.mem_insert_self a s, ha⟩
          · obtain ⟨r, hr, hpr⟩ := ih hs; exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
      obtain ⟨r, hr_mem, hpr⟩ := hdvd_mem _ hpP
      have hr_pr := (Finset.mem_filter.mp hr_mem).2
      have hpeq : p = r := (hr_pr.eq_one_or_self_of_dvd p hpr).resolve_left hp.ne_one
      have hr_le : (r : ℝ) ≤ 4 * calY X := by
        have hfl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1).2
        have hY_nn : 0 ≤ 4 * calY X := by
          by_contra hlt; push Not at hlt
          have : ⌊4 * calY X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          rw [this] at hfl; have := hr_pr.two_le; omega
        exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le hY_nn)
      rw [← hpeq] at hr_le
      exact not_lt.mpr hr_le (hr p hpn)
  · intro hcop p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    by_contra hle
    push Not at hle
    have hp_mem : p ∈ (Finset.Icc 2 ⌊4 * calY X⌋₊).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hle⟩, hpr⟩
    have hpP : p ∣ Q * primorial4Y X :=
      (Finset.dvd_prod_of_mem _ hp_mem).trans (dvd_mul_left _ Q)
    have hpg : p ∣ Nat.gcd n (Q * primorial4Y X) := Nat.dvd_gcd hpn hpP
    rw [hcop.gcd_eq_one] at hpg
    exact hpr.ne_one (Nat.dvd_one.mp hpg)

lemma coprime_mod_iff (n P₀ : ℕ) : Nat.Coprime (n % P₀) P₀ ↔ Nat.Coprime n P₀ := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm n P₀, Nat.gcd_rec P₀ n]

/-- For `2 ≤ P₀` representing `calRough X`, `roughInd X n = if Nat.Coprime n P₀ then 1 else 0` for all `n : ℕ`. -/
lemma roughInd_eq_ite_coprime {X P₀ : ℕ} (hP02 : 2 ≤ P₀)
    (hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀)) (n : ℕ) :
    roughInd X n = if Nat.Coprime n P₀ then 1 else 0 := by
  unfold roughInd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnc : ¬ Nat.Coprime 0 P₀ := by
      rw [Nat.coprime_zero_left]; omega
    simp [hnc]
  · simp only [hn, true_and, hiff n hn]

/-- Exact `P₀`-periodicity of `roughInd X` on all of `ℕ`. -/
lemma roughInd_add_period {X P₀ : ℕ} (hP02 : 2 ≤ P₀)
    (hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀)) (n : ℕ) :
    roughInd X (n + P₀) = roughInd X n := by
  rw [roughInd_eq_ite_coprime hP02 hiff, roughInd_eq_ite_coprime hP02 hiff]
  have hiff2 : Nat.Coprime (n + P₀) P₀ ↔ Nat.Coprime n P₀ := by
    rw [← coprime_mod_iff (n + P₀) P₀, Nat.add_mod_right, coprime_mod_iff]
  simp only [hiff2]

/-- Any `P₀`-periodic function depends only on `n % P₀`. -/
lemma periodic_mod_eq {P₀ : ℕ} {F : ℕ → ℂ} (hper : ∀ n, F (n + P₀) = F n) (n : ℕ) :
    F n = F (n % P₀) := by
  have hind : ∀ q r : ℕ, F (r + q * P₀) = F r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : r + (q + 1) * P₀ = (r + q * P₀) + P₀ := by ring
      rw [heq, hper, ih]
  have hdiv : n = n % P₀ + (n / P₀) * P₀ := by
    have := Nat.mod_add_div n P₀
    linarith [mul_comm P₀ (n / P₀)]
  conv_lhs => rw [hdiv]
  exact hind (n / P₀) (n % P₀)

/-- Exact periodic mean `(1 / P₀) ∑_{r < P₀} F r`. -/
def periodicMean (P₀ : ℕ) (F : ℕ → ℂ) : ℂ :=
  ((P₀ : ℂ))⁻¹ * ∑ r ∈ Finset.range P₀, F r

/-- Coprime density `φ(P₀) / P₀` on `Finset.range P₀`. -/
def roughDensity (P₀ : ℕ) : ℝ :=
  (((Finset.range P₀).filter (fun r : ℕ => Nat.Coprime r P₀)).card : ℝ) / (P₀ : ℝ)

lemma roughDensity_nonneg (P₀ : ℕ) : 0 ≤ roughDensity P₀ := by
  unfold roughDensity; positivity

lemma periodicMean_roughInd_eq_density {X P₀ : ℕ} (hP02 : 2 ≤ P₀)
    (hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀)) :
    periodicMean P₀ (roughInd X) = (roughDensity P₀ : ℂ) := by
  unfold periodicMean roughDensity
  have hsum : ∑ r ∈ Finset.range P₀, roughInd X r =
      (((Finset.range P₀).filter (fun r : ℕ => Nat.Coprime r P₀)).card : ℂ) := by
    calc ∑ r ∈ Finset.range P₀, roughInd X r
        = ∑ r ∈ Finset.range P₀, (if Nat.Coprime r P₀ then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun r _ => roughInd_eq_ite_coprime hP02 hiff r
      _ = ∑ _r ∈ (Finset.range P₀).filter (fun r : ℕ => Nat.Coprime r P₀), (1 : ℂ) :=
          (Finset.sum_filter _ _).symm
      _ = _ := by simp
  rw [hsum]; push_cast; ring

lemma norm_periodicMean_roughInd_mul_le {X P₀ : ℕ} (hP02 : 2 ≤ P₀)
    (hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀))
    {W : ℕ → ℂ} (hW : ∀ n, ‖W n‖ ≤ 1) :
    ‖periodicMean P₀ (fun n => roughInd X n * W n)‖ ≤ roughDensity P₀ := by
  have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
  unfold periodicMean roughDensity
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hP0_pos.le
  calc ‖∑ r ∈ Finset.range P₀, roughInd X r * W r‖
      ≤ ∑ r ∈ Finset.range P₀, ‖roughInd X r * W r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range P₀, (if Nat.Coprime r P₀ then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [roughInd_eq_ite_coprime hP02 hiff r, norm_mul]
        split_ifs
        · simpa using hW r
        · simp
    _ = (((Finset.range P₀).filter (fun r : ℕ => Nat.Coprime r P₀)).card : ℝ) := by
        rw [← Finset.sum_filter]; simp

/-- Scaling invariance of the periodic mean for `Nat.Coprime d P₀`. -/
lemma periodicMean_roughInd_mul_scale_eq {X P₀ d : ℕ} (hP02 : 2 ≤ P₀)
    (hiff : ∀ n : ℕ, 0 < n → (calRough X n ↔ Nat.Coprime n P₀))
    {W : ℕ → ℂ} (hW_per : ∀ n, W (n + P₀) = W n) (hcop : Nat.Coprime d P₀) :
    periodicMean P₀ (fun m => roughInd X m * W (d * m)) =
      periodicMean P₀ (fun m => roughInd X m * W m) := by
  have hP0_pos : 0 < P₀ := by omega
  have : NeZero P₀ := ⟨by omega⟩
  let ud : (ZMod P₀)ˣ := ZMod.unitOfCoprime d hcop
  have hud : (ud : ZMod P₀) = (d : ZMod P₀) := ZMod.coe_unitOfCoprime d hcop
  unfold periodicMean
  congr 1
  refine Finset.sum_bij (fun r _ => (d * r) % P₀) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hP0_pos)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < P₀ := Finset.mem_range.mp hr₁
    have h2 : r₂ < P₀ := Finset.mem_range.mp hr₂
    have hZ : ((d * r₁ : ℕ) : ZMod P₀) = ((d * r₂ : ℕ) : ZMod P₀) := by
      rw [← ZMod.natCast_mod (d * r₁) P₀, ← ZMod.natCast_mod (d * r₂) P₀, heq]
    rw [Nat.cast_mul, Nat.cast_mul, ← hud] at hZ
    have hZ' : (r₁ : ZMod P₀) = (r₂ : ZMod P₀) := by
      have := congrArg (fun x : ZMod P₀ => ((ud⁻¹ : (ZMod P₀)ˣ) : ZMod P₀) * x) hZ
      simpa [← mul_assoc] using this
    have hv := congrArg ZMod.val hZ'
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  · intro s hs
    have hs_lt : s < P₀ := Finset.mem_range.mp hs
    let r : ℕ := (((ud⁻¹ : (ZMod P₀)ˣ) : ZMod P₀) * (s : ZMod P₀)).val
    have hr_lt : r < P₀ := ZMod.val_lt _
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hrZ : (r : ZMod P₀) = ((ud⁻¹ : (ZMod P₀)ˣ) : ZMod P₀) * (s : ZMod P₀) := ZMod.natCast_zmod_val _
    have hprod : ((d * r : ℕ) : ZMod P₀) = (s : ZMod P₀) := by
      rw [Nat.cast_mul, ← hud, hrZ, ← mul_assoc]
      simp
    have hv := congrArg ZMod.val hprod
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hs_lt] at hv
  · intro r _
    have hrough : roughInd X r = roughInd X ((d * r) % P₀) := by
      rw [roughInd_eq_ite_coprime hP02 hiff, roughInd_eq_ite_coprime hP02 hiff]
      have hiff2 : Nat.Coprime r P₀ ↔ Nat.Coprime ((d * r) % P₀) P₀ := by
        rw [coprime_mod_iff]
        exact ⟨fun hr => hcop.mul_left hr, fun hdr => hdr.coprime_dvd_left (dvd_mul_left r d)⟩
      simp only [hiff2]
    rw [hrough, periodic_mod_eq hW_per (d * r)]

/-! ### Section 2: Zero-Mean Periodic Abel Bound & Discrete Block-Sum Comparison -/

/-- Oscillatory archimedean + linear-phase weight `n ↦ n^(i t) * e(γ n)`. -/
def oscWeight (t γ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * Real.log (n : ℝ)) * eC4 (γ * (n : ℝ))

lemma norm_oscWeight (t γ : ℝ) (n : ℕ) : ‖oscWeight t γ n‖ = 1 := by
  unfold oscWeight
  rw [norm_mul, norm_eC4, mul_one]
  have hrew : Complex.I * (t : ℂ) * Real.log (n : ℝ) =
      ((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

lemma oscWeight_zero_zero (n : ℕ) : oscWeight 0 0 n = 1 := by
  unfold oscWeight eC4; simp

lemma oscWeight_mul (t γ : ℝ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    oscWeight t γ (d * m) =
      Complex.exp (Complex.I * (t : ℂ) * Real.log (d : ℝ)) * oscWeight t (γ * (d : ℝ)) m := by
  unfold oscWeight eC4
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Nat.cast_mul, Real.log_mul hdR hmR, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Initial sums of any bounded zero-mean `P₀`-periodic sequence are bounded by `2 * P₀`. -/
lemma periodic_zero_mean_init_le {P₀ : ℕ} (hP0 : 0 < P₀) {F : ℕ → ℂ}
    (hper : ∀ n, F (n + P₀) = F n) (hbdd : ∀ n, ‖F n‖ ≤ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, (F n - periodicMean P₀ F)‖ ≤ 2 * (P₀ : ℝ) := by
  have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast hP0
  have hP0_ne : (P₀ : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hμ_le : ‖periodicMean P₀ F‖ ≤ 1 := by
    unfold periodicMean
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (P₀ : ℝ)⁻¹ * ‖∑ r ∈ Finset.range P₀, F r‖
        ≤ (P₀ : ℝ)⁻¹ * ∑ r ∈ Finset.range P₀, ‖F r‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hP0_pos.le)
      _ ≤ (P₀ : ℝ)⁻¹ * ∑ _r ∈ Finset.range P₀, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hbdd r) (inv_nonneg.mpr hP0_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hP0_pos.ne']
  let G : ℕ → ℂ := fun n => F n - periodicMean P₀ F
  have hG_per : ∀ n, G (n + P₀) = G n := fun n => by dsimp only [G]; rw [hper n]
  have hG_bdd : ∀ n, ‖G n‖ ≤ 2 := fun n => (norm_sub_le _ _).trans (by linarith [hbdd n])
  have hfull_zero : ∑ j ∈ Finset.range P₀, G (j + 1) = 0 := by
    have hshift : ∑ j ∈ Finset.range P₀, F (j + 1) = ∑ r ∈ Finset.range P₀, F r := by
      have h1 := Finset.sum_range_succ' F P₀
      have h2 := Finset.sum_range_succ F P₀
      have hF0 : F P₀ = F 0 := by simpa using hper 0
      rw [hF0] at h2
      exact add_right_cancel (h1.symm.trans h2)
    calc ∑ j ∈ Finset.range P₀, G (j + 1)
        = (∑ j ∈ Finset.range P₀, F (j + 1)) - ∑ _j ∈ Finset.range P₀, periodicMean P₀ F :=
          Finset.sum_sub_distrib _ _
      _ = (∑ r ∈ Finset.range P₀, F r) - (P₀ : ℂ) * periodicMean P₀ F := by
          rw [hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 0 := by
          unfold periodicMean
          rw [← mul_assoc, mul_inv_cancel₀ hP0_ne, one_mul, sub_self]
  have hblocks_zero : ∀ q : ℕ, ∑ n ∈ Finset.Icc 1 (q * P₀), G n = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hunion : Finset.Icc 1 ((q + 1) * P₀) =
          Finset.Icc 1 (q * P₀) ∪ Finset.Ioc (q * P₀) ((q + 1) * P₀) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have hle : q * P₀ ≤ (q + 1) * P₀ := Nat.mul_le_mul_right P₀ (Nat.le_succ q)
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * P₀)) (Finset.Ioc (q * P₀) ((q + 1) * P₀)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        exact absurd (Finset.mem_Icc.mp h1).2 (not_le_of_gt (Finset.mem_Ioc.mp h2).1)
      rw [hunion, Finset.sum_union hdisj, ih, zero_add]
      have hbij : ∑ n ∈ Finset.Ioc (q * P₀) ((q + 1) * P₀), G n = ∑ j ∈ Finset.range P₀, G (j + 1) := by
        symm
        refine Finset.sum_bij (fun j _ => q * P₀ + j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hj_lt := Finset.mem_range.mp hj
          refine Finset.mem_Ioc.mpr ⟨by omega, ?_⟩
          have : (q + 1) * P₀ = q * P₀ + P₀ := by ring
          omega
        · intro j₁ _ j₂ _ heq; omega
        · intro n hn
          rcases Finset.mem_Ioc.mp hn with ⟨hlo, hhi⟩
          have : (q + 1) * P₀ = q * P₀ + P₀ := by ring
          refine ⟨n - q * P₀ - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hmod : G (q * P₀ + j + 1) = G (j + 1) := by
            have h1 := periodic_mod_eq hG_per (q * P₀ + j + 1)
            have h2 := periodic_mod_eq hG_per (j + 1)
            have h3 : (q * P₀ + j + 1) % P₀ = (j + 1) % P₀ := by
              rw [add_assoc, mul_comm q P₀, Nat.mul_add_mod]
            rw [h1, h3, ← h2]
          exact hmod.symm
      rw [hbij, hfull_zero]
  set q := M / P₀
  set r := M % P₀
  have hM_eq : M = q * P₀ + r := by
    dsimp only [q, r]
    linarith [Nat.div_add_mod M P₀, mul_comm P₀ (M / P₀)]
  have hunion : Finset.Icc 1 M = Finset.Icc 1 (q * P₀) ∪ Finset.Ioc (q * P₀) M := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * P₀)) (Finset.Ioc (q * P₀) M) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    exact absurd (Finset.mem_Icc.mp h1).2 (not_le_of_gt (Finset.mem_Ioc.mp h2).1)
  rw [show (∑ n ∈ Finset.Icc 1 M, (F n - periodicMean P₀ F)) = ∑ n ∈ Finset.Icc 1 M, G n from rfl,
    hunion, Finset.sum_union hdisj, hblocks_zero q, zero_add]
  calc ‖∑ n ∈ Finset.Ioc (q * P₀) M, G n‖
      ≤ ∑ n ∈ Finset.Ioc (q * P₀) M, ‖G n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc (q * P₀) M, (2 : ℝ) := Finset.sum_le_sum fun n _ => hG_bdd n
    _ = ((M - q * P₀ : ℕ) : ℝ) * 2 := by simp [Nat.card_Ioc]
    _ ≤ (P₀ : ℝ) * 2 := by
        have hlt : M - q * P₀ < P₀ := by have := Nat.mod_lt M hP0; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (by norm_num)
    _ = 2 * (P₀ : ℝ) := by ring

/-- Oscillatory Abel bound for a zero-mean `P₀`-periodic sequence weighted by `m ↦ oscWeight t γ (d * m)`. -/
lemma periodic_zero_mean_osc_abel_le {P₀ d L : ℕ} (hP0 : 0 < P₀) (hd : 0 < d)
    {F : ℕ → ℂ} (hper : ∀ n, F (n + P₀) = F n) (hbdd : ∀ n, ‖F n‖ ≤ 1) (t γ : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 L, (F m - periodicMean P₀ F) * oscWeight t γ (d * m)‖ ≤
      2 * (P₀ : ℝ) * (2 + |t| * (Real.log (max 1 L : ℝ) + 1) +
        2 * Real.pi * |γ| * (d : ℝ) * (L : ℝ)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, norm_zero]
    have hlog0 : 0 ≤ Real.log (max 1 (0 : ℕ) : ℝ) := by simp
    positivity
  · have hIcc_eq : Finset.Icc 1 L = Finset.Ioc 0 L := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc_eq]
    have habel := norm_sum_Ioc_mul_le_of_init
      (fun m => F m - periodicMean P₀ F) (fun m => oscWeight t γ (d * m)) hL
      (M := fun _ => 2 * (P₀ : ℝ)) (fun _ => by positivity)
      (fun m _ => periodic_zero_mean_init_le hP0 hper hbdd m)
    rw [norm_oscWeight, norm_oscWeight, mul_one] at habel
    simp only [zero_add] at habel
    have hstep : ∀ m ∈ Finset.Ico 1 L,
        ‖oscWeight t γ (d * m) - oscWeight t γ (d * (m + 1))‖ ≤
          |t| / (m : ℝ) + 2 * Real.pi * |γ| * (d : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      rw [oscWeight_mul t γ hd hm1, oscWeight_mul t γ hd (by omega), ← mul_sub, norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (t : ℂ) * Real.log (d : ℝ))‖ = 1 := by
        have hrew : Complex.I * (t : ℂ) * Real.log (d : ℝ) =
            ((t * Real.log (d : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul]
      have h1 := norm_arch_phase_step_le t (γ * (d : ℝ)) hm1
      have h2 : |γ * (d : ℝ)| = |γ| * (d : ℝ) := by
        rw [abs_mul, abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
      rw [h2] at h1
      simpa [oscWeight, mul_assoc] using h1
    have hsum_step : ∑ m ∈ Finset.Ico 1 L, (2 * (P₀ : ℝ)) *
          ‖oscWeight t γ (d * m) - oscWeight t γ (d * (m + 1))‖ ≤
        2 * (P₀ : ℝ) * (|t| * (Real.log (max 1 L : ℝ) + 1) +
          2 * Real.pi * |γ| * (d : ℝ) * (L : ℝ)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ m ∈ Finset.Ico 1 L, ‖oscWeight t γ (d * m) - oscWeight t γ (d * (m + 1))‖
          ≤ ∑ m ∈ Finset.Ico 1 L, (|t| / (m : ℝ) + 2 * Real.pi * |γ| * (d : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = (∑ m ∈ Finset.Ico 1 L, |t| / (m : ℝ)) +
              (∑ _m ∈ Finset.Ico 1 L, 2 * Real.pi * |γ| * (d : ℝ)) := Finset.sum_add_distrib
        _ ≤ |t| * (Real.log (max 1 L : ℝ) + 1) + 2 * Real.pi * |γ| * (d : ℝ) * (L : ℝ) := by
            have hpart1 : ∑ m ∈ Finset.Ico 1 L, |t| / (m : ℝ) ≤ |t| * (Real.log (max 1 L : ℝ) + 1) := by
              have hsub : Finset.Ico 1 L ⊆ Finset.Icc 1 L := fun m hm => by
                have := Finset.mem_Ico.mp hm; exact Finset.mem_Icc.mpr ⟨this.1, this.2.le⟩
              have hrew : ∑ m ∈ Finset.Ico 1 L, |t| / (m : ℝ) =
                  |t| * ∑ m ∈ Finset.Ico 1 L, (1 : ℝ) / (m : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hrew]
              have hmax : (max 1 L : ℝ) = (L : ℝ) := by
                have : max 1 L = L := max_eq_right hL
                exact_mod_cast this
              rw [hmax]
              exact mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                  (sum_inv_Icc_le_log_add_one hL)) (abs_nonneg t)
            have hpart2 : ∑ _m ∈ Finset.Ico 1 L, 2 * Real.pi * |γ| * (d : ℝ) ≤
                2 * Real.pi * |γ| * (d : ℝ) * (L : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le L 1) (by positivity)
            linarith
    linarith

/-- Discrete block-sum comparison (zero Lebesgue integrals):
`‖∑_{m ≤ u/d} w(d*m) - (1/d) ∑_{n ≤ u} w(n)‖ ≤ 3 + |t| * (log u + 1) + 2 * π * |γ| * u`. -/
lemma discrete_step_sum_sub_full_le {d u : ℕ} (hd : 0 < d) (hu : 0 < u) (t γ : ℝ) :
    ‖(∑ m ∈ Finset.Icc 1 (u / d), oscWeight t γ (d * m)) -
        ((d : ℂ))⁻¹ * (∑ n ∈ Finset.Icc 1 u, oscWeight t γ n)‖ ≤
      3 + |t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hlog_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu)
  set L : ℕ := u / d
  -- Multiply by d > 0 to avoid inverses inside the norm
  suffices hmul :
      ‖(d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          (∑ n ∈ Finset.Icc 1 u, oscWeight t γ n)‖ ≤
        (d : ℝ) * (3 + |t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ)) by
    have hrew : (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          ((d : ℂ))⁻¹ * (∑ n ∈ Finset.Icc 1 u, oscWeight t γ n) =
        ((d : ℂ))⁻¹ * ((d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          (∑ n ∈ Finset.Icc 1 u, oscWeight t γ n)) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    calc (d : ℝ)⁻¹ * ‖(d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
            (∑ n ∈ Finset.Icc 1 u, oscWeight t γ n)‖
        ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (3 + |t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hd_pos.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
  rcases Nat.eq_zero_or_pos L with hL0 | hL
  · have hu_lt_d : u < d := Nat.div_eq_zero_iff.mp hL0 |>.resolve_left hd.ne'
    rw [hL0, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero, zero_sub, norm_neg]
    calc ‖∑ n ∈ Finset.Icc 1 u, oscWeight t γ n‖
        ≤ ∑ n ∈ Finset.Icc 1 u, ‖oscWeight t γ n‖ := norm_sum_le _ _
      _ = (u : ℝ) := by simp [norm_oscWeight, Nat.card_Icc]
      _ ≤ (d : ℝ) := by exact_mod_cast hu_lt_d.le
      _ ≤ (d : ℝ) * (3 + |t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ)) := by
          have hge1 : 1 ≤ 3 + |t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ) := by
            have : 0 ≤ |t| * (Real.log (u : ℝ) + 1) := by positivity
            have : 0 ≤ 2 * Real.pi * |γ| * (u : ℝ) := by positivity
            linarith
          nlinarith
  · have hdL_le_u : d * L ≤ u := Nat.mul_div_le u d
    have hu_lt_dL1 : u < d * (L + 1) := by
      have h1 : u < u / d * d + d := Nat.lt_div_mul_add hd (a := u)
      have h2 : d * (L + 1) = u / d * d + d := by dsimp only [L]; ring
      omega
    have hunion : Finset.Icc 1 u = Finset.Icc 1 (d * L) ∪ Finset.Ioc (d * L) u := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (d * L)) (Finset.Ioc (d * L) u) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      exact absurd (Finset.mem_Icc.mp h1).2 (not_le_of_gt (Finset.mem_Ioc.mp h2).1)
    rw [hunion, Finset.sum_union hdisj]
    have hsplit : (d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          ((∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n) + (∑ n ∈ Finset.Ioc (d * L) u, oscWeight t γ n)) =
        ((d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          ∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n) -
        ∑ n ∈ Finset.Ioc (d * L) u, oscWeight t γ n := by ring
    rw [hsplit]
    have hrem : ‖∑ n ∈ Finset.Ioc (d * L) u, oscWeight t γ n‖ ≤ (d : ℝ) := by
      calc ‖∑ n ∈ Finset.Ioc (d * L) u, oscWeight t γ n‖
          ≤ ∑ n ∈ Finset.Ioc (d * L) u, ‖oscWeight t γ n‖ := norm_sum_le _ _
        _ = ((u - d * L : ℕ) : ℝ) := by simp [norm_oscWeight, Nat.card_Ioc]
        _ ≤ (d : ℝ) := by
            have : u - d * L ≤ d := by
              have : d * (L + 1) = d * L + d := by ring
              omega
            exact_mod_cast this
    -- Group Finset.Icc 1 (d * L) into L blocks of size d
    have hblocks : ∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n =
        ∑ m ∈ Finset.Icc 1 L, ∑ r ∈ Finset.range d, oscWeight t γ (d * (m - 1) + r + 1) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => d * (p.1 - 1) + p.2 + 1) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hm, hr⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmL⟩
        have hr_lt := Finset.mem_range.mp hr
        refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
        have h1 : d * (p.1 - 1) + d = d * p.1 := by
          have : p.1 - 1 + 1 = p.1 := by omega
          calc d * (p.1 - 1) + d = d * (p.1 - 1 + 1) := by ring
            _ = d * p.1 := by rw [this]
        have h2 : d * p.1 ≤ d * L := Nat.mul_le_mul_left d hmL
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hm1, hr1⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hm2, hr2⟩
        have h1 : p₁.2 < d := Finset.mem_range.mp hr1
        have h2 : p₂.2 < d := Finset.mem_range.mp hr2
        have hm1_ge := (Finset.mem_Icc.mp hm1).1
        have hm2_ge := (Finset.mem_Icc.mp hm2).1
        have heq' : d * (p₁.1 - 1) + p₁.2 = d * (p₂.1 - 1) + p₂.2 := by omega
        have hr_eq : p₁.2 = p₂.2 := by
          have := congrArg (· % d) heq'
          rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
        have hm_eq : p₁.1 - 1 = p₂.1 - 1 := by
          have : d * (p₁.1 - 1) = d * (p₂.1 - 1) := by omega
          exact Nat.eq_of_mul_eq_mul_left hd this
        exact Prod.ext (by omega) hr_eq
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hn_hi⟩
        let q : ℕ := (n - 1) / d
        let r : ℕ := (n - 1) % d
        have hr_lt : r < d := Nat.mod_lt _ hd
        have hq_lt : q < L := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; omega)
        refine ⟨(q + 1, r), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hq_lt⟩,
          Finset.mem_range.mpr hr_lt⟩, ?_⟩
        have hdm : d * q + r = n - 1 := Nat.div_add_mod (n - 1) d
        dsimp only
        rw [Nat.add_sub_cancel]; omega
      · intro _ _; rfl
    have hdiff_eq : (d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          ∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n =
        ∑ m ∈ Finset.Icc 1 L, ∑ r ∈ Finset.range d,
          (oscWeight t γ (d * m) - oscWeight t γ (d * (m - 1) + r + 1)) := by
      rw [hblocks, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hIcc_split : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : 1 ∉ Finset.Icc 2 L := by simp
    have hblock_m1 : ‖∑ r ∈ Finset.range d,
        (oscWeight t γ (d * 1) - oscWeight t γ (d * (1 - 1) + r + 1))‖ ≤ 2 * (d : ℝ) := by
      calc _ ≤ ∑ r ∈ Finset.range d, ‖oscWeight t γ (d * 1) - oscWeight t γ (d * (1 - 1) + r + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range d, (2 : ℝ) := Finset.sum_le_sum fun r _ =>
            (norm_sub_le _ _).trans (by rw [norm_oscWeight, norm_oscWeight]; norm_num)
        _ = 2 * (d : ℝ) := by simp [mul_comm]
    have hblock_ge2 : ∀ m ∈ Finset.Icc 2 L,
        ‖∑ r ∈ Finset.range d, (oscWeight t γ (d * m) - oscWeight t γ (d * (m - 1) + r + 1))‖ ≤
          (d : ℝ) * (|t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ)) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hterm : ∀ r ∈ Finset.range d,
          ‖oscWeight t γ (d * m) - oscWeight t γ (d * (m - 1) + r + 1)‖ ≤
            |t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ) := by
        intro r hr
        have hr_lt : r < d := Finset.mem_range.mp hr
        set n := d * (m - 1) + r + 1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hdm_ge : n ≤ d * m := by
          have : d * (m - 1) + d = d * m := by
            calc d * (m - 1) + d = d * (m - 1 + 1) := by ring
              _ = d * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
          omega
        have hdm_lo : d * (m - 1) ≤ n := by omega
        have hw1 : oscWeight t γ (d * m) =
            Complex.exp (((t * Real.log ((d * m : ℕ) : ℝ) + 2 * Real.pi * γ * ((d * m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
          unfold oscWeight eC4; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hw2 : oscWeight t γ n =
            Complex.exp (((t * Real.log (n : ℝ) + 2 * Real.pi * γ * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
          unfold oscWeight eC4; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hw1, hw2]
        refine (norm_exp_I_sub_le _ _).trans ?_
        have hrew : (t * Real.log ((d * m : ℕ) : ℝ) + 2 * Real.pi * γ * ((d * m : ℕ) : ℝ)) -
              (t * Real.log (n : ℝ) + 2 * Real.pi * γ * (n : ℝ)) =
            t * (Real.log ((d * m : ℕ) : ℝ) - Real.log (n : ℝ)) +
              2 * Real.pi * γ * (((d * m : ℕ) : ℝ) - (n : ℝ)) := by ring
        rw [hrew]
        have hlog_bd : |Real.log ((d * m : ℕ) : ℝ) - Real.log (n : ℝ)| ≤ 1 / ((m - 1 : ℕ) : ℝ) := by
          have hle : Real.log (n : ℝ) ≤ Real.log ((d * m : ℕ) : ℝ) :=
            Real.log_le_log hn_pos (by exact_mod_cast hdm_ge)
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hlo : Real.log ((d * (m - 1) : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.mul_pos hd (by omega : 0 < m - 1))
              (by exact_mod_cast hdm_lo)
          have hrat : Real.log ((d * m : ℕ) : ℝ) - Real.log ((d * (m - 1) : ℕ) : ℝ) =
              Real.log (1 + 1 / ((m - 1 : ℕ) : ℝ)) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul hd_pos.ne' hm_pos.ne',
              Real.log_mul hd_pos.ne' hm1_pos.ne']
            have hsub : Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) =
                Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := (Real.log_div hm_pos.ne' hm1_pos.ne').symm
            have hcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
            have hdiv : (m : ℝ) / ((m - 1 : ℕ) : ℝ) = 1 + 1 / ((m - 1 : ℕ) : ℝ) := by
              rw [hcast]; field_simp [hm1_pos.ne']
            linarith [hsub, congrArg Real.log hdiv]
          have hlog1 : Real.log (1 + 1 / ((m - 1 : ℕ) : ℝ)) ≤ 1 / ((m - 1 : ℕ) : ℝ) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          linarith
        have hlin_bd : |((d * m : ℕ) : ℝ) - (n : ℝ)| ≤ (d : ℝ) := by
          have hge : (n : ℝ) ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast hdm_ge
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          have h1 : d * m - n ≤ d := by
            have : d * (m - 1) + d = d * m := by
              calc d * (m - 1) + d = d * (m - 1 + 1) := by ring
                _ = d * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
            omega
          have h2 : ((d * m - n : ℕ) : ℝ) = ((d * m : ℕ) : ℝ) - (n : ℝ) := Nat.cast_sub hdm_ge
          rw [← h2]; exact_mod_cast h1
        calc |t * (Real.log ((d * m : ℕ) : ℝ) - Real.log (n : ℝ)) +
                2 * Real.pi * γ * (((d * m : ℕ) : ℝ) - (n : ℝ))|
            ≤ |t * (Real.log ((d * m : ℕ) : ℝ) - Real.log (n : ℝ))| +
                |2 * Real.pi * γ * (((d * m : ℕ) : ℝ) - (n : ℝ))| := abs_add_le _ _
          _ = |t| * |Real.log ((d * m : ℕ) : ℝ) - Real.log (n : ℝ)| +
                2 * Real.pi * |γ| * |((d * m : ℕ) : ℝ) - (n : ℝ)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          _ ≤ |t| * (1 / ((m - 1 : ℕ) : ℝ)) + 2 * Real.pi * |γ| * (d : ℝ) := by gcongr
          _ = |t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ) := by ring
      calc ‖∑ r ∈ Finset.range d, (oscWeight t γ (d * m) - oscWeight t γ (d * (m - 1) + r + 1))‖
          ≤ ∑ r ∈ Finset.range d, ‖oscWeight t γ (d * m) - oscWeight t γ (d * (m - 1) + r + 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range d, (|t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (d : ℝ) * (|t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_ge2 : ∑ m ∈ Finset.Icc 2 L,
          (d : ℝ) * (|t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ)) ≤
        (d : ℝ) * (|t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
      rw [Finset.sum_add_distrib]
      have h1 : ∑ m ∈ Finset.Icc 2 L, |t| / ((m - 1 : ℕ) : ℝ) ≤ |t| * (Real.log (u : ℝ) + 1) := by
        have hrew : ∑ m ∈ Finset.Icc 2 L, |t| / ((m - 1 : ℕ) : ℝ) =
            |t| * ∑ m ∈ Finset.Icc 2 L, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
        have himg : ∑ m ∈ Finset.Icc 2 L, (1 : ℝ) / ((m - 1 : ℕ) : ℝ) =
            ∑ k ∈ (Finset.Icc 2 L).image (fun m : ℕ => m - 1), (1 : ℝ) / (k : ℝ) := by
          refine (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) ?_).symm
          intro a ha b hb heq
          dsimp only at heq
          have ha2 := (Finset.mem_Icc.mp ha).1; have hb2 := (Finset.mem_Icc.mp hb).1; omega
        rw [himg]
        have hsub : (Finset.Icc 2 L).image (fun m : ℕ => m - 1) ⊆ Finset.Icc 1 u := by
          intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have hm' := Finset.mem_Icc.mp hm
          have hLu : L ≤ u := Nat.div_le_self u d
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (sum_inv_Icc_le_log_add_one hu)
      have h2 : ∑ _m ∈ Finset.Icc 2 L, 2 * Real.pi * |γ| * (d : ℝ) ≤ 2 * Real.pi * |γ| * (u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : ((L + 1 - 2 : ℕ) : ℝ) * (d : ℝ) ≤ (u : ℝ) := by
          have : (L + 1 - 2) * d ≤ u := by
            have : L + 1 - 2 ≤ L := by omega
            calc (L + 1 - 2) * d ≤ L * d := Nat.mul_le_mul_right d this
              _ = d * L := mul_comm L d
              _ ≤ u := hdL_le_u
          exact_mod_cast this
        calc ((L + 1 - 2 : ℕ) : ℝ) * (2 * Real.pi * |γ| * (d : ℝ))
            = (2 * Real.pi * |γ|) * (((L + 1 - 2 : ℕ) : ℝ) * (d : ℝ)) := by ring
          _ ≤ (2 * Real.pi * |γ|) * (u : ℝ) := mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = 2 * Real.pi * |γ| * (u : ℝ) := by ring
      linarith
    have hmain : ‖(d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
          ∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n‖ ≤
        2 * (d : ℝ) + (d : ℝ) * (|t| * (Real.log (u : ℝ) + 1) + 2 * Real.pi * |γ| * (u : ℝ)) := by
      rw [hdiff_eq, hIcc_split, Finset.sum_insert hnot1]
      calc ‖(∑ r ∈ Finset.range d, _) + ∑ m ∈ Finset.Icc 2 L, ∑ r ∈ Finset.range d, _‖
          ≤ ‖∑ r ∈ Finset.range d, _‖ + ‖∑ m ∈ Finset.Icc 2 L, ∑ r ∈ Finset.range d, _‖ :=
            norm_add_le _ _
        _ ≤ 2 * (d : ℝ) + ∑ m ∈ Finset.Icc 2 L, ‖∑ r ∈ Finset.range d, _‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ 2 * (d : ℝ) + ∑ m ∈ Finset.Icc 2 L,
              (d : ℝ) * (|t| / ((m - 1 : ℕ) : ℝ) + 2 * Real.pi * |γ| * (d : ℝ)) := by
            exact add_le_add le_rfl (Finset.sum_le_sum hblock_ge2)
        _ ≤ _ := by linarith
    calc ‖((d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
            ∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n) -
            ∑ n ∈ Finset.Ioc (d * L) u, oscWeight t γ n‖
        ≤ ‖(d : ℂ) * (∑ m ∈ Finset.Icc 1 L, oscWeight t γ (d * m)) -
            ∑ n ∈ Finset.Icc 1 (d * L), oscWeight t γ n‖ +
            ‖∑ n ∈ Finset.Ioc (d * L) u, oscWeight t γ n‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

/-! ### Section 3: Periodic Rough-Convolution Engine and Calibration to `calB` -/

/-- Hyperbola reindexing for `h = k * R`:
`∑_{n ≤ u} h(n) F(n) = ∑_{d ≤ u} k(d) ∑_{m ≤ u/d} R(m) F(d * m)`. -/
lemma calH_sum_hyperbola (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (F : ℕ → ℂ) (u : ℕ) :
    ∑ n ∈ Finset.Icc 1 u, calH X f q χ t n * F n =
      ∑ d ∈ Finset.Icc 1 u, roughConvK X f q χ t d *
        ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * F (d * m) := by
  have h1 : ∑ n ∈ Finset.Icc 1 u, calH X f q χ t n * F n =
      ∑ n ∈ Finset.Icc 1 u, ∑ d ∈ n.divisors,
        roughConvK X f q χ t d * (roughInd X (n / d) * F n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [calH_eq_sum_divisors_roughConvK X f q χ t hn1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [h1, Finset.sum_sigma']
  have h2 : ∑ d ∈ Finset.Icc 1 u, roughConvK X f q χ t d *
        ∑ m ∈ Finset.Icc 1 (u / d), roughInd X m * F (d * m) =
      ∑ x ∈ (Finset.Icc 1 u).sigma (fun d => Finset.Icc 1 (u / d)),
        roughConvK X f q χ t x.1 * (roughInd X x.2 * F (x.1 * x.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    rw [Finset.mul_sum]
  rw [h2]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnu⟩
    have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hd
    have hd_le : x.2 ≤ u := (Nat.le_of_dvd hn1 hd_dvd).trans hnu
    have hm_pos : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd_pos
    have hm_le : x.1 / x.2 ≤ u / x.2 := Nat.div_le_div_right hnu
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩
  · intro x hx y hy hxy
    rcases Finset.mem_sigma.mp hx with ⟨_, hdx⟩
    rcases Finset.mem_sigma.mp hy with ⟨_, hdy⟩
    have h1 : x.2 = y.2 := congrArg Sigma.fst hxy
    have h2 : x.1 / x.2 = y.1 / y.2 := by
      have := congrArg Sigma.snd hxy; simpa using this
    have hmx := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdx)
    have hmy := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdy)
    have hn_eq : x.1 = y.1 := by rw [← hmx, ← hmy, h2, h1]
    exact Sigma.ext hn_eq (by rw [h1])
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hd, hm⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmud⟩
    have hprod_pos : 0 < y.1 * y.2 := Nat.mul_pos hd1 hm1
    have hprod_le : y.1 * y.2 ≤ u := by
      have := (Nat.le_div_iff_mul_le hd1).mp hmud
      linarith [mul_comm y.2 y.1]
    refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩,
       Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, hprod_pos.ne'⟩⟩, ?_⟩
    ext
    · rfl
    · simp [Nat.mul_div_cancel_left _ hd1]
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hd⟩
    have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    dsimp only; rw [hmul]

/-- Universal truncation cutoff `D*(X)` for Astra's periodic rough-convolution engine. -/
def roughCutoffD (X : ℕ) : ℕ :=
  ⌊(X : ℝ) / (Real.exp (20 * (Real.log (4 * calY X)) ^ 2 + 10 * calY X) *
    (Real.log (X : ℝ)) ^ 4)⌋₊

/-- Helper scale inequalities for sufficiently large `X`. -/
lemma rough_scale_bounds {X : ℕ}
    (hX_big : Real.exp (Real.exp 20000000) ≤ (X : ℝ)) :
    let Y := calY X
    Real.exp 20 ≤ Y ∧ 16 ≤ Y ∧ 2 * Y ^ 2 ≤ Real.exp Y ∧
    20 * (Real.log (4 * Y)) ^ 2 ≤ Y ∧
    4 * Real.log (Real.log (X : ℝ)) ≤ Y ∧
    Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4 ≤ Real.exp (12 * Y) ∧
    Real.exp (12 * Y) ≤ (X : ℝ) ^ (1 / 4 : ℝ) ∧
    (X : ℝ) ^ (1 / 2 : ℝ) ≤ (roughCutoffD X : ℝ) ∧
    13 * Y * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_big
  have hlogX_ge : Real.exp 20000000 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_big
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  set Y : ℝ := calY X
  have hY_ge_e20 : Real.exp 20 ≤ Y := by
    dsimp only [Y, calY]
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
    rw [← Real.exp_mul] at h1; norm_num at h1; exact h1
  have hY_ge16 : 16 ≤ Y := by
    have : (16 : ℝ) ≤ Real.exp 20 := (by norm_num : (16 : ℝ) ≤ 20 + 1).trans (Real.add_one_le_exp 20)
    linarith
  have hY_pos : 0 < Y := by linarith
  have h2Y2 : 2 * Y ^ 2 ≤ Real.exp Y := by
    have h1 := Real.sum_le_exp_of_nonneg hY_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    nlinarith
  have hlogY_le : Real.log Y ≤ 4 * Y ^ (1 / 4 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hY_pos] at this; linarith
  have h20log : 20 * (Real.log (4 * Y)) ^ 2 ≤ Y := by
    have h4Y : Real.log (4 * Y) ≤ 2 * Real.log Y := by
      have h4 : (4 : ℝ) ≤ Y := by linarith
      rw [Real.log_mul (by norm_num) hY_pos.ne']
      linarith [Real.log_le_log (by norm_num) h4]
    have hlog4Y_nn : 0 ≤ Real.log (4 * Y) := Real.log_nonneg (by linarith)
    have hsq : (Real.log (4 * Y)) ^ 2 ≤ 64 * Y ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (4 * Y) ≤ 8 * Y ^ (1 / 4 : ℝ) := by linarith
      have h2 := pow_le_pow_left₀ hlog4Y_nn h1 2
      have h3 : (8 * Y ^ (1 / 4 : ℝ)) ^ 2 = 64 * Y ^ (1 / 2 : ℝ) := by
        rw [mul_pow, sq (Y ^ (1 / 4 : ℝ)), ← Real.rpow_add hY_pos]; norm_num
      linarith
    have h1280 : (1280 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
      have h1 : Real.exp 10 ≤ Y ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hY_ge_e20 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.exp_mul] at h; norm_num at h; exact h
      have h2 : (1280 : ℝ) ≤ Real.exp 10 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 6
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      linarith
    have hmul : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hY_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hY_pos (1 / 2 : ℝ)]
  have h4loglog : 4 * Real.log (Real.log (X : ℝ)) ≤ Y := by
    have hlogY : Real.log Y = (1 / 1000000 : ℝ) * Real.log (Real.log (X : ℝ)) := by
      dsimp only [Y, calY]; rw [Real.log_rpow hlogX_pos]
    have h4000 : (4000000 : ℝ) * Real.log Y ≤ Y := by
      have h1 : Real.log Y ≤ 20 * Y ^ (1 / 20 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 20 : ℝ))
        rw [Real.log_rpow hY_pos] at this; linarith
      have h2 : (80000000 : ℝ) ≤ Y ^ (19 / 20 : ℝ) := by
        have h' : Real.exp 19 ≤ Y ^ (19 / 20 : ℝ) := by
          have h := Real.rpow_le_rpow (Real.exp_pos _).le hY_ge_e20 (by norm_num : (0 : ℝ) ≤ 19 / 20)
          rw [← Real.exp_mul] at h; norm_num at h; exact h
        have h80 : (80000000 : ℝ) ≤ Real.exp 19 := by
          have he19 : Real.exp 19 = (Real.exp 1) ^ (19 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [he19]
          calc (80000000 : ℝ) ≤ (2.71 : ℝ) ^ (19 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (19 : ℕ) :=
                pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 19
        linarith
      have hmul : Y ^ (19 / 20 : ℝ) * Y ^ (1 / 20 : ℝ) = Y := by
        rw [← Real.rpow_add hY_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hY_pos (1 / 20 : ℝ)]
    linarith
  have hE_le : Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4 ≤ Real.exp (12 * Y) := by
    have hpow : (Real.log (X : ℝ)) ^ 4 = Real.exp (4 * Real.log (Real.log (X : ℝ))) := by
      have he4 : Real.exp (4 * Real.log (Real.log (X : ℝ))) = (Real.exp (Real.log (Real.log (X : ℝ)))) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he4, Real.exp_log hlogX_pos]
    rw [hpow, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h12Y_le : Real.exp (12 * Y) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have hX14 : (X : ℝ) ^ (1 / 4 : ℝ) = Real.exp ((1 / 4 : ℝ) * Real.log (X : ℝ)) := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm]
    rw [hX14]
    refine Real.exp_le_exp.mpr ?_
    have hY_le_log : 48 * Y ≤ Real.log (X : ℝ) := by
      have h1 : Y ^ (2 : ℝ) ≤ Real.log (X : ℝ) := by
        dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]
        have hlog1 : 1 ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
        exact (Real.rpow_le_rpow_of_exponent_le hlog1
          (by norm_num : (1 / 1000000 : ℝ) * 2 ≤ 1)).trans (by rw [Real.rpow_one])
      have hsq : Y ^ (2 : ℝ) = Y * Y := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hsq] at h1
      have hY48 : 48 ≤ Y := by
        have : (48 : ℝ) ≤ Real.exp 20 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        linarith
      nlinarith
    linarith
  have hD_ge_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (roughCutoffD X : ℝ) := by
    unfold roughCutoffD
    have hE_pos : 0 < Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4 := by
      positivity
    have hdiv_ge : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) /
        (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4) := by
      have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (X : ℝ) ^ (3 / 4 : ℝ) = (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) := by
            rw [eq_div_iff (Real.rpow_pos_of_pos hX_pos _).ne', hmul]
        _ ≤ _ := div_le_div_of_nonneg_left hX_pos.le hE_pos (hE_le.trans h12Y_le)
    have hfl := Nat.lt_floor_add_one
      ((X : ℝ) / (Real.exp (20 * (Real.log (4 * Y)) ^ 2 + 10 * Y) * (Real.log (X : ℝ)) ^ 4))
    have hgap : (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hX14_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h16 : (16 : ℝ) ≤ (X : ℝ) := by
          have h1 : (16 : ℝ) ≤ Real.exp 20000000 :=
            (by norm_num : (16 : ℝ) ≤ 20000000 + 1).trans (Real.add_one_le_exp 20000000)
          linarith [(by linarith : Real.exp 20000000 ≤ Real.exp 20000000 + 1).trans (Real.add_one_le_exp _)]
        have h := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h16' : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hX12_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith [Real.add_one_le_exp 20000000, Real.add_one_le_exp (Real.exp 20000000)]) (by norm_num)
      have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith
    linarith
  have h13Y : 13 * Y * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
    have h13_le_Y : 13 ≤ Y := by linarith
    have hY2_le : 13 * Y ≤ (Real.log (X : ℝ)) ^ (1 / 12 : ℝ) := by
      have hY2 : Y ^ (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 12 : ℝ) := by
        dsimp only [Y, calY]; rw [← Real.rpow_mul hlogX_pos.le]
        have hlog1 : 1 ≤ Real.log (X : ℝ) := by linarith [Real.add_one_le_exp 20000000]
        exact Real.rpow_le_rpow_of_exponent_le hlog1
          (by norm_num : (1 / 1000000 : ℝ) * 2 ≤ 1 / 12)
      have hsq : Y ^ (2 : ℝ) = Y * Y := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hsq] at hY2
      nlinarith
    calc 13 * Y * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ))
        ≤ (Real.log (X : ℝ)) ^ (1 / 12 : ℝ) * (Real.log (X : ℝ)) ^ (-(59 / 60 : ℝ)) :=
          mul_le_mul_of_nonneg_right hY2_le (by positivity)
      _ = (Real.log (X : ℝ)) ^ (-(9 / 10 : ℝ)) := by
          rw [← Real.rpow_add hlogX_pos]; congr 1; norm_num
  exact ⟨hY_ge_e20, hY_ge16, h2Y2, h20log, h4loglog, hE_le, h12Y_le, hD_ge_sqrt, h13Y⟩


end

end Conjectures.Goldbach.Ogp07.L4
