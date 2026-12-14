import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEq
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.BohrAndFourierComplexity

/-!
# Dyadic Prime Supply and 3-Variable Arithmetic Cut Norm Foundation

Pure Mathlib module (zero `Main`, zero `P792`):
- `dyadicPrimeSupply_proved : DyadicPrimeSupplyProp` via Erdos-Bertrand factorization,
- `IndepOf3`, `CutTest3`, `cutCorr3`, `CutSmall3` (definitionally identical to `GreenTao.CutSmall 3`),
- `u3Pow8C` (definitionally identical to `U3InverseEnergy.u3NormPow8`) and `u3Pow8Real`,
- triangle inequality, L1 domination, signed and complex test-function extensions for `CutSmall3`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

/-! ## Section 1: Unconditional Dyadic Prime Supply (`DyadicPrimeSupplyProp`) -/

private lemma centralBinom_le_dyadic_prod {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have h2n_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  let S : Finset ℕ := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hcb_S : n.centralBinom = ∏ p ∈ S, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    symm
    refine Finset.prod_filter_of_ne fun p _ hp => ?_
    contrapose hp
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, pow_zero]
  let Slo : Finset ℕ := S.filter (fun p => p ≤ 2 * n / 3)
  let Shi : Finset ℕ := S.filter (fun p => n < p)
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hsub : Slo ∪ Shi ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcb_split : n.centralBinom = (∏ p ∈ Slo, f p) * (∏ p ∈ Shi, f p) := by
    rw [hcb_S, ← Finset.prod_union hdisj]
    symm
    refine Finset.prod_subset hsub fun p hpS hpnot => ?_
    simp only [Finset.mem_union, Slo, Shi, Finset.mem_filter, hpS, true_and, not_or, not_le,
      not_lt] at hpnot
    have h3p : 2 * n < 3 * p := by omega
    dsimp only [f]
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpnot.2 h3p, pow_zero]
  have hSlo_eq : Slo = (Finset.range (2 * n / 3 + 1)).filter Nat.Prime := by
    ext p
    simp only [Slo, S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨by omega, hp⟩, fun ⟨hlt, hp⟩ => ⟨⟨by omega, hp⟩, by omega⟩⟩
  have hShi_eq : Shi = (Finset.Ioc n (2 * n)).filter Nat.Prime := by
    ext p
    simp only [Shi, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨hlt, hp⟩, hgt⟩ => ⟨⟨hgt, by omega⟩, hp⟩, fun ⟨⟨hgt, hle⟩, hp⟩ => ⟨⟨by omega, hp⟩, hgt⟩⟩
  have hlo_le : ∏ p ∈ Slo, f p ≤ (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Slo (· ≤ Nat.sqrt (2 * n))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod fun p _ =>
        (Nat.pow_factorization_choose_le (show 0 < 2 * n by omega) : f p ≤ 2 * n)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right h2n_pos ?_
      have hsubI : Slo.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) :=
        fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpSlo, hle⟩
          have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpSlo).1).2
          exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hle⟩
      exact (Finset.card_le_card hsubI).trans_eq (by simp)
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod (g := fun p => p) fun p hp => ?_).trans ?_
      · rcases Finset.mem_filter.mp hp with ⟨hpSlo, hgt⟩
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpSlo).1).2
        have hsq : 2 * n < p ^ 2 := Nat.sqrt_lt'.mp (not_le.mp hgt)
        have hfac : n.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
        exact (Nat.pow_le_pow_right hpr.pos hfac).trans_eq (pow_one p)
      · rw [hSlo_eq]
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hhi_le : ∏ p ∈ Shi, f p ≤ (2 * n) ^ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
    rw [hShi_eq]
    refine (Finset.prod_le_prod fun p _ =>
      (Nat.pow_factorization_choose_le (show 0 < 2 * n by omega) : f p ≤ 2 * n)).trans_eq ?_
    rw [Finset.prod_const]
  rw [hcb_split]
  exact Nat.mul_le_mul hlo_le hhi_le

/-- Unconditional Chebyshev-Bertrand dyadic prime supply: for all `m >= 24`,
`(1 / 6) * 2^m / m <= (dyadicPrimes m).card`. -/
theorem dyadicPrimeSupply_proved : DyadicPrimeSupplyProp := by
  refine ⟨1 / 6, by norm_num, 24, by omega, fun m hm => ?_⟩
  set n : ℕ := 2 ^ m
  have hn_gt4 : 4 ≤ n := by
    have : 2 ^ 24 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    dsimp only [n]; omega
  have hcb_lo : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn_gt4
  have hcb_hi := centralBinom_le_dyadic_prod (show 2 < n by omega)
  have h2m1 : 2 * n = 2 ^ (m + 1) := by dsimp only [n]; ring
  have hdyad_eq : (Finset.Ioc n (2 * n)).filter Nat.Prime = dyadicPrimes m := by
    simp only [dyadicPrimes, h2m1, n]
  rw [hdyad_eq] at hcb_hi
  have hnat_ineq : 4 ^ n ≤ n * ((2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) *
      (2 * n) ^ (dyadicPrimes m).card) :=
    hcb_lo.le.trans (Nat.mul_le_mul_left n hcb_hi)
  have hreal_ineq : ((4 : ℝ) ^ n) ≤
      (n : ℝ) * (((2 * (n : ℝ)) ^ (Nat.sqrt (2 * n))) * ((4 : ℝ) ^ (2 * n / 3)) *
        ((2 * (n : ℝ)) ^ (dyadicPrimes m).card)) := by
    exact_mod_cast hnat_ineq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ineq := Real.log_le_log (by positivity) hreal_ineq
  rw [Real.log_pow, Real.log_mul hn_pos.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlogn : Real.log (n : ℝ) = (m : ℝ) * Real.log 2 := by
    dsimp only [n]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2n : Real.log (2 * (n : ℝ)) = ((m : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) hn_pos.ne', hlogn]; ring
  rw [hlog4, hlogn, hlog2n] at hlog_ineq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv_le : ((2 * n / 3 : ℕ) : ℝ) ≤ (2 : ℝ) * (n : ℝ) / 3 := by
    have h1 : (2 * n / 3) * 3 ≤ 2 * n := Nat.div_mul_le_self (2 * n) 3
    have h2 : ((2 * n / 3 : ℕ) : ℝ) * 3 ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    linarith
  have hstep : (2 / 3 : ℝ) * (n : ℝ) ≤
      (m : ℝ) + (Nat.sqrt (2 * n) : ℝ) * ((m : ℝ) + 1) +
        ((dyadicPrimes m).card : ℝ) * ((m : ℝ) + 1) := by
    have hmul : (2 / 3 : ℝ) * (n : ℝ) * Real.log 2 ≤
        ((m : ℝ) + (Nat.sqrt (2 * n) : ℝ) * ((m : ℝ) + 1) +
          ((dyadicPrimes m).card : ℝ) * ((m : ℝ) + 1)) * Real.log 2 := by
      nlinarith [hlog_ineq, hdiv_le, hlog2_pos]
    exact le_of_mul_le_mul_right hmul hlog2_pos
  set r : ℕ := m / 2
  have hr12 : 12 ≤ r := by dsimp only [r]; omega
  have hsqrt_le : Nat.sqrt (2 * n) ≤ 2 * 2 ^ r := by
    by_contra hgt
    have h1 : 2 * 2 ^ r + 1 ≤ Nat.sqrt (2 * n) := by omega
    have h2 := Nat.le_sqrt.mp h1
    have h3 : 2 * n ≤ 2 ^ (2 * r + 2) := by
      rw [h2m1]; exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [r]; omega)
    have h4 : (2 * 2 ^ r) * (2 * 2 ^ r) = 2 ^ (2 * r + 2) := by
      rw [show 2 * r + 2 = (r + 1) + (r + 1) by omega, pow_add, pow_succ]; ring
    have h5 : (2 * 2 ^ r) * (2 * 2 ^ r) < (2 * 2 ^ r + 1) * (2 * 2 ^ r + 1) := by
      have : (2 * 2 ^ r + 1) * (2 * 2 ^ r + 1) = (2 * 2 ^ r) * (2 * 2 ^ r) + 4 * 2 ^ r + 1 := by ring
      omega
    omega
  have h2r_sq : 2 ^ r * 2 ^ r ≤ n := by
    dsimp only [n]; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by dsimp only [r]; omega)
  have hcube : r ^ 3 ≤ 2 ^ r := cube_le_two_pow (by omega)
  have h27r : 27 * r ≤ 2 ^ r := by
    have h27 : 27 ≤ r * r := by nlinarith only [hr12]
    have hmul : 27 * r ≤ r ^ 3 := by
      calc 27 * r ≤ (r * r) * r := Nat.mul_le_mul_right r h27
        _ = r ^ 3 := by ring
    omega
  have hsmall_nat : 3 * (m + Nat.sqrt (2 * n) * (m + 1)) ≤ n := by
    have hm_le : 9 * (m + 1) ≤ 27 * r := by dsimp only [r]; omega
    have h1 : m ≤ 2 ^ r * (m + 1) := by
      have h2r1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      nlinarith
    have h2 : Nat.sqrt (2 * n) * (m + 1) ≤ 2 * 2 ^ r * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) hsqrt_le
    have h3 : 3 * (m + Nat.sqrt (2 * n) * (m + 1)) ≤ 9 * 2 ^ r * (m + 1) := by linarith
    have h4 : 9 * 2 ^ r * (m + 1) ≤ 27 * r * 2 ^ r := by
      calc 9 * 2 ^ r * (m + 1) = 2 ^ r * (9 * (m + 1)) := by ring
        _ ≤ 2 ^ r * (27 * r) := Nat.mul_le_mul_left (2 ^ r) hm_le
        _ = 27 * r * 2 ^ r := by ring
    have h5 : 27 * r * 2 ^ r ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) h27r
    omega
  have hsmall_real : (m : ℝ) + (Nat.sqrt (2 * n) : ℝ) * ((m : ℝ) + 1) ≤ (1 / 3 : ℝ) * (n : ℝ) := by
    have hcast : (3 : ℝ) * ((m : ℝ) + (Nat.sqrt (2 * n) : ℝ) * ((m : ℝ) + 1)) ≤ (n : ℝ) := by
      exact_mod_cast hsmall_nat
    linarith
  have hcard_m1 : (1 / 3 : ℝ) * (n : ℝ) ≤ ((dyadicPrimes m).card : ℝ) * ((m : ℝ) + 1) := by
    linarith
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_iff₀ hm_pos]
  nlinarith [Nat.cast_nonneg (α := ℝ) (dyadicPrimes m).card]

/-! ## Section 2: 3-Variable Cut Norm and Gowers U3 Norm Definitions -/

/-- `g : (Fin 3 → α) → β` does not depend on coordinate `i`. -/
def IndepOf3 {α β : Type*} (i : Fin 3) (g : (Fin 3 → α) → β) : Prop :=
  ∀ x y : Fin 3 → α, (∀ j : Fin 3, j ≠ i → x j = y j) → g x = g y

/-- `[0, 1]`-valued test family for the 3-variable arithmetic cut norm. -/
def CutTest3 {α : Type*} (u : Fin 3 → (Fin 3 → α) → ℝ) : Prop :=
  (∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) ∧ ∀ i, IndepOf3 i (u i)

/-- 3-variable arithmetic cut correlation on `ZMod P`. -/
def cutCorr3 (P : ℕ) [NeZero P] (f : ZMod P → ℝ) (u : Fin 3 → (Fin 3 → ZMod P) → ℝ) : ℝ :=
  (∑ x : Fin 3 → ZMod P, f (∑ i : Fin 3, x i) * ∏ i : Fin 3, u i x) / (P : ℝ) ^ 3

/-- 3-variable arithmetic cut norm bound on `ZMod P` (definitionally identical to `GreenTao.CutSmall 3`). -/
def CutSmall3 (P : ℕ) [NeZero P] (f : ZMod P → ℝ) (ε : ℝ) : Prop :=
  ∀ u : Fin 3 → (Fin 3 → ZMod P) → ℝ, CutTest3 u → |cutCorr3 P f u| ≤ ε

/-- Complex 8th power of Gowers `U^3(ZMod P)` norm (definitionally identical to `U3InverseEnergy.u3NormPow8`). -/
abbrev u3Pow8C {P : ℕ} [NeZero P] (f : ZMod P → ℂ) : ℝ :=
  (P : ℝ)⁻¹ ^ 4 * (∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P, ∑ h₃ : ZMod P,
    f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * starRingEnd ℂ (f (x + h₃)) *
    f (x + h₁ + h₂) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * starRingEnd ℂ (f (x + h₁ + h₂ + h₃))).re

/-- Real 8th power of Gowers `U^3(ZMod P)` norm. -/
def u3Pow8Real {P : ℕ} [NeZero P] (f : ZMod P → ℝ) : ℝ :=
  (P : ℝ)⁻¹ ^ 4 * ∑ x : ZMod P, ∑ h₁ : ZMod P, ∑ h₂ : ZMod P, ∑ h₃ : ZMod P,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₃) *
    f (x + h₁ + h₂) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

lemma u3Pow8C_ofReal {P : ℕ} [NeZero P] (f : ZMod P → ℝ) :
    u3Pow8C (fun x => (f x : ℂ)) = u3Pow8Real f := by
  unfold u3Pow8C u3Pow8Real
  congr 1
  simp only [Complex.conj_ofReal]
  have hcast : ∀ (a b c d e g k l : ℝ),
      ((a : ℂ) * (b : ℂ) * (c : ℂ) * (d : ℂ) * (e : ℂ) * (g : ℂ) * (k : ℂ) * (l : ℂ)) =
        ((a * b * c * d * e * g * k * l : ℝ) : ℂ) := by
    intros; push_cast; rfl
  simp_rw [hcast, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma cutSmall3_mono {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {ε₁ ε₂ : ℝ}
    (h : CutSmall3 P f ε₁) (hle : ε₁ ≤ ε₂) : CutSmall3 P f ε₂ :=
  fun u hu => (h u hu).trans hle

lemma cutSmall3_add {P : ℕ} [NeZero P] {f g : ZMod P → ℝ} {ε₁ ε₂ : ℝ}
    (hf : CutSmall3 P f ε₁) (hg : CutSmall3 P g ε₂) :
    CutSmall3 P (fun x => f x + g x) (ε₁ + ε₂) := by
  intro u hu
  have heq : cutCorr3 P (fun x => f x + g x) u = cutCorr3 P f u + cutCorr3 P g u := by
    unfold cutCorr3
    simp_rw [add_mul, Finset.sum_add_distrib, add_div]
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (hf u hu) (hg u hu))

lemma cutSmall3_sub {P : ℕ} [NeZero P] {f g : ZMod P → ℝ} {ε₁ ε₂ : ℝ}
    (hf : CutSmall3 P f ε₁) (hg : CutSmall3 P g ε₂) :
    CutSmall3 P (fun x => f x - g x) (ε₁ + ε₂) := by
  intro u hu
  have heq : cutCorr3 P (fun x => f x - g x) u = cutCorr3 P f u - cutCorr3 P g u := by
    unfold cutCorr3
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_div]
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add (hf u hu) (hg u hu))

lemma cutSmall3_smul {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {ε : ℝ} (c : ℝ)
    (hf : CutSmall3 P f ε) : CutSmall3 P (fun x => c * f x) (|c| * ε) := by
  intro u hu
  have heq : cutCorr3 P (fun x => c * f x) u = c * cutCorr3 P f u := by
    unfold cutCorr3
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_div_assoc]
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf u hu) (abs_nonneg c)

private def sum3Equiv (P : ℕ) : ZMod P × (ZMod P × ZMod P) ≃ (Fin 3 → ZMod P) where
  toFun p := ![p.1 - p.2.1 - p.2.2, p.2.1, p.2.2]
  invFun x := (x 0 + x 1 + x 2, (x 1, x 2))
  left_inv p := by rcases p with ⟨s, a, b⟩; refine Prod.ext ?_ rfl; simp; ring
  right_inv x := by funext i; fin_cases i <;> simp; ring

lemma sum_comp_sum3 {P : ℕ} [NeZero P] (g : ZMod P → ℝ) :
    ∑ x : Fin 3 → ZMod P, g (∑ i : Fin 3, x i) = (P : ℝ) ^ 2 * ∑ s : ZMod P, g s := by
  rw [← Equiv.sum_comp (sum3Equiv P), Fintype.sum_prod_type]
  have harg : ∀ s : ZMod P, ∀ ab : ZMod P × ZMod P,
      (∑ i : Fin 3, sum3Equiv P (s, ab) i) = s := fun s ab => by
    rw [Fin.sum_univ_three]; simp [sum3Equiv]; ring
  simp_rw [harg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum]
  push_cast; ring

lemma cutSmall3_of_l1 {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {ε : ℝ}
    (hl1 : (∑ x : ZMod P, |f x|) / (P : ℝ) ≤ ε) : CutSmall3 P f ε := by
  intro u hu
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  unfold cutCorr3
  rw [abs_div, abs_of_pos (pow_pos hPpos 3)]
  have hprod_le : ∀ x : Fin 3 → ZMod P, |∏ i : Fin 3, u i x| ≤ 1 := fun x => by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun i _ => abs_nonneg _) fun i _ => by
      rw [abs_of_nonneg (hu.1 i x).1]; exact (hu.1 i x).2).trans_eq Finset.prod_const_one
  calc |∑ x : Fin 3 → ZMod P, f (∑ i : Fin 3, x i) * ∏ i : Fin 3, u i x| / (P : ℝ) ^ 3
      ≤ (∑ x : Fin 3 → ZMod P, |f (∑ i : Fin 3, x i) * ∏ i : Fin 3, u i x|) / (P : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ x : Fin 3 → ZMod P, |f (∑ i : Fin 3, x i)|) / (P : ℝ) ^ 3 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hprod_le x) (abs_nonneg _)).trans_eq (mul_one _)
    _ = ((P : ℝ) ^ 2 * ∑ s : ZMod P, |f s|) / (P : ℝ) ^ 3 := by
        rw [sum_comp_sum3 (fun s => |f s|)]
    _ = (∑ s : ZMod P, |f s|) / (P : ℝ) := by field_simp [hPpos.ne']
    _ ≤ ε := hl1

lemma abs_avg_le_of_cutSmall3 {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {ε : ℝ}
    (hf : CutSmall3 P f ε) : |(∑ x : ZMod P, f x) / (P : ℝ)| ≤ ε := by
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hu : CutTest3 (fun (_ : Fin 3) (_ : Fin 3 → ZMod P) => (1 : ℝ)) :=
    ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ => rfl⟩
  have h := hf _ hu
  unfold cutCorr3 at h
  simp only [Finset.prod_const_one, mul_one, sum_comp_sum3] at h
  rwa [show (P : ℝ) ^ 2 * (∑ s : ZMod P, f s) / (P : ℝ) ^ 3 = (∑ s : ZMod P, f s) / (P : ℝ) by
    field_simp [hPne]] at h

lemma abs_cutCorr3_signed_le {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {ε : ℝ}
    (hf : CutSmall3 P f ε) (v : Fin 3 → (Fin 3 → ZMod P) → ℝ)
    (hv_b : ∀ i x, |v i x| ≤ 1) (hv_ind : ∀ i, IndepOf3 i (v i)) :
    |cutCorr3 P f v| ≤ 8 * ε := by
  let vp : Fin 3 → Bool → (Fin 3 → ZMod P) → ℝ := fun i b x =>
    if b then max (v i x) 0 else max (-(v i x)) 0
  have hvp_test : ∀ s : Fin 3 → Bool, CutTest3 (fun i => vp i (s i)) := fun s => by
    refine ⟨fun i x => ?_, fun i x y hxy => ?_⟩
    · dsimp only [vp]
      cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte, le_max_iff, max_le_iff]
      · exact ⟨Or.inr le_rfl, by linarith [(abs_le.mp (hv_b i x)).1], zero_le_one⟩
      · exact ⟨Or.inr le_rfl, (abs_le.mp (hv_b i x)).2, zero_le_one⟩
    · dsimp only [vp]; rw [hv_ind i x y hxy]
  have hdecomp : ∀ i x, v i x = vp i true x - vp i false x := fun i x => by
    dsimp only [vp]; simp only [↓reduceIte, Bool.false_eq_true]
    rcases le_or_gt 0 (v i x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
  let sgn : (Fin 3 → Bool) → ℝ := fun s => ∏ i : Fin 3, if s i then (1 : ℝ) else (-1 : ℝ)
  have hprod : ∀ x : Fin 3 → ZMod P,
      ∏ i : Fin 3, v i x = ∑ s : Fin 3 → Bool, sgn s * ∏ i : Fin 3, vp i (s i) x := fun x => by
    have h1 : ∏ i : Fin 3, v i x =
        ∏ i : Fin 3, ∑ b : Bool, (if b then (1 : ℝ) else (-1 : ℝ)) * vp i b x :=
      Finset.prod_congr rfl fun i _ => by rw [Fintype.sum_bool, hdecomp i x]; simp; ring
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]
  have hcorr : cutCorr3 P f v = ∑ s : Fin 3 → Bool, sgn s * cutCorr3 P f (fun i => vp i (s i)) := by
    unfold cutCorr3
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => by ring
  rw [hcorr]
  calc |∑ s : Fin 3 → Bool, sgn s * cutCorr3 P f (fun i => vp i (s i))|
      ≤ ∑ s : Fin 3 → Bool, |sgn s * cutCorr3 P f (fun i => vp i (s i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin 3 → Bool, ε := Finset.sum_le_sum fun s _ => by
        have hsgn : |sgn s| = 1 := by
          dsimp only [sgn]; rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun i _ => by cases s i <;> simp
        rw [abs_mul, hsgn, one_mul]
        exact hf _ (hvp_test s)
    _ = 8 * ε := by
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 3 → Bool) = 8 by decide]
        norm_num

lemma norm_cutCorr3_complex_le_of_real_bound {P : ℕ} [NeZero P] (f : ZMod P → ℝ)
    (v : Fin 3 → (Fin 3 → ZMod P) → ℂ)
    (hv_b : ∀ i x, ‖v i x‖ ≤ 1) (hv_ind : ∀ i, IndepOf3 i (v i))
    {B : ℝ}
    (hB : ∀ w : Fin 3 → (Fin 3 → ZMod P) → ℝ,
      (∀ i x, |w i x| ≤ 1) → (∀ i, IndepOf3 i (w i)) → |cutCorr3 P f w| ≤ B) :
    ‖(P : ℂ)⁻¹ ^ 3 * ∑ x : Fin 3 → ZMod P, (f (∑ i : Fin 3, x i) : ℂ) * ∏ i : Fin 3, v i x‖ ≤
      8 * B := by
  let comp : Fin 3 → Bool → (Fin 3 → ZMod P) → ℝ := fun i b x =>
    if b then (v i x).im else (v i x).re
  let ufac : Bool → ℂ := fun b => if b then Complex.I else 1
  have hprod : ∀ x : Fin 3 → ZMod P,
      ∏ i : Fin 3, v i x =
        ∑ s : Fin 3 → Bool, (∏ i : Fin 3, ufac (s i)) * ((∏ i : Fin 3, comp i (s i) x : ℝ) : ℂ) := fun x => by
    have h1 : ∏ i : Fin 3, v i x =
        ∏ i : Fin 3, ∑ b : Bool, ufac b * (comp i b x : ℂ) :=
      Finset.prod_congr rfl fun i _ => by
        rw [Fintype.sum_bool]
        dsimp only [ufac, comp]
        simp only [↓reduceIte, Bool.false_eq_true, one_mul]
        rw [mul_comm Complex.I, add_comm, Complex.re_add_im]
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  have hsum :
      (P : ℂ)⁻¹ ^ 3 * ∑ x : Fin 3 → ZMod P, (f (∑ i : Fin 3, x i) : ℂ) * ∏ i : Fin 3, v i x =
        ∑ s : Fin 3 → Bool, (∏ i : Fin 3, ufac (s i)) *
          ((cutCorr3 P f (fun i => comp i (s i)) : ℝ) : ℂ) := by
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold cutCorr3
    push_cast
    rw [div_eq_inv_mul, inv_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  calc ‖∑ s : Fin 3 → Bool, (∏ i : Fin 3, ufac (s i)) *
          ((cutCorr3 P f (fun i => comp i (s i)) : ℝ) : ℂ)‖
      ≤ ∑ s : Fin 3 → Bool, ‖(∏ i : Fin 3, ufac (s i)) *
          ((cutCorr3 P f (fun i => comp i (s i)) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Fin 3 → Bool, B := Finset.sum_le_sum fun s _ => by
        rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
        have hu1 : ∏ i : Fin 3, ‖ufac (s i)‖ = 1 :=
          Finset.prod_eq_one fun i _ => by cases s i <;> simp [ufac]
        rw [hu1, one_mul]
        refine hB (fun i => comp i (s i)) (fun i x => ?_) (fun i x y hxy => ?_)
        · dsimp only [comp]; cases s i
          · exact (Complex.abs_re_le_norm (v i x)).trans (hv_b i x)
          · exact (Complex.abs_im_le_norm (v i x)).trans (hv_b i x)
        · dsimp only [comp]; rw [hv_ind i x y hxy]
    _ = 8 * B := by
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 3 → Bool) = 8 by decide]
        norm_num

lemma norm_cutCorr3_complex_le {P : ℕ} [NeZero P] {f : ZMod P → ℝ} {ε : ℝ}
    (hf : CutSmall3 P f ε) (v : Fin 3 → (Fin 3 → ZMod P) → ℂ)
    (hv_b : ∀ i x, ‖v i x‖ ≤ 1) (hv_ind : ∀ i, IndepOf3 i (v i)) :
    ‖(P : ℂ)⁻¹ ^ 3 * ∑ x : Fin 3 → ZMod P, (f (∑ i : Fin 3, x i) : ℂ) * ∏ i : Fin 3, v i x‖ ≤
      64 * ε := by
  calc _ ≤ 8 * (8 * ε) :=
        norm_cutCorr3_complex_le_of_real_bound f v hv_b hv_ind
          (fun w hwb hwi => abs_cutCorr3_signed_le hf w hwb hwi)
    _ = 64 * ε := by ring

end

end MrtTt2018
