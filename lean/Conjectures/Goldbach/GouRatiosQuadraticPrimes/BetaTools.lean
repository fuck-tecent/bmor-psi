import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ZetaTools

/-!
Dirichlet beta function `B` tools for `GouRatiosQuadraticPrimes`:
* primitive character `chi4` mod `4` matching `cdFun`;
* `B s = DirichletCharacter.LFunction chi4 s` for all `s : ℂ`;
* nonvanishing `B s ≠ 0` on `Re s ≥ 1`;
* uniform upper and lower bounds on `Re s ≥ 1 + δ`;
* special value `B 1 = π / 4`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouQuadPrimes

noncomputable section

def cdFun (n : ℕ) : ℂ := if n % 4 = 1 then (1 : ℂ) else if n % 4 = 3 then -1 else 0

def BetaCond (B : ℂ → ℂ) : Prop :=
  Differentiable ℂ B ∧ ∀ s : ℂ, 1 < s.re →
    HasSum (fun n : ℕ => if n = 0 then 0 else cdFun n * (n : ℂ) ^ (-s)) (B s)

/-- The primitive Dirichlet character modulo `4` corresponding to `cdFun`. -/
def chi4 : DirichletCharacter ℂ 4 :=
  MulChar.ofUnitHom
    { toFun := fun u => if u = 1 then (1 : ℂˣ) else (-1 : ℂˣ)
      map_one' := by simp
      map_mul' := by
        intro a b
        have hu : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by
          intro u
          have hval : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
            have := u.isUnit
            fin_cases u <;> [left; right] <;> decide
          rcases hval with h | h
          · left; exact Units.ext h
          · right; exact Units.ext (by rw [h]; decide)
        have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by
          intro h; have := congrArg Units.val h; exact absurd this (by decide)
        rcases hu a with rfl | rfl <;> rcases hu b with rfl | rfl <;> simp [hne] }

lemma chi4_apply_nat (n : ℕ) : chi4 (n : ZMod 4) = cdFun n := by
  have hmod : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod n 4).symm
  rw [hmod]
  unfold cdFun
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  interval_cases h : n % 4
  · have hnu : ¬ IsUnit (0 : ZMod 4) := by decide
    simp [MulChar.map_nonunit chi4 hnu]
  · simp [chi4]
  · have hnu : ¬ IsUnit (2 : ZMod 4) := by decide
    simp [MulChar.map_nonunit chi4 hnu]
  · have hu : IsUnit (3 : ZMod 4) := by decide
    have hne : hu.unit ≠ 1 := by
      intro heq
      have hval : (hu.unit : ZMod 4) = 1 := by simpa using congrArg Units.val heq
      have h3 : (3 : ZMod 4) = 1 := by simpa [IsUnit.unit_spec] using hval
      exact absurd h3 (by decide)
    have hspec : (3 : ZMod 4) = (hu.unit : ZMod 4) := (IsUnit.unit_spec hu).symm
    change chi4 (3 : ZMod 4) = -1
    rw [hspec, chi4, MulChar.ofUnitHom_coe]
    simp [hne]

lemma chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  have hL : chi4 (3 : ZMod 4) = -1 := by simpa [cdFun] using chi4_apply_nat 3
  have hR : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
  rw [hL, hR] at h3
  norm_num at h3

theorem beta_eq_LFunction_chi4 {B : ℂ → ℂ} (hB : BetaCond B) :
    ∀ s : ℂ, B s = DirichletCharacter.LFunction chi4 s := by
  have hdiff2 : Differentiable ℂ (DirichletCharacter.LFunction chi4) :=
    fun s => DirichletCharacter.differentiableAt_LFunction chi4 s (Or.inr chi4_ne_one)
  have hev : B =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction chi4 := by
    have hopen2 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen2.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries chi4 hz, LSeries]
    rw [← (hB.2 z hz).tsum_eq]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term, chi4_apply_nat, div_eq_mul_inv, Complex.cpow_neg]
  exact fun s =>
    ((hB.1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hdiff2.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hev) (Set.mem_univ s)

theorem beta_ne_zero_of_one_le_re {B : ℂ → ℂ} (hB : BetaCond B) {s : ℂ} (hs : 1 ≤ s.re) :
    B s ≠ 0 := by
  rw [beta_eq_LFunction_chi4 hB s]
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) hs

theorem norm_beta_le_of_one_lt_re {B : ℂ → ℂ} (hB : BetaCond B) {s : ℂ} (hs : 1 < s.re) :
    ‖B s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hhas := hB.2 s hs
  have hsum_real := summable_nat_rpow_neg hs
  have hbd : ∀ n : ℕ, ‖if n = 0 then (0 : ℂ) else cdFun n * (n : ℂ) ^ (-s)‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, norm_mul]
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      have hcd : ‖cdFun n‖ ≤ 1 := by unfold cdFun; split_ifs <;> simp
      simpa using mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hpos.le (-s.re))
  have hsn : Summable (fun n : ℕ => ‖if n = 0 then (0 : ℂ) else cdFun n * (n : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsum_real
  have hle_tsum : ‖B s‖ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) := by
    rw [← hhas.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hbd hsum_real)
  exact hle_tsum.trans (tsum_nat_rpow_neg_le hs)

private lemma lseriesSummable_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  unfold LSeriesSummable
  refine Summable.of_norm_bounded (summable_nat_rpow_neg hs) fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [hn, ↓reduceIte, LSeries.term, norm_div]
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le]
    simpa [one_div] using div_le_div_of_nonneg_right (hf n) (Real.rpow_nonneg hpos.le s.re)

theorem norm_beta_ge_of_one_lt_re {B : ℂ → ℂ} (hB : BetaCond B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 + δ ≤ s.re → c ≤ ‖B s‖ := by
  refine ⟨(1 + 1 / δ)⁻¹, by positivity, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  rw [beta_eq_LFunction_chi4 hB s, DirichletCharacter.LFunction_eq_LSeries chi4 hs1]
  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * chi4 (n : ZMod 4)
  let g : ℕ → ℂ := fun n => chi4 (n : ZMod 4)
  have hf_bd : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n => by
    dsimp [f]; rw [norm_mul, chi4_apply_nat]
    have hμ : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hcd : ‖cdFun n‖ ≤ 1 := by unfold cdFun; split_ifs <;> simp
    simpa using mul_le_mul hμ hcd (norm_nonneg _) zero_le_one
  have hg_bd : ∀ n : ℕ, ‖g n‖ ≤ 1 := fun n => by
    dsimp [g]; rw [chi4_apply_nat]; unfold cdFun; split_ifs <;> simp
  have hsum_f : LSeriesSummable f s := lseriesSummable_of_norm_le_one hf_bd hs1
  have hsum_g : LSeriesSummable g s := lseriesSummable_of_norm_le_one hg_bd hs1
  have hconv : LSeries.convolution f g = LSeries.delta := by
    ext n
    by_cases hn : n = 0
    · simp [hn, LSeries.convolution, LSeries.delta]
    · simp only [LSeries.convolution_def, LSeries.delta]
      have hfac : ∀ d ∈ n.divisorsAntidiagonal,
          f d.1 * g d.2 = ((ArithmeticFunction.moebius d.1 : ℤ) : ℂ) * chi4 (n : ZMod 4) := by
        intro d hd
        have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
        dsimp [f, g]
        rw [mul_assoc, ← map_mul, ← Nat.cast_mul, hmul]
      rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul]
      have hsum_div : ∑ d ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius d.1 : ℤ) : ℂ) =
          ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) :=
        Nat.sum_divisorsAntidiagonal (f := fun a _ => ((ArithmeticFunction.moebius a : ℤ) : ℂ))
      rw [hsum_div]
      have hmoeb : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) = if n = 1 then 1 else 0 := by
        have h := congrArg (fun h : ArithmeticFunction ℤ => h n) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
        have hsum : ∑ x ∈ n.divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
          rw [← Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.moebius a)]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2 |> fun hn0 =>
            right_ne_zero_of_mul (by rwa [(Nat.mem_divisorsAntidiagonal.mp hx).1])
          simp [ArithmeticFunction.zeta_apply, hx2]
        rwa [hsum] at h
      have hmoebC : (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
          if n = 1 then 1 else 0 := by
        rw [← Int.cast_sum, hmoeb]; split_ifs <;> simp
      rw [hmoebC]
      split_ifs with h1
      · subst h1; simp
      · simp
  have hmul_eq : LSeries f s * LSeries g s = 1 := by
    rw [← LSeries_convolution' hsum_f hsum_g, hconv, LSeries_delta]; rfl
  have hf_norm : ‖LSeries f s‖ ≤ 1 + 1 / δ := by
    have hsum_δ := summable_nat_rpow_neg (show 1 < 1 + δ by linarith)
    have hle_n : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ)) := by
      intro n
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp only [hn, ↓reduceIte, LSeries.term, norm_div]
        have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        calc
          ‖f n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right (hf_bd n) (Real.rpow_nonneg hpos.le s.re)
          _ = (n : ℝ) ^ (-s.re) := by rw [Real.rpow_neg hpos.le, one_div]
          _ ≤ (n : ℝ) ^ (-(1 + δ)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_n hsum_δ
    refine ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle_n hsum_δ)).trans ?_
    simpa [add_sub_cancel_left] using tsum_nat_rpow_neg_le (show 1 < 1 + δ by linarith)
  have hprod : (1 : ℝ) = ‖LSeries f s‖ * ‖LSeries g s‖ := by rw [← norm_mul, hmul_eq, norm_one]
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc
    (1 : ℝ) = ‖LSeries f s‖ * ‖LSeries g s‖ := hprod
    _ ≤ (1 + 1 / δ) * ‖LSeries g s‖ := mul_le_mul_of_nonneg_right hf_norm (norm_nonneg _)

private lemma leibniz_grouped_tendsto_pi_div_four :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      ((1 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ)))
      atTop (𝓝 (Real.pi / 4)) := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ) =
        ∫ t in (0 : ℝ)..1, (t ^ (4 * k) - t ^ (4 * k + 2)) := by
    intro k
    rw [intervalIntegral.integral_sub ((continuous_pow (4 * k)).intervalIntegrable 0 1)
      ((continuous_pow (4 * k + 2)).intervalIntegrable 0 1), integral_pow, integral_pow]
    push_cast; ring
  have hsum_int : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((1 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ)) =
        ∫ t in (0 : ℝ)..1, (1 - t ^ (4 * N)) / (1 + t ^ 2) := by
    intro N
    simp_rw [hterm]
    rw [← intervalIntegral.integral_finsetSum (f := fun k t => t ^ (4 * k) - t ^ (4 * k + 2))
      fun k _ => ((continuous_pow (4 * k)).sub (continuous_pow (4 * k + 2))).intervalIntegrable 0 1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden, Finset.sum_mul]
    have hstep : ∀ k : ℕ, (t ^ (4 * k) - t ^ (4 * k + 2)) * (1 + t ^ 2) =
        t ^ (4 * k) - t ^ (4 * (k + 1)) := by
      intro k; rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, pow_add]; ring
    simp_rw [hstep]
    simpa using Finset.sum_range_sub' (fun k : ℕ => t ^ (4 * k)) N
  have hpi4 : ∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t ^ 2) = Real.pi / 4 := by
    have := integral_inv_one_add_sq (a := (0 : ℝ)) (b := 1)
    simpa [one_div, Real.arctan_one, Real.arctan_zero] using this
  have hdiff : ∀ N : ℕ,
      |(∑ k ∈ Finset.range N, ((1 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ))) -
        Real.pi / 4| ≤ 1 / ((4 * N + 1 : ℕ) : ℝ) := by
    intro N
    have hden_ne : ∀ t : ℝ, (1 : ℝ) + t ^ 2 ≠ 0 := fun t => by positivity
    have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ (4 * N)) / (1 + t ^ 2)) volume 0 1 :=
      ((continuous_const.sub (continuous_pow (4 * N))).div
        (continuous_const.add (continuous_pow 2)) hden_ne).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) volume 0 1 :=
      (continuous_const.div (continuous_const.add (continuous_pow 2)) hden_ne).intervalIntegrable 0 1
    rw [hsum_int N, ← hpi4, ← intervalIntegral.integral_sub hint1 hint2]
    have hrew : (fun t : ℝ => (1 - t ^ (4 * N)) / (1 + t ^ 2) - 1 / (1 + t ^ 2)) =
        fun t : ℝ => -(t ^ (4 * N) / (1 + t ^ 2)) := by ext t; ring
    rw [hrew, intervalIntegral.integral_neg, abs_neg]
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (4 * N) / (1 + t ^ 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht => div_nonneg (pow_nonneg ht.1 _) (by positivity)
    rw [abs_of_nonneg hnonneg]
    calc
      ∫ t in (0 : ℝ)..1, t ^ (4 * N) / (1 + t ^ 2)
        ≤ ∫ t in (0 : ℝ)..1, t ^ (4 * N) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (((continuous_pow (4 * N)).div (continuous_const.add (continuous_pow 2)) hden_ne).intervalIntegrable 0 1)
            ((continuous_pow (4 * N)).intervalIntegrable 0 1) fun t ht =>
            div_le_self (pow_nonneg ht.1 _) (by nlinarith)
      _ = 1 / ((4 * N + 1 : ℕ) : ℝ) := by rw [integral_pow]; push_cast; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq]
  refine (hdiff N).trans_lt ?_
  have h1 : 1 / ε < ((4 * N + 1 : ℕ) : ℝ) := by
    have : (N₀ : ℝ) ≤ ((4 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ 4 * N + 1)
    linarith
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp h1])

theorem beta_one_eq_pi_div_four {B : ℂ → ℂ} (hB : BetaCond B) :
    B 1 = ((Real.pi / 4 : ℝ) : ℂ) := by
  let g : ℝ → ℕ → ℝ := fun σ k => ((4 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((4 * k + 3 : ℕ) : ℝ) ^ (-σ)
  let bound : ℕ → ℝ := fun k => 4 / (((k + 1 : ℕ) : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      have := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
      exact this.congr fun n => by rw [one_div]
    exact ((h1.comp_injective Nat.succ_injective).mul_left 4).congr fun k => by
      dsimp [bound]; ring
  have hg_bd : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ k : ℕ, ‖g σ k‖ ≤ bound k := by
    intro σ hσ1 hσ2 k
    have ha : (0 : ℝ) < ((4 * k + 1 : ℕ) : ℝ) := by positivity
    have hab : ((4 * k + 1 : ℕ) : ℝ) ≤ ((4 * k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 * k + 1 ≤ 4 * k + 3)
    have hnn : 0 ≤ g σ k := by
      dsimp [g]
      have := Real.rpow_le_rpow_of_nonpos ha hab (by linarith : -σ ≤ 0)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hstep : g σ k = ∫ x in ((4 * k + 1 : ℕ) : ℝ)..((4 * k + 3 : ℕ) : ℝ), σ * x ^ (-σ - 1) := by
      have hderiv : ∀ x ∈ Set.uIcc ((4 * k + 1 : ℕ) : ℝ) ((4 * k + 3 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => -(t ^ (-σ))) (σ * x ^ (-σ - 1)) x := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
        have h1 := (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hx0.ne')).neg
        convert h1 using 1; ring
      have hcont : ContinuousOn (fun x : ℝ => σ * x ^ (-σ - 1))
          (Set.uIcc ((4 * k + 1 : ℕ) : ℝ) ((4 * k + 3 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp [g]; ring
    rw [hstep]
    have hbd_int : ∀ x ∈ Set.uIoc ((4 * k + 1 : ℕ) : ℝ) ((4 * k + 3 : ℕ) : ℝ),
        ‖σ * x ^ (-σ - 1)‖ ≤ 2 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have hx0 : 0 < x := lt_trans ha hx.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : x ^ (-σ - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        have hge : ((k + 1 : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast (by omega : k + 1 ≤ 4 * k + 1)) hx.1.le
        have h1' : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        calc
          x ^ (-σ - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1' (by linarith)
      have hrp2 : ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) = 1 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, one_div]
      calc
        σ * x ^ (-σ - 1) ≤ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [← hrp2]; exact mul_le_mul hσ2 h1 (by positivity) (by norm_num)
        _ = 2 / (((k + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
    have hlen : |((4 * k + 3 : ℕ) : ℝ) - ((4 * k + 1 : ℕ) : ℝ)| = 2 := by push_cast; norm_num
    rw [hlen, Real.norm_eq_abs, abs_of_nonneg (by rw [← hstep]; exact hnn)] at hle
    exact hle.trans (le_of_eq (by dsimp [bound]; ring))
  have hB_eq : ∀ σ : ℝ, 1 < σ → B (σ : ℂ) = ((∑' k : ℕ, g σ k : ℝ) : ℂ) := by
    intro σ hσ
    have hhas := hB.2 (σ : ℂ) (by simpa using hσ)
    have ht4 : Tendsto (fun N : ℕ => 4 * N) atTop atTop :=
      Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 4 * N by omega) tendsto_id
    have htB4 := hhas.tendsto_sum_nat.comp ht4
    have hsum_g : Summable (g σ) := by
      have hdom : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-σ)) :=
        ((summable_nat_rpow_neg hσ).comp_injective Nat.succ_injective).congr fun k => by simp
      refine Summable.of_norm_bounded (hdom.add hdom) fun k => ?_
      dsimp [g]
      have h1 := norm_sub_le (((4 * k + 1 : ℕ) : ℝ) ^ (-σ)) (((4 * k + 3 : ℕ) : ℝ) ^ (-σ))
      have hle1 : ‖((4 * k + 1 : ℕ) : ℝ) ^ (-σ)‖ ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 4 * k + 1)) (by linarith)
      have hle2 : ‖((4 * k + 3 : ℕ) : ℝ) ^ (-σ)‖ ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 4 * k + 3)) (by linarith)
      exact h1.trans (add_le_add hle1 hle2)
    have htG : Tendsto (fun N : ℕ => ((∑ k ∈ Finset.range N, g σ k : ℝ) : ℂ))
        atTop (𝓝 ((∑' k : ℕ, g σ k : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_g.hasSum.tendsto_sum_nat
    have hpart : ∀ N : ℕ,
        ((∑ k ∈ Finset.range N, g σ k : ℝ) : ℂ) =
          ∑ n ∈ Finset.range (4 * N), if n = 0 then 0 else cdFun n * (n : ℂ) ^ (-(σ : ℂ)) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Complex.ofReal_add, ih, show 4 * (m + 1) = 4 * m + 4 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hm0 : (4 * m) % 4 = 0 := by omega
        have hm1 : (4 * m + 1) % 4 = 1 := by omega
        have hm2 : (4 * m + 2) % 4 = 2 := by omega
        have hm3 : (4 * m + 3) % 4 = 3 := by omega
        have hne1 : 4 * m + 1 ≠ 0 := by omega
        have hne2 : 4 * m + 2 ≠ 0 := by omega
        have hne3 : 4 * m + 3 ≠ 0 := by omega
        have hcp1 : ((((4 * m + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) = ((4 * m + 1 : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            Complex.ofReal_cpow (Nat.cast_nonneg _)]
        have hcp3 : ((((4 * m + 3 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) = ((4 * m + 3 : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            Complex.ofReal_cpow (Nat.cast_nonneg _)]
        simp only [g, cdFun, hm0, hm1, hm2, hm3, hne1, hne2, hne3, ↓reduceIte,
          Complex.ofReal_sub, hcp1, hcp3]
        by_cases h0 : 4 * m = 0 <;> simp [h0] <;> ring
    have htG' : Tendsto (fun N : ℕ => ((∑ k ∈ Finset.range N, g σ k : ℝ) : ℂ)) atTop (𝓝 (B (σ : ℂ))) :=
      htB4.congr fun N => (hpart N).symm
    exact tendsto_nhds_unique htG' htG
  have hlim_tsum : Tendsto (fun σ : ℝ => ∑' k : ℕ, g σ k) (𝓝[>] (1 : ℝ)) (𝓝 (∑' k : ℕ, g 1 k)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k => ?_) ?_
    · have hc : ContinuousAt (fun σ : ℝ => g σ k) 1 := by
        dsimp [g]
        exact (ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl (by positivity))).sub
          (ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl (by positivity)))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ k
      exact hg_bd σ hσ.1.le hσ.2.le k
  have hval1 : ∑' k : ℕ, g 1 k = Real.pi / 4 := by
    have hsum1 : Summable (g 1) := Summable.of_norm_bounded hbound_sum (hg_bd 1 le_rfl (by norm_num))
    have ht1 := hsum1.hasSum.tendsto_sum_nat
    have hcongr : (fun N : ℕ => ∑ k ∈ Finset.range N, g 1 k) =
        fun N : ℕ => ∑ k ∈ Finset.range N,
          ((1 : ℝ) / ((4 * k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((4 * k + 3 : ℕ) : ℝ)) := by
      ext N; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [g]; rw [Real.rpow_neg_one, Real.rpow_neg_one, one_div, one_div]
    rw [hcongr] at ht1
    exact tendsto_nhds_unique ht1 leibniz_grouped_tendsto_pi_div_four
  have hlim_B1 : Tendsto (fun σ : ℝ => B (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (B 1)) := by
    have hc : ContinuousAt (fun σ : ℝ => B (σ : ℂ)) 1 :=
      (hB.1.continuous.comp Complex.continuous_ofReal).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_B2 : Tendsto (fun σ : ℝ => B (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [← hval1]
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_tsum).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hB_eq σ hσ).symm
  exact tendsto_nhds_unique hlim_B1 hlim_B2

end

end GouQuadPrimes
