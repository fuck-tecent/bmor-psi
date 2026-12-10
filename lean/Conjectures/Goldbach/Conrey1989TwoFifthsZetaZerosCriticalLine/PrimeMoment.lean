import Mathlib
import Main
import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.Conrey1989TwoFifthsZetaZerosCriticalLine.SmoothRamp

/-!
# Prime Dirichlet polynomial second-moment and cross-term bounds for Conrey (1989)

Uses `RhSchoenfeldPsi` (via `Main.riemannHypothesis`) and
`MontgomeryVaughan1974HilbertInequalityDirichletPolynomials` to bound the
mean square and log-weighted cross integral of the prime polynomial `primePoly L₀ t`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Finset
open scoped BigOperators Topology

namespace Conrey1989

def primeCoeff (L₀ : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * kernG L₀ (Real.log (n : ℝ))

def primePoly (L₀ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp L₀⌋₊,
    (primeCoeff L₀ n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))

lemma riemannZeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs h1 hz
  have hL : (1 : DirichletCharacter ℂ 1).LFunction s ≠ 0 :=
    LFunction_ne_zero_of_half_lt_re 1 1 s hs (Or.inr h1)
  rw [DirichletCharacter.LFunction_modOne_eq] at hL
  exact hL hz

lemma exists_psi_linear_upper :
    ∃ C_ψ : ℝ, 0 ≤ C_ψ ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) ≤ (101 / 100 : ℝ) * x + C_ψ := by
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi riemannZeta_ne_zero_of_half_lt_re
  have htend : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      h1.tendsto_div_nhds_zero
    have h3 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      h2.pow 2
    rw [zero_pow (by norm_num)] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
    norm_num
  have hev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ) ≤ 8 * Real.pi / 100 := by
    have hlt := htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 8 * Real.pi / 100))
    exact hlt.mono fun x hx => hx.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  set X₀ : ℝ := max 73.2 (max X₁ 1)
  have hX₀_ge1 : 1 ≤ X₀ := le_trans (le_max_right X₁ 1) (le_max_right _ _)
  set C_ψ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X₀⌋₊, ArithmeticFunction.vonMangoldt n
  have hC_nn : 0 ≤ C_ψ :=
    Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨C_ψ, hC_nn, fun x hx1 => ?_⟩
  by_cases hbig : X₀ ≤ x
  · have hx73 : (73.2 : ℝ) ≤ x := le_trans (le_max_left _ _) hbig
    have hxX₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbig
    have hxpos : 0 < x := by linarith
    have hsb := hsch x hx73
    have hpsi : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) ≤
        x + Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
      linarith [(abs_le.mp hsb).2]
    have hratio := hX₁ x hxX₁
    have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have hsqrt_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hpi8 : 0 < 8 * Real.pi := by positivity
    have herr : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ (1 / 100 : ℝ) * x := by
      have hmul : (Real.log x) ^ 2 ≤ (8 * Real.pi / 100) * x ^ (1 / 2 : ℝ) :=
        (div_le_iff₀ hsqrt_pos).mp hratio
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      rw [div_le_iff₀ hpi8]
      calc Real.sqrt x * (Real.log x) ^ 2
          ≤ Real.sqrt x * ((8 * Real.pi / 100) * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg x)
        _ = (8 * Real.pi / 100) * (Real.sqrt x * Real.sqrt x) := by rw [← hsqrt_eq]; ring
        _ = (1 / 100 : ℝ) * x * (8 * Real.pi) := by rw [hsq]; ring
    linarith
  · have hleX : x ≤ X₀ := le_of_not_ge hbig
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊X₀⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hleX)
    have hleC : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) ≤ C_ψ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    linarith

def diagWeight (L₀ x : ℝ) : ℝ :=
  (Real.log x / x) * (1 - Real.log x / L₀) ^ 2

def diagAntideriv (L₀ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log x) ^ 2 - (2 / (3 * L₀)) * (Real.log x) ^ 3 +
    (1 / (4 * L₀ ^ 2)) * (Real.log x) ^ 4

lemma hasDerivAt_diagAntideriv {L₀ x : ℝ} (hL : 0 < L₀) (hx : 0 < x) :
    HasDerivAt (diagAntideriv L₀) (diagWeight L₀ x) x := by
  unfold diagAntideriv diagWeight
  have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx.ne'
  have h2 := (hlog.pow 2).const_mul (1 / 2 : ℝ)
  have h3 := (hlog.pow 3).const_mul (2 / (3 * L₀))
  have h4 := (hlog.pow 4).const_mul (1 / (4 * L₀ ^ 2))
  have htot := (h2.sub h3).add h4
  have hval : (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * Real.log x ^ (2 - 1) * x⁻¹) -
      2 / (3 * L₀) * (((3 : ℕ) : ℝ) * Real.log x ^ (3 - 1) * x⁻¹) +
      1 / (4 * L₀ ^ 2) * (((4 : ℕ) : ℝ) * Real.log x ^ (4 - 1) * x⁻¹) =
      Real.log x / x * (1 - Real.log x / L₀) ^ 2 := by
    norm_num
    field_simp [hL.ne', hx.ne']
    ring
  rwa [hval] at htot

lemma diagWeight_antitone {L₀ : ℝ} (hL : 4 ≤ L₀) :
    AntitoneOn (diagWeight L₀) (Icc 3 (Real.exp L₀)) := by
  have hLpos : 0 < L₀ := by linarith
  have hconv : Convex ℝ (Icc (3 : ℝ) (Real.exp L₀)) := convex_Icc _ _
  refine antitoneOn_of_deriv_nonpos hconv ?_ ?_ ?_
  · unfold diagWeight
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.div (Real.continuousOn_log.mono fun x hx => ?_) continuousOn_id (fun x hx => ?_)
      · exact ne_of_gt (by linarith [hx.1])
      · exact ne_of_gt (by linarith [hx.1])
    · exact (continuousOn_const.sub ((Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])).div_const L₀)).pow 2
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hxpos.ne'
    have h1 : HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log x) / x ^ 2) x := by
      have hd := hlog.div (hasDerivAt_id' x) hxpos.ne'
      have hv : (x⁻¹ * x - Real.log x * 1) / x ^ 2 = (1 - Real.log x) / x ^ 2 := by
        field_simp [hxpos.ne']
      rwa [hv] at hd
    have h2 : HasDerivAt (fun t : ℝ => (1 - Real.log t / L₀) ^ 2)
        (2 * (1 - Real.log x / L₀) * (-(x⁻¹ / L₀))) x := by
      have hb := ((hlog.div_const L₀).const_sub (1 : ℝ)).pow 2
      have hv : ((2 : ℕ) : ℝ) * (1 - Real.log x / L₀) ^ (2 - 1) * -(x⁻¹ / L₀) =
          2 * (1 - Real.log x / L₀) * -(x⁻¹ / L₀) := by norm_num
      rwa [hv] at hb
    exact (h1.mul h2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hlog_ge1 : 1 ≤ Real.log x := by
      have h3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith [hx.1])
    have hlog_le : Real.log x ≤ L₀ := by
      calc Real.log x ≤ Real.log (Real.exp L₀) := Real.log_le_log hxpos hx.2.le
        _ = L₀ := Real.log_exp L₀
    have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hxpos.ne'
    have h1 : HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log x) / x ^ 2) x := by
      have hd := hlog.div (hasDerivAt_id' x) hxpos.ne'
      have hv : (x⁻¹ * x - Real.log x * 1) / x ^ 2 = (1 - Real.log x) / x ^ 2 := by
        field_simp [hxpos.ne']
      rwa [hv] at hd
    have h2 : HasDerivAt (fun t : ℝ => (1 - Real.log t / L₀) ^ 2)
        (2 * (1 - Real.log x / L₀) * (-(x⁻¹ / L₀))) x := by
      have hb := ((hlog.div_const L₀).const_sub (1 : ℝ)).pow 2
      have hv : ((2 : ℕ) : ℝ) * (1 - Real.log x / L₀) ^ (2 - 1) * -(x⁻¹ / L₀) =
          2 * (1 - Real.log x / L₀) * -(x⁻¹ / L₀) := by norm_num
      rwa [hv] at hb
    have hprod : HasDerivAt (diagWeight L₀)
        (((1 - Real.log x) / x ^ 2) * (1 - Real.log x / L₀) ^ 2 +
          (Real.log x / x) * (2 * (1 - Real.log x / L₀) * -(x⁻¹ / L₀))) x := h1.mul h2
    rw [hprod.deriv]
    have hfac : 0 ≤ 1 - Real.log x / L₀ := by
      rw [sub_nonneg, div_le_one hLpos]; exact hlog_le
    have ht1 : ((1 - Real.log x) / x ^ 2) * (1 - Real.log x / L₀) ^ 2 ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)
    have ht2 : (Real.log x / x) * (2 * (1 - Real.log x / L₀) * -(x⁻¹ / L₀)) ≤ 0 := by
      have h1' : 0 ≤ Real.log x / x := by positivity
      have h2' : 2 * (1 - Real.log x / L₀) * -(x⁻¹ / L₀) ≤ 0 := by
        have ha : 0 ≤ 2 * (1 - Real.log x / L₀) := by linarith
        have hb : -(x⁻¹ / L₀) ≤ 0 := by
          have : 0 ≤ x⁻¹ / L₀ := by positivity
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos ha hb
      exact mul_nonpos_of_nonneg_of_nonpos h1' h2'
    linarith

lemma diagWeight_nonneg {L₀ x : ℝ} (hx : 1 ≤ x) : 0 ≤ diagWeight L₀ x := by
  unfold diagWeight
  have hxpos : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  positivity

lemma sum_diagWeight_le {L₀ : ℝ} (hL : 4 ≤ L₀) :
    ∑ n ∈ Finset.Icc 3 ⌊Real.exp L₀⌋₊, diagWeight L₀ (n : ℝ) ≤ L₀ ^ 2 / 12 + 1 := by
  have hLpos : 0 < L₀ := by linarith
  set N : ℕ := ⌊Real.exp L₀⌋₊
  have hN_le : (N : ℝ) ≤ Real.exp L₀ := Nat.floor_le (Real.exp_pos L₀).le
  have hN_ge4 : 4 ≤ N := by
    rw [Nat.le_floor_iff (Real.exp_pos L₀).le]
    have h1 : (4 : ℝ) + 1 ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    have h2 : Real.exp 4 ≤ Real.exp L₀ := Real.exp_le_exp.mpr hL
    push_cast; linarith
  have hanti := diagWeight_antitone hL
  have hcont : ContinuousOn (diagWeight L₀) (Icc (3 : ℝ) (Real.exp L₀)) := by
    unfold diagWeight
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.div (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1]))
        continuousOn_id fun x hx => ne_of_gt (by linarith [hx.1])
    · exact (continuousOn_const.sub
        ((Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])).div_const L₀)).pow 2
  have hstep : ∀ n ∈ Finset.Icc 4 N,
      diagWeight L₀ (n : ℝ) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), diagWeight L₀ x := fun n hn => by
    rw [Finset.mem_Icc] at hn
    have h1 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h3 : (n : ℝ) ≤ Real.exp L₀ := le_trans (by exact_mod_cast hn.2) hN_le
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hint : IntervalIntegrable (diagWeight L₀) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
      refine (hcont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le h2]
      exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc diagWeight L₀ (n : ℝ) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), diagWeight L₀ (n : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
      _ ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), diagWeight L₀ x := by
          refine intervalIntegral.integral_mono_on h2 intervalIntegrable_const hint fun x hx => ?_
          exact hanti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, h3⟩ hx.2
  have hsplit : ∑ n ∈ Finset.Icc 3 N, diagWeight L₀ (n : ℝ) =
      diagWeight L₀ 3 + ∑ n ∈ Finset.Icc 4 N, diagWeight L₀ (n : ℝ) := by
    have hmem : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hmem, Finset.sum_insert (by simp)]
    norm_num
  have hsum_int : ∀ m : ℕ, 3 ≤ m → m ≤ N →
      (∑ n ∈ Finset.Icc 4 m, ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), diagWeight L₀ x) =
        ∫ x in (3 : ℝ)..(m : ℝ), diagWeight L₀ x := by
    intro m hm3 hmN
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < 3
      · have hk2 : k = 2 := by omega
        subst hk2
        have hI : Finset.Icc 4 3 = ∅ := by decide
        rw [hI, Finset.sum_empty]
        norm_num
      · have hk3 : 3 ≤ k := by omega
        have hIcc : Finset.Icc 4 (k + 1) = insert (k + 1) (Finset.Icc 4 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hk3 (by omega)]
        have hsub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by norm_num
        rw [hsub, add_comm]
        have h1 : IntervalIntegrable (diagWeight L₀) volume (3 : ℝ) (k : ℝ) := by
          refine (hcont.mono ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by exact_mod_cast hk3)]
          exact fun x hx => ⟨hx.1, le_trans hx.2 (le_trans (by exact_mod_cast (by omega : k ≤ N)) hN_le)⟩
        have h2 : IntervalIntegrable (diagWeight L₀) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          refine (hcont.mono ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
          exact fun x hx => ⟨le_trans (by exact_mod_cast hk3) hx.1,
            le_trans hx.2 (le_trans (by exact_mod_cast hmN) hN_le)⟩
        exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hint_3_exp : ∫ x in (3 : ℝ)..(N : ℝ), diagWeight L₀ x ≤
      ∫ x in (1 : ℝ)..(Real.exp L₀), diagWeight L₀ x := by
    have hcont1 : ContinuousOn (diagWeight L₀) (Icc (1 : ℝ) (Real.exp L₀)) := by
      unfold diagWeight
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.div (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1]))
          continuousOn_id fun x hx => ne_of_gt (by linarith [hx.1])
      · exact (continuousOn_const.sub
          ((Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])).div_const L₀)).pow 2
    have hle1 : (1 : ℝ) ≤ 3 := by norm_num
    have hle2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hi13 : IntervalIntegrable (diagWeight L₀) volume (1 : ℝ) 3 :=
      (hcont1.mono (by rw [Set.uIcc_of_le hle1]; exact fun x hx => ⟨hx.1, by linarith [hx.2, hle2, hN_le]⟩)).intervalIntegrable
    have hi3N : IntervalIntegrable (diagWeight L₀) volume (3 : ℝ) (N : ℝ) :=
      (hcont1.mono (by rw [Set.uIcc_of_le hle2]; exact fun x hx => ⟨by linarith [hx.1], le_trans hx.2 hN_le⟩)).intervalIntegrable
    have hiNe : IntervalIntegrable (diagWeight L₀) volume (N : ℝ) (Real.exp L₀) :=
      (hcont1.mono (by rw [Set.uIcc_of_le hN_le]; exact fun x hx => ⟨by linarith [hx.1, hle2], hx.2⟩)).intervalIntegrable
    have hnn1 : 0 ≤ ∫ x in (1 : ℝ)..3, diagWeight L₀ x :=
      intervalIntegral.integral_nonneg hle1 fun x hx => diagWeight_nonneg hx.1
    have hnn3 : 0 ≤ ∫ x in (N : ℝ)..(Real.exp L₀), diagWeight L₀ x :=
      intervalIntegral.integral_nonneg hN_le fun x hx => diagWeight_nonneg (by linarith [hx.1, hle2])
    rw [← intervalIntegral.integral_add_adjacent_intervals hi13 (hi3N.trans hiNe),
      ← intervalIntegral.integral_add_adjacent_intervals hi3N hiNe]
    linarith
  have heval : ∫ x in (1 : ℝ)..(Real.exp L₀), diagWeight L₀ x = L₀ ^ 2 / 12 := by
    have h1le : (1 : ℝ) ≤ Real.exp L₀ := Real.one_le_exp hLpos.le
    have hcont1 : ContinuousOn (diagWeight L₀) (Icc (1 : ℝ) (Real.exp L₀)) := by
      unfold diagWeight
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.div (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1]))
          continuousOn_id fun x hx => ne_of_gt (by linarith [hx.1])
      · exact (continuousOn_const.sub
          ((Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])).div_const L₀)).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by
        rw [Set.uIcc_of_le h1le] at hx
        exact hasDerivAt_diagAntideriv hLpos (by linarith [hx.1]))
      (hcont1.mono (by rw [Set.uIcc_of_le h1le]) |>.intervalIntegrable)]
    unfold diagAntideriv
    rw [Real.log_exp, Real.log_one]
    field_simp [hLpos.ne']
    ring
  have hf3 : diagWeight L₀ 3 ≤ 1 := by
    unfold diagWeight
    have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog3_le : Real.log 3 ≤ 3 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have h1 : Real.log 3 / 3 ≤ 1 := (div_le_one (by norm_num)).mpr hlog3_le
    have h2 : 0 ≤ 1 - Real.log 3 / L₀ := by
      rw [sub_nonneg, div_le_one hLpos]; linarith
    have h3 : 1 - Real.log 3 / L₀ ≤ 1 := by
      have : 0 ≤ Real.log 3 / L₀ := by positivity
      linarith
    have hsq : (1 - Real.log 3 / L₀) ^ 2 ≤ 1 := by nlinarith
    nlinarith [div_nonneg hlog3_pos (by norm_num : (0 : ℝ) ≤ 3)]
  have hsum_le : ∑ n ∈ Finset.Icc 4 N, diagWeight L₀ (n : ℝ) ≤
      ∫ x in (3 : ℝ)..(N : ℝ), diagWeight L₀ x := by
    rw [← hsum_int N (by omega) le_rfl]
    exact Finset.sum_le_sum hstep
  linarith

lemma abel_sum_Icc {a f : ℕ → ℝ} {A : ℕ → ℝ} (hA : ∀ n, 1 ≤ n → A n - A (n - 1) = a n)
    {N : ℕ} (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Icc 3 N, a n * f n) =
      A N * f N - A 2 * f 3 + ∑ n ∈ Finset.Icc 3 (N - 1), A n * (f n - f (n + 1)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2
      have h1 : Finset.Icc 3 3 = {3} := by decide
      have h2 : Finset.Icc 3 2 = ∅ := by decide
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
      have ha3 := hA 3 (by omega)
      norm_num at ha3
      rw [← ha3]; ring
    · have hk3 : 3 ≤ k := by omega
      have hI1 : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 3 k = insert k (Finset.Icc 3 (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub : k + 1 - 1 = k := by omega
      rw [hI1, Finset.sum_insert (by simp), ih hk3, hsub, hI2, Finset.sum_insert (by simp; omega)]
      have hak := hA (k + 1) (by omega)
      rw [hsub] at hak
      rw [← hak]; ring

lemma sum_primeCoeff_sq_le :
    ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ L₀ : ℝ, 4 ≤ L₀ →
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp L₀⌋₊, ‖(primeCoeff L₀ n : ℂ)‖ ^ 2) ≤
        (101 / 1200 : ℝ) * L₀ ^ 2 + C_d := by
  obtain ⟨C_ψ, hCψ_nn, hCψ⟩ := exists_psi_linear_upper
  refine ⟨4 + (101 / 100 : ℝ) * 3 + C_ψ, by positivity, fun L₀ hL => ?_⟩
  have hLpos : 0 < L₀ := by linarith
  set N : ℕ := ⌊Real.exp L₀⌋₊
  have hN_le : (N : ℝ) ≤ Real.exp L₀ := Nat.floor_le (Real.exp_pos L₀).le
  have hN_ge4 : 4 ≤ N := by
    rw [Nat.le_floor_iff (Real.exp_pos L₀).le]
    have h1 : (4 : ℝ) + 1 ≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith
    have h2 : Real.exp 4 ≤ Real.exp L₀ := Real.exp_le_exp.mpr hL
    push_cast; linarith
  have hterm : ∀ n ∈ Finset.Icc 3 N,
      ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 ≤ ArithmeticFunction.vonMangoldt n * diagWeight L₀ (n : ℝ) := fun n hn => by
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_le : (n : ℝ) ≤ Real.exp L₀ := le_trans (by exact_mod_cast hn.2) hN_le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hlog_le : Real.log (n : ℝ) ≤ L₀ := by
      calc Real.log (n : ℝ) ≤ Real.log (Real.exp L₀) := Real.log_le_log hnpos hn_le
        _ = L₀ := Real.log_exp L₀
    have hk_nn : 0 ≤ kernG L₀ (Real.log (n : ℝ)) := kernG_nonneg hLpos _
    have hk_le : kernG L₀ (Real.log (n : ℝ)) ≤ 1 - Real.log (n : ℝ) / L₀ := by
      have h1 := kernG_le_triangle hLpos (Real.log (n : ℝ))
      rw [abs_of_nonneg hlog_nn] at h1
      have h2 : 0 ≤ 1 - Real.log (n : ℝ) / L₀ := by rw [sub_nonneg, div_le_one hLpos]; exact hlog_le
      rwa [max_eq_right h2] at h1
    have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hlam_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold primeCoeff diagWeight
    rw [mul_pow, div_pow, Real.sq_sqrt hnpos.le]
    have hsq_k : (kernG L₀ (Real.log (n : ℝ))) ^ 2 ≤ (1 - Real.log (n : ℝ) / L₀) ^ 2 :=
      pow_le_pow_left₀ hk_nn hk_le 2
    have hsq_l : (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hlam_le hlam_nn
    calc (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) * (kernG L₀ (Real.log (n : ℝ))) ^ 2
        ≤ (ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) / (n : ℝ) * (1 - Real.log (n : ℝ) / L₀) ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hsq_l hnpos.le) hsq_k (sq_nonneg _) (by positivity)
      _ = ArithmeticFunction.vonMangoldt n * (Real.log (n : ℝ) / (n : ℝ) * (1 - Real.log (n : ℝ) / L₀) ^ 2) := by ring
  let ψ : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k
  have hψ_diff : ∀ n, 1 ≤ n → ψ n - ψ (n - 1) = ArithmeticFunction.vonMangoldt n := fun n hn => by
    dsimp [ψ]
    have hI : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp; omega)]
    ring
  have hψ_le : ∀ m, 1 ≤ m → ψ m ≤ (101 / 100 : ℝ) * (m : ℝ) + C_ψ := fun m hm => by
    have h1 := hCψ (m : ℝ) (by exact_mod_cast hm)
    rwa [Nat.floor_natCast] at h1
  have hanti := diagWeight_antitone hL
  have hdiff_nn : ∀ n ∈ Finset.Icc 3 (N - 1), 0 ≤ diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ) := fun n hn => by
    rw [Finset.mem_Icc] at hn
    have h1 : (n : ℝ) ∈ Icc (3 : ℝ) (Real.exp L₀) :=
      ⟨by exact_mod_cast hn.1, le_trans (by exact_mod_cast (by omega : n ≤ N)) hN_le⟩
    have h2 : ((n + 1 : ℕ) : ℝ) ∈ Icc (3 : ℝ) (Real.exp L₀) :=
      ⟨by exact_mod_cast (by omega : 3 ≤ n + 1), le_trans (by exact_mod_cast (by omega : n + 1 ≤ N)) hN_le⟩
    exact sub_nonneg.mpr (hanti h1 h2 (by exact_mod_cast Nat.le_succ n))
  have hfN_nn : 0 ≤ diagWeight L₀ (N : ℝ) := diagWeight_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hψ2_nn : 0 ≤ ψ 2 := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hf3_nn : 0 ≤ diagWeight L₀ 3 := diagWeight_nonneg (by norm_num)
  have hf3_le1 : diagWeight L₀ 3 ≤ 1 := by
    unfold diagWeight
    have hlog3_le : Real.log 3 ≤ 3 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have h1 : Real.log 3 / 3 ≤ 1 := (div_le_one (by norm_num)).mpr hlog3_le
    have h2 : 0 ≤ 1 - Real.log 3 / L₀ := by rw [sub_nonneg, div_le_one hLpos]; linarith
    have h3 : 1 - Real.log 3 / L₀ ≤ 1 := by have : 0 ≤ Real.log 3 / L₀ := div_nonneg (Real.log_nonneg (by norm_num)) hLpos.le; linarith
    have hsq : (1 - Real.log 3 / L₀) ^ 2 ≤ 1 := by nlinarith
    nlinarith [div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) (by norm_num : (0 : ℝ) ≤ 3)]
  have habel := abel_sum_Icc (a := ArithmeticFunction.vonMangoldt) (f := fun n => diagWeight L₀ (n : ℝ))
    (A := ψ) hψ_diff (by omega : 3 ≤ N)
  have hlin := abel_sum_Icc (a := fun _ => (1 : ℝ)) (f := fun n => diagWeight L₀ (n : ℝ))
    (A := fun n => (n : ℝ)) (fun n hn => by
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      linarith) (by omega : 3 ≤ N)
  have hconst := abel_sum_Icc (a := fun _ => (0 : ℝ)) (f := fun n => diagWeight L₀ (n : ℝ))
    (A := fun _ => (1 : ℝ)) (fun _ _ => by ring) (by omega : 3 ≤ N)
  simp only [one_mul, zero_mul, Finset.sum_const_zero] at hlin hconst
  have hsum3N : (∑ n ∈ Finset.Icc 3 N, ArithmeticFunction.vonMangoldt n * diagWeight L₀ (n : ℝ)) ≤
      (101 / 100 : ℝ) * (2 * diagWeight L₀ 3 + ∑ n ∈ Finset.Icc 3 N, diagWeight L₀ (n : ℝ)) +
        C_ψ * diagWeight L₀ 3 := by
    rw [habel]
    have h1 : ψ N * diagWeight L₀ (N : ℝ) ≤ ((101 / 100 : ℝ) * (N : ℝ) + C_ψ) * diagWeight L₀ (N : ℝ) :=
      mul_le_mul_of_nonneg_right (hψ_le N (by omega)) hfN_nn
    have h2 : ∑ n ∈ Finset.Icc 3 (N - 1), ψ n * (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Icc 3 (N - 1), ((101 / 100 : ℝ) * (n : ℝ) + C_ψ) *
          (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
        (hψ_le n (by rw [Finset.mem_Icc] at hn; omega)) (hdiff_nn n hn)
    have h2eq : (∑ n ∈ Finset.Icc 3 (N - 1), ((101 / 100 : ℝ) * (n : ℝ) + C_ψ) *
          (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ))) =
        (101 / 100 : ℝ) * (∑ n ∈ Finset.Icc 3 (N - 1), (n : ℝ) *
          (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ))) +
        C_ψ * (∑ n ∈ Finset.Icc 3 (N - 1), (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ))) := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : 0 ≤ ψ 2 * diagWeight L₀ 3 := mul_nonneg hψ2_nn hf3_nn
    have hlin' : (∑ n ∈ Finset.Icc 3 N, diagWeight L₀ (n : ℝ)) =
        (N : ℝ) * diagWeight L₀ (N : ℝ) - 2 * diagWeight L₀ 3 +
          ∑ n ∈ Finset.Icc 3 (N - 1), (n : ℝ) * (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ)) := by
      simpa using hlin
    have hconst' : (0 : ℝ) = diagWeight L₀ (N : ℝ) - diagWeight L₀ 3 +
        ∑ n ∈ Finset.Icc 3 (N - 1), (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ)) := by
      simpa using hconst
    rw [Nat.cast_ofNat]
    have hmulC : C_ψ * diagWeight L₀ (N : ℝ) +
        C_ψ * ∑ n ∈ Finset.Icc 3 (N - 1), (diagWeight L₀ (n : ℝ) - diagWeight L₀ ((n + 1 : ℕ) : ℝ)) =
        C_ψ * diagWeight L₀ 3 := by linear_combination -C_ψ * hconst'
    linarith
  have hsplit1 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hc1 : ‖(primeCoeff L₀ 1 : ℂ)‖ ^ 2 = 0 := by simp [primeCoeff]
  have hc2 : ‖(primeCoeff L₀ 2 : ℂ)‖ ^ 2 ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold primeCoeff
    have hk1 : kernG L₀ (Real.log 2) ≤ 1 := (kernG_le_triangle hLpos _).trans
      (max_le zero_le_one (by have : 0 ≤ |Real.log 2| / L₀ := div_nonneg (abs_nonneg _) hLpos.le; linarith))
    have hk0 : 0 ≤ kernG L₀ (Real.log 2) := kernG_nonneg hLpos _
    have hlam2 : ArithmeticFunction.vonMangoldt 2 ≤ 2 :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num))
    have hlam0 : 0 ≤ ArithmeticFunction.vonMangoldt 2 := ArithmeticFunction.vonMangoldt_nonneg
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have hsq1 : (ArithmeticFunction.vonMangoldt 2) ^ 2 / 2 ≤ 2 := by nlinarith
    have hsq2 : (kernG L₀ (Real.log 2)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (kernG L₀ (Real.log 2))]
  have hsum_bd := sum_diagWeight_le hL
  have h3 := (Finset.sum_le_sum hterm).trans hsum3N
  have hCψ_bd : C_ψ * diagWeight L₀ 3 ≤ C_ψ := by nlinarith
  linarith

lemma sum_n_primeCoeff_sq_le :
    ∃ C_off : ℝ, 0 ≤ C_off ∧ ∀ L₀ : ℝ, 4 ≤ L₀ →
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp L₀⌋₊, (n : ℝ) * ‖(primeCoeff L₀ n : ℂ)‖ ^ 2) ≤
        C_off * L₀ * Real.exp L₀ := by
  obtain ⟨C_ψ, hCψ_nn, hCψ⟩ := exists_psi_linear_upper
  refine ⟨101 / 100 + C_ψ, by positivity, fun L₀ hL => ?_⟩
  have hLpos : 0 < L₀ := by linarith
  set N : ℕ := ⌊Real.exp L₀⌋₊
  have hN_le : (N : ℝ) ≤ Real.exp L₀ := Nat.floor_le (Real.exp_pos L₀).le
  have hexp_ge1 : 1 ≤ Real.exp L₀ := Real.one_le_exp hLpos.le
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      (n : ℝ) * ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 ≤ L₀ * ArithmeticFunction.vonMangoldt n := fun n hn => by
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_le : (n : ℝ) ≤ Real.exp L₀ := le_trans (by exact_mod_cast hn.2) hN_le
    have hlog_le : Real.log (n : ℝ) ≤ L₀ := by
      calc Real.log (n : ℝ) ≤ Real.log (Real.exp L₀) := Real.log_le_log hnpos hn_le
        _ = L₀ := Real.log_exp L₀
    have hk_nn : 0 ≤ kernG L₀ (Real.log (n : ℝ)) := kernG_nonneg hLpos _
    have hk_le1 : kernG L₀ (Real.log (n : ℝ)) ≤ 1 := (kernG_le_triangle hLpos _).trans
      (max_le zero_le_one (by have : 0 ≤ |Real.log (n : ℝ)| / L₀ := div_nonneg (abs_nonneg _) hLpos.le; linarith))
    have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hlam_le : ArithmeticFunction.vonMangoldt n ≤ L₀ :=
      ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold primeCoeff
    rw [mul_pow, div_pow, Real.sq_sqrt hnpos.le]
    have hcancel : (n : ℝ) * ((ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) *
        (kernG L₀ (Real.log (n : ℝ))) ^ 2) =
        (ArithmeticFunction.vonMangoldt n) ^ 2 * (kernG L₀ (Real.log (n : ℝ))) ^ 2 := by
      field_simp [hnpos.ne']
    rw [hcancel]
    have hk2 : (kernG L₀ (Real.log (n : ℝ))) ^ 2 ≤ 1 := by nlinarith
    calc (ArithmeticFunction.vonMangoldt n) ^ 2 * (kernG L₀ (Real.log (n : ℝ))) ^ 2
        ≤ (ArithmeticFunction.vonMangoldt n) ^ 2 * 1 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)
      _ = ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt n := by ring
      _ ≤ L₀ * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right hlam_le hlam_nn
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hpsi := hCψ (Real.exp L₀) hexp_ge1
  calc (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖(primeCoeff L₀ n : ℂ)‖ ^ 2)
      ≤ L₀ * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := hsum
    _ ≤ L₀ * ((101 / 100 : ℝ) * Real.exp L₀ + C_ψ) := mul_le_mul_of_nonneg_left hpsi hLpos.le
    _ ≤ L₀ * ((101 / 100 : ℝ) * Real.exp L₀ + C_ψ * Real.exp L₀) := by
        refine mul_le_mul_of_nonneg_left ?_ hLpos.le
        nlinarith
    _ = (101 / 100 + C_ψ) * L₀ * Real.exp L₀ := by ring

lemma prime_mean_square_bound :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ T L₀ : ℝ, 1 ≤ T → 4 ≤ L₀ →
      (∫ t in Real.sqrt T..T, (2 * (primePoly L₀ t).re) ^ 2) ≤
        T * ((101 / 300 : ℝ) * L₀ ^ 2 + C₁) + C₂ * L₀ * Real.exp L₀ := by
  obtain ⟨C_mv, hCmv_pos, hMV⟩ := Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
  obtain ⟨C_d, hCd_nn, hCd⟩ := sum_primeCoeff_sq_le
  obtain ⟨C_off, hCoff_nn, hCoff⟩ := sum_n_primeCoeff_sq_le
  refine ⟨4 * C_d, 4 * C_mv * C_off, by positivity, by positivity, fun T L₀ hT hL => ?_⟩
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < L₀ := by linarith
  set N : ℕ := ⌊Real.exp L₀⌋₊
  have hN1 : 1 ≤ N := by
    rw [Nat.le_floor_iff (Real.exp_pos L₀).le]
    exact Real.one_le_exp hLpos.le
  have hmv := hMV T hTpos N hN1 (fun n => (primeCoeff L₀ n : ℂ))
  have hcont_P : Continuous (fun t : ℝ => primePoly L₀ t) := by
    unfold primePoly
    have hterm_c : ∀ n ∈ Finset.Icc 1 N,
        Continuous (fun t : ℝ => (primeCoeff L₀ n : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) := fun n hn => by
      rw [Finset.mem_Icc] at hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine continuous_const.mul ?_
      have h1 : Continuous (fun t : ℝ => -(t : ℂ) * Complex.I) := by fun_prop
      exact Continuous.cpow continuous_const h1 fun _ => Or.inl (by simp; exact_mod_cast (by omega : 0 < n))
    exact Finset.induction_on (Finset.Icc 1 N) (by simp; exact continuous_const)
      (fun a s ha ih hsub => by
        simp_rw [Finset.sum_insert ha]
        exact (hsub a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hsub b (Finset.mem_insert_of_mem hb))) hterm_c
  have hsq_le : ∀ t : ℝ, (2 * (primePoly L₀ t).re) ^ 2 ≤ 4 * ‖primePoly L₀ t‖ ^ 2 := fun t => by
    have hre : |(primePoly L₀ t).re| ≤ ‖primePoly L₀ t‖ := Complex.abs_re_le_norm _
    have hsq : ((primePoly L₀ t).re) ^ 2 ≤ ‖primePoly L₀ t‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    linarith
  have hsqrt_le : Real.sqrt T ≤ T := by
    have h1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT
    nlinarith [Real.mul_self_sqrt hTpos.le]
  have hI_le : ∫ t in Real.sqrt T..T, (2 * (primePoly L₀ t).re) ^ 2 ≤
      4 * ∫ t in (0 : ℝ)..T, ‖primePoly L₀ t‖ ^ 2 := by
    have hcont_re : Continuous (fun t : ℝ => (2 * (primePoly L₀ t).re) ^ 2) :=
      (continuous_const.mul (Complex.continuous_re.comp hcont_P)).pow 2
    have hcont_n : Continuous (fun t : ℝ => ‖primePoly L₀ t‖ ^ 2) := hcont_P.norm.pow 2
    calc ∫ t in Real.sqrt T..T, (2 * (primePoly L₀ t).re) ^ 2
        ≤ ∫ t in Real.sqrt T..T, 4 * ‖primePoly L₀ t‖ ^ 2 :=
          intervalIntegral.integral_mono_on hsqrt_le (hcont_re.intervalIntegrable _ _)
            ((continuous_const.mul hcont_n).intervalIntegrable _ _) fun t _ => hsq_le t
      _ = 4 * ∫ t in Real.sqrt T..T, ‖primePoly L₀ t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ 4 * ∫ t in (0 : ℝ)..T, ‖primePoly L₀ t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hcont_n.intervalIntegrable 0 (Real.sqrt T)) (hcont_n.intervalIntegrable (Real.sqrt T) T)]
          have hnn : 0 ≤ ∫ t in (0 : ℝ)..(Real.sqrt T), ‖primePoly L₀ t‖ ^ 2 :=
            intervalIntegral.integral_nonneg (Real.sqrt_nonneg T) fun t _ => sq_nonneg _
          linarith
  have hIcc_eq : (∫ t in (0 : ℝ)..T, ‖primePoly L₀ t‖ ^ 2) =
      ∫ t in Set.Icc (0 : ℝ) T, ‖primePoly L₀ t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hTpos.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hmv_ub : (∫ t in (0 : ℝ)..T, ‖primePoly L₀ t‖ ^ 2) ≤
      T * ∑ n ∈ Finset.Icc 1 N, ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 +
        C_mv * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 := by
    rw [hIcc_eq]
    have h1 : (∫ t in Set.Icc (0 : ℝ) T, ‖primePoly L₀ t‖ ^ 2) -
        T * ∑ n ∈ Finset.Icc 1 N, ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 ≤
        C_mv * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 := (abs_le.mp hmv).2
    linarith
  have hd_bd := hCd L₀ hL
  have hoff_bd := hCoff L₀ hL
  have hmul1 : T * ∑ n ∈ Finset.Icc 1 N, ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 ≤
      T * ((101 / 1200 : ℝ) * L₀ ^ 2 + C_d) := mul_le_mul_of_nonneg_left hd_bd hTpos.le
  have hmul2 : C_mv * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖(primeCoeff L₀ n : ℂ)‖ ^ 2 ≤
      C_mv * (C_off * L₀ * Real.exp L₀) := mul_le_mul_of_nonneg_left hoff_bd hCmv_pos.le
  linarith

lemma abs_integral_log_mul_cos_le {a b ω : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hω : 0 < ω) :
    |∫ t in a..b, Real.log t * Real.cos (ω * t)| ≤ 2 * Real.log b / ω := by
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlog_b_nn : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
  have hderiv_log : ∀ t ∈ uIcc a b, HasDerivAt Real.log (t⁻¹) t := fun t ht => by
    rw [Set.uIcc_of_le hab] at ht
    exact Real.hasDerivAt_log (by linarith [ht.1])
  have hderiv_sin : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      have h := (hasDerivAt_id' t).const_mul ω; rwa [mul_one] at h
    have h2 := h1.sin.div_const ω
    have hv : Real.cos (ω * t) * ω / ω = Real.cos (ω * t) := mul_div_cancel_right₀ _ hω.ne'
    rwa [hv] at h2
  have hint_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv₀.mono fun t ht => ne_of_gt (by linarith [ht.1])
  have hint_cos : IntervalIntegrable (fun t : ℝ => Real.cos (ω * t)) volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_log hderiv_sin hint_inv hint_cos
  rw [hibp]
  have hterm1 : |Real.log b * (Real.sin (ω * b) / ω) - Real.log a * (Real.sin (ω * a) / ω)| ≤
      (Real.log b + Real.log a) / ω := by
    have e1 := abs_sub (Real.log b * (Real.sin (ω * b) / ω)) (Real.log a * (Real.sin (ω * a) / ω))
    have ha' : |Real.log b * (Real.sin (ω * b) / ω)| ≤ Real.log b / ω := by
      rw [abs_mul, abs_div, abs_of_nonneg hlog_b_nn, abs_of_pos hω]
      calc Real.log b * (|Real.sin (ω * b)| / ω) ≤ Real.log b * (1 / ω) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le) hlog_b_nn
        _ = Real.log b / ω := by ring
    have hb' : |Real.log a * (Real.sin (ω * a) / ω)| ≤ Real.log a / ω := by
      rw [abs_mul, abs_div, abs_of_nonneg hlog_a_nn, abs_of_pos hω]
      calc Real.log a * (|Real.sin (ω * a)| / ω) ≤ Real.log a * (1 / ω) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le) hlog_a_nn
        _ = Real.log a / ω := by ring
    have hadd : Real.log b / ω + Real.log a / ω = (Real.log b + Real.log a) / ω := (add_div _ _ _).symm
    linarith
  have hterm2 : |∫ t in a..b, t⁻¹ * (Real.sin (ω * t) / ω)| ≤ (Real.log b - Real.log a) / ω := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab
      (f := fun t : ℝ => t⁻¹ * (Real.sin (ω * t) / ω))
    refine h1.trans ?_
    have hint_lhs : IntervalIntegrable (fun t : ℝ => |t⁻¹ * (Real.sin (ω * t) / ω)|) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact ((continuousOn_inv₀.mono fun t ht => ne_of_gt (by linarith [ht.1])).mul
        (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ω).continuousOn)).abs
    have hint_rhs : IntervalIntegrable (fun t : ℝ => t⁻¹ / ω) volume a b := hint_inv.div_const ω
    calc ∫ t in a..b, |t⁻¹ * (Real.sin (ω * t) / ω)|
        ≤ ∫ t in a..b, t⁻¹ / ω := by
          refine intervalIntegral.integral_mono_on hab hint_lhs hint_rhs fun t ht => ?_
          have htpos : 0 < t := by linarith [ht.1]
          rw [abs_mul, abs_div, abs_of_pos (inv_pos.mpr htpos), abs_of_pos hω]
          calc t⁻¹ * (|Real.sin (ω * t)| / ω) ≤ t⁻¹ * (1 / ω) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le) (inv_pos.mpr htpos).le
            _ = t⁻¹ / ω := by ring
      _ = (∫ t in a..b, t⁻¹) / ω := intervalIntegral.integral_div _ _
      _ = (Real.log b - Real.log a) / ω := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hint_inv]
  have e0 := abs_sub (Real.log b * (Real.sin (ω * b) / ω) - Real.log a * (Real.sin (ω * a) / ω))
    (∫ t in a..b, t⁻¹ * (Real.sin (ω * t) / ω))
  have hsum : (Real.log b + Real.log a) / ω + (Real.log b - Real.log a) / ω = 2 * Real.log b / ω := by
    field_simp [hω.ne']; ring
  linarith

lemma prime_cross_term_bound {T L₀ : ℝ} (hT : 1 ≤ T) (hL : 4 ≤ L₀) :
    |∫ t in Real.sqrt T..T, Real.log t * (2 * (primePoly L₀ t).re)| ≤
      8 * Real.exp (L₀ / 2) * Real.log T := by
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < L₀ := by linarith
  set N : ℕ := ⌊Real.exp L₀⌋₊
  have hsqrt_ge1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT
  have hsqrt_le : Real.sqrt T ≤ T := by nlinarith [Real.mul_self_sqrt hTpos.le]
  have hre_poly : ∀ t : ℝ, Real.log t * (2 * (primePoly L₀ t).re) =
      ∑ n ∈ Finset.Icc 1 N, (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t)) := fun t => by
    unfold primePoly
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcpow : ((n : ℂ) ^ (-(t : ℂ) * Complex.I)).re = Real.cos (Real.log (n : ℝ) * t) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnpos.le).symm
      rw [hlog, show (Real.log (n : ℝ) : ℂ) * (-(t : ℂ) * Complex.I) =
        ((-(Real.log (n : ℝ) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcpow]
    ring
  simp_rw [hre_poly]
  have hint_each : ∀ n ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun t : ℝ => (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t)))
        volume (Real.sqrt T) T := fun n _ => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hsqrt_le]
    refine continuousOn_const.mul ?_
    exact (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_sum : (∫ t in Real.sqrt T..T, ∑ n ∈ Finset.Icc 1 N,
        (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t))) =
      ∑ n ∈ Finset.Icc 1 N, ∫ t in Real.sqrt T..T,
        (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t)) := by
    exact Finset.induction_on (Finset.Icc 1 N) (by simp)
      (fun a s ha ih hsub => by
        simp_rw [Finset.sum_insert ha]
        have hs : IntervalIntegrable (fun t : ℝ => ∑ n ∈ s,
            (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t))) volume (Real.sqrt T) T := by
          have h1 := IntervalIntegrable.sum s fun b hb => hsub b (Finset.mem_insert_of_mem hb)
          have hfn : (∑ i ∈ s, fun t : ℝ => (2 * primeCoeff L₀ i) * (Real.log t * Real.cos (Real.log (i : ℝ) * t))) =
              (fun t : ℝ => ∑ n ∈ s, (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t))) := by
            ext t; simp
          rwa [hfn] at h1
        rw [intervalIntegral.integral_add (hsub a (Finset.mem_insert_self a s)) hs,
          ih fun b hb => hsub b (Finset.mem_insert_of_mem hb)]) hint_each
  rw [hint_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_bd : ∀ n ∈ Finset.Icc 1 N,
      |∫ t in Real.sqrt T..T, (2 * primeCoeff L₀ n) * (Real.log t * Real.cos (Real.log (n : ℝ) * t))| ≤
        (4 * Real.log T) * (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) := fun n hn => by
    rw [Finset.mem_Icc] at hn
    rw [intervalIntegral.integral_const_mul, abs_mul]
    by_cases hn1 : n = 1
    · subst hn1
      simp only [primeCoeff, ArithmeticFunction.vonMangoldt_apply_one, zero_div, zero_mul, mul_zero,
        abs_zero, Nat.cast_one, Nat.sub_self, Nat.cast_zero, Real.sqrt_one, Real.sqrt_zero, sub_zero]
      have : 0 ≤ Real.log T := Real.log_nonneg hT
      positivity
    · have hn2 : 2 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hcos_bd := abs_integral_log_mul_cos_le hsqrt_ge1 hsqrt_le hlog_pos
      have hk1 : kernG L₀ (Real.log (n : ℝ)) ≤ 1 := (kernG_le_triangle hLpos _).trans
        (max_le zero_le_one (by have : 0 ≤ |Real.log (n : ℝ)| / L₀ := div_nonneg (abs_nonneg _) hLpos.le; linarith))
      have hcoeff_bd : |2 * primeCoeff L₀ n| ≤ 2 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        unfold primeCoeff
        have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * kernG L₀ (Real.log (n : ℝ)) :=
          mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) (kernG_nonneg hLpos _)
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hnn)]
        have hlam := ArithmeticFunction.vonMangoldt_le_log (n := n)
        have h1 : ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * kernG L₀ (Real.log (n : ℝ)) ≤
            Real.log (n : ℝ) / Real.sqrt (n : ℝ) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hlam (Real.sqrt_nonneg _)) hk1 (kernG_nonneg hLpos _) (by positivity)
        have h1' : 2 * (Real.log (n : ℝ) / Real.sqrt (n : ℝ) * 1) = 2 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by ring
        linarith
      have hsqrt_inv : 1 / Real.sqrt (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
        have hdiff : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hnpos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
          have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
          linarith
        have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
          linarith
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
        have hmul : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by linarith
        have hsub_nn : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1))
        have hle1 : 1 ≤ (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (n : ℝ)) := by
          calc (1 : ℝ) = (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := hmul.symm
            _ ≤ (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_le hsub_nn
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hnpos)]
        linarith
      calc |2 * primeCoeff L₀ n| * |∫ t in Real.sqrt T..T, Real.log t * Real.cos (Real.log (n : ℝ) * t)|
          ≤ (2 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * (2 * Real.log T / Real.log (n : ℝ)) :=
            mul_le_mul hcoeff_bd hcos_bd (abs_nonneg _) (by positivity)
        _ = (4 * Real.log T) * (1 / Real.sqrt (n : ℝ)) := by
              field_simp [hlog_pos.ne', (Real.sqrt_pos.mpr hnpos).ne']
              ring
        _ ≤ (4 * Real.log T) * (2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_inv (by have := Real.log_nonneg hT; positivity)
  refine (Finset.sum_le_sum hterm_bd).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have htele : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) = Real.sqrt (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]
      have hsub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by norm_num
      rw [hsub]; ring
  rw [htele N]
  have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.exp (L₀ / 2) := by
    have h1 : (N : ℝ) ≤ Real.exp L₀ := Nat.floor_le (Real.exp_pos L₀).le
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (Real.exp L₀) := Real.sqrt_le_sqrt h1
      _ = Real.exp (L₀ / 2) := by rw [← Real.exp_half]
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT
  calc (4 * Real.log T) * (2 * Real.sqrt (N : ℝ))
      ≤ (4 * Real.log T) * (2 * Real.exp (L₀ / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtN (by norm_num)) (by positivity)
    _ = 8 * Real.exp (L₀ / 2) * Real.log T := by ring

end Conrey1989
