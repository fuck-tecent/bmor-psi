import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmSmoothedExplicitFormula

noncomputable section

open Complex Real Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate Interval Classical
open Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.OneSidedZeroCount

/-! ### 1. Critical-strip zero set Z(T) and finiteness -/

/-- Critical zeros of L(s, chi) with T < Im(s) <= 2*T. -/
def ZSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {s : ℂ | χ.LFunction s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2 * T}

/-- Finset of critical zeros of L(s, chi) in (T, 2T], extracted from dirichletRectangleSingularities. -/
def ZFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (GoldbachR581.dirichletRectangleSingularities χ 0 1 T (2 * T)).filter
    fun s => χ.LFunction s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ T < s.im ∧ s.im ≤ 2 * T

lemma mem_ZFinset_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) {s : ℂ} :
    s ∈ ZFinset χ T ↔ s ∈ ZSet χ T := by
  classical
  unfold ZFinset ZSet
  rw [Finset.mem_filter, GoldbachR581.mem_dirichletRectangleSingularities, Complex.mem_reProdIm]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨⟨⟨⟨h.2.1.le, h.2.2.1.le⟩, ⟨h.2.2.2.1.le, h.2.2.2.2⟩⟩, ?_⟩, h⟩⟩
  have hne1 : s ≠ 1 := fun he => by rw [he, Complex.one_re] at h; exact lt_irrefl _ h.2.2.1
  have hA := GoldbachR581.analyticAt_dirichletL_of_regular_parameter (χ := χ) (.inl hne1)
  have hspec := GoldbachR581.dirichletOrder_spec χ s
  rw [hA.meromorphicOrderAt_eq] at hspec
  intro ho0
  rw [ho0] at hspec
  have h0 : analyticOrderAt χ.LFunction s = 0 := by
    have hntop : analyticOrderAt χ.LFunction s ≠ ⊤ := by
      intro htop
      exact GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ s
        (by rw [hA.meromorphicOrderAt_eq, htop, ENat.map_top])
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
    rw [← hk] at hspec ⊢
    have hk0 : (k : ℤ) = 0 := by
      have : ((k : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := by
        simpa [ENat.map_natCast] using hspec.symm
      exact WithTop.coe_injective this
    exact_mod_cast hk0
  exact (hA.analyticOrderAt_eq_zero.mp h0) h.1

lemma ZSet_finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (ZSet χ T).Finite := by
  have heq : ZSet χ T = (ZFinset χ T : Set ℂ) := by
    ext s; exact (mem_ZFinset_iff χ T).symm
  rw [heq]; exact (ZFinset χ T).finite_toSet

lemma finsum_ZSet_eq_sum_ZFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∑ᶠ s ∈ ZSet χ T, analyticOrderNatAt χ.LFunction s) =
      ∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s := by
  have heq : ZSet χ T = (ZFinset χ T : Set ℂ) := by
    ext s; exact (mem_ZFinset_iff χ T).symm
  rw [heq]
  exact finsum_mem_coe_finset (fun s => analyticOrderNatAt χ.LFunction s) (ZFinset χ T)

/-! ### 2. Case q = 1 (Riemann zeta) from Rosser1941.zero_count_bounds_high -/

private lemma riemannZeta_re_pos_of_zero_im_pos {ρ : ℂ} (hz : riemannZeta ρ = 0) (him : 0 < ρ.im) :
    0 < ρ.re := by
  by_contra hle; push Not at hle
  have hρ0 : ρ ≠ 0 := fun h => by rw [h, Complex.zero_im] at him; linarith
  have h1re : 1 ≤ (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1ne : 1 - ρ ≠ 0 := fun h => by
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at this; linarith
  have hζ1 : riemannZeta (1 - ρ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1re
  have hΛ1 : completedRiemannZeta (1 - ρ) ≠ 0 := by
    rw [riemannZeta_def_of_ne_zero h1ne] at hζ1
    exact left_ne_zero_of_mul hζ1
  have hΛ0 : completedRiemannZeta ρ ≠ 0 := by
    rwa [completedRiemannZeta_one_sub] at hΛ1
  have hΓne : Complex.Gammaℝ ρ ≠ 0 := by
    intro hG
    obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp hG
    have him' := congrArg Complex.im hm
    simp only [Complex.neg_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, add_zero, neg_zero] at him'
    linarith
  rw [riemannZeta_def_of_ne_zero hρ0] at hz
  exact div_ne_zero hΛ0 hΓne hz

private lemma one_sided_zero_count_q1 {χ : DirichletCharacter ℂ 1} :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T →
      (T / (2 * Real.pi)) * Real.log T - C * T ≤
        (∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s : ℝ) := by
  have hχ1 : χ = 1 := DirichletCharacter.level_one' χ rfl
  have hLf : χ.LFunction = riemannZeta := by
    rw [hχ1]; exact DirichletCharacter.LFunction_modOne_eq
  refine ⟨10, by norm_num, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have h2T : 100 ≤ 2 * T := by linarith
  have hb1 := TernaryGoldbach.RSBounds.Rosser1941.zero_count_bounds_high T hT
  have hb2 := TernaryGoldbach.RSBounds.Rosser1941.zero_count_bounds_high (2 * T) h2T
  rw [TernaryGoldbach.RSBounds.Rosser1941.positiveZeroCount_eq hT0] at hb1
  rw [TernaryGoldbach.RSBounds.Rosser1941.positiveZeroCount_eq (by linarith)] at hb2
  have hsub : TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros T ⊆
      TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros (2 * T) := by
    intro ρ hρ
    rw [TernaryGoldbach.RSBounds.BacklundCountIdentity.mem_closedPositiveZeros_iff hT0] at hρ
    rw [TernaryGoldbach.RSBounds.BacklundCountIdentity.mem_closedPositiveZeros_iff (by linarith)]
    exact ⟨hρ.1, hρ.2.1, by linarith [hρ.2.2]⟩
  have hsdiff :
      TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros (2 * T) \
        TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros T = ZFinset χ T := by
    ext ρ
    rw [Finset.mem_sdiff, mem_ZFinset_iff, ZSet, Set.mem_ofPred_eq,
      TernaryGoldbach.RSBounds.BacklundCountIdentity.mem_closedPositiveZeros_iff (by linarith),
      TernaryGoldbach.RSBounds.BacklundCountIdentity.mem_closedPositiveZeros_iff hT0, hLf]
    constructor
    · rintro ⟨⟨hz, h0, h2⟩, hnot⟩
      have hgt : T < ρ.im := by
        by_contra hle; push Not at hle; exact hnot ⟨hz, h0, hle⟩
      have hre1 : ρ.re < 1 := by
        by_contra hge; push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hz
      have hre0 : 0 < ρ.re := riemannZeta_re_pos_of_zero_im_pos hz h0
      exact ⟨hz, hre0, hre1, hgt, h2⟩
    · rintro ⟨hz, _, _, hgt, h2⟩
      exact ⟨⟨hz, by linarith, h2⟩, fun h => by linarith [h.2.2]⟩
  have hsum_diff :
      (TernaryGoldbach.RSBounds.BacklundCountIdentity.N_le (2 * T) : ℝ) -
        (TernaryGoldbach.RSBounds.BacklundCountIdentity.N_le T : ℝ) =
      (∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s : ℝ) := by
    unfold TernaryGoldbach.RSBounds.BacklundCountIdentity.N_le
    have hadd := Finset.sum_sdiff hsub (f := fun ρ => (analyticOrderAt riemannZeta ρ).toNat)
    have hnat : (∑ s ∈ ZFinset χ T, (analyticOrderAt riemannZeta s).toNat) +
        (∑ ρ ∈ TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros T,
          (analyticOrderAt riemannZeta ρ).toNat) =
        ∑ ρ ∈ TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros (2 * T),
          (analyticOrderAt riemannZeta ρ).toNat := by
      rwa [hsdiff] at hadd
    have hcast : ((∑ s ∈ ZFinset χ T, (analyticOrderAt riemannZeta s).toNat : ℕ) : ℝ) =
        ((∑ ρ ∈ TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros (2 * T),
          (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) -
        ((∑ ρ ∈ TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros T,
          (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) := by
      have : ((∑ s ∈ ZFinset χ T, (analyticOrderAt riemannZeta s).toNat : ℕ) : ℝ) +
          ((∑ ρ ∈ TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros T,
            (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) =
          ((∑ ρ ∈ TernaryGoldbach.RSBounds.BacklundCountIdentity.closedPositiveZeros (2 * T),
            (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [← hcast, hLf]
    push_cast
    exact Finset.sum_congr rfl fun s _ => rfl
  rw [← hsum_diff]
  have h1 := (abs_lt.mp hb1).2
  have h2 := (abs_lt.mp hb2).1
  have hlogT_le : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0; linarith
  have hlog2T_le : Real.log (2 * T) ≤ 2 * T := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * T); linarith
  have hloglogT_le : Real.log (Real.log T) ≤ Real.log T := by
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have := Real.log_le_sub_one_of_pos hlogT_pos; linarith
  have hloglog2T_le : Real.log (Real.log (2 * T)) ≤ Real.log (2 * T) := by
    have hpos : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlog2pi : Real.log (2 * Real.pi) ≤ 2 := by
    have h1' : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have h2' : Real.log (2 * Real.pi) ≤ Real.log 7 := Real.log_le_log (by positivity) h1'
    have h3' : Real.log 7 ≤ 2 := by
      have h7 : (7 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      calc Real.log 7 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h7
        _ = 2 := Real.log_exp 2
    linarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmain_diff :
      (2 * T / (2 * Real.pi) * Real.log (2 * T / (2 * Real.pi)) - 2 * T / (2 * Real.pi) + 7 / 8) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8) ≥
      (T / (2 * Real.pi)) * Real.log T - T := by
    have h1' : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log T - Real.log (2 * Real.pi) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hT0.ne']
    have h2' : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
      Real.log_div hT0.ne' (by positivity)
    rw [h1', h2']
    have heq : (2 * T / (2 * Real.pi) * (Real.log 2 + Real.log T - Real.log (2 * Real.pi)) -
        2 * T / (2 * Real.pi) + 7 / 8) -
        (T / (2 * Real.pi) * (Real.log T - Real.log (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8) =
        (T / (2 * Real.pi)) * Real.log T + (T / (2 * Real.pi)) * (2 * Real.log 2 - Real.log (2 * Real.pi) - 1) := by
      ring
    rw [heq]
    have hpi : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    have hbd : (T / (2 * Real.pi)) * (Real.log (2 * Real.pi) + 1) ≤ T := by
      have hpos : 0 ≤ T / (2 * Real.pi) := by positivity
      have h1'' : T / (2 * Real.pi) ≤ T / 6 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hpi) hT0.le
      nlinarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)]
    nlinarith [mul_nonneg (show 0 ≤ T / (2 * Real.pi) by positivity) hlog2_nn]
  linarith

/-! ### 3. Case q >= 2 (primitive nonprincipal character) via one-sided rectangle [T1, T2] -/

private lemma exists_dirGoodHeight_in_Ioo {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ1 : χ ≠ 1) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b,
      Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ t := by
  classical
  let Z := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ b
  let bad : Finset ℝ := Z.image (fun ρ => |ρ.im|)
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨t, ht_mem, ht_not⟩ := hinf.exists_notMem_finset bad
  refine ⟨t, ht_mem, ?_⟩
  intro ρ h1 h2 him hL0
  have hρZ : ρ ∈ Z :=
    (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.mem_dirZeros_iff
      hχ1 (by linarith)).mpr ⟨h1, h2, by rw [him]; exact ht_mem.2.le, hL0⟩
  exact ht_not (Finset.mem_image.mpr ⟨ρ, hρZ, him⟩)

private lemma norm_digamma_sub_log_im_le {w : ℂ} (hre0 : 0 < w.re) (hre3 : |w.re| ≤ 3)
    (him : 2 ≤ |w.im|) :
    ‖Complex.digamma w - (Real.log |w.im| : ℂ)‖ ≤ 7 := by
  have hst := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hre0 (by linarith)
  have h1 : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / 4 := by
    rw [norm_div]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hw : 2 ≤ ‖w‖ := him.trans (Complex.abs_im_le_norm w)
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 3 / w.im ^ 2 ≤ 3 / 4 := by
    have hsq : 4 ≤ w.im ^ 2 := by nlinarith [sq_abs w.im]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : ‖Complex.log w - (Real.log |w.im| : ℂ)‖ ≤ 5 := by
    have him0 : 0 < |w.im| := by linarith
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im, abs_zero] at him; linarith
    have hnorm_ge : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hnorm_le : ‖w‖ ≤ 3 * |w.im| := by
      have := Complex.norm_le_abs_re_add_abs_im w; linarith
    have hre_diff : |(Complex.log w - (Real.log |w.im| : ℂ)).re| ≤ Real.log 3 := by
      rw [Complex.sub_re, Complex.log_re, Complex.ofReal_re]
      have h1' : 0 ≤ Real.log ‖w‖ - Real.log |w.im| :=
        sub_nonneg.mpr (Real.log_le_log him0 hnorm_ge)
      have h2' : Real.log ‖w‖ - Real.log |w.im| ≤ Real.log 3 := by
        rw [← Real.log_div (norm_pos_iff.mpr hw0).ne' him0.ne']
        exact Real.log_le_log (div_pos (norm_pos_iff.mpr hw0) him0) ((div_le_iff₀ him0).mpr hnorm_le)
      rw [abs_of_nonneg h1']; exact h2'
    have him_diff : |(Complex.log w - (Real.log |w.im| : ℂ)).im| ≤ Real.pi := by
      rw [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero]
      exact Complex.abs_arg_le_pi w
    have hlog3 : Real.log 3 ≤ 1.5 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      have h3' : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith [Real.log_two_lt_d9]
    have hsum := Complex.norm_le_abs_re_add_abs_im (Complex.log w - (Real.log |w.im| : ℂ))
    linarith [Real.pi_lt_d2]
  have hid : Complex.digamma w - (Real.log |w.im| : ℂ) =
      (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w +
        (Complex.log w - (Real.log |w.im| : ℂ)) := by ring
  rw [hid]
  have t1 := norm_add_le ((Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) - (1 / 2 : ℂ) / w)
    (Complex.log w - (Real.log |w.im| : ℂ))
  have t2 := norm_sub_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w) ((1 / 2 : ℂ) / w)
  linarith

private lemma horiz_LFunction_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {S : ℝ} (hS : 2 ≤ S)
    (hgood : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ S) :
    |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
      (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + S * I)).im| ≤
      Real.pi * (0.35 * Real.log ((q : ℝ) * S) + 7) := by
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hS0 : 0 < S := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let P : ℝ := Real.log ((q : ℝ) * (S + 6.6) / (2 * Real.pi))
  have hP0 : 0 ≤ P := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  let Rdir := DirichletCircleMajorant.Rdir
  let B : ℂ → ℝ := fun z => DirichletCircleMajorant.fourPieceScalar 13.26 P z.re
  have hB : CircleIntegrable B (5 / 4 : ℂ) Rdir :=
    DirichletCircleMajorant.fourPiece_circleIntegrable 13.26 P
  have hB0 : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) Rdir, 0 ≤ B z := fun z _ =>
    DirichletCircleMajorant.fourPieceScalar_nonneg (by norm_num) hP0
  have hfb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) Rdir,
      ‖DirichletCharacter.LFunction χ (z + S * I)‖ ≤ Real.exp (B z) := by
    intro z hz
    have hsp := DirichletCircleMajorant.sphere_dir_bounds hz
    have ht : |S + z.im| ≤ S + 8 / 5 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hsp.2.2]
    have heq : z + S * I = (z.re : ℂ) + ((S + z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [add_comm]
    rw [heq]
    exact DirichletCircleMajorant.LFunction_sphere_le hq hχ hS hz ht
  have hgb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) Rdir,
      ‖DirichletCharacter.LFunction χ⁻¹ (z - S * I)‖ ≤ Real.exp (B z) := by
    intro z hz
    have hsp := DirichletCircleMajorant.sphere_dir_bounds hz
    have ht : |z.im - S| ≤ S + 8 / 5 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hsp.2.2]
    have heq : z - S * I = (z.re : ℂ) + ((z.im - S : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [heq]
    exact DirichletCircleMajorant.LFunction_sphere_le hq hχ.inv hS hz ht
  have hhor := DirichletCountIdentity.horizontal_argument_bound_dir
    hq hχ (R := Rdir) hS hgood (by norm_num [Rdir, DirichletCircleMajorant.Rdir])
    hB hB0 hfb hgb
  have hanchor : -Real.log 3.426 ≤ Real.log ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + S * I)‖ := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3.426)
      (DirichletBasics.LFunction_norm_lower_five_fourths_3426 χ S)
    simpa [Real.log_div, Real.log_one] using hl
  have hqlog : Real.log (Rdir / (3 / 4)) = Real.log (32 / 15) := by
    dsimp [Rdir, DirichletCircleMajorant.Rdir]; norm_num
  have hqlog_pos : 0 < Real.log (32 / 15) := Real.log_pos (by norm_num)
  have havg : circleAverage B (5 / 4 : ℂ) Rdir / Real.log (32 / 15) ≤ 2.3186 + 0.3297 * P :=
    DirichletCircleMajorant.fourPiece_average_dir_le hP0
  have hP_le : P ≤ Real.log ((q : ℝ) * S) := by
    dsimp [P]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have h6 : S + 6.6 ≤ S * (2 * Real.pi) := by nlinarith [Real.pi_gt_three]
    nlinarith
  have hlog3426 : Real.log 3.426 / Real.log (32 / 15) ≤ 2 := by
    rw [div_le_iff₀ hqlog_pos]
    have h1 : Real.log 3.426 ≤ 1.3 := by
      have h34 : (3.426 : ℝ) ≤ Real.exp 1.3 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.3) 4
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
      calc Real.log 3.426 ≤ Real.log (Real.exp 1.3) := Real.log_le_log (by norm_num) h34
        _ = 1.3 := Real.log_exp 1.3
    have h2 : (0.7 : ℝ) ≤ Real.log (32 / 15) := by
      have he : Real.exp 0.7 ≤ 32 / 15 := by
        have h := Real.exp_bound (x := (0.7 : ℝ)) (n := 4) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith [(abs_le.mp h).2]
      calc (0.7 : ℝ) = Real.log (Real.exp 0.7) := (Real.log_exp 0.7).symm
        _ ≤ Real.log (32 / 15) := Real.log_le_log (Real.exp_pos _) he
    linarith
  have hpiS : 2 / (Real.pi * S) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  rw [hqlog] at hhor
  have hstep : (circleAverage B (5 / 4 : ℂ) Rdir -
      Real.log ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + S * I)‖) /
      (2 * Real.log (32 / 15)) ≤
      (circleAverage B (5 / 4 : ℂ) Rdir / Real.log (32 / 15) + Real.log 3.426 / Real.log (32 / 15)) / 2 := by
    rw [← add_div, div_div, mul_comm (Real.log (32 / 15)) 2]
    gcongr; linarith
  have hdiv : |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
      (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + S * I)).im| / Real.pi ≤
      0.35 * Real.log ((q : ℝ) * S) + 7 := by
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * S) := Real.log_nonneg (by nlinarith)
    linarith
  exact (div_le_iff₀ Real.pi_pos).mp hdiv |>.trans_eq (mul_comm _ _)

private lemma one_sided_rect_count_q_ge_2 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T1 T2 : ℝ}
    (hT1 : 4 ≤ T1) (h12 : T1 < T2)
    (hg1 : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ T1)
    (hg2 : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ T2) :
    let Λ := DirichletCharacter.completedLFunction χ
    let z0 : ℂ := -(1 / 4 : ℂ) + (T1 : ℂ) * I
    let w0 : ℂ := (5 / 4 : ℂ) + (T2 : ℂ) * I
    ((∑ ρ ∈ (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ T2).filter
        (fun ρ => T1 < ρ.im), analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) =
      (TernaryGoldbach.Explicit.rectInt (logDeriv Λ) z0 w0).im / (2 * Real.pi) := by
  classical
  intro Λ z0 w0
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hT1_pos : 0 < T1 := by linarith
  have hT2_pos : 0 < T2 := by linarith
  let Rbox : ℝ := 2 * (T2 + 3)
  have hRbox : 0 < Rbox := by dsimp [Rbox]; linarith
  have hzre : z0.re = (-1 / 4 : ℝ) := by simp [z0]; norm_num
  have hwre : w0.re = (5 / 4 : ℝ) := by simp [w0]
  have hzim : z0.im = T1 := by simp [z0]
  have hwim : w0.im = T2 := by simp [w0]
  have hrect : [[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]] ⊆ Metric.ball (5 / 4 : ℂ) (Rbox / 2) := by
    intro u hu
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim, Set.uIcc_of_le (by norm_num),
      Set.uIcc_of_le h12.le] at hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : |u.re - 5 / 4| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hu.1.1, hu.1.2]
    have him : |u.im| ≤ T2 := by rw [abs_le]; constructor <;> linarith [hu.2.1, hu.2.2]
    have hnorm : ‖u - (5 / 4 : ℂ)‖ ≤ |u.re - 5 / 4| + |u.im| := by
      simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (u - (5 / 4 : ℂ))
    dsimp [Rbox]; linarith
  have hsides :
      (∀ x ∈ [[z0.re, w0.re]], Λ ((x : ℂ) + (z0.im : ℂ) * I) ≠ 0) ∧
      (∀ x ∈ [[z0.re, w0.re]], Λ ((x : ℂ) + (w0.im : ℂ) * I) ≠ 0) ∧
      (∀ y ∈ [[z0.im, w0.im]], Λ ((w0.re : ℂ) + (y : ℂ) * I) ≠ 0) ∧
      (∀ y ∈ [[z0.im, w0.im]], Λ ((z0.re : ℂ) + (y : ℂ) * I) ≠ 0) := by
    have hbot : ∀ σ : ℝ, Λ ((σ : ℂ) + T1 * I) ≠ 0 := by
      intro σ
      by_cases h1 : 1 ≤ σ
      · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; exact h1)
      · by_cases h0 : σ ≤ 0
        · exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
            hχ hχ1 (by simp; exact h0)
        · push Not at h0 h1
          have hL := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.LFunction_horizontal_ne_zero
            hχ hχ1 hT1_pos hg1 σ
          have hs0 : (σ : ℂ) + T1 * I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)] at hL
          exact left_ne_zero_of_mul hL
    have htop : ∀ σ : ℝ, Λ ((σ : ℂ) + T2 * I) ≠ 0 := by
      intro σ
      by_cases h1 : 1 ≤ σ
      · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; exact h1)
      · by_cases h0 : σ ≤ 0
        · exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
            hχ hχ1 (by simp; exact h0)
        · push Not at h0 h1
          have hL := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.LFunction_horizontal_ne_zero
            hχ hχ1 hT2_pos hg2 σ
          have hs0 : (σ : ℂ) + T2 * I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)] at hL
          exact left_ne_zero_of_mul hL
    refine ⟨fun x _ => by rw [hzim]; exact hbot x, fun x _ => by rw [hwim]; exact htop x,
      fun y _ => by rw [hwre]; exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num),
      fun y _ => by
        rw [hzre]
        exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
          hχ hχ1 (by simp; norm_num)⟩
  have hri := TernaryGoldbach.Explicit.rectInt_logDeriv_mul
    (DirichletCharacter.differentiable_completedLFunction hχ1)
    hRbox (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num))
    (by rw [hzre, hwre]; norm_num) (by rw [hzim, hwim]; exact h12) hrect hsides
    isOpen_univ (Set.subset_univ _) (differentiableOn_const (1 : ℂ))
  have hsum_eq : (TernaryGoldbach.Explicit.zerosIn Λ (5 / 4 : ℂ) Rbox (Rbox / 2)).filter
      (fun u => z0.re < u.re ∧ u.re < w0.re ∧ z0.im < u.im ∧ u.im < w0.im) =
      (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ T2).filter
        (fun ρ => T1 < ρ.im) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_filter,
      Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hu1, hu2, hu3, hu4⟩
      have hu_mem := TernaryGoldbach.Explicit.mem_zerosIn hu
      have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hu_mem.1]
      have hf := DirichletCharacter.differentiable_completedLFunction hχ1
      have hdiv := hu_mem.2
      rw [TernaryGoldbach.Explicit.divB,
        MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hsb] at hdiv
      have hcomp0 : Λ u = 0 := by
        by_contra hne; exact hdiv (by simp [(hf.analyticAt u).analyticOrderAt_eq_zero.mpr hne])
      have hu_pos : 0 < u.re := by
        by_contra hle; push Not at hle
        exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
          hχ hχ1 hle hcomp0
      have hu_lt1 : u.re < 1 := by
        by_contra hge; push Not at hge
        exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) hge hcomp0
      rw [hzim] at hu3; rw [hwim] at hu4
      have hu' : u ∈ TernaryGoldbach.Explicit.zerosIn (DirichletCharacter.completedLFunction χ) (5 / 4)
          (2 * (T2 + 3)) (T2 + 3) := by
        dsimp [Λ, Rbox] at hu; rw [show 2 * (T2 + 3) / 2 = T2 + 3 by ring] at hu; exact hu
      exact ⟨⟨hu', hu_pos, hu_lt1, by rw [abs_of_pos (by linarith)]; exact hu4.le⟩, hu3⟩
    · rintro ⟨⟨hu, hu1, hu2, hu3⟩, hgt1⟩
      have hu_mem := TernaryGoldbach.Explicit.mem_zerosIn hu
      have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hu_mem.1]
      have hf := DirichletCharacter.differentiable_completedLFunction hχ1
      have hdiv := hu_mem.2
      rw [TernaryGoldbach.Explicit.divB,
        MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hf.analyticAt z) hsb] at hdiv
      have hcomp0 : Λ u = 0 := by
        by_contra hne; exact hdiv (by simp [(hf.analyticAt u).analyticOrderAt_eq_zero.mpr hne])
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu1; simp at hu1
      have hL0 : DirichletCharacter.LFunction χ u = 0 := by
        dsimp [Λ] at hcomp0
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ u (.inl hu0), hcomp0, zero_div]
      have him_lt : u.im < T2 := by
        have habs : |u.im| < T2 := lt_of_le_of_ne hu3 fun heq => hg2 u hu1 hu2 heq hL0
        rwa [abs_of_pos (by linarith)] at habs
      have hu' : u ∈ TernaryGoldbach.Explicit.zerosIn Λ (5 / 4) Rbox (Rbox / 2) := by
        dsimp [Λ, Rbox]; rw [show 2 * (T2 + 3) / 2 = T2 + 3 by ring]; exact hu
      exact ⟨hu', by rw [hzre]; linarith, by rw [hwre]; linarith, by rw [hzim]; exact hgt1, by rw [hwim]; exact him_lt⟩
  simp only [mul_one] at hri
  rw [hsum_eq] at hri
  have hsum_cast : (∑ u ∈ (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ T2).filter
      (fun ρ => T1 < ρ.im), ((TernaryGoldbach.Explicit.divB Λ (5 / 4 : ℂ) Rbox u).toNat : ℂ)) =
      (((∑ u ∈ (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ T2).filter
      (fun ρ => T1 < ρ.im), analyticOrderNatAt (DirichletCharacter.LFunction χ) u : ℕ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_dir := (Finset.mem_filter.mp hu).1
    have hu_mem := (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.mem_dirZeros_iff
      hχ1 hT2_pos).mp hu_dir
    have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (TernaryGoldbach.Explicit.mem_zerosIn (Finset.mem_filter.mp hu_dir).1).1.le.trans (by dsimp [Rbox]; linarith)
    rw [TernaryGoldbach.Explicit.divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z) hsb]
    have hntop : analyticOrderAt (DirichletCharacter.completedLFunction χ) u ≠ ⊤ := by
      intro htop
      have hzero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z)
        isPreconnected_univ (Set.mem_univ u) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (5 / 4 : ℂ))
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num) hzero
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
    have hk' : analyticOrderNatAt (DirichletCharacter.completedLFunction χ) u = k := by
      rw [analyticOrderNatAt, ← hk]; rfl
    rw [← Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.analyticOrderNatAt_completed_eq
      χ hχ1 hu_mem.1]
    norm_cast
    rw [← hk, hk', ENat.map_natCast, WithTop.untop₀_coe]; rfl
  rw [hsum_cast] at hri
  have him := congrArg Complex.im hri
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, mul_one, mul_zero,
    sub_zero] at him
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  rw [him]
  field_simp [h2pi]; ring

private lemma completedL_horiz_ne_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {S : ℝ} (hS : 0 < S)
    (hg : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ S) (σ : ℝ) :
    DirichletCharacter.completedLFunction χ ((σ : ℂ) + S * I) ≠ 0 := by
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  by_cases h1 : 1 ≤ σ
  · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; exact h1)
  · by_cases h0 : σ ≤ 0
    · exact Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
        hχ hχ1 (by simp; exact h0)
    · push Not at h0 h1
      have hL := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.LFunction_horizontal_ne_zero
        hχ hχ1 hS hg σ
      have hs0 : (σ : ℂ) + S * I ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)] at hL
      exact left_ne_zero_of_mul hL

private lemma rect_im_decomp_q_ge_2 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T1 T2 : ℝ} (hT1 : 4 ≤ T1) (h12 : T1 < T2)
    (hg1 : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ T1)
    (hg2 : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ T2) :
    let Λ := DirichletCharacter.completedLFunction χ
    (TernaryGoldbach.Explicit.rectInt (logDeriv Λ) (-(1 / 4 : ℂ) + (T1 : ℂ) * I) ((5 / 4 : ℂ) + (T2 : ℂ) * I)).im =
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + T1 * I)).im) -
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + T2 * I)).im) +
      (T2 - T1) * Real.log q +
      2 * ∫ y in T1..T2, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re := by
  intro Λ
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hΛ_ana : AnalyticOnNhd ℂ Λ Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z
  let z0 : ℂ := -(1 / 4 : ℂ) + (T1 : ℂ) * I
  let w0 : ℂ := (5 / 4 : ℂ) + (T2 : ℂ) * I
  have hcont_h : ∀ S : ℝ, (∀ σ : ℝ, Λ ((σ : ℂ) + S * I) ≠ 0) →
      Continuous (fun x : ℝ => logDeriv Λ ((x : ℂ) + S * I)) := fun S hnz =>
    Continuous.div (hΛ_ana.deriv.continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun _ => Set.mem_univ _)
      ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
        (Complex.continuous_ofReal.add continuous_const)) hnz
  have hcont_v : ∀ σ : ℝ, (∀ y : ℝ, Λ ((σ : ℂ) + y * I) ≠ 0) →
      Continuous (fun y : ℝ => logDeriv Λ ((σ : ℂ) + y * I)) := fun σ hnz =>
    Continuous.div (hΛ_ana.deriv.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => Set.mem_univ _)
      ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))) hnz
  have hi1 := (hcont_h T1 (completedL_horiz_ne_zero hq hχ (by linarith) hg1)).intervalIntegrable (μ := volume) (-1 / 4) (5 / 4)
  have hi2 := (hcont_h T2 (completedL_horiz_ne_zero hq hχ (by linarith) hg2)).intervalIntegrable (μ := volume) (-1 / 4) (5 / 4)
  have hi3 := (hcont_v (5 / 4) fun y =>
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num)).intervalIntegrable (μ := volume) T1 T2
  have hi4 := (hcont_v (-1 / 4) fun y =>
    Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero
      hχ hχ1 (by simp; norm_num)).intervalIntegrable (μ := volume) T1 T2
  have hrect_im : (TernaryGoldbach.Explicit.rectInt (logDeriv Λ) z0 w0).im =
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + T1 * I)).im) -
      (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + T2 * I)).im) +
      (∫ y in T1..T2, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re) -
      (∫ y in T1..T2, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re) := by
    unfold TernaryGoldbach.Explicit.rectInt
    have hzre : z0.re = (-1 / 4 : ℝ) := by simp [z0]; norm_num
    have hwre : w0.re = (5 / 4 : ℝ) := by simp [w0]
    have hzim : z0.im = T1 := by simp [z0]
    have hwim : w0.im = T2 := by simp [w0]
    rw [hzre, hwre, hzim, hwim]
    have hi3' : IntervalIntegrable (fun y : ℝ => logDeriv Λ (((5 / 4 : ℝ) : ℂ) + y * I)) volume T1 T2 := by
      simpa using hi3
    have hi4' : IntervalIntegrable (fun y : ℝ => logDeriv Λ (((-1 / 4 : ℝ) : ℂ) + y * I)) volume T1 T2 := by
      simpa using hi4
    rw [Complex.sub_im, Complex.add_im, Complex.sub_im,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi1,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi2,
      smul_eq_mul, smul_eq_mul,
      show ∀ c : ℂ, (I * c).im = c.re from fun c => by simp,
      show ∀ c : ℂ, (I * c).im = c.re from fun c => by simp,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi3',
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi4']
    simp only [Complex.imCLM_apply, Complex.reCLM_apply]
    have hc3 : (∫ y in T1..T2, (logDeriv Λ (((5 / 4 : ℝ) : ℂ) + y * I)).re) =
        ∫ y in T1..T2, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re :=
      intervalIntegral.integral_congr fun y _ => by push_cast; rfl
    have hc4 : (∫ y in T1..T2, (logDeriv Λ (((-1 / 4 : ℝ) : ℂ) + y * I)).re) =
        ∫ y in T1..T2, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re :=
      intervalIntegral.integral_congr fun y _ => by
        rw [show (((-1 / 4 : ℝ) : ℂ) + y * I) = -(1 / 4 : ℂ) + y * I by push_cast; ring]
    rw [hc3, hc4]
  have hleft_eq : (∫ y in T1..T2, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re) =
      -(T2 - T1) * Real.log q - ∫ y in T1..T2, (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re := by
    have hpt : ∀ y : ℝ, (logDeriv Λ (-(1 / 4 : ℂ) + y * I)).re =
        -Real.log q - (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re := by
      intro y
      have h1_eq : 1 - (-(1 / 4 : ℂ) + y * I) = conj ((5 / 4 : ℂ) + y * I) := by
        apply Complex.ext
        · simp [map_ofNat]; norm_num
        · simp [map_ofNat]
      have hnz : DirichletCharacter.completedLFunction χ⁻¹ (1 - (-(1 / 4 : ℂ) + y * I)) ≠ 0 :=
        DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1') (by simp)
      rw [Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completedLFunction_one_sub
        hχ hχ1 hnz, h1_eq,
        Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completedLFunction_conj
        χ⁻¹ hχ1' ((5 / 4 : ℂ) + y * I), inv_inv]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.conj_re]; rfl
    simp_rw [hpt]
    have hintR : IntervalIntegrable (fun y : ℝ => (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re) volume T1 T2 := by
      refine (Complex.continuous_re.comp (Continuous.div
        (hΛ_ana.deriv.continuousOn.comp_continuous
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => Set.mem_univ _)
        ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        (fun y => DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hintR,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hrect_im, hleft_eq]
  ring

private lemma completedL_horiz_im_bound {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {S : ℝ} (hS : 4 ≤ S)
    (hg : Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ S) :
    |∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv (DirichletCharacter.completedLFunction χ) ((x : ℂ) + S * I)).im| ≤
      2 * Real.pi * (0.35 * Real.log ((q : ℝ) * S) + 7) + 6 := by
  let Λ := DirichletCharacter.completedLFunction χ
  let L := DirichletCharacter.LFunction χ
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hΛ_ana : AnalyticOnNhd ℂ Λ Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z
  have hL_ana : AnalyticOnNhd ℂ L Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  have hSpos : 0 < S := by linarith
  have hnz := completedL_horiz_ne_zero hq hχ hSpos hg
  have hL0 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.LFunction_horizontal_ne_zero
    hχ hχ1 hSpos hg
  have hcontΛ : Continuous (fun x : ℝ => (logDeriv Λ ((x : ℂ) + S * I)).im) :=
    Complex.continuous_im.comp (Continuous.div
      (hΛ_ana.deriv.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun _ => Set.mem_univ _)
      ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
        (Complex.continuous_ofReal.add continuous_const)) hnz)
  have hsymm : (∫ x in (-1 / 4 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + S * I)).im) =
      2 * ∫ x in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((x : ℂ) + S * I)).im := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcontΛ.intervalIntegrable (μ := volume) (-1 / 4) (1 / 2))
      (hcontΛ.intervalIntegrable (μ := volume) (1 / 2) (5 / 4))).symm
    have hpt_refl : ∀ x : ℝ, (logDeriv Λ ((x : ℂ) + S * I)).im =
        (logDeriv Λ (((1 - x : ℝ) : ℂ) + S * I)).im := by
      intro x
      have hc : 1 - ((x : ℂ) + S * I) = conj (((1 - x : ℝ) : ℂ) + S * I) := by apply Complex.ext <;> simp
      have hnz' : DirichletCharacter.completedLFunction χ⁻¹ (1 - ((x : ℂ) + S * I)) ≠ 0 := by
        rw [hc, Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.completedLFunction_conj χ⁻¹ hχ1' _, inv_inv]
        exact (map_ne_zero _).mpr (hnz (1 - x))
      rw [Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completedLFunction_one_sub
        hχ hχ1 hnz', hc,
        Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completedLFunction_conj
        χ⁻¹ hχ1' _, inv_inv]
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.conj_im]; ring
    have hleft : (∫ x in (-1 / 4 : ℝ)..(1 / 2 : ℝ), (logDeriv Λ ((x : ℂ) + S * I)).im) =
        ∫ u in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((u : ℂ) + S * I)).im := by
      rw [intervalIntegral.integral_congr (fun x _ => hpt_refl x)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (logDeriv Λ ((u : ℂ) + S * I)).im) (a := (-1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) 1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, show (1 : ℝ) - (-1 / 4) = 5 / 4 by ring] at hsub
      exact hsub
    rw [hsplit, hleft, two_mul]
  rw [hsymm]
  have hsplit_right : (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((σ : ℂ) + S * I)).im) =
      (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv L ((σ : ℂ) + S * I)).im) +
      (1 / 2 : ℝ) * ∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (Complex.digamma (if χ.Even then ((σ : ℂ) + S * I) / 2 else (((σ : ℂ) + S * I) + 1) / 2)).im := by
    have hcongr : (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv Λ ((σ : ℂ) + S * I)).im) =
        ∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
          ((logDeriv L ((σ : ℂ) + S * I)).im +
           (1 / 2 : ℝ) * (Complex.digamma (if χ.Even then ((σ : ℂ) + S * I) / 2
             else (((σ : ℂ) + S * I) + 1) / 2)).im) := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ
      have hre : 0 < ((σ : ℂ) + S * I).re := by simp; linarith [hσ.1]
      rw [Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completed_eq_add_of_re_pos
        χ hχ1 hre (hL0 σ),
        Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_gammaFactor_of_re_pos χ hre]
      dsimp only [L]
      simp [Complex.add_im, Complex.neg_im, Complex.mul_im]
    rw [hcongr]
    have hiL : ContinuousOn (fun σ : ℝ => (logDeriv L ((σ : ℂ) + S * I)).im) (Set.Icc (1 / 2) (5 / 4)) := by
      refine Complex.continuous_im.comp_continuousOn (ContinuousOn.div ?_ ?_ fun σ _ => hL0 σ)
      · exact (hL_ana.deriv.continuousOn.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn fun _ _ => Set.mem_univ _)
      · exact (DirichletCharacter.differentiable_LFunction hχ1).continuous.comp_continuousOn
          (Complex.continuous_ofReal.add continuous_const).continuousOn
    have hiD : ContinuousOn (fun σ : ℝ =>
        (Complex.digamma (if χ.Even then ((σ : ℂ) + S * I) / 2 else (((σ : ℂ) + S * I) + 1) / 2)).im)
        (Set.Icc (1 / 2) (5 / 4)) := by
      split_ifs
      · exact Complex.continuous_im.comp_continuousOn
          (GammaSolution.analyticOnNhd_digamma.continuousOn.comp
            ((Complex.continuous_ofReal.add continuous_const).div_const 2).continuousOn fun σ hσ => by
              rw [GammaSolution.mem_rightHalfPlane_iff]; simp [Complex.div_ofNat_re]; linarith [hσ.1])
      · exact Complex.continuous_im.comp_continuousOn
          (GammaSolution.analyticOnNhd_digamma.continuousOn.comp
            (((Complex.continuous_ofReal.add continuous_const).add continuous_const).div_const 2).continuousOn
              fun σ hσ => by
                rw [GammaSolution.mem_rightHalfPlane_iff]; simp [Complex.div_ofNat_re]; linarith [hσ.1])
    rw [intervalIntegral.integral_add (hiL.intervalIntegrable_of_Icc (by norm_num))
        ((hiD.const_mul _).intervalIntegrable_of_Icc (by norm_num)),
      intervalIntegral.integral_const_mul]
  rw [hsplit_right]
  have hLhor := horiz_LFunction_bound hq hχ (by linarith) hg
  have hDhor : |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
      (Complex.digamma (if χ.Even then ((σ : ℂ) + S * I) / 2 else (((σ : ℂ) + S * I) + 1) / 2)).im| ≤ 6 := by
    have hbd : ∀ σ ∈ Set.uIoc (1 / 2 : ℝ) (5 / 4 : ℝ),
        ‖(Complex.digamma (if χ.Even then ((σ : ℂ) + S * I) / 2 else (((σ : ℂ) + S * I) + 1) / 2)).im‖ ≤ 7 := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      let w : ℂ := if χ.Even then ((σ : ℂ) + S * I) / 2 else (((σ : ℂ) + S * I) + 1) / 2
      have hwre0 : 0 < w.re := by dsimp [w]; split_ifs <;> simp [Complex.div_ofNat_re] <;> linarith [hσ.1]
      have hwre3 : |w.re| ≤ 3 := by
        rw [abs_of_pos hwre0]; dsimp [w]; split_ifs <;> simp [Complex.div_ofNat_re] <;> linarith [hσ.2]
      have hwim : w.im = S / 2 := by dsimp [w]; split_ifs <;> simp [Complex.div_ofNat_im]
      have hst := norm_digamma_sub_log_im_le hwre0 hwre3 (by rw [hwim, abs_of_pos (by linarith)]; linarith)
      have him_eq : (Complex.digamma w - (Real.log |w.im| : ℂ)).im = (Complex.digamma w).im := by simp
      rw [Real.norm_eq_abs, ← him_eq]
      exact (Complex.abs_im_le_norm _).trans hst
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hint
    norm_num at hint
    linarith
  have htri := abs_add_le (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ), (logDeriv L ((σ : ℂ) + S * I)).im)
    ((1 / 2 : ℝ) * ∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
      (Complex.digamma (if χ.Even then ((σ : ℂ) + S * I) / 2 else (((σ : ℂ) + S * I) + 1) / 2)).im)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
  linarith

private lemma completedL_vert_re_lower {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {CL : ℝ}
    (hLbd : ∀ s : ℂ, 5 / 4 ≤ s.re → ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ CL)
    {T1 T2 : ℝ} (hT1 : 4 ≤ T1) (h12 : T1 < T2) :
    (T2 - T1) * Real.log T1 - (2 * CL + Real.log Real.pi + Real.log 2 + 7) * (T2 - T1) ≤
      2 * ∫ y in T1..T2, (logDeriv (DirichletCharacter.completedLFunction χ) ((5 / 4 : ℂ) + y * I)).re := by
  let Λ := DirichletCharacter.completedLFunction χ
  let L := DirichletCharacter.LFunction χ
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hΛ_ana : AnalyticOnNhd ℂ Λ Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt z
  have hT1_pos : 0 < T1 := by linarith
  let a_re : ℝ := if χ.Even then 5 / 4 else 9 / 4
  have hpt : ∀ y ∈ Set.Icc T1 T2,
      Real.log T1 - (2 * CL + Real.log Real.pi + Real.log 2 + 7) ≤
        2 * (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re := by
    intro y hy
    have h54 : 0 < ((5 / 4 : ℂ) + y * I).re := by simp
    rw [Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_completed_eq_add_of_re_pos
      χ hχ1 h54 (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.LFunction_anchor_ne_zero χ y),
      Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.logDeriv_gammaFactor_of_re_pos χ h54]
    have harg : (if χ.Even then ((5 / 4 : ℂ) + y * I) / 2 else (((5 / 4 : ℂ) + y * I) + 1) / 2) =
        ((a_re : ℂ) + y * I) / 2 := by
      dsimp [a_re]; split_ifs <;> push_cast <;> ring
    rw [harg]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, zero_div, mul_zero,
      sub_zero]
    have hL1 : |(logDeriv L ((5 / 4 : ℂ) + y * I)).re| ≤ CL :=
      (Complex.abs_re_le_norm _).trans (hLbd _ (by simp))
    let w : ℂ := ((a_re : ℂ) + y * I) / 2
    have hwre0 : 0 < w.re := by dsimp [w, a_re]; split_ifs <;> simp [Complex.div_ofNat_re]
    have hwre3 : |w.re| ≤ 3 := by
      rw [abs_of_pos hwre0]; dsimp [w, a_re]; split_ifs <;> simp [Complex.div_ofNat_re] <;> norm_num
    have hwim : w.im = y / 2 := by dsimp [w]; simp [Complex.div_ofNat_im]
    have hy4 : 4 ≤ y := by linarith [hy.1]
    have hst := norm_digamma_sub_log_im_le hwre0 hwre3 (by rw [hwim, abs_of_pos (by linarith)]; linarith)
    have hre_diff : |(Complex.digamma w).re - Real.log (y / 2)| ≤ 7 := by
      have heq : (Complex.digamma w - (Real.log |w.im| : ℂ)).re = (Complex.digamma w).re - Real.log (y / 2) := by
        rw [Complex.sub_re, Complex.ofReal_re, hwim, abs_of_pos (by linarith)]
      rw [← heq]
      exact (Complex.abs_re_le_norm _).trans hst
    have hlogy : Real.log T1 ≤ Real.log y := Real.log_le_log hT1_pos hy.1
    have hlogdiv : Real.log (y / 2) = Real.log y - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have hL_ge := (abs_le.mp hL1).1
    have hD_ge := (abs_le.mp hre_diff).1
    linarith
  have hintR : IntervalIntegrable (fun y : ℝ => 2 * (logDeriv Λ ((5 / 4 : ℂ) + y * I)).re) volume T1 T2 := by
    refine ((Complex.continuous_re.comp (Continuous.div
      (hΛ_ana.deriv.continuousOn.comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun _ => Set.mem_univ _)
      ((DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      (fun y => DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num)))).const_mul 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on h12.le (continuous_const.intervalIntegrable T1 T2) hintR hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
  linarith [show (T2 - T1) * (Real.log T1 - (2 * CL + Real.log Real.pi + Real.log 2 + 7)) =
    (T2 - T1) * Real.log T1 - (2 * CL + Real.log Real.pi + Real.log 2 + 7) * (T2 - T1) by ring]

private lemma one_sided_rect_im_lower {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ T1 T2 : ℝ, 4 ≤ T1 → T1 < T2 →
      Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ T1 →
      Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirGoodHeight χ T2 →
      ((T2 - T1) / (2 * Real.pi)) * Real.log T1 - C * ((T2 - T1) + Real.log ((q : ℝ) * T2) + 1) ≤
        (TernaryGoldbach.Explicit.rectInt (logDeriv (DirichletCharacter.completedLFunction χ))
          (-(1 / 4 : ℂ) + (T1 : ℂ) * I) ((5 / 4 : ℂ) + (T2 : ℂ) * I)).im / (2 * Real.pi) := by
  obtain ⟨CL, hCL, hLbd⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_of_re_ge χ (σ := 5 / 4) (by norm_num)
  let C : ℝ := CL + Real.log Real.pi + Real.log 2 + 20
  have hC_pos : 0 < C := by
    dsimp [C]
    have : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨C, hC_pos, fun T1 T2 hT1 h12 hg1 hg2 => ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hrect_im := rect_im_decomp_q_ge_2 hq hχ hT1 h12 hg1 hg2
  have hh1 := completedL_horiz_im_bound hq hχ hT1 hg1
  have hh2 := completedL_horiz_im_bound hq hχ (by linarith) hg2
  have hvert := completedL_vert_re_lower hq hχ hLbd hT1 h12
  have hlog_mono : Real.log ((q : ℝ) * T1) ≤ Real.log ((q : ℝ) * T2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hqterm : 0 ≤ (T2 - T1) * Real.log q := mul_nonneg (by linarith) hlogq_nn
  have hbot_ge := (abs_le.mp hh1).1
  have htop_le := (abs_le.mp hh2).2
  have hpi_log : 2 * Real.pi * (0.35 * Real.log ((q : ℝ) * T1) + 7) ≤
      2 * Real.pi * (0.35 * Real.log ((q : ℝ) * T2) + 7) := by
    nlinarith [Real.pi_pos, hlog_mono]
  have hrect_ge : (T2 - T1) * Real.log T1 -
      (2 * CL + Real.log Real.pi + Real.log 2 + 7) * (T2 - T1) -
      (4 * Real.pi * (0.35 * Real.log ((q : ℝ) * T2) + 7) + 12) ≤
      (TernaryGoldbach.Explicit.rectInt (logDeriv (DirichletCharacter.completedLFunction χ))
        (-(1 / 4 : ℂ) + (T1 : ℂ) * I) ((5 / 4 : ℂ) + (T2 : ℂ) * I)).im := by
    rw [hrect_im]; linarith
  have hdiv := div_le_div_of_nonneg_right hrect_ge (show 0 ≤ 2 * Real.pi by positivity)
  have hdiv_rew : ((T2 - T1) * Real.log T1 - (2 * CL + Real.log Real.pi + Real.log 2 + 7) * (T2 - T1) -
      (4 * Real.pi * (0.35 * Real.log ((q : ℝ) * T2) + 7) + 12)) / (2 * Real.pi) =
      ((T2 - T1) / (2 * Real.pi)) * Real.log T1 -
      (2 * CL + Real.log Real.pi + Real.log 2 + 7) * (T2 - T1) / (2 * Real.pi) -
      (4 * Real.pi * (0.35 * Real.log ((q : ℝ) * T2) + 7) + 12) / (2 * Real.pi) := by ring
  rw [hdiv_rew] at hdiv
  refine le_trans ?_ hdiv
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogqT_nn : 0 ≤ Real.log ((q : ℝ) * T2) := Real.log_nonneg (by nlinarith)
  have h1 : (2 * CL + Real.log Real.pi + Real.log 2 + 7) * (T2 - T1) / (2 * Real.pi) ≤
      C * (T2 - T1) := by
    rw [div_le_iff₀ h2pi_pos]
    have hcoeff : 2 * CL + Real.log Real.pi + Real.log 2 + 7 ≤ C * (2 * Real.pi) := by
      dsimp [C]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (by linarith : 0 ≤ T2 - T1)
    linarith
  have h2 : (4 * Real.pi * (0.35 * Real.log ((q : ℝ) * T2) + 7) + 12) / (2 * Real.pi) ≤
      C * (Real.log ((q : ℝ) * T2) + 1) := by
    rw [div_le_iff₀ h2pi_pos]
    have hC20 : 20 ≤ C := by dsimp [C]; linarith
    have h20 : 4 * Real.pi * (0.35 * Real.log ((q : ℝ) * T2) + 7) + 12 ≤
        20 * (Real.log ((q : ℝ) * T2) + 1) * (2 * Real.pi) := by nlinarith
    have hCmul : 20 * ((Real.log ((q : ℝ) * T2) + 1) * (2 * Real.pi)) ≤
        C * ((Real.log ((q : ℝ) * T2) + 1) * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right hC20 (by positivity)
    linarith
  linarith [show C * ((T2 - T1) + Real.log ((q : ℝ) * T2) + 1) =
    C * (T2 - T1) + C * (Real.log ((q : ℝ) * T2) + 1) by ring]

private lemma one_sided_zero_count_q_ge_2 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T →
      (T / (2 * Real.pi)) * Real.log T - C * T ≤
        (∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s : ℝ) := by
  have hχ1 : χ ≠ 1 := Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  obtain ⟨C0, hC0, hrect⟩ := one_sided_rect_im_lower hq hχ
  refine ⟨4 * C0 + C0 * Real.log q + 2, by
    have hq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    positivity, fun T hT => ?_⟩
  obtain ⟨T1, hT1_mem, hg1⟩ := exists_dirGoodHeight_in_Ioo hχ1 (a := T) (b := T + 1) (by linarith) (by linarith)
  obtain ⟨T2, hT2_mem, hg2⟩ := exists_dirGoodHeight_in_Ioo hχ1 (a := 2 * T - 1) (b := 2 * T) (by linarith) (by linarith)
  have h12 : T1 < T2 := by linarith [hT1_mem.2, hT2_mem.1]
  have hcnt := one_sided_rect_count_q_ge_2 hq hχ (by linarith [hT1_mem.1]) h12 hg1 hg2
  have hlow := hrect T1 T2 (by linarith [hT1_mem.1]) h12 hg1 hg2
  have hsub : (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ T2).filter
      (fun ρ => T1 < ρ.im) ⊆ ZFinset χ T := by
    intro ρ hρ
    rw [Finset.mem_filter,
      Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.mem_dirZeros_iff hχ1 (by linarith [hT2_mem.1])] at hρ
    rw [mem_ZFinset_iff, ZSet, Set.mem_ofPred_eq]
    have hle : ρ.im ≤ T2 := (abs_le.mp hρ.1.2.2.1).2
    exact ⟨hρ.1.2.2.2, hρ.1.1, hρ.1.2.1, by linarith [hT1_mem.1, hρ.2], by linarith [hT2_mem.2]⟩
  have hle_sum :
      ((∑ ρ ∈ (Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCountIdentity.dirZeros χ T2).filter
        (fun ρ => T1 < ρ.im), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
      (∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s : ℝ) := by
    have hnat := Finset.sum_le_sum_of_subset hsub (f := fun s => analyticOrderNatAt χ.LFunction s)
    exact_mod_cast hnat
  have hlog1 : Real.log T ≤ Real.log T1 := Real.log_le_log (by linarith) hT1_mem.1.le
  have hdiff_ge : T - 2 ≤ T2 - T1 := by linarith [hT1_mem.2, hT2_mem.1]
  have hdiff_le : T2 - T1 ≤ T := by linarith [hT1_mem.1, hT2_mem.2]
  have hlogT_le : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < T); linarith
  have hlogqT2 : Real.log ((q : ℝ) * T2) ≤ Real.log q + 2 * T := by
    rw [Real.log_mul (Nat.cast_pos.mpr (NeZero.pos q)).ne' (by linarith [hT2_mem.1])]
    have := Real.log_le_sub_one_of_pos (by linarith [hT2_mem.1] : 0 < T2)
    linarith [hT2_mem.2]
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hmain1 : (T / (2 * Real.pi)) * Real.log T - (2 / (2 * Real.pi)) * Real.log T ≤
      ((T2 - T1) / (2 * Real.pi)) * Real.log T1 := by
    have hstep1 : ((T - 2) / (2 * Real.pi)) * Real.log T ≤ ((T2 - T1) / (2 * Real.pi)) * Real.log T :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiff_ge (by positivity)) hlogT_nn
    have hstep2 : ((T2 - T1) / (2 * Real.pi)) * Real.log T ≤ ((T2 - T1) / (2 * Real.pi)) * Real.log T1 :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    linarith [show ((T - 2) / (2 * Real.pi)) * Real.log T =
      (T / (2 * Real.pi)) * Real.log T - (2 / (2 * Real.pi)) * Real.log T by ring]
  have h2pi : 2 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  have hlog_bd : (2 / (2 * Real.pi)) * Real.log T ≤ T := by
    calc (2 / (2 * Real.pi)) * Real.log T ≤ 1 * T := mul_le_mul h2pi hlogT_le hlogT_nn zero_le_one
      _ = T := one_mul T
  have hsum_le : (T2 - T1) + Real.log ((q : ℝ) * T2) + 1 ≤ (4 + Real.log q) * T := by
    have hq_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    nlinarith
  have herr : C0 * ((T2 - T1) + Real.log ((q : ℝ) * T2) + 1) ≤ (C0 * 4 + C0 * Real.log q) * T :=
    (mul_le_mul_of_nonneg_left hsum_le hC0.le).trans_eq (by ring)
  have hfinal : ((T2 - T1) / (2 * Real.pi)) * Real.log T1 -
      C0 * ((T2 - T1) + Real.log ((q : ℝ) * T2) + 1) ≤
      (∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s : ℝ) := by
    linarith [hlow, hcnt, hle_sum]
  nlinarith [hmain1, hlog_bd, herr, hfinal]

/-! ### 4. Unified exported one-sided zero count lower bound -/

/-- For any primitive Dirichlet character chi modulo q, N(T) = sum_{rho in Z(T)} m_rho
    satisfies N(T) >= (1 - o(1)) * (T / (2*pi)) * log T. -/
theorem one_sided_zero_count_lower {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 100 ≤ T →
      (T / (2 * Real.pi)) * Real.log T - C * T ≤
        (∑ s ∈ ZFinset χ T, analyticOrderNatAt χ.LFunction s : ℝ) := by
  by_cases hq : q = 1
  · subst hq
    exact one_sided_zero_count_q1
  · have hq2 : 2 ≤ q := by have := NeZero.pos q; omega
    exact one_sided_zero_count_q_ge_2 hq2 hχ

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.OneSidedZeroCount
