import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LFunctions

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace Zneg2Chen

noncomputable section

/-! ### Part 1: Analytic continuation of `gLFunction χ` to `Re(s) > 0` via `w / -w` pairing -/

/-- The unit `u ∈ gUnits` such that `z = u * primary z`. -/
private def invPrimaryUnit (z : ZInt) : ZInt :=
  ((primaryUnit_isUnit z).unit⁻¹ : ZIntˣ)

private lemma invPrimaryUnit_mem_gUnits (z : ZInt) : invPrimaryUnit z ∈ gUnits :=
  (mem_gUnits_iff _).2 (Units.isUnit _)

private lemma invPrimaryUnit_mul_primary (z : ZInt) :
    invPrimaryUnit z * primary z = z := by
  set u := (primaryUnit_isUnit z).unit
  have h : (u : ZInt) = primaryUnit z := (primaryUnit_isUnit z).unit_spec
  change ((u⁻¹ : ZIntˣ) : ZInt) * (primaryUnit z * z) = z
  rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma sum_eq_four_mul_primary_of_unit_invariant {M : Type*} [AddCommMonoid M]
    (S : Finset ZInt) (P : Finset ZInt) (f : ZInt → M)
    (_hS0 : ∀ z ∈ S, z ≠ 0)
    (hSP : ∀ z ∈ S, primary z ∈ P)
    (hP_prim : ∀ p ∈ P, IsPrimary p)
    (hPS : ∀ u ∈ gUnits, ∀ p ∈ P, u * p ∈ S)
    (hinv : ∀ u ∈ gUnits, ∀ p ∈ P, f (u * p) = f p) :
    ∑ z ∈ S, f z = 2 • ∑ p ∈ P, f p := by
  have hbij : ∑ z ∈ S, f z = ∑ q ∈ gUnits ×ˢ P, f (q.1 * q.2) := by
    refine Finset.sum_bij (fun z _ => (invPrimaryUnit z, primary z)) ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_product.2 ⟨invPrimaryUnit_mem_gUnits z, hSP z hz⟩
    · intro z1 _ z2 _ h
      have h1 : invPrimaryUnit z1 = invPrimaryUnit z2 := congrArg Prod.fst h
      have h2 : primary z1 = primary z2 := congrArg Prod.snd h
      calc z1 = invPrimaryUnit z1 * primary z1 := (invPrimaryUnit_mul_primary z1).symm
        _ = invPrimaryUnit z2 * primary z2 := by rw [h1, h2]
        _ = z2 := invPrimaryUnit_mul_primary z2
    · intro q hq
      rcases Finset.mem_product.1 hq with ⟨hu, hp⟩
      have hu' := (mem_gUnits_iff q.1).1 hu
      have hpp := hP_prim q.2 hp
      have hp0 := isPrimary_ne_zero hpp
      refine ⟨q.1 * q.2, hPS q.1 hu q.2 hp, ?_⟩
      have hpr : primary (q.1 * q.2) = q.2 := by
        rw [primary_mul_unit hu', primary_eq_self hpp]
      have hinvu : invPrimaryUnit (q.1 * q.2) = q.1 := by
        have hmul := invPrimaryUnit_mul_primary (q.1 * q.2)
        rw [hpr] at hmul
        exact mul_right_cancel₀ hp0 hmul
      exact Prod.ext hinvu hpr
    · intro z _
      rw [invPrimaryUnit_mul_primary z]
  rw [hbij, Finset.sum_product]
  have hcongr : ∑ u ∈ gUnits, ∑ p ∈ P, f (u * p) = ∑ _u ∈ gUnits, ∑ p ∈ P, f p :=
    Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun p hp => hinv u hu p hp
  rw [hcongr, Finset.sum_const, card_gUnits]

/-- Summability of `gnorm z ^ (-σ)` over all nonzero Gaussian integers for `σ > 1`. -/
lemma summable_gnorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun z : ZInt => if z = 0 then (0 : ℝ) else (gnorm z : ℝ) ^ (-σ)) := by
  have hL := (LSeriesSummable_gRepCount (s := (σ : ℂ)) (by simpa using hσ)).norm
  have hL_eq : ∀ n : ℕ, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖ =
      if n = 0 then 0 else (gRepCount n : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, ite_eq_right hn, norm_div, Complex.norm_natCast]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
  refine summable_of_sum_le (c := 2 * ∑' n : ℕ, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖)
    (fun z => by split_ifs <;> positivity) fun F => ?_
  let N : ℕ := F.sup gnorm
  have hsub : F.filter (· ≠ 0) ⊆ gBallPos N := by
    intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hzF, hz0⟩
    exact mem_gBallPos.2 ⟨hz0, Finset.le_sup (f := gnorm) hzF⟩
  have hF_eq : ∑ z ∈ F, (if z = 0 then (0 : ℝ) else (gnorm z : ℝ) ^ (-σ)) =
      ∑ z ∈ F.filter (· ≠ 0), (gnorm z : ℝ) ^ (-σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => by by_cases hz : z = 0 <;> simp [hz]
  rw [hF_eq]
  have hle1 : ∑ z ∈ F.filter (· ≠ 0), (gnorm z : ℝ) ^ (-σ) ≤
      ∑ z ∈ gBallPos N, (gnorm z : ℝ) ^ (-σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hball_eq : ∑ z ∈ gBallPos N, (gnorm z : ℝ) ^ (-σ) =
      2 * ∑ z ∈ gPrimaryBall N, (gnorm z : ℝ) ^ (-σ) := by
    have h4 := sum_eq_four_mul_primary_of_unit_invariant (gBallPos N) (gPrimaryBall N)
      (fun z => (gnorm z : ℝ) ^ (-σ))
      (fun z hz => (mem_gBallPos.1 hz).1)
      (fun z hz => mem_gPrimaryBall.2 ⟨isPrimary_primary (mem_gBallPos.1 hz).1,
        by rw [gnorm_primary]; exact (mem_gBallPos.1 hz).2⟩)
      (fun p hp => (mem_gPrimaryBall.1 hp).1)
      (fun u hu p hp => by
        have hu' := (mem_gUnits_iff u).1 hu
        have hpp := (mem_gPrimaryBall.1 hp).1
        refine mem_gBallPos.2 ⟨mul_ne_zero hu'.ne_zero (isPrimary_ne_zero hpp), ?_⟩
        rw [gnorm_mul, gnorm_unit hu', one_mul]; exact (mem_gPrimaryBall.1 hp).2)
      (fun u hu p _ => by rw [gnorm_mul, gnorm_unit ((mem_gUnits_iff u).1 hu), one_mul])
    simpa [nsmul_eq_mul] using h4
  have hprim_eq : ∑ z ∈ gPrimaryBall N, (gnorm z : ℝ) ^ (-σ) =
      ∑ n ∈ Finset.Icc 1 N, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖ := by
    rw [sum_gPrimaryBall_eq_sum_norm N (fun z => (gnorm z : ℝ) ^ (-σ))]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    rw [hL_eq n, ite_eq_right hn0]
    have hcongr : ∑ z ∈ gPrimaryNormSet n, (gnorm z : ℝ) ^ (-σ) =
        ∑ _z ∈ gPrimaryNormSet n, (n : ℝ) ^ (-σ) :=
      Finset.sum_congr rfl fun z hz => by rw [(mem_gPrimaryNormSet.1 hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, gRepCount]
  calc ∑ z ∈ F.filter (· ≠ 0), (gnorm z : ℝ) ^ (-σ)
      ≤ 2 * ∑ z ∈ gPrimaryBall N, (gnorm z : ℝ) ^ (-σ) := hball_eq ▸ hle1
    _ = 2 * ∑ n ∈ Finset.Icc 1 N, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖ := by
        rw [hprim_eq]
    _ ≤ 2 * ∑' n : ℕ, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖ :=
        mul_le_mul_of_nonneg_left (hL.sum_le_tsum _ fun _ _ => norm_nonneg _) (by norm_num)

/-- Second-order Taylor bound for `(1 + u)^(-s) - 1 + s * u` on `|u| ≤ 1 / 2`. -/
private lemma cpow_one_add_second_order (s : ℂ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    ‖((1 + u : ℝ) : ℂ) ^ (-s) - 1 + s * (u : ℂ)‖ ≤
      ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * u ^ 2 := by
  let g : ℝ → ℂ := fun t => ((1 + t : ℝ) : ℂ) ^ (-s) - 1 + s * (t : ℂ)
  let h : ℝ → ℂ := fun t => ((1 + t : ℝ) : ℂ) ^ (-s - 1)
  have h1p : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), 0 < 1 + t := by
    intro t ht; linarith only [ht.1]
  have hderiv_cpow : ∀ (a : ℂ) (t : ℝ), 0 < 1 + t →
      HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ) ^ a) (a * ((1 + t : ℝ) : ℂ) ^ (a - 1)) t := by
    intro a t ht
    have hinner : HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ)) 1 t := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.ofReal_comp
    have harg : ((1 + t : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht)
    have hne : ((1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hc : HasDerivAt (fun z : ℂ => z ^ a) (a * ((1 + t : ℝ) : ℂ) ^ (a - 1)) ((1 + t : ℝ) : ℂ) := by
      have hev : (fun z : ℂ => z ^ a) =ᶠ[𝓝 ((1 + t : ℝ) : ℂ)] fun z => Complex.exp (Complex.log z * a) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with z hz
        exact Complex.cpow_def_of_ne_zero hz a
      have hd_exp : HasDerivAt (fun z : ℂ => Complex.exp (Complex.log z * a))
          (Complex.exp (Complex.log ((1 + t : ℝ) : ℂ) * a) * (((1 + t : ℝ) : ℂ)⁻¹ * a)) ((1 + t : ℝ) : ℂ) :=
        ((Complex.hasDerivAt_log harg).mul_const a).cexp
      have hd_eq : Complex.exp (Complex.log ((1 + t : ℝ) : ℂ) * a) * (((1 + t : ℝ) : ℂ)⁻¹ * a) =
          a * ((1 + t : ℝ) : ℂ) ^ (a - 1) := by
        rw [← Complex.cpow_def_of_ne_zero hne a, sub_eq_add_neg,
          Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
        ring
      rw [hd_eq] at hd_exp
      exact hd_exp.congr_of_eventuallyEq hev
    have hpow := hc.comp t hinner
    simpa only [Function.comp_def, mul_one] using hpow
  have hh_deriv : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt h ((-s - 1) * ((1 + t : ℝ) : ℂ) ^ (-s - 2)) t := by
    intro t ht
    have hd := hderiv_cpow (-s - 1) t (h1p t ht)
    convert hd using 2
    congr 1; ring
  have hh_norm : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      ‖deriv h t‖ ≤ ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) := by
    intro t ht
    rw [(hh_deriv t ht).deriv, norm_mul,
      show -s - 1 = -(s + 1) by ring, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (h1p t ht)]
    have hre : (-s - 2).re = -s.re - 2 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hlo : (1 / 2 : ℝ) ≤ 1 + t := by linarith only [ht.1]
    have hhi : 1 + t ≤ 2 := by linarith only [ht.2]
    have hpos : 0 < 1 + t := by linarith only [hlo]
    by_cases hexp : 0 ≤ -s.re - 2
    · calc (1 + t) ^ (-s.re - 2)
          ≤ (2 : ℝ) ^ (-s.re - 2) := Real.rpow_le_rpow hpos.le hhi hexp
        _ ≤ (2 : ℝ) ^ (|s.re| + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [neg_le_abs s.re])
    · push Not at hexp
      calc (1 + t) ^ (-s.re - 2)
          ≤ (1 / 2 : ℝ) ^ (-s.re - 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hexp.le
        _ = (2 : ℝ) ^ (s.re + 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (|s.re| + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [le_abs_self s.re])
  have hseg : ∀ t : ℝ, |t| ≤ |u| → t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := fun t ht =>
    abs_le.1 (ht.trans hu)
  have hg_deriv : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      HasDerivAt g (s * (1 - h t)) t := by
    intro t ht
    have hd1 := hderiv_cpow (-s) t (h1p t ht)
    have hd2 : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s t := by
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      simpa using hid.const_mul s
    have hd := (hd1.sub_const (1 : ℂ)).add hd2
    convert hd using 1
    dsimp [h]; ring
  have hg_bound : ∀ t ∈ Set.Icc (-|u|) |u|,
      ‖deriv g t‖ ≤ ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * |u| := by
    intro t ht
    have ht_abs : |t| ≤ |u| := abs_le.2 ht
    have ht_mem : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := hseg t ht_abs
    rw [(hg_deriv t ht_mem).deriv, norm_mul]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by constructor <;> norm_num
    have hdiff_h : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2), DifferentiableAt ℝ h x :=
      fun x hx => (hh_deriv x hx).differentiableAt
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_h hh_norm
      (convex_Icc _ _) h0_mem ht_mem
    have hh0 : h 0 = 1 := by simp [h]
    rw [hh0, norm_sub_rev, sub_zero, Real.norm_eq_abs] at hmvt
    calc ‖s‖ * ‖1 - h t‖
        ≤ ‖s‖ * (‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * |t|) :=
          mul_le_mul_of_nonneg_left hmvt (norm_nonneg s)
      _ ≤ ‖s‖ * (‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * |u|) := by
          gcongr
      _ = ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * |u| := by ring
  have hu_mem : u ∈ Set.Icc (-|u|) |u| := ⟨neg_abs_le u, le_abs_self u⟩
  have h0_mem' : (0 : ℝ) ∈ Set.Icc (-|u|) |u| := ⟨by linarith only [abs_nonneg u], abs_nonneg u⟩
  have hdiff_g : ∀ x ∈ Set.Icc (-|u|) |u|, DifferentiableAt ℝ g x :=
    fun x hx => (hg_deriv x (hseg x (abs_le.2 hx))).differentiableAt
  have hmvt_g := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_g hg_bound
    (convex_Icc _ _) h0_mem' hu_mem
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt_g
  calc ‖g u‖ ≤ ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * |u| * |u| := hmvt_g
    _ = ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma gnorm_add_sub_real (r v : ZInt) :
    (gnorm (r + v) : ℝ) = (gnorm v : ℝ) +
      2 * ((r.re : ℝ) * (v.re : ℝ) + 2 * (r.im : ℝ) * (v.im : ℝ)) + (gnorm r : ℝ) ∧
    (gnorm (r - v) : ℝ) = (gnorm v : ℝ) -
      2 * ((r.re : ℝ) * (v.re : ℝ) + 2 * (r.im : ℝ) * (v.im : ℝ)) + (gnorm r : ℝ) := by
  have hr : (gnorm r : ℝ) = (r.re : ℝ) ^ 2 + 2 * (r.im : ℝ) ^ 2 := gnorm_eq_real r
  have hv : (gnorm v : ℝ) = (v.re : ℝ) ^ 2 + 2 * (v.im : ℝ) ^ 2 := gnorm_eq_real v
  constructor
  · rw [gnorm_eq_real, hr, hv]; simp only [Zsqrtd.re_add, Zsqrtd.im_add]; push_cast; ring
  · rw [gnorm_eq_real, hr, hv]; simp only [Zsqrtd.re_sub, Zsqrtd.im_sub]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Analytic continuation of `gLFunction χ` to `{s : ℂ | 0 < s.re}` for nonprincipal even `χ`. -/
lemma exists_gLFunction_analytic_pos_re {d : ZInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → F s = gLFunction χ s := by
  let _ : Fintype (GMod d) := fintypeGMod hd
  let rep : GMod d → ZInt := fun x => Function.surjInv (gModMk_surjective d) x
  have hrep_mk : ∀ x : GMod d, gModMk d (rep x) = x := fun x =>
    Function.surjInv_eq (gModMk_surjective d) x
  let M : ℕ := Finset.univ.sup (fun x : GMod d => gnorm (rep x)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hrep_le : ∀ x : GMod d, gnorm (rep x) ≤ M := fun x =>
    (Finset.le_sup (f := fun y : GMod d => gnorm (rep y)) (Finset.mem_univ x)).trans
      (Nat.le_succ _)
  let B0 : ℕ := 36 * M
  let termW : ZInt → ℂ → ℂ := fun w s =>
    if gnorm w ≤ B0 then 0 else
      (1 / 2 : ℂ) * ∑ x : GMod d, χ x *
        ((gnorm (rep x + d * w) : ℂ) ^ (-s) + (gnorm (rep x - d * w) : ℂ) ^ (-s) -
          2 * (gnorm (d * w) : ℂ) ^ (-s))
  let headSum : ℂ → ℂ := fun s =>
    ∑ w ∈ gBall B0, ∑ x : GMod d,
      if rep x + d * w = 0 then 0 else χ x * (gnorm (rep x + d * w) : ℂ) ^ (-s)
  let F : ℂ → ℂ := fun s => (1 / 2 : ℂ) * (headSum s + ∑' w : ZInt, termW w s)
  -- Norm positivity for large w
  have hlarge_pos : ∀ (w : ZInt), ¬ gnorm w ≤ B0 → ∀ x : GMod d,
      0 < gnorm (d * w) ∧ 0 < gnorm (rep x + d * w) ∧ 0 < gnorm (rep x - d * w) := by
    intro w hw x
    have hw_gt : 36 * M < gnorm w := by omega
    have hd1 : 1 ≤ gnorm d := (gnorm_pos_iff d).2 hd
    have hA : 36 * M < gnorm (d * w) := by
      rw [gnorm_mul]
      exact lt_of_lt_of_le hw_gt (Nat.le_mul_of_pos_left _ hd1)
    have hr : gnorm (rep x) ≤ M := hrep_le x
    have hA_real : (36 : ℝ) * (M : ℝ) < (gnorm (d * w) : ℝ) := by exact_mod_cast hA
    have hC_real : (gnorm (rep x) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr
    have hB_cs : (2 * (((rep x).re : ℝ) * ((d * w).re : ℝ) + 2 * ((rep x).im : ℝ) * ((d * w).im : ℝ))) ^ 2 ≤
        4 * (gnorm (rep x) : ℝ) * (gnorm (d * w) : ℝ) := by
      rw [gnorm_eq_real (rep x), gnorm_eq_real (d * w)]
      nlinarith only [sq_nonneg (((rep x).re : ℝ) * ((d * w).im : ℝ) - ((rep x).im : ℝ) * ((d * w).re : ℝ))]
    have hA_pos : (0 : ℝ) < gnorm (d * w) := by
      have hM_nn : (0 : ℝ) < M := by exact_mod_cast hM_pos
      linarith only [hA_real, hM_nn]
    have hB_abs : |2 * (((rep x).re : ℝ) * ((d * w).re : ℝ) + 2 * ((rep x).im : ℝ) * ((d * w).im : ℝ))| ≤
        (gnorm (d * w) : ℝ) / 3 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow]
      nlinarith only [hB_cs, hA_real, hC_real, hA_pos]
    obtain ⟨hplus, hminus⟩ := gnorm_add_sub_real (rep x) (d * w)
    have hB_le := abs_le.1 hB_abs
    have hC_nn : (0 : ℝ) ≤ gnorm (rep x) := Nat.cast_nonneg _
    refine ⟨by omega, ?_, ?_⟩
    · exact_mod_cast (show (0 : ℝ) < gnorm (rep x + d * w) by linarith only [hplus, hB_le.1, hA_pos, hC_nn])
    · exact_mod_cast (show (0 : ℝ) < gnorm (rep x - d * w) by linarith only [hminus, hB_le.2, hA_pos, hC_nn])
  -- Uniform norm bound on termW w s for Re(s) > 0
  have htermW_bound : ∀ (w : ZInt) (s : ℂ), 0 < s.re →
      ‖termW w s‖ ≤
        (Fintype.card (GMod d) : ℝ) *
          (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) *
          (if w = 0 then (0 : ℝ) else (gnorm w : ℝ) ^ (-s.re - 1)) := by
    intro w s hs
    by_cases hw : gnorm w ≤ B0
    · simp only [termW, ite_eq_left hw, norm_zero]
      have hnn : 0 ≤ (if w = 0 then (0 : ℝ) else (gnorm w : ℝ) ^ (-s.re - 1)) := by
        split_ifs <;> positivity
      positivity
    · have hw0 : w ≠ 0 := by intro h; subst h; simp [gnorm_zero] at hw
      simp only [termW, ite_eq_right hw, ite_eq_right hw0]
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hd1 : (1 : ℝ) ≤ gnorm d := by exact_mod_cast (gnorm_pos_iff d).2 hd
      have hw_gt : (36 : ℝ) * (M : ℝ) < (gnorm w : ℝ) := by exact_mod_cast (show 36 * M < gnorm w by omega)
      have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
      have hw_pos : (0 : ℝ) < gnorm w := by linarith only [hw_gt, hM_rpos]
      have hA_eq : (gnorm (d * w) : ℝ) = (gnorm d : ℝ) * (gnorm w : ℝ) := by exact_mod_cast gnorm_mul d w
      have hA_pos : (0 : ℝ) < gnorm (d * w) := by nlinarith only [hA_eq, hd1, hw_pos]
      have hA_gt : (36 : ℝ) * (M : ℝ) < (gnorm (d * w) : ℝ) := by nlinarith only [hA_eq, hd1, hw_gt, hM_rpos]
      have hinner : ∀ x : GMod d,
          ‖χ x * ((gnorm (rep x + d * w) : ℂ) ^ (-s) + (gnorm (rep x - d * w) : ℂ) ^ (-s) -
            2 * (gnorm (d * w) : ℂ) ^ (-s))‖ ≤
          (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) *
            (gnorm w : ℝ) ^ (-s.re - 1) := by
        intro x
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_gChar_le_one hd χ x)).trans ?_
        set v : ZInt := d * w
        let A : ℝ := gnorm v
        let B : ℝ := 2 * (((rep x).re : ℝ) * (v.re : ℝ) + 2 * ((rep x).im : ℝ) * (v.im : ℝ))
        let C : ℝ := gnorm (rep x)
        have hC_nn : 0 ≤ C := Nat.cast_nonneg _
        have hC_le : C ≤ (M : ℝ) := by dsimp [C]; exact_mod_cast hrep_le x
        have hB_sq : B ^ 2 ≤ 4 * C * A := by
          have h1 : C = ((rep x).re : ℝ) ^ 2 + 2 * ((rep x).im : ℝ) ^ 2 := gnorm_eq_real (rep x)
          have h2 : A = (v.re : ℝ) ^ 2 + 2 * (v.im : ℝ) ^ 2 := gnorm_eq_real v
          rw [h1, h2]
          dsimp only [B]
          nlinarith only [sq_nonneg (((rep x).re : ℝ) * (v.im : ℝ) - ((rep x).im : ℝ) * (v.re : ℝ))]
        have hB_abs : |B| ≤ A / 3 := by
          rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow]
          nlinarith only [hB_sq, hA_gt, hC_le, hA_pos]
        let u1 : ℝ := (B + C) / A
        let u2 : ℝ := (-B + C) / A
        have hu1_abs : |u1| ≤ 1 / 2 := by
          dsimp [u1]
          rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
          have htri := abs_add_le B C
          rw [abs_of_nonneg hC_nn] at htri
          linarith only [htri, hB_abs, hC_le, hA_gt, hM_rpos]
        have hu2_abs : |u2| ≤ 1 / 2 := by
          dsimp [u2]
          rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
          have htri := abs_add_le (-B) C
          rw [abs_neg, abs_of_nonneg hC_nn] at htri
          linarith only [htri, hB_abs, hC_le, hA_gt, hM_rpos]
        obtain ⟨hplus0, hminus0⟩ := gnorm_add_sub_real (rep x) v
        have hplus : (gnorm (rep x + v) : ℝ) = A * (1 + u1) := by
          have hne : A ≠ 0 := hA_pos.ne'
          have h1 : (gnorm (rep x + v) : ℝ) = A + B + C := hplus0
          rw [h1]; dsimp only [u1]; field_simp [hne]; ring
        have hminus : (gnorm (rep x - v) : ℝ) = A * (1 + u2) := by
          have hne : A ≠ 0 := hA_pos.ne'
          have h1 : (gnorm (rep x - v) : ℝ) = A - B + C := hminus0
          rw [h1]; dsimp only [u2]; field_simp [hne]; ring
        have h1u1_pos : 0 < 1 + u1 := by linarith only [(abs_le.1 hu1_abs).1]
        have h1u2_pos : 0 < 1 + u2 := by linarith only [(abs_le.1 hu2_abs).1]
        have hfact : (gnorm (rep x + v) : ℂ) ^ (-s) + (gnorm (rep x - v) : ℂ) ^ (-s) -
            2 * (gnorm v : ℂ) ^ (-s) =
            (A : ℂ) ^ (-s) * (((1 + u1 : ℝ) : ℂ) ^ (-s) + ((1 + u2 : ℝ) : ℂ) ^ (-s) - 2) := by
          have hc1 : (gnorm (rep x + v) : ℂ) ^ (-s) =
              (A : ℂ) ^ (-s) * ((1 + u1 : ℝ) : ℂ) ^ (-s) := by
            rw [← Complex.ofReal_natCast, hplus, Complex.ofReal_mul,
              Complex.mul_cpow_ofReal_nonneg hA_pos.le h1u1_pos.le]
          have hc2 : (gnorm (rep x - v) : ℂ) ^ (-s) =
              (A : ℂ) ^ (-s) * ((1 + u2 : ℝ) : ℂ) ^ (-s) := by
            rw [← Complex.ofReal_natCast, hminus, Complex.ofReal_mul,
              Complex.mul_cpow_ofReal_nonneg hA_pos.le h1u2_pos.le]
          rw [hc1, hc2, show (gnorm v : ℂ) = (A : ℂ) by rfl]
          ring
        rw [hfact, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hA_pos, Complex.neg_re]
        have hdiff_id : ((1 + u1 : ℝ) : ℂ) ^ (-s) + ((1 + u2 : ℝ) : ℂ) ^ (-s) - 2 =
            -s * ((u1 + u2 : ℝ) : ℂ) +
              (((1 + u1 : ℝ) : ℂ) ^ (-s) - 1 + s * (u1 : ℂ)) +
              (((1 + u2 : ℝ) : ℂ) ^ (-s) - 1 + s * (u2 : ℂ)) := by push_cast; ring
        have hu_sum : u1 + u2 = 2 * C / A := by dsimp [u1, u2]; ring
        have hu_sq : u1 ^ 2 + u2 ^ 2 ≤ 10 * M / A := by
          have h1 : u1 ^ 2 + u2 ^ 2 = (2 * B ^ 2 + 2 * C ^ 2) / A ^ 2 := by dsimp [u1, u2]; ring
          rw [h1, div_le_div_iff₀ (pow_pos hA_pos 2) hA_pos]
          have hC_sq : C ^ 2 ≤ M * A := by nlinarith only [hC_nn, hC_le, hA_gt, hM_rpos]
          nlinarith only [hB_sq, hC_sq, hC_le, hA_pos]
        have hdiff_bound : ‖((1 + u1 : ℝ) : ℂ) ^ (-s) + ((1 + u2 : ℝ) : ℂ) ^ (-s) - 2‖ ≤
            (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M / A) := by
          rw [hdiff_id]
          have ht1 := cpow_one_add_second_order s hu1_abs
          have ht2 := cpow_one_add_second_order s hu2_abs
          have ht0 : ‖-s * ((u1 + u2 : ℝ) : ℂ)‖ ≤ 2 * ‖s‖ * (M / A) := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hu_sum,
              abs_of_nonneg (by positivity)]
            have : 2 * C / A ≤ 2 * M / A := div_le_div_of_nonneg_right (by linarith only [hC_le]) hA_pos.le
            calc ‖s‖ * (2 * C / A) ≤ ‖s‖ * (2 * M / A) := mul_le_mul_of_nonneg_left this (norm_nonneg s)
              _ = 2 * ‖s‖ * (M / A) := by ring
          have htri := (norm_add_le
            (-s * ((u1 + u2 : ℝ) : ℂ) + (((1 + u1 : ℝ) : ℂ) ^ (-s) - 1 + s * (u1 : ℂ)))
            (((1 + u2 : ℝ) : ℂ) ^ (-s) - 1 + s * (u2 : ℂ))).trans
            (add_le_add (norm_add_le (-s * ((u1 + u2 : ℝ) : ℂ))
              (((1 + u1 : ℝ) : ℂ) ^ (-s) - 1 + s * (u1 : ℂ))) le_rfl)
          have hK_nn : 0 ≤ ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) := by positivity
          have hsum_sq : ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * u1 ^ 2 +
              ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * u2 ^ 2 ≤
              10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * (M / A) := by
            calc ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * u1 ^ 2 +
                  ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * u2 ^ 2
                = (‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (u1 ^ 2 + u2 ^ 2) := by ring
              _ ≤ (‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (10 * M / A) :=
                  mul_le_mul_of_nonneg_left hu_sq hK_nn
              _ = 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) * (M / A) := by ring
          linarith only [htri, ht0, ht1, ht2, hsum_sq]
        have hAw : (gnorm w : ℝ) ≤ A := by dsimp [A]; nlinarith only [hA_eq, hd1, hw_pos]
        have hA_rpow : A ^ (-s.re - 1) ≤ (gnorm w : ℝ) ^ (-s.re - 1) :=
          Real.rpow_le_rpow_of_nonpos hw_pos hAw (by linarith only [hs])
        calc A ^ (-s.re) * ‖((1 + u1 : ℝ) : ℂ) ^ (-s) + ((1 + u2 : ℝ) : ℂ) ^ (-s) - 2‖
            ≤ A ^ (-s.re) * ((2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M / A)) :=
              mul_le_mul_of_nonneg_left hdiff_bound (Real.rpow_nonneg hA_pos.le _)
          _ = (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * M * (A ^ (-s.re) * A ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]; ring
          _ = (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * M * A ^ (-s.re - 1) := by
              rw [← Real.rpow_add hA_pos]; congr 2
          _ ≤ (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * M * (gnorm w : ℝ) ^ (-s.re - 1) := by
              gcongr
      calc (1 / 2 : ℝ) * ‖∑ x : GMod d, χ x *
              ((gnorm (rep x + d * w) : ℂ) ^ (-s) + (gnorm (rep x - d * w) : ℂ) ^ (-s) -
                2 * (gnorm (d * w) : ℂ) ^ (-s))‖
          ≤ (1 / 2 : ℝ) * ∑ x : GMod d, ‖χ x *
              ((gnorm (rep x + d * w) : ℂ) ^ (-s) + (gnorm (rep x - d * w) : ℂ) ^ (-s) -
                2 * (gnorm (d * w) : ℂ) ^ (-s))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ∑ _x : GMod d,
              ((2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) *
                (gnorm w : ℝ) ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hinner x) (by norm_num)
        _ = (1 / 2 : ℝ) * ((Fintype.card (GMod d) : ℝ) *
              ((2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) *
                (gnorm w : ℝ) ^ (-s.re - 1))) := by simp
        _ ≤ (Fintype.card (GMod d) : ℝ) *
              (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) *
              (gnorm w : ℝ) ^ (-s.re - 1) := by
            have hnn : 0 ≤ (Fintype.card (GMod d) : ℝ) *
                (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) *
                (gnorm w : ℝ) ^ (-s.re - 1) := by positivity
            linarith only [hnn]
  -- Step 1: Differentiability of F on {s : ℂ | 0 < s.re}
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} := by
    have hhead_diff : Differentiable ℂ headSum := by
      dsimp only [headSum]
      refine Differentiable.fun_sum fun w _ => Differentiable.fun_sum fun x _ => ?_
      by_cases h0 : rep x + d * w = 0
      · simp [h0]
      · simp only [ite_eq_right h0]
        have hpos : (gnorm (rep x + d * w) : ℂ) ≠ 0 := by
          exact_mod_cast ((gnorm_pos_iff _).2 h0).ne'
        exact (differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl hpos))
    have htail_diff : DifferentiableOn ℂ (fun s => ∑' w : ZInt, termW w s) {s : ℂ | 0 < s.re} := by
      intro s0 hs0
      change 0 < s0.re at hs0
      let ρ : ℝ := s0.re / 2
      have hρ : 0 < ρ := by dsimp only [ρ]; linarith only [hs0]
      let U : Set ℂ := Metric.ball s0 ρ
      have hU_open : IsOpen U := Metric.isOpen_ball
      have hs0_U : s0 ∈ U := Metric.mem_ball_self hρ
      let R0 : ℝ := ‖s0‖ + ρ + 1
      let C0 : ℝ := (Fintype.card (GMod d) : ℝ) *
        (2 * R0 + 10 * R0 * (R0 + 1) * (2 : ℝ) ^ (R0 + 2)) * (M : ℝ)
      let u : ZInt → ℝ := fun w =>
        C0 * (if w = 0 then (0 : ℝ) else (gnorm w : ℝ) ^ (-(ρ + 1)))
      have hu_summ : Summable u := (summable_gnorm_rpow (by linarith only [hρ])).mul_left C0
      have hterm_diff : ∀ w : ZInt, DifferentiableOn ℂ (termW w) U := by
        intro w
        by_cases hw : gnorm w ≤ B0
        · simp only [termW, ite_eq_left hw]; exact differentiableOn_const 0
        · simp only [termW, ite_eq_right hw]
          refine (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun x _ => ?_)
          obtain ⟨hA, hP, hM'⟩ := hlarge_pos w hw x
          have h1 : (gnorm (rep x + d * w) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
          have h2 : (gnorm (rep x - d * w) : ℂ) ≠ 0 := by exact_mod_cast hM'.ne'
          have h3 : (gnorm (d * w) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
          exact (differentiableOn_const _).mul
            (((differentiable_neg.const_cpow (Or.inl h1)).add
              (differentiable_neg.const_cpow (Or.inl h2))).sub
              ((differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl h3)))).differentiableOn
      have hterm_le : ∀ (w : ZInt) (s : ℂ), s ∈ U → ‖termW w s‖ ≤ u w := by
        intro w s hs
        have hdist : ‖s - s0‖ < ρ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hs
        have hsre_ge : ρ ≤ s.re := by
          have h := Complex.re_le_norm (s0 - s)
          rw [Complex.sub_re, norm_sub_rev] at h
          dsimp only [ρ] at hdist ⊢; linarith only [h, hdist]
        have hsn : ‖s‖ ≤ R0 := by
          have h := norm_add_le (s - s0) s0
          rw [sub_add_cancel] at h
          dsimp only [R0]; linarith only [h, hdist]
        have hs1n : ‖s + 1‖ ≤ R0 + 1 := by
          have h := norm_add_le s 1
          rw [norm_one] at h; linarith only [h, hsn]
        have habs_re : |s.re| ≤ R0 := (Complex.abs_re_le_norm s).trans hsn
        have hb := htermW_bound w s (lt_of_lt_of_le hρ hsre_ge)
        refine hb.trans ?_
        dsimp only [u, C0]
        by_cases hw0 : w = 0
        · simp [hw0]
        · simp only [ite_eq_right hw0]
          have hgn1 : (1 : ℝ) ≤ gnorm w := by exact_mod_cast (gnorm_pos_iff w).2 hw0
          have hpow : (gnorm w : ℝ) ^ (-s.re - 1) ≤ (gnorm w : ℝ) ^ (-(ρ + 1)) :=
            Real.rpow_le_rpow_of_exponent_le hgn1 (by linarith only [hsre_ge])
          have h2pow : (2 : ℝ) ^ (|s.re| + 2) ≤ (2 : ℝ) ^ (R0 + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [habs_re])
          have hK_le : 2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) ≤
              2 * R0 + 10 * R0 * (R0 + 1) * (2 : ℝ) ^ (R0 + 2) := by
            have hR0_nn : 0 ≤ R0 := by dsimp only [R0]; positivity
            have hmul1 : ‖s‖ * ‖s + 1‖ ≤ R0 * (R0 + 1) :=
              mul_le_mul hsn hs1n (norm_nonneg _) hR0_nn
            have hmul2 : 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2) ≤
                10 * R0 * (R0 + 1) * (2 : ℝ) ^ (R0 + 2) := by
              calc 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)
                  = 10 * (‖s‖ * ‖s + 1‖) * (2 : ℝ) ^ (|s.re| + 2) := by ring
                _ ≤ 10 * (R0 * (R0 + 1)) * (2 : ℝ) ^ (R0 + 2) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hmul1 (by norm_num)) h2pow (by positivity) (by positivity)
                _ = 10 * R0 * (R0 + 1) * (2 : ℝ) ^ (R0 + 2) := by ring
            linarith only [hsn, hmul2]
          have hC_le : (Fintype.card (GMod d) : ℝ) *
                (2 * ‖s‖ + 10 * ‖s‖ * ‖s + 1‖ * (2 : ℝ) ^ (|s.re| + 2)) * (M : ℝ) ≤
              (Fintype.card (GMod d) : ℝ) *
                (2 * R0 + 10 * R0 * (R0 + 1) * (2 : ℝ) ^ (R0 + 2)) * (M : ℝ) := by
            gcongr
          exact mul_le_mul hC_le hpow (by positivity) (by positivity)
      have hdiffU := differentiableOn_tsum_of_summable_norm hu_summ hterm_diff hU_open hterm_le
      exact (hdiffU.differentiableAt (hU_open.mem_nhds hs0_U)).differentiableWithinAt
    dsimp only [F]
    have hsum_diff : DifferentiableOn ℂ (fun s => headSum s + ∑' w : ZInt, termW w s)
        {s : ℂ | 0 < s.re} := hhead_diff.differentiableOn.add htail_diff
    exact (differentiableOn_const (1 / 2 : ℂ)).mul hsum_diff
  -- Step 2: Agreement of F and gLFunction χ on Re(s) > 1
  have hF_eq_gt1 : ∀ s : ℂ, 1 < s.re → F s = gLFunction χ s := by
    intro s hs
    rw [gLFunction_eq_LSeries hd hs]
    let g : ZInt → ℂ := fun z =>
      if z = 0 then 0 else gCharEval χ z * (gnorm z : ℂ) ^ (-s)
    have hg_summ : Summable g := by
      refine (summable_gnorm_rpow hs).of_norm_bounded fun z => ?_
      dsimp [g]
      by_cases hz : z = 0
      · simp [hz]
      · simp only [ite_eq_right hz, norm_mul]
        have hpos : (0 : ℝ) < gnorm z := by exact_mod_cast (gnorm_pos_iff z).2 hz
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hpos.le _) (norm_gCharEval_le_one hd χ z)
    -- Step 2a: ∑' z, g z = 2 * LSeries (gDirCoeff χ) s
    have h4L : ∑' z : ZInt, g z = 2 * LSeries (gDirCoeff χ) s := by
      have hsig : Summable (fun p : Σ n : ℕ, {z : ZInt // gnorm z = n} => g p.2.1) :=
        (Equiv.sigmaFiberEquiv gnorm).summable_iff.2 hg_summ
      rw [← (Equiv.sigmaFiberEquiv gnorm).tsum_eq g]
      change ∑' p : Σ n : ℕ, {z : ZInt // gnorm z = n}, g p.2.1 = _
      rw [hsig.tsum_sigma' (fun _ => hsig.comp_injective sigma_mk_injective), LSeries, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · subst hn
        simp only [LSeries.term_zero, mul_zero]
        have hzero_fn : ∀ z : {z : ZInt // gnorm z = 0}, g z.1 = 0 := by
          intro ⟨z, hz⟩
          have : z = 0 := by
            by_contra h
            have := (gnorm_pos_iff z).2 h
            omega
          simp [g, this]
        simp_rw [hzero_fn]
        exact tsum_zero
      · rw [LSeries.term_of_ne_zero hn]
        let S : Finset ZInt := (gBall n).filter (fun z => gnorm z = n)
        have htsum_eq : ∑' z : {z : ZInt // gnorm z = n}, g z.1 = ∑ z ∈ S, g z := by
          have hmem : ∀ z : ZInt, z ∈ S ↔ gnorm z = n := fun z => by
            simp only [S, Finset.mem_filter, mem_gBall]
            exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩
          change ∑' z : ↑{z : ZInt | gnorm z = n}, g z.1 = ∑ z ∈ S, g z
          rw [tsum_subtype (s := {z : ZInt | gnorm z = n}) g]
          have hset : ({z : ZInt | gnorm z = n} : Set ZInt) = (S : Set ZInt) := by
            ext z; exact (hmem z).symm
          rw [hset, tsum_eq_sum (s := S) (fun z hz => Set.indicator_of_notMem hz g)]
          exact Finset.sum_congr rfl fun z hz => Set.indicator_of_mem hz g
        rw [htsum_eq]
        have h4 := sum_eq_four_mul_primary_of_unit_invariant S (gPrimaryNormSet n) g
          (fun z hz => fun h0 => hn ((Finset.mem_filter.1 hz).2 ▸ by simp [h0, gnorm_zero]))
          (fun z hz => by
            have hzn : gnorm z = n := (Finset.mem_filter.1 hz).2
            have hz0 : z ≠ 0 := fun h0 => hn (hzn ▸ by simp [h0, gnorm_zero])
            exact mem_gPrimaryNormSet.2 ⟨isPrimary_primary hz0, by rw [gnorm_primary, hzn]⟩)
          (fun p hp => (mem_gPrimaryNormSet.1 hp).1)
          (fun u hu p hp => by
            have hu' := (mem_gUnits_iff u).1 hu
            have hgn : gnorm (u * p) = n := by
              rw [gnorm_mul, gnorm_unit hu', one_mul, (mem_gPrimaryNormSet.1 hp).2]
            exact Finset.mem_filter.2 ⟨mem_gBall.2 hgn.le, hgn⟩)
          (fun u hu p hp => by
            have hu' := (mem_gUnits_iff u).1 hu
            have hpp := (mem_gPrimaryNormSet.1 hp).1
            have hp0 := isPrimary_ne_zero hpp
            have hup0 : u * p ≠ 0 := mul_ne_zero hu'.ne_zero hp0
            simp only [g, ite_eq_right hup0, ite_eq_right hp0, gnorm_mul, gnorm_unit hu', one_mul,
              gCharEval_mul, isEvenChar_unit he hu', one_mul])
        rw [h4, nsmul_eq_mul]
        congr 1
        unfold gDirCoeff
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzp := (mem_gPrimaryNormSet.1 hz).1
        have hzn := (mem_gPrimaryNormSet.1 hz).2
        simp only [g, ite_eq_right (isPrimary_ne_zero hzp), hzn, Complex.cpow_neg, div_eq_mul_inv]
    -- Step 2b: Partition ZInt into GMod d × ZInt
    let e : GMod d × ZInt ≃ ZInt :=
      { toFun := fun p => rep p.1 + d * p.2
        invFun := fun z => (gModMk d z, (z - rep (gModMk d z)) / d)
        left_inv := fun ⟨x, w⟩ => by
          dsimp only
          have hmk : gModMk d (rep x + d * w) = x := by
            rw [map_add, hrep_mk, map_mul, gModMk_eq_zero_iff.2 dvd_rfl, zero_mul, add_zero]
          refine Prod.ext hmk ?_
          dsimp only
          rw [hmk, add_sub_cancel_left]
          exact mul_left_cancel₀ hd (EuclideanDomain.mul_div_cancel' hd (dvd_mul_right d w))
        right_inv := fun z => by
          dsimp only
          have hdvd : d ∣ z - rep (gModMk d z) := by
            rw [← gModMk_eq_zero_iff, map_sub, hrep_mk, sub_self]
          rw [EuclideanDomain.mul_div_cancel' hd hdvd, add_sub_cancel] }
    have hge_summ : Summable (fun p : GMod d × ZInt => g (e p)) :=
      (e.summable_iff).2 hg_summ
    have hge_swap : Summable (fun p : ZInt × GMod d => g (e (p.2, p.1))) :=
      (Equiv.prodComm (GMod d) ZInt).summable_iff.1 hge_summ
    have h4_eq : ∑' z : ZInt, g z =
        ∑' w : ZInt, ∑ x : GMod d, g (rep x + d * w) := by
      rw [← e.tsum_eq g]
      have hswap : ∑' c : GMod d × ZInt, g (e c) =
          ∑' b : ZInt × GMod d, g (e (b.2, b.1)) :=
        (Equiv.prodComm (GMod d) ZInt).tsum_eq (fun b => g (e (b.2, b.1)))
      rw [hswap, hge_swap.tsum_prod]
      refine tsum_congr fun w => by rw [tsum_fintype]; rfl
    let rawW : ZInt → ℂ := fun w => ∑ x : GMod d, g (rep x + d * w)
    have hraw_summ : Summable rawW := by
      show Summable (fun w : ZInt => ∑ x ∈ (Finset.univ : Finset (GMod d)), g (rep x + d * w))
      refine summable_sum fun x _ => ?_
      exact hg_summ.comp_injective (fun w1 w2 h => mul_left_cancel₀ hd (add_left_cancel h))
    have hraw_split : ∑' w : ZInt, rawW w =
        headSum s + ∑' w : ZInt, (if gnorm w ≤ B0 then 0 else rawW w) := by
      have hfin_eq : ∑ w ∈ gBall B0, rawW w = headSum s := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        dsimp [g]
        split_ifs with h0
        · rfl
        · congr 1
          unfold gCharEval
          rw [map_add, hrep_mk, map_mul, gModMk_eq_zero_iff.2 dvd_rfl, zero_mul, add_zero]
      rw [← hfin_eq, ← hraw_summ.sum_add_tsum_compl (s := gBall B0)]
      congr 1
      rw [tsum_subtype (s := ((gBall B0 : Set ZInt)ᶜ)) rawW]
      refine tsum_congr fun w => ?_
      by_cases hw : gnorm w ≤ B0
      · have hmem : w ∈ (gBall B0 : Set ZInt) := mem_gBall.2 hw
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), hw]
      · have hmem : w ∉ (gBall B0 : Set ZInt) := fun h => hw (mem_gBall.1 h)
        simp [Set.indicator_of_mem (Set.mem_compl hmem), hw]
    have htail_eq : ∑' w : ZInt, (if gnorm w ≤ B0 then 0 else rawW w) =
        ∑' w : ZInt, termW w s := by
      let tail1 : ZInt → ℂ := fun w => if gnorm w ≤ B0 then 0 else rawW w
      let tail2 : ZInt → ℂ := fun w => if gnorm w ≤ B0 then 0 else rawW (-w)
      have ht1_summ : Summable tail1 := by
        refine hraw_summ.norm.of_norm_bounded fun w => ?_
        dsimp [tail1]; split_ifs <;> simp
      have ht2_summ : Summable tail2 := by
        have := (Equiv.neg ZInt).summable_iff.2 ht1_summ
        exact this.congr fun w => by simp [tail1, tail2, gnorm_neg]
      have ht2_eq : ∑' w : ZInt, tail2 w = ∑' w : ZInt, tail1 w := by
        have := (Equiv.neg ZInt).tsum_eq tail1
        rw [← this]
        refine tsum_congr fun w => by simp [tail1, tail2, gnorm_neg]
      have havg : ∑' w : ZInt, tail1 w =
          ∑' w : ZInt, (1 / 2 : ℂ) * (tail1 w + tail2 w) := by
        rw [tsum_mul_left, ht1_summ.tsum_add ht2_summ, ht2_eq]
        ring
      rw [havg]
      refine tsum_congr fun w => ?_
      by_cases hw : gnorm w ≤ B0
      · simp [tail1, tail2, termW, hw]
      · simp only [tail1, tail2, termW, ite_eq_right hw]
        congr 1
        have hsum_zero : ∑ x : GMod d, χ x = 0 := sum_gChar_apply_eq_zero_of_ne_one hd hχ
        have hsub_zero : ∑ x : GMod d, χ x * (2 * (gnorm (d * w) : ℂ) ^ (-s)) = 0 := by
          rw [← Finset.sum_mul, hsum_zero, zero_mul]
        have hraw_p : rawW w = ∑ x : GMod d, χ x * (gnorm (rep x + d * w) : ℂ) ^ (-s) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : rep x + d * w ≠ 0 := (gnorm_pos_iff _).1 (hlarge_pos w hw x).2.1
          simp only [g, ite_eq_right hne]
          congr 1
          unfold gCharEval
          rw [map_add, hrep_mk, map_mul, gModMk_eq_zero_iff.2 dvd_rfl, zero_mul, add_zero]
        have hraw_m : rawW (-w) = ∑ x : GMod d, χ x * (gnorm (rep x - d * w) : ℂ) ^ (-s) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : rep x - d * w ≠ 0 := (gnorm_pos_iff _).1 (hlarge_pos w hw x).2.2
          have heq' : rep x + d * (-w) = rep x - d * w := by ring
          rw [heq']
          simp only [g, ite_eq_right hne]
          congr 1
          unfold gCharEval
          rw [map_sub, hrep_mk, map_mul, gModMk_eq_zero_iff.2 dvd_rfl, zero_mul, sub_zero]
        rw [hraw_p, hraw_m, ← sub_zero (∑ x : GMod d, _ + _), ← hsub_zero,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
    dsimp [F]
    rw [← htail_eq, ← hraw_split, ← h4_eq, h4L]
    ring
  -- Step 3: Identity theorem on {s | 1/2 < s.re}
  refine ⟨F, hF_diff, fun s hs => ?_⟩
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hF_an : AnalyticOnNhd ℂ F U :=
    (hF_diff.mono fun z hz => by change 1 / 2 < z.re at hz; show 0 < z.re; linarith only [hz]).analyticOnNhd hU_open
  have hL_an : AnalyticOnNhd ℂ (gLFunction χ) U :=
    (show DifferentiableOn ℂ (gLFunction χ) U from
      fun z hz => (gLFunction_differentiableAt hd he hχ hz).differentiableWithinAt).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
  have hfreq : F =ᶠ[𝓝 (2 : ℂ)] gLFunction χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with z hz
    exact hF_eq_gt1 z hz
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hL_an hU_conn h2_mem hfreq hs

/-! ### Part 2: Nonnegative signed Taylor coefficients of `exp(G)` and `gLFunction χ 1 ≠ 0` -/

open scoped ComplexOrder in
/-- If `G` is analytic at `2` with `0 ≤ (-1)^n G^(n)(2)` (real and nonnegative) for all `n`,
then `F = exp ∘ G` satisfies `1 ≤ (F 2).re`, `0 ≤ (-1)^n F^(n)(2)`, and
`signedTaylorCoeff G n ≤ signedTaylorCoeff F n` for every `n`. -/
lemma signedTaylorCoeff_exp_ge {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 2)
    (hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n G 2) :
    (1 ≤ (Complex.exp (G 2)).re ∧ (Complex.exp (G 2)).im = 0) ∧
    (∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (fun s => Complex.exp (G s)) 2) ∧
    (∀ n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff G n ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (G s)) n) := by
  let F : ℂ → ℂ := fun s => Complex.exp (G s)
  have hG2_nn : 0 ≤ (G 2).re ∧ (G 2).im = 0 := by
    have h0 := hG_nn 0
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
    have h0' := Complex.nonneg_iff.1 h0
    exact ⟨h0'.1, h0'.2.symm⟩
  have hF2 : 1 ≤ (F 2).re ∧ (F 2).im = 0 := by
    dsimp [F]
    rw [Complex.exp_re, Complex.exp_im, hG2_nn.2, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact ⟨Real.one_le_exp hG2_nn.1, rfl⟩
  have hderiv_ev : deriv F =ᶠ[𝓝 (2 : ℂ)] fun s => deriv G s * F s := by
    filter_upwards [hG.eventually_analyticAt] with s hs
    have hd : HasDerivAt F (Complex.exp (G s) * deriv G s) s :=
      hs.differentiableAt.hasDerivAt.cexp
    rw [hd.deriv]; dsimp [F]; ring
  have hF_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        simp only [pow_zero, one_mul, iteratedDeriv_zero]
        exact Complex.nonneg_iff.2 ⟨by linarith only [hF2.1], hF2.2.symm⟩
      | succ m =>
        rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
        have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
        have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
        change 0 ≤ (-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2
        rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum]
        refine Finset.sum_nonneg fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
          rw [← pow_add]; congr 1; omega
        have hterm : (-1 : ℂ) ^ (m + 1) *
            ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
            (m.choose i : ℂ) *
              ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
              ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
          rw [hpow, ← iteratedDeriv_succ']; ring
        rw [hterm]
        have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
          Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
        exact mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (ih (m - i) (by omega))
  refine ⟨hF2, hF_nn, fun n => ?_⟩
  cases n with
  | zero =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [Complex.exp_re, hG2_nn.2, Real.cos_zero, mul_one]
    linarith only [Real.add_one_le_exp (G 2).re]
  | succ m =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ)⁻¹ := by positivity
    have hre_eq : ∀ H : ℂ → ℂ,
        (((-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2)).re =
        (((m + 1).factorial : ℝ)⁻¹) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2).re := by
      intro H
      have : (-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2 =
          ((((m + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre_eq G, hre_eq F]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
    have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
    have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
    change ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re ≤
      ((-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2).re
    rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum, Complex.re_sum]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    have hterm_nn : ∀ i ∈ Finset.range (m + 1),
        0 ≤ ((-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2)).re := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
        rw [← pow_add]; congr 1; omega
      have hterm : (-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
          (m.choose i : ℂ) *
            ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
            ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
        rw [hpow, ← iteratedDeriv_succ']; ring
      rw [hterm]
      have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
        Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
      exact (Complex.nonneg_iff.1 (mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (hF_nn (m - i)))).1
    have hsingle := Finset.single_le_sum hterm_nn hmem
    refine le_trans ?_ hsingle
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      ← iteratedDeriv_succ']
    have hreG : (0 : ℝ) ≤ ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).1
    have himG : ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).im = 0 :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).2.symm
    have hmul_eq : ((-1 : ℂ) ^ (m + 1) * (iteratedDeriv (m + 1) G 2 * F 2)).re =
        ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re * (F 2).re := by
      rw [← mul_assoc, Complex.mul_re, himG, hF2.2, mul_zero, sub_zero]
    rw [hmul_eq]
    nlinarith only [hreG, hF2.1]

open scoped ComplexOrder in
/-- Lower bound on `signedTaylorCoeff (LSeries b) m` by any finite sum of `b_n (log n)^m / (m! n^2)`. -/
private lemma finite_sum_le_signedTaylorCoeff_LSeries {b : ℕ → ℂ}
    (hb : ∀ n, 0 ≤ b n) (hc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (m : ℕ) (S : Finset ℕ) (hS0 : 0 ∉ S) :
    ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2) ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m := by
  have hc2 : LSeries.abscissaOfAbsConv b < (2 : ℂ).re := by simpa using hc
  unfold OAI.LargePrimeGaps.signedTaylorCoeff
  rw [LSeries_iteratedDeriv m hc2]
  have hsign : (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2) =
      (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by
    have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] b) 2) := by ring
      _ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by rw [h1, one_mul]; push_cast; ring
  rw [hsign, Complex.re_ofReal_mul]
  have hs_log : LSeriesSummable (LSeries.logMul^[m] b) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact hc2
  rw [LSeries, Complex.re_tsum hs_log]
  have hterm_re : ∀ n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re =
      if n = 0 then 0 else (b n).re * (Real.log (n : ℝ)) ^ m / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, ite_eq_right hn]
      have hiter : ∀ k : ℕ, (LSeries.logMul^[k] b) n = (((Real.log (n : ℝ)) ^ k : ℝ) : ℂ) * b n := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', LSeries.logMul, ih,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
          push_cast; ring
      have hb_im : (b n).im = 0 := (Complex.nonneg_iff.1 (hb n)).2.symm
      have hb_real : b n = ((b n).re : ℂ) := Complex.ext rfl (by simp [hb_im])
      have hpow2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hiter m, hb_real, hpow2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [Complex.ofReal_re]
      ring
  have hsum_le : ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re ≤
      ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
    refine (Complex.reCLM.hasSum hs_log.hasSum).summable.sum_le_tsum S fun n _ => ?_
    rw [hterm_re n]
    split_ifs with hn
    · exact le_rfl
    · have hb_re : 0 ≤ (b n).re := (Complex.nonneg_iff.1 (hb n)).1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
      positivity
  calc ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)
      = (m.factorial : ℝ)⁻¹ * ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := fun h => hS0 (h ▸ hn)
        rw [hterm_re n, ite_eq_right hn0]
        field_simp
    _ ≤ (m.factorial : ℝ)⁻¹ * ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma tendsto_sum_finset {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M => ∑ i ∈ S, f i M) atTop (𝓝 (∑ i ∈ S, l i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma quadratic_LSeries_divergence_contradiction {d : ZInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (hχ2 : χ ^ 2 = 1) (Mbound : ℝ)
    (hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (gLogCoeff (1 : GaussianChar 1) n + gLogCoeff χ n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Mbound) :
    False := by
  let b : ℕ → ℂ := fun n => gLogCoeff (1 : GaussianChar 1) n + gLogCoeff χ n
  obtain ⟨Cm, hCm_pos, hMert⟩ := gMertens_sum_inv_error
  let B : ℝ := |Mbound| + Cm / Real.log 2 + 10
  have hB_pos : 0 < B := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [B]; positivity
  let L : ℕ := ⌈Real.exp (Real.log 2 * Real.exp (2 * B))⌉₊ + 2
  have hL_ge2 : 2 ≤ L := by omega
  have hlogL : 2 * B ≤ Real.log (Real.log (L : ℝ) / Real.log 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_ge : Real.exp (Real.log 2 * Real.exp (2 * B)) ≤ (L : ℝ) := by
      have := Nat.le_ceil (Real.exp (Real.log 2 * Real.exp (2 * B)))
      have h2 : (⌈Real.exp (Real.log 2 * Real.exp (2 * B))⌉₊ : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show ⌈Real.exp (Real.log 2 * Real.exp (2 * B))⌉₊ ≤ L by omega)
      linarith only [this, h2]
    have h1 : Real.log 2 * Real.exp (2 * B) ≤ Real.log (L : ℝ) := by
      calc Real.log 2 * Real.exp (2 * B)
          = Real.log (Real.exp (Real.log 2 * Real.exp (2 * B))) := (Real.log_exp _).symm
        _ ≤ Real.log (L : ℝ) := Real.log_le_log (Real.exp_pos _) hL_ge
    have h2 : Real.exp (2 * B) ≤ Real.log (L : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).2 (by linarith only [h1])
    calc 2 * B = Real.log (Real.exp (2 * B)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log (L : ℝ) / Real.log 2) := Real.log_le_log (Real.exp_pos _) h2
  have hMert_L := hMert 2 L le_rfl hL_ge2
  have hsum_ann_ge : 2 * B - Cm / Real.log 2 ≤
      ∑ p ∈ gPrimeAnnulus 2 L, (1 : ℝ) / (gnorm p : ℝ) := by
    have hlo := (abs_le.1 hMert_L).1
    norm_num only [Nat.cast_ofNat] at hlo
    linarith only [hlo, hlogL]
  let S : Finset ℕ := (gPrimeAnnulus 2 L).image (fun p => (gnorm p) ^ 2)
  have hS0 : 0 ∉ S := by
    simp only [S, Finset.mem_image, not_exists, not_and]
    intro p hp h0
    have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).1.2
    nlinarith only [h2, h0]
  have hlower : (1 / 2 : ℝ) * ∑ p ∈ gPrimeAnnulus 2 L, (1 : ℝ) / (gnorm p : ℝ) ≤
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := gPrimeAnnulus 2 L) (t := S)
      (g := fun p => (gnorm p) ^ 2) (fun p hp => Finset.mem_image_of_mem _ hp)
      (f := fun p => (1 / 2 : ℝ) * ((1 : ℝ) / (gnorm p : ℝ)))
    rw [← hfib]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_image.1 hn with ⟨p0, hp0, rfl⟩
    have hp0_ge2 : 2 ≤ gnorm p0 := gnorm_prime_ge_two (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp0).1).1.2
    have hn_not_le1 : ¬ (gnorm p0) ^ 2 ≤ 1 := by nlinarith only [hp0_ge2]
    have hgn_pos : (0 : ℝ) < gnorm p0 := by exact_mod_cast (by omega : 0 < gnorm p0)
    have hpow_half : (((gnorm p0) ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (1 : ℝ) / (gnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hgn_pos.le, one_div]
    rw [hpow_half]
    have hfib_eq : ∑ p ∈ (gPrimeAnnulus 2 L).filter (fun p => (gnorm p) ^ 2 = (gnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (gnorm p : ℝ)) =
        (((gPrimeAnnulus 2 L).filter (fun p => (gnorm p) ^ 2 = (gnorm p0) ^ 2)).card : ℝ) *
          (1 / 2 : ℝ) * ((1 : ℝ) / (gnorm p0 : ℝ)) := by
      have hcongr : ∀ p ∈ (gPrimeAnnulus 2 L).filter (fun p => (gnorm p) ^ 2 = (gnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (gnorm p : ℝ)) = (1 / 2 : ℝ) * ((1 : ℝ) / (gnorm p0 : ℝ)) := by
        intro p hp
        have hsq : (gnorm p) ^ 2 = (gnorm p0) ^ 2 := (Finset.mem_filter.1 hp).2
        have heq : gnorm p = gnorm p0 := by nlinarith only [hsq]
        rw [heq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfib_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hlog_pos : 0 < Real.log (gnorm p0 : ℝ) := Real.log_pos (by exact_mod_cast hp0_ge2)
    have hlog_sq : Real.log (((gnorm p0) ^ 2 : ℕ) : ℝ) = 2 * Real.log (gnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hb_re_eq : (b ((gnorm p0) ^ 2)).re =
        (∑ z ∈ gPrimaryNormSet ((gnorm p0) ^ 2), gLambda z * (1 + (gCharEval χ z).re)) /
          (2 * Real.log (gnorm p0 : ℝ)) := by
      have hb_eq : b ((gnorm p0) ^ 2) =
          (gPrimeCoeff (1 : GaussianChar 1) ((gnorm p0) ^ 2) + gPrimeCoeff χ ((gnorm p0) ^ 2)) /
            ((Real.log (((gnorm p0) ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        dsimp only [b, gLogCoeff]
        simp only [ite_eq_right hn_not_le1]
        rw [← add_div]
      rw [hb_eq]
      unfold gPrimeCoeff
      rw [← Finset.sum_add_distrib, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.re_sum, hlog_sq, ← div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : gCharEval (1 : GaussianChar 1) z = 1 := by
        unfold gCharEval
        have := gMod_subsingleton_of_isUnit isUnit_one
        rw [Subsingleton.elim (gModMk 1 z) 1]
        exact MulChar.one_apply isUnit_one
      rw [h1, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hb_re_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (gnorm p0 : ℝ))]
    let T := (gPrimeAnnulus 2 L).filter (fun p => (gnorm p) ^ 2 = (gnorm p0) ^ 2)
    let Timg := T.image (fun p => primary (p ^ 2))
    have hTimg_sub : Timg ⊆ gPrimaryNormSet ((gnorm p0) ^ 2) := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨p, hp, rfl⟩
      have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
      refine mem_gPrimaryNormSet.2 ⟨isPrimary_primary (pow_ne_zero 2 hpp.2.ne_zero), ?_⟩
      rw [gnorm_primary, gnorm_pow, (Finset.mem_filter.1 hp).2]
    have hTimg_inj : Set.InjOn (fun p => primary (p ^ 2)) (T : Set ZInt) := by
      intro p1 hp1 p2 hp2 heq
      have hpp1 := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1).1
      have hpp2 := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1).1
      have hpf1 : gPrimeFactors (primary (p1 ^ 2)) = {p1} := by
        rw [gPrimeFactors_primary, gPrimeFactors_pow hpp1.2.ne_zero (by norm_num), gPrimeFactors_prime hpp1]
      have hpf2 : gPrimeFactors (primary (p2 ^ 2)) = {p2} := by
        rw [gPrimeFactors_primary, gPrimeFactors_pow hpp2.2.ne_zero (by norm_num), gPrimeFactors_prime hpp2]
      have hset_eq : ({p1} : Finset ZInt) = {p2} := by
        dsimp only at heq
        rw [← hpf1, heq, hpf2]
      exact Finset.singleton_injective hset_eq
    have hterm_nn : ∀ z ∈ gPrimaryNormSet ((gnorm p0) ^ 2),
        0 ≤ gLambda z * (1 + (gCharEval χ z).re) := by
      intro z _
      have hre : 0 ≤ 1 + (gCharEval χ z).re := by
        unfold gCharEval
        rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (gModMk d z) with h | h | h <;> simp [h]
      exact mul_nonneg (gLambda_nonneg z) hre
    calc (T.card : ℝ) * (1 / 2 : ℝ) * (2 * Real.log (gnorm p0 : ℝ))
        = (T.card : ℝ) * Real.log (gnorm p0 : ℝ) := by ring
      _ = ∑ _p ∈ T, Real.log (gnorm p0 : ℝ) := by simp
      _ ≤ ∑ p ∈ T, gLambda (primary (p ^ 2)) * (1 + (gCharEval χ (primary (p ^ 2))).re) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
          have hsq : (gnorm p) ^ 2 = (gnorm p0) ^ 2 := (Finset.mem_filter.1 hp).2
          have hgn_eq : gnorm p = gnorm p0 := by nlinarith only [hsq]
          rw [gLambda_prime_pow hpp (by norm_num), hgn_eq]
          have hval : 0 ≤ (gCharEval χ (primary (p ^ 2))).re := by
            rw [isEvenChar_primary he (p ^ 2), sq, gCharEval_mul]
            unfold gCharEval
            rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (gModMk d p) with h | h | h <;> simp [h]
          nlinarith only [hlog_pos, hval]
      _ = ∑ z ∈ Timg, gLambda z * (1 + (gCharEval χ z).re) := by
          dsimp only [Timg]
          exact (Finset.sum_image (f := fun z => gLambda z * (1 + (gCharEval χ z).re)) hTimg_inj).symm
      _ ≤ ∑ z ∈ gPrimaryNormSet ((gnorm p0) ^ 2), gLambda z * (1 + (gCharEval χ z).re) :=
          Finset.sum_le_sum_of_subset_of_nonneg hTimg_sub fun z hz _ => hterm_nn z hz
  have hfinal := hlower.trans (hS_bound S hS0)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have habs_le : Mbound ≤ |Mbound| := le_abs_self _
  have hCm_nn : 0 ≤ Cm / Real.log 2 := by positivity
  dsimp [B] at hsum_ann_ge
  linarith only [hfinal, hsum_ann_ge, habs_le, hCm_nn]


set_option maxHeartbeats 600000 in
/-- Nonvanishing at `s = 1` for every nonprincipal even quadratic Hecke character `χ`. -/
theorem gLFunction_ne_zero_at_one_of_quadratic {d : ZInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    gLFunction χ 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext, hLext_diff, hLext_eq⟩ := exists_gLFunction_analytic_pos_re hd he hχ
  have hLext1 : Lext 1 = 0 := by rw [hLext_eq 1 (by norm_num), hzero]
  let P : ℂ → ℂ := fun s => chi8.LFunction s * Lext s
  have hP_diff : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi8_ne_one).differentiableOn.mul hLext_diff
  have hP1 : P 1 = 0 := by simp [P, hLext1]
  let F : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct P
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} :=
    OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP_diff
  have hF_eq : ∀ s : ℂ, 1 < s.re → F s = gZeta s * gLFunction χ s := by
    intro s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show F s = riemannZeta s * P s - P 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hP1, zero_div, sub_zero]
    dsimp [P, gZeta]
    rw [hLext_eq s (by linarith only [hs])]; ring
  let b : ℕ → ℂ := fun n => gLogCoeff (1 : GaussianChar 1) n + gLogCoeff χ n
  open scoped ComplexOrder in
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    dsimp [b, gLogCoeff]
    split_ifs with hn
    · simp
    · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [← add_div]
      unfold gPrimeCoeff
      rw [← Finset.sum_add_distrib]
      have hsum_nn : 0 ≤ ∑ z ∈ gPrimaryNormSet n,
          ((gLambda z : ℂ) * gCharEval (1 : GaussianChar 1) z + (gLambda z : ℂ) * gCharEval χ z) := by
        refine Finset.sum_nonneg fun z _ => ?_
        have h1 : gCharEval (1 : GaussianChar 1) z = 1 := by
          unfold gCharEval
          have := gMod_subsingleton_of_isUnit isUnit_one
          rw [Subsingleton.elim (gModMk 1 z) 1]
          exact MulChar.one_apply isUnit_one
        rw [h1, mul_one, show (gLambda z : ℂ) + (gLambda z : ℂ) * gCharEval χ z =
            (gLambda z : ℂ) * (1 + gCharEval χ z) by ring]
        have hval_re : 0 ≤ (1 + gCharEval χ z).re ∧ (1 + gCharEval χ z).im = 0 := by
          unfold gCharEval
          rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ2 (gModMk d z) with h | h | h <;> simp [h]
        have hlam : 0 ≤ gLambda z := gLambda_nonneg z
        exact Complex.nonneg_iff.2 ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; exact mul_nonneg hlam hval_re.1,
          by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, hval_re.2, mul_zero, add_zero]⟩
      have hden_pos : 0 ≤ ((Real.log (n : ℝ) : ℂ)⁻¹) := by
        rw [← Complex.ofReal_inv]
        exact Complex.nonneg_iff.2 ⟨by rw [Complex.ofReal_re]; positivity,
          by rw [Complex.ofReal_im]⟩
      rw [div_eq_mul_inv]
      exact mul_nonneg hsum_nn hden_pos
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
    have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
      exact (LSeriesSummable_gLogCoeff one_ne_zero (1 : GaussianChar 1) (s := s) hs).add
        (LSeriesSummable_gLogCoeff hd χ (s := s) hs)
    exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF_eq s hs, ← LSeries_gRepCount_eq_gZeta hs,
      show (fun n => (gRepCount n : ℂ)) = gDirCoeff (1 : GaussianChar 1) from
        funext fun n => (gDirCoeff_one_modOne n).symm,
      gLFunction_eq_LSeries hd hs,
      LSeries_gDirCoeff_eq_exp_gLogCoeff one_ne_zero isEvenChar_one hs,
      LSeries_gDirCoeff_eq_exp_gLogCoeff hd he hs, ← Complex.exp_add]
    congr 1
    exact (LSeries_add (LSeriesSummable_gLogCoeff one_ne_zero (1 : GaussianChar 1) hs)
      (LSeriesSummable_gLogCoeff hd χ hs)).symm
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact quadratic_LSeries_divergence_contradiction hd he hχ2 (F ((2 - 3 / 2 : ℝ) : ℂ)).re hS_bound
end

end Zneg2Chen
