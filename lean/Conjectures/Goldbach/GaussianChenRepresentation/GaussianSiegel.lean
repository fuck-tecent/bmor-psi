import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace GaussianChen

noncomputable section

/-! ### Part 1: Analytic continuation of `gLFunction χ` to `Re(s) > 0` via `w / -w` pairing -/

/-- The unit `u ∈ gUnits` such that `z = u * primary z`. -/
private def invPrimaryUnit (z : GaussianInt) : GaussianInt :=
  ((primaryUnit_isUnit z).unit⁻¹ : GaussianIntˣ)

private lemma invPrimaryUnit_mem_gUnits (z : GaussianInt) : invPrimaryUnit z ∈ gUnits :=
  (mem_gUnits_iff _).2 (Units.isUnit _)

private lemma invPrimaryUnit_mul_primary (z : GaussianInt) :
    invPrimaryUnit z * primary z = z := by
  set u := (primaryUnit_isUnit z).unit
  have h : (u : GaussianInt) = primaryUnit z := (primaryUnit_isUnit z).unit_spec
  change ((u⁻¹ : GaussianIntˣ) : GaussianInt) * (primaryUnit z * z) = z
  rw [← h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma sum_eq_four_mul_primary_of_unit_invariant {M : Type*} [AddCommMonoid M]
    (S : Finset GaussianInt) (P : Finset GaussianInt) (f : GaussianInt → M)
    (_hS0 : ∀ z ∈ S, z ≠ 0)
    (hSP : ∀ z ∈ S, primary z ∈ P)
    (hP_prim : ∀ p ∈ P, IsPrimary p)
    (hPS : ∀ u ∈ gUnits, ∀ p ∈ P, u * p ∈ S)
    (hinv : ∀ u ∈ gUnits, ∀ p ∈ P, f (u * p) = f p) :
    ∑ z ∈ S, f z = 4 • ∑ p ∈ P, f p := by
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
    Summable (fun z : GaussianInt => if z = 0 then (0 : ℝ) else (gnorm z : ℝ) ^ (-σ)) := by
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
  refine summable_of_sum_le (c := 4 * ∑' n : ℕ, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖)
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
      4 * ∑ z ∈ gPrimaryBall N, (gnorm z : ℝ) ^ (-σ) := by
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
      ≤ 4 * ∑ z ∈ gPrimaryBall N, (gnorm z : ℝ) ^ (-σ) := hball_eq ▸ hle1
    _ = 4 * ∑ n ∈ Finset.Icc 1 N, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖ := by
        rw [hprim_eq]
    _ ≤ 4 * ∑' n : ℕ, ‖LSeries.term (fun k => (gRepCount k : ℂ)) (σ : ℂ) n‖ :=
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

private lemma gnorm_add_sub_real (r v : GaussianInt) :
    (gnorm (r + v) : ℝ) = (gnorm v : ℝ) +
      2 * ((r.re : ℝ) * (v.re : ℝ) + (r.im : ℝ) * (v.im : ℝ)) + (gnorm r : ℝ) ∧
    (gnorm (r - v) : ℝ) = (gnorm v : ℝ) -
      2 * ((r.re : ℝ) * (v.re : ℝ) + (r.im : ℝ) * (v.im : ℝ)) + (gnorm r : ℝ) := by
  have hr : (gnorm r : ℝ) = (r.re : ℝ) ^ 2 + (r.im : ℝ) ^ 2 := gnorm_eq_real r
  have hv : (gnorm v : ℝ) = (v.re : ℝ) ^ 2 + (v.im : ℝ) ^ 2 := gnorm_eq_real v
  constructor
  · rw [gnorm_eq_real, hr, hv]; simp only [Zsqrtd.re_add, Zsqrtd.im_add]; push_cast; ring
  · rw [gnorm_eq_real, hr, hv]; simp only [Zsqrtd.re_sub, Zsqrtd.im_sub]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Analytic continuation of `gLFunction χ` to `{s : ℂ | 0 < s.re}` for nonprincipal even `χ`. -/
lemma exists_gLFunction_analytic_pos_re {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → F s = gLFunction χ s := by
  let _ : Fintype (GMod d) := fintypeGMod hd
  let rep : GMod d → GaussianInt := fun x => Function.surjInv (gModMk_surjective d) x
  have hrep_mk : ∀ x : GMod d, gModMk d (rep x) = x := fun x =>
    Function.surjInv_eq (gModMk_surjective d) x
  let M : ℕ := Finset.univ.sup (fun x : GMod d => gnorm (rep x)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hrep_le : ∀ x : GMod d, gnorm (rep x) ≤ M := fun x =>
    (Finset.le_sup (f := fun y : GMod d => gnorm (rep y)) (Finset.mem_univ x)).trans
      (Nat.le_succ _)
  let B0 : ℕ := 36 * M
  let termW : GaussianInt → ℂ → ℂ := fun w s =>
    if gnorm w ≤ B0 then 0 else
      (1 / 2 : ℂ) * ∑ x : GMod d, χ x *
        ((gnorm (rep x + d * w) : ℂ) ^ (-s) + (gnorm (rep x - d * w) : ℂ) ^ (-s) -
          2 * (gnorm (d * w) : ℂ) ^ (-s))
  let headSum : ℂ → ℂ := fun s =>
    ∑ w ∈ gBall B0, ∑ x : GMod d,
      if rep x + d * w = 0 then 0 else χ x * (gnorm (rep x + d * w) : ℂ) ^ (-s)
  let F : ℂ → ℂ := fun s => (1 / 4 : ℂ) * (headSum s + ∑' w : GaussianInt, termW w s)
  -- Norm positivity for large w
  have hlarge_pos : ∀ (w : GaussianInt), ¬ gnorm w ≤ B0 → ∀ x : GMod d,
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
    have hB_cs : (2 * (((rep x).re : ℝ) * ((d * w).re : ℝ) + ((rep x).im : ℝ) * ((d * w).im : ℝ))) ^ 2 ≤
        4 * (gnorm (rep x) : ℝ) * (gnorm (d * w) : ℝ) := by
      rw [gnorm_eq_real (rep x), gnorm_eq_real (d * w)]
      nlinarith only [sq_nonneg (((rep x).re : ℝ) * ((d * w).im : ℝ) - ((rep x).im : ℝ) * ((d * w).re : ℝ))]
    have hA_pos : (0 : ℝ) < gnorm (d * w) := by
      have hM_nn : (0 : ℝ) < M := by exact_mod_cast hM_pos
      linarith only [hA_real, hM_nn]
    have hB_abs : |2 * (((rep x).re : ℝ) * ((d * w).re : ℝ) + ((rep x).im : ℝ) * ((d * w).im : ℝ))| ≤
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
  have htermW_bound : ∀ (w : GaussianInt) (s : ℂ), 0 < s.re →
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
        set v : GaussianInt := d * w
        let A : ℝ := gnorm v
        let B : ℝ := 2 * (((rep x).re : ℝ) * (v.re : ℝ) + ((rep x).im : ℝ) * (v.im : ℝ))
        let C : ℝ := gnorm (rep x)
        have hC_nn : 0 ≤ C := Nat.cast_nonneg _
        have hC_le : C ≤ (M : ℝ) := by dsimp [C]; exact_mod_cast hrep_le x
        have hB_sq : B ^ 2 ≤ 4 * C * A := by
          have h1 : C = ((rep x).re : ℝ) ^ 2 + ((rep x).im : ℝ) ^ 2 := gnorm_eq_real (rep x)
          have h2 : A = (v.re : ℝ) ^ 2 + (v.im : ℝ) ^ 2 := gnorm_eq_real v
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
    have htail_diff : DifferentiableOn ℂ (fun s => ∑' w : GaussianInt, termW w s) {s : ℂ | 0 < s.re} := by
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
      let u : GaussianInt → ℝ := fun w =>
        C0 * (if w = 0 then (0 : ℝ) else (gnorm w : ℝ) ^ (-(ρ + 1)))
      have hu_summ : Summable u := (summable_gnorm_rpow (by linarith only [hρ])).mul_left C0
      have hterm_diff : ∀ w : GaussianInt, DifferentiableOn ℂ (termW w) U := by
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
      have hterm_le : ∀ (w : GaussianInt) (s : ℂ), s ∈ U → ‖termW w s‖ ≤ u w := by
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
    have hsum_diff : DifferentiableOn ℂ (fun s => headSum s + ∑' w : GaussianInt, termW w s)
        {s : ℂ | 0 < s.re} := hhead_diff.differentiableOn.add htail_diff
    exact (differentiableOn_const (1 / 4 : ℂ)).mul hsum_diff
  -- Step 2: Agreement of F and gLFunction χ on Re(s) > 1
  have hF_eq_gt1 : ∀ s : ℂ, 1 < s.re → F s = gLFunction χ s := by
    intro s hs
    rw [gLFunction_eq_LSeries hd hs]
    let g : GaussianInt → ℂ := fun z =>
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
    -- Step 2a: ∑' z, g z = 4 * LSeries (gDirCoeff χ) s
    have h4L : ∑' z : GaussianInt, g z = 4 * LSeries (gDirCoeff χ) s := by
      have hsig : Summable (fun p : Σ n : ℕ, {z : GaussianInt // gnorm z = n} => g p.2.1) :=
        (Equiv.sigmaFiberEquiv gnorm).summable_iff.2 hg_summ
      rw [← (Equiv.sigmaFiberEquiv gnorm).tsum_eq g]
      change ∑' p : Σ n : ℕ, {z : GaussianInt // gnorm z = n}, g p.2.1 = _
      rw [hsig.tsum_sigma' (fun _ => hsig.comp_injective sigma_mk_injective), LSeries, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · subst hn
        simp only [LSeries.term_zero, mul_zero]
        have hzero_fn : ∀ z : {z : GaussianInt // gnorm z = 0}, g z.1 = 0 := by
          intro ⟨z, hz⟩
          have : z = 0 := by
            by_contra h
            have := (gnorm_pos_iff z).2 h
            omega
          simp [g, this]
        simp_rw [hzero_fn]
        exact tsum_zero
      · rw [LSeries.term_of_ne_zero hn]
        let S : Finset GaussianInt := (gBall n).filter (fun z => gnorm z = n)
        have htsum_eq : ∑' z : {z : GaussianInt // gnorm z = n}, g z.1 = ∑ z ∈ S, g z := by
          have hmem : ∀ z : GaussianInt, z ∈ S ↔ gnorm z = n := fun z => by
            simp only [S, Finset.mem_filter, mem_gBall]
            exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩
          change ∑' z : ↑{z : GaussianInt | gnorm z = n}, g z.1 = ∑ z ∈ S, g z
          rw [tsum_subtype (s := {z : GaussianInt | gnorm z = n}) g]
          have hset : ({z : GaussianInt | gnorm z = n} : Set GaussianInt) = (S : Set GaussianInt) := by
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
    -- Step 2b: Partition GaussianInt into GMod d × GaussianInt
    let e : GMod d × GaussianInt ≃ GaussianInt :=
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
    have hge_summ : Summable (fun p : GMod d × GaussianInt => g (e p)) :=
      (e.summable_iff).2 hg_summ
    have hge_swap : Summable (fun p : GaussianInt × GMod d => g (e (p.2, p.1))) :=
      (Equiv.prodComm (GMod d) GaussianInt).summable_iff.1 hge_summ
    have h4_eq : ∑' z : GaussianInt, g z =
        ∑' w : GaussianInt, ∑ x : GMod d, g (rep x + d * w) := by
      rw [← e.tsum_eq g]
      have hswap : ∑' c : GMod d × GaussianInt, g (e c) =
          ∑' b : GaussianInt × GMod d, g (e (b.2, b.1)) :=
        (Equiv.prodComm (GMod d) GaussianInt).tsum_eq (fun b => g (e (b.2, b.1)))
      rw [hswap, hge_swap.tsum_prod]
      refine tsum_congr fun w => by rw [tsum_fintype]; rfl
    let rawW : GaussianInt → ℂ := fun w => ∑ x : GMod d, g (rep x + d * w)
    have hraw_summ : Summable rawW := by
      show Summable (fun w : GaussianInt => ∑ x ∈ (Finset.univ : Finset (GMod d)), g (rep x + d * w))
      refine summable_sum fun x _ => ?_
      exact hg_summ.comp_injective (fun w1 w2 h => mul_left_cancel₀ hd (add_left_cancel h))
    have hraw_split : ∑' w : GaussianInt, rawW w =
        headSum s + ∑' w : GaussianInt, (if gnorm w ≤ B0 then 0 else rawW w) := by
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
      rw [tsum_subtype (s := ((gBall B0 : Set GaussianInt)ᶜ)) rawW]
      refine tsum_congr fun w => ?_
      by_cases hw : gnorm w ≤ B0
      · have hmem : w ∈ (gBall B0 : Set GaussianInt) := mem_gBall.2 hw
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), hw]
      · have hmem : w ∉ (gBall B0 : Set GaussianInt) := fun h => hw (mem_gBall.1 h)
        simp [Set.indicator_of_mem (Set.mem_compl hmem), hw]
    have htail_eq : ∑' w : GaussianInt, (if gnorm w ≤ B0 then 0 else rawW w) =
        ∑' w : GaussianInt, termW w s := by
      let tail1 : GaussianInt → ℂ := fun w => if gnorm w ≤ B0 then 0 else rawW w
      let tail2 : GaussianInt → ℂ := fun w => if gnorm w ≤ B0 then 0 else rawW (-w)
      have ht1_summ : Summable tail1 := by
        refine hraw_summ.norm.of_norm_bounded fun w => ?_
        dsimp [tail1]; split_ifs <;> simp
      have ht2_summ : Summable tail2 := by
        have := (Equiv.neg GaussianInt).summable_iff.2 ht1_summ
        exact this.congr fun w => by simp [tail1, tail2, gnorm_neg]
      have ht2_eq : ∑' w : GaussianInt, tail2 w = ∑' w : GaussianInt, tail1 w := by
        have := (Equiv.neg GaussianInt).tsum_eq tail1
        rw [← this]
        refine tsum_congr fun w => by simp [tail1, tail2, gnorm_neg]
      have havg : ∑' w : GaussianInt, tail1 w =
          ∑' w : GaussianInt, (1 / 2 : ℂ) * (tail1 w + tail2 w) := by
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

set_option maxHeartbeats 600000 in
/-- Nonvanishing at `s = 1` for every nonprincipal even quadratic Hecke character `χ`. -/
theorem gLFunction_ne_zero_at_one_of_quadratic {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
    gLFunction χ 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext, hLext_diff, hLext_eq⟩ := exists_gLFunction_analytic_pos_re hd he hχ
  have hLext1 : Lext 1 = 0 := by rw [hLext_eq 1 (by norm_num), hzero]
  let P : ℂ → ℂ := fun s => chi4.LFunction s * Lext s
  have hP_diff : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableOn.mul hLext_diff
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
  obtain ⟨Cm, hCm_pos, hMert⟩ := gMertens_sum_inv_error
  let B : ℝ := |(F ((2 - 3 / 2 : ℝ) : ℂ)).re| + Cm / Real.log 2 + 10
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
    have hTimg_inj : Set.InjOn (fun p => primary (p ^ 2)) (T : Set GaussianInt) := by
      intro p1 hp1 p2 hp2 heq
      have hpp1 := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1).1
      have hpp2 := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1).1
      have hpf1 : gPrimeFactors (primary (p1 ^ 2)) = {p1} := by
        rw [gPrimeFactors_primary, gPrimeFactors_pow hpp1.2.ne_zero (by norm_num), gPrimeFactors_prime hpp1]
      have hpf2 : gPrimeFactors (primary (p2 ^ 2)) = {p2} := by
        rw [gPrimeFactors_primary, gPrimeFactors_pow hpp2.2.ne_zero (by norm_num), gPrimeFactors_prime hpp2]
      have hset_eq : ({p1} : Finset GaussianInt) = {p2} := by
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
  have habs_le : (F ((2 - 3 / 2 : ℝ) : ℂ)).re ≤ |(F ((2 - 3 / 2 : ℝ) : ℂ)).re| := le_abs_self _
  have hCm_nn : 0 ≤ Cm / Real.log 2 := by positivity
  dsimp [B] at hsum_ann_ge
  linarith only [hfinal, hsum_ann_ge, habs_le, hCm_nn]

/-! ### Part 3: Estermann–Siegel theorem for primitive even quadratic Hecke characters -/

/-- Radius-`5/4` version of Estermann's residue lower bound (`z ∈ (1, 9/8]`). -/
private lemma residue_polynomial_lower_5_4 {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 20 * A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 9 / 8) (hzε : 50 * (z - 1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A * Q ^ 2) / (5 / 4 : ℝ) ^ n)
    (ha0 : 1 - R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n * z ^ n) ≤ R / (z - 1)) :
    ((z - 1) / (2 * z)) * Q ^ (-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith only [hQ])
  have hz0 : 0 < z := by linarith only [hz]
  let N : ℕ := ⌈50 * Real.log Q⌉₊
  have hNlo : 50 * Real.log Q ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < 50 * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by
    have : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  have hρ : 0 ≤ z / (5 / 4 : ℝ) := by positivity
  have hρ1 : z / (5 / 4 : ℝ) ≤ 9 / 10 := by linarith only [hz1]
  have hlogρ : Real.log (9 / 10 : ℝ) ≤ -(1 / 10 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    linarith only [this]
  have hdecay : (z / (5 / 4 : ℝ)) ^ N ≤ Q ^ (-5 : ℝ) := by
    calc (z / (5 / 4 : ℝ)) ^ N
        ≤ (9 / 10 : ℝ) ^ N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (9 / 10 : ℝ) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      _ ≤ Real.exp (-5 * Real.log Q) := by
          apply Real.exp_le_exp.2
          nlinarith only [hlogρ, hNlo, hlogQ]
      _ = Q ^ (-5 : ℝ) := by rw [Real.rpow_def_of_pos hQ0, mul_comm]
  have htail : (A * Q ^ 2) * (z / (5 / 4 : ℝ)) ^ N / (1 - z / (5 / 4 : ℝ)) ≤ 1 / 2 := by
    have hden : (1 / 10 : ℝ) ≤ 1 - z / (5 / 4 : ℝ) := by linarith only [hρ1]
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0.le, Real.rpow_natCast]
    calc (A * Q ^ 2) * (z / (5 / 4 : ℝ)) ^ N / (1 - z / (5 / 4 : ℝ))
        ≤ (A * Q ^ 2) * Q ^ (-5 : ℝ) / (1 / 10 : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by norm_num) hden
      _ = 10 * A / Q ^ 3 := by rw [hQ5]; field_simp [hQ0.ne']
      _ ≤ (Q / 2) / Q ^ 3 := div_le_div_of_nonneg_right (by linarith only [hQA]) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hQ0 3)]
          have : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
          nlinarith only [hQ0, this]
  have hres := OAI.LargePrimeGaps.residue_lower_bound_of_taylor
    (by positivity : 0 ≤ A * Q ^ 2) (by norm_num : (0 : ℝ) < 5 / 4) hz
    (by linarith only [hz1]) hb ha0 ha hN1 hv htail
  have hzN : z ^ N ≤ z * Q ^ ε := by
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    calc z ^ N
        = Real.exp (Real.log z * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z * (50 * Real.log Q + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNhi.le hlogz_pos.le)
      _ = Real.exp (Real.log z) * Real.exp (50 * Real.log z * Real.log Q) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ z * Real.exp (ε * Real.log Q) := by
          rw [Real.exp_log hz0]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz0.le
          nlinarith only [hlogz, hzε, hlogQ]
      _ = z * Q ^ ε := by rw [Real.rpow_def_of_pos hQ0, mul_comm (Real.log Q) ε]
  have hR_nn : 0 ≤ R := by
    have : 0 < (z - 1) / 2 := by linarith only [hz]
    have : 0 < R * z ^ N := lt_of_lt_of_le this hres
    exact le_of_lt (pos_of_mul_pos_left this (pow_nonneg hz0.le N))
  have hQeps_pos : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 ε
  rw [Real.rpow_neg hQ0.le]
  calc ((z - 1) / (2 * z)) * (Q ^ ε)⁻¹
      = ((z - 1) / 2) / (z * Q ^ ε) := by field_simp [hz0.ne', hQeps_pos.ne']
    _ ≤ (R * z ^ N) / (z * Q ^ ε) := div_le_div_of_nonneg_right hres (by positivity)
    _ ≤ (R * (z * Q ^ ε)) / (z * Q ^ ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN hR_nn) (by positivity)
    _ = R := mul_div_cancel_right₀ R (by positivity)

/-- Two distinct primitive characters on primary moduli have nontrivial product modulo `primary (d1 * d2)`. -/
lemma gProdChar_ne_one {d1 d2 : GaussianInt} (hp1 : IsPrimary d1) (hp2 : IsPrimary d2)
    {χ1 : GaussianChar d1} {χ2 : GaussianChar d2}
    (hprim1 : gIsPrimitive χ1) (hprim2 : gIsPrimitive χ2)
    (hne : d1 ≠ d2 ∨ ∃ h : d1 = d2, h ▸ χ1 ≠ χ2)
    (hχ2_sq : χ2 ^ 2 = 1) :
    let D := primary (d1 * d2)
    let hd1D : d1 ∣ D := (primary_associated _).dvd_iff_dvd_right.2 (dvd_mul_right d1 d2)
    let hd2D : d2 ∣ D := (primary_associated _).dvd_iff_dvd_right.2 (dvd_mul_left d2 d1)
    gChangeLevel hd1D χ1 * gChangeLevel hd2D χ2 ≠ 1 := by
  intro D hd1D hd2D hprod
  have hd1 : d1 ≠ 0 := isPrimary_ne_zero hp1
  have hd2 : d2 ≠ 0 := isPrimary_ne_zero hp2
  have hD : D ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hd1 hd2))
  by_cases heq : d1 = d2
  · subst heq
    rcases hne with hne_d | ⟨_, hne_c⟩
    · exact hne_d rfl
    · have h12 : gChangeLevel hd1D (χ1 * χ2) = gChangeLevel hd1D 1 := by
        rw [gChangeLevel_one, ← hprod]
        ext u
        simp only [MulChar.mul_apply]
        have hu1 := gChangeLevel_apply_of_isUnit hd1D (χ1 * χ2) u.isUnit
        have hu2 := gChangeLevel_apply_of_isUnit hd1D χ1 u.isUnit
        have hu3 := gChangeLevel_apply_of_isUnit hd1D χ2 u.isUnit
        rw [hu1, hu2, hu3, MulChar.mul_apply]
      have hmul1 : χ1 * χ2 = 1 := gChangeLevel_injective hD hd1D h12
      have hχeq : χ1 = χ2 := by
        calc χ1 = χ1 * (χ2 ^ 2) := by rw [hχ2_sq, mul_one]
          _ = (χ1 * χ2) * χ2 := by rw [sq, mul_assoc]
          _ = χ2 := by rw [hmul1, one_mul]
      exact hne_c hχeq
  · have hnot_both : ¬ (d1 ∣ d2) ∨ ¬ (d2 ∣ d1) := by
      by_contra h
      push Not at h
      exact heq (primary_unique hp1 hp2 (associated_of_dvd_dvd h.1 h.2))
    have haux : ∀ (a b : GaussianInt) (ha : a ≠ 0) (hb : b ≠ 0)
        (ψa : GaussianChar a) (ψb : GaussianChar b),
        gIsPrimitive ψa → ¬ (a ∣ b) →
        (∀ z : GaussianInt, IsCoprime z (a * b) → gCharEval ψa z * gCharEval ψb z = 1) → False := by
      intro a b ha hb ψa ψb hprima hnab htriv
      let e : GaussianInt := primary (EuclideanDomain.gcd a b)
      have hgcd_ne : EuclideanDomain.gcd a b ≠ 0 :=
        fun h0 => ha (EuclideanDomain.gcd_eq_zero_iff.1 h0).1
      have he_prim : IsPrimary e := isPrimary_primary hgcd_ne
      have hea : e ∣ a := (primary_associated _).dvd_iff_dvd_left.2 (EuclideanDomain.gcd_dvd_left a b)
      have heb : e ∣ b := (primary_associated _).dvd_iff_dvd_left.2 (EuclideanDomain.gcd_dvd_right a b)
      have hne_ea : e ≠ a := fun h => hnab (h ▸ heb)
      have hnot_fac : ¬ gFactorsThrough ψa e := fun hfac =>
        hne_ea (hprima.2 e (mem_gDivisors.2 ⟨ha, he_prim, hea⟩) hfac)
      rw [gFactorsThrough_iff_ker ha hea] at hnot_fac
      push Not at hnot_fac
      rcases hnot_fac with ⟨u, hu_ker, hu_ne⟩
      rcases gModMk_surjective a (u : GMod a) with ⟨x, hx⟩
      have hx_cop_a : IsCoprime x a := isUnit_gModMk_iff.1 (hx ▸ u.isUnit)
      have hmk_e : gModMk e x = 1 := by
        have h1 : gModMap hea (u : GMod a) = 1 := by
          have := congrArg Units.val hu_ker
          simpa using this
        rw [← hx, gModMap_mk] at h1
        exact h1
      have he_dvd : e ∣ x - 1 := gModMk_eq_iff.1 (by rw [hmk_e, map_one])
      rcases he_dvd with ⟨t, ht⟩
      rcases (primary_associated (EuclideanDomain.gcd a b)) with ⟨u0, hu0⟩
      -- hu0 : e * u0 = gcd a b, so e = gcd a b * u0⁻¹
      have he_eq_gcd : e = EuclideanDomain.gcd a b * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) := by
        calc e = e * ((u0 : GaussianInt) * ((u0⁻¹ : GaussianIntˣ) : GaussianInt)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = (e * (u0 : GaussianInt)) * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) := by ring
          _ = EuclideanDomain.gcd a b * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) := by rw [hu0]
      have hbez : EuclideanDomain.gcd a b =
          a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
        EuclideanDomain.gcd_eq_gcd_ab a b
      let z0 : GaussianInt :=
        1 + t * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) * (b * EuclideanDomain.gcdB a b)
      have hz0_mod_a : a ∣ z0 - x := by
        have h1 : z0 - x =
            - (t * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) * (a * EuclideanDomain.gcdA a b)) := by
          have hmul : e = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) *
              ((u0⁻¹ : GaussianIntˣ) : GaussianInt) := by
            rw [← hbez]; exact he_eq_gcd
          have hx_eq : x = 1 + e * t := by linear_combination ht
          dsimp [z0]
          rw [hx_eq, hmul]; ring
        rw [h1]
        exact dvd_neg.2 ⟨t * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA a b, by ring⟩
      have hz0_mod_b : b ∣ z0 - 1 := by
        have : z0 - 1 = b * (t * ((u0⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB a b) := by
          dsimp [z0]; ring
        rw [this]; exact dvd_mul_right b _
      have hz0_cop_a : IsCoprime z0 a := by
        rw [← isUnit_gModMk_iff, gModMk_eq_iff.2 hz0_mod_a, isUnit_gModMk_iff]
        exact hx_cop_a
      have hz0_cop_b : IsCoprime z0 b := by
        rw [← isUnit_gModMk_iff, gModMk_eq_iff.2 hz0_mod_b, map_one]
        exact isUnit_one
      have hz0_cop_ab : IsCoprime z0 (a * b) := hz0_cop_a.mul_right hz0_cop_b
      have hψb_one : gCharEval ψb z0 = 1 := by
        unfold gCharEval
        rw [gModMk_eq_iff.2 hz0_mod_b, map_one, map_one]
      have hψa_eq : gCharEval ψa z0 = ψa (u : GMod a) := by
        unfold gCharEval
        rw [gModMk_eq_iff.2 hz0_mod_a, hx]
      have h1 := htriv z0 hz0_cop_ab
      rw [hψb_one, mul_one, hψa_eq] at h1
      exact hu_ne h1
    have htriv_all : ∀ z : GaussianInt, IsCoprime z (d1 * d2) →
        gCharEval χ1 z * gCharEval χ2 z = 1 := by
      intro z hz
      have hzD : IsCoprime z D := by
        rcases primary_associated (d1 * d2) with ⟨u, hu⟩
        rw [← hu] at hz
        exact hz.of_mul_right_left
      have h1 := congrArg (fun f : GaussianChar D => gCharEval f z) hprod
      have hLHS : gCharEval (gChangeLevel hd1D χ1 * gChangeLevel hd2D χ2) z =
          gCharEval χ1 z * gCharEval χ2 z := by
        change (gChangeLevel hd1D χ1 * gChangeLevel hd2D χ2) (gModMk D z) = _
        rw [MulChar.mul_apply]
        change gCharEval (gChangeLevel hd1D χ1) z * gCharEval (gChangeLevel hd2D χ2) z = _
        rw [gChangeLevel_eval_of_isCoprime hd1D χ1 hzD, gChangeLevel_eval_of_isCoprime hd2D χ2 hzD]
      have hRHS : gCharEval (1 : GaussianChar D) z = 1 :=
        MulChar.one_apply (isUnit_gModMk_iff.2 hzD)
      rw [hLHS, hRHS] at h1
      exact h1
    rcases hnot_both with h1 | h2
    · exact haux d1 d2 hd1 hd2 χ1 χ2 hprim1 h1 htriv_all
    · exact haux d2 d1 hd2 hd1 χ2 χ1 hprim2 h2 fun z hz => by
        rw [mul_comm]; exact htriv_all z (mul_comm d2 d1 ▸ hz)

/-- Core disk bound for `regularizedZetaProduct (chi4.LFunction * P)` on `Metric.closedBall 2 (5/4)`. -/
private lemma gZeta_regularized_bound {P : ℂ → ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ B) :
    let Q : ℂ → ℂ := fun s => chi4.LFunction s * P s
    let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Q
    DiffContOnCl ℂ H (Metric.ball 2 (5 / 4 : ℝ)) ∧
      ∀ s ∈ Metric.sphere (2 : ℂ) (5 / 4 : ℝ), ‖H s‖ ≤ 2000 * B := by
  intro Q H
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableOn.mul hP
  have hball_sub_re : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), (1 / 2 : ℝ) < s.re := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ 11 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist]
  have h54_sub_118 : Metric.closedBall (2 : ℂ) (5 / 4 : ℝ) ⊆ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h118_sub_74 : Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) ⊆ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 / 2 < s.re} := by
    have hs1 : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re} by norm_num)
    have hd := (Complex.differentiableOn_dslope hs1).2 hQ_diff
    have hz : DifferentiableOn ℂ OAI.LargePrimeGaps.zetaRegular {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => by
        change 1 / 2 < s.re at hs
        exact (OAI.LargePrimeGaps.zetaRegular_differentiableAt (by linarith only [hs])).differentiableWithinAt
    exact (hz.mul hQ_diff).add hd
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    exact hH_diff.mono fun s hs => hball_sub_re s (h54_sub_118 hs)
  · intro s hs
    have hs_cb : s ∈ Metric.closedBall (2 : ℂ) (5 / 4 : ℝ) := Metric.sphere_subset_closedBall hs
    have hs_118 : s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) := h54_sub_118 hs_cb
    have hs_74 : s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) := h118_sub_74 hs_118
    have hs_dist2 : ‖s - 2‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hs_dist1 : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have htri := norm_add_le (s - 1) (-1 : ℂ)
      rw [show (s - 1) + (-1 : ℂ) = s - 2 by ring, norm_neg, norm_one] at htri
      linarith only [htri, hs_dist2]
    have hs1 : s ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hs_dist1; norm_num at hs_dist1
    have h1_118 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) := by
      norm_num [Metric.mem_closedBall, dist_eq_norm]
    have hchi_s : ‖chi4.LFunction s‖ ≤ 80 := by
      have := OAI.LargePrimeGaps.LFunction_norm_polynomial chi4_ne_one hs_74
      norm_num at this; exact this
    have hchi_1 : ‖chi4.LFunction 1‖ ≤ 80 := by
      have := OAI.LargePrimeGaps.LFunction_norm_polynomial chi4_ne_one (h118_sub_74 h1_118)
      norm_num at this; exact this
    have hQs : ‖Q s‖ ≤ 80 * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul hchi_s (hb s hs_118) (norm_nonneg _) (by norm_num)
    have hQ1 : ‖Q 1‖ ≤ 80 * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul hchi_1 (hb 1 h1_118) (norm_nonneg _) (by norm_num)
    have hzeta : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ 17 :=
      OAI.LargePrimeGaps.zetaRegular_norm_le_seventeen hs_74
    have hdslope : ‖dslope Q 1 s‖ ≤ 640 * B := by
      rw [dslope_of_ne Q hs1, slope_def_field, norm_div]
      calc ‖Q s - Q 1‖ / ‖s - 1‖
          ≤ (‖Q s‖ + ‖Q 1‖) / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hs_dist1
        _ ≤ (80 * B + 80 * B) / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hQs, hQ1]) (by norm_num)
        _ = 640 * B := by ring
    dsimp [H, OAI.LargePrimeGaps.regularizedZetaProduct]
    calc ‖OAI.LargePrimeGaps.zetaRegular s * Q s + dslope Q 1 s‖
        ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ * ‖Q s‖ + ‖dslope Q 1 s‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 17 * (80 * B) + 640 * B :=
          (add_le_add (mul_le_mul hzeta hQs (norm_nonneg _) (by norm_num)) hdslope)
      _ = 2000 * B := by ring

set_option maxHeartbeats 600000 in
/-- Master residue lower bound for `gZeta * P = exp(LSeries b)` with `P(β) ≥ 0`. -/
private lemma gZeta_master_residue_lower {P : ℂ → ℂ} {b : ℕ → ℂ} {A Q β β0 η : ℝ}
    (hβ0_neg : ∀ x : ℝ, β0 ≤ x → x < 1 → (gZeta (x : ℂ)).im = 0 ∧ (gZeta (x : ℂ)).re < 0)
    (hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re})
    (hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A * Q ^ 2)
    (hP_im : ∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0)
    (hF_exp : ∀ s : ℂ, 1 < s.re → gZeta s * P s = Complex.exp (LSeries b s))
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 20 * (2000 * A) ≤ Q)
    (hβ_lo : max (7 / 8 : ℝ) β0 ≤ β) (hβ_lt1 : β < 1) (hβη : 50 * (1 - β) ≤ η)
    (hPβ : 0 ≤ (P (β : ℂ)).re) :
    ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ (chi4.LFunction 1).re * (P 1).re := by
  have hchi4_im : (chi4.LFunction 1).im = 0 := chi4_LFunction_one_pos.2
  let R0 : ℝ := (chi4.LFunction 1).re
  let Qfun : ℂ → ℂ := fun s => chi4.LFunction s * P s
  let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Qfun
  let R : ℝ := R0 * (P 1).re
  have hQ1_eq : Qfun 1 = (R : ℂ) := by
    have hc : chi4.LFunction 1 = ((chi4.LFunction 1).re : ℂ) :=
      Complex.ext rfl (by simp [hchi4_im])
    have hp_im1 : (P 1).im = 0 := by simpa using hP_im 1 (by norm_num)
    have hp : P 1 = ((P 1).re : ℂ) := Complex.ext rfl (by simp [hp_im1])
    dsimp [Qfun, R, R0]
    rw [Complex.ofReal_mul, ← hc, ← hp]
  have hH_bnd := gZeta_regularized_bound hP_diff (by positivity : 0 ≤ A * Q ^ 2) hP_bnd
  have ha_bnd : ∀ n : ℕ, |OAI.LargePrimeGaps.signedTaylorCoeff H n| ≤
      ((2000 * A) * Q ^ 2) / (5 / 4 : ℝ) ^ n := by
    intro n
    have h := OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
      (by norm_num : (0 : ℝ) < 5 / 4) hH_bnd.1 hH_bnd.2 n
    simpa only [mul_assoc] using h
  open scoped ComplexOrder in
  have hb_co : ∀ n : ℕ, 0 ≤ b n := fun n => Complex.nonneg_iff.2 ⟨(hb_nn n).1, (hb_nn n).2.symm⟩
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_co hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show H s = riemannZeta s * Qfun s - Qfun 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hQ1_eq]
    have hmul : riemannZeta s * Qfun s = gZeta s * P s := by dsimp [Qfun, gZeta]; ring
    rw [hmul, hF_exp s hs]
  have hP_pole_an : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) / (s - 1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  have ha0 : 1 - R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H 0 := by
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hH_ev.self_of_nhds]
    simp only [show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.sub_re, Complex.ofReal_re]
    linarith only [hexp_ge.1.1]
  have ha_ge : ∀ n : ℕ, -R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H n := by
    intro n
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff H n =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1)) n := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hH_ev.iteratedDeriv_eq]
    have hexp_an : AnalyticAt ℂ (fun s => Complex.exp (LSeries b s)) 2 := hG_an.cexp
    rw [heq, OAI.LargePrimeGaps.signedTaylorCoeff_sub hexp_an hP_pole_an,
      OAI.LargePrimeGaps.signedTaylorCoeff_pole]
    have hnn : 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) n :=
      (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_co hb_absc n).trans (hexp_ge.2.2 n)
    linarith only [hnn]
  let z : ℝ := 2 - β
  have hz1 : 1 < z := by dsimp [z]; linarith only [hβ_lt1]
  have hz98 : z ≤ 9 / 8 := by dsimp [z]; linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]
  have hz_sub : z - 1 = 1 - β := by dsimp [z]; ring
  have hsum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum hH_bnd.1.differentiableOn
    (z := z) (by rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz98])
  have hval : ∑' n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff H n * z ^ n ≤ R / (z - 1) := by
    rw [hsum.tsum_eq, show (2 - z : ℝ) = β by dsimp [z]; ring]
    have hβ0' : 0 < (β : ℂ).re := by simp; linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]
    have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    have hreg_eq : OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ) =
        riemannZeta (β : ℂ) * Qfun (β : ℂ) - Qfun 1 / ((β : ℂ) - 1) :=
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hβ0' hβ1'
    change (OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ)).re ≤ R / (z - 1)
    rw [hreg_eq, hQ1_eq]
    have hgz_re := hβ0_neg β ((le_max_right (7 / 8 : ℝ) β0).trans hβ_lo) hβ_lt1
    have hprod_re : (riemannZeta (β : ℂ) * Qfun (β : ℂ)).re ≤ 0 := by
      have hmul : riemannZeta (β : ℂ) * Qfun (β : ℂ) = gZeta (β : ℂ) * P (β : ℂ) := by
        dsimp [Qfun, gZeta]; ring
      rw [hmul, Complex.mul_re, hgz_re.1, hP_im β (by linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]),
        mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hgz_re.2.le hPβ
    have hpole_re : ((R : ℂ) / ((β : ℂ) - 1)).re = - (R / (z - 1)) := by
      have : (R : ℂ) / ((β : ℂ) - 1) = ((-(R / (z - 1)) : ℝ) : ℂ) := by
        rw [hz_sub]; push_cast
        have hne : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hβ1'
        have hne' : (1 : ℂ) - (β : ℂ) ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, hpole_re]
    linarith only [hprod_re]
  have hres := residue_polynomial_lower_5_4 (ε := η) (by positivity : 0 ≤ 2000 * A) hQ hQA hz1 hz98
    (by rw [hz_sub]; exact hβη) ha_bnd ha0 ha_ge hval
  simpa only [hz_sub, z, R, R0] using hres

/-- Eventual Estermann–Siegel lower bound for primitive even quadratic Hecke characters. -/
private lemma gLFunction_quadratic_siegel_eventual {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c Q0 : ℝ, 0 < c ∧ 2 ≤ Q0 ∧
      ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
        gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → χ ^ 2 = 1 →
        Q0 ≤ (gnorm d : ℝ) →
        c * (gnorm d : ℝ) ^ (-ε) ≤ ‖gLFunction χ 1‖ := by
  have hchi4_pos : 0 < (chi4.LFunction 1).re := chi4_LFunction_one_pos.1
  let R0 : ℝ := (chi4.LFunction 1).re
  obtain ⟨β0, _hβ0_99, hβ0_lt1, hβ0_neg⟩ := gZeta_re_neg_near_one
  let β_cut : ℝ := max (max (7 / 8 : ℝ) β0) (1 - ε / 100)
  have hβ_cut_lt1 : β_cut < 1 := max_lt (max_lt (by norm_num) hβ0_lt1) (by linarith only [hε])
  by_cases hex : ∃ (d0 : GaussianInt) (_hp0 : IsPrimary d0) (χ0 : GaussianChar d0),
      gIsPrimitive χ0 ∧ IsEvenChar χ0 ∧ χ0 ≠ 1 ∧ χ0 ^ 2 = 1 ∧
      ∃ β : ℝ, β_cut ≤ β ∧ β < 1 ∧ gLFunction χ0 (β : ℂ) = 0
  · -- Case 1: Exceptional zero β of χ0 mod d0 exists; use biquadratic product
    rcases hex with ⟨d0, hp0, χ0, hprim0, he0, hχ0, hχ0_sq, β, hβ_lo, hβ_lt1, hχ0_zero⟩
    have hd0 : d0 ≠ 0 := isPrimary_ne_zero hp0
    obtain ⟨Ksp, hKsp_pos, hKsp⟩ := gLFunction_norm_small_power (ε := ε / 4)
      (by linarith only [hε]) (by linarith only [hε1])
    let A1 : ℝ := (640 : ℝ) ^ 3 * (gnorm d0 : ℝ)
    let Q0 : ℝ := max (max (2 : ℝ) (20 * (2000 * A1))) ((gnorm d0 : ℝ) + 1)
    let Cdiv : ℝ := R0 * (‖gLFunction χ0 1‖ + 1) * (Ksp * (9 * (gnorm d0 : ℝ)) ^ (ε / 2))
    let c : ℝ := ((1 - β) / (2 * (2 - β))) / Cdiv
    have hd0_pos : (0 : ℝ) < gnorm d0 := by exact_mod_cast (gnorm_pos_iff d0).2 hd0
    have hCdiv_pos : 0 < Cdiv := by dsimp [Cdiv]; positivity
    have hc_pos : 0 < c := by
      have h1 : 0 < 1 - β := by linarith only [hβ_lt1]
      have h2 : 0 < 2 - β := by linarith only [hβ_lt1]
      dsimp [c]; positivity
    refine ⟨c, Q0, hc_pos, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
    intro d hp χ hprim he hχ hχ_sq hd_ge
    have hd : d ≠ 0 := isPrimary_ne_zero hp
    have hd_gt_d0 : (gnorm d0 : ℝ) < (gnorm d : ℝ) := by
      have h := (le_max_right _ _).trans hd_ge
      linarith only [h]
    have hd_ne_d0 : d0 ≠ d := fun h => by rw [h] at hd_gt_d0; exact lt_irrefl _ hd_gt_d0
    have hd_ge2 : (2 : ℝ) ≤ gnorm d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd_ge
    have hd_geQA : 20 * (2000 * A1) ≤ (gnorm d : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hd_ge
    let D : GaussianInt := primary (d0 * d)
    have hD_ne : D ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hd0 hd))
    have hd0D : d0 ∣ D := (primary_associated _).dvd_iff_dvd_right.2 (dvd_mul_right d0 d)
    have hdD : d ∣ D := (primary_associated _).dvd_iff_dvd_right.2 (dvd_mul_left d d0)
    let ψ12 : GaussianChar D := gChangeLevel hd0D χ0 * gChangeLevel hdD χ
    have hψ12_ne1 : ψ12 ≠ 1 :=
      gProdChar_ne_one hp0 hp hprim0 hprim (Or.inl hd_ne_d0) hχ_sq
    have hψ12_even : IsEvenChar ψ12 :=
      isEvenChar_mul ((gChangeLevel_isEven_iff hd0D χ0).2 he0) ((gChangeLevel_isEven_iff hdD χ).2 he)
    have hψ12_sq : ψ12 ^ 2 = 1 := by
      dsimp [ψ12]
      rw [mul_pow]
      have h1 : gChangeLevel hd0D χ0 ^ 2 = 1 := by
        ext u
        rw [sq, MulChar.mul_apply, gChangeLevel_apply_of_isUnit hd0D χ0 u.isUnit, MulChar.one_apply u.isUnit]
        have hu' : IsUnit (gModMap hd0D (u : GMod D)) := (Units.map (gModMap hd0D).toMonoidHom u).isUnit
        have := congrArg (fun f : GaussianChar d0 => f (gModMap hd0D (u : GMod D))) hχ0_sq
        simpa [sq, MulChar.mul_apply, MulChar.one_apply hu'] using this
      have h2 : gChangeLevel hdD χ ^ 2 = 1 := by
        ext u
        rw [sq, MulChar.mul_apply, gChangeLevel_apply_of_isUnit hdD χ u.isUnit, MulChar.one_apply u.isUnit]
        have hu' : IsUnit (gModMap hdD (u : GMod D)) := (Units.map (gModMap hdD).toMonoidHom u).isUnit
        have := congrArg (fun f : GaussianChar d => f (gModMap hdD (u : GMod D))) hχ_sq
        simpa [sq, MulChar.mul_apply, MulChar.one_apply hu'] using this
      rw [h1, h2, one_mul]
    have hgnD : gnorm D = gnorm d0 * gnorm d := by dsimp [D]; rw [gnorm_primary, gnorm_mul]
    let P : ℂ → ℂ := fun s => gLFunction χ0 s * gLFunction χ s * gLFunction ψ12 s
    let b : ℕ → ℂ := fun n =>
      gLogCoeff (1 : GaussianChar 1) n + gLogCoeff χ0 n + gLogCoeff χ n + gLogCoeff ψ12 n
    have hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re} := by
      intro s hs
      exact (((gLFunction_differentiableAt hd0 he0 hχ0 hs).mul
        (gLFunction_differentiableAt hd he hχ hs)).mul
        (gLFunction_differentiableAt hD_ne hψ12_even hψ12_ne1 hs)).differentiableWithinAt
    have hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A1 * (gnorm d : ℝ) ^ 2 := by
      intro s hs
      dsimp [P]
      rw [norm_mul, norm_mul]
      have h0 := gLFunction_norm_closedBall hd0 he0 hχ0 hs
      have h1 := gLFunction_norm_closedBall hd he hχ hs
      have h2 := gLFunction_norm_closedBall hD_ne hψ12_even hψ12_ne1 hs
      rw [hgnD, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at h2
      have hmul : ‖gLFunction χ0 s‖ * ‖gLFunction χ s‖ * ‖gLFunction ψ12 s‖ ≤
          (640 * Real.sqrt (gnorm d0 : ℝ)) * (640 * Real.sqrt (gnorm d : ℝ)) *
            (640 * (Real.sqrt (gnorm d0 : ℝ) * Real.sqrt (gnorm d : ℝ))) :=
        mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _) (by positivity)
      refine hmul.trans ?_
      have hs0 : Real.sqrt (gnorm d0 : ℝ) * Real.sqrt (gnorm d0 : ℝ) = (gnorm d0 : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hs1 : Real.sqrt (gnorm d : ℝ) * Real.sqrt (gnorm d : ℝ) = (gnorm d : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have heq : (640 * Real.sqrt (gnorm d0 : ℝ)) * (640 * Real.sqrt (gnorm d : ℝ)) *
            (640 * (Real.sqrt (gnorm d0 : ℝ) * Real.sqrt (gnorm d : ℝ))) =
          A1 * (gnorm d : ℝ) := by
        dsimp [A1]
        calc (640 * Real.sqrt (gnorm d0 : ℝ)) * (640 * Real.sqrt (gnorm d : ℝ)) *
              (640 * (Real.sqrt (gnorm d0 : ℝ) * Real.sqrt (gnorm d : ℝ)))
            = 640 ^ 3 * (Real.sqrt (gnorm d0 : ℝ) * Real.sqrt (gnorm d0 : ℝ)) *
              (Real.sqrt (gnorm d : ℝ) * Real.sqrt (gnorm d : ℝ)) := by ring
          _ = 640 ^ 3 * (gnorm d0 : ℝ) * (gnorm d : ℝ) := by rw [hs0, hs1]
      rw [heq]
      have hA1_nn : 0 ≤ A1 := by dsimp [A1]; positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hd_ge2]) hA1_nn
    have hP_im : ∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0 := by
      intro x hx
      dsimp [P]
      have i0 := gLFunction_im_zero_of_quadratic hd0 he0 hχ0 hχ0_sq hx
      have i1 := gLFunction_im_zero_of_quadratic hd he hχ hχ_sq hx
      have i2 := gLFunction_im_zero_of_quadratic hD_ne hψ12_even hψ12_ne1 hψ12_sq hx
      simp [Complex.mul_im, i0, i1, i2]
    have hF_exp : ∀ s : ℂ, 1 < s.re → gZeta s * P s = Complex.exp (LSeries b s) := by
      intro s hs
      dsimp [P]
      rw [← LSeries_gRepCount_eq_gZeta hs,
        show (fun n => (gRepCount n : ℂ)) = gDirCoeff (1 : GaussianChar 1) from
          funext fun n => (gDirCoeff_one_modOne n).symm,
        gLFunction_eq_LSeries hd0 hs, gLFunction_eq_LSeries hd hs, gLFunction_eq_LSeries hD_ne hs,
        LSeries_gDirCoeff_eq_exp_gLogCoeff one_ne_zero isEvenChar_one hs,
        LSeries_gDirCoeff_eq_exp_gLogCoeff hd0 he0 hs,
        LSeries_gDirCoeff_eq_exp_gLogCoeff hd he hs,
        LSeries_gDirCoeff_eq_exp_gLogCoeff hD_ne hψ12_even hs]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have s1 := LSeriesSummable_gLogCoeff one_ne_zero (1 : GaussianChar 1) hs
      have s2 := LSeriesSummable_gLogCoeff hd0 χ0 hs
      have s3 := LSeriesSummable_gLogCoeff hd χ hs
      have s4 := LSeriesSummable_gLogCoeff hD_ne ψ12 hs
      have h12 := (LSeries_add s1 s2).symm
      have h123 := (LSeries_add (s1.add s2) s3).symm
      have h1234 := (LSeries_add ((s1.add s2).add s3) s4).symm
      rw [← add_assoc, ← add_assoc]
      calc LSeries (gLogCoeff (1 : GaussianChar 1)) s + LSeries (gLogCoeff χ0) s +
              LSeries (gLogCoeff χ) s + LSeries (gLogCoeff ψ12) s
          = LSeries (gLogCoeff (1 : GaussianChar 1) + gLogCoeff χ0) s +
              LSeries (gLogCoeff χ) s + LSeries (gLogCoeff ψ12) s := by rw [h12]
        _ = LSeries (gLogCoeff (1 : GaussianChar 1) + gLogCoeff χ0 + gLogCoeff χ) s +
              LSeries (gLogCoeff ψ12) s := by rw [h123]
        _ = LSeries b s := h1234
    have hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0 := by
      intro n
      by_cases hn : n ≤ 1
      · have h0 : b n = 0 := by simp [b, gLogCoeff, hn]
        simp [h0]
      · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hb_eq : b n = (gPrimeCoeff (1 : GaussianChar 1) n + gPrimeCoeff χ0 n +
            gPrimeCoeff χ n + gPrimeCoeff ψ12 n) / (Real.log (n : ℝ) : ℂ) := by
          dsimp only [b, gLogCoeff]
          simp only [ite_eq_right hn]
          rw [← add_div, ← add_div, ← add_div]
        rw [hb_eq]
        unfold gPrimeCoeff
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
        have hsum_nn : ∀ z ∈ gPrimaryNormSet n,
            0 ≤ ((gLambda z : ℂ) * gCharEval (1 : GaussianChar 1) z +
              (gLambda z : ℂ) * gCharEval χ0 z +
              (gLambda z : ℂ) * gCharEval χ z +
              (gLambda z : ℂ) * gCharEval ψ12 z).re ∧
            ((gLambda z : ℂ) * gCharEval (1 : GaussianChar 1) z +
              (gLambda z : ℂ) * gCharEval χ0 z +
              (gLambda z : ℂ) * gCharEval χ z +
              (gLambda z : ℂ) * gCharEval ψ12 z).im = 0 := by
          intro z _
          have h1 : gCharEval (1 : GaussianChar 1) z = 1 := by
            unfold gCharEval
            have := gMod_subsingleton_of_isUnit isUnit_one
            rw [Subsingleton.elim (gModMk 1 z) 1]
            exact MulChar.one_apply isUnit_one
          rw [h1, mul_one, show (gLambda z : ℂ) + (gLambda z : ℂ) * gCharEval χ0 z +
              (gLambda z : ℂ) * gCharEval χ z + (gLambda z : ℂ) * gCharEval ψ12 z =
              (gLambda z : ℂ) * (1 + gCharEval χ0 z + gCharEval χ z + gCharEval ψ12 z) by ring]
          have hfac : 0 ≤ (1 + gCharEval χ0 z + gCharEval χ z + gCharEval ψ12 z).re ∧
              (1 + gCharEval χ0 z + gCharEval χ z + gCharEval ψ12 z).im = 0 := by
            by_cases hcop : IsCoprime z D
            · have hψ_eval : gCharEval ψ12 z = gCharEval χ0 z * gCharEval χ z := by
                change (gChangeLevel hd0D χ0 * gChangeLevel hdD χ) (gModMk D z) = _
                rw [MulChar.mul_apply]
                change gCharEval (gChangeLevel hd0D χ0) z * gCharEval (gChangeLevel hdD χ) z = _
                rw [gChangeLevel_eval_of_isCoprime hd0D χ0 hcop, gChangeLevel_eval_of_isCoprime hdD χ hcop]
              rw [hψ_eval]
              unfold gCharEval
              rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ0_sq (gModMk d0 z) with ha | ha | ha <;>
                rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ_sq (gModMk d z) with hb | hb | hb <;>
                simp [ha, hb] <;> norm_num
            · have hψ_zero : gCharEval ψ12 z = 0 := gCharEval_eq_zero_of_not_isCoprime ψ12 hcop
              have hnot_both : ¬ IsCoprime z d0 ∨ ¬ IsCoprime z d := by
                by_contra h
                push Not at h
                have hz_mul : IsCoprime z (d0 * d) := h.1.mul_right h.2
                rcases primary_associated (d0 * d) with ⟨u, hu⟩
                rw [← hu] at hz_mul
                exact hcop hz_mul.of_mul_right_left
              rw [hψ_zero, add_zero]
              rcases hnot_both with h0' | h1'
              · rw [gCharEval_eq_zero_of_not_isCoprime χ0 h0', add_zero]
                unfold gCharEval
                rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ_sq (gModMk d z) with hb | hb | hb <;> simp [hb]
              · rw [gCharEval_eq_zero_of_not_isCoprime χ h1', add_zero]
                unfold gCharEval
                rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ0_sq (gModMk d0 z) with ha | ha | ha <;> simp [ha]
          rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, zero_mul, add_zero, hfac.2, mul_zero]
          exact ⟨mul_nonneg (gLambda_nonneg z) hfac.1, rfl⟩
        rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => (hsum_nn z hz).1), ?_⟩
        rw [Finset.sum_eq_zero fun z hz => (hsum_nn z hz).2, mul_zero]
    have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
      have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
        refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
        exact (((LSeriesSummable_gLogCoeff one_ne_zero (1 : GaussianChar 1) hs).add
          (LSeriesSummable_gLogCoeff hd0 χ0 hs)).add
          (LSeriesSummable_gLogCoeff hd χ hs)).add
          (LSeriesSummable_gLogCoeff hD_ne ψ12 hs)
      exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
    have hPβ : 0 ≤ (P (β : ℂ)).re := by
      dsimp [P]; rw [hχ0_zero, zero_mul, zero_mul, Complex.zero_re]
    have hβ_lo' : max (7 / 8 : ℝ) β0 ≤ β := (le_max_left _ _).trans hβ_lo
    have hβε' : 50 * (1 - β) ≤ ε / 2 := by
      have : 1 - ε / 100 ≤ β := (le_max_right _ _).trans hβ_lo
      linarith only [this]
    have hres := gZeta_master_residue_lower hβ0_neg hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc
      (by dsimp [A1]; positivity) hd_ge2 hd_geQA hβ_lo' hβ_lt1 hβε' hPβ
    have hψ12_bnd : ‖gLFunction ψ12 1‖ ≤ Ksp * (9 * (gnorm d0 : ℝ)) ^ (ε / 2) * (gnorm d : ℝ) ^ (ε / 2) := by
      have h1 := hKsp D hD_ne ψ12 hψ12_even hψ12_ne1 1 (by simp; linarith only [hε])
      rw [norm_one, show (1 + 2 : ℝ) ^ 2 = 9 by norm_num, hgnD, Nat.cast_mul,
        show 2 * (ε / 4) = ε / 2 by ring,
        show (gnorm d0 : ℝ) * (gnorm d : ℝ) * 9 = (9 * (gnorm d0 : ℝ)) * (gnorm d : ℝ) by ring,
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← mul_assoc] at h1
      exact h1
    have hP1_le : R0 * (P 1).re ≤ Cdiv * (gnorm d : ℝ) ^ (ε / 2) * ‖gLFunction χ 1‖ := by
      have hre_le : (P 1).re ≤ ‖P 1‖ := Complex.re_le_norm _
      have hP1_norm : ‖P 1‖ = ‖gLFunction χ0 1‖ * ‖gLFunction χ 1‖ * ‖gLFunction ψ12 1‖ := by
        dsimp [P]; rw [norm_mul, norm_mul]
      calc R0 * (P 1).re
          ≤ R0 * (‖gLFunction χ0 1‖ * ‖gLFunction χ 1‖ * ‖gLFunction ψ12 1‖) := by
            rw [← hP1_norm]; exact mul_le_mul_of_nonneg_left hre_le hchi4_pos.le
        _ ≤ R0 * ((‖gLFunction χ0 1‖ + 1) * ‖gLFunction χ 1‖ *
              (Ksp * (9 * (gnorm d0 : ℝ)) ^ (ε / 2) * (gnorm d : ℝ) ^ (ε / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hchi4_pos.le
            refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _))
              hψ12_bnd (norm_nonneg _) (by positivity)
        _ = Cdiv * (gnorm d : ℝ) ^ (ε / 2) * ‖gLFunction χ 1‖ := by dsimp [Cdiv]; ring
    have hnd_pos : (0 : ℝ) < gnorm d := by linarith only [hd_ge2]
    have hcomb := hres.trans hP1_le
    calc c * (gnorm d : ℝ) ^ (-ε)
        = (((1 - β) / (2 * (2 - β))) * (gnorm d : ℝ) ^ (-(ε / 2))) /
            (Cdiv * (gnorm d : ℝ) ^ (ε / 2)) := by
          have hrpow : (gnorm d : ℝ) ^ (-ε) = (gnorm d : ℝ) ^ (-(ε / 2)) / (gnorm d : ℝ) ^ (ε / 2) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hnd_pos.le, ← Real.rpow_add hnd_pos]
            congr 1; ring
          dsimp only [c]
          rw [hrpow]; ring
      _ ≤ (Cdiv * (gnorm d : ℝ) ^ (ε / 2) * ‖gLFunction χ 1‖) / (Cdiv * (gnorm d : ℝ) ^ (ε / 2)) :=
          div_le_div_of_nonneg_right hcomb (by positivity)
      _ = ‖gLFunction χ 1‖ := mul_div_cancel_left₀ _ (by positivity)
  · -- Case 2: No primitive even quadratic character has a real zero in [β_cut, 1)
    push Not at hex
    let A2 : ℝ := 640
    let Q0 : ℝ := max (2 : ℝ) (20 * (2000 * A2))
    let c : ℝ := ((1 - β_cut) / (2 * (2 - β_cut))) / R0
    have hc_pos : 0 < c := by
      have h1 : 0 < 1 - β_cut := by linarith only [hβ_cut_lt1]
      have h2 : 0 < 2 - β_cut := by linarith only [hβ_cut_lt1]
      dsimp [c]; positivity
    refine ⟨c, Q0, hc_pos, le_max_left _ _, ?_⟩
    intro d hp χ hprim he hχ hχ_sq hd_ge
    have hd : d ≠ 0 := isPrimary_ne_zero hp
    have hd_ge2 : (2 : ℝ) ≤ gnorm d := (le_max_left _ _).trans hd_ge
    have hd_geQA : 20 * (2000 * A2) ≤ (gnorm d : ℝ) := (le_max_right _ _).trans hd_ge
    let b : ℕ → ℂ := fun n => gLogCoeff (1 : GaussianChar 1) n + gLogCoeff χ n
    have hP_diff : DifferentiableOn ℂ (gLFunction χ) {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => (gLFunction_differentiableAt hd he hχ hs).differentiableWithinAt
    have hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ),
        ‖gLFunction χ s‖ ≤ A2 * (gnorm d : ℝ) ^ 2 := by
      intro s hs
      have h1 := gLFunction_norm_closedBall hd he hχ hs
      have hsq : Real.sqrt (gnorm d : ℝ) ≤ (gnorm d : ℝ) ^ 2 := by
        have hle1 : Real.sqrt (gnorm d : ℝ) ≤ (gnorm d : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hd_ge2], by nlinarith only [hd_ge2]⟩
        nlinarith only [hle1, hd_ge2]
      dsimp [A2]; nlinarith only [h1, hsq]
    have hP_im : ∀ x : ℝ, 1 / 2 < x → (gLFunction χ (x : ℂ)).im = 0 :=
      fun x hx => gLFunction_im_zero_of_quadratic hd he hχ hχ_sq hx
    have hF_exp : ∀ s : ℂ, 1 < s.re → gZeta s * gLFunction χ s = Complex.exp (LSeries b s) := by
      intro s hs
      rw [← LSeries_gRepCount_eq_gZeta hs,
        show (fun n => (gRepCount n : ℂ)) = gDirCoeff (1 : GaussianChar 1) from
          funext fun n => (gDirCoeff_one_modOne n).symm,
        gLFunction_eq_LSeries hd hs,
        LSeries_gDirCoeff_eq_exp_gLogCoeff one_ne_zero isEvenChar_one hs,
        LSeries_gDirCoeff_eq_exp_gLogCoeff hd he hs, ← Complex.exp_add]
      congr 1
      exact (LSeries_add (LSeriesSummable_gLogCoeff one_ne_zero (1 : GaussianChar 1) hs)
        (LSeriesSummable_gLogCoeff hd χ hs)).symm
    have hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0 := by
      intro n
      by_cases hn : n ≤ 1
      · have h0 : b n = 0 := by simp [b, gLogCoeff, hn]
        simp [h0]
      · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hb_eq : b n = (gPrimeCoeff (1 : GaussianChar 1) n + gPrimeCoeff χ n) /
            (Real.log (n : ℝ) : ℂ) := by
          dsimp only [b, gLogCoeff]
          simp only [ite_eq_right hn]
          rw [← add_div]
        rw [hb_eq]
        unfold gPrimeCoeff
        rw [← Finset.sum_add_distrib, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
        have hterm : ∀ z ∈ gPrimaryNormSet n,
            0 ≤ ((gLambda z : ℂ) * gCharEval (1 : GaussianChar 1) z + (gLambda z : ℂ) * gCharEval χ z).re ∧
            ((gLambda z : ℂ) * gCharEval (1 : GaussianChar 1) z + (gLambda z : ℂ) * gCharEval χ z).im = 0 := by
          intro z _
          have h1 : gCharEval (1 : GaussianChar 1) z = 1 := by
            unfold gCharEval
            have := gMod_subsingleton_of_isUnit isUnit_one
            rw [Subsingleton.elim (gModMk 1 z) 1]
            exact MulChar.one_apply isUnit_one
          rw [h1, mul_one, show (gLambda z : ℂ) + (gLambda z : ℂ) * gCharEval χ z =
              (gLambda z : ℂ) * (1 + gCharEval χ z) by ring]
          have hv : 0 ≤ (1 + gCharEval χ z).re ∧ (1 + gCharEval χ z).im = 0 := by
            unfold gCharEval
            rcases MulChar.isQuadratic_iff_sq_eq_one.2 hχ_sq (gModMk d z) with h | h | h <;> simp [h]
          rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, zero_mul, add_zero, hv.2, mul_zero]
          exact ⟨mul_nonneg (gLambda_nonneg z) hv.1, rfl⟩
        exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => (hterm z hz).1),
          by rw [Finset.sum_eq_zero fun z hz => (hterm z hz).2, mul_zero]⟩
    have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
      have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
        refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
        exact (LSeriesSummable_gLogCoeff one_ne_zero (1 : GaussianChar 1) hs).add
          (LSeriesSummable_gLogCoeff hd χ hs)
      exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
    have hPβ : 0 ≤ (gLFunction χ (β_cut : ℂ)).re := by
      by_contra hneg
      push Not at hneg
      have h2_pos : 0 < (gLFunction χ ((2 : ℝ) : ℂ)).re :=
        gLFunction_re_pos_of_one_lt hd he hχ_sq (by norm_num)
      have hcont : ContinuousOn (fun x : ℝ => (gLFunction χ (x : ℂ)).re) (Set.Icc β_cut 2) := by
        intro x hx
        have hx_half : (1 / 2 : ℝ) < x := by
          have : (7 / 8 : ℝ) ≤ β_cut := (le_max_left _ _).trans (le_max_left _ _)
          linarith only [this, hx.1]
        have hd_c : DifferentiableAt ℂ (gLFunction χ) (x : ℂ) :=
          gLFunction_differentiableAt hd he hχ (by simpa using hx_half)
        have hcomp : ContinuousAt (fun t : ℝ => (gLFunction χ (t : ℂ)).re) x :=
          Complex.continuous_re.continuousAt.comp (hd_c.continuousAt.comp Complex.continuous_ofReal.continuousAt)
        exact hcomp.continuousWithinAt
      have h0_mem : (0 : ℝ) ∈ Set.Icc ((gLFunction χ (β_cut : ℂ)).re) ((gLFunction χ ((2 : ℝ) : ℂ)).re) :=
        ⟨hneg.le, h2_pos.le⟩
      obtain ⟨x0, hx0_mem, hx0_zero⟩ := intermediate_value_Icc (by linarith only [hβ_cut_lt1]) hcont h0_mem
      have hx0_half : (1 / 2 : ℝ) < x0 := by
        have : (7 / 8 : ℝ) ≤ β_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith only [this, hx0_mem.1]
      have hx0_c : gLFunction χ (x0 : ℂ) = 0 :=
        Complex.ext (by simpa using hx0_zero) (by simpa using hP_im x0 hx0_half)
      rcases lt_trichotomy x0 1 with hlt | rfl | hgt
      · exact hex d hp χ hprim he hχ hχ_sq x0 hx0_mem.1 hlt hx0_c
      · exact gLFunction_ne_zero_at_one_of_quadratic hd he hχ hχ_sq (by simpa using hx0_c)
      · have hpos := gLFunction_re_pos_of_one_lt hd he hχ_sq hgt
        dsimp only at hx0_zero
        rw [hx0_zero] at hpos
        exact lt_irrefl 0 hpos
    have hβ_lo' : max (7 / 8 : ℝ) β0 ≤ β_cut := le_max_left _ _
    have hβε' : 50 * (1 - β_cut) ≤ ε / 2 := by
      have : 1 - ε / 100 ≤ β_cut := le_max_right _ _
      linarith only [this]
    have hres := gZeta_master_residue_lower hβ0_neg hP_diff hP_bnd hP_im hF_exp
      hb_nn hb_absc (by dsimp [A2]; norm_num) hd_ge2 hd_geQA hβ_lo' hβ_cut_lt1 hβε' hPβ
    have hre_le : (gLFunction χ 1).re ≤ ‖gLFunction χ 1‖ := Complex.re_le_norm _
    have hpow_le : (gnorm d : ℝ) ^ (-ε) ≤ (gnorm d : ℝ) ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hd_ge2]) (by linarith only [hε])
    calc c * (gnorm d : ℝ) ^ (-ε)
        ≤ c * (gnorm d : ℝ) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = (((1 - β_cut) / (2 * (2 - β_cut))) * (gnorm d : ℝ) ^ (-(ε / 2))) / R0 := by dsimp [c]; ring
      _ ≤ (R0 * (gLFunction χ 1).re) / R0 := div_le_div_of_nonneg_right hres hchi4_pos.le
      _ = (gLFunction χ 1).re := mul_div_cancel_left₀ _ hchi4_pos.ne'
      _ ≤ ‖gLFunction χ 1‖ := hre_le

/-- Finite positive lower bound on `‖gLFunction χ 1‖` for all quadratic even `χ ≠ 1` with `gnorm d ≤ N`. -/
private lemma gLFunction_one_finite_lower_quadratic (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), IsPrimary d → gnorm d ≤ N →
      ∀ (χ : GaussianChar d), IsEvenChar χ → χ ≠ 1 → χ ^ 2 = 1 →
        c ≤ ‖gLFunction χ 1‖ := by
  have hper_d : ∀ d ∈ gPrimaryBall N, ∃ c : ℝ, 0 < c ∧
      ∀ (χ : GaussianChar d), IsEvenChar χ → χ ≠ 1 → χ ^ 2 = 1 → c ≤ ‖gLFunction χ 1‖ := by
    intro d hd_mem
    have hd : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd_mem).1
    let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
    let S : Finset (GaussianChar d) :=
      Finset.univ.filter (fun χ : GaussianChar d => IsEvenChar χ ∧ χ ≠ 1 ∧ χ ^ 2 = 1)
    obtain ⟨c, hc, hcb⟩ := OAI.LargePrimeGaps.finite_positive_lower S (fun χ => ‖gLFunction χ 1‖)
      (fun χ hχ => by
        rcases (Finset.mem_filter.1 hχ).2 with ⟨he, hne, hsq⟩
        exact norm_pos_iff.2 (gLFunction_ne_zero_at_one_of_quadratic hd he hne hsq))
    exact ⟨c, hc, fun χ he hne hsq => hcb χ (Finset.mem_filter.2 ⟨Finset.mem_univ χ, he, hne, hsq⟩)⟩
  choose cd hcd_pos hcd_le using hper_d
  obtain ⟨c, hc, hcb⟩ := OAI.LargePrimeGaps.finite_positive_lower (gPrimaryBall N).attach
    (fun d => cd d.1 d.2) (fun d _ => hcd_pos d.1 d.2)
  refine ⟨c, hc, fun d hp hdn χ he hne hsq => ?_⟩
  have hmem : d ∈ gPrimaryBall N := mem_gPrimaryBall.2 ⟨hp, hdn⟩
  exact (hcb ⟨d, hmem⟩ (Finset.mem_attach _ _)).trans (hcd_le d hmem χ he hne hsq)

/-- **Estermann–Siegel Theorem for Gaussian Hecke L-functions**: for every `ε ∈ (0, 1]`,
there exists `c > 0` such that `‖gLFunction χ 1‖ ≥ c * (gnorm d + 1)^(-ε)` for all
primitive even quadratic nonprincipal characters `χ` modulo primary `d`. -/
theorem gLFunction_quadratic_siegel {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), IsPrimary d → ∀ (χ : GaussianChar d),
      gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 → χ ^ 2 = 1 →
        c * ((gnorm d : ℝ) + 1) ^ (-ε) ≤ ‖gLFunction χ 1‖ := by
  obtain ⟨c1, Q0, hc1_pos, _hQ0_ge2, hbig⟩ := gLFunction_quadratic_siegel_eventual hε hε1
  obtain ⟨c2, hc2_pos, hsmall⟩ := gLFunction_one_finite_lower_quadratic ⌈Q0⌉₊
  refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun d hp χ hprim he hχ hχ_sq => ?_⟩
  have hd : d ≠ 0 := isPrimary_ne_zero hp
  have hd_ge1 : (1 : ℝ) ≤ gnorm d := by exact_mod_cast (gnorm_pos_iff d).2 hd
  by_cases hQ : Q0 ≤ (gnorm d : ℝ)
  · have hpow : ((gnorm d : ℝ) + 1) ^ (-ε) ≤ (gnorm d : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hd_ge1]) (by linarith only) (by linarith only [hε])
    calc min c1 c2 * ((gnorm d : ℝ) + 1) ^ (-ε)
        ≤ c1 * ((gnorm d : ℝ) + 1) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ c1 * (gnorm d : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_left hpow hc1_pos.le
      _ ≤ ‖gLFunction χ 1‖ := hbig d hp χ hprim he hχ hχ_sq hQ
  · push Not at hQ
    have hdn : gnorm d ≤ ⌈Q0⌉₊ := by
      have : (gnorm d : ℝ) ≤ (⌈Q0⌉₊ : ℝ) := hQ.le.trans (Nat.le_ceil Q0)
      exact_mod_cast this
    have hpow : ((gnorm d : ℝ) + 1) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hd_ge1]) (by linarith only [hε])
    calc min c1 c2 * ((gnorm d : ℝ) + 1) ^ (-ε)
        ≤ min c1 c2 * 1 := mul_le_mul_of_nonneg_left hpow (lt_min hc1_pos hc2_pos).le
      _ = min c1 c2 := mul_one _
      _ ≤ c2 := min_le_right _ _
      _ ≤ ‖gLFunction χ 1‖ := hsmall d hp hdn χ he hχ hχ_sq

end

end GaussianChen
