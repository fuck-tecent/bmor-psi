import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

abbrev I : Set ℝ := Set.Icc (-1 : ℝ) 1
abbrev Field := ContinuousMap I ℝ

noncomputable def μI : Measure I :=
  ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
    (fun t => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)))

noncomputable def vI (t : I) : ℝ := (1 + t.val) / 2

noncomputable def UFun (l : ℕ) (t : I) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val

noncomputable def cf (W : I → ℝ) (l : ℕ) : ℝ := ∫ t, W t * UFun l t ∂μI

noncomputable def phi (s : ℝ) : ℝ := s + s ^ 5

noncomputable def wFun : ℝ → ℝ := Function.invFun phi

noncomputable def bFun (t : I) : ℝ :=
  if vI t = 1 then 3 else min 3 ((12 / 25 : ℝ) * vI t / (1 - vI t))

noncomputable def src (t : I) (s : ℝ) : ℝ :=
  let z := vI t * s
  let b := bFun t
  let c := max (-b) (min b z)
  let y := wFun c
  if vI t = 0 then 0 else 5 / (vI t) ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c))

noncomputable def srcDeriv (t : I) (s : ℝ) : ℝ :=
  let z := vI t * s
  let b := bFun t
  let c := max (-b) (min b z)
  let y := wFun c
  if vI t = 0 then 0 else (15 / vI t) * y ^ 2 / (1 + 5 * y ^ 4)

noncomputable def ns (W : Field) (t : I) : ℝ := src t (W t)

section Section1Slope

lemma vI_nonneg (t : I) : 0 ≤ vI t := by
  have ht := t.property.1
  unfold vI; linarith

lemma vI_le_one (t : I) : vI t ≤ 1 := by
  have ht := t.property.2
  unfold vI; linarith

lemma phi_strictMono : StrictMono phi := by
  intro a b hab
  have h5 : a ^ 5 < b ^ 5 := (show Odd (5 : ℕ) from ⟨2, by decide⟩).strictMono_pow hab
  unfold phi; linarith

lemma phi_continuous : Continuous phi := by
  unfold phi
  exact continuous_id.add (continuous_pow 5)

lemma phi_surjective : Function.Surjective phi := by
  intro c
  let M : ℝ := |c| + 1
  have hM : 0 ≤ M := by positivity
  have h1 : phi (-M) ≤ c := by
    have hM5 : 0 ≤ M ^ 5 := pow_nonneg hM 5
    have hle : -M ≤ c := by linarith [neg_abs_le c]
    unfold phi
    have hodd : (-M) ^ 5 = -(M ^ 5) := by ring
    rw [hodd]; linarith
  have h2 : c ≤ phi M := by
    have hM5 : 0 ≤ M ^ 5 := pow_nonneg hM 5
    have hle : c ≤ M := by linarith [le_abs_self c]
    unfold phi; linarith
  have hmem : c ∈ Set.Icc (phi (-M)) (phi M) := ⟨h1, h2⟩
  have hivt := intermediate_value_Icc (by linarith : -M ≤ M) phi_continuous.continuousOn hmem
  obtain ⟨x, _, hx⟩ := hivt
  exact ⟨x, hx⟩

lemma phi_wFun (c : ℝ) : phi (wFun c) = c :=
  Function.invFun_eq (phi_surjective c)

lemma wFun_phi (s : ℝ) : wFun (phi s) = s :=
  Function.leftInverse_invFun phi_strictMono.injective s

lemma wFun_strictMono : StrictMono wFun := by
  intro a b hab
  by_contra h
  push Not at h
  have hle := phi_strictMono.monotone h
  rw [phi_wFun, phi_wFun] at hle
  linarith

lemma wFun_neg (c : ℝ) : wFun (-c) = -wFun c := by
  apply phi_strictMono.injective
  rw [phi_wFun]
  unfold phi
  have h := phi_wFun c
  unfold phi at h
  linarith [show (-wFun c) ^ 5 = -(wFun c ^ 5) by ring]

lemma wFun_zero : wFun 0 = 0 := by
  have h : phi 0 = 0 := by unfold phi; norm_num
  simpa [h] using wFun_phi 0

lemma abs_wFun_add_pow (c : ℝ) : |wFun c| + |wFun c| ^ 5 = |c| := by
  rcases le_total 0 c with hc | hc
  · have hw : 0 ≤ wFun c := by rw [← wFun_zero]; exact wFun_strictMono.monotone hc
    rw [abs_of_nonneg hw, abs_of_nonneg hc]
    exact phi_wFun c
  · have hc' : 0 ≤ -c := by linarith
    have hw : 0 ≤ wFun (-c) := by rw [← wFun_zero]; exact wFun_strictMono.monotone hc'
    rw [wFun_neg] at hw
    have hw' : wFun c ≤ 0 := by linarith
    rw [abs_of_nonpos hw', abs_of_nonpos hc]
    have h := phi_wFun c
    unfold phi at h
    linarith [show (-wFun c) ^ 5 = -(wFun c ^ 5) by ring]

lemma abs_wFun_le_abs (c : ℝ) : |wFun c| ≤ |c| := by
  have h := abs_wFun_add_pow c
  have h5 : 0 ≤ |wFun c| ^ 5 := pow_nonneg (abs_nonneg _) 5
  linarith

lemma hasDerivAt_phi (s : ℝ) : HasDerivAt phi (1 + 5 * s ^ 4) s := by
  have h : HasDerivAt (fun x : ℝ => x + x ^ 5) (1 + (5 : ℕ) * s ^ (5 - 1)) s :=
    (hasDerivAt_id s).add (hasDerivAt_pow 5 s)
  unfold phi
  convert h using 1

lemma wFun_continuous : Continuous wFun := by
  let e : ℝ ≃o ℝ :=
    OrderIso.ofBijective phi ⟨phi_strictMono.injective, phi_surjective⟩
      (fun _ _ => phi_strictMono.le_iff_le)
  have hcont : Continuous e.symm := e.symm.continuous
  have heq : wFun = e.symm := by
    funext c
    apply phi_strictMono.injective
    rw [phi_wFun]
    exact (e.apply_symm_apply c).symm
  rw [heq]
  exact hcont

lemma hasDerivAt_wFun (c : ℝ) :
    HasDerivAt wFun (1 / (1 + 5 * (wFun c) ^ 4)) c := by
  have hden : 1 + 5 * (wFun c) ^ 4 ≠ 0 := by positivity
  have h := HasDerivAt.of_local_left_inverse wFun_continuous.continuousAt
    (hasDerivAt_phi (wFun c)) hden
    (Filter.Eventually.of_forall fun x => phi_wFun x)
  simpa [one_div] using h

lemma bFun_pos {t : I} (hv : 0 < vI t) : 0 < bFun t := by
  unfold bFun
  split_ifs with h1
  · norm_num
  · have hlt : vI t < 1 := lt_of_le_of_ne (vI_le_one t) h1
    have hsub : 0 < 1 - vI t := sub_pos.mpr hlt
    exact lt_min (by norm_num) (by positivity)

lemma bFun_nonneg (t : I) : 0 ≤ bFun t := by
  by_cases hv : vI t = 0
  · unfold bFun; rw [hv]; norm_num
  · exact (bFun_pos (lt_of_le_of_ne (vI_nonneg t) (Ne.symm hv))).le

lemma hasDerivAt_src (t : I) (s : ℝ) :
    HasDerivAt (src t) (srcDeriv t s) s := by
  by_cases hv0 : vI t = 0
  · have h1 : src t = fun _ => 0 := by funext x; simp [src, hv0]
    have h2 : srcDeriv t s = 0 := by simp [srcDeriv, hv0]
    rw [h1, h2]
    exact hasDerivAt_const s 0
  have hvpos : 0 < vI t := lt_of_le_of_ne (vI_nonneg t) (Ne.symm hv0)
  have hbpos : 0 < bFun t := bFun_pos hvpos
  let b := bFun t
  let f : ℝ → ℝ := fun z =>
    let c := max (-b) (min b z)
    let y := wFun c
    y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)
  have hf_deriv : ∀ z : ℝ,
      HasDerivAt f (3 * (wFun (max (-b) (min b z))) ^ 2 /
        (1 + 5 * (wFun (max (-b) (min b z))) ^ 4)) z := by
    intro z
    have hleft_b : ∀ x ≤ b, (-b ≤ x) →
        f x = (wFun x) ^ 3 := by
      intro x hxb hbx
      simp [f, min_eq_right hxb, max_eq_right hbx]
    have hge_b : ∀ x ≥ b,
        f x = (wFun b) ^ 3 + 3 * (wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4) * (x - b) := by
      intro x hbx
      have h1 : min b x = b := min_eq_left hbx
      have h2 : max (-b) b = b := max_eq_right (by linarith)
      simp [f, h1, h2]
    have hle_nb : ∀ x ≤ -b,
        f x = (wFun (-b)) ^ 3 + 3 * (wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4) * (x - (-b)) := by
      intro x hxb
      have h1 : min b x = x := min_eq_right (by linarith)
      have h2 : max (-b) x = -b := max_eq_left hxb
      simp [f, h1, h2]
    have hpow_w : ∀ x : ℝ, HasDerivAt (fun u => (wFun u) ^ 3)
        (3 * (wFun x) ^ 2 / (1 + 5 * (wFun x) ^ 4)) x := by
      intro x
      have h := (hasDerivAt_wFun x).pow 3
      convert h using 1
      ring
    have hlin : ∀ (c₀ : ℝ) (x : ℝ),
        HasDerivAt (fun u => (wFun c₀) ^ 3 + 3 * (wFun c₀) ^ 2 / (1 + 5 * (wFun c₀) ^ 4) * (u - c₀))
          (3 * (wFun c₀) ^ 2 / (1 + 5 * (wFun c₀) ^ 4)) x := by
      intro c₀ x
      have h1 : HasDerivAt (fun u : ℝ => u - c₀) (1 - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x c₀)
      have h2 : HasDerivAt (fun u : ℝ => (wFun c₀) ^ 3 +
          3 * (wFun c₀) ^ 2 / (1 + 5 * (wFun c₀) ^ 4) * (u - c₀))
          (0 + 3 * (wFun c₀) ^ 2 / (1 + 5 * (wFun c₀) ^ 4) * (1 - 0)) x :=
        (hasDerivAt_const x ((wFun c₀) ^ 3)).add (h1.const_mul _)
      convert h2 using 1
      ring
    rcases lt_trichotomy z (-b) with hlt_nb | rfl | hgt_nb
    · have h1 : min b z = z := min_eq_right (by linarith)
      have h2 : max (-b) z = -b := max_eq_left hlt_nb.le
      rw [h1, h2]
      refine (hlin (-b) z).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt_nb] with x hx
      exact hle_nb x (le_of_lt hx)
    · have h1 : min b (-b) = -b := min_eq_right (by linarith)
      have h2 : max (-b) (-b) = -b := max_self _
      rw [h1, h2]
      have hL : HasDerivWithinAt f
          (3 * (wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4)) (Set.Iic (-b)) (-b) := by
        refine (hlin (-b) (-b)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
        exact eventually_nhdsWithin_of_forall fun x hx => hle_nb x hx
      have hR : HasDerivWithinAt f
          (3 * (wFun (-b)) ^ 2 / (1 + 5 * (wFun (-b)) ^ 4)) (Set.Ici (-b)) (-b) := by
        refine (hpow_w (-b)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -b < b)),
          self_mem_nhdsWithin] with x hxb hbx
        exact hleft_b x (le_of_lt hxb) hbx
      have hU := hL.union hR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
      exact hU
    · rcases lt_trichotomy z b with hlt_b | rfl | hgt_b
      · have h1 : min b z = z := min_eq_right hlt_b.le
        have h2 : max (-b) z = z := max_eq_right hgt_nb.le
        rw [h1, h2]
        refine (hpow_w z).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt_nb hlt_b] with x hx
        exact hleft_b x (le_of_lt hx.2) (le_of_lt hx.1)
      · have h1 : min b b = b := min_self _
        have h2 : max (-b) b = b := max_eq_right (by linarith)
        rw [h1, h2]
        have hL : HasDerivWithinAt f
            (3 * (wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4)) (Set.Iic b) b := by
          refine (hpow_w b).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -b < b)),
            self_mem_nhdsWithin] with x hbx hxb
          exact hleft_b x hxb (le_of_lt hbx)
        have hR : HasDerivWithinAt f
            (3 * (wFun b) ^ 2 / (1 + 5 * (wFun b) ^ 4)) (Set.Ici b) b := by
          refine (hlin b b).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
          exact eventually_nhdsWithin_of_forall fun x hx => hge_b x hx
        have hU := hL.union hR
        rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
        exact hU
      · have h1 : min b z = b := min_eq_left hgt_b.le
        have h2 : max (-b) b = b := max_eq_right (by linarith)
        rw [h1, h2]
        refine (hlin b z).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt_b] with x hx
        exact hge_b x (le_of_lt hx)
  have hcomp : HasDerivAt (fun x : ℝ => (5 / (vI t) ^ 2) * f (vI t * x))
      ((5 / (vI t) ^ 2) *
        ((3 * (wFun (max (-b) (min b (vI t * s)))) ^ 2 /
          (1 + 5 * (wFun (max (-b) (min b (vI t * s)))) ^ 4)) * vI t)) s := by
    have hmul : HasDerivAt (fun x : ℝ => vI t * x) (vI t) s := by
      simpa using (hasDerivAt_id s).const_mul (vI t)
    exact ((hf_deriv (vI t * s)).comp s hmul).const_mul (5 / (vI t) ^ 2)
  have hfun : src t = fun x : ℝ => (5 / (vI t) ^ 2) * f (vI t * x) := by
    funext x; simp [src, f, b, hv0]
  rw [hfun]
  convert hcomp using 1
  simp only [srcDeriv, hv0, ↓reduceIte, b]
  field_simp [hv0]
  ring

lemma srcDeriv_nonneg (t : I) (s : ℝ) : 0 ≤ srcDeriv t s := by
  unfold srcDeriv
  split_ifs
  · exact le_rfl
  · have hv := vI_nonneg t
    positivity

lemma poly_pos_bound (u : ℝ) (hu : 0 ≤ u) :
    45 * u * (12 / 25 + u + u ^ 5) < 17 * (1 + u ^ 4) * (1 + 5 * u ^ 4) := by
  have h1 : 85 * u ^ 4 * (u ^ 2 - 9 / 34) ^ 2 ≥ 0 := by positivity
  have h2 : (u - 15 / 26) ^ 2 * (96 * u ^ 2 + 1440 / 13 * u + 8595 / 169) ≥ 0 := by positivity
  have h3 : (17 * (1 + u ^ 4) * (1 + 5 * u ^ 4) - 45 * u * (12 / 25 + u + u ^ 5)) =
      85 * u ^ 4 * (u ^ 2 - 9 / 34) ^ 2 + (3 / 68) * u ^ 4 +
      (u - 15 / 26) ^ 2 * (96 * u ^ 2 + 1440 / 13 * u + 8595 / 169) +
      (2349 / 10985) * u + (8273 / 114244) := by
    ring
  have hu4 : 0 ≤ (3 / 68 : ℝ) * u ^ 4 := by positivity
  have hu1 : 0 ≤ (2349 / 10985 : ℝ) * u := by positivity
  linarith [h1, h2, hu4, hu1, h3]

lemma srcDeriv_lt (t : I) (s : ℝ) : srcDeriv t s < 17 / 3 := by
  unfold srcDeriv
  dsimp only
  split_ifs with hv0
  · norm_num
  have hvpos : 0 < vI t := lt_of_le_of_ne (vI_nonneg t) (Ne.symm hv0)
  set c := max (-bFun t) (min (bFun t) (vI t * s))
  set y := wFun c
  set u := |y|
  have hu_nn : 0 ≤ u := abs_nonneg y
  have hy2 : y ^ 2 = u ^ 2 := (sq_abs y).symm
  have hy4 : y ^ 4 = u ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, hy2]
  rw [hy2, hy4]
  have hden : 0 < 1 + 5 * u ^ 4 := by positivity
  rw [div_lt_iff₀ hden, div_mul_eq_mul_div, div_lt_iff₀ hvpos]
  by_cases hu0 : u = 0
  · rw [hu0]; nlinarith
  have hupos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
  by_cases hv1 : vI t = 1
  · rw [hv1]
    nlinarith [sq_nonneg (u ^ 2 - 9 / 34)]
  have hvlt1 : vI t < 1 := lt_of_le_of_ne (vI_le_one t) hv1
  have h1mv : 0 < 1 - vI t := sub_pos.mpr hvlt1
  have hcb : |c| ≤ bFun t := by
    have hbpos : 0 < bFun t := bFun_pos hvpos
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hble : bFun t ≤ (12 / 25 : ℝ) * vI t / (1 - vI t) := by
    unfold bFun; simp only [hv1, ↓reduceIte]; exact min_le_right _ _
  have hu_le : u + u ^ 5 ≤ (12 / 25 : ℝ) * vI t / (1 - vI t) := by
    rw [abs_wFun_add_pow c]
    exact hcb.trans hble
  have hv_lb : (u + u ^ 5) * (1 - vI t) ≤ (12 / 25 : ℝ) * vI t :=
    (le_div_iff₀ h1mv).mp hu_le
  have hv_lb2 : u + u ^ 5 ≤ (12 / 25 + (u + u ^ 5)) * vI t := by linarith
  have hpoly := poly_pos_bound u hu_nn
  have hmul : 45 * u ^ 2 * (12 / 25 + u + u ^ 5) < 17 * (u + u ^ 5) * (1 + 5 * u ^ 4) := by
    have h1 := mul_lt_mul_of_pos_left hpoly hupos
    linarith [show u * (45 * u * (12 / 25 + u + u ^ 5)) = 45 * u ^ 2 * (12 / 25 + u + u ^ 5) by ring,
      show u * (17 * (1 + u ^ 4) * (1 + 5 * u ^ 4)) = 17 * (u + u ^ 5) * (1 + 5 * u ^ 4) by ring]
  have hmul2 : 17 * (u + u ^ 5) * (1 + 5 * u ^ 4) ≤
      17 * ((12 / 25 + (u + u ^ 5)) * vI t) * (1 + 5 * u ^ 4) := by
    have h17 : 0 ≤ 17 * (1 + 5 * u ^ 4) := by positivity
    nlinarith [hv_lb2]
  have hpos_fac : 0 < 12 / 25 + u + u ^ 5 := by positivity
  have hfin : 45 * u ^ 2 * (12 / 25 + u + u ^ 5) <
      17 * (1 + 5 * u ^ 4) * vI t * (12 / 25 + u + u ^ 5) := by
    linarith [show 17 * ((12 / 25 + (u + u ^ 5)) * vI t) * (1 + 5 * u ^ 4) =
      17 * (1 + 5 * u ^ 4) * vI t * (12 / 25 + u + u ^ 5) by ring]
  have hfin2 : 45 * u ^ 2 < 17 * (1 + 5 * u ^ 4) * vI t :=
    lt_of_mul_lt_mul_right hfin hpos_fac.le
  linarith

lemma src_zero (t : I) : src t 0 = 0 := by
  unfold src
  dsimp only
  split_ifs with hv0
  · rfl
  · have hb := bFun_nonneg t
    have hmin : min (bFun t) (vI t * 0) = 0 := by rw [mul_zero]; exact min_eq_right hb
    have hmax : max (-bFun t) 0 = 0 := max_eq_right (by linarith)
    rw [hmin, hmax, wFun_zero]
    ring

lemma src_lip (t : I) (s₁ s₂ : ℝ) :
    |src t s₁ - src t s₂| ≤ (17 / 3 : ℝ) * |s₁ - s₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := src t) (f' := srcDeriv t) (C := 17 / 3)
    (fun x _ => (hasDerivAt_src t x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (srcDeriv_nonneg t x)]
      exact (srcDeriv_lt t x).le)
    convex_univ (Set.mem_univ s₂) (Set.mem_univ s₁)
  simpa only [Real.norm_eq_abs] using h

lemma abs_src_le (t : I) (s : ℝ) : |src t s| ≤ (17 / 3 : ℝ) * |s| := by
  simpa [src_zero] using src_lip t s 0

lemma continuous_vI : Continuous vI := by
  unfold vI
  exact (continuous_const.add continuous_subtype_val).div_const 2

lemma continuous_bFun : Continuous bFun := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hv1 : vI t = 1
  · have hopen : IsOpen {u : I | (25 / 29 : ℝ) < vI u} :=
      isOpen_lt continuous_const continuous_vI
    have hmem : t ∈ {u : I | (25 / 29 : ℝ) < vI u} := by
      change (25 / 29 : ℝ) < vI t; rw [hv1]; norm_num
    have hev : bFun =ᶠ[𝓝 t] fun _ => (3 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with u hu
      change (25 / 29 : ℝ) < vI u at hu
      unfold bFun
      split_ifs with h1
      · rfl
      · have h1m : 0 < 1 - vI u := sub_pos.mpr (lt_of_le_of_ne (vI_le_one u) h1)
        apply min_eq_left
        rw [le_div_iff₀ h1m]
        linarith
    exact continuousAt_const.congr hev.symm
  · have hopen : IsOpen {u : I | vI u < 1} := isOpen_lt continuous_vI continuous_const
    have hmem : t ∈ {u : I | vI u < 1} := lt_of_le_of_ne (vI_le_one t) hv1
    have hev : bFun =ᶠ[𝓝 t] fun u => min (3 : ℝ) ((12 / 25 : ℝ) * vI u / (1 - vI u)) := by
      filter_upwards [hopen.mem_nhds hmem] with u hu
      unfold bFun
      simp only [ne_of_lt hu, ↓reduceIte]
    have hc : ContinuousAt (fun u : I => min (3 : ℝ) ((12 / 25 : ℝ) * vI u / (1 - vI u))) t :=
      continuousAt_const.min
        ((continuousAt_const.mul continuous_vI.continuousAt).div
          (continuousAt_const.sub continuous_vI.continuousAt) (sub_ne_zero.mpr (Ne.symm hv1)))
    exact hc.congr hev.symm

lemma continuous_src : Continuous (fun p : I × ℝ => src p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, s⟩
  by_cases hv0 : vI t = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let M : ℝ := |s| + 1
    let δ : ℝ := min 1 (min (1 / 2) (ε / (1 + 20 * M)))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨t', s'⟩ hdist
    have hsrc0 : src t s = 0 := by simp [src, hv0]
    rw [hsrc0, Real.dist_eq, sub_zero]
    by_cases hv' : vI t' = 0
    · simp [src, hv', hε]
    have hv'pos : 0 < vI t' := lt_of_le_of_ne (vI_nonneg t') (Ne.symm hv')
    have hdt : |t'.val - t.val| < δ := by
      have h1 : dist t' t < δ := lt_of_le_of_lt (le_max_left (dist t' t) (dist s' s)) hdist
      rwa [Subtype.dist_eq, Real.dist_eq] at h1
    have hds : |s' - s| < δ := by
      have h1 : dist s' s < δ := lt_of_le_of_lt (le_max_right (dist t' t) (dist s' s)) hdist
      rwa [Real.dist_eq] at h1
    have hv'_lt : vI t' < δ / 2 := by
      have ht_eq : t.val = -1 := by unfold vI at hv0; linarith
      have hv_eq : vI t' = (t'.val - t.val) / 2 := by unfold vI; rw [ht_eq]; ring
      rw [abs_of_nonneg (by linarith [t'.property.1])] at hdt
      rw [hv_eq]; linarith
    have hv'_half : vI t' ≤ 1 / 2 := by
      have : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hb_le : bFun t' ≤ vI t' := by
      have hne1 : vI t' ≠ 1 := by linarith
      unfold bFun; simp only [hne1, ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 1 - vI t')]
      nlinarith
    have hs'_le : |s'| ≤ M := by
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have htri : |s'| ≤ |s' - s| + |s| := by
        simpa [sub_add_cancel] using abs_add_le (s' - s) s
      linarith
    set c := max (-bFun t') (min (bFun t') (vI t' * s'))
    set y := wFun c
    have hc_le : |c| ≤ vI t' := by
      have hb0 := bFun_nonneg t'
      have hcb : |c| ≤ bFun t' := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      exact hcb.trans hb_le
    have hy_le : |y| ≤ vI t' := (abs_wFun_le_abs c).trans hc_le
    have hsrc' : src t' s' = 5 / (vI t') ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (vI t' * s' - c)) := by
      simp [src, hv', c, y]
    rw [hsrc', abs_mul, abs_of_pos (by positivity : 0 < 5 / (vI t') ^ 2)]
    have hden1 : (1 : ℝ) ≤ 1 + 5 * y ^ 4 := by linarith [pow_nonneg (sq_nonneg y) 2, show y ^ 4 = (y ^ 2) ^ 2 by ring]
    have hy2 : y ^ 2 ≤ (vI t') ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
    have hy3 : |y ^ 3| ≤ (vI t') ^ 3 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hy_le 3
    have hzc : |vI t' * s' - c| ≤ vI t' * M + vI t' := by
      calc |vI t' * s' - c| ≤ |vI t' * s'| + |c| := abs_sub _ _
        _ = vI t' * |s'| + |c| := by rw [abs_mul, abs_of_pos hv'pos]
        _ ≤ vI t' * M + vI t' := add_le_add (mul_le_mul_of_nonneg_left hs'_le hv'pos.le) hc_le
    have hterm2 : |3 * y ^ 2 / (1 + 5 * y ^ 4) * (vI t' * s' - c)| ≤
        3 * (vI t') ^ 2 * (vI t' * M + vI t') := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ 3 * y ^ 2),
        abs_of_pos (by linarith : 0 < 1 + 5 * y ^ 4)]
      have hfrac : 3 * y ^ 2 / (1 + 5 * y ^ 4) ≤ 3 * (vI t') ^ 2 := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + 5 * y ^ 4)]
        nlinarith [hy2, hden1]
      exact mul_le_mul hfrac hzc (abs_nonneg _) (by positivity)
    have hbr : |y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (vI t' * s' - c)| ≤
        (vI t') ^ 3 + 3 * (vI t') ^ 2 * (vI t' * M + vI t') :=
      (abs_add_le _ _).trans (add_le_add hy3 hterm2)
    have hbound : 5 / (vI t') ^ 2 * |y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (vI t' * s' - c)| ≤
        (20 + 15 * M) * vI t' := by
      calc 5 / (vI t') ^ 2 * |y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (vI t' * s' - c)|
          ≤ 5 / (vI t') ^ 2 * ((vI t') ^ 3 + 3 * (vI t') ^ 2 * (vI t' * M + vI t')) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = (20 + 15 * M) * vI t' := by field_simp [hv']; ring
    have hδ_eps : δ ≤ ε / (1 + 20 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hM1 : 1 ≤ M := by linarith [abs_nonneg s]
    have hcoeff : 20 + 15 * M ≤ 2 * (1 + 20 * M) := by linarith
    have hstep : (20 + 15 * M) * vI t' < (1 + 20 * M) * δ := by
      nlinarith [hv'_lt, hcoeff]
    have hfin : (1 + 20 * M) * δ ≤ ε := by
      rwa [le_div_iff₀ (by positivity : 0 < 1 + 20 * M), mul_comm] at hδ_eps
    linarith
  · have hopen : IsOpen {p : I × ℝ | 0 < vI p.1} :=
      isOpen_lt continuous_const (continuous_vI.comp continuous_fst)
    have hmem : (t, s) ∈ {p : I × ℝ | 0 < vI p.1} :=
      lt_of_le_of_ne (vI_nonneg t) (Ne.symm hv0)
    have hev : (fun p : I × ℝ => src p.1 p.2) =ᶠ[𝓝 (t, s)]
        fun p : I × ℝ =>
          let z := vI p.1 * p.2
          let b := bFun p.1
          let c := max (-b) (min b z)
          let y := wFun c
          5 / (vI p.1) ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c)) := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hp0 : vI p.1 ≠ 0 := ne_of_gt hp
      simp [src, hp0]
    have hc_c : Continuous (fun p : I × ℝ => max (-bFun p.1) (min (bFun p.1) (vI p.1 * p.2))) :=
      (continuous_bFun.comp continuous_fst).neg.max
        ((continuous_bFun.comp continuous_fst).min ((continuous_vI.comp continuous_fst).mul continuous_snd))
    have hc_y : Continuous (fun p : I × ℝ => wFun (max (-bFun p.1) (min (bFun p.1) (vI p.1 * p.2)))) :=
      wFun_continuous.comp hc_c
    have hc_rhs : ContinuousAt (fun p : I × ℝ =>
        let z := vI p.1 * p.2
        let b := bFun p.1
        let c := max (-b) (min b z)
        let y := wFun c
        5 / (vI p.1) ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c))) (t, s) := by
      have hden0 : (vI (t, s).1) ^ 2 ≠ 0 := pow_ne_zero 2 hv0
      have hden4 : 1 + 5 * (wFun (max (-bFun (t, s).1) (min (bFun (t, s).1) (vI (t, s).1 * (t, s).2)))) ^ 4 ≠ 0 := by
        positivity
      refine (continuousAt_const.div ((continuous_vI.comp continuous_fst).continuousAt.pow 2) hden0).mul ?_
      refine (hc_y.continuousAt.pow 3).add ?_
      refine ((continuousAt_const.mul (hc_y.continuousAt.pow 2)).div
        (continuousAt_const.add (continuousAt_const.mul (hc_y.continuousAt.pow 4))) hden4).mul ?_
      exact ((continuous_vI.comp continuous_fst).mul continuous_snd).continuousAt.sub hc_c.continuousAt
    exact hc_rhs.congr hev.symm

lemma continuous_srcDeriv : Continuous (fun p : I × ℝ => srcDeriv p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, s⟩
  by_cases hv0 : vI t = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 15)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨t', s'⟩ hdist
    have h0 : srcDeriv t s = 0 := by simp [srcDeriv, hv0]
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (srcDeriv_nonneg t' s')]
    by_cases hv' : vI t' = 0
    · simp [srcDeriv, hv', hε]
    have hv'pos : 0 < vI t' := lt_of_le_of_ne (vI_nonneg t') (Ne.symm hv')
    have hdt : |t'.val - t.val| < δ := by
      have h1 : dist t' t < δ := lt_of_le_of_lt (le_max_left (dist t' t) (dist s' s)) hdist
      rwa [Subtype.dist_eq, Real.dist_eq] at h1
    have hv'_lt : vI t' < δ / 2 := by
      have ht_eq : t.val = -1 := by unfold vI at hv0; linarith
      have hv_eq : vI t' = (t'.val - t.val) / 2 := by unfold vI; rw [ht_eq]; ring
      rw [abs_of_nonneg (by linarith [t'.property.1])] at hdt
      rw [hv_eq]; linarith
    have hv'_half : vI t' ≤ 1 / 2 := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    have hb_le : bFun t' ≤ vI t' := by
      have hne1 : vI t' ≠ 1 := by linarith
      unfold bFun; simp only [hne1, ↓reduceIte]
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 1 - vI t')]
      nlinarith
    set c := max (-bFun t') (min (bFun t') (vI t' * s'))
    set y := wFun c
    have hc_le : |c| ≤ vI t' := by
      have hb0 := bFun_nonneg t'
      exact (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans hb_le
    have hy_le : |y| ≤ vI t' := (abs_wFun_le_abs c).trans hc_le
    have hy2 : y ^ 2 ≤ (vI t') ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
    have hden1 : (1 : ℝ) ≤ 1 + 5 * y ^ 4 := by
      linarith [pow_nonneg (sq_nonneg y) 2, show y ^ 4 = (y ^ 2) ^ 2 by ring]
    have hsd : srcDeriv t' s' = 15 / vI t' * y ^ 2 / (1 + 5 * y ^ 4) := by
      simp [srcDeriv, hv', c, y]
    rw [hsd]
    have h1 : 15 / vI t' * y ^ 2 / (1 + 5 * y ^ 4) ≤ 15 * vI t' := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + 5 * y ^ 4)]
      have h2 : 15 / vI t' * y ^ 2 ≤ 15 * vI t' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hv'pos]
        nlinarith [hy2]
      nlinarith [hden1]
    have hδε : δ ≤ ε / 15 := min_le_right _ _
    linarith
  · have hopen : IsOpen {p : I × ℝ | 0 < vI p.1} :=
      isOpen_lt continuous_const (continuous_vI.comp continuous_fst)
    have hmem : (t, s) ∈ {p : I × ℝ | 0 < vI p.1} :=
      lt_of_le_of_ne (vI_nonneg t) (Ne.symm hv0)
    have hev : (fun p : I × ℝ => srcDeriv p.1 p.2) =ᶠ[𝓝 (t, s)]
        fun p : I × ℝ =>
          let y := wFun (max (-bFun p.1) (min (bFun p.1) (vI p.1 * p.2)))
          (15 / vI p.1) * y ^ 2 / (1 + 5 * y ^ 4) := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      simp [srcDeriv, ne_of_gt hp]
    have hc_y : Continuous (fun p : I × ℝ => wFun (max (-bFun p.1) (min (bFun p.1) (vI p.1 * p.2)))) :=
      wFun_continuous.comp
        ((continuous_bFun.comp continuous_fst).neg.max
          ((continuous_bFun.comp continuous_fst).min ((continuous_vI.comp continuous_fst).mul continuous_snd)))
    have hc_rhs : ContinuousAt (fun p : I × ℝ =>
        let y := wFun (max (-bFun p.1) (min (bFun p.1) (vI p.1 * p.2)))
        (15 / vI p.1) * y ^ 2 / (1 + 5 * y ^ 4)) (t, s) := by
      have hv0' : vI (t, s).1 ≠ 0 := hv0
      have hden4 : 1 + 5 * (wFun (max (-bFun (t, s).1) (min (bFun (t, s).1) (vI (t, s).1 * (t, s).2)))) ^ 4 ≠ 0 := by
        positivity
      exact ((continuousAt_const.div (continuous_vI.comp continuous_fst).continuousAt hv0').mul
        (hc_y.continuousAt.pow 2)).div
        (continuousAt_const.add (continuousAt_const.mul (hc_y.continuousAt.pow 4))) hden4
    exact hc_rhs.congr hev.symm

lemma conjunct1 :
    ∀ (t : I) (s : ℝ), DifferentiableAt ℝ (src t) s ∧ 0 ≤ deriv (src t) s ∧
      deriv (src t) s < 17 / 3 := by
  intro t s
  have hd := hasDerivAt_src t s
  exact ⟨hd.differentiableAt, hd.deriv ▸ srcDeriv_nonneg t s, hd.deriv ▸ srcDeriv_lt t s⟩

lemma conjunct2 : ∃ (t : I) (s : ℝ), 5 < deriv (src t) s := by
  let t0 : I := ⟨1 / 4, by norm_num⟩
  let s0 : ℝ := 1552 / 1215
  refine ⟨t0, s0, ?_⟩
  rw [(hasDerivAt_src t0 s0).deriv]
  have hv : vI t0 = 5 / 8 := by unfold vI; norm_num [t0]
  have hb : bFun t0 = 4 / 5 := by
    unfold bFun; rw [hv]; norm_num
  have hz : vI t0 * s0 = 194 / 243 := by rw [hv]; norm_num [s0]
  have hc : max (-bFun t0) (min (bFun t0) (vI t0 * s0)) = 194 / 243 := by
    rw [hb, hz]; norm_num
  have hw : wFun (194 / 243 : ℝ) = 2 / 3 := by
    have hphi : phi (2 / 3 : ℝ) = 194 / 243 := by unfold phi; norm_num
    rw [← hphi, wFun_phi]
  unfold srcDeriv
  dsimp only
  rw [hc, hw, hv]
  norm_num

end Section1Slope

section Section2Chebyshev

lemma integral_μI_eq_Icc (g : ℝ → ℝ) :
    ∫ t : I, g t.val ∂μI =
      ∫ x in Icc (-1 : ℝ) 1, g x * ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) ∂volume := by
  unfold μI
  have hmeas_d : Measurable (fun t : I => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2))) :=
    ((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_subtype_val.pow 2)))).measurable).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hfn : (fun t : I =>
      (ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2))).toReal • g t.val) =
      fun t : I => g t.val * ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2)) := by
    funext t
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  rw [hfn]
  have hme : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hm := hme.integral_map (μ := (volume : Measure ℝ).comap (Subtype.val : I → ℝ))
    (fun x : ℝ => g x * ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)))
  rw [map_comap_subtype_coe measurableSet_Icc] at hm
  exact hm.symm

lemma integral_μI_eq_trig {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ t : I, g t.val ∂μI =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ 2 := by
  rw [integral_μI_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun x => g x * ((2 / Real.pi) * Real.sqrt (1 - x ^ 2))
  have hF_cont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    refine hg.mul (continuousOn_const.mul ?_)
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2))
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := Real.pi)
    (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := F)
    (fun θ _ => Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    (by
      rw [Set.uIcc_of_le Real.pi_pos.le]
      have hmaps : Set.MapsTo Real.cos (Set.Icc 0 Real.pi) (Set.Icc (-1) 1) :=
        fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      exact hF_cont.mono (Set.image_subset_iff.mpr hmaps))
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hstep : ∫ x in (-1 : ℝ)..1, F x =
      ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * Real.sin θ := by
    have hneg : ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * -Real.sin θ =
        -(∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * Real.sin θ) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; funext θ; ring
    change ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * -Real.sin θ = -(∫ x in (-1 : ℝ)..1, F x) at hsub
    linarith [hsub, hneg]
  rw [hstep, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsq : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsin_nn]
  simp only [F, hsq]
  ring

lemma μI_univ : μI Set.univ = 1 := by
  have hint : ∫ t : I, (1 : ℝ) ∂μI = 1 := by
    rw [integral_μI_eq_trig continuousOn_const]
    have hsin2 : (fun θ : ℝ => (1 : ℝ) * (Real.sin θ) ^ 2) =
        fun θ => (1 - Real.cos (2 * θ)) / 2 := by
      funext θ
      have h := Real.cos_two_mul θ
      have h2 := Real.sin_sq_add_cos_sq θ
      linarith
    rw [hsin2]
    have h1 : ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos (2 * θ)) / 2 = Real.pi / 2 := by
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x : ℝ => x / 2 - Real.sin (2 * x) / 4) ((1 - Real.cos (2 * θ)) / 2) θ := by
        intro θ _
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
          simpa using (hasDerivAt_id θ).const_mul 2
        have hs : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
          ((Real.hasDerivAt_sin (2 * θ)).comp θ h2x).div_const 4
        have hx : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
        have hsub := hx.sub hs
        convert hsub using 1
        ring
      have hintg : IntervalIntegrable (fun x : ℝ => (1 - Real.cos (2 * x)) / 2) volume 0 Real.pi :=
        ((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const 2).intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintg]
      simp [Real.sin_zero, Real.sin_two_mul]
    rw [h1]
    field_simp [Real.pi_ne_zero]
  have h1 : μI Set.univ = ENNReal.ofReal (∫ t : I, (1 : ℝ) ∂μI) := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real]
    have hfin : μI Set.univ < ∞ := by
      unfold μI
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ t : I, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - (t.val) ^ 2))
            ∂((volume : Measure ℝ).comap (Subtype.val : I → ℝ))
          ≤ ∫⁻ _ : I, ENNReal.ofReal (2 / Real.pi)
            ∂((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) := by
              refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
              have hsq : Real.sqrt (1 - (t.val) ^ 2) ≤ 1 := by
                rw [Real.sqrt_le_one]; nlinarith [sq_nonneg t.val]
              nlinarith [Real.pi_pos, show (0 : ℝ) < 2 / Real.pi by positivity]
        _ = ENNReal.ofReal (2 / Real.pi) * ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) Set.univ := by
              rw [lintegral_const]
        _ < ∞ := by
              have hcomap : ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) Set.univ = 2 := by
                rw [MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
                  Set.image_univ, Subtype.range_coe, Real.volume_Icc]
                norm_num
              rw [hcomap]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
    exact (ENNReal.ofReal_toReal hfin.ne).symm
  rw [h1, hint, ENNReal.ofReal_one]

instance : IsProbabilityMeasure μI := ⟨μI_univ⟩

lemma U_eval_cos (l : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((l + 1 : ℕ) : ℝ) * θ) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Nat.reduceAdd, Nat.cast_ofNat]
      rw [Real.sin_two_mul]
      ring
    | k + 2 =>
      have hrec := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
      have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast, hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [← hcast1]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hcalc : (2 * Real.cos θ * (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) -
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ)) * Real.sin θ =
          2 * Real.cos θ * ((Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ) -
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
      rw [hcalc, ih1, ih0]
      have hadd := Real.sin_add (((k + 2 : ℕ) : ℝ) * θ) θ
      have hsub := Real.sin_sub (((k + 2 : ℕ) : ℝ) * θ) θ
      have h1 : ((k + 2 : ℕ) : ℝ) * θ + θ = ((k + 3 : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((k + 2 : ℕ) : ℝ) * θ - θ = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [h1] at hadd
      rw [h2] at hsub
      linarith

lemma integral_U_mul_U (m n : ℕ) :
    ∫ t : I, UFun m t * UFun n t ∂μI = if m = n then 1 else 0 := by
  have hg : ContinuousOn (fun x : ℝ =>
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x *
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x) (Set.Icc (-1 : ℝ) 1) :=
    ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.mul
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).continuous).continuousOn
  change ∫ t : I, (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval t.val *
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t.val ∂μI = _
  rw [integral_μI_eq_trig hg]
  have htrig : ∀ θ : ℝ,
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) * (Real.sin θ) ^ 2 =
      Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
    intro θ
    rw [← U_eval_cos m θ, ← U_eval_cos n θ]
    ring
  simp_rw [htrig]
  have hprod : ∀ θ : ℝ,
      Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) =
      (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) -
        Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) / 2 := by
    intro θ
    have h1 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have h2 := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    rw [show ((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ =
      (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ by ring] at h1
    rw [show ((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ =
      (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ by ring] at h2
    linarith
  simp_rw [hprod]
  have hcos_int : ∀ k : ℤ, k ≠ 0 → ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
    intro k hk
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hm : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have hs : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ)) θ :=
        ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hm).div_const (k : ℝ)
      convert hs using 1
      field_simp [hkr]
    have hintg : IntervalIntegrable (fun x : ℝ => Real.cos ((k : ℝ) * x)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintg]
    simp [Real.sin_int_mul_pi]
  have hsum_int : ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
    have h := hcos_int ((m + n + 2 : ℕ) : ℤ) (by omega)
    convert h using 3; push_cast; ring
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have h1 : ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) -
        Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) / 2 =
      ((∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)) -
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ))) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2]
  rw [h1, hsum_int, sub_zero]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
  · have hdiff : ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
      have h := hcos_int ((m : ℤ) - (n : ℤ)) (by omega)
      convert h using 3; push_cast; ring
    rw [hdiff]; ring

noncomputable def UCont (l : ℕ) : Field :=
  ⟨UFun l, (Polynomial.Chebyshev.U ℝ (l : ℤ)).continuous.comp continuous_subtype_val⟩

noncomputable def ULp (l : ℕ) : Lp ℝ 2 μI :=
  ContinuousMap.toLp 2 μI ℝ (UCont l)

lemma ULp_orthonormal : Orthonormal ℝ ULp := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have h1 : (fun t : I => inner ℝ ((ULp m : I → ℝ) t) ((ULp n : I → ℝ) t)) =ᵐ[μI]
      fun t : I => UFun m t * UFun n t := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (UCont m),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (UCont n)] with t hm hn
    unfold ULp
    rw [hm, hn]
    change UFun n t * UFun m t = UFun m t * UFun n t
    ring
  rw [integral_congr_ae h1, integral_U_mul_U]

lemma polynomial_in_span_U (P : Polynomial ℝ) :
    P ∈ Submodule.span ℝ (Set.range fun l : ℕ => Polynomial.Chebyshev.U ℝ (l : ℤ)) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hP0 : P = 0
    · subst hP0; exact Submodule.zero_mem _
    have hUdeg : ∀ k : ℕ, (Polynomial.Chebyshev.U ℝ (k : ℤ)).natDegree = k ∧
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).leadingCoeff = (2 : ℝ) ^ k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        match k with
        | 0 => simp [Polynomial.Chebyshev.U_zero]
        | 1 =>
          simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, pow_one]
          have h2 : (2 : Polynomial ℝ) * Polynomial.X = Polynomial.C 2 * Polynomial.X := by
            rw [Polynomial.C_ofNat]
          rw [h2, Polynomial.natDegree_C_mul_X _ (by norm_num),
            Polynomial.leadingCoeff_C_mul_X]
          exact ⟨rfl, rfl⟩
        | j + 2 =>
          have hrec := Polynomial.Chebyshev.U_add_two ℝ (j : ℤ)
          have hcast : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by push_cast; ring
          have hcast1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
          rw [hcast, hrec, ← hcast1]
          obtain ⟨hd1, hl1⟩ := ihk (j + 1) (by omega)
          obtain ⟨hd0, _⟩ := ihk j (by omega)
          have h2x_eq : (2 : Polynomial ℝ) * Polynomial.X = Polynomial.C 2 * Polynomial.X := by
            rw [Polynomial.C_ofNat]
          have h2X : (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).natDegree = j + 2 := by
            have hne : Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ) ≠ 0 := by
              intro hz; rw [hz, Polynomial.leadingCoeff_zero] at hl1
              exact (pow_ne_zero (j + 1) (by norm_num : (2 : ℝ) ≠ 0)) hl1.symm
            have h2x_ne : Polynomial.C (2 : ℝ) * Polynomial.X ≠ 0 :=
              mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)) Polynomial.X_ne_zero
            rw [h2x_eq, Polynomial.natDegree_mul h2x_ne hne,
              Polynomial.natDegree_C_mul_X _ (by norm_num), hd1]
            omega
          have hlt : (Polynomial.Chebyshev.U ℝ (j : ℤ)).natDegree <
              (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((j + 1 : ℕ) : ℤ)).natDegree := by
            omega
          refine ⟨by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h2X], ?_⟩
          rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
            h2x_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C_mul_X, hl1, pow_succ]
          ring
    obtain ⟨hdn, hln⟩ := hUdeg n
    let c : ℝ := P.leadingCoeff / (2 : ℝ) ^ n
    let Q : Polynomial ℝ := P - c • Polynomial.Chebyshev.U ℝ (n : ℤ)
    have hP_eq : P = Q + c • Polynomial.Chebyshev.U ℝ (n : ℤ) := by simp [Q]
    rw [hP_eq]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩))
    by_cases hQ0 : Q = 0
    · rw [hQ0]; exact Submodule.zero_mem _
    have hQdeg : Q.natDegree < n := by
      have hdeg_le : Q.natDegree ≤ n := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hn.le ?_)
        exact (Polynomial.natDegree_smul_le _ _).trans hdn.le
      refine lt_of_le_of_ne hdeg_le fun hEq => ?_
      have hcoeff : Q.coeff n = 0 := by
        simp only [Q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, c]
        have hPn : P.coeff n = P.leadingCoeff := by rw [← hn, Polynomial.coeff_natDegree]
        have hUn : (Polynomial.Chebyshev.U ℝ (n : ℤ)).coeff n = (2 : ℝ) ^ n := by
          simpa [hdn, Polynomial.leadingCoeff] using hln
        rw [hPn, hUn]
        field_simp
        ring
      have hnz : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      rw [hEq] at hnz
      exact hnz hcoeff
    exact ih Q.natDegree hQdeg Q rfl

noncomputable def chebBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 μI) :=
  HilbertBasis.mkOfOrthogonalEqBot ULp_orthonormal (by
    rw [Submodule.eq_bot_iff]
    intro g hg
    have hU0 : ∀ l : ℕ, inner ℝ (ULp l) g = 0 := by
      intro l
      exact hg (ULp l) (Submodule.subset_span ⟨l, rfl⟩)
    have hpoly0 : ∀ P : Polynomial ℝ,
        inner ℝ (ContinuousMap.toLp 2 μI ℝ ⟨fun t : I => P.eval t.val,
          P.continuous.comp continuous_subtype_val⟩) g = 0 := by
      intro P
      have hmem := polynomial_in_span_U P
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨l, rfl⟩
        exact hU0 l
      · have hz : (ContinuousMap.toLp 2 μI ℝ ⟨fun t : I => (0 : Polynomial ℝ).eval t.val,
            (0 : Polynomial ℝ).continuous.comp continuous_subtype_val⟩) = 0 := by
          have : (⟨fun t : I => (0 : Polynomial ℝ).eval t.val,
              (0 : Polynomial ℝ).continuous.comp continuous_subtype_val⟩ : Field) = 0 := by
            ext t; simp
          rw [this, map_zero]
        rw [hz, inner_zero_left]
      · intro p q _ _ hp hq
        have hadd : (⟨fun t : I => (p + q).eval t.val,
            (p + q).continuous.comp continuous_subtype_val⟩ : Field) =
            ⟨fun t : I => p.eval t.val, p.continuous.comp continuous_subtype_val⟩ +
            ⟨fun t : I => q.eval t.val, q.continuous.comp continuous_subtype_val⟩ := by
          ext t; simp
        rw [hadd, map_add, inner_add_left, hp, hq, add_zero]
      · intro a p _ hp
        have hsm : (⟨fun t : I => (a • p).eval t.val,
            (a • p).continuous.comp continuous_subtype_val⟩ : Field) =
            a • ⟨fun t : I => p.eval t.val, p.continuous.comp continuous_subtype_val⟩ := by
          ext t; simp
        rw [hsm, map_smul, inner_smul_left, hp, mul_zero]
    have hcont0 : ∀ f : Field, inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g = 0 := by
      intro f
      by_contra hne
      have hpos : 0 < |inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g| := abs_pos.mpr hne
      have hg0 : g ≠ 0 := by intro hz; subst hz; simp at hne
      have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
      let ε : ℝ := |inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g| / (2 * ‖g‖)
      have hε : 0 < ε := by positivity
      obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1) 1 f ε hε
      let pCont : Field := P.toContinuousMapOn I
      have hp0 : inner ℝ (ContinuousMap.toLp 2 μI ℝ pCont) g = 0 := hpoly0 P
      have hdiff : inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g =
          inner ℝ (ContinuousMap.toLp 2 μI ℝ (f - pCont)) g := by
        rw [map_sub, inner_sub_left, hp0, sub_zero]
      have hcs : |inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g| ≤
          ‖ContinuousMap.toLp 2 μI ℝ (f - pCont)‖ * ‖g‖ := by
        rw [hdiff]
        exact abs_real_inner_le_norm _ _
      have hnorm_le : ‖ContinuousMap.toLp 2 μI ℝ (f - pCont)‖ ≤ ‖f - pCont‖ := by
        have hbound : ∀ᵐ t ∂μI, ‖(ContinuousMap.toLp 2 μI ℝ (f - pCont) : I → ℝ) t‖ ≤ ‖f - pCont‖ := by
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (f - pCont)] with t ht
          rw [ht]
          exact ContinuousMap.norm_coe_le_norm (f - pCont) t
        have hle := Lp.norm_le_of_ae_bound (norm_nonneg (f - pCont)) hbound
        have hmu1 : (measureUnivNNReal μI : ℝ) = 1 := by
          simp [measureUnivNNReal]
        rw [hmu1] at hle
        simpa using hle
      have hnorm_lt : ‖f - pCont‖ < ε := by rwa [norm_sub_rev]
      have h1 : |inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g| < ε * ‖g‖ :=
        lt_of_le_of_lt hcs (mul_lt_mul_of_pos_right (hnorm_le.trans_lt hnorm_lt) hgn)
      have h2 : ε * ‖g‖ = |inner ℝ (ContinuousMap.toLp 2 μI ℝ f) g| / 2 := by
        dsimp [ε]; field_simp [hgn.ne']
      linarith
    have hdense : DenseRange (ContinuousMap.toLp 2 μI ℝ : Field →L[ℝ] Lp ℝ 2 μI) :=
      ContinuousMap.toLp_denseRange (E := ℝ) (μ := μI) (p := 2) (𝕜 := ℝ) (by norm_num)
    have hgg : inner ℝ g g = 0 := by
      have hcont_inn : Continuous (fun x : Lp ℝ 2 μI => inner ℝ x g) :=
        continuous_id.inner continuous_const
      have heq : (fun x : Lp ℝ 2 μI => inner ℝ x g) = fun _ => (0 : ℝ) :=
        hdense.equalizer hcont_inn continuous_const (funext hcont0)
      exact congrFun heq g
    exact inner_self_eq_zero.mp hgg)

lemma chebBasis_apply (l : ℕ) : chebBasis l = ULp l := by
  simp [chebBasis]

lemma cf_eq_inner (g : Lp ℝ 2 μI) (l : ℕ) :
    cf (g : I → ℝ) l = chebBasis.repr g l := by
  rw [chebBasis.repr_apply_apply, chebBasis_apply, L2.inner_def]
  unfold cf
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) (UCont l)] with t ht
  unfold ULp
  rw [ht]
  change (g : I → ℝ) t * UFun l t = (g : I → ℝ) t * (UCont l) t
  rfl

lemma cf_cont_eq_repr (W : Field) (l : ℕ) :
    cf W l = chebBasis.repr (ContinuousMap.toLp 2 μI ℝ W) l := by
  rw [← cf_eq_inner]
  unfold cf
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μI) (𝕜 := ℝ) W] with t ht
  rw [ht]

noncomputable def mulWeight (k : ℕ) : ℝ :=
  if k < 5 then 0 else 1 / ((k : ℝ) + 1)

lemma abs_mulWeight_le (k : ℕ) : |mulWeight k| ≤ 1 / 6 := by
  unfold mulWeight
  split_ifs with hk
  · norm_num
  · have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    rw [abs_of_pos (div_pos one_pos hpos)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma mem_lp2_mulWeight (x : lp (fun _ : ℕ => ℝ) 2) :
    Memℓp (fun k => mulWeight k * x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (hx.mul_left ((1 / 6 : ℝ) ^ (2 : ℝ)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_mulWeight_le k) 2) (sq_nonneg _)

noncomputable def T5_lp2 : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => mulWeight k * x k, mem_lp2_mulWeight x⟩
      map_add' := fun x y => by
        ext k
        change mulWeight k * (x k + y k) = mulWeight k * x k + mulWeight k * y k
        ring
      map_smul' := fun r x => by
        ext k
        change mulWeight k * (r * x k) = r * (mulWeight k * x k)
        ring }
    (1 / 6)
    (fun x => by
      let y : lp (fun _ : ℕ => ℝ) 2 := ⟨fun k => mulWeight k * x k, mem_lp2_mulWeight x⟩
      change ‖y‖ ≤ (1 / 6 : ℝ) * ‖x‖
      have h1 := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
      have h2 := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      have hle_sq : ‖y‖ ^ 2 ≤ ((1 / 6 : ℝ) * ‖x‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k => ?_) h2 (h1.mul_left _)
        change ‖mulWeight k * x k‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 * ‖x k‖ ^ 2
        simp only [Real.norm_eq_abs, abs_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (abs_mulWeight_le k) 2) (sq_nonneg _)
      nlinarith [norm_nonneg x, norm_nonneg y])

noncomputable def T5 : Lp ℝ 2 μI →L[ℝ] Lp ℝ 2 μI :=
  (chebBasis.repr.toContinuousLinearEquiv.symm.toContinuousLinearMap.comp T5_lp2).comp
    chebBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

lemma T5_repr (g : Lp ℝ 2 μI) (k : ℕ) :
    chebBasis.repr (T5 g) k = if k < 5 then 0 else chebBasis.repr g k / ((k : ℝ) + 1) := by
  have h1 : chebBasis.repr (T5 g) = T5_lp2 (chebBasis.repr g) := by
    simp [T5]
  rw [h1]
  change mulWeight k * chebBasis.repr g k = _
  unfold mulWeight
  split_ifs <;> ring

lemma norm_T5_le (g : Lp ℝ 2 μI) : ‖T5 g‖ ≤ (1 / 6 : ℝ) * ‖g‖ := by
  have h1 : ‖T5 g‖ = ‖T5_lp2 (chebBasis.repr g)‖ := by
    change ‖chebBasis.repr.symm (T5_lp2 (chebBasis.repr g))‖ = _
    exact chebBasis.repr.symm.norm_map _
  have hop : ‖T5_lp2‖ ≤ (1 / 6 : ℝ) := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have h2 : ‖T5_lp2 (chebBasis.repr g)‖ ≤ (1 / 6 : ℝ) * ‖chebBasis.repr g‖ :=
    (T5_lp2.le_opNorm (chebBasis.repr g)).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  simpa [h1] using h2

lemma memLp_src_comp {g : Lp ℝ 2 μI} :
    MemLp (fun t : I => src t ((g : I → ℝ) t)) 2 μI := by
  have hg := Lp.memLp g
  refine (hg.norm.const_mul (17 / 3 : ℝ)).mono' ?_ ?_
  · have hmeas_g : AEMeasurable (g : I → ℝ) μI := hg.aestronglyMeasurable.aemeasurable
    exact (continuous_src.measurable.comp_aemeasurable
      (aemeasurable_id.prodMk hmeas_g)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_src_le t ((g : I → ℝ) t)

noncomputable def nsLp (g : Lp ℝ 2 μI) : Lp ℝ 2 μI :=
  memLp_src_comp.toLp (fun t : I => src t ((g : I → ℝ) t))

lemma nsLp_lip (g₁ g₂ : Lp ℝ 2 μI) :
    ‖nsLp g₁ - nsLp g₂‖ ≤ (17 / 3 : ℝ) * ‖g₁ - g₂‖ := by
  let hR : Lp ℝ 2 μI := (17 / 3 : ℝ) • (g₁ - g₂)
  have hdiff : ∀ᵐ t ∂μI, ‖((nsLp g₁ - nsLp g₂ : Lp ℝ 2 μI) : I → ℝ) t‖ ≤
      ‖(hR : I → ℝ) t‖ := by
    filter_upwards [Lp.coeFn_sub (nsLp g₁) (nsLp g₂), Lp.coeFn_sub g₁ g₂,
      Lp.coeFn_smul (17 / 3 : ℝ) (g₁ - g₂),
      memLp_src_comp (g := g₁) |>.coeFn_toLp, memLp_src_comp (g := g₂) |>.coeFn_toLp]
      with t h1 h2 hsm h3 h4
    change ‖(nsLp g₁ - nsLp g₂ : Lp ℝ 2 μI) t‖ ≤ ‖((17 / 3 : ℝ) • (g₁ - g₂) : Lp ℝ 2 μI) t‖
    rw [h1, hsm, Pi.sub_apply, Pi.smul_apply, h2, Pi.sub_apply]
    change ‖(nsLp g₁ : I → ℝ) t - (nsLp g₂ : I → ℝ) t‖ ≤
      ‖(17 / 3 : ℝ) * ((g₁ : I → ℝ) t - (g₂ : I → ℝ) t)‖
    rw [show (nsLp g₁ : I → ℝ) t = src t ((g₁ : I → ℝ) t) from h3,
      show (nsLp g₂ : I → ℝ) t = src t ((g₂ : I → ℝ) t) from h4,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 3)]
    exact src_lip t _ _
  have he : eLpNorm ((nsLp g₁ - nsLp g₂ : Lp ℝ 2 μI) : I → ℝ) 2 μI ≤
      eLpNorm (hR : I → ℝ) 2 μI :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hdiff
  rw [Lp.norm_def, Lp.norm_def]
  have hfin : eLpNorm (hR : I → ℝ) 2 μI ≠ ∞ := (Lp.memLp hR).eLpNorm_ne_top
  have hto := ENNReal.toReal_mono hfin he
  change ‖nsLp g₁ - nsLp g₂‖ ≤ ‖hR‖ at hto
  dsimp only [hR] at hto
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 3)] at hto

noncomputable def lowPolyLp (c : Fin 5 → ℝ) : Lp ℝ 2 μI :=
  ∑ i : Fin 5, c i • ULp i.val

lemma lowPolyLp_repr (c : Fin 5 → ℝ) (k : ℕ) :
    chebBasis.repr (lowPolyLp c) k = if hk : k < 5 then c ⟨k, hk⟩ else 0 := by
  unfold lowPolyLp
  rw [map_sum]
  simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hU : ∀ i : Fin 5, chebBasis.repr (ULp i.val) k = if i.val = k then 1 else 0 := by
    intro i
    rw [← chebBasis_apply, chebBasis.repr_self, lp.single_apply]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  simp_rw [hU]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne
      have hne' : j.val ≠ k := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hne : j.val ≠ k := by omega
    simp [hne]

noncomputable def stepMap (c : Fin 5 → ℝ) (g : Lp ℝ 2 μI) : Lp ℝ 2 μI :=
  lowPolyLp c + T5 (nsLp g)

lemma stepMap_contract (c : Fin 5 → ℝ) (g₁ g₂ : Lp ℝ 2 μI) :
    dist (stepMap c g₁) (stepMap c g₂) ≤ (17 / 18 : ℝ) * dist g₁ g₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  unfold stepMap
  rw [add_sub_add_left_eq_sub, ← map_sub]
  calc ‖T5 (nsLp g₁ - nsLp g₂)‖
      ≤ (1 / 6 : ℝ) * ‖nsLp g₁ - nsLp g₂‖ := norm_T5_le _
    _ ≤ (1 / 6 : ℝ) * ((17 / 3 : ℝ) * ‖g₁ - g₂‖) :=
        mul_le_mul_of_nonneg_left (nsLp_lip g₁ g₂) (by norm_num)
    _ = (17 / 18 : ℝ) * ‖g₁ - g₂‖ := by ring

lemma stepMap_contracting (c : Fin 5 → ℝ) :
    ContractingWith ⟨17 / 18, by norm_num⟩ (stepMap c) :=
  ⟨by change (17 / 18 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul (stepMap_contract c)⟩

noncomputable def W_L2 (c : Fin 5 → ℝ) : Lp ℝ 2 μI :=
  (stepMap_contracting c).fixedPoint (stepMap c)

lemma W_L2_fixed (c : Fin 5 → ℝ) : stepMap c (W_L2 c) = W_L2 c :=
  (stepMap_contracting c).fixedPoint_isFixedPt

lemma W_L2_unique (c : Fin 5 → ℝ) (g : Lp ℝ 2 μI) (hg : stepMap c g = g) :
    g = W_L2 c :=
  (stepMap_contracting c).fixedPoint_unique hg

lemma integral_cos_mul_cos (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) =
      if m = n then Real.pi / 2 else 0 := by
  have hprod : ∀ θ : ℝ,
      Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) =
      (Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) +
        Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) / 2 := by
    intro θ
    have h1 := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have h2 := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    rw [show ((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ =
      (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ by ring] at h1
    rw [show ((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ =
      (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ by ring] at h2
    linarith
  simp_rw [hprod]
  have hcos_int : ∀ k : ℤ, k ≠ 0 → ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
    intro k hk
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have hm : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have hs : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ)) θ :=
        ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hm).div_const (k : ℝ)
      convert hs using 1
      field_simp [hkr]
    have hintg : IntervalIntegrable (fun x : ℝ => Real.cos ((k : ℝ) * x)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintg]
    simp [Real.sin_int_mul_pi]
  have hsum_int : ∫ θ in (0 : ℝ)..Real.pi,
      Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
    have h := hcos_int ((m + n + 2 : ℕ) : ℤ) (by omega)
    convert h using 3; push_cast; ring
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * θ)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2, hsum_int, add_zero]
  split_ifs with hmn
  · subst hmn
    simp [intervalIntegral.integral_const]
  · have hdiff : ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos ((((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * θ) = 0 := by
      have h := hcos_int ((m : ℤ) - (n : ℤ)) (by omega)
      convert h using 3; push_cast; ring
    rw [hdiff]; ring

lemma intervalIntegral_sq_cs {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hba : 0 < b - a := sub_pos.mpr hlt
  let c : ℝ := (∫ x in a..b, f x) / (b - a)
  have hnn : 0 ≤ ∫ x in a..b, (f x - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hexp : (fun x : ℝ => (f x - c) ^ 2) = fun x => ((f x) ^ 2 - 2 * c * f x) + c ^ 2 := by
    funext x; ring
  have hi1 : IntervalIntegrable (fun x : ℝ => (f x) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x : ℝ => 2 * c * f x) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have hi3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b := continuous_const.intervalIntegrable a b
  rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have h1 : c * (b - a) = ∫ x in a..b, f x := div_mul_cancel₀ _ hba.ne'
  have h2 : (b - a) * ((∫ x in a..b, (f x) ^ 2) - 2 * c * (∫ x in a..b, f x) + (b - a) * c ^ 2) =
      (b - a) * (∫ x in a..b, (f x) ^ 2) - (∫ x in a..b, f x) ^ 2 := by
    have : (b - a) * c = ∫ x in a..b, f x := by linarith [h1]
    nlinarith [this]
  nlinarith [mul_nonneg hba.le hnn, h2]

lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (a b : ℝ)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, F i x = ∑ i ∈ s, ∫ x in a..b, F i x := by
  classical
  have hsum_int : ∀ (t : Finset ι), (∀ j ∈ t, IntervalIntegrable (F j) volume a b) →
      IntervalIntegrable (fun x => ∑ j ∈ t, F j x) volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t' hj iht =>
      simp only [Finset.sum_insert hj]
      exact (ht j (Finset.mem_insert_self j t')).add
        (iht fun k hk => ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hiF : IntervalIntegrable (F i) volume a b := hF i (Finset.mem_insert_self i s)
    have hsF : IntervalIntegrable (fun x => ∑ j ∈ s, F j x) volume a b :=
      hsum_int s (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hiF hsF, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]

lemma cheb_sum_L4_bound (s : Finset ℕ) (a : ℕ → ℝ) :
    let P : I → ℝ := fun t => ∑ j ∈ s, a j * UFun j t
    ∫ t : I, (P t) ^ 4 ∂μI ≤
      (Real.pi ^ 4 / 8) * (∑ j ∈ s, (((j + 1 : ℕ) : ℝ) * a j) ^ 2) ^ 2 := by
  intro P
  let S2 : ℝ := ∑ j ∈ s, (((j + 1 : ℕ) : ℝ) * a j) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcontP : ContinuousOn (fun x : ℝ => (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x) ^ 4)
      (Set.Icc (-1 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    fun_prop
  change ∫ t : I, (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval t.val) ^ 4 ∂μI ≤ _
  rw [integral_μI_eq_trig hcontP]
  let f : ℝ → ℝ := fun θ => ∑ j ∈ s, a j * Real.sin (((j + 1 : ℕ) : ℝ) * θ)
  let f' : ℝ → ℝ := fun θ => ∑ j ∈ s, ((j + 1 : ℕ) : ℝ) * a j * Real.cos (((j + 1 : ℕ) : ℝ) * θ)
  have hf_deriv : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := by
    intro θ
    have h := HasDerivAt.fun_sum fun j (_ : j ∈ s) => show HasDerivAt
        (fun x : ℝ => a j * Real.sin (((j + 1 : ℕ) : ℝ) * x))
        (((j + 1 : ℕ) : ℝ) * a j * Real.cos (((j + 1 : ℕ) : ℝ) * θ)) θ by
      have hm : HasDerivAt (fun x : ℝ => ((j + 1 : ℕ) : ℝ) * x) ((j + 1 : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((j + 1 : ℕ) : ℝ)
      have hs : HasDerivAt (fun x : ℝ => a j * Real.sin (((j + 1 : ℕ) : ℝ) * x))
          (a j * (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * ((j + 1 : ℕ) : ℝ))) θ :=
        ((Real.hasDerivAt_sin (((j + 1 : ℕ) : ℝ) * θ)).comp θ hm).const_mul (a j)
      convert hs using 1
      ring
    exact h
  have hf'_cont : Continuous f' := by
    dsimp only [f']
    fun_prop
  have hf'_L2 : ∫ θ in (0 : ℝ)..Real.pi, (f' θ) ^ 2 = (Real.pi / 2) * S2 := by
    have hexp : ∀ θ : ℝ, (f' θ) ^ 2 =
        ∑ j ∈ s, ∑ k ∈ s, (((j + 1 : ℕ) : ℝ) * a j) * (((k + 1 : ℕ) : ℝ) * a k) *
          (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
      intro θ
      dsimp only [f']
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hexp]
    rw [intervalIntegral_finset_sum_aux s 0 Real.pi _ (fun j _ =>
      (by fun_prop : Continuous fun θ : ℝ => ∑ k ∈ s,
        (((j + 1 : ℕ) : ℝ) * a j) * (((k + 1 : ℕ) : ℝ) * a k) *
          (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))).intervalIntegrable 0 Real.pi)]
    have hinner : ∀ j ∈ s,
        (∫ θ in (0 : ℝ)..Real.pi, ∑ k ∈ s,
          (((j + 1 : ℕ) : ℝ) * a j) * (((k + 1 : ℕ) : ℝ) * a k) *
            (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))) =
        (Real.pi / 2) * (((j + 1 : ℕ) : ℝ) * a j) ^ 2 := by
      intro j hj
      rw [intervalIntegral_finset_sum_aux s 0 Real.pi _ (fun k _ =>
        (by fun_prop : Continuous fun θ : ℝ =>
          (((j + 1 : ℕ) : ℝ) * a j) * (((k + 1 : ℕ) : ℝ) * a k) *
            (Real.cos (((j + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))).intervalIntegrable 0 Real.pi)]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos]
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd hj h
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f Real.pi = 0 := by
    dsimp only [f]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Real.sin_nat_mul_pi, mul_zero]
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ)) ^ 4 * (Real.sin θ) ^ 2 ≤
      (Real.pi ^ 4 / 16) * S2 ^ 2 := by
    intro θ hθ
    by_cases h0 : θ = 0
    · subst h0; simp; positivity
    by_cases hpi : θ = Real.pi
    · subst hpi; simp; positivity
    have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
    have hθpi : θ < Real.pi := lt_of_le_of_ne hθ.2 hpi
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hP_sin : (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ)) * Real.sin θ = f θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, U_eval_cos]
    have hleft : (f θ) ^ 2 ≤ θ * ((Real.pi / 2) * S2) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hf_deriv x) (hf'_cont.intervalIntegrable (μ := volume) 0 θ)
      rw [hf0, sub_zero] at hftc
      have hcs := intervalIntegral_sq_cs hθ0.le hf'_cont
      rw [hftc, sub_zero] at hcs
      have hmono : ∫ x in (0 : ℝ)..θ, (f' x) ^ 2 ≤ ∫ x in (0 : ℝ)..Real.pi, (f' x) ^ 2 := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hf'_cont.pow 2).intervalIntegrable (μ := volume) 0 θ)
          ((hf'_cont.pow 2).intervalIntegrable (μ := volume) θ Real.pi)
        have hnn : 0 ≤ ∫ x in θ..Real.pi, (f' x) ^ 2 :=
          intervalIntegral.integral_nonneg hθpi.le fun _ _ => sq_nonneg _
        simp only [Pi.pow_apply] at hadd
        linarith
      rw [hf'_L2] at hmono
      exact hcs.trans (mul_le_mul_of_nonneg_left hmono hθ0.le)
    have hright : (f θ) ^ 2 ≤ (Real.pi - θ) * ((Real.pi / 2) * S2) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hf_deriv x) (hf'_cont.intervalIntegrable (μ := volume) θ Real.pi)
      rw [hfpi, zero_sub] at hftc
      have hcs := intervalIntegral_sq_cs hθpi.le hf'_cont
      have hsq : (∫ x in θ..Real.pi, f' x) ^ 2 = (f θ) ^ 2 := by rw [hftc]; ring
      rw [hsq] at hcs
      have hmono : ∫ x in θ..Real.pi, (f' x) ^ 2 ≤ ∫ x in (0 : ℝ)..Real.pi, (f' x) ^ 2 := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hf'_cont.pow 2).intervalIntegrable (μ := volume) 0 θ)
          ((hf'_cont.pow 2).intervalIntegrable (μ := volume) θ Real.pi)
        have hnn : 0 ≤ ∫ x in (0 : ℝ)..θ, (f' x) ^ 2 :=
          intervalIntegral.integral_nonneg hθ0.le fun _ _ => sq_nonneg _
        simp only [Pi.pow_apply] at hadd
        linarith
      rw [hf'_L2] at hmono
      exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hθpi.le))
    have hsin_lb : (2 / Real.pi) * min θ (Real.pi - θ) ≤ Real.sin θ := by
      rcases le_total θ (Real.pi / 2) with hle | hge
      · rw [min_eq_left (by linarith)]
        exact Real.mul_le_sin hθ0.le hle
      · rw [min_eq_right (by linarith), ← Real.sin_pi_sub]
        exact Real.mul_le_sin (by linarith [hθpi]) (by linarith [hge])
    have hf2_le : (f θ) ^ 2 ≤ min θ (Real.pi - θ) * ((Real.pi / 2) * S2) := by
      rcases le_total θ (Real.pi - θ) with hle | hge
      · rw [min_eq_left hle]; exact hleft
      · rw [min_eq_right hge]; exact hright
    have hquot : (f θ) ^ 2 / Real.sin θ ≤ (Real.pi ^ 2 / 4) * S2 := by
      rw [div_le_iff₀ hsin_pos]
      have h1 : (Real.pi ^ 2 / 4) * S2 * ((2 / Real.pi) * min θ (Real.pi - θ)) =
          min θ (Real.pi - θ) * ((Real.pi / 2) * S2) := by
        field_simp [Real.pi_ne_zero]; ring
      have h2 := mul_le_mul_of_nonneg_left hsin_lb (by positivity : 0 ≤ (Real.pi ^ 2 / 4) * S2)
      linarith
    have hsq_eq : (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ)) ^ 4 * (Real.sin θ) ^ 2 =
        ((f θ) ^ 2 / Real.sin θ) ^ 2 := by
      have h1 : (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ)) = f θ / Real.sin θ := by
        rw [eq_div_iff hsin_pos.ne']; exact hP_sin
      rw [h1]
      field_simp [hsin_pos.ne']
    rw [hsq_eq]
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (f θ) ^ 2 / Real.sin θ) hquot 2
    linarith [show ((Real.pi ^ 2 / 4) * S2) ^ 2 = (Real.pi ^ 4 / 16) * S2 ^ 2 by ring]
  have hint_le : ∫ θ in (0 : ℝ)..Real.pi,
      (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ)) ^ 4 * (Real.sin θ) ^ 2 ≤
      ∫ _ in (0 : ℝ)..Real.pi, (Real.pi ^ 4 / 16) * S2 ^ 2 := by
    have hcont_lhs : Continuous (fun θ : ℝ =>
        (∑ j ∈ s, a j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ)) ^ 4 * (Real.sin θ) ^ 2) := by
      fun_prop
    exact intervalIntegral.integral_mono_on Real.pi_pos.le
      (hcont_lhs.intervalIntegrable (μ := volume) 0 Real.pi)
      (continuous_const.intervalIntegrable (μ := volume) 0 Real.pi) hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 2 / Real.pi)
  have hsimp : 2 / Real.pi * (Real.pi * (Real.pi ^ 4 / 16 * S2 ^ 2)) =
      Real.pi ^ 4 / 8 * S2 ^ 2 := by
    field_simp [Real.pi_ne_zero]; ring
  linarith [hmul, hsimp]

end Section2Chebyshev

end TfcRoute251
