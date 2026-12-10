import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The Euler series bound extends vege114514’s argument in AlpogeRoutePostGrhAnchoredLogDerivative, commit 3ac12e9bb. -/
/- The Dirichlet-series comparison extends `AlpogeAnchored.anchorEuler` from
`Conjectures/Goldbach/AlpogeRoutePostGrhAnchoredLogDerivative.lean`, Goldbach-Proofs
revision 3ac12e9bb, to the closed half-plane Re(s) ≥ 2. -/
namespace WindowEuler
open Complex Set Filter MeasureTheory
open scoped Topology
private theorem tail_rpow {p : ℝ} (hp : p < -1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ p) ≤ 1 / (-p - 1) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ p) (Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab (by linarith)
  have hp' := AntitoneOn.tsum_comp_add_le_integral 1 hanti
    (integrableOn_Ioi_rpow_of_lt hp zero_lt_one) (fun t ht => Real.rpow_nonneg (by linarith [show 1 < t from ht]) _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow] at hp'
  rw [show -p - 1 = -(p + 1) by ring, div_neg, ← neg_div]
  exact hp'

private theorem log_le_sqrt_pos {y : ℝ} (hy : 0 < y) : Real.log y ≤ Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y / 2 by positivity)
  rw [Real.log_div hs.ne' (by norm_num), Real.log_sqrt hy.le] at h
  linarith [Real.log_two_lt_d9]

theorem norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (hs2 : 2 ≤ s.re) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1] at hL
  change ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2
  rw [← norm_neg, ← neg_div, ← hL]
  let T (n : ℕ) := LSeries.term ((fun n : ℕ => χ n) *
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n
  have hTs : Summable T := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hts : ‖∑' n : ℕ, T n‖ ≤ ∑' n : ℕ, ‖T n‖ := norm_tsum_le_tsum_norm hTs.norm
  refine hts.trans ?_
  rw [← hTs.norm.sum_add_tsum_nat_add 2]
  have h0 : T 0 = 0 := by simp [T, LSeries.term]
  have h1 : T 1 = 0 := by simp [T, LSeries.term]
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, norm_zero, add_zero, zero_add]
  refine ((hTs.norm.comp_injective (add_left_injective 2)).tsum_le_tsum ?_
      ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).comp_injective
        (add_left_injective 2))).trans ?_
  · intro n
    have hn : 0 < n + 2 := by omega
    have hnR : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr hn
    have hlam : 0 ≤ ArithmeticFunction.vonMangoldt (n + 2) := ArithmeticFunction.vonMangoldt_nonneg
    change ‖T (n + 2)‖ ≤ ((n + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ)
    simp only [T, LSeries.term, Nat.ne_of_gt hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hlam, Complex.norm_natCast_cpow_of_pos hn]
    have hbase : 1 ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    calc _ ≤ Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ s.re := by
          exact div_le_div_of_nonneg_right
            ((mul_le_of_le_one_left hlam (χ.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log)
            (Real.rpow_nonneg hnR.le _)
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.log_nonneg hbase) (Real.rpow_pos_of_pos hnR _)
            (Real.rpow_le_rpow_of_exponent_le hbase hs2)
      _ ≤ Real.sqrt ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) := by
          gcongr; exact log_le_sqrt_pos hnR
      _ = ((n + 2 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hnR]
          norm_num
  · exact (tail_rpow (by norm_num : (-3 / 2 : ℝ) < -1)).trans (by norm_num)

theorem re_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) (hz : 2 ≤ z.re) :
    (deriv χ.LFunction z / χ.LFunction z).re ≤ 2 :=
  (Complex.re_le_norm _).trans (norm_le χ z hz)

end WindowEuler

namespace WindowFinite
open Set Filter Complex

theorem finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (y U : ℝ) :
    {γ : ℝ | χ.completedLFunction (((1/2+(0:ℝ) : ℝ):ℂ)+(γ:ℂ)*Complex.I) = 0 ∧
      |γ-y| ≤ U}.Finite := by
  let line := fun γ : ℝ => (((1/2+(0:ℝ) : ℝ):ℂ)+(γ:ℂ)*Complex.I)
  let K := line '' Icc (y-U) (y+U)
  have hK : IsCompact K := isCompact_Icc.image (by dsimp [line]; fun_prop)
  have han : AnalyticOnNhd ℂ χ.completedLFunction univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have htwo : χ.completedLFunction 2 ≠ 0 :=
    χ.completedLFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have hd := han.preimage_zero_mem_codiscreteWithin htwo (mem_univ _) isConnected_univ
  have hf : {z ∈ K | χ.completedLFunction z = 0}.Finite :=
    (hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ K) hd)).subset
      (fun z hz => ⟨hz.1,by simp [hz.2]⟩)
  apply (hf.image Complex.im).subset
  intro γ hγ
  obtain ⟨hz,hu⟩ := hγ
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  refine ⟨line γ, ⟨⟨γ, ⟨by linarith, by linarith⟩, rfl⟩, hz⟩, ?_⟩
  simp [line]

end WindowFinite

namespace WindowKernel

noncomputable def point (u y : ℝ) : ℂ := ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I

theorem tail_term {η U γ y : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1/16)
    (hU : 2 ≤ U) (hgap : U < |γ-y|) (m : ℕ) :
    ‖(m:ℂ)*((point η y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)‖ ≤
      (5/U)*((m:ℝ)*U/(U^2+(y-γ)^2)) := by
  let a := point η y - point 0 γ
  let b := point (5/2) y - point 0 γ
  have ha : a.im = y-γ := by simp [a,point]
  have hb : b.im = y-γ := by simp [b,point]
  have hba : b-a = ((5/2-η:ℝ):ℂ) := by
    dsimp [a,b,point]
    push_cast
    ring
  rw [abs_sub_comm γ y] at hgap
  have hUp : 0 < U := by linarith
  have hx : 0 < |y-γ| := hUp.trans hgap
  have h₁ : |y-γ| ≤ ‖a‖ := ha ▸ Complex.abs_im_le_norm a
  have h₂ : |y-γ| ≤ ‖b‖ := hb ▸ Complex.abs_im_le_norm b
  have ha0 := norm_pos_iff.mp (hx.trans_le h₁)
  have hb0 := norm_pos_iff.mp (hx.trans_le h₂)
  have hab : a⁻¹-b⁻¹ = (b-a)/(a*b) := by field_simp
  have hd : 0 < U^2+(y-γ)^2 := by positivity
  have hprod : (y-γ)^2 ≤ ‖a‖*‖b‖ := by
    simpa only [← sq, sq_abs] using mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)
  have hsq : U^2 ≤ (y-γ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hUp.le hgap.le 2
  have hnum : 0 ≤ 5/2-η := by linarith
  have bound : (5/2-η)/(‖a‖*‖b‖) ≤ 5/(U^2+(y-γ)^2) := by
    apply (div_le_div_iff₀ (mul_pos (hx.trans_le h₁) (hx.trans_le h₂)) hd).mpr
    calc
      _ ≤ (5/2)*(U^2+(y-γ)^2) := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ ≤ _ := by linarith
  change ‖(m:ℂ)*(a⁻¹-b⁻¹)‖ ≤ _
  rw [norm_mul,Complex.norm_natCast,hab,norm_div,hba,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hnum,norm_mul]
  calc
    _ ≤ (m:ℝ)*(5/(U^2+(y-γ)^2)) := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg m)
    _ = _ := by field_simp

end WindowKernel

namespace WindowTail
open scoped Classical

theorem sum_bound {ι : Type*} (g : Set ι) (k : ι → ℂ) (z : ι → ℝ) (c : ℝ)
    (hk : Summable (fun i => ‖k i‖)) (hz : Summable z) (hc : 0 ≤ c)
    (hn : ∀ i, 0 ≤ z i) (hb : ∀ i ∉ g, ‖k i‖ ≤ c*z i) :
    ‖(∑' i, k i) - (∑' i, if i ∈ g then k i else 0)‖ ≤ c * ∑' i, z i := by
  classical
  let tail := fun i => if i ∈ g then 0 else k i
  have ht : Summable (fun i => ‖tail i‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hk
    by_cases hi : i ∈ g <;> simp [tail,hi]
  have hpart : Summable (fun i => if i ∈ g then k i else 0) := hk.of_norm.indicator g
  have he : (∑' i, k i) - (∑' i, if i ∈ g then k i else 0) = ∑' i, tail i := by
    rw [← hk.of_norm.tsum_sub hpart]
    exact tsum_congr (fun i => by by_cases hi : i ∈ g <;> simp [tail,hi])
  rw [he]
  calc
    _ ≤ ∑' i, ‖tail i‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' i, c*z i := by
      apply ht.tsum_le_tsum _ (hz.mul_left c)
      intro i
      by_cases hi : i ∈ g
      · simpa [tail,hi] using mul_nonneg hc (hn i)
      · simpa [tail,hi] using hb i hi
    _ = _ := tsum_mul_left

end WindowTail

/- The complex Stirling estimate and the real-axis comparison are supplied by
the Backlund and GammaSolution components of ZetaZeroCountExplicit. -/
namespace AnchoredWindowGamma

open Conjectures.Goldbach.ZetaZeroCountExplicitAux

private theorem digamma_bound (w : ℂ) (hw : 1 ≤ w.re) :
    (Complex.digamma w).re ≤ Real.log ‖w‖ + 3 := by
  have hr : 0 < w.re := by linarith
  have hn : w.re ≤ ‖w‖ := Complex.re_le_norm _
  by_cases hi : |w.im| ≤ 1
  · have hd := TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
      (N := 1) le_rfl (z₁ := w) (z₂ := (w.re : ℂ)) hw (by simpa)
    have hdist : ‖w - (w.re : ℂ)‖ ≤ |w.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im (w - (w.re : ℂ))
    have hre := Complex.re_le_norm (Complex.digamma w - Complex.digamma (w.re : ℂ))
    rw [Complex.sub_re, GammaSolution.digamma_ofReal hr, Complex.ofReal_re] at hre
    rw [GammaSolution.digamma_ofReal hr] at hd
    have hg := (GammaSolution.deriv_log_Gamma_le_log_le hr).1
    have hl := Real.log_le_log hr hn
    linarith
  · have ht : 1 ≤ |w.im| := le_of_lt (lt_of_not_ge hi)
    have hd := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling
      (w := w) hr (by linarith : 1/2 ≤ |w.im|)
    have hre := Complex.re_le_norm (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w)
    rw [Complex.add_re, Complex.sub_re, Complex.log_re] at hre
    have hinv : 0 ≤ ((1/2 : ℂ) / w).re := by
      rw [Complex.div_re]
      norm_num
      exact div_nonneg (mul_nonneg (by norm_num) hr.le) (Complex.normSq_nonneg _)
    have hsq : 1 ≤ w.im ^ 2 := by nlinarith [sq_abs w.im, sq_nonneg (|w.im| - 1)]
    have hdiv : 3 / w.im ^ 2 ≤ 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith

theorem gamma_bound (u y : ℝ) (a : ℂ) (hu : 2 ≤ u) (ha : a = 0 ∨ a = 1) :
    let w : ℂ := ((((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I) + a) / 2
    (deriv Complex.Gamma w / Complex.Gamma w).re ≤ Real.log (2 + u + |y|) + 3 := by
  intro w
  have haR : 0 ≤ a.re ∧ a.re ≤ 1 ∧ a.im = 0 := by
    rcases ha with rfl | rfl <;> norm_num
  have hR : w.re = (1/2 + u + a.re)/2 := by simp [w, Complex.mul_re]
  have hI : w.im = y/2 := by simp [w, Complex.mul_im, haR.2.2]
  have hR₁ : 1 ≤ w.re := by linarith [haR.1]
  have hnorm : ‖w‖ ≤ 2 + u + |y| := by
    apply (Complex.norm_le_abs_re_add_abs_im w).trans
    rw [abs_of_nonneg (by linarith : 0 ≤ w.re), hI, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg y, haR.2.1]
  have hpos : 0 < ‖w‖ := by linarith [Complex.re_le_norm w]
  change (Complex.digamma w).re ≤ _
  linarith only [digamma_bound w hR₁, Real.log_le_log hpos hnorm]

end AnchoredWindowGamma

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (η y U : ℝ), 0 < η → η ≤ 1/16 → 2 ≤ U →
      let s := point η y
      let S := point (5/2) y
      let a := P q χ
      let group := {γ : ℝ | χ.completedLFunction (point 0 γ) = 0 ∧ |γ-y| ≤ U}
      group.Finite ∧
      ‖D q χ s-D q χ S-(G ((S+a)/2)-G ((s+a)/2))/2 -
          (∑' γ : ℝ, if γ ∈ group then K q χ η y γ else 0)‖ ≤
        (5/U)*(4+Real.log ((q : ℝ)*(2+U+|y|))/2)) := by
  classical
  dsimp only
  intro grh q _ hq χ hp η y U hη hη₁ hU
  let p := WindowKernel.point
  let m (γ : ℝ) := (analyticOrderAt χ.completedLFunction (p 0 γ)).toNat
  let k (γ : ℝ) := (m γ : ℂ) * ((p η y-p 0 γ)⁻¹-(p (5/2) y-p 0 γ)⁻¹)
  let z (γ : ℝ) := (m γ : ℝ)*U/(U^2+(y-γ)^2)
  let a : ℂ := if χ (-1 : ZMod q) = 1 then 0 else 1
  let D (w : ℂ) := deriv χ.LFunction w / χ.LFunction w
  let G (w : ℂ) := deriv Complex.Gamma w / Complex.Gamma w
  let g : Set ℝ := {γ | χ.completedLFunction (p 0 γ) = 0 ∧ |γ-y| ≤ U}
  have hU₀ : 0 < U := by linarith
  have hc : χ ≠ 1 := by
    intro e
    rw [e, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    omega
  change g.Finite ∧ ‖D (p η y) - D (p (5/2) y) -
    (G ((p (5/2) y+a)/2) - G ((p η y+a)/2))/2 -
    (∑' γ : ℝ, if γ ∈ g then k γ else 0)‖ ≤ _
  refine ⟨WindowFinite.finite χ hc y U, ?_⟩
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity grh q hq χ hp η y hη
  have t := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity grh q hq χ hp U y hU₀
  have hk : Summable (fun γ => ‖k γ‖) := h.1
  have hx : D (p η y)-D (p (5/2) y) = (∑' γ, k γ) +
      (G ((p (5/2) y+a)/2)-G ((p η y+a)/2))/2 := h.2.1
  have hz : Summable z := t.2.2.1
  have he : (∑' γ, z γ) = (D (p U y)).re+Real.log ((q:ℝ)/Real.pi)/2+
      (G ((p U y+a)/2)).re/2 := t.2.2.2
  have hzn (γ : ℝ) : 0 ≤ z γ := by dsimp [z]; positivity
  have hc₀ : 0 ≤ 5/U := by positivity
  have hb (γ : ℝ) (hγ : γ ∉ g) : ‖k γ‖ ≤ (5/U)*z γ := by
    by_cases hw : |γ-y| ≤ U
    · have hn : χ.completedLFunction (p 0 γ) ≠ 0 := fun he => hγ ⟨he,hw⟩
      have hm : m γ = 0 := by
        simp [m, analyticOrderAt_eq_zero.mpr (Or.inr hn)]
      simp [k,z,hm]
    · exact WindowKernel.tail_term hη hη₁ hU (lt_of_not_ge hw) (m γ)
  have htrunc : (∑' γ : ℝ, if γ ∈ g then k γ else 0) =
      ∑' γ : ℝ, @ite ℂ (γ ∈ g) (Classical.propDecidable _) (k γ) 0 := by
    apply tsum_congr
    intro γ
    by_cases hh : γ ∈ g <;> simp [hh]
  rw [hx, add_sub_cancel_right, htrunc]
  refine (WindowTail.sum_bound g k z (5/U) hk hz hc₀ hzn hb).trans
    (mul_le_mul_of_nonneg_left ?_ hc₀)
  rw [he]
  have hd : (D (p U y)).re ≤ 2 := by
    apply WindowEuler.re_le
    dsimp [p, WindowKernel.point]
    norm_num [Complex.add_re, Complex.mul_re]
    linarith
  have ha : a = 0 ∨ a = 1 := by dsimp [a]; split <;> simp
  have hg : (G ((p U y+a)/2)).re ≤ Real.log (2+U+|y|)+3 :=
    AnchoredWindowGamma.gamma_bound U y a hU ha
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hx₀ : 0 < 2+U+|y| := by positivity
  have hl : Real.log ((q:ℝ)/Real.pi) ≤ Real.log (q:ℝ) :=
    Real.log_le_log (by positivity) (div_le_self hq₀.le (by linarith [Real.pi_gt_three]))
  rw [Real.log_mul hq₀.ne' hx₀.ne']
  linarith
