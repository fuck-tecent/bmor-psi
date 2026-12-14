import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxSaffariVaughanWindowTransfer
-- Goldbach-Proofs main commit 2011d4c9fc7f7be272853b60daab09b6d86e995b; author haor.
-- Original source SHA256 07ba254dbafceb7dd9c42de53499fedf86116ca69b8c131ec9b000c7474bd094.
-- Adapted with task-local names.

open MeasureTheory Set Filter
open scoped Interval Topology
namespace Conjectures.Goldbach

theorem StepWindowOwnedSaffariVaughanWindowTransfer :
by
  classical
  exact
    ∀ (F : ℝ → ℂ) (Y h E M : ℝ), Measurable F → 0 < Y → 0 < h → h ≤ Y →
      0 ≤ E → 0 ≤ M → (∀ x, ‖F x‖ ≤ M) →
      (∀ v ∈ Set.Icc (0 : ℝ) (2*h/Y),
        (∫ x in Set.Icc Y (3*Y), ‖F (x*(1+v))-F x‖^2) ≤ E) →
      (∫ x in Set.Icc Y (2*Y), ‖F (x+h)-F x‖^2) ≤ 10*E := by
  intro F X h B K hm hX hh hsmall _ _ hK hrel
  let r := h/X
  have rp : 0 < r := div_pos hh hX
  have xr : X*r = h := by dsimp [r]; field_simp
  let D (y d : ℝ) := ‖F ((1+d)*y)-F y‖^2
  let A (y s : ℝ) := ‖F (y+s)-F y‖^2
  have dm : Measurable (Function.uncurry D) :=
    ((hm.comp ((measurable_const.add measurable_snd).mul measurable_fst)).sub (hm.comp measurable_fst)).norm.pow_const 2
  have am : Measurable (Function.uncurry A) :=
    ((hm.comp (measurable_fst.add measurable_snd)).sub (hm.comp measurable_fst)).norm.pow_const 2
  have simple (a b : ℝ) : ‖F a-F b‖^2 ≤ (2*K)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith only [norm_sub_le (F a) (F b),hK a,hK b]
  have intD (y c e : ℝ) : IntervalIntegrable (D y) volume c e := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ : ℝ => (2*K)^2) intervalIntegrable_const
    · exact (dm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by change ‖‖F ((1+t)*y)-F y‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple ((1+t)*y) y)
  have intA (y c e : ℝ) : IntervalIntegrable (A y) volume c e := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ : ℝ => (2*K)^2) intervalIntegrable_const
    · exact (am.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by change ‖‖F (y+t)-F y‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple (y+t) y)
  have scaled (y a b : ℝ) (yp : 0<y) :
      (∫ s in a..b, A y s) = y*(∫ d in a/y..b/y, D y d) := by
    rw [← smul_eq_mul,← intervalIntegral.integral_comp_div (D y) yp.ne']
    apply intervalIntegral.integral_congr
    intro s _
    simp only [A,D,show (1+s/y)*y=y+s by field_simp]
  let J (l y : ℝ) := ∫ d in l..2*r, D y d
  have rect (l : ℝ) (hl : 0 ≤ l) (lu : l ≤ 2*r) :
      (∀ a b, IntervalIntegrable (J l) volume a b) ∧
      (∀ y, 0 ≤ J l y) ∧ (∫ y in X..3*X, J l y) ≤ (2*r-l)*B := by
    let u := 2*r
    have lu : l ≤ u := lu
    let G (y : ℝ) := ∫ d in l..u, D y d
    have rel (v : ℝ) (hv : v ∈ Icc l u) : (∫ y in X..3*X, D y v) ≤ B := by
      have hv' : v ∈ Icc (0:ℝ) (2*h/X) := ⟨hl.trans hv.1, by simpa [u,r,mul_div_assoc] using hv.2⟩
      have e := hrel v hv'
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show X ≤ 3*X by linarith)] at e
      simpa only [D,mul_comm (1+v)] using e
    have dBound (s e : ℝ) : IntegrableOn (Function.uncurry D) (uIoc s e ×ˢ uIoc l u) := by
      have meas : volume (uIoc s e ×ˢ uIoc l u) ≠ ⊤ := by
        apply ne_of_lt
        exact (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt
          (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
      apply (integrableOn_const (C:=(2*K)^2) meas).mono' dm.aestronglyMeasurable
      exact Eventually.of_forall (fun p => by
        change ‖‖F ((1+p.2)*p.1)-F p.1‖^2‖ ≤ (2*K)^2
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact simple _ _)
    have jpos (y : ℝ) : 0 ≤ G y := intervalIntegral.integral_nonneg lu (fun _ _ => sq_nonneg _)
    have jupper (y : ℝ) : G y ≤ (u-l)*(2*K)^2 := by
      have h := intervalIntegral.integral_mono_on lu (intD y l u)
        (intervalIntegrable_const (a:=l) (b:=u) (c:=(2*K)^2) (μ:=volume)) (fun d _ => simple ((1+d)*y) y)
      simpa only [G,D, intervalIntegral.integral_const,smul_eq_mul] using h
    have jM : Measurable G := by
      have eq : G = fun y => ∫ d in Ioc l u, D y d := by
        funext y
        exact intervalIntegral.integral_of_le lu
      rw [eq]
      exact dm.stronglyMeasurable.integral_prod_right' |>.measurable
    have intG (a b : ℝ) : IntervalIntegrable G volume a b := by
      apply IntervalIntegrable.mono_fun' (g:=fun _ => (u-l)*(2*K)^2) intervalIntegrable_const jM.aestronglyMeasurable
      exact Eventually.of_forall (fun y => by change ‖G y‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (jpos _)]; exact jupper y)
    have full : (∫ y in X..3*X, G y) ≤ (u-l)*B := by
      change (∫ y in X..3*X, ∫ d in l..u, D y d) ≤ _
      rw [intervalIntegral_intervalIntegral_swap (dBound X (3*X))]
      have ifu : IntervalIntegrable (fun d => ∫ y in X..3*X, D y d) volume l u := by
        apply intervalIntegrable_iff.2
        rw [uIoc_of_le lu]
        have x3 : X≤3*X := by linarith
        have ded : Integrable (Function.uncurry D)
            ((volume.restrict (Ioc X (3*X))).prod (volume.restrict (Ioc l u))) := by
          rw [Measure.prod_restrict,← Measure.volume_eq_prod]
          simpa only [uIoc_of_le x3,uIoc_of_le lu,IntegrableOn] using dBound X (3*X)
        simp_rw [intervalIntegral.integral_of_le x3]
        exact ded.integral_prod_right
      have h := intervalIntegral.integral_mono_on lu ifu
        (intervalIntegrable_const (a:=l) (b:=u) (c:=B) (μ:=volume)) rel
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
    exact ⟨intG, jpos, full⟩
  have ix : X ≤ 2*X := by linarith
  obtain ⟨ir,pr,br⟩ := rect r rp.le (by linarith)
  obtain ⟨iz,pz,bz⟩ := rect 0 le_rfl (by linarith)
  have point (y : ℝ) (hy : y∈Icc X (2*X)) :
      r*A y h ≤ 2*(J r y + 2*J 0 (y+h)) := by
    have yp := hX.trans_le hy.1
    have zp := add_pos yp hh
    have yh : h ≤ y := hsmall.trans hy.1
    have hry : h ≤ y*r := by rw [← xr]; gcongr; exact hy.1
    have one (y s : ℝ) : A y h ≤ 2*(A y s + A (y+h) (s-h)) := by
      have eq : F (y+h)-F y = (F (y+s)-F y)-(F (y+h+(s-h))-F (y+h)) := by
        rw [show y+h+(s-h)=y+s by ring]; abel
      have hn : ‖F (y+h)-F y‖ ≤ ‖F (y+s)-F y‖+‖F (y+h+(s-h))-F (y+h)‖ := by
        calc _ = ‖(F (y+s)-F y)-(F (y+h+(s-h))-F (y+h))‖ := congrArg norm eq
             _ ≤ _ := norm_sub_le ..
      dsimp only [A]; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
        sq_nonneg (‖F (y+s)-F y‖-‖F (y+h+(s-h))-F (y+h)‖)]
    let a := y*r
    let b := y*(2*r)
    have ab : a ≤ b := by dsimp [a,b]; nlinarith [mul_pos yp rp]
    have ia := intA y a b
    have ib : IntervalIntegrable (fun s => A (y+h) (s-h)) volume a b := by
      simpa only [sub_eq_add_neg,neg_neg,add_assoc,neg_add_cancel,add_zero] using
        (intA (y+h) (a+(-h)) (b+(-h))).comp_add_right (-h)
    have hb := intervalIntegral.integral_mono_on ab
      (intervalIntegrable_const (a:=a) (b:=b) (c:=A y h) (μ:=volume))
      ((ia.add ib).const_mul 2) (fun s _ => one y s)
    change (∫ _s : ℝ in a..b, A y h) ≤ ∫ s : ℝ in a..b, 2*(A y s + A (y+h) (s-h)) at hb
    have i2 : (∫ s in a..b, A (y+h) (s-h)) = ∫ s in a-h..b-h, A (y+h) s := by
      simp only [sub_eq_add_neg,intervalIntegral.integral_comp_add_right]
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ia ib,i2,scaled y a b yp,scaled (y+h) (a-h) (b-h) zp] at hb
    have ha : a/y = r := by dsimp [a]; field_simp
    have hbb : b/y = 2*r := by dsimp [b]; field_simp
    rw [ha,hbb] at hb
    have bound : (∫ d in (a-h)/(y+h)..(b-h)/(y+h), D (y+h) d) ≤ J 0 (y+h) := by
      apply intervalIntegral.integral_mono_interval _ (div_le_div_of_nonneg_right (by linarith : a-h ≤ b-h) zp.le)
        _ (Eventually.of_forall fun _ => sq_nonneg _) (intD (y+h) 0 (2*r))
      · exact div_nonneg (sub_nonneg.2 hry) zp.le
      · apply (div_le_iff₀ zp).2
        dsimp [b]; nlinarith [mul_pos hh rp]
    change (b-a)*A y h ≤ 2*(y*J r y + (y+h)*_) at hb
    have bb : b-a=y*r := by dsimp [a,b];ring
    rw [bb] at hb
    apply le_of_mul_le_mul_left (a := y) _ yp
    nlinarith only [hb,mul_le_mul_of_nonneg_left bound zp.le,
      mul_le_mul_of_nonneg_right yh (pz (y+h))]
  have js : (∫ y in X..2*X, J r y) ≤ (2*r-r)*B :=
    (intervalIntegral.integral_mono_interval le_rfl ix (by linarith : 2*X ≤ 3*X)
      (Eventually.of_forall pr) (ir X (3*X))).trans br
  have jt : (∫ y in X..2*X, J 0 (y+h)) ≤ (2*r-0)*B := by
    rw [intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_mono_interval (by linarith : X≤X+h)
      (by linarith) (by linarith : 2*X+h≤3*X) (Eventually.of_forall pz) (iz X (3*X))).trans bz
  have iA : IntervalIntegrable (fun y => A y h) volume X (2*X) :=
    IntervalIntegrable.mono_fun' (g:=fun _ => (2*K)^2) intervalIntegrable_const
      (am.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Eventually.of_forall fun y => by
        change ‖‖F (y+h)-F y‖^2‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple _ _)
  have it : IntervalIntegrable (fun y => J 0 (y+h)) volume X (2*X) := by
    simpa only [add_sub_cancel_right] using (iz (X+h) (2*X+h)).comp_add_right h
  have z := intervalIntegral.integral_mono_on ix (iA.const_mul r)
    (((ir X (2*X)).add (it.const_mul 2)).const_mul 2) point
  change (∫ y in X..2*X, r*A y h) ≤ ∫ y in X..2*X, 2*(J r y + 2*J 0 (y+h)) at z
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ir X (2*X)) (it.const_mul 2),intervalIntegral.integral_const_mul] at z
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ix]
  change (∫ y in X..2*X, A y h) ≤ 10*B
  apply le_of_mul_le_mul_left (a := r) _ rp
  linarith only [z,js,jt]

end Conjectures.Goldbach
