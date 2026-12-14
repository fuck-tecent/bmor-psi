import Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving.DensityEstimate
-- Portions adapted from the Left to Solve proof by @harvitronix, revision bae1992357332e9d0a67ea089a110732d6fdc330.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
-- Ported to version 4.36.0. The repository LICENSE provides the full license.

open DirichletCharacter Filter Finset MeasureTheory Metric Topology
noncomputable section

namespace GreenContourHeight
open Set Complex
open scoped Classical
theorem gap (S : Finset ℝ) (T : ℝ) : ∃ t ∈ Set.Icc T (T+1),
    ∀ x ∈ S, 1/(2*((S.card:ℝ)+1)) ≤ |x-t| := by
  let d := 1/(2*((S.card:ℝ)+1))
  by_contra! bad
  have cover : Set.Icc T (T+1) ⊆ ⋃ x ∈ S, ball x d := by
    intro y hy
    obtain ⟨x,hx,h⟩ := bad y hy
    exact Set.mem_iUnion₂.mpr ⟨x,hx, by simpa [d,mem_ball,Real.dist_eq,abs_sub_comm] using h⟩
  have h := (measure_mono (μ:=volume) cover).trans (measure_biUnion_finset_le S _)
  simp only [Real.volume_Icc,add_sub_cancel_left,ENNReal.ofReal_one,Real.volume_ball,sum_const,nsmul_eq_mul] at h
  have htr := ENNReal.toReal_mono (by finiteness) h
  have hd : 0 ≤ 2*d := by dsimp [d]; positivity
  simp only [ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_natCast, ENNReal.toReal_ofReal hd] at htr
  dsimp [d] at htr
  field_simp at htr
  linarith
end GreenContourHeight

namespace GreenRamp
open GreenDisk Set Complex GlobalTheory.Lin
open scoped Classical
theorem separated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) {W : ℝ} (hW : 0≤W)
    (h1 : s≠1) (hs : dist s (2+s.im*I)≤3/2)
    (hsep : ∀ w : ℂ, w≠1 → LFunction χ w=0 → 1≤W*‖s-w‖) :
    LFunction χ s≠0 ∧ ‖logDeriv (LFunction χ) s‖ ≤
      (1+W)*(diskConstant*Real.log (q*(|s.im|+2)))+‖(s-1)⁻¹‖ := by
  have hz : LFunction χ s≠0 := fun hz => by have hh := hsep s h1 hz; norm_num at hh
  refine ⟨hz,?_⟩
  let J := Real.log ((q:ℝ)*(|s.im|+2))
  obtain ⟨hf,ct,he⟩ := entire_expansion χ s.im 0 (by norm_num : (0:ℝ)<1/10) (by linarith : 1/10+dist s (2+s.im*I)≤8/5) (entire_ne χ h1 hz)
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at he ct
  simp only [pow_zero,one_mul,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,Nat.zero_add,pow_one] at he
  let V := ∑ w∈hf.toFinset,(ord χ w:ℂ)/(s-w)
  have hV : ‖V‖ ≤ W*(diskConstant*J) := calc
    _ ≤ ∑ w∈hf.toFinset, ‖(ord χ w:ℂ)/(s-w)‖ := norm_sum_le _ _
    _ ≤ ∑ w∈hf.toFinset, W*(ord χ w:ℝ) := by
      apply sum_le_sum; intro w hw
      obtain ⟨_,h1,hz⟩ := hf.mem_toFinset.mp hw
      have h := hsep w (fun e => LFunction_ne_zero_of_one_le_re χ h1 (by simp [e]) hz) hz
      have hd : 0<‖s-w‖ := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hW hn]
      rw [norm_div,norm_natCast,div_le_iff₀ hd]
      nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (ord χ w) : (0:ℝ)≤_)]
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ct hW
  change ‖logDeriv (entire χ) s-V‖ ≤ diskConstant*J at he
  have hx := norm_le_norm_sub_add (logDeriv (entire χ) s) V
  have hpol := entire_pole χ h1 hz
  change logDeriv (entire χ) s=(if χ=1 then (1:ℂ) else 0)/(s-1)+logDeriv (LFunction χ) s at hpol
  change ‖logDeriv (LFunction χ) s‖ ≤ _
  have hb : ‖logDeriv (LFunction χ) s‖ ≤ ‖logDeriv (entire χ) s‖+‖(s-1)⁻¹‖ := by
    split_ifs at hpol with hp
    · rw [one_div] at hpol
      calc _ = ‖logDeriv (entire χ) s - (s-1)⁻¹‖ := by rw [hpol,add_sub_cancel_left]
           _ ≤ _ := norm_sub_le _ _
    · simpa [hpol] using le_add_of_nonneg_right (a:=‖logDeriv (LFunction χ) s‖) (norm_nonneg ((s-1)⁻¹))
  change ‖_‖ ≤ (1+W)*(diskConstant*J)+_
  nlinarith only [hb,hx,he,hV]
end GreenRamp

namespace GreenRamp
open Complex GlobalTheory.Lin GreenContourHeight
open scoped Classical
theorem boundary_lines : ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (H : ℝ), 5≤H → ∃ a τ : ℝ, 54/64≤a ∧ a≤55/64 ∧ H≤τ ∧ τ≤H+1 ∧
    ∀ s : ℂ, a ≤ s.re → s.re≤2 → |s.im|≤τ → (s.re=a ∨ |s.im|=τ) →
    LFunction χ s≠0 ∧ ‖deriv (LFunction χ) s/LFunction χ s‖ ≤ D*H*Real.log (3*q*(H+3))^2 := by
  obtain ⟨C,hC,box⟩ := GreenDisk.precise_count
  let K := GreenDisk.diskConstant
  have hK : 0<K := GreenDisk.diskConstant_pos
  refine ⟨(512*C+129)*K+16,by positivity,?_⟩
  intro q _ χ H hH
  obtain ⟨hf,hct⟩ := box q χ (H+3) (by linarith)
  let S := hf.toFinset
  let X := (S.image (fun z => 64*z.re-54)) ∪ (S.image (fun z => |z.im|-H))
  obtain ⟨y,hy,sep⟩ := gap X 0
  let a := (54+y)/64
  let τ := H+y
  have hy0 : 0≤y := hy.1
  have hy1 : y≤1 := by simpa using hy.2
  refine ⟨a,τ,by dsimp [a]; linarith,by dsimp [a]; linarith,by dsimp [τ]; linarith,by dsimp [τ]; linarith,?_⟩
  intro s hsr hsr' hsi edge
  let W : ℝ := 128*(X.card+1)
  have hW : 128≤W := by dsimp [W]; linarith [Nat.cast_nonneg X.card (α:=ℝ)]
  have ha : 54/64 ≤ s.re := by dsimp [a] at hsr; linarith
  have hh : |s.im|≤H+1 := by dsimp [τ] at hsi; linarith
  have hdist (w : ℂ) (hw1 : w≠1) (hw : LFunction χ w=0) : 1≤W*‖s-w‖ := by
    have hre : |w.re-s.re|≤‖s-w‖ := by simpa [abs_sub_comm,sub_re] using abs_re_le_norm (s-w)
    have him : abs (|w.im|-|s.im|)≤‖s-w‖ := (abs_abs_sub_abs_le_abs_sub ..).trans
      (by simpa [abs_sub_comm,sub_im] using abs_im_le_norm (s-w))
    by_cases hm : w∈S
    · have hx : 0<2*((X.card:ℝ)+1) := by positivity
      rcases edge with he|he
      · have h := (div_le_iff₀ hx).mp (sep _ (mem_union_left _ (mem_image_of_mem _ hm)))
        rw [show 64*w.re-54-y=64*(w.re-s.re) by rw [he]; dsimp [a]; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)] at h
        dsimp [W]
        nlinarith only [h,mul_le_mul_of_nonneg_right hre (by positivity : 0≤(X.card:ℝ)+1)]
      · have h := (div_le_iff₀ hx).mp (sep _ (mem_union_right _ (mem_image_of_mem _ hm)))
        rw [show |w.im|-H-y=|w.im|-|s.im| by rw [he]; dsimp [τ]; ring] at h
        dsimp [W]
        nlinarith only [h,mul_le_mul_of_nonneg_right him (by positivity : 0≤(X.card:ℝ)+1),mul_nonneg (norm_nonneg (s-w)) (by positivity : 0≤(X.card:ℝ)+1)]
    have dist : 1/4≤‖s-w‖ := by
      by_contra! near
      have mid := lt_of_not_ge (fun h => LFunction_ne_zero_of_one_le_re χ (.inr hw1) h hw)
      exact hm (hf.mem_toFinset.mpr ⟨by linarith [(abs_le.mp (hre.trans near.le)).1],
        mid,by linarith [(abs_le.mp (him.trans near.le)).2],hw⟩)
    nlinarith only [mul_le_mul hW dist (by norm_num : (0:ℝ)≤1/4) (by linarith : 0≤W)]
  have hgap : 1/16≤‖s-1‖ := by
    rcases edge with e | e
    · have h := abs_re_le_norm (s-1)
      rw [sub_re,one_re,e,abs_of_nonpos (by dsimp [a]; linarith)] at h
      dsimp [a] at h; linarith
    · have h := abs_im_le_norm (s-1); simp only [sub_im,one_im,sub_zero,e] at h
      dsimp [τ] at h; linarith
  have h1 : s≠1 := by rintro rfl; simp at hgap; linarith
  have hn : dist s (2+s.im*I) ≤ 3/2 := by
    rw [dist_eq_norm,show s-(2+s.im*I)=((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp,
      norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]; linarith
  have bd := separated χ s (by linarith : 0≤W) h1 hn hdist
  refine ⟨bd.1,bd.2.trans ?_⟩
  let L := Real.log (3*q*(H+3))
  have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.one_le
  have hL : 1≤L := by
    apply (Real.le_log_iff_exp_le (by positivity)).2
    nlinarith [Real.exp_one_lt_three,mul_le_mul_of_nonneg_right hq (by linarith : 0≤H+3)]
  have card : (S.card:ℝ)≤C*(H+3)*L := by
    have h := sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (g:=fun z => (ord χ z:ℝ)) (fun z hz => ?_)
    · simpa using h.trans hct
    · obtain ⟨_,hr,_,hz'⟩ := hf.mem_toFinset.mp hz
      exact_mod_cast GreenDisk.one_le_order χ (fun e => by simp [e] at hr) hz'
  have cardX : (X.card:ℝ) ≤ S.card+S.card := by
    exact_mod_cast (card_union_le ..).trans (add_le_add (card_image_le ..) (card_image_le ..))
  have N : 1+W ≤ (512*C+129)*(H*L) := by
    have hHL : 1≤H*L := one_le_mul_of_one_le_of_one_le (by linarith) hL
    dsimp [W]
    nlinarith only [card,cardX,hHL,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : H+3≤2*H) (by linarith : 0≤L)) hC.le]
  have hlog : Real.log ((q:ℝ)*(|s.im|+2))≤L := by
    apply Real.log_le_log (mul_pos (by linarith) (by linarith [abs_nonneg s.im]))
    nlinarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0≤(q:ℝ)),mul_nonneg (by linarith : 0≤(q:ℝ)) (by linarith : 0≤H+3)]
  have hlog0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg s.im] : 1≤|s.im|+2))
  have p := mul_le_mul N (mul_le_mul_of_nonneg_left hlog hK.le) (mul_nonneg hK.le hlog0) (by positivity)
  have inv : ‖(s-1)⁻¹‖≤16 := by
    rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  change (1+W)*(K*_)+_ ≤ ((512*C+129)*K+16)*H*L^2
  nlinarith only [p,inv,one_le_mul_of_one_le_of_one_le (by linarith : 1≤H) (one_le_pow₀ hL (n:=2))]
end GreenRamp

namespace GreenRamp
open Complex Real Set
def hat (x : ℝ) : ℂ := (Set.Ioc 0 1).indicator (fun y : ℝ => 1 - (y:ℂ)) x
theorem transform {s : ℂ} (hs : 0<s.re) : HasMellin hat s (1/(s*(s+1))) := by
  have h := hasMellin_one_Ioc hs
  have j := hasMellin_cpow_Ioc 1 (show 0<s.re+(1:ℂ).re by simp; linarith)
  have e : hat = fun t => (Set.Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t -
      (Set.Ioc 0 1).indicator (fun t :ℝ => (t:ℂ)^(1:ℂ)) t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [hat,ht]
  rw [e]
  have H := hasMellin_sub h.1 j.1
  rw [h.2,j.2] at H
  refine ⟨H.1,H.2.trans ?_⟩
  have h₁ : s ≠ 0 := fun e => by simpa [e] using hs
  have h₂ : s+1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
  field_simp
  ring
def line (b t : ℝ) : ℂ := b+t*I
theorem kernel_norm {b : ℝ} (hb : 1≤b) (t : ℝ) :
    ‖1/(line b t*(line b t+1))‖ ≤ (1+t^2)⁻¹ := by
  have hs : 1+t^2 ≤ ‖line b t‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [line]; nlinarith
  have ht : ‖line b t‖ ≤ ‖line b t+1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp [line]; nlinarith
  simp only [one_div,norm_inv,norm_mul]
  apply inv_anti₀ (by positivity)
  nlinarith only [hs,mul_le_mul_of_nonneg_left ht (norm_nonneg (line b t))]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem inversion {b v : ℝ} (hb : 1≤b) (hv : 0<v) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, (v:ℂ)^(-line b t)/(line b t*(line b t+1))) = hat v := by
  have htr (t : ℝ) := (transform (s:=line b t) (by simpa [line] using (zero_lt_one.trans_le hb))).2
  have hn (t : ℝ) : line b t ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [line] at this; linarith
  have hn' (t : ℝ) : line b t+1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [line] at this; linarith
  have hi : VerticalIntegrable (mellin hat) b := by
    change Integrable fun t : ℝ => mellin hat (line b t)
    simp_rw [htr]
    apply integrable_inv_one_add_sq.mono' _ (ae_of_all _ (kernel_norm hb))
    exact (show Continuous fun t : ℝ => (1:ℂ)/(line b t*(line b t+1)) by
      apply Continuous.div (by fun_prop) (by unfold line; fun_prop)
      exact fun t => mul_ne_zero (hn t) (hn' t)).aestronglyMeasurable
  have hc : ContinuousAt hat v := by
    have he : hat =ᶠ[nhds v] fun y => ((max 0 (1-y):ℝ):ℂ) := by
      filter_upwards [lt_mem_nhds hv] with y hy
      by_cases h : y ≤ 1
      · simp [hat, hy, h, max_eq_right (sub_nonneg.mpr h)]
      · simp [hat,h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
    exact (show ContinuousAt (fun y : ℝ => ((max 0 (1-y):ℝ):ℂ)) v by fun_prop).congr_of_eventuallyEq he
  have h := mellinInv_mellin_eq b hat hv (transform (s:=(b:ℂ)) (by simpa using (zero_lt_one.trans_le hb))).1 hi hc
  change (1 / (2 * Real.pi) : ℝ) • (∫ y : ℝ, (v:ℂ)^(-line b y) • mellin hat (line b y)) = _ at h
  simpa only [htr, smul_eq_mul, mul_one_div] using h
end GreenRamp

namespace GreenRamp
open Complex Real Set ArithmeticFunction
open scoped BigOperators
def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ (n:ZMod q)*(Λ n:ℂ)
def weight (x b t : ℝ) : ℂ := (x:ℂ)^(line b t)/(line b t*(line b t+1))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {b x : ℝ} (hb : 1<b) (hx : 0<x) :
    let G := fun t : ℝ => -(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t
    AEStronglyMeasurable G ∧ (∀ t, ‖G t‖ ≤ (b*6/(b-1)*x^b)*(1+t^2)⁻¹) ∧
    HasSum (fun n : ℕ => coeff χ n*hat (n/x))
      ((1/(2*Real.pi):ℝ) • ∫ t : ℝ, -(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t) := by
  let c := coeff χ
  let A := fun n : ℕ => ‖LSeries.term c (b:ℂ) n‖*x^b
  let F := fun (n : ℕ) (t : ℝ) => LSeries.term c (line b t) n*weight x b t
  have hbs : 1 < (b:ℂ).re := hb
  have hsum : Summable A := (LSeriesSummable_twist_vonMangoldt χ hbs).norm.mul_right _
  have eq (n : ℕ) (hn : n ≠ 0) (t : ℝ) : F n t =
      c n*(((n/x:ℝ):ℂ)^(-line b t)/(line b t*(line b t+1))) := by
    dsimp only [F]
    rw [LSeries.term_of_ne_zero hn,weight,ofReal_div,cpow_neg,
      div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx.le]
    push_cast; simp only [inv_div]; ring
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) := by
    by_cases hn : n=0
    · simpa [hn,F,LSeries.term_zero] using (aestronglyMeasurable_const (b:=(0:ℂ)))
    have hp : (0:ℝ)<n/x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
    letI : NeZero (((n/x:ℝ):ℂ)) := ⟨by exact_mod_cast hp.ne'⟩
    simp_rw [funext (eq n hn)]
    have hnum : Continuous (fun t : ℝ => ((n/x:ℝ):ℂ)^(-line b t)) :=
      (continuous_const_cpow _).comp (by unfold line; fun_prop)
    have hden : Continuous (fun t : ℝ => line b t*(line b t+1)) := by unfold line; fun_prop
    have hne (t : ℝ) : line b t*(line b t+1) ≠ 0 := by
      apply mul_ne_zero <;> intro h <;> have he := congrArg Complex.re h <;> simp [line] at he <;> linarith
    exact (continuous_const.mul (hnum.div hden hne)).aestronglyMeasurable
  have hcost (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ A n*(1+t^2)⁻¹ := by
    have hW : ‖weight x b t‖ ≤ x^b*(1+t^2)⁻¹ := by
      rw [weight,←mul_one_div,norm_mul,norm_cpow_eq_rpow_re_of_pos hx]
      simpa [line] using mul_le_mul_of_nonneg_left (kernel_norm hb.le t) (rpow_nonneg hx.le b)
    dsimp only [F]
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans_eq
    simp [A,LSeries.norm_term_eq,line,mul_assoc]
  have lim (t : ℝ) : HasSum (fun n => F n t) (-(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t) := by
    have hs : 1<(line b t).re := by simpa [line] using hb
    rw [LFunction_eq_LSeries χ hs,deriv_LFunction_eq_deriv_LSeries χ hs,←neg_div,←LSeries_twist_vonMangoldt_eq χ hs]
    exact (LSeriesSummable_twist_vonMangoldt χ hs).hasSum.mul_right _
  refine ⟨?_,?_,?_⟩
  · exact (show AEStronglyMeasurable (fun t => ∑' n, F n t) from .tsum hmeas).congr (ae_of_all _ (fun t => (lim t).tsum_eq))
  · intro t
    have hW : Summable (fun n => A n*(1+t^2)⁻¹) := hsum.mul_right _
    have hC : (∑' n, A n) ≤ b*6/(b-1)*x^b := by
      simp only [A,tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx.le _)
      obtain ⟨hm,hbnd⟩ := GreenMean.mangoldt_mass hb
      apply le_trans _ hbnd
      apply ((LSeriesSummable_twist_vonMangoldt χ hbs).norm).tsum_le_tsum _ hm
      intro n
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn,if_false,ofReal_re,rpow_neg (Nat.cast_nonneg n),←div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ (rpow_nonneg (Nat.cast_nonneg _) _)
        simp [c,coeff,norm_mul,norm_of_nonneg vonMangoldt_nonneg,mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)]
    apply ((lim t).norm_le_of_bounded hW.hasSum (fun n => hcost n t)).trans
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have H := hasSum_integral_of_dominated_convergence (fun n t => A n*(1+t^2)⁻¹) hmeas
    (fun n => ae_of_all _ (hcost n)) (ae_of_all _ (fun t => hsum.mul_right _))
    (by simpa only [tsum_mul_right] using integrable_inv_one_add_sq.const_mul (∑' n, A n))
    (ae_of_all _ lim)
  apply (H.const_smul (1/(2*Real.pi):ℝ)).congr_fun
  intro n
  by_cases hn : n=0
  · simp [hn,coeff,F,LSeries.term_zero]
  have hp : (0:ℝ)<n/x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
  rw [←inversion hb.le hp,show (∫ t : ℝ, F n t) = _ from integral_congr_ae (ae_of_all _ (eq n hn)),integral_const_mul]
  exact Algebra.mul_smul_comm ..
end GreenRamp

namespace GreenRamp
open Set Complex Real
theorem tail {f : ℝ → ℂ} {C T : ℝ} (hT : 0<T) (hC : 0≤C)
    (hm : AEStronglyMeasurable f) (hc : ∀ t, ‖f t‖ ≤ C*(1+t^2)⁻¹) :
    ‖(∫ t, f t) - ∫ t in (-T)..T, f t‖ ≤ 2*C/T := by
  have hi := (integrable_inv_one_add_sq.const_mul C).mono' hm (ae_of_all _ hc)
  have h₁ : -T≤T := by linarith
  rw [intervalIntegral.integral_of_le h₁,← setIntegral_compl measurableSet_Ioc hi,compl_Ioc,
    setIntegral_union (Iic_disjoint_Ioi h₁) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have measure (g : ℝ → ℂ) (hg : Integrable g) (hb : ∀ t, ‖g t‖≤C*(1+t^2)⁻¹) :
      ‖∫ t in Set.Ioi T, g t‖ ≤ C/T := by
    apply (norm_integral_le_integral_norm _).trans
    calc _ ≤ ∫ t : ℝ in Set.Ioi T, C*t^(-2:ℝ) := by
           refine setIntegral_mono_on hg.norm.integrableOn ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT).const_mul C) measurableSet_Ioi fun t ht => (hb t).trans ?_
           apply mul_le_mul_of_nonneg_left _ hC
           rw [rpow_neg (hT.trans ht).le,rpow_two]
           apply inv_anti₀ (sq_pos_of_pos (hT.trans ht)); linarith
         _ = _ := by rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hT]; norm_num [rpow_neg_one,div_eq_mul_inv]
  have hr := measure f hi hc
  have hl := measure (fun t => f (-t)) (hi.comp_neg) (fun t => by simpa using hc (-t))
  rw [integral_comp_neg_Ioi] at hl
  apply (norm_add_le ..).trans
  exact (add_le_add hl hr).trans_eq (by ring)
end GreenRamp

namespace GreenRamp
open Complex Real ArithmeticFunction
def rampSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, coeff χ n * (x - n : ℂ)
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def raw (x b T : ℝ) : ℂ :=
  (x:ℂ) * ((1/(2*Real.pi):ℝ) • ∫ t in (-T)..T, -(deriv (LFunction χ) (line b t)/LFunction χ (line b t))*weight x b t)
theorem truncated {x b T : ℝ}
    (hx : 0<x) (hb : 1<b) (hT : 0<T) :
    ‖rampSum χ x - raw χ x b T‖ ≤ x*(2*(b*6/(b-1)*x^b)/T) := by
  classical
  obtain ⟨hm,hy,H⟩ := expansion χ hb hx
  have term (n : ℕ) : (x:ℂ)*(coeff χ n*hat (n/x)) =
      if n∈Icc 1 ⌊x⌋₊ then coeff χ n*(x-n:ℂ) else 0 := by
    by_cases hn : n=0
    · simp [hn,hat,coeff]
    have hn0 : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have nz : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    by_cases h : (n:ℝ)≤x
    · have hi : n∈Icc 1 ⌊x⌋₊ := mem_Icc.mpr ⟨by omega,Nat.le_floor h⟩
      have hv : (n:ℝ)/x ∈ Set.Ioc 0 1 := ⟨div_pos hn0 hx,(div_le_one hx).2 h⟩
      simp [hat,hi,hv]; field_simp
    · have hi : n∉Icc 1 ⌊x⌋₊ := fun m => h ((Nat.le_floor_iff hx.le).mp (mem_Icc.mp m).2)
      have hv : (n:ℝ)/x ∉ Set.Ioc 0 1 := fun m => h ((div_le_one hx).mp m.2)
      simp [hi,hv,hat]
  have finite (s : Finset ℕ) (f : ℕ → ℂ) : HasSum (fun n => if n∈s then f n else 0) (∑ n∈s, f n) := by
    simpa using hasSum_sum_of_ne_finset_zero (s:=s) (f:=fun n => if n∈s then f n else 0) (fun n hn => if_neg hn)
  have eq := ((H.mul_left (x:ℂ)).congr_fun (fun n => (term n).symm)).unique (finite (Icc 1 ⌊x⌋₊) (fun n : ℕ => coeff χ n*(x-n:ℂ)))
  rw [rampSum,←eq,raw,←mul_sub,←smul_sub,norm_mul,Complex.norm_of_nonneg hx.le,norm_smul]
  have hr : ‖(1/(2*Real.pi):ℝ)‖ ≤ 1 := by
    rw [norm_of_nonneg (by positivity),div_le_one (by positivity)]
    linarith [pi_gt_three]
  apply mul_le_mul_of_nonneg_left _ hx.le
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (tail hT (by positivity) hm hy)
theorem unsmooth {x h : ℝ} (hx : 1≤x) (hh : 0≤h) :
    ‖rampSum χ (x+h) - rampSum χ x - (h:ℂ)*(∑ n∈Icc 1 ⌊x+h⌋₊, coeff χ n)‖ ≤
      (h+1)*(h*Real.log (x+h)) := by
  classical
  let A := Icc 1 ⌊x⌋₊
  let B := Icc 1 ⌊x+h⌋₊
  have hxb : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hs : A⊆B := Icc_subset_Icc_right hxb
  have remove : rampSum χ (x+h) - rampSum χ x - (h:ℂ)*(∑ n∈B, coeff χ n) =
      ∑ n∈B\A, coeff χ n*(x-n:ℂ) := by
    unfold rampSum
    push_cast
    change (∑ n∈B, coeff χ n*(x+h-n:ℂ))-(∑ n∈A, coeff χ n*(x-n:ℂ))-(h:ℂ)*(∑ n∈B, coeff χ n)=_
    have merge : (∑ n∈B, coeff χ n*(x+h-n:ℂ)) =
        (∑ n∈B, coeff χ n*(x-n:ℂ))+(h:ℂ)*(∑ n∈B, coeff χ n) := by
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro n hn; ring
    rw [merge,←sum_sdiff hs (f:=fun n => coeff χ n*(x-n:ℂ))]; abel
  rw [remove]
  apply (norm_sum_le ..).trans
  have hlog := log_nonneg (show 1≤x+h by linarith)
  have hd (n : ℕ) (hn : n∈B\A) : x<(n:ℝ) ∧ (n:ℝ)≤x+h := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    exact ⟨lt_of_not_ge fun hn' => hn (mem_Icc.mpr ⟨hl,Nat.le_floor hn'⟩),(Nat.le_floor_iff (by linarith : 0≤x+h)).mp hr⟩
  calc _ ≤ ∑ _n∈B\A, h*Real.log (x+h) := by
         apply sum_le_sum; intro n hn
         obtain ⟨hl,hr⟩ := hd n hn
         have hln := (vonMangoldt_le_log (n:=n)).trans (log_le_log (by linarith) hr)
         have hn' : ‖coeff χ n‖ ≤ Real.log (x+h) := by
           rw [coeff,norm_mul,norm_real,norm_of_nonneg vonMangoldt_nonneg]
           exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans hln
         have he : ‖(x-n:ℂ)‖ = n-x := by
           norm_cast; rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : x-(n:ℝ)≤0)]; ring
         rw [norm_mul,he,mul_comm h]
         exact mul_le_mul hn' (by linarith) (sub_nonneg.mpr hl.le) hlog
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs]
         apply mul_le_mul_of_nonneg_right _ (mul_nonneg hh hlog)
         simp [A,B,Nat.card_Icc,Nat.cast_sub hxb]
         linarith [Nat.floor_le (show 0≤x+h by linarith),Nat.lt_floor_add_one x]
end
end GreenRamp

namespace GreenCharacterPoles
open Complex
open scoped Topology
theorem mul_pole {p v : ℂ} {f w : ℂ→ℂ} (hw : AnalyticAt ℂ w p) (h :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,f s=v/(s-p)+g s) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p, f s*w s=(v*w p)/(s-p)+g s := by
  obtain ⟨g,hg,he⟩ := h
  have hw' := hw
  obtain ⟨P,hP⟩ := hw'
  have hQ : AnalyticAt ℂ (dslope w p) p := hP.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨fun s=>v*dslope w p s+g s*w s,(analyticAt_const.mul hQ).add (hg.mul hw),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with s hs hs'
  have hn : s≠p := hs'
  rw [hs,dslope_of_ne w hn,slope_def_field]; field_simp; ring
theorem negative_log_pole {p : ℂ} {f : ℂ→ℂ} (hf : AnalyticAt ℂ f p)
    (horder : analyticOrderAt f p≠⊤) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p,
      -logDeriv f s= -(analyticOrderNatAt f p:ℂ)/(s-p)+g s := by
  obtain ⟨a,ha,hap,h⟩ := hf.analyticOrderAt_ne_top.mp horder
  let n := analyticOrderNatAt f p
  let d := fun s : ℂ => s-p
  have hfg : f=ᶠ[𝓝 p] (fun s=> d s^n*a s) := h
  have hlog := logDeriv_congr_nhds hfg
  refine ⟨fun z=> -logDeriv a z,(ha.deriv.div ha hap).neg,?_⟩
  filter_upwards [hlog.filter_mono nhdsWithin_le_nhds,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hap).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs has hn hs'
  have ds : DifferentiableAt ℂ d s := differentiableAt_id.sub_const _
  have hd : d s≠0 := sub_ne_zero.mpr hs'
  rw [hs,logDeriv_fun_mul (f:=fun x=>d x^n) (g:=a) s (pow_ne_zero n hd) hn (ds.pow n) has.differentiableAt,
    logDeriv_fun_pow ds]
  simp [d,logDeriv_apply,n]; ring
end GreenCharacterPoles

namespace GreenRectangle
open Complex Set
open scoped Interval
def corner (x y : ℝ) : ℂ := x+y*I
def boundary (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x in a..b, f (corner x c)) - (∫ x in a..b, f (corner x d)) +
    I*(∫ y in c..d, f (corner b y)) - I*(∫ y in c..d, f (corner a y))
private theorem along {f : ℂ→ℂ} {v z : ℂ} {a b : ℝ}
    (hf : ∀ x∈uIcc a b, HasDerivAt f (z+x*v)⁻¹ (z+x*v))
    (hz : ∀ x∈uIcc a b, z+x*v≠0) :
    v*(∫ x in a..b, (z+x*v)⁻¹) = f (z+b*v) - f (z+a*v) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hh := (hf x hx).comp (𝕜:=ℂ) (x:ℂ) (((hasDerivAt_id (x:ℂ)).mul_const v).const_add z)
    simpa [mul_comm] using hh.comp_ofReal
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀ hz)
theorem kernel {a b c d : ℝ} {p : ℂ}
    (ha : a<p.re) (hb : p.re<b) (hc : c<p.im) (hd : p.im<d) :
    boundary a b c d (fun z => (z-p)⁻¹) = 2*Real.pi*I := by
  let H (y : ℝ) := (y:ℂ)*I-p
  let V (x : ℝ) := (x:ℂ)-p
  have hx (x y : ℝ) : H y+x*1=corner x y-p := by dsimp [H,corner]; ring
  have hy (x y : ℝ) : V x+y*I=corner x y-p := by dsimp [V,corner]; ring
  have re (x y : ℝ) : (corner x y-p).re=x-p.re := by simp [corner]
  have im (x y : ℝ) : (corner x y-p).im=y-p.im := by simp [corner]
  have hor (y : ℝ) (ne : y≠p.im) :
      (∫ x in a..b, (corner x y-p)⁻¹) = log (corner b y-p)-log (corner a y-p) := by
    have cut (x : ℝ) : H y+(x:ℂ)*1 ∈ slitPlane := by rw [hx,mem_slitPlane_iff]; exact Or.inr (by rw [im]; exact sub_ne_zero.mpr ne)
    simpa only [hx,one_mul] using along (v:=1) (z:=H y) (a:=a) (b:=b)
      (fun x _ => hasDerivAt_log (cut x)) (fun x _ => slitPlane_ne_zero (cut x))
  have right (y : ℝ) : V b+(y:ℂ)*I ∈ slitPlane := by rw [hy,mem_slitPlane_iff]; exact Or.inl (by rw [re]; linarith)
  have hr := along (v:=I) (z:=V b) (a:=c) (b:=d) (fun y _ => hasDerivAt_log (right y)) (fun y _ => slitPlane_ne_zero (right y))
  simp only [hy] at hr
  have left (y : ℝ) : -(V a+(y:ℂ)*I) ∈ slitPlane := by rw [hy,mem_slitPlane_iff,neg_re,re]; exact Or.inl (by linarith)
  have hD (y : ℝ) : HasDerivAt (fun z : ℂ => log (-z)) (V a+y*I)⁻¹ (V a+y*I) := by
    simpa only [id_eq,Function.comp_def,inv_neg,mul_neg_one,neg_neg] using (hasDerivAt_log (left y)).comp _ (hasDerivAt_id _).neg
  have hl := along (v:=I) (z:=V a) (a:=c) (b:=d) (fun y _ => hD y) (fun y _ h => slitPlane_ne_zero (left y) (by rw [h,neg_zero]))
  simp only [hy] at hl
  have low := arg_neg_eq_arg_add_pi_of_im_neg (show (corner a c-p).im<0 by rw [im]; linarith)
  have high := arg_neg_eq_arg_sub_pi_of_im_pos (show 0<(corner a d-p).im by rw [im]; linarith)
  rw [boundary,hor c hc.ne,hor d hd.ne',hr,hl]
  simp only [Complex.log,norm_neg,low,high,ofReal_add,ofReal_sub]
  ring
end GreenRectangle

namespace GreenRectangle
open Complex Set
open scoped Topology Interval
private theorem subtract_pole {f g : ℂ→ℂ} {p r : ℂ} {a b c d : ℝ}
    (hab : a<b) (hcd : c<d) (ha : a<p.re) (hb : p.re<b) (hc : c<p.im) (hd : p.im<d)
    (h : ∀ z, z≠p → f z=g z+r/(z-p))
    (hG : ∀ z, z∈ Set.Icc a b ×ℂ Set.Icc c d →
        (z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d) → ContinuousAt g z) :
    boundary a b c d f = boundary a b c d g + r*(2*Real.pi*I) := by
  let Q := Set.Icc a b ×ℂ Set.Icc c d
  let B := fun z : ℂ => z.re=a ∨ z.re=b ∨ z.im=c ∨ z.im=d
  have line {l u : ℝ} (γ : ℝ→ℂ) (cont : Continuous γ)
      (edge : ∀ x ∈ uIcc l u, γ x∈Q ∧ B (γ x)) :
      (∫ x in l..u, f (γ x)) = (∫ x in l..u, g (γ x))+r*(∫ x in l..u, (γ x-p)⁻¹) := by
    have ne (x : ℝ) (hx : x∈uIcc l u) : γ x≠p := by
      intro e; have hh := (edge x hx).2; rw [e] at hh
      rcases hh with hh|hh|hh|hh <;> linarith
    have co : ContinuousOn (fun x => g (γ x)) (uIcc l u) := fun x hx =>
      ((hG _ (edge x hx).1 (edge x hx).2).comp cont.continuousAt).continuousWithinAt
    have ci : ContinuousOn (fun x => r*(γ x-p)⁻¹) (uIcc l u) :=
      continuousOn_const.mul ((cont.sub continuous_const).continuousOn.inv₀ (fun x hx => sub_ne_zero.mpr (ne x hx)))
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add co.intervalIntegrable ci.intervalIntegrable]
    exact intervalIntegral.integral_congr (fun x hx => by simpa only [div_eq_mul_inv] using h _ (ne x hx))
  have hr (x y : ℝ) : (corner x y).re=x ∧ (corner x y).im=y := by simp [corner]
  have hxy (x y : ℝ) : corner x y∈Q ↔ x∈Set.Icc a b ∧ y∈Set.Icc c d := by simp [Q,mem_reProdIm,(hr x y).1,(hr x y).2]
  have e₁ := line (l:=a) (u:=b) (fun x => corner x c) (by unfold corner; fun_prop) (fun x hx =>
    ⟨(hxy _ _).mpr ⟨uIcc_of_le hab.le ▸ hx,le_rfl,hcd.le⟩,Or.inr (Or.inr (Or.inl (hr x c).2))⟩)
  have e₂ := line (l:=a) (u:=b) (fun x => corner x d) (by unfold corner; fun_prop) (fun x hx =>
    ⟨(hxy _ _).mpr ⟨uIcc_of_le hab.le ▸ hx,hcd.le,le_rfl⟩,Or.inr (Or.inr (Or.inr (hr x d).2))⟩)
  have e₃ := line (l:=c) (u:=d) (fun y => corner b y) (by unfold corner; fun_prop) (fun y hy =>
    ⟨(hxy _ _).mpr ⟨⟨hab.le,le_rfl⟩,uIcc_of_le hcd.le ▸ hy⟩,Or.inr (Or.inl (hr b y).1)⟩)
  have e₄ := line (l:=c) (u:=d) (fun y => corner a y) (by unfold corner; fun_prop) (fun y hy =>
    ⟨(hxy _ _).mpr ⟨⟨le_rfl,hab.le⟩,uIcc_of_le hcd.le ▸ hy⟩,Or.inl (hr a y).1⟩)
  rw [←kernel ha hb hc hd]
  unfold boundary
  rw [e₁,e₂,e₃,e₄]
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem simple (f : ℂ→ℂ) (a b c d : ℝ) (S : Finset ℂ) (r : ℂ→ℂ) (hab : a<b) (hcd : c<d)
    (inside : ∀ p∈S, a<p.re ∧ p.re<b ∧ c<p.im ∧ p.im<d)
    (reg : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc c d, z∉S → DifferentiableAt ℂ f z)
    (principal : ∀ p∈S, ∃ g : ℂ→ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ z in 𝓝[≠] p, f z=r p/(z-p)+g z) :
    boundary a b c d f = (2*Real.pi*I) * ∑ p∈S, r p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hh := integral_boundary_rect_eq_zero_of_differentiableOn f (⟨a,c⟩:ℂ) ⟨b,d⟩
      (by change DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)
          rw [uIcc_of_le hab.le,uIcc_of_le hcd.le]
          exact fun z hz => (reg z hz (notMem_empty z)).differentiableWithinAt)
    simpa [boundary,corner,smul_eq_mul] using hh
  | @insert p S hp IH =>
    obtain ⟨g,hg,hfg⟩ := principal p (mem_insert_self _ _)
    let F := Function.update (fun z => f z-r p/(z-p)) p (g p)
    have off {z : ℂ} (hz : z≠p) : F =ᶠ[𝓝 z] fun w => f w-r p/(w-p) := by
      filter_upwards [eventually_ne_nhds hz] with w hw using Function.update_of_ne hw _ _
    have atp : F =ᶠ[𝓝 p] g := by
      filter_upwards [eventually_nhdsWithin_iff.mp hfg] with w hw
      by_cases h : w=p
      · simp [F,h]
      · simp [F,h,hw h]
    have interior := inside p (mem_insert_self _ _)
    have interiorS := fun z (hz : z∈S) => inside z (mem_insert_of_mem hz)
    have regular (z : ℂ) (hz : z∈Set.Icc a b ×ℂ Set.Icc c d) (hn : z∉S) : DifferentiableAt ℂ F z := by
      by_cases e : z=p
      · subst z; exact hg.differentiableAt.congr_of_eventuallyEq atp
      · exact ((reg z hz (by simp [e,hn])).sub ((differentiableAt_const (r p)).div
          (differentiableAt_id.sub_const p) (sub_ne_zero.mpr e))).congr_of_eventuallyEq (off e)
    have expansion (z : ℂ) (hz : z∈S) : ∃ G : ℂ→ℂ, AnalyticAt ℂ G z ∧
        ∀ᶠ w in 𝓝[≠] z, F w=r z/(w-z)+G w := by
      obtain ⟨v,hv,h⟩ := principal z (mem_insert_of_mem hz)
      have ne : z≠p := fun e => hp (e ▸ hz)
      refine ⟨fun w => v w-r p/(w-p),hv.sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ne)),?_⟩
      filter_upwards [h,(off ne).filter_mono nhdsWithin_le_nhds] with w hw he
      rw [he,hw]; ring
    rw [subtract_pole hab hcd interior.1 interior.2.1 interior.2.2.1 interior.2.2.2
      (g:=F) (r:=r p) (fun w hw => by simp [F,hw]) (fun z hz hedge => (regular z hz (fun h => by
        obtain ⟨l,u,l',u'⟩ := interiorS z h
        rcases hedge with h|h|h|h <;> linarith)).continuousAt),
      IH F interiorS regular expansion,sum_insert hp]
    ring
end GreenRectangle

namespace GreenCharacterPoles
open Complex
open scoped Topology
def enclosed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b T : ℝ) (z : ℂ) :=
  z.re ∈ Set.Icc a b ∧ |z.im|≤T ∧ z≠1 ∧ LFunction χ z=0
end GreenCharacterPoles

namespace GreenRamp
open Complex
open scoped Topology
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
private theorem principal :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 1 ∧ ∀ᶠ s in 𝓝[≠] (1:ℂ), -logDeriv (LFunction χ) s=(if χ=1 then 1 else 0)/(s-1)+g s := by
  have hE := (GreenDisk.entire_diff χ).analyticAt (1:ℂ)
  have hE1 := GreenDisk.entire_one χ
  let v : ℂ := if χ=1 then 1 else 0

  refine ⟨fun z=> -logDeriv (GreenDisk.entire χ) z,(hE.deriv.div hE hE1).neg,?_⟩
  filter_upwards [(hE.continuousAt.eventually_ne hE1).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs'
  have h1 : s≠1 := hs'
  have hL := mt (GreenDisk.entire_zero_iff χ h1).mpr hs
  have H := GreenDisk.entire_pole χ h1 hL
  change logDeriv (GreenDisk.entire χ) s = v/(s-1)+logDeriv (LFunction χ) s at H
  rw [H]; ring
theorem rectangle
    (w : ℂ→ℂ) (hw : ∀ z : ℂ, 0<z.re → AnalyticAt ℂ w z)
    {a b T : ℝ} (ha : 0<a) (ha' : a<1) (hb : 1<b) (hT : 0<T)
    (Z : Finset ℂ) (hZ : ∀ z,z∈Z ↔ GreenCharacterPoles.enclosed χ a b T z)
    (inside : ∀ z∈Z,a<z.re ∧ z.re<b ∧ |z.im|<T) :
    GreenRectangle.boundary a b (-T) T (fun s => -logDeriv (LFunction χ) s*w s) =
      (2*Real.pi*I)*((if χ=1 then w 1 else 0)-∑ z∈Z,(analyticOrderNatAt (LFunction χ) z:ℂ)*w z) := by
  classical
  let R (z : ℂ) := if z=1 then (if χ=1 then w 1 else 0) else -(analyticOrderNatAt (LFunction χ) z:ℂ)*w z
  have hn : (1:ℂ)∉Z := fun h=>((hZ _).mp h).2.2.1 rfl
  have hi (z : ℂ) (hz : z∈insert 1 Z) : a<z.re ∧ z.re<b ∧ -T<z.im ∧ z.im<T := by
    rcases mem_insert.mp hz with rfl|h
    · simpa using And.intro ha' (And.intro hb (And.intro (neg_lt_zero.mpr hT) hT))
    · obtain ⟨h1,h2,h3⟩ := inside z h; exact ⟨h1,h2,abs_lt.mp h3⟩
  have reg (z : ℂ) (hz : z∈Set.Icc a b ×ℂ Set.Icc (-T) T) (h : z∉insert 1 Z) : DifferentiableAt ℂ (fun s => -logDeriv (LFunction χ) s*w s) z := by
    obtain ⟨hr,ht⟩ := mem_reProdIm.mp hz
    have h1 : z≠1 := fun e=>h (by simp [e])
    have hN : LFunction χ z≠0 := fun e=>h (mem_insert_of_mem ((hZ z).mpr ⟨hr,abs_le.mpr ht,h1,e⟩))
    have hA := GreenDisk.analytic_L χ z h1
    exact (hA.deriv.div hA hN).neg.differentiableAt.mul (hw z (ha.trans_le hr.1)).differentiableAt
  have princ (z : ℂ) (hz : z∈insert 1 Z) : ∃ g : ℂ→ℂ,AnalyticAt ℂ g z ∧ ∀ᶠ s in 𝓝[≠] z,-logDeriv (LFunction χ) s*w s=R z/(s-z)+g s := by
    rcases mem_insert.mp hz with rfl|h
    · have h := GreenCharacterPoles.mul_pole (hw 1 (by simp)) (principal χ)
      split_ifs at h ⊢ <;> simpa [R, *] using h
    · obtain ⟨hr,_,h1,_⟩ := (hZ z).mp h
      simpa [R,h1,neg_mul] using GreenCharacterPoles.mul_pole (hw z (ha.trans_le hr.1))
        (GreenCharacterPoles.negative_log_pole (GreenDisk.analytic_L χ z h1) (GreenDisk.order_finite χ h1))
  rw [GreenRectangle.simple _ _ _ _ _ _ R (ha'.trans hb) (by linarith) hi reg princ,sum_insert hn]
  have total : ∑ z∈Z,R z= -(∑ z∈Z,(analyticOrderNatAt (LFunction χ) z:ℂ)*w z) := by
    rw [←sum_neg_distrib]; apply sum_congr rfl; intro z hz
    have h1 := ((hZ z).mp hz).2.2.1
    simp [R,h1]
  rw [total]; simp [R,sub_eq_add_neg]
end
end GreenRamp

namespace GreenRamp
open Complex
open scoped Interval
def riesz (x : ℝ) (s : ℂ) : ℂ := (x:ℂ)^(s+1)/(s*(s+1))
private theorem side_error (A B C D M : ℂ)
    (h : A-B+I*C-I*D = 2*Real.pi*I*M) :
    ‖(1/(2*Real.pi):ℂ)*C-M‖ ≤ ‖A‖+‖B‖+‖D‖ := by
  have e : C - (2*Real.pi)*M = I*(A-B)+D := by
    have k := congrArg (fun x:ℂ => (-I)*x) h
    change -I*(A-B+I*C-I*D) = -I*(2*Real.pi*I*M) at k
    ring_nf at k ⊢
    simp only [I_sq,neg_mul,one_mul,neg_neg] at k
    linear_combination k
  have hp : (2*(Real.pi:ℂ)) ≠ 0 := by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity)
  have f : (1/(2*Real.pi):ℂ)*C-M = (1/(2*Real.pi):ℂ)*(C-(2*Real.pi)*M) := by field_simp
  have hnorm : ‖(1/(2*Real.pi):ℂ)‖ ≤ 1 := by
    have hπ := Real.pi_gt_three
    have hn : ‖(2*(Real.pi:ℂ))‖ = 2*Real.pi := by simp [norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [norm_div,norm_one,hn,div_le_one (by positivity)]; linarith
  rw [f,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_I,one_mul]
  linarith [norm_sub_le A B]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {x a b T H V : ℝ}
    (hx : 1≤x) (ha : 0<a) (ha' : a<1) (hb : 1<b) (hT : 0<T) (hH : 0≤H) (hV : 0≤V)
    (Z : Finset ℂ) (hZ : ∀ z,z∈Z ↔ GreenCharacterPoles.enclosed χ a b T z)
    (inside : ∀ z∈Z,a<z.re ∧ z.re<b ∧ |z.im|<T)
    (HH : ∀ s : ℂ, a ≤ s.re → s.re≤b → |s.im|=T → ‖logDeriv (LFunction χ) s‖ ≤ H)
    (HV : ∀ s : ℂ, s.re=a → |s.im|≤T → ‖logDeriv (LFunction χ) s‖ ≤ V) :
    ‖raw χ x b T - ((if χ=1 then (x:ℂ)^2/2 else 0) -
      ∑ z∈Z,(analyticOrderNatAt (LFunction χ) z:ℂ)*riesz x z)‖ ≤
      2*(H*(x^b*x)/(T*T))*(b-a)+(V*(x^a*x)/a)*(2*T) := by
  let F := fun s => -logDeriv (LFunction χ) s*riesz x s
  have hxp := zero_lt_one.trans_le hx
  have hn : (x:ℂ)≠0 := by exact_mod_cast hxp.ne'
  let : NeZero (x:ℂ) := ⟨hn⟩
  have aW (z : ℂ) (hz : 0<z.re) : AnalyticAt ℂ (riesz x) z := by
    apply AnalyticAt.div
    · exact ((differentiable_const_cpow_of_neZero (x:ℂ)).analyticAt _).comp (analyticAt_id.add analyticAt_const)
    · exact analyticAt_id.mul (analyticAt_id.add analyticAt_const)
    · apply mul_ne_zero <;> intro he <;> have he' := congrArg Complex.re he <;> simp at he' <;> linarith
  have hc := rectangle χ _ aW ha ha' hb hT _ hZ inside
  have he := side_error _ _ _ _ _ hc
  have h1 : riesz x 1 = (x:ℂ)^2/2 := by norm_num [riesz]
  have hey : raw χ x b T = (1/(2*Real.pi):ℂ)*(∫ t in (-T)..T, F (line b t)) := by
    rw [raw,real_smul,ofReal_div,ofReal_one,ofReal_mul,ofReal_ofNat,mul_left_comm,←intervalIntegral.integral_const_mul]
    apply congrArg (fun v : ℂ => (1/(2*(Real.pi:ℂ))) * v)
    apply intervalIntegral.integral_congr; intro t _
    simp [F,riesz,weight,cpow_add _ _ hn,logDeriv_apply]; ring
  rw [hey,←h1]
  apply he.trans
  change ‖∫ v in a..b, F (line v (-T))‖ + ‖∫ v in a..b, F (line v T)‖ + ‖∫ t in (-T)..T, F (line a t)‖ ≤ _
  have bound (s : ℂ) {M σ d : ℝ} (hσ : s.re≤σ) (hM : ‖logDeriv (LFunction χ) s‖≤M)
      (hd : 0<d) (hnorm : d ≤ ‖s‖*‖s+1‖) : ‖F s‖ ≤ M*(x^σ*x)/d := by
    rw [show F s = -logDeriv (LFunction χ) s*riesz x s from rfl,riesz,norm_mul,norm_neg,norm_div,norm_mul,
      norm_cpow_eq_rpow_re_of_pos hxp,add_re,one_re,Real.rpow_add hxp,Real.rpow_one]
    rw [←mul_div_assoc]
    exact div_le_div₀ (mul_nonneg ((norm_nonneg _).trans hM) (by positivity)) (mul_le_mul hM (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hσ) hxp.le) (by positivity) ((norm_nonneg _).trans hM)) hd hnorm
  have hor (y : ℝ) (hy : |y|=T) : ‖∫ v in a..b, F (line v y)‖ ≤ (H*(x^b*x)/(T*T))*(b-a) := by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=fun v : ℝ => F (line v y)) (C:=H*(x^b*x)/(T*T)) (fun v hv => ?_)
    · simpa [abs_of_nonneg (sub_nonneg.mpr (ha'.trans hb).le)] using e
    · rw [Set.uIoc_of_le (ha'.trans hb).le] at hv
      have hre : (line v y).re = v := by simp [line]
      have him : (line v y).im = y := by simp [line]
      have htop := HH (line v y) (hre.symm ▸ hv.1.le) (hre.symm ▸ hv.2) (him.symm ▸ hy)
      have hleft : T ≤ ‖line v y‖ := by simpa only [him,hy] using abs_im_le_norm (line v y)
      have hright : T ≤ ‖line v y+1‖ := by simpa [line,hy] using abs_im_le_norm (line v y+1)
      exact bound (line v y) (M:=H) (σ:=b) (d:=T*T) (hre.symm ▸ hv.2) htop
        (mul_pos hT hT) (mul_le_mul hleft hright hT.le (norm_nonneg _))
  have ver : ‖∫ t in (-T)..T,F (line a t)‖ ≤ (V*(x^a*x)/a)*(2*T) := by
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=-T) (b:=T) (f:=fun t : ℝ => F (line a t)) (C:=V*(x^a*x)/a) (fun t ht => ?_)
    · simpa [abs_of_pos (add_pos hT hT),two_mul] using e
    · rw [Set.uIoc_of_le (by linarith)] at ht
      have hre : (line a t).re = a := by simp [line]
      have him : (line a t).im = t := by simp [line]
      have htop := HV (line a t) hre (him.symm ▸ abs_le.mpr ⟨ht.1.le,ht.2⟩)
      apply bound (line a t) (M:=V) (σ:=a) (d:=a) hre.le htop ha
      have h₁ : a≤‖line a t‖ := by simpa [line] using re_le_norm (line a t)
      have h₂ : a+1≤‖line a t+1‖ := by simpa [line] using re_le_norm (line a t+1)
      exact h₁.trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith))
  linarith only [hor (-T) (by simp [abs_of_pos hT]),hor T (abs_of_pos hT),ver]
end GreenRamp

namespace GreenArithmetic
open Complex
theorem LSeries_term_vertical (c : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) (σ t : ℝ) :
    LSeries.term c ((σ : ℂ) + (t : ℂ) * I) n =
      c n * ((n : ℝ) ^ (-σ) : ℝ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]
  rw [show -((σ : ℂ) + (t : ℂ) * I) = (-(σ : ℝ) : ℂ) + (-(t : ℂ) * I) by ring,
    cpow_add _ _ (by exact_mod_cast hn)]
  have hr : (n : ℂ) ^ (-(σ : ℂ)) = ((n : ℝ) ^ (-σ) : ℝ) := by
    simpa using (ofReal_cpow (Nat.cast_nonneg n) (-σ)).symm
  rw [hr]
  ring
theorem complex_character_polynomial_nonneg (v : ℂ) (hv : ‖v‖ ≤ 1) :
    0 ≤ 3 + 4 * v.re + (v * v).re := by
  have hsq := Complex.sq_norm v
  have hn := norm_nonneg v
  simp only [normSq_apply] at hsq
  rw [Complex.mul_re]
  nlinarith [sq_nonneg (v.re + 1)]
end GreenArithmetic

namespace GreenDerivativeEuler
open Complex ArithmeticFunction
section
variable {q : ℕ}
section
variable (χ : DirichletCharacter ℂ q)
include χ
private def coeff (n : ℕ) : ℂ :=
  χ n * (vonMangoldt n : ℂ)
private def term (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  ((Real.log n^k/(k.factorial:ℝ):ℝ):ℂ) * LSeries.term (coeff χ) s n
private theorem factor (k : ℕ) (s : ℂ) (n : ℕ) :
    term χ k s n = ((vonMangoldt n:ℝ):ℂ)*χ n*((Real.log n:ℂ)^k/(k.factorial:ℂ))*(n:ℂ)^(-s) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [term]
  simp only [term,coeff,LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← cpow_neg,
    ofReal_div,ofReal_pow,ofReal_natCast,ofReal_mul,ofReal_inv]
  ring
end
private theorem summable [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) {s : ℂ}
    (hs : 1<s.re) : Summable (term χ k s) := by
  have hconv : LSeries.abscissaOfAbsConv (coeff χ) ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun y hy => χ.LSeriesSummable_twist_vonMangoldt (by simpa using hy))
  have hh : LSeriesSummable (LSeries.logMul^[k] (coeff χ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hconv.trans_lt (show ((1:ℝ):EReal)<s.re by exact_mod_cast hs))
  have hi (j n : ℕ) : (LSeries.logMul^[j] (coeff χ)) n = Complex.log n^j*coeff χ n := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Function.iterate_succ_apply',LSeries.logMul,ih,pow_succ]; ring
  refine (hh.div_const (k.factorial:ℂ)).congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [term]
  simp only [term,LSeries.term_of_ne_zero hn.ne',hi,ofReal_div,ofReal_pow,ofReal_natCast]
  rw [←ofReal_natCast n, ← ofReal_log (Nat.cast_nonneg n)]
  ring
private def weight (k : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  Real.log n ^ k / k.factorial * vonMangoldt n * (n:ℝ)^(-σ)
private def wave (χ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) : ℂ :=
  χ n*(n:ℂ)^(-(t:ℂ)*I)
private theorem wave_le (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0<n) (t : ℝ) :
    ‖wave χ n t‖ ≤ 1 := by
  simpa [wave,norm_mul,norm_natCast_cpow_of_pos hn] using χ.norm_le_one (n:ZMod q)
private theorem weight_pos (k : ℕ) (σ : ℝ) (n : ℕ) : 0≤weight k σ n := by
  unfold weight; positivity
private theorem row_sum [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ)
    {σ : ℝ} (hs : 1<σ) (t : ℝ) :
    HasSum (fun n => weight k σ n*(wave χ n t).re)
      (GlobalTheory.Lin.derSeries (fun n => χ (n:ZMod q)) k ((σ:ℂ)+t*I)).re := by
  let s := (σ:ℂ)+t*I
  have H := (summable χ k (s:=s) (by simpa [s] using hs)).hasSum
  have he : ∑' n, term χ k s n = GlobalTheory.Lin.derSeries (fun n => χ (n:ZMod q)) k s :=
    tsum_congr fun n => factor χ k s n
  rw [←he]
  convert (hasSum_re H) using 1
  funext n
  symm
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [term,weight]
  unfold term coeff s
  rw [GreenArithmetic.LSeries_term_vertical _ n hn.ne' σ t]
  change _ = weight k σ n*(wave χ n t).re
  dsimp only [weight,wave]
  simp only [←re_ofReal_mul,ofReal_mul]
  congr 1; ring
private theorem sum_pos {f : ℕ→ℝ} {s : ℝ} (hf : HasSum f s) (h : ∀ n, 0 ≤ f n) : 0 ≤ s :=
  hf.tsum_eq ▸ tsum_nonneg h
theorem positive [NeZero q] (ε χ : DirichletCharacter ℂ q) (hε : ε^2=1) (k : ℕ) (t : ℝ) :
    let D (ψ : DirichletCharacter ℂ q) (v : ℝ) :=
      GlobalTheory.Lin.derSeries (fun n => ψ (n:ZMod q)) k (2+v*I)
    0≤(D 1 0+D ε 0+D χ t+D (χ*ε) t).re := by
  let r (ψ : DirichletCharacter ℂ q) (v : ℝ) := row_sum ψ k (σ:=2) (by norm_num) v
  dsimp only; simp only [add_re]
  apply sum_pos ((((r 1 0).add (r ε 0)).add (r χ t)).add (r (χ*ε) t))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [weight]
  simp only [←mul_add]
  apply mul_nonneg (weight_pos ..)
  by_cases hu : IsUnit (n:ZMod q)
  · have he : ε n^2=1 := by rw [← MulChar.pow_apply' _ two_ne_zero,hε,MulChar.one_apply hu]
    have hR := (abs_le.mp ((abs_re_le_norm _).trans (wave_le χ hn t))).1
    rcases sq_eq_one_iff.mp he with h|h
    · simpa [wave,MulChar.mul_apply,MulChar.one_apply hu,h] using (show 0≤1+1+(wave χ n t).re+(wave χ n t).re by linarith)
    · simp [wave,MulChar.mul_apply,MulChar.one_apply hu,h]
  · simp [wave,MulChar.map_nonunit _ hu]
theorem three_four_one [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hs : 1<σ) :
    0≤3*(GlobalTheory.Lin.derSeries (fun n => (1:DirichletCharacter ℂ 1) (n:ZMod 1)) 0 ((σ:ℂ)+0*I)).re+
      4*(GlobalTheory.Lin.derSeries (fun n => χ (n:ZMod q)) 0 ((σ:ℂ)+t*I)).re+
      (GlobalTheory.Lin.derSeries (fun n => (χ^2) (n:ZMod q)) 0 ((σ:ℂ)+(2*t:ℝ)*I)).re := by
  apply sum_pos ((((row_sum (1:DirichletCharacter ℂ 1) 0 hs 0).mul_left 3).add
    ((row_sum χ 0 hs t).mul_left 4)).add (row_sum (χ^2) 0 hs (2*t)))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [weight]
  have h := GreenArithmetic.complex_character_polynomial_nonneg _ (wave_le χ hn t)
  have h2 : wave (χ^2) n (2*t) = wave χ n t * wave χ n t := by
    dsimp only [wave]
    rw [show -((2*t:ℝ):ℂ)*I = -(t:ℂ)*I + -(t:ℂ)*I by push_cast; ring,
      cpow_add _ _ (by exact_mod_cast hn.ne')]
    simp [pow_two]; ring
  simp only [h2,show wave (1:DirichletCharacter ℂ 1) n 0=1 by simp [wave,MulChar.one_apply (isUnit_of_subsingleton _)],one_re,mul_one]
  nlinarith only [mul_nonneg (weight_pos 0 σ n) h]
end
end GreenDerivativeEuler

namespace GreenFejerMoment
open Complex
private theorem powers_close {x y : ℂ} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (k : ℕ) :
    ‖x^k-y^k‖ ≤ k * ‖x-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    rw [show x^k*x-y^k*y = (x^k-y^k)*x + y^k*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))
private theorem pole_atom_le_one {α : ℝ} (hα : 0 < α) {u : ℂ} (hu : α ≤ u.re) :
    ‖(α:ℂ)/u‖ ≤ 1 := by
  have h := hu.trans (re_le_norm u)
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hα]
  exact (div_le_one (hα.trans_le h)).mpr h
theorem pole_cancel {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    {u : ℂ} (hu : α ≤ u.re) (k : ℕ) :
    ‖((α:ℂ)/u)^k - ((α:ℂ)/(u+δ))^k‖ ≤ k * (δ/α) := by
  have huv : α ≤ (u+(δ:ℂ)).re := by simp; linarith
  have h1 := pole_atom_le_one hα hu
  have h2 := pole_atom_le_one hα huv
  have hnu : (0:ℝ) < ‖u‖ := hα.trans_le (hu.trans (re_le_norm _))
  have hnv : α ≤ ‖u+(δ:ℂ)‖ := huv.trans (re_le_norm _)
  have unz := norm_pos_iff.mp hnu
  have vnz := norm_pos_iff.mp (hα.trans_le hnv)
  apply (powers_close h1 h2 k).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (α:ℂ)/u-α/(u+δ) = (α/u)*δ/(u+δ) by field_simp; ring, norm_div, norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  calc
    _ ≤ δ / ‖u+(δ:ℂ)‖ := by gcongr; simpa using mul_le_mul_of_nonneg_right h1 hδ
    _ ≤ _ := by gcongr
end GreenFejerMoment

namespace GreenCancelledRows
open Complex Multiset GlobalTheory.Lin
open scoped Classical
def centre (t : ℝ) : ℂ := 2+(t:ℂ)*I
def atom (t : ℝ) (w : ℂ) : ℂ := (centre t - w)⁻¹
def moment (k : ℕ) (W : Multiset ℂ) : ℝ := ((W.map (·^k)).sum).re
def principal {q : ℕ} (ψ : DirichletCharacter ℂ q) (t : ℝ) (j : ℕ) : ℝ :=
  if ψ=1 then (atom t 1^j).re else 0
structure LocalZeros {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t L : ℝ) where
  zeros : Multiset ℂ
  multiplicity : ∀ w, ‖centre t-w‖≤27/16 → w≠1 → LFunction ψ w=0 → zeros.count w=ord ψ w
  mass : (zeros.card:ℝ)≤L
  estimate : ∀ k, (derSeries (fun n => ψ (n:ZMod q)) k (centre t)).re +
    moment (k+1) (zeros.map (atom t)) ≤ principal ψ t (k+1)+L*(5/8:ℝ)^(k+1)
private theorem near_pole {β t : ℝ} (hβ : β≤1) (j : ℕ) :
    (atom t 1^j).re - (atom t β^j).re ≤ j*(1-β) := by
  let u := centre t-1
  have hu : 1≤u.re := by norm_num [u,centre]
  have h := GreenFejerMoment.pole_cancel zero_lt_one (sub_nonneg.mpr hβ) hu j
  have rel : u + ((1-β:ℝ):ℂ) = centre t-β := by dsimp [u]; push_cast; ring
  rw [rel] at h
  simpa [atom,u,sub_re] using (re_le_norm _).trans h
section
variable {q : ℕ} [NeZero q] (ε ψ : DirichletCharacter ℂ q)
section
variable (β : ℝ) {t L : ℝ} (W : LocalZeros ψ t L)
include β t L W
def row : Multiset ℂ :=
  (if ψ=ε then W.zeros.erase β else W.zeros).map (atom t)
theorem row_card : ((row ε ψ β W).card:ℝ) ≤ L := by
  unfold row
  rw [Multiset.card_map]; split_ifs
  · exact (Nat.cast_le.mpr Multiset.card_erase_le).trans W.mass
  · exact W.mass
end
theorem row_step {β t L : ℝ}
    (W : LocalZeros ψ t L) (hβ' : β<1)
    (hord : 1≤ord ε (β:ℂ)) (hz : LFunction ε β=0) (k : ℕ) :
    (derSeries (fun n => ψ (n:ZMod q)) k (centre t)).re + moment (k+1) (row ε ψ β W) +
      (if ψ=ε then (atom t 1^(k+1)).re else 0) ≤ principal ψ t (k+1) +
      (k+1)*(1-β)+(L+1)*(5/8:ℝ)^(k+1) := by
  have he := W.estimate k
  have hd : 0≤((k:ℝ)+1)*(1-β) := mul_nonneg (by positivity) (sub_nonneg.mpr hβ'.le)
  have hrem := pow_nonneg (by norm_num : (0:ℝ)≤5/8) (k+1)
  by_cases hχ : ψ=ε
  · subst ψ
    simp only [row,if_true] at *
    have hh := near_pole (t:=t) hβ'.le (k+1)
    push_cast at hh ⊢
    by_cases hm : (β:ℂ)∈W.zeros
    · have hs : moment (k+1) (W.zeros.map (atom t)) =
          (atom t β^(k+1)).re + moment (k+1) ((W.zeros.erase β).map (atom t)) := by
        conv_lhs => rw [←cons_erase hm]
        simp [moment]
      linarith
    · have far : 27/16 < ‖centre t-(β:ℂ)‖ := by
        by_contra! h
        have hm' := W.multiplicity β h (by exact_mod_cast hβ'.ne) hz
        exact hm (Multiset.one_le_count_iff_mem.mp (hm'.symm ▸ hord))
      have hlim : (atom t β^(k+1)).re ≤ (5/8:ℝ)^(k+1) := (re_le_norm _).trans (by
        rw [norm_pow]; apply pow_le_pow_left₀ (norm_nonneg _) _ (k+1)
        rw [atom,norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith)
      rw [erase_of_notMem hm]
      linarith
  · simp only [row,if_neg hχ,add_zero]; linarith
end
end GreenCancelledRows

namespace GreenPrimeModel

theorem periodic_expansion {d : ℕ} [NeZero d] (w : ZMod d → ℂ) {B : ℝ}
    (hw : ∀ r, ‖w r‖ ≤ B) : ∃ c : ZMod d → ℂ, (∀ k, ‖c k‖ ≤ B) ∧
    ∀ x, w x = ∑ k, c k * ZMod.stdAddChar (k*x) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let c (k : ZMod d) := (ZMod.dft w k)/(d:ℂ)
  refine ⟨c,?_,?_⟩
  · intro k
    dsimp [c]; rw [norm_div, Complex.norm_natCast, div_le_iff₀ hd, ZMod.dft_apply]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ : ZMod d, B := by
        apply sum_le_sum; intro j _
        simpa [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe] using hw j
      _ = _ := by simp [mul_comm]
  · intro x
    have h := congrFun (ZMod.dft.symm_apply_apply w) x
    rw [ZMod.invDFT_apply] at h
    rw [← h, smul_eq_mul, mul_sum]
    apply sum_congr rfl; intro k _
    simp only [c, smul_eq_mul, div_eq_mul_inv]; ring
end GreenPrimeModel

namespace GreenPrimeModel
open Real Complex
def triangle (N n : ℕ) : ℝ := 1 - (n:ℝ)/(N+1)
def phase (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
open scoped ZMod
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase,Complex.norm_exp]
theorem rational_phase {d : ℕ} [NeZero d] (k : ZMod d) (n : ℕ) :
    phase ((n:ℝ)*(k.val/d)) = ZMod.stdAddChar (k*(n:ZMod d)) := by
  have h := ZMod.stdAddChar_coe (N:=d) (((k.val*n:ℕ):ℤ))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  unfold phase
  push_cast; congr 1; ring
/-- Multiplication by a periodic weight uses only d frequency shifts. -/
theorem periodic_bound {d : ℕ} [NeZero d] (S : Finset ℕ) (f : ℕ → ℂ)
    (w : ZMod d → ℂ) {B E : ℝ} (hw : ∀ r, ‖w r‖ ≤ B)
    (hf : ∀ k : ZMod d, ‖∑ n ∈ S, f n * ZMod.stdAddChar (k*(n:ZMod d))‖ ≤ E) :
    ‖∑ n ∈ S, f n * w (n:ZMod d)‖ ≤ d*B*E := by
  obtain ⟨c,hc,inv⟩ := periodic_expansion w hw
  simp_rw [inv, mul_sum]
  rw [sum_comm]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : ZMod d, B*E := by
      apply sum_le_sum; intro k _
      rw [show (∑ n ∈ S, f n * (c k * ZMod.stdAddChar (k*(n:ZMod d)))) =
        c k * ∑ n ∈ S, f n * ZMod.stdAddChar (k*(n:ZMod d)) by
          rw [mul_sum]; apply sum_congr rfl; intros; ring, norm_mul]
      exact mul_le_mul (hc k) (hf k) (norm_nonneg _) ((norm_nonneg _).trans (hc k))
    _ = _ := by simp [mul_assoc]
end GreenPrimeModel

section
open Complex Real
namespace GreenPrimeModel
theorem sum_one_to (N : ℕ) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i+1) := by
  rw [show Icc 1 N = Ico 1 (N+1) by ext; simp, sum_Ico_eq_sum_range]
  simp [add_comm]
theorem tri_nonneg {N n : ℕ} (hn : n ≤ N+1) : 0 ≤ triangle N n := by
  have h : (n:ℝ) ≤ N+1 := by exact_mod_cast hn
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)
theorem tri_le (N n : ℕ) : triangle N n ≤ 1 := by unfold triangle; linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ (N+1:ℝ) by positivity)]
end GreenPrimeModel
namespace GreenPrimeModel
end GreenPrimeModel
end

namespace GreenFejerBound
open Real GreenPrimeModel
open scoped ComplexConjugate
section
variable (K : ℕ)
def poly (z : ℂ) : ℂ := ∑ k ∈ Icc 1 K, (triangle K k : ℂ) * z^k
private def F (z : ℂ) : ℝ :=
  ∑ k ∈ range K, ((K:ℝ)-k)*(z^(k+1)).re
private theorem poly_re (z : ℂ) :
    (poly K z).re*((K:ℝ)+1) = F K z := by
  simp only [poly,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,sum_one_to,sum_mul,F]
  apply sum_congr rfl
  intro k _
  unfold triangle
  push_cast
  field_simp
  ring
private theorem F_succ (z : ℂ) :
    F (K+1) z = F K z + (z * ∑ k∈range (K+1), z^k).re := by
  simp only [F,Nat.cast_succ,mul_sum,Complex.re_sum,←pow_succ']
  rw [sum_range_succ, sum_range_succ (f:=fun k => (z^(k+1)).re)]
  simp only [add_sub_cancel_left,one_mul]
  rw [←add_assoc,←sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro i _; ring
theorem poly_one : poly K 1 = (K:ℂ)/2 := by
  have he : F K 1 = (K:ℝ)*(K+1)/2 := by
    induction K with
    | zero => simp [F]
    | succ k ih => rw [F_succ,ih]; simp; ring
  apply Complex.ext
  · have h := poly_re K 1
    rw [he] at h
    simp
    apply mul_right_cancel₀ (by positivity : (K:ℝ)+1 ≠ 0)
    rw [h]; ring
  · simp [poly, Complex.im_sum]
theorem poly_lower {z : ℂ} (hz : ‖z‖ ≤ 1) : -(1/2:ℝ) ≤ (poly K z).re := by
  have hs : ∀ n : ℕ, Complex.normSq (∑ k∈range (n+1),z^k) ≤ n+1+2*F n z := by
    intro n
    induction n with
    | zero => simp [F]
    | succ k ih =>
      let G := ∑ i∈range (k+1),z^i
      have e : ∑ i∈range (k+1+1),z^i = 1+z*G := by
        rw [sum_range_succ']; simp [G,mul_sum,pow_succ',add_comm]
      have h := mul_le_of_le_one_left (Complex.normSq_nonneg G)
        (show Complex.normSq z≤1 by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z])
      rw [e,Complex.normSq_add,Complex.normSq_mul,F_succ]
      simp only [Complex.normSq_one,one_mul,Complex.conj_re,Nat.cast_succ]
      change Complex.normSq G ≤ _ at ih
      change 1+Complex.normSq z*Complex.normSq G+2*(z*G).re ≤ _+2*(_+(z*G).re)
      linarith
  have non := (Complex.normSq_nonneg _).trans (hs K)
  rw [←poly_re] at non
  exact le_of_mul_le_mul_right (by linarith only [non] : -(1/2:ℝ)*(K+1) ≤ (poly K z).re*(K+1)) (by positivity)
private def boosted (u z : ℂ) : ℝ :=
  (poly K z).re + ((poly K (z*u)).re + (poly K (z*conj u)).re)/2
private theorem boosted_lower {u z : ℂ} (hu : ‖u‖=1) (hz : ‖z‖≤1) :
    -1 ≤ boosted K u z := by
  unfold boosted
  linarith [poly_lower K hz, poly_lower K (z:=z*u) (by simpa [norm_mul,hu] using hz),
    poly_lower K (z:=z*conj u) (by simpa [norm_mul,hu] using hz)]
private theorem boosted_peak {u : ℂ} (hu : ‖u‖=1) :
    (K:ℝ)/4 - 3/4 ≤ boosted K u u := by
  unfold boosted
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num [poly_one]
  linarith [poly_lower K hu.le, poly_lower K (z:=u*u) (by simp [hu])]
private theorem boosted_expand (u z : ℂ) :
    boosted K u z = ∑ k ∈ Icc 1 K, triangle K k * (1+(u^k).re) * (z^k).re := by
  unfold boosted poly
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_pow, ← map_pow, Complex.conj_re, Complex.conj_im]
  rw [← sum_add_distrib, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring
end
theorem dual {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℂ)
    (a : ι) (ha : a ∈ s) (hw : ∀ i ∈ s, 0 ≤ w i) (hwa : 1 ≤ w a)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hza : ‖z a‖ = 1) (K : ℕ) :
    ∃ c : ℕ → ℝ, (∀ k ∈ Icc 1 K, 0≤c k ∧ c k≤2) ∧
      (K:ℝ)/4 ≤ (∑ i ∈ s, w i) + ∑ k ∈ Icc 1 K, c k * ∑ i ∈ s, w i * (z i^k).re := by
  let B := boosted K (z a)
  have hn (i) (hi : i ∈ s) : 0 ≤ B (z i) + 1 := by
    linarith [boosted_lower K hza (hz i hi)]
  have hl : (K:ℝ)/4 + 1/4 ≤ ∑ i ∈ s, w i * (B (z i)+1) := calc
    _ ≤ B (z a) + 1 := by linarith [boosted_peak K hza]
    _ ≤ w a * (B (z a)+1) := le_mul_of_one_le_left (hn a ha) hwa
    _ ≤ _ := single_le_sum (fun i hi => mul_nonneg (hw i hi) (hn i hi)) ha
  simp_rw [mul_add, mul_one] at hl
  rw [sum_add_distrib] at hl
  let c := fun k => triangle K k * (1 + ((z a)^k).re)
  have hcoeff (k : ℕ) (hk : k ∈ Icc 1 K) : 0 ≤ c k ∧ c k ≤ 2 := by
    have hr := Complex.abs_re_le_norm ((z a)^k)
    rw [norm_pow, hza, one_pow, abs_le] at hr
    have htr : 0≤triangle K k ∧ triangle K k≤1 := ⟨tri_nonneg (Nat.le_succ_of_le (mem_Icc.mp hk).2),tri_le K k⟩
    exact ⟨mul_nonneg htr.1 (by linarith), by
      calc
        c k ≤ 1 * (1+((z a)^k).re) := mul_le_mul_of_nonneg_right htr.2 (by linarith)
        _ ≤ 2 := by linarith⟩
  have he : ∑ i ∈ s, w i * B (z i) = ∑ k ∈ Icc 1 K, c k * ∑ i ∈ s, w i * ((z i)^k).re := by
    simp only [B, boosted_expand, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    unfold c
    ring
  rw [he] at hl
  exact ⟨c,hcoeff,by linarith⟩
end GreenFejerBound

namespace GreenFejerBound
open Real Complex
/-- A residual term with geometric ratio 5/8 still permits the full competing-zero
range x ≤ 1/2. The error in the normalized sums has ratio at most 15/16. -/
theorem repulsion {ι : Type*} (s : Finset ι) (z : ι → ℂ) (b : ι → ℕ) (i : ι)
    {L δ x : ℝ} (hi : i∈s) (hb : 1≤b i) (hL : 1≤L) (hδ : 0<δ)
    (hx : 0≤x) (hx' : x≤1/2) (hz : 1/(1+x) ≤ ‖z i‖)
    (hS : ∑ j ∈ s, (b j:ℝ) ≤ L)
    (hp : ∀ k : ℕ, 1≤k → (∑ j ∈ s, (b j:ℂ)*z j^k).re ≤ 2*k*δ+L*(5/8:ℝ)^k) :
    Real.log (1/(10000*L*δ))/(10000*L) ≤ x := by
  classical
  let y (j : ι) := if b j = 0 then (0:ℂ) else z j
  obtain ⟨a,ha,H⟩ := s.exists_max_image (fun j => ‖y j‖) ⟨i,hi⟩
  let R := ‖y a‖
  have hbase : 1/(1+x) ≤ R := hz.trans (by simpa [y,show b i≠0 by omega,R] using H i hi)
  have hR : 0<R := lt_of_lt_of_le (by positivity) hbase
  have hba : b a≠0 := by intro h; simp [R,y,h] at hR
  let K := ⌈256*L⌉₊
  have hlo : 256*L ≤ (K:ℝ) := Nat.le_ceil _
  have hhi : (K:ℝ)≤257*L := by have := Nat.ceil_lt_add_one (by linarith : 0≤256*L); dsimp [K]; linarith
  have hkp : 0<(K:ℝ) := by linarith
  have hd (j) : ‖y j/(R:ℂ)‖=‖y j‖/R := by simp [Real.norm_eq_abs,abs_of_pos hR]
  obtain ⟨c,hc,hdul⟩ := dual s (fun j => (b j:ℝ)) (fun j => y j/(R:ℂ)) a ha
    (fun j _ => Nat.cast_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hba)
    (fun j hj => (hd j).trans_le ((div_le_one hR).mpr (H j hj)))
    (by rw [hd,show ‖y a‖=R from rfl,div_self hR.ne']) K
  have hcoef (j : ι) (k : ℕ) : (b j:ℝ)*(y j^k).re = ((b j:ℂ)*z j^k).re := by
    by_cases h : b j=0 <;> simp [y,h,Complex.mul_re]
  have hsum (k : ℕ) : ∑ j ∈ s, (b j:ℝ)*((y j/(R:ℂ))^k).re =
      (∑ j ∈ s, (b j:ℂ)*z j^k).re/R^k := by
    simp only [div_pow,←ofReal_pow,div_ofReal_re,←mul_div_assoc,hcoef,
      ←sum_div,re_sum]
  simp_rw [hsum] at hdul
  have hRinv : R⁻¹≤1+x := by rw [inv_le_comm₀ hR (by positivity),←one_div]; exact hbase
  have ht (k : ℕ) (hk : k∈Icc 1 K) :
      c k*((∑ j ∈ s, (b j:ℂ)*z j^k).re/R^k) ≤
      4*K*δ*(1+x)^K + 2*L*(15/16:ℝ)^k := by
    have hk' := mem_Icc.mp hk
    have hrp : R⁻¹^k ≤ (1+x)^k := pow_le_pow_left₀ (by positivity) hRinv _
    have hA := hrp.trans (pow_le_pow_right₀ (by linarith : 1≤1+x) hk'.2)
    have hq : (5/8:ℝ)*R⁻¹ ≤ 15/16 := by linarith
    have hB := pow_le_pow_left₀ (by positivity) hq k
    have hnr : (k:ℝ)≤K := by exact_mod_cast hk'.2
    calc _ ≤ 2*((2*k*δ+L*(5/8:ℝ)^k)*R⁻¹^k) := by
           rw [div_eq_mul_inv,←inv_pow]
           exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp k hk'.1) (by positivity)) (hc k hk).1).trans
             (mul_le_mul_of_nonneg_right (hc k hk).2 (by positivity))
         _ = 2*((2*k*δ)*R⁻¹^k)+2*L*((5/8:ℝ)*R⁻¹)^k := by rw [mul_pow]; ring
         _ ≤ _ := by
           have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : 2*(k:ℝ)≤2*K) hδ.le)
             hA (by positivity) (by positivity)
           have h2 := mul_le_mul_of_nonneg_left hB (by positivity : 0≤2*L)
           linarith
  have hs := sum_le_sum ht
  simp only [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,←mul_sum] at hs
  have hgeo : ∑ j ∈ Icc 1 K, (15/16:ℝ)^j ≤ 15 := by
    rw [show Icc 1 K=Ico 1 (K+1) by ext; simp,geom_sum_Ico (by norm_num : (15/16:ℝ)≠1) (by omega)]
    rw [div_eq_mul_inv]
    norm_num
    linarith only [pow_nonneg (by norm_num : (0:ℝ)≤15/16) (K+1)]
  have hcost := mul_le_mul_of_nonneg_left hgeo (by positivity : 0≤2*L)
  have hfirst : (K:ℝ) ≤ K*(32*K*δ*(1+x)^K) := by nlinarith only [hdul,hs,hlo,hS,hcost]
  have hone : 1 ≤ 32*K*δ*(1+x)^K := le_of_mul_le_mul_left (by simpa using hfirst) hkp
  have he : (1+x)^K ≤ Real.exp ((K:ℝ)*x) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _
  have hbound : 1 ≤ (10000*L*δ)*Real.exp ((K:ℝ)*x) := hone.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : 32*(K:ℝ)≤10000*L) hδ.le) he
      (by positivity) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤10000*L) hx |>.trans_eq (mul_comm ..))
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hbound
end GreenFejerBound

namespace GreenCancelledRows
open Complex Real Multiset GlobalTheory.Lin
open scoped Classical
private theorem multiset_step (W : Multiset ℂ) {z : ℂ} (hz : z∈W) {L δ x : ℝ}
    (hL : 1≤L) (hδ : 0<δ) (hx : 0≤x) (hx' : x≤1/2) (hsize : 1/(1+x)≤‖z‖)
    (hcard : (W.card:ℝ)≤L) (hupper : ∀ k : ℕ, 1≤k → moment k W≤2*k*δ+L*(5/8:ℝ)^k) :
    Real.log (1/(10000*L*δ))/(10000*L)≤x := by
  apply GreenFejerBound.repulsion W.toFinset id W.count z (Multiset.mem_toFinset.mpr hz)
    (Multiset.one_le_count_iff_mem.mpr hz) hL hδ hx hx' hsize
  · rw [←W.toFinset_sum_count_eq] at hcard
    exact_mod_cast hcard
  · intro k hk
    have h := hupper k hk
    simpa [moment,Finset.sum_multiset_map_count,nsmul_eq_mul] using h
private theorem mem_row {q : ℕ} [NeZero q] (ε ψ : DirichletCharacter ℂ q) {β t L : ℝ}
    (W : LocalZeros ψ t L) {w : ℂ} (hw : ‖centre t-w‖≤27/16) (hw1 : w≠1)
    (hz : LFunction ψ w=0) (ho : 1≤ord ψ w) (hd : ψ≠ε ∨ w≠β ∨ 2≤ord ψ w) :
    atom t w ∈ row ε ψ β W := by
  apply Multiset.mem_map_of_mem
  have he := W.multiplicity w hw hw1 hz
  have hm : w∈W.zeros := one_le_count_iff_mem.mp (he.symm ▸ ho)
  split_ifs with h
  · rcases hd.resolve_left (not_not.mpr h) with hne|hmult
    · exact (mem_erase_of_ne hne).mpr hm
    · by_cases hx : w=(β:ℂ)
      · subst w; rw [←one_le_count_iff_mem,count_erase_self,he]; omega
      · exact (mem_erase_of_ne hx).mpr hm
  · exact hm
private theorem sum_moment (j : ℕ) (A B : Multiset ℂ) :
    moment j (A+B)=moment j A+moment j B := by simp [moment]
theorem repulsion_of_rows {C : ℝ} (hC : 1≤C)
    (localZeros : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (t L : ℝ),
      Real.log ((q:ℝ)*(|t|+2))≤L → Nonempty (LocalZeros ψ t (C*L)))
    (order : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (w : ℂ),
      w≠1 → LFunction ψ w=0 → 1≤ord ψ w) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (ε χ : DirichletCharacter ℂ q)
      (β L : ℝ) (ρ : ℂ), ε≠1 → ε^2=1 → β<1 → 1/2≤β → LFunction ε β=0 →
      LFunction χ ρ=0 → 1/2≤ρ.re → ρ.re<1 → (χ≠ε ∨ ρ≠β ∨ 2≤ord ε β) →
      Real.log ((q:ℝ)*(|ρ.im|+2))≤L → c*Real.log (c/((1-β)*L))/L ≤ 1-ρ.re := by
  let D := 4*C+8
  have hD : 12≤D := by dsimp [D]; linarith
  let c := 1/(20000*D)
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro q _ ε χ β L ρ hne hquad hb hb0 hβ hρ hσ hσ' hdist hL
  let t := ρ.im
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have h0 : Real.log ((q:ℝ)*(|(0:ℝ)|+2))≤L := by
    apply le_trans _ hL
    apply log_le_log (by positivity)
    rw [abs_zero]; gcongr; positivity
  have hhalf : 1/2 ≤ L := by
    have h2 : Real.log 2 ≤ Real.log ((q:ℝ)*(|(0:ℝ)|+2)) := log_le_log (by norm_num) (by rw [abs_zero]; linarith)
    linarith [log_two_gt_d9]
  have hLp : 0<L := by linarith
  have hd : 0<1-β := by linarith
  obtain ⟨A⟩ := localZeros q 1 0 L h0
  obtain ⟨B⟩ := localZeros q ε 0 L h0
  obtain ⟨U⟩ := localZeros q χ t L hL
  obtain ⟨V⟩ := localZeros q (χ*ε) t L hL
  let W := row ε 1 β A + row ε ε β B + row ε χ β U + row ε (χ*ε) β V
  have hcent : centre t-ρ = ((2-ρ.re:ℝ):ℂ) := by apply Complex.ext <;> simp [centre,t]
  have hw : ‖centre t-ρ‖≤27/16 := by rw [hcent,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith
  have hnρ : ρ≠1 := by rintro rfl; simp at hσ'
  have front := mem_row ε χ (β:=β) U hw hnρ hρ (order q χ ρ hnρ hρ) (by
    rcases hdist with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · by_cases he : χ=ε <;> by_cases hz : ρ=(β:ℂ)
      all_goals first | exact Or.inl he | exact Or.inr (Or.inl hz) | exact Or.inr (Or.inr (by simpa [he,hz] using h)))
  have mem : atom t ρ∈W := by simp [W,front]
  have hge : 1/(1+(1-ρ.re))≤‖atom t ρ‖ := by
    simp only [atom,norm_inv,hcent,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<2-ρ.re),one_div,show 1+(1-ρ.re)=2-ρ.re by ring,le_refl]
  have hbudget : 1≤D*L := by nlinarith [mul_nonneg (show 0≤D-12 by linarith) (show 0≤L-1/2 by linarith)]
  have hcard : (W.card:ℝ)≤D*L := by
    simp only [W,card_add,Nat.cast_add]
    dsimp [D]; linarith [row_card ε 1 β A,row_card ε ε β B,row_card ε χ β U,row_card ε (χ*ε) β V]
  have hb1 : (β:ℂ)≠1 := by exact_mod_cast hb.ne
  have hbOrd := order q ε β hb1 hβ
  have hmul1 : χ*ε=1 ↔ χ=ε := by
    constructor
    · intro h; have he := congrArg (· * ε) h; simpa [mul_assoc,←sq,hquad] using he
    · rintro rfl; simpa [sq] using hquad
  have hmulε : χ*ε=ε ↔ χ=1 := by simpa only [one_mul] using (mul_left_inj ε : χ*ε=1*ε ↔ χ=1)
  have moments (j : ℕ) (hj : 1≤j) : moment j W ≤ 2*j*(2*(1-β))+(D*L)*(5/8:ℝ)^j := by
    cases j with
    | zero => omega
    | succ k =>
      have aa := row_step ε 1 A hb hbOrd hβ k
      have bb := row_step ε ε B hb hbOrd hβ k
      have uu := row_step ε χ U hb hbOrd hβ k
      have vv := row_step ε (χ*ε) V hb hbOrd hβ k
      have pp := GreenDerivativeEuler.positive ε χ hquad k t
      change 0≤(derSeries _ k (centre 0)+derSeries _ k (centre 0)+derSeries _ k (centre t)+derSeries _ k (centre t)).re at pp
      simp only [principal, if_pos rfl,if_neg hne,if_neg (Ne.symm hne),hmul1,hmulε,ite_true,add_re] at aa bb uu vv pp
      have tail : 4*(C*L+1) ≤ D*L := by dsimp [D]; linarith
      have cost := mul_le_mul_of_nonneg_right tail (pow_nonneg (by norm_num : (0:ℝ)≤5/8) (k+1))
      simp only [W,sum_moment,Nat.cast_succ]
      have hh := add_le_add (add_le_add aa bb) (add_le_add uu vv)
      by_cases hχ : χ=1
      · simp only [if_pos hχ] at hh
        linear_combination hh + pp + cost
      · simp only [if_neg hχ] at hh
        linear_combination hh + pp + cost
  have key := multiset_step W mem hbudget (show 0<2*(1-β) by positivity)
    (sub_nonneg.mpr hσ'.le) (show 1-ρ.re≤1/2 by linarith) hge hcard moments
  rw [div_le_iff₀ (by positivity)] at key
  have harg : c/((1-β)*L)=1/(10000*(D*L)*(2*(1-β))) := by dsimp [c]; field_simp; ring
  rw [harg,div_le_iff₀ hLp]
  dsimp [c]
  rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ'.le) (show 0≤10000*(D*L) by positivity)]
end GreenCancelledRows

namespace GreenCancelledRows
open Multiset Complex GlobalTheory.Lin
open scoped Classical
section
variable (Z : Finset ℂ) (m : ℂ→ℕ)
private def withOrders : Multiset ℂ :=
  ∑ w ∈ Z, replicate (m w) w
private theorem withOrders_moment (t : ℝ) (k : ℕ) :
    moment k ((withOrders Z m).map (atom t)) =
      (∑ w ∈ Z,(m w:ℂ)/(centre t-w)^k).re := by
  unfold withOrders moment
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a Z ha ih =>
    rw [sum_insert ha, sum_insert ha,map_add,map_add,sum_add,add_re,add_re,ih]
    simp [atom,div_eq_mul_inv]
end
theorem of_finite_set {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} {t L : ℝ} (Z : Finset ℂ)
    (cover : ∀ w, ‖centre t-w‖≤27/16 → w≠1 → LFunction ψ w=0 → w∈Z)
    (total : ∑ w ∈ Z,(ord ψ w:ℝ) ≤ L)
    (err : ∀ k, (derSeries (fun n => ψ (n:ZMod q)) k (centre t)).re +
      (∑ w ∈ Z,(ord ψ w:ℂ)/(centre t-w)^(k+1)).re ≤ principal ψ t (k+1)+L*(5/8:ℝ)^(k+1)) :
    Nonempty (LocalZeros ψ t L) := by
  refine ⟨⟨withOrders Z (ord ψ),?_,?_,?_⟩⟩
  · intro w hd hw hz
    simp [withOrders,count_sum',count_replicate,cover w hd hw hz]
  · simpa [withOrders,card_sum] using total
  · intro k; rw [withOrders_moment]; exact err k
end GreenCancelledRows

namespace GreenCancelledRows
open Multiset Complex GlobalTheory.Lin
open scoped Classical
theorem lists_from_positive_disc : ∃ C : ℝ, 1≤C ∧ ∀ (q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ q) (t L : ℝ), Real.log ((q:ℝ)*(|t|+2))≤L →
    Nonempty (LocalZeros ψ t (C*L)) := by
  let A := GreenDisk.diskConstant
  have hA : 0 < A := GreenDisk.diskConstant_pos
  refine ⟨2*A+1,by linarith,?_⟩
  intro q _ ψ t L hL
  let J := Real.log ((q:ℝ)*(|t|+2))
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hJ : 0≤J := Real.log_nonneg (by nlinarith [abs_nonneg t,mul_nonneg (show (0:ℝ)≤q by positivity) (abs_nonneg t)])
  have hL0 := hJ.trans hL
  obtain ⟨fin,count,_⟩ := GreenDisk.detector_expansion ψ 2 t 0 (by norm_num) le_rfl
  apply of_finite_set fin.toFinset
  · intro w hw hne hz
    apply fin.mem_toFinset.mpr
    exact ⟨(by simpa [centre, norm_sub_rev] using hw), Or.inr hne, hz⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ fin] at count
    exact count.trans (by change A*J ≤ (2*A+1)*L; nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hL),mul_nonneg hA.le hL0])
  · intro k
    obtain ⟨_,_,h⟩ := GreenDisk.detector_expansion ψ 2 t k (by norm_num) le_rfl
    rw [finsum_mem_eq_finite_toFinset_sum _ fin] at h
    have bound := (re_le_norm _).trans h
    have hcoef : A*J/(2-2/5)^k ≤ ((2*A+1)*L)*(5/8:ℝ)^(k+1) := by
      have hev : (2-2/5:ℝ)⁻¹ = 5/8 := by norm_num
      rw [div_eq_mul_inv, ← inv_pow, hev, pow_succ]
      have hconst : A*J ≤ (2*A+1)*L*(5/8) := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hL)]
      nlinarith only [mul_le_mul_of_nonneg_right hconst (pow_nonneg (by norm_num : 0 ≤ (5/8:ℝ)) k)]
    simp only [ofReal_ofNat,add_re,sub_re,apply_ite Complex.re,zero_re] at bound
    simp only [principal,atom,centre,inv_pow,one_div] at *
    linarith
end GreenCancelledRows

section
open Complex GlobalTheory.Lin
theorem GlobalTheory.T.one_sub_re_ge_of_exceptional_zero_repulsion : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β L : ℝ) (ρ : ℂ), χ₁ ≠ 1 → χ₁ ^ 2 = 1 → β < 1 → 1 / 2 ≤ β → LFunction χ₁ β = 0 → LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → (χ ≠ χ₁ ∨ ρ ≠ β ∨ 2 ≤ ord χ₁ β) → Real.log (q * (|ρ.im| + 2)) ≤ L → c * Real.log (c / ((1 - β) * L)) / L ≤ 1 - ρ.re := by
  obtain ⟨C,hC,H⟩ := GreenCancelledRows.lists_from_positive_disc
  exact GreenCancelledRows.repulsion_of_rows hC H (fun _ _ ψ _ hw hz => GreenDisk.one_le_order ψ hw hz)
end

section
open Real
open LeanLab.PNTPort.LargeSieve (e norm_e)
open LeanLab.PNTPort.Vinogradov (S dirichlet_reduced)
open ArithmeticFunction
namespace GreenMinor
/-- Frequency avoids all reduced rationals with small denominator, including all integer translates. -/
def Away (N : ℕ) (δ θ : ℝ) : Prop :=
  ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q:ℝ) ≤ (N:ℝ)^δ → IsCoprime a (q:ℤ) →
    (N:ℝ)^(-1+δ) < |θ - a / q|
/-- The prime-only Fourier sum. -/
noncomputable def primes (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ (Icc 1 m).filter Nat.Prime, (Real.log k : ℂ)*e (k*θ)
end GreenMinor
namespace GreenMinor
/-- The wider denominator cutoff reserves room for all shifts k/d, d ≤ D. -/
def Outside (N D : ℕ) (δ θ : ℝ) : Prop :=
  ∀ r : ℚ, (r.den:ℝ) ≤ D*(N:ℝ)^δ → (N:ℝ)^(-1+δ) < |θ-(r:ℝ)|
theorem away_add_rat {N D d : ℕ} {δ θ : ℝ} (h : Outside N D δ θ)
    (hd : 1 ≤ d) (hdD : d ≤ D) (k : ℕ) : Away N δ (θ+k/d) := by
  intro q a hq hqN _
  let r : ℚ := Rat.divInt (a*(d:ℤ)-(k:ℤ)*q) ((d*q:ℕ):ℤ)
  have hden : r.den ∣ d*q := by unfold r; exact_mod_cast Rat.den_dvd (a*(d:ℤ)-(k:ℤ)*q) (d*q:ℕ)
  have hr : (r.den:ℝ) ≤ D*(N:ℝ)^δ := by
    calc _ ≤ ((d*q:ℕ):ℝ) := by exact_mod_cast Nat.le_of_dvd (by positivity : 0 < d*q) hden
         _ ≤ _ := by push_cast; gcongr
  have he : (r:ℝ) = (a:ℝ)/q - k/d := by
    simp only [r, Rat.cast_divInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  simpa only [he, sub_sub_eq_add_sub] using h r hr
end GreenMinor
end

namespace GreenFiniteCosine
open Complex
section
variable {M : ℕ} [NeZero M]
private def wave (r : ZMod M) (k : ℤ) : ℂ :=
  ZMod.stdAddChar ((k:ZMod M)*r)
private theorem orth (k : ℤ) (h : |k|<(M:ℤ)) :
    ∑ r : ZMod M, wave r k = if k=0 then (M:ℂ) else 0 := by
  by_cases hk : k=0
  · simp [hk,wave]
  · rw [if_neg hk]
    change ∑ r : ZMod M, (ZMod.stdAddChar.mulShift (k:ZMod M)) r=0
    apply AddChar.sum_eq_zero_of_ne_one
    apply ZMod.isPrimitive_stdAddChar
    intro he; have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd k M).mp he
    have ha : (M:ℤ)∣|k| := (dvd_abs _ _).mpr hd
    exact (not_le.mpr h) (Int.le_of_dvd (abs_pos.mpr hk) ha)
private theorem wave_nat (r : ZMod M) (k : ℕ) :
    wave r k = GreenPrimeModel.phase (k*((r.val:ℝ)/M)) := by
  have h : ((k:ZMod M)*r) = (((k:ℤ)*(r.val:ℤ):ℤ):ZMod M) := by simp
  rw [wave,Int.cast_natCast,h,ZMod.stdAddChar_coe]
  unfold GreenPrimeModel.phase
  congr 2; push_cast; ring
section
variable (A : Finset ℤ) (k : ℤ)
include A k
private def corr (r : ZMod M) :=
  ∑ x∈A, ∑ y∈A, wave r (x-y+k)
private theorem corr_eq (r : ZMod M) :
    corr A k r = wave r k*(‖∑ x∈A, wave r x‖^2:ℝ) := by
  rw [Complex.sq_norm,←Complex.mul_conj,map_sum,Finset.sum_mul_sum]
  simp only [corr,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [wave,Int.cast_add,Int.cast_sub,add_mul,sub_mul,AddChar.map_add_eq_mul,
    sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  unfold wave
  ring
private theorem total
    (bound : ∀ x∈A, ∀ y∈A, |x-y+k|<(M:ℤ)) :
    ∑ r : ZMod M, corr A k r = ∑ x∈A, ∑ y∈A, if x-y+k=0 then (M:ℂ) else 0 := by
  simp only [corr]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => orth _ (bound x hx y hy)
end
end
def transform (N : ℕ) (w : ℕ → ℂ) (θ : ℝ) :=
  ∑ n∈Icc 1 N, w n*GreenPrimeModel.phase (n*θ)
theorem avoid (N : ℕ) (w : ℕ→ℂ) (E : ℝ) (hE : 0≤E)
    (hT : ∀ θ, 0 ≤ E+(transform N w θ).re)
    (A : Finset ℤ) (hA : A ⊆ Icc 1 (N:ℤ))
    (havoid : ∀ x∈A, ∀ y∈A, ∀ n∈Icc 1 N, x-y=(n:ℤ) → w n=0) :
    (A.card:ℝ)*(E+(transform N w 0).re) ≤ (2*(N:ℝ)+1)*E := by
  let M := 2*N+1
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  have bd (k : ℕ) (hk : k≤N) (x : ℤ) (hx : x∈A) (y : ℤ) (hy : y∈A) : |x-y+k|<(M:ℤ) := by
    obtain ⟨_,_⟩ := mem_Icc.mp (hA hx)
    obtain ⟨_,_⟩ := mem_Icc.mp (hA hy)
    dsimp [M]; push_cast; rw [abs_lt]; omega
  have base : ∑ r : ZMod M, corr A 0 r=(A.card:ℂ)*M := by
    rw [total A 0 (bd 0 (Nat.zero_le N))]
    simp [sub_eq_zero]
  have cross (n : ℕ) (hn : n∈Icc 1 N) : ∑ r : ZMod M, w n*corr A n r=0 := by
    rw [←mul_sum,total _ _ (bd n (mem_Icc.mp hn).2),mul_sum]
    refine sum_eq_zero (fun x hx => ?_)
    rw [mul_sum]; apply sum_eq_zero; intro y hy
    split_ifs with he
    · rw [havoid y hy x hx n hn (by omega),zero_mul]
    · rw [mul_zero]
  let P (r : ZMod M) := (E:ℂ)*corr A 0 r+∑ n∈Icc 1 N, w n*corr A n r
  have factor (r : ZMod M) : (P r).re = (E+(transform N w ((r.val:ℝ)/M)).re)*(‖∑ x∈A, wave r x‖^2) := by
    simp only [P,corr_eq,←mul_assoc (w _),wave_nat,←sum_mul,←add_mul,
      show wave r 0=1 by simp [wave],one_mul,Complex.mul_re,ofReal_re,ofReal_im,
      mul_zero,sub_zero,add_re,transform]
  have sumP : ∑ r, P r=(E:ℂ)*((A.card:ℂ)*M) := by
    unfold P; rw [sum_add_distrib,←mul_sum,base,sum_comm]
    simp [sum_eq_zero cross]
  have h := single_le_sum (s:=univ) (f:=fun r => (P r).re)
    (fun r _ => (factor r).symm ▸ mul_nonneg (hT _) (sq_nonneg _)) (mem_univ 0)
  rw [←re_sum,sumP,factor] at h
  simp [wave,Complex.mul_re] at h
  rcases A.eq_empty_or_nonempty with he|he
  · simp [he]; positivity
  · have hp : (0:ℝ)<A.card := by exact_mod_cast he.card_pos
    dsimp [M] at h; push_cast at h
    exact le_of_mul_le_mul_left (a:=(A.card:ℝ)) (by nlinarith only [h]) hp
end GreenFiniteCosine
