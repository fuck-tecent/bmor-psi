import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/- The zeta floor integral is due to the already verified Goldbach density
proof. The finite-prime masks and the elementary local norm bounds are
proved in this file; the explicit constants follow by multiplication. -/

open Finset
open scoped BigOperators
namespace ReflectedEulerBound
noncomputable section

private def u (p : ℕ) (z : ℂ) : ℂ := (p : ℂ) ^ (-z)

private def a (p : ℕ) (z : ℂ) : ℂ := 1 - ((1 - u p z) / ((p : ℂ) - 1)) ^ 2

private def mask (z : ℂ) (T : Finset ℕ) (p : ℕ) : ℂ :=
  if p.Prime ∧ p ∉ T then a p z else 1

private lemma norm_u_le_one (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖u p z‖ ≤ 1 := by
  rw [u, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p) (-z), Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ p by omega))
    (neg_nonpos.mpr hz)

private lemma norm_mask_sub_one_le (z : ℂ) (hz : 0 ≤ z.re) (T : Finset ℕ) (p : ℕ) :
    ‖mask z T p - 1‖ ≤ 16 / (p : ℝ) ^ 2 := by
  by_cases h : p.Prime ∧ p ∉ T
  · have hpos : (0 : ℝ) < p := by exact_mod_cast h.1.pos
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast h.1.two_le
    have hden : (0 : ℝ) < p - 1 := by linarith
    have hcancel : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hden]
    have hbase : ‖1 - u p z‖ ≤ 2 := calc
      ‖1 - u p z‖ ≤ ‖(1 : ℂ)‖ + ‖u p z‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith [norm_u_le_one p h.1.two_le z hz]
    have hquot : ‖1 - u p z‖ / ((p : ℝ) - 1) ≤ 4 / (p : ℝ) := by
      calc
        _ ≤ 2 / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hbase hden.le
        _ ≤ _ := by rw [div_le_div_iff₀ hden hpos]; linarith
    rw [mask, ite_eq_left h, a]
    rw [show ∀ X : ℂ, 1 - X - 1 = -X by intro X; ring, norm_neg, norm_pow, norm_div, hcancel]
    calc
      _ ≤ (4 / (p : ℝ))^2 := pow_le_pow_left₀ (by positivity) hquot _
      _ = _ := by rw [div_pow]; norm_num
  · simp only [mask, ite_eq_right h, sub_self, norm_zero]
    positivity

private lemma multipliable_mask (z : ℂ) (hz : 0 ≤ z.re) (T : Finset ℕ) :
    Multipliable (mask z T) := by
  have hs : Summable (fun p : ℕ => 16 / (p : ℝ)^2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (16 : ℝ)
  have hs' := hs.of_nonneg_of_le (fun p => norm_nonneg (mask z T p - 1))
    (norm_mask_sub_one_le z hz T)
  convert multipliable_one_add_of_summable hs' using 1
  funext p
  ring

private lemma mask_split (z : ℂ) (hz : 0 ≤ z.re) (T P : Finset ℕ) (hTP : T ⊆ P) :
    (∏' p : ℕ, mask z T p) = (∏ p ∈ P, mask z T p) * ∏' p : ℕ, mask z P p := by
  classical
  have hfin : Multipliable (Set.mulIndicator (P : Set ℕ) (mask z T)) :=
    multipliable_of_hasFiniteMulSupport
      ((P.finite_toSet).subset Set.mulSupport_mulIndicator_subset)
  rw [prod_eq_tprod_mulIndicator]
  rw [← hfin.tprod_mul (multipliable_mask z hz P)]
  apply tprod_congr
  intro p
  by_cases hp : p ∈ P
  · simp [Set.mulIndicator_of_mem, hp, mask]
  · have hpt : p ∉ T := fun h => hp (hTP h)
    simp [Set.mulIndicator_of_notMem, hp, hpt, mask]

private lemma norm_exp_sub_one_left (w : ℂ) (hw : w.re ≤ 0) : ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  let f (t : ℝ) := Complex.exp ((t : ℂ) * w)
  let f' (t : ℝ) := Complex.exp ((t : ℂ) * w) * w
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa [f,f'] using (hc.mul_const w).cexp.hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖f' t‖ ≤ ‖w‖ := by
    change ‖Complex.exp ((t : ℂ) * w) * w‖ ≤ ‖w‖
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.1 hw))
  simpa [f] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd hbound

private lemma norm_one_sub_u (p : ℕ) (hp : 2 ≤ p) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖1 - u p z‖ ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := by
  let L : ℝ := Real.log (p : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let w : ℂ := (L : ℂ) * (-z)
  have hw : w.re ≤ 0 := by
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hL (neg_nonpos.mpr hz)
  have hexp : u p z = Complex.exp w := by
    rw [u, Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log]
  have hnorm : ‖u p z‖ ≤ 1 := by
    rw [hexp, Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hw
  refine le_min ?_ ?_
  · have hh := norm_sub_le (1 : ℂ) (u p z)
    rw [norm_one] at hh
    linarith
  · calc
      ‖1 - u p z‖ = ‖Complex.exp w - 1‖ := by rw [hexp, norm_sub_rev]
      _ ≤ ‖w‖ := norm_exp_sub_one_left _ hw
      _ = _ := by
        change ‖(L : ℂ) * (-z)‖ = ‖z‖ * L
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, norm_neg, mul_comm]

private def supFactor (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)^2

private lemma supFactor_tail (n : ℕ) :
    (∏ k ∈ Finset.range n, supFactor (k+1)) ≤ 2*((n:ℝ)+1)/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ]
    let x := (n:ℝ)+2
    have hx : 2 ≤ x := by
      unfold x
      have h : (0:ℝ) ≤ n := by positivity
      linarith
    have hx₀ : 0<x := by linarith
    have hm : 0<(x-1)*(x+1) := mul_pos (by linarith) (by linarith)
    have hxx : (x-1)*(x+1) ≤ x^2 := by nlinarith
    have hf : supFactor (n+1) ≤ x^2/((x-1)*(x+1)) := by
      unfold supFactor
      push_cast
      rw [show (n:ℝ)+1+1=x by unfold x; ring]
      calc
        _ ≤ 1+1/((x-1)*(x+1)) :=
          (add_le_add le_rfl (one_div_le_one_div_of_le hm hxx))
        _ = _ := by
          have hx1 : x-1 ≠ 0 := by linarith
          have hx2 : x+1 ≠ 0 := by linarith
          field_simp [hx1,hx2]
          ring
    have hprev : 2*((n:ℝ)+1)/((n:ℝ)+2)=2*(x-1)/x := by unfold x; ring
    rw [hprev] at ih
    calc
      _ ≤ (2*(x-1)/x)*(x^2/((x-1)*(x+1))) :=
        mul_le_mul ih hf (by unfold supFactor; positivity)
          (div_nonneg (by linarith) hx₀.le)
      _ = _ := by
        have hx1 : x-1 ≠ 0 := by linarith
        have hx2 : x+1 ≠ 0 := by linarith
        rw [show 2*((n:ℝ)+1+1)/((n:ℝ)+1+2)=2*x/(x+1) by unfold x; ring]
        field_simp

private lemma supFactor_prod (n : ℕ) : (∏ k ∈ Finset.range n, supFactor k) ≤ 4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Finset.prod_range_succ']
    have hn : 2*((n:ℝ)+1)/((n:ℝ)+2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb := (supFactor_tail n).trans hn
    norm_num [supFactor] at hb ⊢
    nlinarith

private lemma norm_a_odd (p : ℕ) (z : ℂ) (hp : p.Prime) (hp' : 2<p)
    (hz : 0≤z.re) :
    ‖a p z‖ ≤ supFactor ((p-1)/2-1) := by
  have hpR : (2:ℝ)<p := by exact_mod_cast hp'
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have ho := hp.odd_of_ne_two (by omega : p≠2)
  have he : (p:ℝ)-1 = 2*((((p-1)/2-1:ℕ):ℝ)+1) := by
    obtain ⟨k,hk⟩ := ho
    have h : (p-1)/2-1+1 = k := by omega
    have hkR : (p:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hk
    have hr : ((((p-1)/2-1:ℕ):ℝ)+1) = (k:ℝ) := by exact_mod_cast h
    linarith
  have hden : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp0]
  have hu := (norm_one_sub_u p hp.two_le z hz).trans (min_le_left _ _)
  unfold a supFactor
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖((1-u p z)/((p:ℂ)-1))^2‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one,norm_pow,norm_div,hden,he]
      have h := div_le_div_of_nonneg_right hu (by positivity :
        0 ≤ 2*((((p-1)/2-1:ℕ):ℝ)+1))
      refine add_le_add (show (1:ℝ)≤1 from le_rfl) ?_
      refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
      field_simp

private lemma tail_bound (z : ℂ) (hz : 0≤z.re) (T : Finset ℕ) :
    ‖∏' p : ℕ, mask z (insert 2 T) p‖ ≤ 4 := by
  classical
  have hf := multipliable_mask z hz (insert 2 T)
  rw [hf.norm_tprod]
  apply hf.norm.tprod_le_of_prod_le
  intro s
  let good : Finset ℕ := s.filter fun p => p.Prime ∧ p ∉ insert 2 T
  let idx : ℕ → ℕ := fun p => (p-1)/2-1
  have hprod : (∏ p ∈ s, ‖mask z (insert 2 T) p‖) = ∏ p ∈ good, ‖a p z‖ := by
    unfold good
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    unfold mask
    split_ifs
    · rfl
    · exact norm_one
  rw [hprod]
  refine (Finset.prod_le_prod_of_injOn₀ (t:=Finset.range (s.sup id + 1)) idx ?_ ?_ ?_ ?_ ?_).trans
    (supFactor_prod _)
  · intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hxt : x≠2 := fun h=>hx'.2 (h ▸ Finset.mem_insert_self 2 T)
    have hyt : y≠2 := fun h=>hy'.2 (h ▸ Finset.mem_insert_self 2 T)
    obtain ⟨a,ha⟩ := hx'.1.odd_of_ne_two hxt
    obtain ⟨b,hb⟩ := hy'.1.odd_of_ne_two hyt
    have hx₂ := hx'.1.two_le
    have hy₂ := hy'.1.two_le
    unfold idx at hxy
    omega
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have hg : p∈s := (Finset.mem_filter.mp hp).1
    have hm : p ≤ s.sup id := Finset.le_sup (f:=id) hg
    rw [Finset.mem_range]
    unfold idx
    omega
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hn₂ : p≠2 := fun h=>hp'.2 (h ▸ Finset.mem_insert_self 2 T)
    have hlt : 2<p := lt_of_le_of_ne hp'.1.two_le hn₂.symm
    exact norm_a_odd p z hp'.1 hlt hz
  · exact fun p _ => norm_nonneg (a p z)
  · intro n _ _
    unfold supFactor
    exact le_add_of_nonneg_right (by positivity)

private lemma a2_bound (z : ℂ) (hz : 0≤z.re) : ‖a 2 z‖ ≤ 3 := by
  have he : a 2 z = u 2 z * (2-u 2 z) := by unfold a; push_cast; norm_num; ring
  have hu := norm_u_le_one 2 le_rfl z hz
  rw [he,norm_mul]
  have hh : ‖(2:ℂ)-u 2 z‖ ≤ 3 := by
    have h := norm_sub_le (2:ℂ) (u 2 z)
    norm_num at h
    linarith
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hh

private lemma mask_bound (z : ℂ) (hz : 0≤z.re) (T : Finset ℕ) :
    ‖∏' p : ℕ, mask z T p‖ ≤ 12 := by
  rw [mask_split z hz T (insert 2 T) (Finset.subset_insert _ _),norm_mul]
  have ht : ‖∏ p ∈ insert 2 T, mask z T p‖ ≤ 3 := by
    have hT : ∏ p ∈ T, mask z T p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp [mask,hp]
    by_cases h2 : 2∈T
    · rw [Finset.insert_eq_of_mem h2,hT,norm_one]
      norm_num
    · rw [Finset.prod_insert h2,hT,mul_one,show mask z T 2=a 2 z by simp [mask,h2,Nat.prime_two]]
      exact a2_bound z hz
  exact (mul_le_mul ht (tail_bound z hz T) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

def flash (p : ℕ) (r : ℂ) : ℂ :=
  (1-(p:ℂ)^(-r))*(1-2/(p:ℂ)+(p:ℂ)^(-r))/(1-1/(p:ℂ))^2

private lemma flash_eq (p : ℕ) (hp : p.Prime) (r : ℂ) :
    flash p r = a p (r-1) := by
  have hp0 : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hr : (p:ℂ)^(-r) = u p (r-1)/(p:ℂ) := by
    rw [show -r = -(r-1)+(-1:ℂ) by ring,Complex.cpow_add _ _ hp0,Complex.cpow_neg_one,
      div_eq_mul_inv]
    rfl
  have hD : (1:ℂ)-1/(p:ℂ) = ((p:ℂ)-1)/(p:ℂ) := by field_simp [hp0]
  unfold flash a
  rw [hr,hD]
  field_simp [hp0,hp1]
  ring

theorem reflectedTail (q : ℕ) (hq : 0<q) (r : ℂ) (hr : 1≤r.re) :
    ‖∏' p:ℕ, if p.Prime ∧ ¬p∣q then flash p r else 1‖ ≤ 12 := by
  have he :
      (∏' p:ℕ, if p.Prime ∧ ¬p∣q then flash p r else 1) =
        ∏' p:ℕ, mask (r-1) q.primeFactors p := by
    apply tprod_congr
    intro p
    have hpEq : (p.Prime ∧ ¬p∣q) ↔ (p.Prime ∧ p∉q.primeFactors) := by
      constructor
      · rintro ⟨hp,hn⟩
        exact ⟨hp,fun hpf=>hn (Nat.mem_primeFactors.mp hpf).2.1⟩
      · rintro ⟨hp,hn⟩
        exact ⟨hp,fun hd=>hn (Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩)⟩
    by_cases hp : p.Prime ∧ ¬p∣q
    · rw [ite_eq_left hp,mask,ite_eq_left (hpEq.mp hp)]
      exact flash_eq p hp.1 r
    · rw [ite_eq_right hp,mask,ite_eq_right (mt hpEq.mpr hp)]
  rw [he]
  exact mask_bound _ (by simp [Complex.sub_re,hr]) _


end
end ReflectedEulerBound


open Set Filter MeasureTheory
namespace ReflectedZetaBound
noncomputable section

private def fracKernel (s : ℂ) (x : ℝ) : ℂ :=
  (((x - (⌊x⌋₊:ℝ):ℝ):ℂ) * (x:ℂ)^(-(s+1)))

private theorem fracKernel_norm (s : ℂ) {x : ℝ} (hx : 0<x) :
    ‖fracKernel s x‖ ≤ x^(-s.re-1) := by
  have hr : ‖(((x - (⌊x⌋₊:ℝ):ℝ):ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx.le))]
    linarith [Nat.lt_floor_add_one x]
  unfold fracKernel
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.neg_re,Complex.add_re,
    Complex.one_re, show -(s.re+1) = -s.re-1 by ring]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) hr

private theorem integral_fracKernel_norm (s : ℂ) (hs : 0<s.re) :
    ‖∫ x:ℝ in Ioi 1, fracKernel s x‖ ≤ s.re⁻¹ := by
  have he : -s.re-1 < -1 := by linarith
  have hib : IntegrableOn (fun x:ℝ => x^(-s.re-1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt he zero_lt_one
  have hi : IntegrableOn (fracKernel s) (Ioi 1) := by
    apply hib.mono' ?_ ?_
    · have hm : Measurable (fracKernel s) := by
        unfold fracKernel
        have hfloor : Measurable (fun x:ℝ => ((⌊x⌋₊:ℕ):ℝ)) :=
          (measurable_of_countable (fun n:ℕ => (n:ℝ))).comp measurable_id.nat_floor
        exact (Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)).mul
          (Complex.measurable_ofReal.pow_const _)
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fracKernel_norm s (zero_lt_one.trans hx)
  calc
    _ ≤ ∫ x:ℝ in Ioi 1, ‖fracKernel s x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x:ℝ in Ioi 1, x^(-s.re-1) := by
      apply integral_mono_ae hi.norm hib
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact fracKernel_norm s (zero_lt_one.trans hx)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow,show -s.re-1+1 = -s.re by ring]
      simp [one_div]

private theorem zeta_div_eq_frac (s : ℂ) (hs : 0<s.re) (hs1 : s ≠ 1) :
    riemannZeta s / s = (s-1)⁻¹ - ∫ x:ℝ in Ioi 1, fracKernel s x := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  rw [riemannZeta_eq_inv_sub_mul hs1,
    GoldbachDensityProgression.zeta_pole_removed_eq_floor_integral s hs]
  unfold fracKernel
  field_simp [hs0,sub_ne_zero.mpr hs1]

theorem zetaRight (s : ℂ) (hs : 1<s.re) :
    ‖riemannZeta s‖ ≤ 1+(s.re-1)⁻¹ := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  let f : ℝ → ℝ := fun x => (x+1)^(-s.re)
  have hterm (n : ℕ) : ‖1/(n+1:ℂ)^s‖ = f n := by
    have hp : 0 < (n:ℝ)+1 := by positivity
    rw [show (n+1:ℂ) = (((n:ℝ)+1:ℝ):ℂ) by norm_cast,norm_div,norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hp,one_div]
    exact (Real.rpow_neg hp.le _).symm
  have hmono : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by have := mem_Ici.mp hx; linarith)
      (by linarith) (by linarith)
  have hint : IntegrableOn f (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith : -s.re < -1) (by norm_num : -(1:ℝ)<0)
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ f t :=
    fun t ht => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have hsum : Summable (fun n : ℕ => ‖1/(n+1:ℂ)^s‖) := by
    simp_rw [hterm]
    exact hmono.summable_of_integrableOn_Ioi_zero hint hp
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  simp_rw [hterm]
  refine (hmono.tsum_le_integral hint hp).trans_eq ?_
  have hshift : (∫ x:ℝ in Ioi 0, f x) = ∫ x:ℝ in Ioi 1, x^(-s.re) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    let g : ℝ → ℝ := (Ioi (1:ℝ)).indicator fun x=>x^(-s.re)
    have he : (Ioi (0:ℝ)).indicator f = fun x => g (x+1) := by
      funext x
      have hiff : x+1 ∈ Ioi (1:ℝ) ↔ x ∈ Ioi (0:ℝ) := by
        simp only [Set.mem_Ioi]
        constructor <;> intro hh <;> linarith
      unfold g
      by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [Set.indicator,hiff,hx,f]
    rw [he,integral_add_right_eq_self g (1:ℝ)]
  rw [hshift,integral_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one,Real.one_rpow]
  have hf0 : f 0=1 := by simp [f]
  rw [hf0,show -s.re+1 = -(s.re-1) by ring,neg_div_neg_eq,one_div]

private theorem zetaFloorNorm (s : ℂ) (hs : 0<s.re) (hs1 : s≠1) :
    ‖riemannZeta s‖ ≤ ‖s‖ * (‖s-1‖⁻¹+s.re⁻¹) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hf : ‖riemannZeta s/s‖ ≤ ‖s-1‖⁻¹+s.re⁻¹ := by
    rw [zeta_div_eq_frac s hs hs1]
    apply (norm_sub_le _ _).trans
    rw [norm_inv]
    exact add_le_add le_rfl (integral_fracKernel_norm s hs)
  calc
    _ = ‖s‖ * ‖riemannZeta s/s‖ := by
      rw [← norm_mul]
      congr 1
      field_simp [hs0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (norm_nonneg _)

theorem pair (r : ℂ) (δ : ℝ) (hδ : 0<δ) (hδ8 : δ≤1/8) (hr : r.re=1+δ) :
    let y := |r.im|
    let d := Real.sqrt (δ^2+y^2)
    ‖riemannZeta (2-r)‖ ≤ (1+y)*(1/d+8/7) ∧
      ‖riemannZeta r‖ ≤ min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ))) := by
  let y := |r.im|
  let d := Real.sqrt (δ^2+y^2)
  have hre2 : (2-r).re=1-δ := by simp [Complex.sub_re,hr]; ring
  have him2 : |(2-r).im|=y := by simp [y,Complex.sub_im]
  have hr0 : 0<r.re := by rw [hr]; linarith
  have hr1 : 1<r.re := by rw [hr]; linarith
  have hrne : r≠1 := by intro h; rw [h,Complex.one_re] at hr1; exact (lt_irrefl _) hr1
  have hr20 : 0<(2-r).re := by rw [hre2]; linarith
  have hr2ne : 2-r≠1 := by
    intro h
    rw [h,Complex.one_re] at hre2
    linarith
  have hN : ‖r-1‖=d := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hreal : (r-1).re=δ := by simp [Complex.sub_re,hr]
    have himag : (r-1).im=r.im := by simp [Complex.sub_im]
    rw [hreal,himag]
    unfold d y
    rw [sq_abs]
  have hN2 : ‖(2-r)-1‖=d := by
    rw [show (2-r)-1=-(r-1) by ring,norm_neg,hN]
  have hN3 : ‖2-r‖ ≤ 1+y := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [him2,hre2,abs_of_pos (by linarith : 0<1-δ)]
    linarith
  have hN4 : ‖r‖ ≤ 1+δ+y := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos hr0,hr]
  have hdpos : 0<d := by
    unfold d
    exact Real.sqrt_pos_of_pos (by nlinarith [sq_pos_of_pos hδ, sq_nonneg y])
  have hrecip : (1-δ)⁻¹ ≤ (8:ℝ)/7 := by
    have h := inv_anti₀ (show (7:ℝ)/8>0 by norm_num) (show (7:ℝ)/8 ≤ 1-δ by linarith)
    exact h.trans_eq (by norm_num)
  refine ⟨?_,le_min ?_ ?_⟩
  · apply (zetaFloorNorm (2-r) hr20 hr2ne).trans
    rw [hN2,hre2,one_div]
    exact mul_le_mul hN3 (add_le_add le_rfl hrecip)
      (add_nonneg (inv_nonneg.mpr hdpos.le) (inv_nonneg.mpr (by linarith))) (by positivity)
  · have h := zetaRight r hr1
    have he : r.re-1=δ := by rw [hr]; ring
    rw [he] at h
    simpa only [one_div] using h
  · apply (zetaFloorNorm r hr0 hrne).trans
    rw [hN,hr,one_div,one_div]
    exact mul_le_mul_of_nonneg_right hN4 (by positivity)


end
end ReflectedZetaBound


open Finset
open scoped BigOperators
namespace ReflectedKernelProof
noncomputable section

def zetaPart (q : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ p ∈ q.primeFactors, (1-(p:ℂ)^(-s))

def tail (q : ℕ) (r : ℂ) : ℂ :=
  ∏' p:ℕ, if p.Prime ∧ ¬p∣q then ReflectedEulerBound.flash p r else 1

def divisorFactor (p : ℕ) (r : ℂ) : ℂ :=
  (1-(p:ℂ)^(-(2-r)))*(1-(p:ℂ)^(-r))/(1-1/(p:ℂ))^2

def divisorBudget (p : ℕ) (δ : ℝ) : ℝ :=
  (1+(p:ℝ)^(-1+δ))*(1+(p:ℝ)^(-1-δ))/(1-1/(p:ℝ))^2

private lemma divisorBudgetNonneg (p : ℕ) (δ : ℝ) : 0≤divisorBudget p δ := by
  unfold divisorBudget
  positivity

private lemma divisorFactorBound (p : ℕ) (hp : p.Prime) (r : ℂ) (δ : ℝ)
    (hr : r.re=1+δ) :
    ‖divisorFactor p r‖ ≤ divisorBudget p δ := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have ho : 0≤1-1/(p:ℝ) := by
    rw [one_div]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hden : ‖(1:ℂ)-1/(p:ℂ)‖=1-1/(p:ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho]
  have hl : ‖1-(p:ℂ)^(-(2-r))‖ ≤ 1+(p:ℝ)^(-1+δ) := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re,Complex.sub_re,
      show (2:ℂ).re=(2:ℝ) by norm_num,hr,show -(2-(1+δ)) = -1+δ by ring]
  have hh : ‖1-(p:ℂ)^(-r)‖ ≤ 1+(p:ℝ)^(-1-δ) := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re,hr,
      show -(1+δ) = -1-δ by ring]
  rw [divisorFactor,divisorBudget,norm_div,norm_mul,norm_pow,hden]
  exact div_le_div_of_nonneg_right (mul_le_mul hl hh (norm_nonneg _) (by positivity)) (sq_nonneg _)

private lemma factoring (q : ℕ) (r : ℂ) :
    zetaPart q (2-r)*zetaPart q r*tail q r/(∏ p ∈ q.primeFactors,(1-1/(p:ℂ)))^2 =
      (riemannZeta (2-r)*riemannZeta r) *
        (∏ p ∈ q.primeFactors, divisorFactor p r) * tail q r := by
  unfold zetaPart divisorFactor
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow]
  ring

theorem bound (q : ℕ) (hq : 0<q) (r : ℂ) (δ : ℝ) (hδ : 0<δ) (hδ8 : δ≤1/8)
    (hr : r.re=1+δ) :
    let y := |r.im|
    let d := Real.sqrt (δ^2+y^2)
    ‖zetaPart q (2-r)*zetaPart q r*tail q r/(∏ p ∈ q.primeFactors,(1-1/(p:ℂ)))^2‖ ≤
      (20*∏ p ∈ q.primeFactors, divisorBudget p δ)*(1+y)*(1/d+8/7) *
        min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ))) := by
  let y := |r.im|
  let d := Real.sqrt (δ^2+y^2)
  let L := (1+y)*(1/d+8/7)
  let R := min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ)))
  let P := ∏ p ∈ q.primeFactors, divisorBudget p δ
  have hLR : ‖riemannZeta (2-r)‖ ≤ L ∧ ‖riemannZeta r‖ ≤ R := ReflectedZetaBound.pair r δ hδ hδ8 hr
  have hL : 0≤L := (norm_nonneg _).trans hLR.1
  have hR : 0≤R := (norm_nonneg _).trans hLR.2
  have hP : 0≤P := Finset.prod_nonneg (fun p _=>divisorBudgetNonneg p δ)
  have hdiv : ‖∏ p ∈ q.primeFactors, divisorFactor p r‖ ≤ P := by
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) ?_
    intro p hp
    exact divisorFactorBound p (Nat.prime_of_mem_primeFactors hp) r δ hr
  have htail : ‖tail q r‖ ≤ 12 := ReflectedEulerBound.reflectedTail q hq r (by rw [hr]; linarith)
  rw [factoring,norm_mul,norm_mul,norm_mul]
  have h1 := mul_le_mul hLR.1 hLR.2 (norm_nonneg _) hL
  have h2 := mul_le_mul h1 hdiv (norm_nonneg _) (mul_nonneg hL hR)
  have h3 := mul_le_mul h2 htail (norm_nonneg _) (mul_nonneg (mul_nonneg hL hR) hP)
  refine h3.trans ?_
  calc
    _ ≤ L*R*P*20 := mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg (mul_nonneg hL hR) hP)
    _ = _ := by unfold L R; ring

end
end ReflectedKernelProof


theorem Conjectures.Goldbach.AlpogeRouteRatiosExplicitReflectedKernel : (by
  classical
  exact
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let K := fun (q : ℕ) (s t : ℂ) =>
      ζq q (2-s-t) * ζq q (s+t) * Aq q (1-t) (1-s) s t /
        (∏ p ∈ q.primeFactors, (1-1/(p : ℂ)))^2
    let B := fun (q : ℕ) (δ : ℝ) => 20 * ∏ p ∈ q.primeFactors,
      (1+(p : ℝ)^(-1+δ))*(1+(p : ℝ)^(-1-δ))/(1-1/(p : ℝ))^2
    ∀ (q : ℕ), 0 < q → ∀ (s t : ℂ) (δ : ℝ), 0 < δ → δ ≤ 1/8 → (s+t).re = 1+δ →
      let y := |(s+t).im|
      let d := Real.sqrt (δ^2+y^2)
      ‖K q s t‖ ≤ B q δ * (1+y) * (1/d+8/7) *
        min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ)))) := by
  dsimp only
  intro q hq s t δ hδ hδ8 hst
  let r := s+t
  have hR : (2:ℂ)-s-t = 2-r := by unfold r; ring
  have htail :
      (∏' p:ℕ, if p.Prime ∧ ¬p∣q then
        ((1-(p:ℂ)^(-s-t))*(1-(p:ℂ)^(-(1-t)-t)-(p:ℂ)^(-(1-s)-s)+(p:ℂ)^(-s-t))) /
          ((1-(p:ℂ)^(-(1-t)-t))*(1-(p:ℂ)^(-(1-s)-s))) else 1) =
      ReflectedKernelProof.tail q r := by
    unfold ReflectedKernelProof.tail
    apply tprod_congr
    intro p
    by_cases hp : p.Prime ∧ ¬p∣q
    · rw [ite_eq_left hp,ite_eq_left hp]
      unfold ReflectedEulerBound.flash
      rw [show -s-t = -r by unfold r; ring,show -(1-t)-t = (-1:ℂ) by ring,
        show -(1-s)-s = (-1:ℂ) by ring,Complex.cpow_neg_one,one_div]
      ring
    · rw [ite_eq_right hp,ite_eq_right hp]
  rw [hR,htail]
  exact ReflectedKernelProof.bound q hq r δ hδ hδ8 hst
