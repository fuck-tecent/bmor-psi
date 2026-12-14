import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.OuterFinish
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section PartOuterGrid

open Finset

namespace TripleSwitch

noncomputable section

def angleTick (n i : ℕ) : ℝ := 2/7+(i:ℝ)/(21*n)

def shapeTick (m j : ℕ) : ℝ := (j:ℝ)/m

theorem angleTick_mono (n : ℕ) : Monotone (angleTick n) := by
  intro i j h
  unfold angleTick
  gcongr

theorem shapeTick_mono (n : ℕ) : Monotone (shapeTick n) := by
  intro i j h
  unfold shapeTick
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)

theorem angleTick_zero (n : ℕ) : angleTick n 0 = 2/7 := by simp [angleTick]

theorem shapeTick_zero (m : ℕ) : shapeTick m 0 = 0 := by simp [shapeTick]

theorem angleTick_last {n : ℕ} (hn : 0 < n) : angleTick n n = 1/3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold angleTick
  field_simp
  ring

theorem shapeTick_last {m : ℕ} (hm : 0 < m) : shapeTick m m = 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  exact div_self hm'.ne'

theorem angleTick_width (n i : ℕ) : angleTick n (i+1)-angleTick n i = 1/(21*n) := by
  unfold angleTick
  push_cast
  rw [add_div]
  ring

theorem shapeTick_width (m j : ℕ) : shapeTick m (j+1)-shapeTick m j = 1/m := by
  unfold shapeTick
  push_cast
  rw [add_div]
  ring

def gridCell {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i : Fin n) (j : Fin m) : AngleCell where
  aLo := angleTick n i
  aHi := angleTick n (i+1)
  vLo := shapeTick m j
  vHi := shapeTick m (j+1)
  lower_a := angleTick_zero n ▸ angleTick_mono _ (Nat.zero_le i)
  ordered_a := angleTick_mono _ (Nat.le_succ i)
  upper_a := (angleTick_mono _ (Nat.succ_le_of_lt i.isLt)).trans_eq (angleTick_last hn)
  lower_v := shapeTick_zero m ▸ shapeTick_mono _ (Nat.zero_le j)
  ordered_v := shapeTick_mono _ (Nat.le_succ j)
  upper_v := (shapeTick_mono _ (Nat.succ_le_of_lt j.isLt)).trans_eq (shapeTick_last hm)

private theorem cover_ticks {f : ℕ → ℝ} {x : ℝ} {n : ℕ}
    (hn : 0 < n) (h₀ : f 0 ≤ x) (h₁ : x ≤ f n) : ∃ i : Fin n, x ∈ Set.Icc (f i) (f (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : x ≤ f n
    · by_cases hn' : n = 0
      · subst n
        exact ⟨0, h₀,h₁⟩
      · obtain ⟨i,hi⟩ := ih (Nat.pos_of_ne_zero hn') h
        exact ⟨⟨i,i.isLt.trans n.lt_succ_self⟩,hi⟩
    · exact ⟨⟨n,n.lt_succ_self⟩,le_of_not_ge h,h₁⟩

def angleGrid {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : AngleCover where
  n := n*m
  cell i := gridCell hn hm (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  covers a v ha ha' hv hv' := by
    obtain ⟨i,hi⟩ := cover_ticks hn
      ((angleTick_zero n).trans_le ha) (ha'.trans_eq (angleTick_last hn).symm)
    obtain ⟨j,hj⟩ := cover_ticks hm
      ((shapeTick_zero m).trans_le hv) (hv'.trans_eq (shapeTick_last hm).symm)
    exact ⟨finProdFinEquiv (i,j),by simpa only [Equiv.symm_apply_apply] using
      (show (gridCell hn hm i j).Contains a v from ⟨hi,hj⟩)⟩

theorem angleGrid_mass {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∑ k : Fin (angleGrid hn hm).n, ((angleGrid hn hm).cell k).mass) =
      ∑ i : Fin n, ∑ j : Fin m, (gridCell hn hm i j).mass := by
  change (∑ k : Fin (n*m), (gridCell hn hm (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2).mass) = _
  let f := fun ij : Fin n × Fin m => (gridCell hn hm ij.1 ij.2).mass
  calc
    _ = ∑ ij, f ij := Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
    _ = _ := Fintype.sum_prod_type f

end
end TripleSwitch

end PartOuterGrid

section PartOuterVolume

open Set Real MeasureTheory intervalIntegral

namespace TripleSwitch

noncomputable section

def angleDensity (a v : ℝ) : ℝ := span a / (a*angleB a v*angleC a v)

def anglePrimitive (a : ℝ) : ℝ := log ((1-2*a)/a)/(a*(1-a))

def angularVolume : ℝ := ∫ a in (2:ℝ)/7..(1:ℝ)/3, ∫ v in (0:ℝ)..1, angleDensity a v

theorem span_nonneg_of_le {a : ℝ} (ha : a ≤ 1/3) : 0 ≤ span a := by unfold span; linarith

theorem angleB_bounds {a v : ℝ} (ha : a ∈ Icc ((2:ℝ)/7) (1/3)) (hv : v ∈ Icc (0:ℝ) 1) :
    a ≤ angleB a v ∧ angleB a v ≤ (1-a)/2 := by
  have hs := span_nonneg_of_le ha.2
  have h := mul_le_of_le_one_left hs hv.2
  have h₁ := mul_nonneg hv.1 hs
  unfold angleB span at *
  exact ⟨by linarith only [h₁],by linarith only [h]⟩

theorem angleC_bounds {a v : ℝ} (ha : a ∈ Icc ((2:ℝ)/7) (1/3)) (hv : v ∈ Icc (0:ℝ) 1) :
    (1-a)/2 ≤ angleC a v ∧ angleC a v ≤ 1-2*a := by
  obtain ⟨hb,hb'⟩ := angleB_bounds ha hv
  unfold angleC
  exact ⟨by linarith only [hb'],by linarith only [hb]⟩

theorem angleDensity_continuous_v {a : ℝ} (ha : a ∈ Icc ((2:ℝ)/7) (1/3)) :
    ContinuousOn (angleDensity a) (Icc 0 1) := by
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 2/7).trans_le ha.1
  have hcont : Continuous (fun v => a*angleB a v*angleC a v) := by
    unfold angleC angleB span
    fun_prop
  unfold angleDensity
  refine continuousOn_const.div hcont.continuousOn ?_
  · intro v hv
    have hb := ha₀.trans_le (angleB_bounds ha hv).1
    have hc := (show (0:ℝ) < (1-a)/2 by linarith [ha.2]).trans_le (angleC_bounds ha hv).1
    exact (mul_pos (mul_pos ha₀ hb) hc).ne'

theorem angleDensity_integral {a : ℝ} (ha : a ∈ Icc ((2:ℝ)/7) (1/3)) :
    (∫ v in (0:ℝ)..1, angleDensity a v) = anglePrimitive a := by
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 2/7).trans_le ha.1
  have ha₁ : 0 < 1-a := by linarith [ha.2]
  let F := fun v => (log (angleB a v)-log (angleC a v))/(a*(1-a))
  have hder (v : ℝ) (hv : v ∈ uIcc (0:ℝ) 1) : HasDerivAt F (angleDensity a v) v := by
    rw [uIcc_of_le zero_le_one] at hv
    have hb := ha₀.trans_le (angleB_bounds ha hv).1
    have hc := (show (0:ℝ) < (1-a)/2 by linarith [ha.2]).trans_le (angleC_bounds ha hv).1
    have hB : HasDerivAt (angleB a) (span a) v := by
      convert (hasDerivAt_const v a).add ((hasDerivAt_id v).mul_const (span a)) using 1
      · ext x; rfl
      · simp
    have hC : HasDerivAt (angleC a) (-span a) v := by
      convert (hasDerivAt_const v (1-a)).sub hB using 1
      all_goals first | rfl | simp
    convert ((hB.log hb.ne').sub (hC.log hc.ne')).div_const (a*(1-a)) using 1
    unfold angleDensity
    have hBC : angleB a v + angleC a v = 1-a := by unfold angleC; ring
    field_simp
    linear_combination -span a * hBC
  rw [integral_eq_sub_of_hasDerivAt hder
    ((angleDensity_continuous_v ha).intervalIntegrable_of_Icc zero_le_one)]
  have hBC : angleB a 1 = angleC a 1 := by unfold angleC angleB span; ring
  have h1 : 0 < 1-2*a := by linarith [ha.2]
  unfold F anglePrimitive
  rw [hBC,sub_self,zero_div,zero_sub]
  simp only [angleC, angleB, zero_mul, add_zero]
  rw [show 1-a-a = 1-2*a by ring, log_div h1.ne' ha₀.ne']
  ring

theorem anglePrimitive_continuous :
    ContinuousOn anglePrimitive (Icc ((2:ℝ)/7) (1/3)) := by
  have ha : ∀ a ∈ Icc ((2:ℝ)/7) (1/3), 0 < a :=
    fun _ h => (by norm_num : (0:ℝ) < 2/7).trans_le h.1
  have hcont : Continuous (fun a : ℝ => 1-2*a) := by fun_prop
  have hdenom : Continuous (fun a : ℝ => a*(1-a)) := by fun_prop
  have hnum : ContinuousOn (fun a : ℝ => (1-2*a)/a) (Icc ((2:ℝ)/7) (1/3)) :=
    hcont.continuousOn.div continuous_id.continuousOn (fun a h => (ha a h).ne')
  have hlog := hnum.log (fun a h => (div_pos (show 0 < 1-2*a by linarith [h.2]) (ha a h)).ne')
  unfold anglePrimitive
  refine hlog.div hdenom.continuousOn ?_
  · intro a h
    exact (mul_pos (ha a h) (show 0 < 1-a by linarith [h.2])).ne'

theorem angularVolume_single :
    angularVolume = ∫ t in (2:ℝ)..5/2, log (t-1)/t := by
  let g := fun a : ℝ => a⁻¹-1
  let f := fun t : ℝ => log (t-1)/t
  have hab : (2:ℝ)/7 ≤ 1/3 := by norm_num
  have ha : ∀ a ∈ Icc ((2:ℝ)/7) (1/3), 0 < a :=
    fun _ h => (by norm_num : (0:ℝ) < 2/7).trans_le h.1
  have hg : ∀ a ∈ uIcc ((2:ℝ)/7) (1/3), HasDerivAt g (-(a^2)⁻¹) a := by
    intro a h
    rw [uIcc_of_le hab] at h
    exact (hasDerivAt_inv (ha a h).ne').sub_const 1
  have hg' : ContinuousOn (fun a : ℝ => -(a^2)⁻¹) (uIcc ((2:ℝ)/7) (1/3)) := by
    rw [uIcc_of_le hab]
    exact ((continuous_id.pow 2).continuousOn.inv₀ (fun a h => pow_ne_zero _ (ha a h).ne')).neg
  have img : g '' uIcc ((2:ℝ)/7) (1/3) ⊆ Icc (2:ℝ) (5/2) := by
    rw [uIcc_of_le hab]
    rintro _ ⟨a,ha',rfl⟩
    have hl := inv_anti₀ (ha a ha') ha'.2
    have hu := inv_anti₀ (show (0:ℝ) < 2/7 by norm_num) ha'.1
    unfold g
    norm_num at hl hu
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  have hf : ContinuousOn f (Icc (2:ℝ) (5/2)) := by
    unfold f
    refine ContinuousOn.div (ContinuousOn.log (by fun_prop) ?_) continuous_id.continuousOn ?_
    · intro t ht; have := ht.1; linarith
    · intro t ht; have := ht.1; linarith
  have hsub := integral_comp_mul_deriv' hg hg' (hf.mono img)
  have hEq (a : ℝ) (h : a ∈ uIcc ((2:ℝ)/7) (1/3)) :
      (f ∘ g) a * (-(a^2)⁻¹) = -anglePrimitive a := by
    rw [uIcc_of_le hab] at h
    have ha₀ := ha a h
    have ha₁ : 0 < 1-a := by linarith [h.2]
    have hg₀ : 0 < g a := by
      have hle := inv_anti₀ ha₀ h.2
      unfold g
      norm_num at hle
      linarith
    have hlog : g a - 1 = (1-2*a)/a := by unfold g; field_simp; ring
    unfold anglePrimitive
    change log (g a-1)/(g a)*(-(a^2)⁻¹) = _
    rw [hlog, show g a = (1-a)/a by unfold g; field_simp]
    field_simp
  have h₀ : g ((2:ℝ)/7) = 5/2 := by unfold g; norm_num
  have h₁ : g ((1:ℝ)/3) = 2 := by unfold g; norm_num
  rw [integral_congr hEq,h₀,h₁,intervalIntegral.integral_neg,
    integral_symm (a := (2:ℝ)) (b := 5/2)] at hsub
  unfold angularVolume
  rw [integral_congr (fun a ha' => angleDensity_integral (uIcc_of_le hab ▸ ha'))]
  exact neg_inj.mp hsub

end
end TripleSwitch

end PartOuterVolume

section PartOuterGridApprox

namespace TripleSwitch

noncomputable section

def AngleCell.densityUpper (cell : AngleCell) : ℝ :=
  span cell.aLo/(cell.aLo*cell.bLo*cell.cLo)

theorem AngleCell.mass_eq_densityUpper (cell : AngleCell) :
    cell.mass = (cell.aHi-cell.aLo)*(cell.vHi-cell.vLo)*cell.densityUpper := by
  unfold AngleCell.mass AngleCell.densityUpper
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem angleB_close {a A v V d : ℝ} (ha : a ∈ Set.Icc ((2:ℝ)/7) (1/3))
    (hV : V ∈ Set.Icc (0:ℝ) 1) (h₁ : |a-A| ≤ d) (h₂ : |v-V| ≤ d) :
    |angleB a v-angleB A V| ≤ 2*d := by
  have hspan := span_nonneg_of_le ha.2
  have hspan' : span a ≤ 1 := by unfold span; linarith [ha.1]
  have hv : |angleB a v-angleB a V| ≤ d := by
    rw [show angleB a v-angleB a V = (v-V)*span a by unfold angleB; ring,abs_mul,
      abs_of_nonneg hspan]
    exact (mul_le_of_le_one_right (abs_nonneg _) hspan').trans h₂
  have ha' := angleB_lipschitz hV.1 hV.2 h₁
  calc
    _ = |(angleB a v-angleB a V)+(angleB a V-angleB A V)| := by congr 1; ring
    _ ≤ |angleB a v-angleB a V|+|angleB a V-angleB A V| := abs_add_le _ _
    _ ≤ 2*d := by linarith only [hv,ha']

theorem AngleCell.densityUpper_near {cell : AngleCell} {d a v : ℝ} (h : cell.Contains a v)
    (hd₀ : 0 ≤ d) (haWidth : cell.aHi-cell.aLo ≤ d) (hvWidth : cell.vHi-cell.vLo ≤ d) :
    cell.densityUpper ≤ angleDensity a v+25000*d := by
  obtain ⟨⟨ha₀,ha₁⟩,⟨hv₀,hv₁⟩⟩ := h
  have ha : a ∈ Set.Icc ((2:ℝ)/7) (1/3) := ⟨cell.lower_a.trans ha₀,ha₁.trans cell.upper_a⟩
  have hv : v ∈ Set.Icc (0:ℝ) 1 := ⟨cell.lower_v.trans hv₀,hv₁.trans cell.upper_v⟩
  have haLo : cell.aLo ∈ Set.Icc ((2:ℝ)/7) (1/3) :=
    ⟨cell.lower_a,cell.ordered_a.trans cell.upper_a⟩
  have haHi : cell.aHi ∈ Set.Icc ((2:ℝ)/7) (1/3) :=
    ⟨cell.lower_a.trans cell.ordered_a,cell.upper_a⟩
  have hvLo : cell.vLo ∈ Set.Icc (0:ℝ) 1 := ⟨cell.lower_v,cell.ordered_v.trans cell.upper_v⟩
  have hvHi : cell.vHi ∈ Set.Icc (0:ℝ) 1 := ⟨cell.lower_v.trans cell.ordered_v,cell.upper_v⟩
  have hA₀ : |a-cell.aLo| ≤ d := abs_le.mpr (by constructor <;> linarith only [ha₀,ha₁,haWidth,hd₀])
  have hA₁ : |a-cell.aHi| ≤ d := abs_le.mpr (by constructor <;> linarith only [ha₀,ha₁,haWidth,hd₀])
  have hV₀ : |v-cell.vLo| ≤ d := abs_le.mpr (by constructor <;> linarith only [hv₀,hv₁,hvWidth,hd₀])
  have hV₁ : |v-cell.vHi| ≤ d := abs_le.mpr (by constructor <;> linarith only [hv₀,hv₁,hvWidth,hd₀])
  have hB₀ := abs_le.mp (angleB_close ha hvLo hA₀ hV₀)
  have hB₁ := abs_le.mp (angleB_close ha hvLo hA₁ hV₀)
  have hB₂ := abs_le.mp (angleB_close ha hvHi hA₁ hV₁)
  have hbGap : angleB a v-cell.bLo ≤ 2*d := by
    have hh : angleB a v-2*d ≤ cell.bLo := le_min
      (by linarith only [hB₀.2]) (by linarith only [hB₁.2])
    linarith only [hh]
  have hcGap : angleC a v-cell.cLo ≤ 3*d := by
    unfold AngleCell.cLo angleC
    linarith only [ha₀,haWidth,hB₂.1]
  have hm : cell.Contains a v := ⟨⟨ha₀,ha₁⟩,⟨hv₀,hv₁⟩⟩
  have hbOrd := (cell.b_bounds hm).1
  have hcOrd := (cell.c_bounds hm).1
  have haLo' : (1:ℝ)/4 ≤ cell.aLo := by linarith [cell.lower_a]
  have hbLo' : (1:ℝ)/4 ≤ cell.bLo := by
    apply le_min
    · exact haLo'.trans (angleB_bounds haLo hvLo).1
    · exact (haLo'.trans cell.ordered_a).trans (angleB_bounds haHi hvLo).1
  have hcLo' : (1:ℝ)/4 ≤ cell.cLo := by linarith [cell.cLo_ge]
  have ha' : (1:ℝ)/4 ≤ a := haLo'.trans ha₀
  have hb' : (1:ℝ)/4 ≤ angleB a v := hbLo'.trans hbOrd
  have hc' : (1:ℝ)/4 ≤ angleC a v := hcLo'.trans hcOrd
  have haU : a ≤ 1 := by linarith [ha.2]
  have hbU : angleB a v ≤ 1 := by linarith [(angleB_bounds ha hv).2,ha.1]
  have hcU : angleC a v ≤ 1 := by linarith [(angleC_bounds ha hv).2,ha.1]
  have haLoU := ha₀.trans haU
  have hbLoU := hbOrd.trans hbU
  let P := cell.aLo*cell.bLo*cell.cLo
  let Q := a*angleB a v*angleC a v
  have hmin {x y z : ℝ} (hx : 1/4 ≤ x) (hy : 1/4 ≤ y) (hz : 1/4 ≤ z) : 1/64 ≤ x*y*z := by
    have hxy := mul_le_mul hx hy (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 0 ≤ x)
    have hxyz := mul_le_mul hxy hz (by norm_num : (0:ℝ) ≤ 1/4)
      (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ y))
    norm_num at hxyz ⊢
    exact hxyz
  have hP := hmin haLo' hbLo' hcLo'
  have hQ := hmin ha' hb' hc'
  have hP₀ : 0 < P := (by norm_num : (0:ℝ) < 1/64).trans_le hP
  have hQ₀ : 0 < Q := (by norm_num : (0:ℝ) < 1/64).trans_le hQ
  have hD₁ := mul_le_mul
    (mul_le_mul (show a-cell.aLo ≤ d by linarith only [ha₁,haWidth]) hbU
      (by linarith : 0 ≤ angleB a v) hd₀)
    hcU (by linarith : 0 ≤ angleC a v) (by simpa only [mul_one] using hd₀)
  have hD₂ := mul_le_mul
    (mul_le_mul haLoU hbGap (sub_nonneg.mpr hbOrd) (by norm_num : (0:ℝ) ≤ 1))
    hcU (by linarith : 0 ≤ angleC a v) (by positivity : 0 ≤ (1:ℝ)*(2*d))
  have hD₃ := mul_le_mul
    (mul_le_mul haLoU hbLoU (by linarith : 0 ≤ cell.bLo) (by norm_num : (0:ℝ) ≤ 1))
    hcGap (sub_nonneg.mpr hcOrd) (by norm_num : (0:ℝ) ≤ 1*1)
  have hGap : Q-P ≤ 6*d := by
    unfold Q P
    linear_combination hD₁+hD₂+hD₃
  have hN : span cell.aLo-span a ≤ 2*d := by
    unfold span
    linarith only [ha₁,haWidth,hd₀]
  have hS₀ := span_nonneg_of_le ha.2
  have hS : span a ≤ 1 := by unfold span; linarith [ha.1]
  have h₁ : (span cell.aLo-span a)/P ≤ 128*d := by
    apply (div_le_iff₀ hP₀).mpr
    have h := mul_le_mul_of_nonneg_left (show 1/64 ≤ P from hP)
      (by positivity : 0 ≤ 128*d)
    nlinarith only [h,hN]
  have h₂ : span a*(Q-P)/(P*Q) ≤ 24576*d := by
    apply (div_le_iff₀ (mul_pos hP₀ hQ₀)).mpr
    have hmin' : (1:ℝ)/4096 ≤ P*Q := by
      have h := mul_le_mul (show 1/64 ≤ P from hP) (show 1/64 ≤ Q from hQ)
        (by norm_num : (0:ℝ) ≤ 1/64) hP₀.le
      norm_num at h ⊢
      exact h
    have h := mul_le_mul_of_nonneg_left hmin' (by positivity : 0 ≤ 24576*d)
    have h' := mul_le_mul_of_nonneg_left hGap hS₀
    have h'' := mul_le_mul_of_nonneg_right hS (show 0 ≤ 6*d by positivity)
    nlinarith only [h,h',h'']
  have he : span cell.aLo/P-span a/Q = (span cell.aLo-span a)/P+span a*(Q-P)/(P*Q) := by
    field_simp
    ring
  change span cell.aLo/P ≤ span a/Q+25000*d
  linarith only [he,h₁,h₂,hd₀]

end
end TripleSwitch

end PartOuterGridApprox

section PartOuterGridIntegral

open Finset Set Real MeasureTheory intervalIntegral

namespace TripleSwitch

noncomputable section

private theorem integrate_partition {f : ℝ → ℝ} {b : ℕ → ℝ} {n : ℕ} (hb : Monotone b)
    (hf : ContinuousOn f (Icc (b 0) (b n))) :
    (∑ i : Fin n, ∫ x in b i..b (i+1), f x) = ∫ x in b 0..b n, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in b i..b (i+1), f x)]
  refine sum_integral_adjacent_intervals fun k hk => ?_
  exact (hf.mono (Icc_subset_Icc (hb (Nat.zero_le _)) (hb (Nat.succ_le_of_lt hk)))).intervalIntegrable_of_Icc
    (hb (Nat.le_succ k))

private theorem shape_cell_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i : Fin n)
    {a d : ℝ} (hd₀ : 0 ≤ d) (ha : a ∈ Icc (angleTick n i) (angleTick n (i+1)))
    (hdA : 1/(21*(n:ℝ)) ≤ d) (hdV : 1/(m:ℝ) ≤ d) :
    (∑ j : Fin m, (1/(m:ℝ))*(gridCell hn hm i j).densityUpper) ≤ anglePrimitive a+25000*d := by
  have ha' : a ∈ Icc ((2:ℝ)/7) (1/3) := by
    have haL := (angleTick_mono n (Nat.zero_le (i:ℕ))).trans ha.1
    have haU := ha.2.trans (angleTick_mono n (Nat.succ_le_of_lt i.isLt))
    rw [angleTick_zero n] at haL
    rw [angleTick_last hn] at haU
    exact ⟨haL,haU⟩
  have hcont := angleDensity_continuous_v ha'
  let e := 25000*d
  have one_bound (j : Fin m) :
      (1/(m:ℝ))*(gridCell hn hm i j).densityUpper ≤
        (∫ v in shapeTick m j..shapeTick m (j+1), angleDensity a v)+(1/(m:ℝ))*e := by
    let c := gridCell hn hm i j
    have hRange : Icc c.vLo c.vHi ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc c.lower_v c.upper_v
    have hI : IntervalIntegrable (angleDensity a) volume c.vLo c.vHi :=
      (hcont.mono hRange).intervalIntegrable_of_Icc c.ordered_v
    have hU : ∀ v ∈ Icc c.vLo c.vHi, c.densityUpper ≤ angleDensity a v+e := by
      intro v hv
      have hA : c.aHi-c.aLo ≤ d := (angleTick_width n i).trans_le hdA
      have hV : c.vHi-c.vLo ≤ d := (shapeTick_width m j).trans_le hdV
      exact AngleCell.densityUpper_near ⟨ha,hv⟩ hd₀ hA hV
    have h := integral_mono_on c.ordered_v intervalIntegrable_const
      (hI.add intervalIntegrable_const) hU
    rw [intervalIntegral.integral_const,integral_add hI intervalIntegrable_const,
      intervalIntegral.integral_const] at h
    change (c.vHi-c.vLo)*c.densityUpper ≤ (∫ v in c.vLo..c.vHi, angleDensity a v)+(c.vHi-c.vLo)*e at h
    have hwidth : c.vHi-c.vLo = 1/(m:ℝ) := shapeTick_width m j
    rwa [hwidth] at h
  have hpartition : (∑ j : Fin m, ∫ v in shapeTick m j..shapeTick m (j+1), angleDensity a v) =
      ∫ v in (0:ℝ)..1, angleDensity a v := by
    have h := integrate_partition (b := shapeTick m) (n := m) (shapeTick_mono m)
      (show ContinuousOn (angleDensity a) (Icc (shapeTick m 0) (shapeTick m m)) by
        rw [shapeTick_zero,shapeTick_last hm]
        exact hcont)
    rwa [shapeTick_zero,shapeTick_last hm] at h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc
    _ ≤ ∑ j : Fin m,
        ((∫ v in shapeTick m j..shapeTick m (j+1), angleDensity a v)+(1/(m:ℝ))*e) := by
      exact sum_le_sum fun j _ => one_bound j
    _ = _ := by
      rw [sum_add_distrib,hpartition,angleDensity_integral ha',sum_const,card_univ,Fintype.card_fin]
      rw [nsmul_eq_mul]
      field_simp
      rfl

theorem angleGrid_volume {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {d : ℝ} (hd₀ : 0 ≤ d)
    (hdA : 1/(21*(n:ℝ)) ≤ d) (hdV : 1/(m:ℝ) ≤ d) :
    (∑ k : Fin (angleGrid hn hm).n, ((angleGrid hn hm).cell k).mass) ≤ angularVolume+25000*d/21 := by
  let E := 25000*d
  have hcont : ContinuousOn (fun a => anglePrimitive a+E) (Icc ((2:ℝ)/7) (1/3)) :=
    anglePrimitive_continuous.add continuousOn_const
  have one_bound (i : Fin n) : (∑ j : Fin m, (gridCell hn hm i j).mass) ≤
      ∫ a in angleTick n i..angleTick n (i+1), anglePrimitive a+E := by
    let V := ∑ j : Fin m, (1/(m:ℝ))*(gridCell hn hm i j).densityUpper
    have hInt : IntervalIntegrable (fun a => anglePrimitive a+E) volume
        (angleTick n i) (angleTick n (i+1)) := by
      have he : Icc (angleTick n i) (angleTick n (i+1)) ⊆ Icc ((2:ℝ)/7) (1/3) := by
        rw [← angleTick_zero n,← angleTick_last hn]
        exact Icc_subset_Icc (angleTick_mono n (Nat.zero_le _))
          (angleTick_mono n (Nat.succ_le_of_lt i.isLt))
      exact (hcont.mono he).intervalIntegrable_of_Icc (angleTick_mono n (Nat.le_succ _))
    have h := integral_mono_on (angleTick_mono n (Nat.le_succ (i:ℕ)))
      (intervalIntegrable_const (c := V)) hInt
      (fun a ha => shape_cell_bound hn hm i hd₀ ha hdA hdV)
    rw [intervalIntegral.integral_const] at h
    change (angleTick n (i+1)-angleTick n i)*V ≤ _ at h
    rw [angleTick_width] at h
    refine le_trans ?_ h
    unfold V
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [(gridCell hn hm i j).mass_eq_densityUpper]
    rw [show (gridCell hn hm i j).aHi-(gridCell hn hm i j).aLo = 1/(21*(n:ℝ)) from angleTick_width n i,
      show (gridCell hn hm i j).vHi-(gridCell hn hm i j).vLo = 1/(m:ℝ) from shapeTick_width m j]
    rw [mul_assoc]
  have hpartition :
      (∑ i : Fin n, ∫ a in angleTick n i..angleTick n (i+1), anglePrimitive a+E) =
        ∫ a in (2:ℝ)/7..(1:ℝ)/3, anglePrimitive a+E := by
    have h := integrate_partition (b := angleTick n) (n := n) (angleTick_mono n)
      (show ContinuousOn (fun a => anglePrimitive a+E) (Icc (angleTick n 0) (angleTick n n)) by
        rw [angleTick_zero,angleTick_last hn]
        exact hcont)
    rwa [angleTick_zero,angleTick_last hn] at h
  rw [angleGrid_mass]
  calc
    _ ≤ ∑ i : Fin n, ∫ a in angleTick n i..angleTick n (i+1), anglePrimitive a+E :=
      sum_le_sum fun i _ => one_bound i
    _ = _ := hpartition
    _ = _ := by
      rw [integral_add (anglePrimitive_continuous.intervalIntegrable_of_Icc (by norm_num))
        intervalIntegrable_const,intervalIntegral.integral_const]
      have he : (∫ a in (2:ℝ)/7..(1:ℝ)/3, anglePrimitive a) = angularVolume := by
        unfold angularVolume
        refine integral_congr (fun a ha => (angleDensity_integral ?_).symm)
        rwa [Set.uIcc_of_le (show (2:ℝ)/7 ≤ 1/3 by norm_num)] at ha
      rw [he]
      change angularVolume+((1:ℝ)/3-2/7)*E = _
      unfold E
      ring

theorem globalMassUpper_of_volume {M : ℝ} (hM : angularVolume ≤ M) : GlobalMassUpper M := by
  intro η hη
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1:ℝ) (25000/η))
  have hn₀ : 0 < n := by
    have h : (0:ℝ) < n := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hn)
    exact_mod_cast h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
  have hdA : 1/(21*(n:ℝ)) ≤ 1/(n:ℝ) := by
    exact one_div_le_one_div_of_le hn' (by linarith only [hn'])
  refine ⟨angleGrid hn₀ hn₀,(angleGrid_volume hn₀ hn₀ (by positivity) hdA le_rfl).trans ?_⟩
  have h := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hn)
  have h' : 25000/(n:ℝ) ≤ η := (div_le_iff₀ hn').mpr (by nlinarith only [h])
  have h'' : 25000*(1/(n:ℝ))/21 ≤ η := by
    rw [mul_one_div]
    exact (div_le_self (by positivity) (by norm_num)).trans h'
  exact add_le_add hM h''

end
end TripleSwitch

end PartOuterGridIntegral

section PartOuterVolumeCert

open Real Set MeasureTheory Finset intervalIntegral

namespace TripleSwitch

noncomputable section

private def geomUpper (n : ℕ) (x : ℝ) := ∑ i ∈ range (2*n+1), (-x)^i

private theorem inv_le_geomUpper {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1+x)⁻¹ ≤ geomUpper n x := by
  have h := geom_sum_mul_neg (-x) (2*n+1)
  have hp : (-x)^(2*n+1) ≤ 0 := by
    rw [pow_succ,pow_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sq_nonneg _) _) (neg_nonpos.mpr hx)
  rw [← one_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+x)).mpr
  unfold geomUpper
  rw [← sub_neg_eq_add, h]
  linarith only [hp]

private def logPoly (x : ℝ) : ℝ :=
  ∑ i ∈ range 11, ((-1:ℝ)^i/(i+1))*x^(i+1)

private def invPoly (x : ℝ) : ℝ :=
  ∑ j ∈ range 9, ((-1/2:ℝ)^j/2)*x^j

private theorem log_le_logPoly {x : ℝ} (hx : 0 ≤ x) : log (1+x) ≤ logPoly x := by
  have hi : (∫ t in (0:ℝ)..x, (1+t)⁻¹) = log (1+x) := by
    rw [integral_comp_add_left (f := fun t : ℝ => t⁻¹) 1,add_zero,
      integral_inv_of_pos (by norm_num) (by positivity)]
    simp
  have h₁ : IntervalIntegrable (fun t : ℝ => (1+t)⁻¹) volume 0 x := by
    have hc : Continuous (fun t : ℝ => 1+t) := by fun_prop
    exact (hc.continuousOn.inv₀ (s := Icc 0 x) (fun t ht =>
      (show 0 < 1+t by linarith [ht.1]).ne')).intervalIntegrable_of_Icc hx
  have hc : Continuous (geomUpper 5) := by
    unfold geomUpper
    exact continuous_finsetSum _ fun i _ => (continuous_neg.pow i)
  have hm := integral_mono_on hx h₁ (hc.intervalIntegrable 0 x)
    (fun t ht => inv_le_geomUpper ht.1 5)
  have he : (∫ t in (0:ℝ)..x, geomUpper 5 t) = logPoly x := by
    unfold geomUpper logPoly
    rw [intervalIntegral.integral_finsetSum (s := range 11) (f := fun (i : ℕ) (t : ℝ) => (-t)^i)
      (fun i _ => (continuous_neg.pow i).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro i hi
    calc
      _ = ∫ t in (0:ℝ)..x, (-1:ℝ)^i*t^i := integral_congr (fun t _ => by rw [neg_eq_neg_one_mul,mul_pow])
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero]
        ring
  rwa [hi,he] at hm

private theorem inv_le_invPoly {x : ℝ} (hx : 0 ≤ x) : (2+x)⁻¹ ≤ invPoly x := by
  have h := mul_le_mul_of_nonneg_left (inv_le_geomUpper (show 0 ≤ x/2 by positivity) 4)
    (show 0 ≤ (1:ℝ)/2 by norm_num)
  have hl : (1/2:ℝ)*(1+x/2)⁻¹ = (2+x)⁻¹ := by
    have h₁ : 0 < 2+x := by positivity
    have h₂ : 0 < 1+x/2 := by positivity
    field_simp
  have hr : (1/2:ℝ)*geomUpper 4 (x/2) = invPoly x := by
    unfold geomUpper invPoly
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [show -(x/2) = (-1/2:ℝ)*x by ring,mul_pow]
    ring
  rwa [hl,hr] at h

private theorem product_expand (x : ℝ) : logPoly x * invPoly x =
    ∑ i ∈ range 11, ∑ j ∈ range 9,
      (((-1:ℝ)^i/(i+1))*((-1/2:ℝ)^j/2))*x^(i+1+j) := by
  unfold logPoly invPoly
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pow_add x (i+1) j]
  ring

private theorem integrate_product :
    (∫ x in (0:ℝ)..1/2, logPoly x * invPoly x) =
      ∑ i ∈ range 11, ∑ j ∈ range 9,
        (((-1:ℝ)^i/(i+1))*((-1/2:ℝ)^j/2)) * ((1/2)^(i+1+j+1)/(i+1+j+1)) := by
  have hh (i j : ℕ) : Continuous (fun x : ℝ => (((-1:ℝ)^i/(i+1))*((-1/2:ℝ)^j/2))*x^(i+1+j)) :=
    continuous_const.mul (continuous_id.pow _)
  simp_rw [product_expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => hh i j).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hh i j).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  ring

theorem angularVolume_upper : angularVolume ≤ (46611:ℝ)/1000000 := by
  rw [angularVolume_single]
  have ht : (∫ t in (2:ℝ)..5/2, log (t-1)/t) = ∫ x in (0:ℝ)..1/2, log (1+x)/(2+x) := by
    have h := integral_comp_add_left (f := fun t : ℝ => log (t-1)/t) (a := 0) (b := 1/2) 2
    rw [add_zero,show (2:ℝ)+1/2 = 5/2 by norm_num] at h
    exact h.symm.trans (integral_congr (fun x _ => by rw [show 2+x-1 = 1+x by ring]))
  rw [ht]
  have hL : IntervalIntegrable (fun x : ℝ => log (1+x)/(2+x)) volume 0 (1/2) := by
    have hc : Continuous (fun x : ℝ => 1+x) := by fun_prop
    have hc' : Continuous (fun x : ℝ => 2+x) := by fun_prop
    exact ((hc.continuousOn.log (s := Icc 0 (1/2)) (fun x hx =>
      (show 0 < 1+x by linarith [hx.1]).ne')).div hc'.continuousOn (fun x hx =>
        (show 0 < 2+x by linarith [hx.1]).ne')).intervalIntegrable_of_Icc (by norm_num)
  have hp : Continuous logPoly := by
    unfold logPoly
    exact continuous_finsetSum _ fun i _ =>
      (show Continuous (fun x : ℝ => x^(i+1)) from continuous_id.pow _).const_mul _
  have hq : Continuous invPoly := by
    unfold invPoly
    exact continuous_finsetSum _ fun i _ =>
      (show Continuous (fun x : ℝ => x^i) from continuous_id.pow _).const_mul _
  refine (integral_mono_on (by norm_num) hL ((hp.mul hq).intervalIntegrable _ _) ?_).trans ?_
  · intro x hx
    have hlog : 0 ≤ log (1+x) := log_nonneg (by linarith [hx.1])
    have hp' := hlog.trans (log_le_logPoly hx.1)
    rw [div_eq_mul_inv]
    exact mul_le_mul (log_le_logPoly hx.1) (inv_le_invPoly hx.1)
      (inv_nonneg.mpr (by linarith [hx.1])) hp'
  · change (∫ x in (0:ℝ)..1/2, logPoly x * invPoly x) ≤ _
    rw [integrate_product]
    norm_num [Finset.sum_range_succ]

end
end TripleSwitch

end PartOuterVolumeCert

section PartOuterCertified

open Finset Filter

namespace TripleSwitch

noncomputable section

theorem globalMassUpper_num : GlobalMassUpper ((46611:ℝ)/1000000) :=
  globalMassUpper_of_volume angularVolume_upper

theorem CellSieveUpper.restrict {parent child : AngleCell} {K : ℝ}
    (h : CellSieveUpper parent K)
    (hsub : ∀ a v : ℝ, child.Contains a v → parent.Contains a v) : CellSieveUpper child K := by
  intro ρ η hρ hρ' hη
  filter_upwards [h ρ η hρ hρ' hη] with X hX
  intro i hi hj hcell
  apply hX i hi hj
  obtain ⟨z,hz,hwin,v,hangle,he⟩ := hcell
  exact ⟨z,hz,hwin,v,hsub _ _ hangle,he⟩

theorem eventual_switch_upper_num (mesh : AngleCover) {K : ℝ} (hK : 0 ≤ K)
    (S : Fin mesh.n → ℝ) (hS : ∀ j, 0 ≤ S j)
    (hBudget : K*((46611:ℝ)/1000000) + (∑ j : Fin mesh.n, S j*(mesh.cell j).mass) ≤ 3/20)
    (hSieve : ∀ j, CellSieveUpper (mesh.cell j) (K+S j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, Y ≤ X →
      ((switchPrimes X Y).card : ℝ) ≤
        (((3:ℝ)/20*(2*ChenCore.twinConst))*((X-Y:ℕ):ℝ)+ε*(X:ℝ))/(Real.log X)^2 :=
  eventual_switch_upper mesh hK S hS globalMassUpper_num hBudget hSieve hε

end
end TripleSwitch

end PartOuterCertified
