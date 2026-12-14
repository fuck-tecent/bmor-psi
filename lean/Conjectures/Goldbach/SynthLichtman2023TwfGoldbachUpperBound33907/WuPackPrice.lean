import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackGrid

/- A price envelope on each interval of the fourth coordinate.
   Comparing reciprocal differences avoids any smoothness assumption
   about which of the affine constraints is active. -/

noncomputable section
namespace WuChen.Pack.Grid

variable {p r l L j k : ℕ} {b : Region} {x y z t R : ℝ}

theorem Cover.positive (h : Cover p r l L x y z) (a : Input x y z)
    {j : ℕ} (hj : val j ≤ hCoord z t) (hr : R = WuChen.D-(x+y+z+t)) :
    (1+val p+val j)*z ≤ R ∧ t ≤ z-val j*z := by
  have hu := mul_le_mul_of_nonneg_right h.lo a.pos.le
  have hv := mul_le_mul_of_nonneg_right hj a.pos.le
  constructor <;> linarith only [a.hz t,a.uz,hu,hv,hr]

theorem den_pos (h : Box p r l L) (b : Region) (j : ℕ) : 0 < den b p L j := by
  have hl : 0 < L := val_pos.mp h.upos
  have ht := h.Zu
  cases b with
  | high =>
    have ha : S < 1674200*S/L := by
      apply (Nat.le_div_iff_mul_le hl).mpr
      unfold S
      omega
    simp only [den]
    exact lt_min (by unfold S; positivity) (by omega)
  | low | cut =>
    have ha : 0 < 21500*S/L := by
      apply (Nat.le_div_iff_mul_le hl).mpr
      unfold S
      omega
    simp only [den]
    exact lt_min (by unfold S; positivity) (by omega)

theorem reciprocal_gap {d c a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hbd : b ≤ d) (hh : d-b ≤ c-a) :
    1/c - 1/d ≤ max 0 (1/a-1/b) := by
  by_cases hc : d ≤ c
  · exact le_trans (sub_nonpos.mpr (one_div_le_one_div_of_le (hb.trans_le hbd) hc))
      (le_max_left _ _)
  have hac : a ≤ c := by linarith only [hbd,hh]
  apply le_max_of_le_right
  rw [div_sub_div _ _ (ha.trans_le hac).ne' (hb.trans_le hbd).ne',
    div_sub_div _ _ ha.ne' hb.ne',one_mul,mul_one,one_mul,mul_one]
  exact div_le_div₀ (by linarith only [hc,hh]) (by linarith only [hh])
    (mul_pos ha hb) (mul_le_mul hac hbd hb.le (ha.trans_le hac).le)

theorem fee_base (b : Region) (p L j : ℕ) :
    527/(9473*(1+val p)) ≤ val (fee b p L j) := by
  have h₀ := up_scaled (527*S) (show 0 < 9473*(S+p) by unfold S; omega)
  rw [val_mul,val_S,val_mul,val_add,val_S] at h₀
  push_cast at h₀
  rw [mul_one] at h₀
  rw [fee,val_add,val_max]
  exact h₀.trans (le_add_of_nonneg_of_le (val_nonneg _) (le_max_left _ _))

theorem fee_den (h : Box p r l L) (b : Region) (j : ℕ) :
    max 0 (1/val (den b p L j)-1/(1+val p+val j)) ≤ val (fee b p L j) := by
  refine max_le (val_nonneg _) ?_
  have hu := up_scaled S (den_pos h b j)
  have hl := down_scaled S (show 0 < S+p+j by unfold S; omega)
  rw [val_S] at hu
  rw [val_add,val_add,val_S] at hl
  rw [fee,val_add,val_max]
  exact (sub_le_sub hu hl).trans ((val_sub_lower _ _).trans
    (le_add_of_nonneg_of_le (val_nonneg _) (le_max_right _ _)))

theorem base_cost (hp : (1+val p)*z ≤ R) (hz : 0 < z)
    (b : Region) (L j : ℕ) :
    0 < baseLevel R ∧ z/baseLevel R-z/R ≤ val (fee b p L j) := by
  have hg : 0 < 1+val p := by linarith only [val_nonneg p]
  have hr := (mul_pos hg hz).trans_le hp
  constructor
  · unfold baseLevel; exact lt_min hr (by linarith)
  by_cases hc : R ≤ 9473/10000*R+33/100000
  · rw [baseLevel,min_eq_left hc,sub_self]
    exact val_nonneg _
  rw [baseLevel,min_eq_right (le_of_not_ge hc)]
  have hm : 0 < (9473:ℝ)/10000*R := by positivity
  apply le_trans _ (fee_base b p L j)
  apply le_trans (sub_le_sub
    (div_le_div_of_nonneg_left hz.le hm
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 33/100000))) (le_refl (z/R)))
  rw [le_div_iff₀ (by positivity : 0 < 9473*(1+val p))]
  field_simp
  linarith only [hp]

theorem local_cost {m : ℝ} (h : Box p r l L) (hz : 0 < z)
    (hr : (1+val p+val j)*z ≤ R)
    (hd : (val (den b p L j)-(1+val p+val j))*z ≤ m-R) :
    0 < m ∧ z/m-z/R ≤ val (fee b p L j) := by
  have hg : 0 < 1+val p+val j := by linarith only [val_nonneg p,val_nonneg j]
  have ha := val_pos.mpr (den_pos h b j)
  have hm := mul_pos ha hz
  refine ⟨by linarith only [hr,hd,hm],?_⟩
  have h₁ := (le_div_iff₀ hz).mpr hr
  have h₂ : R/z-(1+val p+val j) ≤ m/z-val (den b p L j) := by
    field_simp
    linarith only [hd]
  have hi := reciprocal_gap ha hg h₁ h₂
  rw [one_div_div,one_div_div] at hi
  exact hi.trans (fee_den h b j)

theorem low_den (h : Box p r l L) (hz : 0 < z) (hl : z ≤ val L) (j : ℕ) :
    (val (den .low p L j)-(1+val p+val j))*z ≤
        (-1/4+1/2*val p+5/4*val j)*z+54/100000 ∧
    (val (den .low p L j)-(1+val p+val j))*z ≤
        (-1+5*val p+11*val j)*z+215/100000 := by
  simp only [den,val_min]
  have hL : 0 < L := val_pos.mp h.upos
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub
      (min_le_left _ _) (le_refl _)) hz.le)
    have hp := down_frac (3*p) (show (0:ℕ)<2 by decide)
    have hj := down_frac (9*j) (show (0:ℕ)<4 by decide)
    rw [val_mul] at hp hj
    push_cast at hp hj
    have hd := down_scaled 5400 hL
    rw [show val 5400 = 54/100000 by norm_num [val]] at hd
    have hh : val (5400*S/L)*z ≤ 54/100000 :=
      (mul_le_mul_of_nonneg_left hl (val_nonneg _)).trans ((le_div_iff₀ h.upos).mp hd)
    simp only [val_add,show val (3*S/4) = 3/4 by norm_num [val,S]]
    linarith only [hh,mul_le_mul_of_nonneg_right hp hz.le,mul_le_mul_of_nonneg_right hj hz.le]
  · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub
      (min_le_right _ _) (le_refl _)) hz.le)
    have hd := down_scaled 21500 hL
    rw [show val 21500 = 215/100000 by norm_num [val]] at hd
    have hh : val (21500*S/L)*z ≤ 215/100000 :=
      (mul_le_mul_of_nonneg_left hl (val_nonneg _)).trans ((le_div_iff₀ h.upos).mp hd)
    simp only [val_add,val_mul 6 p,val_mul 12 j]
    push_cast
    linarith only [hh]

theorem high_den (h : Box p r l L) (hz : 0 < z) (hl : z ≤ val L) (j : ℕ) :
    (val (den .high p L j)-(1+val p+val j))*z ≤
        (-1/2+1/4*val j)*z+4185/100000 ∧
    (val (den .high p L j)-(1+val p+val j))*z ≤
        (-2+3*val p+4*val j)*z+16742/100000 := by
  simp only [den,val_min]
  have hL : 0 < L := val_pos.mp h.upos
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub
      (min_le_left _ _) (le_refl _)) hz.le)
    have hj := down_frac (5*j) (show (0:ℕ)<4 by decide)
    rw [val_mul] at hj
    push_cast at hj
    have hd := down_scaled 418500 hL
    rw [show val 418500 = 4185/100000 by norm_num [val]] at hd
    have hh : val (418500*S/L)*z ≤ 4185/100000 :=
      (mul_le_mul_of_nonneg_left hl (val_nonneg _)).trans ((le_div_iff₀ h.upos).mp hd)
    simp only [val_add,show val (S/2) = 1/2 by norm_num [val,S]]
    linarith only [hh,mul_le_mul_of_nonneg_right hj hz.le]
  · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub
      (min_le_right _ _) (le_refl _)) hz.le)
    have hd := down_scaled 1674200 hL
    rw [show val 1674200 = 16742/100000 by norm_num [val]] at hd
    have hh : val (1674200*S/L)*z ≤ 16742/100000 :=
      (mul_le_mul_of_nonneg_left hl (val_nonneg _)).trans ((le_div_iff₀ h.upos).mp hd)
    have hu : S ≤ 1674200*S/L := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      have := h.Zu
      unfold S
      omega
    have hl' : S ≤ 4*p+5*j+1674200*S/L := by omega
    rw [val_sub hl',val_S]
    simp only [val_add,val_mul 4 p,val_mul 5 j]
    push_cast
    linarith only [hh]

theorem gap_min {a b w : ℝ} (ha : z/a-z/R ≤ w) (hb : z/b-z/R ≤ w) :
    z/min a b-z/R ≤ w := by
  rcases min_choice a b with h|h <;> rw [h] <;> assumption

theorem scale_gap {m f : ℝ} (hz : 0 < z) (hh : z/m-z/R ≤ f) :
    4/m-4/R ≤ 4*f/z := by
  rw [le_div_iff₀ hz]
  have he : (4/m-4/R)*z = 4*(z/m-z/R) := by ring
  rw [he]
  linarith only [hh]

theorem high_price (h : Cover p r l L x y z) (a : Input x y z)
    (hj : val j ≤ hCoord z t) (hr : R = WuChen.D-(x+y+z+t)) :
    4/highLevel R z t - 4/R ≤ 4*val (fee .high p L j)/z := by
  obtain ⟨hg,ht⟩ := h.positive a hj hr
  obtain ⟨h₁,h₂⟩ := high_den h.toBox a.pos h.top j
  have h₀ : (1+val p)*z ≤ R := by
    linarith only [hg,mul_nonneg (val_nonneg j) a.pos.le]
  apply scale_gap a.pos
  unfold highLevel
  refine gap_min (base_cost h₀ a.pos .high L j).2 (gap_min ?_ ?_)
  · exact (local_cost (b := .high) (m := R + 4185/100000 - (z+t)/4) h.toBox a.pos hg (by linarith only [h₁,ht])).2
  · exact (local_cost (b := .high) (m := 4*R-4*z-t+16742/100000) h.toBox a.pos hg (by linarith only [h₂,ht,hg])).2

theorem low_price (h : Cover p r l L x y z) (a : Input x y z)
    (hj : val j ≤ hCoord z t) (hr : R = WuChen.D-(x+y+z+t)) :
    4/lowLevel R t - 4/R ≤ 4*val (fee .low p L j)/z := by
  obtain ⟨hg,ht⟩ := h.positive a hj hr
  obtain ⟨h₁,h₂⟩ := low_den h.toBox a.pos h.top j
  have h₀ : (1+val p)*z ≤ R := by
    linarith only [hg,mul_nonneg (val_nonneg j) a.pos.le]
  apply scale_gap a.pos
  unfold lowLevel
  refine gap_min (base_cost h₀ a.pos .low L j).2 (gap_min ?_ ?_)
  · exact (local_cost (b := .low) (m := 3/2*R-3/4*t+54/100000) h.toBox a.pos hg (by linarith only [h₁,ht,hg])).2
  · exact (local_cost (b := .low) (m := 6*(R-t)+215/100000) h.toBox a.pos hg (by linarith only [h₂,ht,hg])).2

theorem cut_price (h : Cover p r l L x y z) (a : Input x y z) :
    cost_three x y z ≤ 4*val (inner .cut p r l L)/z := by
  have h₀ := val_nonneg (inner .cut p r l L)
  unfold cost_three
  split
  · have hq : 0 < 2*S+p := by unfold S; omega
    have main : val r/(2+val p) ≤ val (inner .cut p r l L) := by
      simp only [inner,Nat.mul_comm S (r+3000)]
      refine le_trans ?_ (up_scaled (r+3000) hq)
      rw [val_add,val_add,val_mul,val_S]
      push_cast
      rw [mul_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (val_nonneg _))
        (by linarith only [val_nonneg p])
    have hl : (WuChen.D-(x+y))/z-2 = 1 + uCoord x y z := by
      unfold uCoord
      field_simp [a.pos.ne']
      ring
    have hp : 0 < 2+val p := by linarith only [val_nonneg p]
    have hv : 0 < 1+uCoord x y z := by linarith only [a.u_nonneg]
    have hh : Real.log (1+uCoord x y z) ≤ val r := by
      linarith only [Real.log_le_sub_one_of_pos hv,h.hi]
    have hm : (2+val p)*z ≤ WuChen.D-(x+y+z) := by
      linarith only [a.uz,mul_le_mul_of_nonneg_right h.lo a.pos.le]
    rw [hl,div_mul_eq_mul_div]
    calc
      _ ≤ 4*val r/((2+val p)*z) := div_le_div₀
        (mul_nonneg (by norm_num) (val_nonneg _)) (by linarith only [hh])
        (mul_pos hp a.pos) hm
      _ = 4*(val r/(2+val p))/z := by rw [div_mul_eq_div_div,mul_div_assoc]
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [main]) a.pos.le
  exact div_nonneg (mul_nonneg (by norm_num) h₀) a.pos.le

theorem cap_small (b : Region) (p l L : ℕ) : cap b p l L ≤ 2000000 := by
  have hp : 2*(4970000-p)/5+1 ≤ 2000000 := by omega
  cases b <;> simp only [cap,up] <;> omega

theorem panel_estimate (b : Region) (p L : ℕ) {j k : ℕ} (hj : j ≤ k) (hk : k ≤ 2000000) :
    (val k-val j)*val (fee b p L j)/(1-val k) ≤ val (panel b p L j k) := by
  have ht : k < S := by unfold S; omega
  have ha := up_mul ((k-j)*fee b p L j) (Nat.sub_pos_of_lt ht)
  change (((k-j)*fee b p L j : ℕ):ℝ) ≤ (panel b p L j k:ℝ)*((S-k:ℕ):ℝ) at ha
  push_cast [Nat.cast_sub hj,Nat.cast_sub ht.le] at ha
  have h1 : val k < 1 := by
    exact lt_of_le_of_lt (val_le.mpr hk) (by norm_num [val])
  rw [div_le_iff₀ (sub_pos.mpr h1)]
  unfold val
  rw [show (S:ℝ) = 10000000 by norm_num [S]] at ha
  linarith only [ha]

end WuChen.Pack.Grid
end


/- Nonnegative integral majorants and the mass of an affine family of intervals. -/

noncomputable section
namespace WuChen.Pack.Grid

open MeasureTheory Set
open scoped ENNReal

abbrev Majorant := ℝ → ℝ → ℝ → ℝ≥0∞

def Meas (f : Majorant) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)

def tri (f : Majorant) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, ∫⁻ z, f x y z

theorem real_le_mass {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, ENNReal.ofReal (f x) ≤ g x) :
    ENNReal.ofReal (∫ x in Icc a b, f x) ≤ ∫⁻ x, g x := by
  by_cases hi : IntegrableOn f (Icc a b)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact (ENNReal.ofReal_le_of_le_toReal
      (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ((setLIntegral_mono' measurableSet_Icc h).trans (setLIntegral_le_lintegral _ _))
  rw [integral_undef hi,ENNReal.ofReal_zero]
  exact zero_le

theorem Meas.pull {α : Type*} [MeasurableSpace α] {f : Majorant} (h : Meas f)
    {x y z : α → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun i => f (x i) (y i) (z i)) := by
  unfold Meas at h
  exact h.comp (hx.prodMk (hy.prodMk hz))

theorem Meas.add {f g : Majorant} (hf : Meas f) (hg : Meas g) :
    Meas (fun x y z => f x y z + g x y z) := by
  unfold Meas at *
  exact hf.add hg

theorem Meas.swap {f : Majorant} (h : Meas f) :
    tri f = ∫⁻ z, ∫⁻ y, ∫⁻ x, f x y z := by
  unfold tri
  calc
    _ = ∫⁻ x, ∫⁻ z, ∫⁻ y, f x y z := by
      apply lintegral_congr
      intro x
      exact lintegral_lintegral_swap
        (h.pull measurable_const measurable_fst measurable_snd).aemeasurable
    _ = ∫⁻ z, ∫⁻ x, ∫⁻ y, f x y z := by
      apply lintegral_lintegral_swap
      have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.2 p.1.2) :=
        h.pull (by fun_prop) (by fun_prop) (by fun_prop)
      exact hm.lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      exact lintegral_lintegral_swap
        (h.pull measurable_fst measurable_snd measurable_const).aemeasurable

theorem Meas.total {f : Majorant} (h : Meas f) :
    tri f = ∫⁻ p : ℝ × ℝ × ℝ, f p.1 p.2.1 p.2.2 := by
  unfold tri
  unfold Meas at h
  rw [show (volume : Measure (ℝ × ℝ × ℝ)) =
      volume.prod (volume.prod volume) by rfl,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro x
  exact (lintegral_prod _ (h.comp
    (measurable_const.prodMk (measurable_id (α := ℝ × ℝ)))).aemeasurable).symm

theorem meas_sum {ι : Type*} {f : ι → Majorant} {s : Finset ι} (h : ∀ i ∈ s, Meas (f i)) :
    Meas (fun x y z => ∑ i ∈ s, f i x y z) :=
  Finset.measurable_fun_sum s (fun i hi => h i hi)

theorem tri_sum {ι : Type*} {f : ι → Majorant} {s : Finset ι} (h : ∀ i ∈ s, Meas (f i)) :
    tri (fun x y z => ∑ i ∈ s, f i x y z) = ∑ i ∈ s, tri (f i) := by
  rw [(meas_sum h).total]
  convert lintegral_finsetSum s (μ := volume)
    (f := fun i (p : ℝ × ℝ × ℝ) => f i p.1 p.2.1 p.2.2) (fun i hi => h i hi) using 1
  exact Finset.sum_congr rfl (fun i hi => (h i hi).total)

theorem tri_add {f g : Majorant} (hf : Meas f) (hg : Meas g) :
    tri (fun x y z => f x y z + g x y z) = tri f + tri g := by
  have hm : Meas (fun x y z => f x y z + g x y z) := by
    unfold Meas at *
    exact hf.add hg
  rw [hm.total,hf.total,hg.total]
  exact lintegral_add_left hf _

def prism (c a b p q l r w : ℝ) (x y z : ℝ) : ℝ≥0∞ :=
  if (a ≤ z ∧ z ≤ b) ∧ (p ≤ y ∧ y ≤ q) ∧
    (w-r*z-y ≤ x ∧ x ≤ w-l*z-y) then ENNReal.ofReal (c/z) else 0

theorem prism_meas (c a b p q l r w : ℝ) : Meas (prism c a b p q l r w) := by
  unfold Meas prism
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  have hz : Measurable (fun t : ℝ × ℝ × ℝ => t.2.2) := by fun_prop
  have hy : Measurable (fun t : ℝ × ℝ × ℝ => t.2.1) := by fun_prop
  have hx : Measurable (fun t : ℝ × ℝ × ℝ => t.1) := by fun_prop
  have hm (v : ℝ) : Measurable (fun t : ℝ × ℝ × ℝ => w-v*t.2.2-t.2.1) := by fun_prop
  exact ((measurableSet_le measurable_const hz).inter (measurableSet_le hz measurable_const)).inter
    (((measurableSet_le measurable_const hy).inter (measurableSet_le hy measurable_const)).inter
      ((measurableSet_le (hm r) hx).inter (measurableSet_le hx (hm l))))

theorem prism_mass {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (b p q l r w : ℝ) :
    tri (prism c a b p q l r w) =
      ENNReal.ofReal (c*(r-l)) * ENNReal.ofReal (q-p) * ENNReal.ofReal (b-a) := by
  rw [(prism_meas ..).swap]
  have hz (z : ℝ) (hz : z ∈ Icc a b) (y : ℝ) :
      (∫⁻ x, prism c a b p q l r w x y z) =
        (Icc p q).indicator (fun _ => ENNReal.ofReal (c*(r-l))) y := by
    have hz' := ha.trans_le hz.1
    by_cases hy : y ∈ Icc p q
    · rw [indicator_of_mem hy]
      have he : (fun x => prism c a b p q l r w x y z) =
          (Icc (w-r*z-y) (w-l*z-y)).indicator (fun _ => ENNReal.ofReal (c/z)) := by
        funext x
        simp only [prism,hz.1,hz.2,hy.1,hy.2,true_and,indicator,mem_Icc]
      rw [he,lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,
        ← ENNReal.ofReal_mul (div_nonneg hc hz'.le)]
      congr 1
      field_simp
      ring
    rw [indicator_of_notMem hy]
    have he : (fun x => prism c a b p q l r w x y z) = fun _ => 0 := by
      funext x
      exact ite_eq_right (fun hh => hy hh.2.1)
    rw [he,lintegral_zero]
  have he : (fun z => ∫⁻ y, ∫⁻ x, prism c a b p q l r w x y z) =
      (Icc a b).indicator (fun _ => ENNReal.ofReal (c*(r-l))*ENNReal.ofReal (q-p)) := by
    funext z
    by_cases hm : z ∈ Icc a b
    · rw [indicator_of_mem hm]
      simp_rw [hz z hm,lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
    rw [indicator_of_notMem hm]
    have h₀ (x y : ℝ) : prism c a b p q l r w x y z = 0 :=
      ite_eq_right (fun hi => hm hi.1)
    simp only [h₀,lintegral_zero]
  rw [he,lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]

end WuChen.Pack.Grid
end
