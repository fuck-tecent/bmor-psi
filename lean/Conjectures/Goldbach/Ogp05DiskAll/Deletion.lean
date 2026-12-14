import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Drop
import Conjectures.Goldbach.Ogp05DiskAll.Graph
import Conjectures.Goldbach.Ogp05DiskAll.Rare
import Conjectures.Goldbach.Ogp05DiskAll.Flags

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

abbrev onP (n : G) := flags c.pool n
abbrev onQ (n : G) := flags c.pads n
def fee (hc : c.Regular) {h : G} (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)
    (d : c.Label) (q n : G) : ℝ :=
  if c.binOf (c.tuple d) q = j ∧ q ∣ n ∧ ¬ (c.graph hc hh hj).valid (c.tuple d) n
    then |ShiftGraph.center (c.tuple d) n| * actualPaddingCoefficient q else 0

variable (hc : c.Regular) {h : G} (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)

lemma fee_nn (d : c.Label) (q n : G) : 0 ≤ c.fee hc hh hj d q n := by
  unfold fee
  split
  · exact mul_nonneg (abs_nonneg _) (actualPaddingCoefficient_nonneg _)
  · exact le_rfl

lemma pair_raw (d : c.Label) (n : G) (j : ℤ) (E : G → Prop)
    (hE : ∀ q ∈ c.Q, E q ↔ c.binOf (c.tuple d) q = j) :
    c.raw (c.tuple d) j (c.onQ n) =
      ∑ q ∈ c.Q, if E q ∧ q ∣ n then actualPaddingCoefficient q else 0 := by
  apply sum_congr rfl
  intro q hq
  simp only [onQ,c.pad_divides (c.Q_sub hq),hE q hq]

lemma valid_iff (d : c.Label) (n : G) :
    (c.graph hc hh hj).valid (c.tuple d) n ↔
      ¬ c.denied d j (c.onP n) (c.onQ n) ∧ (c.graph hc hh hj).keep n := by
  rw [denied,busy,excess,onP,flag_count,
    c.pair_raw d n j ((c.graph hc hh hj).pair (c.tuple d)) (fun _ hq => c.pair_label hq), onQ, flag_count]
  rw [w,pad_vertex,not_or,not_or,not_lt,not_lt,not_lt]
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.2⟩,h.2.1⟩
  · intro h
    exact ⟨h.1.1,h.2,h.1.2⟩

lemma fee_sum (d : c.Label) (n : G) :
    ∑ q ∈ c.Q, c.fee hc hh hj d q n =
      if (c.graph hc hh hj).valid (c.tuple d) n then 0
      else |ShiftGraph.center (c.tuple d) n| * c.raw (c.tuple d) j (c.onQ n) := by
  by_cases hv : (c.graph hc hh hj).valid (c.tuple d) n
  · simp [fee,hv]
  rw [if_neg hv,raw,mul_sum]
  apply sum_congr rfl
  intro q hq
  simp only [fee,hv,not_false_eq_true,and_true,onQ,c.pad_divides (c.Q_sub hq)]
  split_ifs <;> simp

lemma fee_part (d : c.Label) (n : G)
    (hn : (c.graph hc hh hj).keep n ∨ c.denied d j (c.onP n) (c.onQ n)) :
    ∑ q ∈ c.Q, c.fee hc hh hj d q n ≤ c.dropPart d j (c.onP n) (c.onQ n) := by
  rw [c.fee_sum]
  split_ifs with hv
  · exact c.drop_nonneg d j _ _
  have he : c.denied d j (c.onP n) (c.onQ n) := by
    by_contra hn'
    exact hv ((c.valid_iff hc hh hj d n).mpr ⟨hn',hn.resolve_right hn'⟩)
  rw [dropPart,if_pos he]
  exact mul_le_mul_of_nonneg_right (c.env_center d n) (c.raw_nn _ _ _)

lemma fee_trivial (d : c.Label) (n : G) :
    ∑ q ∈ c.Q, c.fee hc hh hj d q n ≤ |ShiftGraph.center (c.tuple d) n| * c.w (c.onQ n) := by
  rw [c.fee_sum]
  split
  · exact mul_nonneg (abs_nonneg _) (c.w_pos _).le
  exact mul_le_mul_of_nonneg_left
    ((single_le_sum (fun i _ => c.raw_nn (c.tuple d) i (c.onQ n)) hj).trans
      (c.raw_sum (c.tuple d) (c.onQ n))) (abs_nonneg _)

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma small_power :
    (8*W)^c.J ≤ exp (1010 * log L) := by
  have he : 8 * W ≤ exp 1010 := by
    rw [W,show (1010:ℝ) = 10 + 1000 by norm_num,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 10]) (exp_pos _).le
  refine (pow_le_pow_left₀ (by have := W_one; linarith) he c.J).trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith [c.logJ])

lemma small_w (n : G) (hd : booleanCount (c.onQ n) ≤ 400 * log L) :
    c.w (c.onQ n) ≤ exp (1600*log L) := by
  rw [onQ,flag_count] at hd
  rw [w,onQ,pad_vertex,actualPaddingVertex_sq,actualPaddingWeight]
  have he : 5 ≤ exp 4 := by linarith [Real.add_one_le_exp 4]
  refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) he _).trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

variable (hc : c.Regular) {h : G} (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)

theorem fee_row (n : G) :
    ∑ d : c.Label, ∑ q ∈ c.Q, c.fee hc hh hj d q n ≤
      c.dropRow j (c.onP n) (c.onQ n) +
        if ¬(c.graph hc hh hj).keep n then exp (3000 * log L) else 0 := by
  by_cases he : ∀ d, (c.graph hc hh hj).keep n ∨ c.denied d j (c.onP n) (c.onQ n)
  · exact (sum_le_sum (fun d _ => c.fee_part hc hh hj d n (he d))).trans
      (le_add_of_nonneg_right (by split <;> positivity))
  push Not at he
  obtain ⟨d,hk,hden⟩ := he
  have hcount := le_of_not_gt (not_or.mp hden).1
  have hd : booleanCount (c.onQ n) ≤ 400 * log L :=
    le_of_not_gt (not_or.mp (not_or.mp hden).2).2
  rw [ite_eq_left (show ¬ (c.graph hc hh hj).keep n from not_not.mpr hk)]
  refine le_trans ?_ (le_add_of_nonneg_left (c.row_nonneg j _ _))
  have h1 : (c.graph hc hh hj).goodDegree n := by
    rw [onP,flag_count] at hcount
    exact hcount
  apply (sum_le_sum (fun d _ => c.fee_trivial hc hh hj d n)).trans
  rw [← sum_mul]
  apply (mul_le_mul ((c.graph hc hh hj).centered_abs_degree n h1 |>.trans c.small_power)
    (c.small_w n hd) (c.w_pos _).le (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith [log_nonneg c.large])

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma pay_bound {a : Amplitude} (ha : PhaseBound a)
    {f g : Fn} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (h d q n : G) :
    ‖((actualPaddingCoefficient q * ShiftGraph.center d n : ℝ) : ℂ) * a d q *
      f n * g (n+h*q*d)‖ ≤ |ShiftGraph.center d n| * actualPaddingCoefficient q := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (actualPaddingCoefficient_nonneg q)]
  rw [mul_comm |ShiftGraph.center d n|]
  have hp := actualPaddingCoefficient_nonneg q
  exact (mul_le_of_le_one_right (by positivity) (hg _)).trans
    ((mul_le_of_le_one_right (by positivity) (hf _)).trans
      (mul_le_of_le_one_right (by positivity) (ha d q)))

variable (hc : c.Regular) {h : G} (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)

lemma both_ends {a : Amplitude} (ha : PhaseBound a)
    {f g : Fn} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (d : c.Label) {q : G} (hq : q ∈ c.Q) (n : G) :
    ‖(if c.binOf (c.tuple d) q = j then summand h a f g (c.tuple d) q n else 0) -
      (c.graph hc hh hj).term a f g (c.tuple d) q n‖ ≤
      c.fee hc hh hj d q n + c.fee hc hh hj d q (n + h*q*c.tuple d) := by
  let u := c.graph hc hh hj
  let D := c.tuple d
  have hp : u.pair D q ↔ c.binOf D q = j := c.pair_label hq
  have he := add_nonneg (c.fee_nn hc hh hj d q n) (c.fee_nn hc hh hj d q (n+h*q*D))
  rw [ShiftGraph.term]
  by_cases hen : u.enabled D q n
  · rw [ite_eq_left hen,ite_eq_left (hp.mp hen.1),summand,ite_eq_left hen.2.1]
    refine le_trans (b := 0) ?_ he
    exact (norm_eq_zero.mpr (sub_eq_zero.mpr rfl)).le
  rw [ite_eq_right hen,sub_zero]
  by_cases hb : c.binOf D q = j
  · rw [ite_eq_left hb,summand]
    by_cases hn : q ∣ n
    · rw [ite_eq_left hn]
      apply (pay_bound ha hf hg _ _ _ _).trans
      by_cases hv : u.valid D n
      · have hm : ¬ u.valid D (n+h*q*D) := fun hm => hen ⟨hp.mpr hb,hn,hv,hm⟩
        apply le_add_of_nonneg_of_le (c.fee_nn hc hh hj d q n)
        have hd := (padding_dvd_along_edge h q D n _ rfl).mpr hn
        rw [fee,ite_eq_left ⟨hb,hd,hm⟩]
        exact le_of_eq (congrArg (fun y => |y| * actualPaddingCoefficient q)
          (u.center_period D q n).symm)
      · apply le_add_of_le_of_nonneg _ (c.fee_nn hc hh hj d q _)
        rw [fee,ite_eq_left ⟨hb,hn,hv⟩]
    rw [ite_eq_right hn,norm_zero]
    exact he
  rw [ite_eq_right hb,norm_zero]
  exact he

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

def tiny (L : ℝ) := exp (-(10 * log L))

theorem eventually_fee :
    ∀ᶠ L : ℝ in atTop, ∀ (c : Columns L) (hc : c.Regular)
      (h : G) (hh : SmallShift L h) (j : ℤ) (hj : j ∈ c.bins)
      (T : ℝ), exp (L^200000/2) ≤ T →
      ∑ n ∈ disk T, ∑ d : c.Label, ∑ q ∈ c.Q, c.fee hc hh hj d q n ≤
        T * (47*c.model j + 48*tiny L) := by
  filter_upwards [eventually_rows, ShiftGraph.eventually_rare] with L hr hw
  intro c hc h hh j hj T ht
  let u := c.graph hc hh hj
  have hT := (exp_pos _).le.trans ht
  have hlog := log_nonneg c.large
  have hm : primeHarmonicMass (c.pool ∪ c.pads) ≤ L := by linarith [hc.log_small,hc.tot]
  have hb := hw u ((ShiftGraph.mass_le (show c.pool ⊆ c.pool ∪ c.pads from subset_union_left)).trans hm)
    ((ShiftGraph.mass_le (show c.pads ⊆ c.pool ∪ c.pads from subset_union_right)).trans hm) T ht
  have he : exp (-L) ≤ tiny L := exp_le_exp.mpr (by linarith [hc.log_small])
  have h1 := hr c hc T ht (c.dropRow j) (c.row_nonneg j) (c.row_bound hc h hh hj)
  have h2 : (∑ n ∈ disk T, if ¬u.keep n then exp (3000 * log L) else 0) ≤ T*tiny L := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hT
  refine (sum_le_sum (fun n _ => c.fee_row hc hh hj n)).trans ?_
  rw [sum_add_distrib]
  have h1' : (∑ n ∈ disk T, c.dropRow j (c.onP n) (c.onQ n)) ≤ 47*T*(c.model j + tiny L) :=
    h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity))
  exact (add_le_add h1' h2).trans_eq (by ring)

lemma sum_tiny :
    ∑ _j ∈ c.bins, tiny L ≤ 101 * (c.S*c.V) * c.eps := by
  have hl := c.positive
  have ht : 0 ≤ tiny L := (exp_pos _).le
  have hx : L * exp c.J * tiny L ≤ c.eps := by
    rw [tiny,eps]
    conv_lhs => lhs; lhs; rw [← exp_log hl]
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith [c.logJ, log_nonneg c.large])
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right c.bins_card ht).trans ?_
  rw [mul_assoc 101,mul_assoc 101,mul_assoc 101]
  have hsv := one_le_mul_of_one_le_of_one_le c.S_one c.V_one
  exact mul_le_mul_of_nonneg_left (hx.trans (le_mul_of_one_le_left c.eps_pos.le hsv))
    (by norm_num)

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma sum_gate {α : Type} (P : Prop) [Decidable P] (s : Finset α) (F : α → ℂ) :
    (if P then ∑ n ∈ s, F n else 0) = ∑ n ∈ s, if P then F n else 0 := by
  by_cases hp : P <;> simp [hp]

lemma shift_paid {T : ℝ} (ht : 0 ≤ T) (k : G) (hk : ‖ι k‖ ≤ √T)
    (F : G → ℝ) (hf : ∀ n, 0 ≤ F n) :
    ∑ n ∈ disk T, F (n+k) ≤ ∑ n ∈ disk (4*T), F n := by
  have hs : (disk T).image (fun n => n+k) ⊆ disk (4*T) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    rw [mem_disk]
    have hk' := (mem_disk.mp ((mem_sqrt ht).mpr hk))
    exact (N_add n k).trans (by linarith [mem_disk.mp hn])
  rw [← sum_image (f:=F) (g:=fun n => n+k) (by intro x _ y _ h; exact add_right_cancel h)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hf _)

variable (hc : c.Regular) {h : G} (hh : SmallShift L h) {j : ℤ} (hj : j ∈ c.bins)

lemma fee_chain {T : ℝ} (ht : exp (L ^ 200000/2) ≤ T) {a : Amplitude} (ha : PhaseBound a)
    {f g : Fn} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    ‖(if c.binOf (c.tuple d) q = j then
        ∑ n ∈ disk T, summand h a f g (c.tuple d) q n else 0) -
      (∑ n ∈ disk T, (c.graph hc hh hj).term a f g (c.tuple d) q n)‖ ≤
      2 * ∑ n ∈ disk (4*T), c.fee hc hh hj d q n := by
  rw [sum_gate,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun n _ => c.both_ends hc hh hj ha hf hg d hq n)).trans
  rw [sum_add_distrib,two_mul]
  have ht0 := (exp_pos _).le.trans ht
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_disk.mpr ((mem_disk.mp hn).trans (by linarith)))
      (fun n _ _ => c.fee_nn hc hh hj d q n)
  · have he : ‖ι (h*q*c.tuple d)‖ ≤ √T :=
      ((c.graph hc hh hj).step_le c.hL d hq).trans ((exp_le_exp.mpr
        (by linarith [c.hL] : 52*L ≤ 500*L)).trans (sqrt_room c.hL ht))
    exact shift_paid ht0 _ he _ (c.fee_nn hc hh hj d q)

lemma fee_bin {X : ℝ} (hx : exp (L ^ 200000/2) ≤ X) {a : Amplitude} (ha : PhaseBound a)
    {f g : Fn} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖c.expr h a X f g j - c.clean hc hh a X f g j‖ ≤
      2 * (∑ n ∈ disk (4*c.scale X j), ∑ d : c.Label, ∑ q ∈ c.Q, c.fee hc hh hj d q n) /
        c.scale X j := by
  have hx0 := (exp_pos _).trans_le hx
  have ht0 := c.scale_pos hx0 j
  have ht := hx.trans (c.scale_large hx0 hj)
  rw [expr,clean,dite_eq_left hj,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
  apply div_le_div_of_nonneg_right _ ht0.le
  change ‖(∑ d : c.Label, ∑ q ∈ c.Q, _) -
    (∑ d : c.Label, ∑ q ∈ c.Q, ∑ n ∈ disk (c.scale X j),
      (c.graph hc hh hj).term a f g (c.tuple d) q n)‖ ≤ _
  rw [← sum_sub_distrib, sum_comm (s := disk _),mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d _
  rw [← sum_sub_distrib,sum_comm (s := disk _),mul_sum]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun q hq => c.fee_chain hc hh hj ht ha hf hg d hq

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

theorem deletion : DeletionBound := by
  obtain ⟨C,hC,hb⟩ := eventually_collide
  refine ⟨8*(47*(2+C)+48*101),by positivity,?_⟩
  filter_upwards [hb,eventually_fee] with L hb hfee
  intro c hc h hh a ha X hx f g hf hg
  have hx0 := (exp_pos _).trans_le hx
  have he (j) (hj : j ∈ c.bins) :
      ‖c.expr h a X f g j - c.clean hc hh a X f g j‖ ≤
        8 * (47*c.model j + 48*tiny L) := by
    have ht := c.scale_pos hx0 j
    apply (c.fee_bin hc hh hj hx ha hf hg).trans
    rw [div_le_iff₀ ht]
    have ht' : exp (L^200000/2) ≤ 4*c.scale X j :=
      (hx.trans (c.scale_large hx0 hj)).trans (by linarith)
    apply (mul_le_mul_of_nonneg_left (hfee c hc h hh j hj _ ht') (by norm_num : (0:ℝ) ≤ 2)).trans
    exact le_of_eq (by ring)
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum, sum_add_distrib,← mul_sum,← mul_sum]
  have h1 := c.model_total hc hC.le (hb c)
  have h2 := c.sum_tiny
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 47))
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 48)))
    (by norm_num : (0:ℝ) ≤ 8)).trans
  exact le_of_eq (by ring)

theorem compressed_bound : TotalBound := total_of_deletion deletion
