import Conjectures.Goldbach.BwSphereMeanSquare.Weight
namespace Sphere
open Finset Real MeasureTheory
noncomputable section
variable {b m : ℕ} {C X H a d : ℝ}

lemma trim_count (v : Scale b C X H) (g : Good C X m) (ha : left m H ≤ a)
    (hd : d ≤ right m H) (had : a ≤ d) (hw : right m H-left m H - (d-a) ≤ 2*cut X) :
    |count m H - ((primePts m (pts a d)).card:ℝ)| ≤ 3*cut X := by
  have ha0 : 0 ≤ a := by linarith [left2 m H]
  have sub : pts a d ⊆ window m H := by
    intro p hp
    obtain ⟨hl,hr⟩ := (mem_pts (ha0.trans had)).mp hp
    exact (mem_win v g _).mpr ⟨ha.trans hl,hr.trans hd⟩
  have hp : primePts m (pts a d) ⊆ primePts m (window m H) := filter_subset_filter _ sub
  have hs : primePts m (window m H) \ primePts m (pts a d) ⊆ window m H \ pts a d := by
    intro p h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_filter.mp h1).1,fun h3 => h2 (mem_filter.mpr ⟨h3,(mem_filter.mp h1).2⟩)⟩
  have ht := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hs)
  rw [card_sdiff_of_subset hp,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card hp),
    Nat.cast_sub (card_le_card sub)] at ht
  rw [count,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hp)))]
  apply ht.trans
  unfold window
  linarith [pts_hi (ordered v g) (right0 v g),pts_lo (b:=d) ha0,cut2 v]

lemma trim_integral (v : Scale b C X H) (g : Good C X m) (ha : left m H ≤ a)
    (hd : d ≤ right m H) (had : a ≤ d) (hw : right m H-left m H - (d-a) ≤ 2*cut X) :
    |J m H - ∫ x in Set.Icc a d, density m x| ≤ 8*cut X := by
  have sub : Set.Icc a d ⊆ domain m H := Set.Icc_subset_Icc ha hd
  have hi : IntegrableOn (density m) (domain m H) :=
    (cont_den m H).integrableOn_compact isCompact_Icc
  have hb (x) (hx : x ∈ domain m H \ Set.Icc a d) : ‖density m x‖ ≤ 4 := by
    rw [Real.norm_eq_abs,density,abs_of_nonneg (one_div_nonneg.mpr
      (mul_nonneg (den_pos hx.1).1.le (den_pos hx.1).2.le))]
    exact den_le hx.1
  rw [J,← setIntegral_sdiff measurableSet_Icc hi sub,← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const
    (measure_lt_top_mono Set.sdiff_subset (show volume (domain m H) < ⊤ from measure_Icc_lt_top)) hb).trans
  rw [measureReal_sdiff sub measurableSet_Icc measure_Icc_lt_top.ne,
    domain,volume_real_Icc_of_le (ordered v g),volume_real_Icc_of_le had]
  linarith

lemma full_est (v : Scale b C X H) (g : Good C X m) {E : ℝ} (he : 0 ≤ E)
    (h : Control (left m H) (right m H) E (wt m) (fun _ => S m)) :
    |count m H*(log X)^2 - (S m*(log X)^2)*J m H| ≤
      16*E + 20*D m*cut X*(log X)^2 := by
  let a := max (left m H) (cut X)
  let d := min (right m H) ((m:ℝ)-cut X)
  have ha : left m H ≤ a := le_max_left ..
  have hd : d ≤ right m H := min_le_left ..
  have had : a ≤ d := by
    have hl := cut_le v
    have h1 := ordered v g
    have h2 : 0 ≤ H := v.hp.le
    have h3 := g.lo
    refine max_le (le_min h1 ?_) (le_min ?_ (by linarith))
    · unfold left
      apply max_le <;> linarith [cut2 v]
    · unfold right
      apply le_min <;> linarith [cut2 v]
  have hw : right m H-left m H - (d-a) ≤ 2*cut X := by
    have hq : right m H ≤ (m:ℝ)-2 := min_le_left ..
    have hp := left2 m H
    unfold a d
    rcases min_choice (right m H) ((m:ℝ)-cut X) with ht|ht <;> rw [ht] <;>
      rcases max_choice (left m H) (cut X) with hj|hj <;> rw [hj] <;> linarith [cut2 v]
  have hi := core_est (m:=m) v (show cut X ≤ a from le_max_right ..)
    (show d ≤ (m:ℝ)-cut X from min_le_right ..) had he
    (fun l r hl hr => h l r (ha.trans hl) (hr.trans hd))
  have hu := trim_count v g ha hd had hw
  have hj := trim_integral v g ha hd had hw
  have ht : 0 < cut X := exp_pos _
  have hc := mul_le_mul_of_nonneg_right (D1 m) (show 0 ≤ cut X*(log X)^2 by positivity)
  have hs := mul_le_mul_of_nonneg_right (SD m) (show 0 ≤ cut X*(log X)^2 by positivity)
  have hq := mul_le_mul_of_nonneg_right hu (sq_nonneg (log X))
  have hr := mul_le_mul_of_nonneg_left hj (mul_nonneg (S0 m) (sq_nonneg (log X)))
  rw [← abs_of_nonneg (sq_nonneg (log X)),← abs_mul,abs_of_nonneg (sq_nonneg (log X))] at hq
  have hp := mul_nonneg (S0 m) (sq_nonneg (log X))
  rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp] at hr
  rw [abs_le] at hq hr hi ⊢
  constructor <;> linarith

lemma remove (v : Scale b C X H) (g : Good C X m) {e : ℝ} (he : 0 ≤ e)
    (h : Control (left m H) (right m H) (H*D m*e) (wt m) (fun _ => S m)) :
    |(G m H-S m)/D m| ≤ 8*C*(16*e+20*(cut X*(log X)^2/H)) := by
  have hp := v.hp
  have cp := v.cp
  have lp := v.lp
  have dp : 0 < D m := by linarith [D1 m]
  have jp := J_pos v g
  have hf := full_est v g (by positivity) h
  rw [show count m H*(log X)^2 - (S m*(log X)^2)*J m H =
     ((G m H-S m)/D m) * (D m * ((log X)^2*J m H)) by unfold G;field_simp,
     abs_mul,abs_of_pos (by positivity : 0 < D m*((log X)^2*J m H))] at hf
  apply le_of_mul_le_mul_right _ (by positivity : 0 < D m*((log X)^2*J m H))
  apply hf.trans
  have ht : 0 < cut X := exp_pos _
  calc
    _ = H * (D m*(16*e+20*(cut X*(log X)^2/H))) := by field_simp
    _ ≤ (8*C*(log X)^2*J m H) * (D m*(16*e+20*(cut X*(log X)^2/H))) :=
      mul_le_mul_of_nonneg_right (J_bound v g) (by positivity)
    _ = _ := by ring
end
end Sphere
