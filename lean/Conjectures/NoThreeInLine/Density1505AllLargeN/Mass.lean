import Conjectures.NoThreeInLine.Density1505AllLargeN.Lines
import Conjectures.NoThreeInLine.Density1505AllLargeN.Geometry

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- SweepApplication -/
namespace Radial1505
/-! Constants and extraction for the refined uniform angular target 328014/100000.
The weights are sampled at the sites of the same legal board law. -/
namespace Wavefront.SweepApplication
open JointScan NoThreeInLineWavefront Finset Filter
open scoped Topology

noncomputable def scale : ℝ := 100148/100000
noncomputable def margin : ℝ := 1/10000000

theorem angular_margin : 3*scale^2*(328014/100000)/Real.pi^2 < 1-2*margin := by
  apply (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).2
  have hp : (3.14159:ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  calc
    3*scale^2*(328014/100000) < (1-2*margin)*(3.14159:ℝ)^2 := by norm_num [scale,margin]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp.le 2) (by norm_num [margin])

noncomputable def weight (k : ℕ) (z : Point) : ℝ :=
  if h : z.1 < 6*k ∧ z.2 < 6*k then
    siteMass scale k ⟨z.1,h.1⟩ ⟨z.2,h.2⟩ else 0

theorem weight_nonneg (k : ℕ) (z : Point) : 0 ≤ weight k z := by
  unfold weight
  split_ifs <;> first | exact le_rfl | unfold siteMass scale; positivity

theorem board_mass (k : ℕ) (hk : 0 < k) :
    (∑ z ∈ board (6*k), weight k z) = (541*scale/360)*(6*(k:ℝ)) := by
  rw [← total_mass _ _ hk,board,sum_product]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (6*k), weight k (i,j)) (6*k)]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => weight k (i.val,j)) (6*k)]
  apply sum_congr rfl
  intro j _
  simp [weight,i.isLt,j.isLt]

end Wavefront.SweepApplication
end Radial1505

/- SweepLimit -/
namespace Radial1505
/-! The finite radial process on the grids of side 6k, with the
probability cap and the last extraction written in its own parameters. -/
namespace Wavefront.SweepApplication
open JointScan JointScan.Paper NoThreeInLineWavefront Finset Filter
open scoped Topology

noncomputable def policy (k : ℕ) := criterion (6*k) margin (weight k)
noncomputable def law (k : ℕ) : BoardLaw (6*k) :=
  boardLaw (paperRule (policy k) (weight k)) (radialOrder (6*k))
noncomputable def tree (k : ℕ) :=
  scan (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k))

theorem limit_value (k : ℕ) : (policy k).limit = (6*(k:ℝ))^(1-margin) := by
  change (((6*k:ℕ):ℝ)^(1-margin)) = _
  push_cast
  rfl

private theorem pattern_cap : ∀ i j : Fin 6, pattern i j ≤ 31 := by decide

theorem weight_cap (k : ℕ) (z : Point) :
    weight k z ≤ 4/(6*(k:ℝ)) := by
  unfold weight
  split_ifs with h
  · unfold siteMass
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<10)).2
    have hcap : ((pattern (cell ⟨z.1,h.1⟩) (cell ⟨z.2,h.2⟩)):ℝ) ≤ 31 := by
      exact_mod_cast pattern_cap _ _
    have hs : (0:ℝ) ≤ scale := by norm_num [scale]
    nlinarith [mul_le_mul_of_nonneg_left hcap hs, show scale ≤ 501/500 by norm_num [scale]]
  · positivity

theorem eventually_half : ∀ᶠ k : ℕ in atTop,
    1 < (policy k).limit ∧ ∀ z ∈ board (6*k),
      0 ≤ weight k z ∧ weight k z*(policy k).limit ≤ 1/2 := by
  have hside : Tendsto (fun k : ℕ => 6*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6)
  have htail : Tendsto (fun k : ℕ => 4*(6*(k:ℝ))^(-margin)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < margin)).comp hside |>.const_mul 4
  have hK := (tendsto_rpow_atTop (by norm_num [margin] : 0 < 1-margin)).comp hside
  filter_upwards [eventually_gt_atTop 0,htail.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    (tendsto_atTop.1 hK 2)] with k hk hb htop
  rw [limit_value]
  change (2:ℝ) ≤ (6*(k:ℝ))^(1-margin) at htop
  refine ⟨by linarith, fun z _ => ⟨weight_nonneg k z,?_⟩⟩
  have hp : (0:ℝ) < 6*k := by positivity
  apply (mul_le_mul_of_nonneg_right (weight_cap k z) (Real.rpow_nonneg hp.le _)).trans
  rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_neg hp.le] at *
  apply le_of_lt (lt_of_eq_of_lt _ hb)
  field_simp

noncomputable def retired (k : ℕ) : ℝ :=
  (tree k).expect (fun o => phaseMass (policy k) (weight k) o .retired)
noncomputable def cancelled (k : ℕ) : ℝ :=
  (tree k).expect (fun o => cancelIndicator (policy k) o.history)

theorem actual_loss : ∀ᶠ k : ℕ in atTop,
    (541*scale/360)*(6*(k:ℝ))-(law k).mean ≤
      retired k + cancelled k*(2*(policy k).limit*((541*scale/360)*(6*(k:ℝ)))) := by
  filter_upwards [eventually_half,eventually_gt_atTop 0] with k hk hk'
  have hsmall : Small (policy k) (weight k) (6*k) :=
    ⟨hk.1,fun v hv => ⟨(hk.2 v hv).1,((hk.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have h := (paper_loss (policy k) (weight k) hsmall).trans
    (add_le_add_right (cancel_expect_le hk.1 hk.2) _)
  rw [board_mass k hk'] at h
  exact h

end Wavefront.SweepApplication
end Radial1505

/- SweepTails -/
namespace Radial1505
/-! The two remaining expectations suffice for the actual radial law
on the full sequence of boards of side 6k. -/
namespace Wavefront.SweepApplication
open JointScan JointScan.Paper Finset Filter
open scoped Topology

noncomputable def normalizedLoss (k : ℕ) : ℝ :=
  ((541*scale/360)*(6*(k:ℝ))-(law k).mean)/(6*(k:ℝ))

theorem eventually_loss_nonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ normalizedLoss k := by
  classical
  filter_upwards [eventually_half,eventually_gt_atTop 0] with k hk hk'
  apply div_nonneg _ (by positivity)
  rw [← board_mass k hk']
  let P := policy k
  have hsmall : Small P (weight k) (6*k) :=
    ⟨hk.1,fun v hv => ⟨(hk.2 v hv).1,((hk.2 v hv).2).trans_lt (by norm_num)⟩⟩
  change 0 ≤ _ - (boardLaw (compensatedRule _ _ _) _).mean
  rw [compensated_retirement_loss _ _ _ _ (denominator P _)]
  let T := tree k
  apply le_trans (le_of_eq (Tree.expect_const T 0).symm)
  apply expect_le_of_support
  intro o ho
  have hpath := path_of_support (paperRule P (weight k)) (radialOrder (6*k)) (initial (6*k)) o ho
  have hv := (terminal_coherent P (weight k) hsmall _ o hpath).valid
  apply sum_nonneg
  intro z _
  split_ifs
  · exact le_rfl
  · rw [weight_eq]
    exact mul_nonneg (Paper.weight_nonneg P z _ hv) (weight_nonneg k z)

theorem loss_tends_zero
    (hr : Tendsto (fun k : ℕ => retired k/(6*(k:ℝ))) atTop (𝓝 0))
    (hc : Tendsto (fun k => cancelled k*(policy k).limit) atTop (𝓝 0)) :
    Tendsto normalizedLoss atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ => retired k/(6*(k:ℝ)) +
      (cancelled k*(policy k).limit)*(2*(541*scale/360))) atTop (𝓝 0) := by
    simpa using hr.add (hc.mul_const (2*(541*scale/360)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop eventually_loss_nonneg
  filter_upwards [actual_loss,eventually_gt_atTop 0] with k h hk
  have hs : (0:ℝ) < 6*k := by positivity
  apply (div_le_div_of_nonneg_right h hs.le).trans_eq
  rw [add_div]
  field_simp

end Wavefront.SweepApplication
end Radial1505

/- JointScanLineMass -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

private def dx (v w : Point) := ((v.1:ℤ)-w.1).natAbs
private def dy (v w : Point) := ((v.2:ℤ)-w.2).natAbs

theorem height_positive {v w : Point} (hn : v ≠ w) : 0 < lineHeight v w := by
  have h : 0 < dx v w ∨ 0 < dy v w := by
    by_contra! h
    exact hn (Prod.ext (by dsimp [dx] at h;omega) (by dsimp [dy] at h;omega))
  apply Nat.div_pos
  · rcases h with hx|hy
    · exact (Nat.gcd_le_left _ hx).trans (le_max_left ..)
    · exact (Nat.gcd_le_right _ hy).trans (le_max_right ..)
  · exact Nat.gcd_pos_iff.mpr h

private def proj (v w a : Point) : ℕ := if dy v w ≤ dx v w then a.1 else a.2

private theorem projected_separation {v w a b : Point} (hn : v ≠ w) (hab : a ≠ b)
    (ha : col v w a) (hb : col v w b) :
    lineHeight v w ≤ ((proj v w a : ℤ)-proj v w b).natAbs := by
  have hdet : ((v.1:ℤ)-w.1)*((a.2:ℤ)-b.2) = ((v.2:ℤ)-w.2)*((a.1:ℤ)-b.1) := by
    unfold col at ha hb
    linear_combination hb-ha
  have hdetN : dx v w * dy a b = dy v w * dx a b := by
    simpa only [dx,dy,Int.natAbs_mul] using congrArg Int.natAbs hdet
  have hpos : 0 < dx v w ∨ 0 < dy v w := by
    by_contra! h; exact hn (Prod.ext (by dsimp [dx] at h;omega) (by dsimp [dy] at h;omega))
  have he := Mixed.carrier_height hn hab ha hb
  rw [← he]
  change max (dx a b) (dy a b) / _ ≤ _
  by_cases hx : dy v w ≤ dx v w
  · have h' : dy a b ≤ dx a b := by
      apply Nat.le_of_mul_le_mul_left (c := dx v w) _ (by omega)
      exact hdetN.le.trans (Nat.mul_le_mul_right _ hx)
    simp only [proj,ite_eq_left hx,max_eq_left h']
    exact Nat.div_le_self _ _
  · have h' : dx a b ≤ dy a b := by
      apply Nat.le_of_mul_le_mul_left (c := dy v w) _ (by omega)
      exact hdetN.ge.trans (Nat.mul_le_mul_right _ (le_of_not_ge hx))
    simp only [proj,ite_eq_right hx,max_eq_right h']
    exact Nat.div_le_self _ _

private theorem bucket_gap {x y h : ℕ} (hh : 0 < h) (he : x/h = y/h) :
    ((x:ℤ)-y).natAbs < h := by
  have hx := Nat.mod_add_div x h
  have hy := Nat.mod_add_div y h
  rw [he] at hx
  have hx' := Nat.mod_lt x hh
  have hy' := Nat.mod_lt y hh
  omega

theorem line_count {n : ℕ} (v w : Point) (hn : v ≠ w) :
    ((board n).filter (col v w)).card ≤ n / lineHeight v w + 1 := by
  let d := lineHeight v w
  let key (a : Point) := proj v w a / d
  have hf : Set.MapsTo key ((board n).filter (col v w)) (range (n / d + 1)) := by
    intro a ha
    have hg : a.1 < n ∧ a.2 < n := by simpa [board] using (mem_filter.mp ha).1
    apply mem_range.mpr
    have ht : proj v w a ≤ n := by unfold proj;split <;> omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ht)
  have hi : Set.InjOn key ((board n).filter (col v w)) := by
    intro a ha b hb he
    by_contra hn'
    have hs := projected_separation hn hn' (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact (bucket_gap (height_positive hn) he).not_ge hs
  simpa [d] using card_le_card_of_injOn key hf hi

theorem height_le_side {n : ℕ} (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n) :
    lineHeight v w ≤ n := by
  have h₁ : v.1 < n ∧ v.2 < n := by simpa [board] using hv
  have h₂ : w.1 < n ∧ w.2 < n := by simpa [board] using hw
  apply (Nat.div_le_self _ _).trans
  apply max_le <;> omega

theorem lineMass_tally {n : ℕ} (m : Point → ℝ) (v w : Point) (hn : v ≠ w)
    (u : ℝ) (hu : 0 ≤ u) (hm : ∀ x ∈ board n, m x ≤ u) :
    lineMass n m v w ≤ ((n : ℝ)/lineHeight v w + 1)*u := by
  classical
  have h₁ := Finset.sum_le_sum (s := (board n).filter (col v w))
    (fun x hx => hm x (mem_filter.mp hx).1)
  have h₂ : ((((board n).filter (col v w)).card : ℕ):ℝ) ≤
      ((n/lineHeight v w:ℕ):ℝ)+1 := by exact_mod_cast line_count (n:=n) v w hn
  have hh : 0 < (lineHeight v w:ℝ) := by exact_mod_cast height_positive hn
  have h₃ : ((n/lineHeight v w:ℕ):ℝ) ≤ (n:ℝ)/lineHeight v w := by
    apply (le_div_iff₀ hh).mpr; exact_mod_cast Nat.div_mul_le_self n (lineHeight v w)
  apply h₁.trans
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hu

end Wavefront.JointScan.Paper

namespace Wavefront.SweepApplication

open JointScan JointScan.Paper NoThreeInLineWavefront Finset
open scoped Classical

theorem sharp_weight_cap (k : ℕ) (z : Point) :
    weight k z ≤ (311/100)/(6*(k:ℝ)) := by
  unfold weight
  split_ifs with h
  · unfold siteMass
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hc : ((pattern (cell ⟨z.1,h.1⟩) (cell ⟨z.2,h.2⟩)):ℝ) ≤ 31 := by
      exact_mod_cast pattern_bound _ _
    have h' := mul_le_mul_of_nonneg_right (show scale ≤ 501/500 by norm_num [scale])
      (Nat.cast_nonneg (pattern (cell ⟨z.1,h.1⟩) (cell ⟨z.2,h.2⟩)) : (0:ℝ) ≤ _)
    linarith
  · positivity

theorem line_mass_height (k : ℕ) (hk : 0 < k) (v w : Point) (hv : v ∈ board (6*k))
    (hw : w ∈ board (6*k)) (hn : v ≠ w) :
    lineMass (6*k) (weight k) v w ≤ (311/50)/(lineHeight v w:ℝ) := by
  have hb := lineMass_tally (n:=6*k) (weight k) v w hn ((311/100)/(6*(k:ℝ)))
    (by positivity) (fun x _ => sharp_weight_cap k x)
  have hd : 0 < (lineHeight v w:ℝ) := by exact_mod_cast height_positive hn
  have hside : (lineHeight v w:ℝ) ≤ 6*(k:ℝ) := by exact_mod_cast height_le_side v w hv hw
  push_cast at hb
  apply hb.trans
  field_simp
  nlinarith

theorem long_line_mass (k : ℕ) (hk : 10 ≤ k) (v w : Point) (hn : v ≠ w)
    (hl : 3 < lineHeight v w) : lineMass (6*k) (weight k) v w ≤ 5/6 := by
  have hb := lineMass_tally (n:=6*k) (weight k) v w hn ((311/100)/(6*(k:ℝ)))
    (by positivity) (fun x _ => sharp_weight_cap k x)
  have hd : (4:ℝ) ≤ lineHeight v w := by exact_mod_cast hl
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hh := div_le_div_of_nonneg_left (show 0 ≤ 6*(k:ℝ) by positivity) (by norm_num : (0:ℝ)<4) hd
  push_cast at hb
  apply hb.trans
  apply (mul_le_mul_of_nonneg_right (add_le_add hh (le_refl (1:ℝ))) (by positivity)).trans
  have h₀ : (0:ℝ)<6*k := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ h₀).mpr
  linarith

private def zembed : Point ↪ ℤ × ℤ where
  toFun x := ((x.1:ℤ),(x.2:ℤ))
  inj' := by intro x y he; apply Prod.ext <;> [have := congrArg Prod.fst he; have := congrArg Prod.snd he] <;> simpa using this

theorem all_line_mass (k : ℕ) (hk : 0 < k) (v w : Point) (hn : v ≠ w) :
    lineMass (6*k) (weight k) v w < 199/100 := by
  let T := (board (6*k)).filter (col v w)
  let S := T.map zembed
  have hg (z : ℤ × ℤ) (hz : z ∈ S) : PrellbergAxis.inGrid (6*k) z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    have hh : x.1 < 6*k ∧ x.2 < 6*k := by simpa [board] using (mem_filter.mp hx).1
    change (0 ≤ (x.1:ℤ) ∧ (x.1:ℤ) < (6*k:ℕ)) ∧ (0 ≤ (x.2:ℤ) ∧ (x.2:ℤ) < (6*k:ℕ))
    exact ⟨⟨by positivity,by exact_mod_cast hh.1⟩,⟨by positivity,by exact_mod_cast hh.2⟩⟩
  have hc (z : ℤ × ℤ) (hz : z ∈ S) :
      ((zembed w).1-(zembed v).1)*(z.2-(zembed v).2) =
        ((zembed w).2-(zembed v).2)*(z.1-(zembed v).1) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_filter.mp hx).2
  have h := GridLines.determinant_line_capacity hk (s := scale) (by norm_num [scale])
    (by norm_num [scale]) (zembed v) (zembed w) (zembed.injective.ne hn) S hg hc
  let e : T ≃ S := Finset.equivMap _ _
  have he : (∑ x : T, weight k x.val) = ∑ z : S, let w := PrellbergAxis.gridSite z.val (hg _ z.property)
      siteMass scale k w.1 w.2 := by
    apply Fintype.sum_equiv e
    intro x
    have hx : x.val.1 < 6*k ∧ x.val.2 < 6*k := by simpa [board] using (mem_filter.mp x.property).1
    rw [weight,dite_eq_left hx]
    rfl
  change (∑ x ∈ T, weight k x) < _
  rw [← Finset.sum_attach T (fun x => weight k x)]
  exact he.trans_lt h

end Wavefront.SweepApplication
end Radial1505

/- JointScanRetirementRisk -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

/-- Sum of X_j p_i over earlier j<i<v on the same line through v.
The history is in reverse chronological order. -/
noncomputable def pairRiskCharge (v : Point) : Mixed.Fee := fun past x p =>
  if x ≠ v ∧ v ∉ past.map Visit.point then p * (occupation v x past : ℝ) else 0

noncomputable def riskAt (v : Point) (past : List Visit) : ℝ :=
  Mixed.total (pairRiskCharge v) past

noncomputable def shortCharge (H : ℕ) (v : Point) : Mixed.Fee := fun _ x p =>
  if x ≠ v ∧ lineHeight v x ≤ H then p else 0

noncomputable def shortAt (H : ℕ) (v : Point) (past : List Visit) : ℝ :=
  Mixed.total (shortCharge H v) past

private theorem single_upper (b : ℝ) (e : Visit) (β : ℝ) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : 0 ≤ e.chance ∧ e.chance ≤ β) (hβ : β < 1) :
    factor b e ≤ Real.exp (e.chance/(1-β)) := by
  have hp1 : 0 < 1-e.chance := by linarith [hp.2]
  have hh := mul_le_mul_of_nonneg_right hb.2 hp.1
  have hd : 0 < 1-b*e.chance := by linarith
  have hdiv : 1/(1-b*e.chance) ≤ (1:ℝ)/(1-e.chance) := by
    apply div_le_div_of_nonneg_left zero_le_one hp1; linarith
  have hf : factor b e ≤ 1/(1-e.chance) := by
    cases he : e.result with
    | skipped => simp only [factor,he]; apply (le_div_iff₀ hp1).mpr; linarith [hp.1]
    | failure => exact (show factor b e ≤ _ from by simpa [factor,he] using hdiv)
    | success =>
      apply le_trans _ hdiv
      simp only [factor,he]
      exact div_le_div_of_nonneg_right (by linarith [hb.1]) hd.le
  have heq : 1/(1-e.chance) = e.chance/(1-e.chance)+1 := by field_simp;ring
  have hm := div_le_div_of_nonneg_left hp.1 (sub_pos.mpr hβ) (by linarith [hp.2] : 1-β ≤ 1-e.chance)
  exact hf.trans (heq.le.trans ((add_le_add hm (le_refl 1)).trans (Real.add_one_le_exp _)))

private theorem update_upper {n : ℕ} (P : Policy) (v x : Point) (s : State n)
    (hco : Coherent P s) (hv : v ∈ board n) (p β : ℝ) (hp : 0 ≤ p ∧ p ≤ β) (hβ : β < 1)
    (d : Decision) :
    factor (coef P v s.history x (ledger P v s.history).phase) ⟨x,p,d⟩ ≤
      Real.exp ((shortCharge P.H v s.history x p + pairRiskCharge v s.history x p)/(1-β)) := by
  let b := coef P v s.history x (ledger P v s.history).phase
  have hshort : 0 ≤ shortCharge P.H v s.history x p := by
    unfold shortCharge;split_ifs <;> first | exact hp.1 | exact le_rfl
  have hlong : 0 ≤ pairRiskCharge v s.history x p := by
    unfold pairRiskCharge;split_ifs <;> first | exact mul_nonneg hp.1 (Nat.cast_nonneg _) | exact le_rfl
  by_cases hb : b = 0
  · change factor b _ ≤ _
    rw [hb,factor_zero]
    apply Real.one_le_exp; exact div_nonneg (add_nonneg hshort hlong) (sub_pos.mpr hβ).le
  · have hbn := hb
    dsimp only [b,coef] at hbn
    split_ifs at hbn with hguard hlive <;> try contradiction
    obtain ⟨hx,ht⟩ := not_or.mp hguard
    have hfuture : v ∉ s.history.map Visit.point :=
      fun z => hco.traced v hv z (Bool.eq_false_iff.mpr ht) hlive
    have hc : p ≤ shortCharge P.H v s.history x p + pairRiskCharge v s.history x p := by
      by_cases sh : lineHeight v x ≤ P.H
      · rw [shortCharge,ite_eq_left ⟨hx,sh⟩]
        exact le_add_of_nonneg_right hlong
      · have ho : occupied v x s.history := by
          by_contra hn
          simp [geom,hn,sh] at hbn
        have hn : 0 < occupation v x s.history := by
          obtain ⟨y,hy,hy'⟩ := ho
          exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hy'⟩⟩
        have hi : p ≤ p*(occupation v x s.history : ℝ) :=
          le_mul_of_one_le_right hp.1 (by exact_mod_cast hn)
        rw [pairRiskCharge,ite_eq_left ⟨hx,hfuture⟩]
        linarith
    exact (single_upper b ⟨x,p,d⟩ β (coef_bounds ..) hp hβ).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hc (sub_pos.mpr hβ).le))

/-- Pathwise inflation of the real escrowed weight with leading constant
1/(1-β), uniformly including a threshold-crossing trial. -/
theorem weight_le_risk {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (hv : v ∈ board n) (β : ℝ) (hβ : β < 1) (hsmall : Small P m n)
    (hm : ∀ x ∈ board n, m x*P.limit ≤ β) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (o : State n) (path : Path (paperRule P m) order (initial n) o) :
    (ledger P v o.history).weight ≤ Real.exp ((shortAt P.H v o.history+riskAt v o.history)/(1-β)) := by
  let B (h : List Visit) := Real.exp ((shortAt P.H v h + riskAt v h)/(1-β))
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hboard : ∀ x ∈ order, x ∈ board n) (hi : Coherent P s) (h₀ : (ledger P v s.history).weight ≤ B s.history) :
      (ledger P v o.history).weight ≤ B o.history := by
    induction path with
    | nil => exact h₀
    | @cons x tail s s' o step rest ih =>
      have hx := hboard x (List.mem_cons_self ..)
      have cb (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : paperRule P m s x = some p) :
          (ledger P v (⟨x,p.val,d⟩::s.history)).weight ≤ B (⟨x,p.val,d⟩::s.history) := by
        have hh := (trial_chance_le P m hsmall.1 (hsmall.2 x hx).1 hp).trans (hm x hx)
        have hinc := update_upper P v x s hi hv p.val β ⟨p.property.1,hh⟩ hβ d
        apply (mul_le_mul_of_nonneg_left hinc (weight_nonneg P v _ hi.valid)).trans
        apply (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
        rw [← Real.exp_add]
        congr 1
        simp only [shortAt,riskAt,Mixed.total,hd,ite_false]
        ring
      apply ih (fun y hy => hboard y (List.mem_cons_of_mem _ hy)) (coherent_step hsmall _ _ _ step hi)
      cases step with
      | skip => simpa [ledger,factor,B,shortAt,riskAt,Mixed.total] using h₀
      | failure p hp => exact cb p .failure (by decide) hp
      | success p hp _ => exact cb p .success (by decide) hp
  exact run order (initial n) o path hboard ⟨rfl,by simp [initial,valid],by simp [Traced,initial]⟩
    (by simp [initial,ledger,B,shortAt,riskAt,Mixed.total])

theorem retired_weight_ge (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .retired) : P.limit ≤ (ledger P v past).weight := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · simpa [ledger,coef,h,factor_zero] using ih h
    · assumption

theorem retired_risk_threshold {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (hv : v ∈ board n) (β : ℝ) (hβ : β < 1) (hsmall : Small P m n)
    (hm : ∀ x ∈ board n, m x*P.limit ≤ β) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (o : State n) (path : Path (paperRule P m) order (initial n) o)
    (hret : (ledger P v o.history).phase = .retired) :
    (1-β)*Real.log P.limit-shortAt P.H v o.history ≤ riskAt v o.history := by
  have h₀ := (retired_weight_ge P v _ hret).trans
    (weight_le_risk P m v hv β hβ hsmall hm order hboard o path)
  have h := (Real.log_le_iff_le_exp (by linarith [hsmall.1] : 0 < P.limit)).2 h₀
  have hh := (le_div_iff₀ (sub_pos.mpr hβ)).mp h
  linarith only [hh,show (1-β)*Real.log P.limit = Real.log P.limit*(1-β) from mul_comm ..]

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanShortLines -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

private def g (v x : Point) := Int.gcd ((v.1:ℤ)-x.1) ((v.2:ℤ)-x.2)

/-- Signed primitive direction. Opposite directions may be counted twice. -/
def prim (v x : Point) : ℤ × ℤ :=
  (((v.1:ℤ)-x.1)/(g v x:ℤ), ((v.2:ℤ)-x.2)/(g v x:ℤ))

private theorem prim_rep (v x : Point) :
    (prim v x).1 * (g v x:ℤ) = (v.1:ℤ)-x.1 ∧
    (prim v x).2 * (g v x:ℤ) = (v.2:ℤ)-x.2 :=
  ⟨Int.ediv_mul_cancel (Int.gcd_dvd_left ..),Int.ediv_mul_cancel (Int.gcd_dvd_right ..)⟩

theorem prim_bound {v x : Point} (hn : v ≠ x) :
    max (prim v x).1.natAbs (prim v x).2.natAbs = lineHeight v x := by
  have hg : 0 < g v x := by
    by_contra! h
    have hh : Int.gcd ((v.1:ℤ)-x.1) ((v.2:ℤ)-x.2) = 0 := Nat.eq_zero_of_le_zero h
    have he := Int.gcd_eq_zero_iff.mp hh
    exact hn (Prod.ext (by omega) (by omega))
  change _ = max ((v.1:ℤ)-x.1).natAbs ((v.2:ℤ)-x.2).natAbs / g v x
  nth_rw 1 [← (prim_rep v x).1,← (prim_rep v x).2]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_max_mul_right]
  exact (Nat.mul_div_cancel _ hg).symm

theorem col_of_prim {v x w : Point} (h : prim v x = prim v w) : col v w x := by
  have hx := prim_rep v x
  rw [h] at hx
  have hw := prim_rep v w
  unfold col
  have hh : ((v.1:ℤ)-w.1)*((v.2:ℤ)-x.2) = ((v.2:ℤ)-w.2)*((v.1:ℤ)-x.1) := by
    rw [←hw.1,←hw.2,←hx.1,←hx.2];ring
  linear_combination hh

/-- At any cutoff D, the low-height sites through v are covered by at most
(2D+1)^2 carriers, each represented by two actual grid sites. -/
theorem small_cover (n H : ℕ) (v : Point) : ∃ A : Finset Point,
    A ⊆ board n ∧ (∀ w ∈ A, w ≠ v) ∧ A.card ≤ (2*H+1)^2 ∧
    ∀ x ∈ board n, x ≠ v → lineHeight v x ≤ H → ∃ w ∈ A, col v w x := by
  classical
  let S := (board n).filter (fun x => x ≠ v ∧ lineHeight v x ≤ H)
  let D := S.image (prim v)
  let R := Finset.Icc (-(H:ℤ)) (H:ℤ)
  have hD : D ⊆ R ×ˢ R := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have hp := prim_bound (mem_filter.mp hx).2.1.symm
    have hr := (mem_filter.mp hx).2.2
    have ht : max (prim v x).1.natAbs (prim v x).2.natAbs ≤ H := hp.le.trans hr
    simp only [mem_product,R,mem_Icc]
    omega
  let rep (d : ℤ × ℤ) := if h : d ∈ D then (Finset.mem_image.mp h).choose else v
  have hre (d) (hd : d ∈ D) : rep d ∈ S ∧ prim v (rep d) = d := by
    simpa [rep,hd] using (Finset.mem_image.mp hd).choose_spec
  refine ⟨D.image rep,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (hre d hd).1).1
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (hre d hd).1).2.1
  · calc
      _ ≤ D.card := card_image_le
      _ ≤ (R ×ˢ R).card := card_le_card hD
      _ = _ := by
        have hr : R.card = 2*H+1 := by simp [R,Int.card_Icc];omega
        rw [card_product,hr,pow_two]
  · intro x hx hn hh
    have hd : prim v x ∈ D := mem_image_of_mem _ (mem_filter.mpr ⟨hx,hn,hh⟩)
    exact ⟨rep (prim v x),mem_image_of_mem _ hd,col_of_prim (hre _ hd).2.symm⟩

private theorem short_le_sum {n H : ℕ} (v : Point) (A : Finset Point)
    (hcover : ∀ x ∈ board n, x ≠ v → lineHeight v x ≤ H → ∃ w ∈ A, col v w x)
    (past : List Visit) (hb : ∀ e ∈ past, e.point ∈ board n) (hp : valid past) :
    shortAt H v past ≤ ∑ w ∈ A, Mixed.total (Mixed.lineChance v w) past := by
  classical
  induction past with
  | nil => simp [shortAt,Mixed.total]
  | cons e past ih =>
    have ii := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi)) ((valid_cons _ _).mp hp).2
    have hpos := (hp e (List.mem_cons_self ..)).1
    have hnn (w) (_ : w ∈ A) : 0 ≤ Mixed.lineChance v w past e.point e.chance := by
      unfold Mixed.lineChance;split <;> first | exact hpos | exact le_rfl
    by_cases hsk : e.result = .skipped
    · simpa only [shortAt,Mixed.total,hsk,ite_true,add_zero] using ii
    · have hi : shortCharge H v past e.point e.chance ≤ ∑ w ∈ A, Mixed.lineChance v w past e.point e.chance := by
        unfold shortCharge
        split
        next h =>
          obtain ⟨w,hw,hcol⟩ := hcover _ (hb _ (List.mem_cons_self ..)) h.1 h.2
          simpa only [Mixed.lineChance,ite_eq_left hcol] using Finset.single_le_sum hnn hw
        next => exact sum_nonneg hnn
      simpa only [shortAt,Mixed.total,hsk,ite_false,sum_add_distrib] using add_le_add ii hi

theorem short_budget {n H : ℕ} (v : Point) (past : List Visit)
    (hb : ∀ e ∈ past, e.point ∈ board n) (hp : valid past)
    (B : ℝ) (hB : 0 ≤ B)
    (hline : ∀ w ∈ board n, v ≠ w → Mixed.total (Mixed.lineChance v w) past ≤ B) :
    shortAt H v past ≤ ((2*H+1)^2:ℕ)*B := by
  obtain ⟨A,hA,hne,hcard,hcover⟩ := small_cover n H v
  apply (short_le_sum v A hcover past hb hp).trans
  have hs := sum_le_sum (fun w hw => hline w (hA hw) (hne _ hw).symm)
  simp only [sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB)

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanActualRisk -/
namespace Radial1505
namespace Wavefront.SweepApplication

open JointScan JointScan.Paper Finset Filter
open scoped Topology

noncomputable def trialCap (k : ℕ) : ℝ := 4*(6*(k:ℝ))^(-margin)
noncomputable def logSide (k : ℕ) : ℝ := Real.log (6*(k:ℝ))
noncomputable def retirementThreshold (k : ℕ) : ℝ :=
  (1-trialCap k)*(1-margin)-58800/logSide k

theorem logSide_atTop : Tendsto logSide atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6))

theorem trialCap_zero : Tendsto trialCap atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 4*(6*(k:ℝ))^(-margin)) atTop (𝓝 0)
  have h := (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < margin)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6))
  simpa using h.const_mul 4

theorem trialCap_covers (k : ℕ) (hk : 0 < k) (v : Point) :
    weight k v * (policy k).limit ≤ trialCap k := by
  have hp : (0:ℝ) < 6*k := by positivity
  rw [limit_value]
  apply (mul_le_mul_of_nonneg_right (weight_cap k v) (Real.rpow_nonneg hp.le _)).trans_eq
  rw [trialCap,Real.rpow_sub hp,Real.rpow_one,Real.rpow_neg hp.le]
  field_simp

theorem threshold_limit : Tendsto retirementThreshold atTop (𝓝 (1-margin)) := by
  change Tendsto (fun k => (1-trialCap k)*(1-margin)-58800/logSide k) atTop (𝓝 (1-margin))
  have hinv := tendsto_inv_atTop_zero.comp logSide_atTop
  have h1 := ((tendsto_const_nhds (x := (1:ℝ))).sub trialCap_zero).mul_const (1-margin)
  simpa [div_eq_mul_inv,Function.comp_def] using h1.sub (hinv.const_mul 58800)

private theorem actual_params : ∀ᶠ k : ℕ in atTop,
    10 ≤ k ∧ 0 < logSide k ∧ 1/logSide k ≤ 1/200 ∧ 1 < (policy k).limit ∧
      0 ≤ trialCap k ∧ trialCap k ≤ 1/2 ∧ Small (policy k) (weight k) (6*k) := by
  filter_upwards [eventually_half,eventually_ge_atTop 10,(tendsto_atTop.1 logSide_atTop 200),
      trialCap_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with k hK hk hlog hcap
  refine ⟨hk,by linarith,(div_le_div_of_nonneg_left zero_le_one (by norm_num) hlog),hK.1,
    by unfold trialCap;positivity,hcap,hK.1,fun v hv => ⟨(hK.2 v hv).1,((hK.2 v hv).2).trans_lt (by norm_num)⟩⟩

/-- In the actual pattern the denominator margin can be 1/200 throughout.
Both a height-sensitive budget and a uniform budget are available. -/
theorem eventual_line_budget : ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k), ∀ w ∈ board (6*k),
    v ≠ w → ∀ o : State (6*k), Path (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o →
      Mixed.total (Mixed.lineChance v w) o.history ≤
        400*((311/50)/(lineHeight v w:ℝ)+1/logSide k+2*trialCap k) ∧
      Mixed.total (Mixed.lineChance v w) o.history ≤ 1200 := by
  filter_upwards [actual_params] with k hk
  obtain ⟨h10,hlog,hrecip,hK,hcap0,hcap,hsmall⟩ := hk
  intro v hv w hw hn o hpath
  have hk' : 0 < k := by omega
  have hs := all_line_mass k hk' v w hn
  have hu := line_mass_height k hk' v w hv hw hn
  have he : Real.log ((6*k:ℕ):ℝ) = logSide k := by simp [logSide]
  have hC : 0 ≤ lineMass (6*k) (weight k) v w + 1/Real.log ((6*k:ℕ):ℝ) := by
    rw [he]; apply add_nonneg _ (by positivity)
    apply Finset.sum_nonneg;exact fun x _ => weight_nonneg k x
  have hh := line_chance_budget margin (weight k) v w hv hw hn (1/200) (trialCap k)
    (by norm_num) ⟨hcap0,hcap⟩ hC (fun _ => by rw [he];linarith)
    (fun h => by rw [he];linarith [long_line_mass k h10 v w hn h]) hK
    (fun x _ => ⟨weight_nonneg k x,trialCap_covers k hk' x⟩) (radialOrder (6*k))
    (fun x hh => by simpa [board] using (mem_radialOrder _ _).mp hh) o hpath
  rw [he] at hh
  norm_num only at hh
  constructor <;> linarith

/-- Equation (8) on the real radial board scan, with no unspecified
geometric, stochastic or O(1) constants. -/
theorem retirement_threshold_actual : ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k), ∀ o : State (6*k),
    Path (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o →
    (ledger (policy k) v o.history).phase = .retired →
      retirementThreshold k * logSide k ≤ riskAt v o.history := by
  filter_upwards [actual_params,eventual_line_budget] with k hp hlines
  obtain ⟨h10,hlog,_,hK,hβ₀,hβ,hsmall⟩ := hp
  have hbd (x : Point) (hx : x ∈ radialOrder (6*k)) : x ∈ board (6*k) := by
    simpa [board] using (mem_radialOrder _ _).mp hx
  intro v hv o hpath hret
  have hb (e : Visit) (he : e ∈ o.history) : e.point ∈ board (6*k) := by
    have h := List.mem_map_of_mem (f:=Visit.point) he
    rw [hpath.history_points] at h
    exact hbd _ (by simpa [initial] using h)
  have hvalid := (terminal_coherent (policy k) (weight k) hsmall _ o hpath).valid
  have hs := short_budget (H:=3) v o.history hb hvalid 1200 (by norm_num)
    (fun w hw hn => (hlines v hv w hw hn o hpath).2)
  norm_num only at hs
  have hr := retired_risk_threshold (policy k) (weight k) v hv (trialCap k) (by linarith) hsmall
    (fun x _ => trialCap_covers k (by omega) x) _ hbd o hpath hret
  change (1-trialCap k)*Real.log (policy k).limit-shortAt 3 v o.history ≤ _ at hr
  rw [limit_value,Real.log_rpow (by positivity : 0 < 6*(k:ℝ))] at hr
  have he : retirementThreshold k*logSide k =
      (1-trialCap k)*((1-margin)*logSide k)-58800 := by
    unfold retirementThreshold
    field_simp
  rw [he]
  change (1-trialCap k)*((1-margin)*logSide k)-shortAt 3 v o.history ≤ _ at hr
  linarith

end Wavefront.SweepApplication
end Radial1505

/- JointScanRetirementTail -/
namespace Radial1505
namespace Wavefront.SweepApplication

open JointScan JointScan.Paper Finset Filter
open scoped Topology

noncomputable def retiredUnit (k : ℕ) (v : Point) (o : State (6*k)) : ℝ :=
  if (ledger (policy k) v o.history).phase = .retired then (ledger (policy k) v o.history).weight else 0

def RiskMoments : Prop :=
  ∀ r : ℕ, 0 < r → ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k),
    (tree k).expect (fun o => (ledger (policy k) v o.history).weight * (riskAt v o.history)^r) ≤
      ((1-2*margin)*logSide k)^r + d*(logSide k)^r

private theorem risk_nonneg (v : Point) (past : List Visit) (h : valid past) : 0 ≤ riskAt v past := by
  induction past with
  | nil => exact le_rfl
  | cons e past ih =>
    apply add_nonneg (ih ((valid_cons _ _).mp h).2)
    split
    · exact le_rfl
    · unfold pairRiskCharge;split
      · exact mul_nonneg (h e (List.mem_cons_self ..)).1 (Nat.cast_nonneg _)
      · exact le_rfl

/-- Every fixed-order raw bound (9) is on the real joint law.
The exponent depends only on the requested precision, not on v or k. -/
theorem uniform_retirement_of_risk_moments (hmom : RiskMoments) (e : ℝ) (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k), 0 ≤ (tree k).expect (retiredUnit k v) ∧
      (tree k).expect (retiredUnit k v) < e := by
  classical
  let a := 1-2*margin
  let c := 1-3*margin/2
  have ha : 0 ≤ a := by norm_num [a,margin]
  have hc : 0 < c := by norm_num [c,margin]
  have hac : a < c := by norm_num [a,c,margin]
  have hcb : c < 1-margin := by norm_num [c,margin]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hc.le) ((div_lt_one hc).mpr hac)
  obtain ⟨r,hr,hre⟩ := ((eventually_gt_atTop 0).and (hpow.eventually_lt_const he)).exists
  rw [div_pow] at hre
  have hgap := (div_lt_iff₀ (pow_pos hc r)).mp hre
  let d := (e*c^r-a^r)/2
  have hd : 0 < d := by dsimp [d];linarith
  filter_upwards [hmom r hr d hd,retirement_threshold_actual,threshold_limit.eventually_const_lt hcb,
      (tendsto_atTop.1 logSide_atTop 1),eventually_half] with k hm hret hth hl hhalf
  have hL : 0 < logSide k := by linarith
  have hsmall : Small (policy k) (weight k) (6*k) :=
    ⟨hhalf.1,fun v hv => ⟨(hhalf.2 v hv).1,((hhalf.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have path (o : State (6*k)) (ho : o ∈ (tree k).support id) :=
    path_of_support (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o ho
  intro v hv
  have hM := hm v hv
  have h0 : 0 ≤ (tree k).expect (retiredUnit k v) := by
    rw [← Tree.expect_const (tree k) 0]
    apply expect_le_of_support
    intro o ho
    have hh := (terminal_coherent (policy k) (weight k) hsmall _ o (path o ho)).valid
    unfold retiredUnit;split <;> first | exact Paper.weight_nonneg _ _ _ hh | exact le_rfl
  refine ⟨h0,?_⟩
  have hMk : (tree k).expect (retiredUnit k v) * (c*logSide k)^r ≤
      (tree k).expect (fun o => (ledger (policy k) v o.history).weight * (riskAt v o.history)^r) := by
    rw [←Tree.expect_scale]
    apply expect_le_of_support
    intro o ho
    have hp := path o ho
    have hg := (terminal_coherent (policy k) (weight k) hsmall _ o hp).valid
    have hZ := Paper.weight_nonneg (policy k) v o.history hg
    unfold retiredUnit
    split
    next hh =>
      have hh' := (mul_le_mul_of_nonneg_right hth.le hL.le).trans (hret v hv o hp hh)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc.le hL.le) hh' r) hZ
    next => simpa only [zero_mul] using mul_nonneg hZ (pow_nonneg (risk_nonneg v _ hg) r)
  have hlarge := hMk.trans hM
  change _ ≤ (a*logSide k)^r+d*(logSide k)^r at hlarge
  rw [mul_pow,mul_pow,←add_mul,←mul_assoc] at hlarge
  have hcancel := (mul_le_mul_iff_left₀ (pow_pos hL r)).mp hlarge
  apply (mul_lt_mul_iff_left₀ (pow_pos hc r)).mp
  dsimp [d] at hcancel
  linarith

theorem retired_sum (k : ℕ) :
    retired k = ∑ v ∈ board (6*k), (tree k).expect (retiredUnit k v) * weight k v := by
  unfold retired phaseMass
  have he (o : State (6*k)) : (∑ v ∈ board (6*k),
      (if (ledger (policy k) v o.history).phase = .retired then
        (ledger (policy k) v o.history).weight * weight k v else 0)) =
      ∑ v ∈ board (6*k), retiredUnit k v o * weight k v := by
    apply sum_congr rfl
    intro v _
    simp [retiredUnit,ite_mul]
  simp_rw [he,Tree.expect_sum,Tree.expect_scale]

theorem retired_tends_zero_of_risk_moments (hmom : RiskMoments) :
    Tendsto (fun k : ℕ => retired k / (6*(k:ℝ))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [uniform_retirement_of_risk_moments hmom 1 (by norm_num)] with k h
    exact hl.trans_le (div_nonneg (by
      rw [retired_sum]
      exact sum_nonneg fun v hv => mul_nonneg (h v hv).1 (weight_nonneg k v)) (by positivity))
  · intro e he
    filter_upwards [uniform_retirement_of_risk_moments hmom (e/2) (by linarith),
      eventually_gt_atTop 0] with k h hk
    have hs := sum_le_sum (fun v hv => mul_le_mul_of_nonneg_right (h v hv).2.le (weight_nonneg k v))
    rw [←retired_sum,←mul_sum,board_mass k hk] at hs
    apply (div_lt_iff₀ (by positivity : 0<6*(k:ℝ))).mpr
    apply hs.trans_lt
    rw [←mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by positivity)
    norm_num [scale]
    linarith

end Wavefront.SweepApplication
end Radial1505
