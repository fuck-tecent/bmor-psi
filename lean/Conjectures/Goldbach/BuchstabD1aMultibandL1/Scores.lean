import Conjectures.Goldbach.BuchstabD1aMultibandL1.Tight
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Caps
open Filter Finset WangSieve
open scoped Classical
namespace PM.Grid
private theorem card_far2 (N m : ℕ) (hN : 2 ≤ N) :
    (ordered N m (9/100) (31/200) (25/128) (29/125)).card =
    (interval N m (25/128) (29/125) ×ˢ interval N m (9/100) (31/200)).card := by
  have h : ordered N m (9/100) (31/200) (25/128) (29/125) =
      interval N m (9/100) (31/200) ×ˢ interval N m (25/128) (29/125) := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have hlt : (z.1 : ℝ) < (N : ℝ) ^ (31/200 : ℝ) := (mem_filter.mp h1).2.2
    have hle : (N : ℝ) ^ (25/128 : ℝ) ≤ (z.2 : ℝ) := (mem_filter.mp h2).2.1
    exact Nat.cast_lt.mp (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)).trans hle))
  rw [h, card_product, card_product, Nat.mul_comm]

private theorem lower_of_mesh2 {r : Mesh} {a A b B v : ℝ}
    (hr : r.Inside a A b B) {w : ℕ → ℕ → ℝ}
    (hw : ∀ N m : ℕ, 2 ≤ N → ((ordered N m a A b B).card : ℝ) = w N m)
    (hv : v ≤ 0.9988 * ((r.total : ℝ)/Q)) :
    lowerLimit v (normalized w) := by
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [mesh_lower hr, eventually_ge_atTop 2] with N hn hN he
  refine (sub_le_self _ hε.le).trans (hv.trans ((hn he).trans ?_))
  simp only [whole,normalized,fun m => hw N m hN,le_refl]

theorem dense_aa :
    lowerLimit 1.763788
      (normalized fun N m => (((interval N m (9/100) (31/200)).powersetCard 2).card : ℝ)) := by
  refine lower_of_mesh2 (r:=tightAA) (a:=9/100) (A:=31/200) (b:=9/100) (B:=31/200)
    ?_ (fun N m _ => by rw [card_same]) ?_
  · constructor <;> norm_num [tightAA,Mesh.x,Mesh.y,M,K]
  · rw [tightAA_total]
    norm_num [Q]

theorem dense_ab :
    lowerLimit 1.388647
      (normalized fun N m => ((interval N m (31/200) (25/128) ×ˢ interval N m (9/100) (31/200)).card : ℝ)) := by
  refine lower_of_mesh2 (r:=ab) (a:=9/100) (A:=31/200) (b:=31/200) (B:=25/128)
    ?_ (fun N m _ => by rw [card_sep]) ?_
  · constructor <;> norm_num [ab,Mesh.x,Mesh.y,M,K]
  · rw [ab_total]
    norm_num [Q]

theorem dense_ac :
    lowerLimit 0.745244
      (normalized fun N m => ((interval N m (25/128) (29/125) ×ˢ interval N m (9/100) (31/200)).card : ℝ)) := by
  refine lower_of_mesh2 (r:=tightAC) (a:=9/100) (A:=31/200) (b:=25/128) (B:=29/125)
    ?_ (fun N m hN => by rw [card_far2 N m hN]) ?_
  · constructor <;> norm_num [tightAC,Mesh.x,Mesh.y,M,K]
  · rw [tightAC_total]
    norm_num [Q]

end PM.Grid
open Conjectures.Goldbach
namespace Wedge717
set_option maxHeartbeats 1400000 in
theorem adaptive_score (cv : Adaptive.Coverage) : ∀ᶠ N : ℕ in atTop, Even N →
    34.708199 ≤ (∑ p ∈ inputs N, score N (N-p)) / WangSieve.H N := by
  have he : (0:ℝ) < 0.0000001 := by norm_num
  obtain ⟨i,hi⟩ := PortWangSieveS1BaseCountLowerPremise _ he


  obtain ⟨l,hl⟩ := PortWangSieveSbbSameBandPairLowerPremise _ he

  obtain ⟨r,hr⟩ := PM.Grid.dense_aa _ he
  obtain ⟨s,hs⟩ := PM.Grid.dense_ab _ he
  obtain ⟨t,ht⟩ := PM.Grid.dense_ac _ he
  filter_upwards [eventually_ge_atTop i,Adaptive.URows.cap cv,Adaptive.CRows.cap cv,
    eventually_ge_atTop l,eventually_ge_atTop r,eventually_ge_atTop s,eventually_ge_atTop t,
    Adaptive.DRows.cap cv] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hev
  rw [score_eq]
  have hi' : 12.475796 ≤ weigh N (fun _ _ => 1) := le_trans (by norm_num) (hi N h₁ hev)
  have hj' : weigh N (fun n m => (U n m).card) ≤ 9.703573 := h₂ hev
  have hk' : weigh N (fun n m => (C n m).card) ≤ 2.197713 := h₃ hev
  have hl' : 0.228061 ≤ weigh N (fun n m => ((B n m).powersetCard 2).card) :=
    le_trans (by norm_num) (hl N h₄ hev)
  have hr' : 1.763787 ≤ weigh N (fun n m => ((A n m).powersetCard 2).card) :=
    le_trans (by norm_num) (hr N h₅ hev)
  have hs' : 1.388646 ≤ weigh N (fun n m => ((B n m) ×ˢ (A n m)).card) :=
    le_trans (by norm_num) (hs N h₆ hev)
  have ht' : 0.745243 ≤ weigh N (fun n m => ((C n m) ×ˢ (A n m)).card) :=
    le_trans (by norm_num) (ht N h₇ hev)
  linarith only [hi',hj',hk',hl',hr',hs',ht',h₈ hev]

end Wedge717
