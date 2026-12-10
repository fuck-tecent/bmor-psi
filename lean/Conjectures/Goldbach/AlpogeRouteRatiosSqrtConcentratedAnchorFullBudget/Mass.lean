import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Invert
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Weights
namespace ConcAnchorBudget
open ConcAnchorShift
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux
noncomputable section

def dom (N : ℕ) (p : ℕ × ℕ) := (scale N*4*decay p.1)*row N p.1 p.2
def cap (N : ℕ) := scale N*12*(2*(N:ℝ)*(600+N.divisors.card))

lemma dom_sum {N : ℕ} (hN : 0<N) : Summable (dom N) ∧ ∑' p, dom N p ≤ cap N := by
  let g (m : ℕ) := scale N*4*decay m
  have hs := scale_nonneg hN
  have hd (m : ℕ) : 0 ≤ decay m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg (m : ℕ) : 0 ≤ g m := mul_nonneg (by positivity) (hd _)
  have hr (m n : ℕ) : 0 ≤ row N m n := mul_nonneg (major_nonneg _ _ _) (ee_pos _ _ _).le
  have hgs : Summable g := decay_sum.1.mul_left (scale N*4)
  have hgl : ∑' m, g m ≤ scale N*12 := by
    dsimp only [g]
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left decay_sum.2 (by positivity : 0 ≤ scale N*4)).trans_eq (by ring)
  apply pair_bound (dom N) g (row N) (scale N*12) _ (by positivity)
    (fun p => mul_nonneg (hg _) (hr _ _)) hg hr hgs hgl
    (fun m => (row_sum hN m).1) (fun m _ => (row_sum hN m).2)
  exact fun _ _ => le_rfl

lemma point_dom {N : ℕ} (hN : 0<N) (m n : ℕ) {η β : ℝ} (he : η≤1/16) (hb : 0≤β)
    {z : ℂ} (hz : ‖z‖ ≤ major N m n) :
    ‖(shiftWeight N (m,n) (5/2-η) β:ℂ)*z‖ ≤ dom N (m,n) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs := scale_nonneg hN
  have hd : 0≤decay m := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hee := (ee_pos 1 N n).le
  apply (mul_le_mul (weight_le hN m n he hb) hz (norm_nonneg _) (by positivity)).trans_eq
  dsimp only [dom,row]; ring

lemma bound_by {f : ℕ×ℕ → ℂ} {g : ℕ×ℕ → ℝ} {B : ℝ} (hs : Summable g) (ht : ∑' p,g p ≤ B)
    (hp : ∀ p, ‖f p‖ ≤ g p) : ‖∑' p,f p‖ ≤ B := by
  have hf := Summable.of_nonneg_of_le (fun p => norm_nonneg (f p)) hp hs
  exact (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hp hs).trans ht)

lemma left_mass {N : ℕ} (hN : 0<N) {η β : ℝ} (he : η≤1/16) (hb : 0≤β) :
    ‖mass N (5/2-η) β‖ ≤ cap N := by
  apply bound_by (dom_sum hN).1 (dom_sum hN).2
  exact fun p => point_dom hN p.1 p.2 he hb (proj_le hN p.1 p.2)

lemma right_mass {N : ℕ} (hN : 0<N) {η β : ℝ} (he : η≤1/16) (hb : 0≤β) :
    ‖mass N β (5/2-η)‖ ≤ cap N := by
  let e := Equiv.prodComm ℕ ℕ
  have hs : Summable (fun p => dom N (e p)) := e.summable_iff.mpr (dom_sum hN).1
  have ht : (∑' p, dom N (e p)) ≤ cap N := (e.tsum_eq (dom N)).le.trans (dom_sum hN).2
  apply bound_by hs ht
  rintro ⟨m,n⟩
  rw [swap N m n]
  exact point_dom hN n m he hb ((proj_le hN m n).trans_eq (major_comm N m n))

end
end ConcAnchorBudget
