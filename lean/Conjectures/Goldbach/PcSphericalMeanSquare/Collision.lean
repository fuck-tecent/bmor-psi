import Conjectures.Goldbach.PcSphericalMeanSquare.Marks

namespace SphMS.SpherePC
noncomputable section
open Finset Function UniformPC CarryGap

def budget (M x : ℝ) := 8*x*M + (8*x)^9
theorem budget_nn {M x : ℝ} (hm : 0 < M) (hx : 0 ≤ x) : 0 ≤ budget M x := by
  unfold budget; positivity

def bill (h : ℕ) (N : ℤ) : ℝ := if N = 0 then (h:ℝ)^8 else sing N ^ 4
theorem bill_nn (h N) : 0 ≤ bill h N := by unfold bill; split <;> positivity

namespace Cfg
variable {h : ℕ} (a : Cfg h) {A : Finset (Fin h)} {σ : Fin h → ℤ}

def charge (A : Finset (Fin h)) (σ r z s) :=
  if (a.check A).val r z ≠ 0 ∧ (a.check A).val s z ≠ 0
    then bill h (a.gap A σ r s) else 0

theorem charge_nn (A σ r z s) : 0 ≤ a.charge A σ r z s := by
  unfold charge; split; exact bill_nn _ _; exact le_rfl

theorem charge_avg (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    {B : ℕ} {M : ℝ} (hc : Suitable a.b a.d a.K B) (hm : Prices B M)
    (hm0 : 0 < M) (hh : 1 ≤ h) (ha : h ≤ 1000000*(A ∩ a.J).card)
    {r} (hr : r ∈ grid a.mdl.plans) (z) :
    av a.mdl.plans (a.mdl.post A z) (a.charge A σ r z) ≤ budget M (a.p*h) := by
  have hp := a.hp
  by_cases hkr : (a.check A).val r z ≠ 0
  swap
  · unfold charge
    simp only [hkr,false_and,ite_false,av_const (a.mdl.postW_sum A z)]
    exact budget_nn hm0 (by positivity)
  let w := a.mdl.post A z
  have hn := a.mdl.post_nn A z
  have hw := a.mdl.post_one A z
  let H := fun s => if (a.check A).val s z ≠ 0 then sing (a.gap A σ r s)^4 else 0
  let D := fun s => if a.gap A σ r s = 0 then (1:ℝ) else 0
  have off : av a.mdl.plans w H ≤ 8*(a.p*h)*M := by
    refine a.marked_price (a.gap_shift A hs hr) hc hm hh ha (a.clear z)
      hn hw (fun i hi => a.post_fee hi) ?_ ?_
    · intro s _
      unfold H
      split; exact le_rfl; positivity
    · intro s _ hg
      have hks : (a.check A).val s z ≠ 0 := by
        by_contra he
        simp [H,he] at hg
      obtain ⟨V,hv,hV⟩ := a.common hks
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
      exact ⟨i,hV i hi⟩
  have diag : av a.mdl.plans w D ≤ (8*a.p)^9 := by
    obtain ⟨V,hv,hV⟩ := a.common hkr
    rw [← hv]
    refine av_agree (fun i u _ => hn i u) hw hr (by positivity) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hai,hci,hne⟩ := hV i hi
      refine (a.post_fee hai hci _ (mem.mp hr i) hne).trans ?_
      have hk : (1:ℝ) ≤ a.K := by exact_mod_cast a.hk
      exact (mul_le_of_le_one_right (by positivity)
        (single_le_one (hn i) (hw i) (show a.o i ∈ _ from a.mdl.center_mem i))).trans
        (div_le_self (by positivity) hk)
    · intro s _
      unfold D; split <;> norm_num
    · intro s hs' hd i hi
      have he : a.gap A σ r s = 0 := by
        by_contra he; simp [D,he] at hd
      exact a.gap_zero hs hr hs' he i (mem_inter.mp (hV i hi).1).1
  have hdiag : (h:ℝ)^8 * av a.mdl.plans w D ≤ (8*(a.p*h))^9 := by
    refine (mul_le_mul_of_nonneg_left diag (by positivity)).trans ?_
    rw [← mul_assoc,mul_pow (8*a.p) (h:ℝ),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr hh) (by decide)) (by positivity)
  refine le_trans ?_ (add_le_add off hdiag)
  rw [← av_mul,← av_add]
  refine av_le (a.mdl.postW_nn A z) fun s _ => ?_
  unfold charge H D bill
  split_ifs <;> simp_all only [and_self,not_true_eq_false,true_and,mul_one,mul_zero,add_zero,
    le_refl,zero_add] <;> first | positivity | exact le_add_of_nonneg_left (by positivity) | tauto

theorem fixed_plan {r} (hw : wt a.mdl.prob r ≠ 0) (i) (hi : i ∉ a.J) :
    r i = a.o i := by
  by_contra he
  exact wt_ne hw i (by simp [Model.prob,mdl,hi,he])

theorem fixed_post {z s} (hw : wt (a.mdl.post A z) s ≠ 0) (i) (hi : i ∉ a.J) :
    s i = a.o i := by
  by_contra he
  exact wt_ne hw i (by simp [Model.post,Model.prob,mdl,hi,he])

theorem post_support {r z s} (hr : r ∈ grid a.mdl.plans)
    (hw : wt a.mdl.prob r ≠ 0) (hz : z ∈ grid (a.mdl.pairs r)) (hs : s ∈ grid a.mdl.plans)
    (hv : wt (a.mdl.post A z) s ≠ 0) (i) (hi : i ∈ A) :
    z i ∈ a.mdl.pairs s i := by
  have he : a.mdl.edge i (r i) (z i) ≠ 0 := by
    rw [Model.edge,ite_eq_left (((a.mdl.s i).mem_sqr _ _).mp (mem.mp hz i))]
    exact div_ne_zero (wt_ne hw i) (pow_ne_zero _ ((a.mdl.s i).m_pos (a.valid hr i)).ne')
  have hm : 0 < a.mdl.mu i (z i) := lt_of_lt_of_le
    (lt_of_le_of_ne (a.mdl.edge_nn ..) (Ne.symm he))
    (single_le_sum (f := fun j => a.mdl.edge i j (z i)) (fun _ _ => a.mdl.edge_nn ..)
      (mem.mp hr i))
  have ht := mul_ne_zero hm.ne' (wt_ne hv i)
  rw [a.mdl.post_mul z hi (mem.mp hs i),Model.eW,Model.edge] at ht
  by_contra hn
  exact ht (ite_eq_right (fun ho => hn (((a.mdl.s i).mem_sqr _ _).mpr ho)))

end Cfg
end
end SphMS.SpherePC
