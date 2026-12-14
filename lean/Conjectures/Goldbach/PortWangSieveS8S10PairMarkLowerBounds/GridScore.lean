import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridLog
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridFees
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.FeeFinal
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CellBound

/-!
Transfer the integer lower sums to normalized counts. The downward rounding
argument adapts the Goldbach-Proofs contributors' MainGrid in
PortWangSieveSbbSameBandPairLowerPremise (Apache-2.0).
-/

open Filter Finset
namespace PM.Grid.Box
variable {b : Box}

private lemma score_scale (hb : b.check = true) (hf : b.fee ≤ lower b.u) :
    (b.score : ℝ) / Q ≤ b.cell.scale * ((lower b.u : ℝ) / Q - (b.fee : ℝ) / Q) := by
  have hM : 0 < (M : ℝ) := by norm_num [M,K]
  have h₀ := hb
  simp only [check,Bool.and_eq_true] at h₀
  obtain ⟨_,hs,_,_,ht,_⟩ := of_decide_eq_true (show b.basic = true from h₀.1.1)
  rw [score,ite_eq_left hb]
  refine (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg Q)).trans_eq ?_
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hs.le,Nat.cast_sub ht.le,
    Nat.cast_sub hf,Nat.cast_ofNat,Cell.scale,cell,div_left_inj₀ hM.ne',Nat.cast_inj,
    ← sub_div,← add_div,← mul_div_assoc,div_div_div_cancel_right₀ hM.ne']
  split <;> push_cast <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

private lemma score_le (hb : b.check = true) (hf : b.fee ≤ lower b.u) :
    (b.score : ℝ) / Q ≤ b.cell.scale * (Cell.rate b.cell.u - b.cell.fee) := by
  have h₀ := hu hb
  rw [hu_eq hb,le_div_iff₀ (by norm_num [M,K] : 0 < (M:ℝ))] at h₀
  have hp : 180000*K ≤ b.u := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact le_trans (by norm_num [M,K]) h₀
  refine (score_scale hb hf).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ (fee_upper hb)) (Cell.scale_pos (valid hb)).le)
  rw [hu_eq hb]
  exact lower_le b.u hp

theorem box_bound (b : Box) :
    ∀ᶠ N : ℕ in atTop, Even N → 0.9988 * ((b.score : ℝ)/Q) ≤ PM.Count.normal b.cell N := by
  by_cases hz : b.score = 0
  · filter_upwards [eventually_ge_atTop 2] with N hN _
    rw [hz,Nat.cast_zero,zero_div,mul_zero]
    refine div_nonneg (sum_nonneg fun p _ => ?_) (Wang2.Count.H_pos hN).le
    unfold PM.Count.tally
    split <;> positivity
  have hb : b.check = true := by
    by_contra h
    exact hz (by rw [score,ite_eq_right h])
  have hf : b.fee ≤ lower b.u := by
    by_contra! h
    exact hz (by rw [score,ite_eq_left hb,Nat.sub_eq_zero_of_le h.le,mul_zero,Nat.zero_div])
  have hc := valid hb
  filter_upwards [PM.Count.cell_bound hc (canPack hb)
    (Cell.raw_lower hc (feeOK hb) (hu hb))] with N hN he
  exact (mul_le_mul_of_nonneg_left (score_le hb hf) (by norm_num)).trans (hN he)

end PM.Grid.Box
