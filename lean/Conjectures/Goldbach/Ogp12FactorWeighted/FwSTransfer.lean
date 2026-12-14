import Conjectures.Goldbach.Ogp12FactorWeighted.FwSDifference
import Conjectures.Goldbach.Ogp12FiWeighted.Transfer

/- Adapted from Transfer in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

variable {X G A B α β : ℝ} {I Q : Finset ℕ} {W : Finset (ℤ × ℤ)}
  {c r : ℕ} {η : ℕ → ℂ} {p : ℤ → ℂ} {w : ℤ × ℤ}

lemma fw_frozen_finite (Q : Finset ℕ) (c : ℕ) (η : ℕ → ℂ) (d : ℕ → ℕ)
    (r : ℕ) (w : ℤ × ℤ) {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) :
    (Function.support (fwFrozen Q c η d r w f)).Finite := by
  refine hf.subset fun z hz => ?_
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hz
  exact (mask_ne (mul_ne_zero_iff.mp hq).2).2

lemma fw_line_transfer (hr : 0 < r) (hp : NormalKernel X r w p) (f g : ℤ × ℤ → ℂ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hs : Function.support (f-g) ⊆ (disc X : Set (ℤ × ℤ))) :
    fwEnergy r w p f ≤ 2*fwEnergy r w p g + 2*∑ z ∈ disc X, ‖(f-g) z‖^2 := by
  have hd := (disc X).finite_toSet.subset hs
  have hsum (F : ℤ × ℤ → ℂ) (hF : (Function.support F).Finite) :=
    square_sum (line_finite hp.1.1 hF r w)
  have he := line_contraction hr hp hd
  rw [tsum_eq_sum (s:=disc X) (f:=fun z => ‖(f-g) z‖^2)
    (fun z hz => by simp [show (f-g) z = 0 from not_ne_iff.mp fun h => hz (hs h)])] at he
  change (∑' z, ‖lineOp r w p f z‖^2) ≤ 2*(∑' z, ‖lineOp r w p g z‖^2) + _
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((hsum g hg).mul_left 2) ((hsum _ hd).mul_left 2)]
  refine (hsum f hf).tsum_le_tsum (fun z => ?_) (((hsum g hg).mul_left 2).add ((hsum _ hd).mul_left 2))
  rw [line_minus hp.1.1]
  have h := norm_sub_le (lineOp r w p f z - lineOp r w p g z) (-lineOp r w p g z)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith only [sq_nonneg (‖lineOp r w p f z - lineOp r w p g z‖ - ‖lineOp r w p g z‖)])

lemma fw_delta_sum (I : Finset ℕ) (d : ℕ → ℕ) (c : ℕ)
    (hs : A^2*B^2=X) (hw : W ⊆ fwDirections X α β)
    (hb : ∀ w ∈ W, B^2-B^2/(G^24)^8 ≤ rad w ∧ (rad w:ℝ) ≤ B^2)
    (hη : ∀ q ∈ Q, ‖η q‖ ≤ 1) :
    (∑ r ∈ I, ∑ w ∈ W, ∑ z ∈ disc X, ‖(fwGrouped X α Q c η (fun _ => d) r w -
      fwFrozen Q c η d r w (fwBand X α A)) z‖^2) ≤
      ∑ q ∈ Q, ∑ t ∈ Q, ∑ w ∈ W, ((dropped X (G^24) (q.lcm t) c w).card:ℝ) := by
  rw [sum_comm (s:=I)]
  simp_rw [sum_comm (s:=Q) (t:=W)]
  refine sum_le_sum fun w hw' => ?_
  rw [sum_comm (s:=I)]
  refine (sum_le_sum fun z _ => fw_pairs_one I Q d c hs (fwDirection_size (hw hw')).1
    (hb w hw').2 (hb w hw').1 hη z).trans ?_
  rw [sum_comm (s:=disc X)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s:=disc X)]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (card_le_card (fun z hz => (mem_filter.mp hz).2))

theorem fw_freeze_transfer (d : ℕ → ℕ)
    (hs : A^2*B^2=X) (hw : W ⊆ fwDirections X α β)
    (hb : ∀ w ∈ W, B^2-B^2/(G^24)^8 ≤ rad w ∧ (rad w:ℝ) ≤ B^2)
    (hη : ∀ q ∈ Q, ‖η q‖ ≤ 1) (hr : ∀ r ∈ I, 0 < r)
    (hp : ∀ r ∈ I, ∀ w ∈ W, NormalKernel X r w p) :
    (∑ r ∈ I, ∑ w ∈ W, fwEnergy r w p (fwGrouped X α Q c η (fun _ => d) r w)) ≤
      2*(∑ r ∈ I, ∑ w ∈ W, fwEnergy r w p (fwFrozen Q c η d r w (fwBand X α A))) +
      2*(∑ q ∈ Q, ∑ t ∈ Q, ∑ w ∈ W, ((dropped X (G^24) (q.lcm t) c w).card:ℝ)) := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (fw_delta_sum I d c hs hw hb hη) (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r hr' => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w hw' => ?_
  have hw0 := (fwDirection_size (hw hw')).1
  exact fw_line_transfer (hr r hr') (hp r hr' w hw') _ _
    (fw_frozen_finite Q c η d r w ((disc X).finite_toSet.subset (fwAmplitude_support hw0)))
    (fw_frozen_finite Q c η d r w (band_support _ _ _))
    (fw_delta_support hs hw0 (hb w hw').2)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
