import Conjectures.Goldbach.Ogp12FactorWeighted.FwGScales

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

variable {X R A B F L U : ℝ}

def HasCore (F : ℝ) (q : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m ∣ q ∧ (q : ℝ) ≤ m * F

lemma ExtScale.wide (s : ExtScale X R A B F L) (hm : R^2 ≤ B^3) :
    50 * R * L^20 < B^2 := by
  obtain ⟨hl,hf,hb,hr,_,_⟩ := s.ones
  have hF : 1 < F := by linarith [s.log,s.large]
  apply lt_of_pow_lt_pow_left₀ (n := 2) (by positivity)
  have he : 50 * L^20 ≤ F := (pow_coeff s.log (by norm_num) (by decide : 20 < 1000)).trans s.big
  calc
    _ = (50*L^20)^2 * R^2 := by ring
    _ ≤ F^2 * B^3 := by gcongr
    _ < B * B^3 := by
      exact mul_lt_mul_of_pos_right ((pow_lt_pow_right₀ hF (by decide : 2 < 5)).trans_le s.side)
        (by positivity)
    _ = _ := by ring

set_option maxRecDepth 4096 in
lemma ExtScale.loss_le (s : ExtScale X R A B F L) (h : B ≤ R * L ^ 16)
    {m : ℕ} (hm : 0 < m) (hmx : (m : ℝ) ≤ X) (hm' : R ≤ 2 * m * F) :
    Difference.loss B R (L^20) m ≤ F^21 * B * R^3 := by
  obtain ⟨hl,hf,hb,hr,_,_⟩ := s.ones
  have ht := s.divisor m hm hmx
  have ht₀ := one_le_tau hm
  have hlift : Difference.liftCost m B ≤ F^3 := by
    have hL : L^16 ≤ F := (pow_le_pow_right₀ hl (by decide : 16 ≤ 1000)).trans s.big
    have hb' := h.trans (mul_le_mul hm' hL (by positivity) (by positivity))
    have hd : 2 * B / m ≤ 4 * F^2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hb'])
    have hg : 5 ≤ F := by linarith [s.log,s.large]
    unfold Difference.liftCost
    linarith only [hd,one_le_pow₀ hf (n := 2),mul_le_mul_of_nonneg_right hg (sq_nonneg F)]
  have hk : Difference.boxCost m B ≤ F^8 := by
    unfold Difference.boxCost
    have hn : 0 ≤ Difference.liftCost m B := by unfold Difference.liftCost; positivity
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) ht 2)
      (pow_le_pow_left₀ hn hlift 2) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hc := Difference.box_nonneg m B
  have hZ : L^20 ≤ F := (pow_le_pow_right₀ hl (by decide : 20 ≤ 1000)).trans s.big
  unfold Difference.loss
  calc
    _ ≤ (16 * B * F * (F^8)^2) * (25 * R * F)^3 := by gcongr
    _ = 250000 * F^20 * B * R^3 := by ring
    _ ≤ F * F^20 * B * R^3 := by gcongr; linarith [s.log,s.large]
    _ = _ := by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma ExtScale.suitable (s : ExtScale X R A B F L) (h : B ≤ R*L^16)
    (hm : R^2 ≤ B^3) {q : ℕ} (hrq : R/2 ≤ (q : ℝ)) (hqx : (q : ℝ) ≤ X)
    (hc : HasCore F q) :
    Suitable R B (L^20) (packetWidth R A B L) (bigOrder F R B) q := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  obtain ⟨m,hmp,hms,hmd,hmq⟩ := hc
  have hq : 0 < q := Nat.cast_pos.mp (show (0 : ℝ) < q by linarith)
  have hmX := (Nat.cast_le.mpr (Nat.le_of_dvd hq hmd)).trans hqx
  have hu := s.loss_le h hmp hmX (by linarith)
  have hF : 324 ≤ F := by linarith [s.log,s.large]
  have h21 : 18 * F^21 ≤ F^26 :=
    (mul_le_mul_of_nonneg_right (by linarith : 18 ≤ F) (by positivity : 0 ≤ F^21)).trans
      ((pow_succ' F 21).symm.le.trans (pow_le_pow_right₀ hf (by decide)))
  refine ⟨m,hmp,hms,hmd,?_,?_⟩
  · obtain ⟨J,hj,hJR,hj'⟩ := s.range
    have hjB : J^2 ≤ B := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
      exact le_trans (le_of_eq (by rw [hJR];ring)) hm
    have hjB' := (le_self_pow₀ hj (by decide : (2 : ℕ) ≠ 0)).trans hjB
    have hscale : 324 * L * F^21 * R^4 ≤ A * B^2 := by
      calc
        _ ≤ F * F * F^21 * R^4 := by gcongr; exact s.large
        _ = (F^23 * J^11) * J := by rw [hJR];ring
        _ ≤ (F^500 * J^11) * B := by gcongr;norm_num
        _ ≤ A * B * B := by gcongr
        _ = _ := by ring
    rw [packetWidth,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 324*(L*R*B))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hscale (sq_nonneg B)]
  · rw [bigOrder,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 18*R*B^3),
      mul_le_mul_of_nonneg_right h21 (by positivity : 0 ≤ R^4*B^4)]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
