import Conjectures.Goldbach.Ogp12FactorWeighted.FwScale
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSProjection

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset Conjectures.Goldbach.Ogp12FiWeighted_aux
noncomputable section

variable {X R A B F L J : ℝ} {H : ℕ}

/- The natural length H follows the twelfth root of R. When this scale is
   too small, the original three-point estimate already gives the result. -/
lemma five_root (hj : 1 ≤ J) : ∃ n : ℕ, (n:ℝ)^4 ≤ J ∧ J ≤ (2*(n:ℝ))^4 := by
  let x := Real.sqrt (Real.sqrt J)
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hj)
  have hh : (1:ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr (Nat.floor_pos.mpr hx)
  have he : J = x^4 := by
    unfold x
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  refine ⟨⌊x⌋₊,?_,?_⟩
  · rw [he]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  · rw [he]
    apply pow_le_pow_left₀ (by positivity) _ _
    linarith only [hh,Nat.lt_floor_add_one x]

lemma five_log_saving (s : ExtScale X R A B F L) : 64 * L^20 ≤ F := by
  have hl := s.log_one
  calc
    _ ≤ L*L^20 := by gcongr; linarith only [s.log]
    _ = L^21 := by ring
    _ ≤ F := (pow_le_pow_right₀ hl (by decide : 21 ≤ 1000)).trans s.big

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma five_old_width (s : ExtScale X R A B F L) (hj : 1 ≤ J) (he : R = J^3)
    (ht : F^500*J^11 ≤ A*B) (hw : B^2 ≤ 2*R*L^20)
    (hb' : B^2 ≤ F^62*J^2) :
    6*F^2*(L*R*B/A)*R^2 < 1 ∧ 10*(L*R*B/A)*B*R*F^4 < 1 := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  have hf' := s.large
  have hF := s.log.trans hf'
  have hb2 : B^2 ≤ F*J^3 := by
    refine hw.trans ?_
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right (five_log_saving s) (by positivity : 0 ≤ R),
      show 0 ≤ R*L^20 by positivity]
  have hb1 : B ≤ F*J^2 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,← pow_mul]
    exact hb2.trans (mul_le_mul (le_self_pow₀ hf (by decide)) (pow_le_pow_right₀ hj (by decide)) (by positivity) (by positivity))
  constructor
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    apply (mul_lt_mul_iff_left₀ (show 0 < B by positivity)).mp
    refine lt_of_lt_of_le ?_ ht
    calc
      _ = 6*F^2*L*J^9*B^2 := by rw [he];ring
      _ ≤ F*F^2*F*J^9*(F^62*J^2) := by gcongr;linarith only [hF]
      _ = F^66*J^11 := by ring
      _ < _ := by gcongr; linarith only [hF]; norm_num
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity),one_mul]
    apply (mul_lt_mul_iff_left₀ (show 0 < B by positivity)).mp
    refine lt_of_lt_of_le ?_ ht
    calc
      _ = 10*L*J^6*B^2*B*F^4 := by rw [he];ring
      _ ≤ F*F*J^6*(F*J^3)*(F*J^2)*F^4 := by gcongr;linarith only [hF]
      _ = F^8*J^11 := by ring
      _ < _ := by gcongr; linarith only [hF]; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
lemma five_new_width (s : ExtScale X R A B F L) (hj : 1 ≤ J) (he : R = J^3)
    (ht : F^500*J^11 ≤ A*B) (hw : B^2 ≤ 2*R*L^20)
    (hh : (H:ℝ)^4 ≤ J) (hh' : J ≤ (2*(H:ℝ))^4)
    (hb' : F^62*J^2 < B^2) : FiveRange B R (2*(L*R*B/A)/R) F (L^20) H := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  have hf' := s.large
  have hF := s.log.trans hf'
  have hb2 : B^2 ≤ F*J^3 := by
    refine hw.trans ?_
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right (five_log_saving s) (by positivity : 0 ≤ R),
      show 0 ≤ R*L^20 by positivity]
  have hq : (H:ℝ)^12 ≤ R := by
    rw [he,show 12=4*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh _
  have hr' : R ≤ (2*(H:ℝ))^12 := by
    rw [he,show 12=4*3 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh' _
  have hside : (H:ℝ) ≤ B := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    refine le_trans ?_ hb'.le
    calc
      _ ≤ J^2 := by
        gcongr
        by_cases hu : H=0
        · simp [hu];positivity
        · have hp : (1:ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hu)
          exact (le_self_pow₀ hp (by decide : (4:ℕ) ≠ 0)).trans hh
      _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hf)
  have hlen : F^5 ≤ (H:ℝ) := by
    by_contra! hx
    refine hb'.not_ge (hb2.trans ?_)
    calc
      _ ≤ F*(2*F^5)^12 := by
        exact mul_le_mul_of_nonneg_left (by rw [← he];exact hr'.trans (by gcongr)) (by positivity)
      _ = 4096*F^61 := by ring
      _ ≤ F*F^61 := by gcongr; linarith only [hF]
      _ = F^62 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hj)
  refine ⟨hF,one_le_pow₀ hl,le_trans (by linarith [show 0 ≤ L^20 by positivity])
      (five_log_saving s),hlen,hq,hr',hside,?_,by positivity,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    refine hb2.trans ?_
    calc
      _ ≤ F*(2*(H:ℝ))^12 := by rw [← he];gcongr
      _ = 4096*F*(H:ℝ)^12 := by ring
      _ ≤ F*F*(H:ℝ)^12 := by gcongr;linarith only [hF]
      _ = _ := by ring
  · rw [show 2*(L*R*B/A)/R = 2*L*B/A by field_simp,
      ← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
    apply (mul_lt_mul_iff_left₀ (show 0 < B by positivity)).mp
    refine lt_of_lt_of_le ?_ ht
    calc
      _ = 2*L*F^100*((H:ℝ)^4)^8*B^2 := by ring
      _ ≤ F*F*F^100*J^8*(F*J^3) := by gcongr;linarith only [hF]
      _ = F^103*J^11 := by ring
      _ < _ := by gcongr; linarith only [hF]; norm_num
  · intro n hn hn'
    apply s.divisorWide n hn
    refine hn'.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    calc
      R ≤ R^2 := le_self_pow₀ hr (by decide)
      _ ≤ F^26*R^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hf)
      _ ≤ X := s.small

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
