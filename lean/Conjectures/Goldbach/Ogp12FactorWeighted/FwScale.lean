import Conjectures.Goldbach.Ogp12FiWeighted.Core

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

/- J is the cube root of the upper endpoint of the modulus block.
   The factor J^11 replaces the old requirement R^4. -/
structure ExtScale (X R A B F L : ℝ) : Prop where
  log : 1000000 ≤ L
  big : L ^ 1000 ≤ F
  side : F ^ 5 ≤ B
  moduli : 1 ≤ R
  width : F ^ 100 * R * B ≤ A
  range : ∃ J : ℝ, 1 ≤ J ∧ R = J ^ 3 ∧ F ^ 500 * J ^ 11 ≤ A * B
  size : A ^ 2 * B ^ 2 = X
  divisor : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ≤ F
  divisorWide : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X^1000 → tau u ≤ F
  quarter : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ^ 4 ≤ L * u
  logs : 1 + Real.log X ≤ L

structure AdmissibleOrder (R A B F U : ℝ) : Prop where
  pos : 0 < U
  small : U ≤ F ^ 26 * R ^ 2
  plane : F ^ 100 * U * R ^ 4 ≤ A ^ 2
  rate : F ^ 100 * U * R ≤ A
  tail : F ^ 100 * U * R ^ 2 ≤ A * B ^ 2

variable {X R A B F L U J : ℝ}

lemma ExtScale.log_one (s : ExtScale X R A B F L) : 1 ≤ L := by linarith [s.log]

lemma ExtScale.large (s : ExtScale X R A B F L) : L ≤ F :=
  (le_self_pow₀ s.log_one (by decide : (1000 : ℕ) ≠ 0)).trans s.big

lemma ExtScale.ones (s : ExtScale X R A B F L) : 1 ≤ L ∧ 1 ≤ F ∧ 1 ≤ B ∧ 1 ≤ R ∧ 1 ≤ A ∧ 1 ≤ X := by
  have hl := s.log_one
  have hf := hl.trans s.large
  have hb := (one_le_pow₀ hf).trans s.side
  have hr := s.moduli
  have ha := (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hf) hr) hb).trans s.width
  exact ⟨hl, hf, hb, hr, ha, s.size ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)⟩

lemma ExtScale.small (s : ExtScale X R A B F L) : F ^ 26 * R ^ 2 ≤ X := by
  obtain ⟨_,hf,hb,hr,_,_⟩ := s.ones
  calc
    _ = (F^13 * R)^2 := by ring
    _ ≤ A^2 := by
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ s.width) _
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ F^100*R) hb)
      gcongr;norm_num
    _ ≤ _ := by rw [← s.size];exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hb)

lemma ExtScale.middle (s : ExtScale X R A B F L) (h : B^3 ≤ R^2) :
    F^500 * R^3 ≤ A := by
  obtain ⟨J,hj,rfl,he⟩ := s.range
  obtain ⟨_,hf,hb,_,_,_⟩ := s.ones
  have hb' : B ≤ J^2 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (sq_nonneg J)
    exact h.trans_eq (by ring)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < B)).mp
  exact (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ F^500*(J^3)^3)).trans
    ((by ring : F^500*(J^3)^3*J^2 = F^500*J^11).le.trans he)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma ExtScale.budget (s : ExtScale X R A B F L) (h : B^3 ≤ R^2)
    (hu : 0 < U) (hu' : U ≤ F^26*R^2) (hb' : U * R ≤ F^26 * R^2 * B^2) :
    AdmissibleOrder R A B F U := by
  obtain ⟨_,hf,hb,hr,ha,_⟩ := s.ones
  have hm := s.middle h
  have hm' {k : ℕ} (hk : k ≤ 500) : F^k * R^3 ≤ A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hf hk) (by positivity)).trans hm
  refine ⟨hu,hu',?_,?_,?_⟩
  · calc
      _ ≤ F^100 * (F^26 * R^2) * R^4 := by gcongr
      _ = (F^63 * R^3)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hm' (by decide)) _
  · calc
      _ ≤ F^100 * (F^26 * R^2) * R := by gcongr
      _ = F^126 * R^3 := by ring
      _ ≤ _ := hm' (by decide)
  · calc
      _ = (U*R)*(F^100*R) := by ring
      _ ≤ (F^26*R^2*B^2)*(F^100*R) := by gcongr
      _ = F^126*R^3*B^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm' (by decide)) (sq_nonneg _)

lemma ExtScale.small_order (s : ExtScale X R A B F L) (h : B^3 ≤ R^2) :
    AdmissibleOrder R A B F (R*F^4) := by
  obtain ⟨_,hf,hb,hr,_,_⟩ := s.ones
  refine s.budget h (by positivity) ?_ ?_
  · rw [mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ hf (by decide)) (le_self_pow₀ hr (by decide))
      (by positivity) (by positivity)
  · rw [mul_comm R, mul_assoc, ← sq]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ F^26 * R^2) (one_le_pow₀ hb))
    gcongr;norm_num

lemma ExtScale.medium_order (s : ExtScale X R A B F L) (h : B^3 ≤ R^2) (hw : R ≤ B^2) :
    AdmissibleOrder R A B F (F^4 * R^2) := by
  obtain ⟨_,hf,hb,hr,_,_⟩ := s.ones
  exact s.budget h (by positivity) (by gcongr;norm_num) (by gcongr;norm_num)

def bigOrder (F R B : ℝ) := F^26 * R^4 / B^3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma ExtScale.big_order (s : ExtScale X R A B F L) (h : R^2 ≤ B^3) :
    AdmissibleOrder R A B F (bigOrder F R B) := by
  obtain ⟨J,hj,he,hj'⟩ := s.range
  obtain ⟨_,hf,hb,hr,ha,_⟩ := s.ones
  have hb' : J^2 ≤ B := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    exact le_trans (le_of_eq (by rw [he];ring)) h
  have hw : R ≤ B^2 := by
    rw [he]
    exact (pow_le_pow_right₀ hj (by decide : 3 ≤ 4)).trans
      ((by ring : J^4 = (J^2)^2).le.trans (pow_le_pow_left₀ (sq_nonneg _) hb' _))
  have hrate : F^100 * bigOrder F R B * R ≤ A := by
    rw [bigOrder,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = (F^126*J^11)*(J^2)^2 := by rw [he];ring
      _ ≤ (F^500*J^11)*B^2 := by gcongr;norm_num
      _ ≤ (A*B)*B^2 := by gcongr
      _ = _ := by ring
  refine ⟨by unfold bigOrder;positivity,?_,?_,hrate,?_⟩
  · rw [bigOrder,div_le_iff₀ (by positivity)]
    exact (by ring : F^26 * R^4 = F^26*R^2*R^2).le.trans (by gcongr)
  · rw [bigOrder,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = (F^63*J^11)^2 * J^2 := by rw [he];ring
      _ ≤ (F^500*J^11)^2 * B := by gcongr;norm_num
      _ ≤ (A*B)^2 * B := by gcongr
      _ = _ := by ring
  · have hnn : 0 < bigOrder F R B := by unfold bigOrder;positivity
    rw [sq R,← mul_assoc]
    exact mul_le_mul hrate hw (by positivity) (by positivity)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
