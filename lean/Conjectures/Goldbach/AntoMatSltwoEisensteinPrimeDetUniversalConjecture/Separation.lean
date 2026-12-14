import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Field
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajorCenters

/-!
# Separation before and after an integral dilation
-/
open NumberField CMGold CMGold.MajorMethod Finset
open scoped Classical
noncomputable section
namespace SLEis
variable {Q q n D X Y : ℕ} {t r h : Fr K}

lemma promote_major (hn : 0 < n) (hd : 0 < D) (hy : 0 < Y)
    (he : X = D*(Y*Y)) (hnq : n*q ≤ Q) (hdq : D*q ≤ Q)
    (ht : major q (Y*Y) (n • t)) : major Q X t := by
  obtain ⟨a,h₁,h₂,h₃⟩ := ht
  let e := addOrderOf a
  have h₄ : width ((e*n) • t) ≤ (e:ℝ)*(q/((Y*Y:ℕ):ℝ)) := by
    rw [mul_smul]
    have he' : e • (n • t) = e • (n • t - a) := by
      rw [smul_sub,show e • a = 0 from addOrderOf_nsmul_eq_zero _,sub_zero]
    rw [he']
    exact (width_nsmul_le _ _).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have he₀ : 0 < e := h₁
  obtain ⟨u,hu,hb,hw⟩ := exists_round_fr (mul_pos he₀ hn) t
  refine ⟨u,hu,hb.trans (by rw [mul_comm]; exact (Nat.mul_le_mul_left n h₂).trans hnq),?_⟩
  have hen : (e:ℝ) ≤ (↑(e*n):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right e hn
  refine hw.trans ((div_le_div_of_nonneg_right h₄ (by positivity)).trans ?_)
  apply le_trans (b:=(q:ℝ)/((Y*Y:ℕ):ℝ))
  · rw [div_le_iff₀ (by positivity : 0 < (↑(e*n):ℝ)),mul_comm]
    exact mul_le_mul_of_nonneg_left hen (by positivity)
  · rw [he,Nat.cast_mul,le_div_iff₀ (by positivity)]
    calc
      _ = (D:ℝ)*q := by field_simp;push_cast;ring
      _ ≤ Q := by exact_mod_cast hdq

lemma separated (hy : 0 < Y) (hxy : Y*Y ≤ X) (hq : 1 ≤ Q) (hn : n ≤ Q)
    (hsep : 2*((↑(Q*Q):ℝ))^3 < ((Y*Y:ℕ):ℝ))
    (hr : 0 < addOrderOf (n • r)) (hr' : addOrderOf (n • r) ≤ Q)
    (hh : near Q X h) (hsmall : q < addOrderOf (n • r)) :
    ¬major q (Y*Y) (n • (r+h)) := by
  rintro ⟨a,ha,hb,hc⟩
  have hQ₂ : Q ≤ Q*Q := Nat.le_mul_of_pos_right _ hq
  have hq₂ : q ≤ Q*Q := hsmall.le.trans (hr'.trans hQ₂)
  have hm : n • r ∈ centers K (Q*Q) := mem_centers.mpr ⟨hr,hr'.trans hQ₂⟩
  have ha' : a ∈ centers K (Q*Q) := mem_centers.mpr ⟨ha,hb.trans hq₂⟩
  have hi : near (Q*Q) (Y*Y) (n • h) := by
    unfold near at *
    refine (width_nsmul_le n h).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
    rw [← mul_div_assoc,Nat.cast_mul Q Q]
    gcongr
  have hj : near (Q*Q) (Y*Y) (n • (r+h) - a) :=
    hc.trans (div_le_div_of_nonneg_right (by exact_mod_cast hq₂) (by positivity))
  have he := centers_unique (mul_pos hy hy) hsep hm ha' hi hj (by rw [smul_add];abel)
  rw [he] at hsmall
  omega

end SLEis
end
