import Conjectures.Erdos.Ms19PortraitGap.SignBound

/-!
A strict slope, uniform in the branch of the curve.
At infinity one sign cancellation is enough except for period two,
where the length hypothesis already supplies the extra unit.
-/

namespace Portrait
open Finset Cardinal

def width (n : ℕ) := Fintype.card (Word n)
def slope (D n : ℕ) := 2*width n*(D-1)+1
def cost (n : ℕ) := if n = 2 then width n else width n - 1

lemma width_pos (n : ℕ) : 0 < width n := Fintype.card_pos

variable {D t n : ℕ}

lemma Length.three (l : Length D t n) : 3 ≤ n+t := by
  have := l.pos
  by_cases he : n ≤ 2
  · have := l.short he
    omega
  omega

lemma Length.exponents (l : Length D t n) :
    cost n * 2 + 2 * slope D n ≤ (n+t-3) * (2*width n) := by
  have hp := width_pos n
  have hd := l.pos
  unfold cost slope
  split
  next he =>
    have := l.short (by omega)
    have e : 2*(D-1)+2 ≤ n+t-3 := by omega
    nlinarith [Nat.mul_le_mul_right (2*width n) e]
  next he =>
    have e : 2*(D-1)+1 ≤ n+t-3 := by
      by_cases hs : n ≤ 2
      · have := l.short hs
        have := l.per
        omega
      have := l.long (by omega)
      omega
    nlinarith [Nat.mul_le_mul_right (2*width n) e,
      Nat.sub_add_cancel (show 1 ≤ width n from hp)]

variable {K : Type} [Field K] {c z p : K} (O : ValuationSubring K)
  [CharZero (IsLocalRing.ResidueField O)]

lemma polar_packet (h : Marked c z p t n) (hc : 1 < O.valuation c) :
    O.valuation (packet n (it c p)) ≤ (O.valuation p)^cost n := by
  have hR := polar_pos O.valuation h.cycleBound hc
  have sc := polar_scale O.valuation h.cycleBound hc (polar_orbit O.valuation h.cycleBound hc)
  have hs (w : Word n) : O.valuation (sample n (it c p) w) ≤ O.valuation p := by
    unfold sample
    split
    · rw [map_one];exact hR.le
    split
    · exact O.valuation.map_sub_le (sc _).le (sc _).le
    exact val_combo O (fun i => (sc i).le) _ _ _
  rw [packet,map_prod]
  by_cases h₂ : n = 2
  · rw [cost,ite_eq_left h₂]
    simpa only [Finset.prod_const,card_univ,width] using
      (Finset.prod_le_prod (s := univ) (fun w _ => hs w))
  have hex : ∃ w : Word n, O.valuation (sample n (it c p) w) ≤ 1 := by
    by_cases h₁ : n = 1
    · exact ⟨fun _ => false,by simp [sample,h₁]⟩
    have := h.pos
    exact sample_small O h hc (by omega)
  obtain ⟨w,hw⟩ := hex
  rw [cost,ite_eq_right h₂,← prod_erase_mul _ _ (mem_univ w)]
  apply (mul_le_of_le_one_right zero_le hw).trans
  simpa only [Finset.prod_const,card_erase_of_mem (mem_univ w),card_univ,width] using
    (Finset.prod_le_prod (s := univ.erase w) (fun i _ => hs i))

theorem pole_slope (l : Length D t n) (h : Marked c z p t n) (hc : 1 < O.valuation c) :
    O.valuation (packet n (it c p))^2 * max (O.valuation c) 1 ^ slope D n ≤
      O.valuation (jacInf c z p t n) ^ (2*width n) := by
  have hR := polar_pos O.valuation h.cycleBound hc
  rw [max_eq_left hc.le,polar_inf O.valuation h hc (val_two O) l.three,← polar_orbit O.valuation h.cycleBound hc]
  apply (mul_le_mul_left (pow_le_pow_left₀ zero_le (polar_packet O h hc) 2) _).trans
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact pow_le_pow_right₀ hR.le l.exponents

theorem finite_slope (hK : #K ≤ ℵ₀) (h : Marked c z p t n) (hc : O.valuation c ≤ 1) :
    O.valuation (packet n (it c p))^2 * max (O.valuation c) 1 ^ slope D n ≤
      max (O.valuation (jacC c z p t n)) (O.valuation (jacZ c z p t n)) ^ (2*width n) := by
  rw [packet,map_prod,max_eq_right hc,one_pow,mul_one,Nat.mul_comm 2,pow_mul]
  apply pow_le_pow_left₀ zero_le _ 2
  simpa only [Finset.prod_const,card_univ,width] using
    (Finset.prod_le_prod (s := univ) (fun w _ => finite_sample O hK h hc w))

end Portrait
