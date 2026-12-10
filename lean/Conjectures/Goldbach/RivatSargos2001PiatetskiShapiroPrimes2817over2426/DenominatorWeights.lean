import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.PhysicalSlopeGrid

namespace RivatSargos2001
open Finset
noncomputable section

def rsDenWeight (P A E F N b : ℝ) : ℝ :=
  P*((E*((b/N)^5*A))^(7/192:ℝ)+(b/N)*(F*((b/N)^5*A))^(-(77/192:ℝ)))

/-- Above the central denominator, the normalized weight grows at most
    linearly. The first term grows only as the power 35/192. -/
theorem rs_den_weight_ratio {P A E F N b B : ℝ} (hP : 0 ≤ P) (hA : 0 < A)
    (hE : 0 < E) (hF : 0 < F) (hN : 0 < N) (hB : 0 < B) (hb : B ≤ b) :
    rsDenWeight P A E F N b ≤ b/B * rsDenWeight P A E F N B := by
  let r := b/B
  have hr : 1 ≤ r := (one_le_div hB).mpr hb
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hscale : b/N = r*(B/N) := by dsimp only [r]; field_simp
  let T := (B/N)^5*A
  have hT : 0 < T := by dsimp only [T]; positivity
  have hpow : (r^5)^((7:ℝ)/192) ≤ r := by
    rw [← Real.rpow_natCast r 5,← Real.rpow_mul hr0]
    norm_cast
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (5:ℝ)*(7/192) ≤ 1))
  have hmono : T ≤ (b/N)^5*A := by dsimp only [T]; gcongr
  have hneg := Real.rpow_le_rpow_of_nonpos (mul_pos hF hT)
    (mul_le_mul_of_nonneg_left hmono hF.le) (by norm_num : -(77/192:ℝ) ≤ 0)
  have hid : E*((b/N)^5*A)=r^5*(E*T) := by rw [hscale]; dsimp only [T]; ring
  have hmain : (E*((b/N)^5*A))^(7/192:ℝ) ≤ r*(E*T)^(7/192:ℝ) := by
    rw [hid,Real.mul_rpow (pow_nonneg hr0 _) (mul_pos hE hT).le]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (mul_pos hE hT).le _)
  unfold rsDenWeight
  change P*(_+_) ≤ r*(P*(_+_))
  rw [mul_left_comm r P]
  apply mul_le_mul_of_nonneg_left _ hP
  rw [mul_add]
  calc
    _ ≤ r*(E*T)^(7/192:ℝ)+(b/N)*(F*T)^(-(77/192:ℝ)) := add_le_add hmain (mul_le_mul_of_nonneg_left hneg (div_nonneg (hB.trans_le hb).le hN.le))
    _ = _ := by rw [hscale]; ring

/-- A first moment estimate is sufficient for the entire fifth derivative
    weight on the Farey grid, including its truncation at one. -/
theorem rs_grid_weight_sum {K : ℕ} {P A E F N B D : ℝ} (b : Fin K → ℕ)
    (hP : 0 ≤ P) (hA : 0 < A) (hE : 0 < E) (hF : 0 < F) (hN : 0 < N)
    (hB : 0 < B) (hb : ∀ i, B ≤ b i) (hmom : (∑ i, (b i:ℝ)) ≤ D*B) :
    (∑ i, min 1 (rsDenWeight P A E F N (b i))) ≤ D * rsDenWeight P A E F N B := by
  have hn : 0 ≤ rsDenWeight P A E F N B := by unfold rsDenWeight; positivity
  calc
    _ ≤ ∑ i, ((b i:ℝ)/B * rsDenWeight P A E F N B) :=
      sum_le_sum fun i _ => (min_le_right ..).trans (rs_den_weight_ratio hP hA hE hF hN hB (hb i))
    _ = ((∑ i, (b i:ℝ))/B) * rsDenWeight P A E F N B := by rw [← sum_mul,sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hB).mpr hmom) hn

/-- Choose the integral grid size from a true bandwidth. The grid denominator
    cutoff is at most N whenever the scaled strip is sufficiently wide. -/
theorem rs_physical_grid_size {ε Δ N : ℝ} (he : 0 < ε) (he1 : ε ≤ 1/2)
    (hd : 0 < Δ) (hd1 : Δ ≤ 1) (hN : 65 ≤ ε*(Δ*N)) :
    let K := ⌈64/(ε*Δ)⌉₊
    let L := (4:ℝ)/K
    4 ≤ K ∧ (K:ℝ) ≤ N ∧ (K:ℝ) ≤ 65/(ε*Δ) ∧ ε*Δ/17 ≤ L ∧ L < ε*Δ/4 ∧ L ≤ Δ := by
  intro K L
  have hx := mul_pos he hd
  have hx1 : ε*Δ ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hd1 he.le,he1]
  have hk := Nat.le_ceil (64/(ε*Δ))
  have hkp : 0 < (K:ℝ) := (div_pos (by norm_num) hx).trans_le hk
  have hl := (div_le_iff₀ hx).mp hk
  have hu := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 64/(ε*Δ))).le
  change (K:ℝ) ≤ _ at hu
  have hu' : (K:ℝ)*(ε*Δ) ≤ 65 := by
    have ht := mul_le_mul_of_nonneg_right hu hx.le
    rw [add_mul,div_mul_cancel₀ _ hx.ne',one_mul] at ht
    linarith only [ht,hx1]
  refine ⟨?_,?_,(le_div_iff₀ hx).mpr hu',?_,?_,?_⟩
  · exact_mod_cast (show (4:ℝ) ≤ K by nlinarith only [hl,mul_le_mul_of_nonneg_left hx1 hkp.le])
  · apply le_of_mul_le_mul_right _ hx
    nlinarith only [hu',hN]
  · apply (le_div_iff₀ hkp).mpr
    nlinarith only [hu']
  · apply (div_lt_iff₀ hkp).mpr
    nlinarith only [hl]
  · apply (div_le_iff₀ hkp).mpr
    nlinarith only [hl,mul_le_mul_of_nonneg_right he1 (mul_nonneg hd.le hkp.le)]

end
end RivatSargos2001

