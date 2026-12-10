import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.PhysicalSlopeGrid

namespace RivatSargos2001
open Finset
noncomputable section

set_option maxHeartbeats 900000 in
/-- Sum the integer denominator tail by layers. The grid cutoff removes
    the harmonic term without an additional logarithmic factor. -/
theorem rs_denominator_first_moment {K : ℕ} {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1)
    (b : Fin K → ℕ) (hb : ∀ i, (b i:ℝ) ≤ 4/L)
    (htail : ∀ B : ℝ, 0 < B → (((univ.filter fun i => B ≤ (b i:ℝ)).card:ℕ):ℝ) ≤
      420*((K:ℝ)/(B^2*L)+K/B)) :
    (∑ i, (b i:ℝ)) ≤ 4202*(K:ℝ)/Real.sqrt L := by
  classical
  let S := Real.sqrt L
  have hS : 0 < S := Real.sqrt_pos.mpr hL
  have hSS : S^2=L := Real.sq_sqrt hL.le
  have hS1 : S ≤ 1 := Real.sqrt_le_one.mpr hL1
  let J := ⌈1/S⌉₊
  let T := ⌊4/L⌋₊
  have hj₀ : 1/S ≤ J := Nat.le_ceil _
  have hj₁ : (J:ℝ) ≤ 2/S := by
    have hj := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/S)).le
    have hh := (one_le_div hS).mpr hS1
    change (⌈1/S⌉₊:ℝ) ≤ _
    calc
      _ ≤ 1/S+1 := hj
      _ ≤ 1/S+1/S := add_le_add_right hh _
      _ = _ := by ring
  have hbT (i : Fin K) : b i ≤ T := Nat.le_floor (hb i)
  let A := Icc (J+1) T
  have one (i : Fin K) : b i ≤ J+∑ n ∈ A, if n ≤ b i then 1 else 0 := by
    rw [← sum_filter]
    have h : A.filter (fun n => n ≤ b i) = Icc (J+1) (b i) := by
      ext n
      simp only [A,mem_filter,mem_Icc]
      have hbi := hbT i
      omega
    rw [h]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    change b i ≤ J+(b i+1-(J+1))
    omega
  have many : (∑ i, b i) ≤ K*J+∑ n ∈ A, (univ.filter (fun i => n ≤ b i)).card := by
    calc
      _ ≤ ∑ i, (J+∑ n ∈ A, if n ≤ b i then 1 else 0) := sum_le_sum fun i _ => one i
      _ = _ := by
        rw [sum_add_distrib,sum_comm (s := univ) (t := A)]
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        congr 1
        apply sum_congr rfl
        intro n _
        rw [← sum_filter]
        simp
  have many' : (∑ i, (b i:ℝ)) ≤ (K:ℝ)*J+∑ n ∈ A, (((univ.filter fun i => n ≤ b i).card:ℕ):ℝ) := by exact_mod_cast many
  have layer (n : ℕ) (hn : n ∈ A) :
      (((univ.filter fun i => n ≤ b i).card:ℕ):ℝ) ≤ (2100*(K:ℝ)/L)*(1/(n:ℝ)^2) := by
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcap : (n:ℝ) ≤ 4/L := (show (n:ℝ) ≤ T by exact_mod_cast hn₁).trans (Nat.floor_le (by positivity))
    have hnl := (le_div_iff₀ hL).mp hcap
    have hfrac : 1/(n:ℝ) ≤ 4/((n:ℝ)^2*L) := by
      apply (div_le_div_iff₀ hnr (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hnl hnr.le]
    have hfrac' := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α := ℝ) K)
    have raw := htail n hnr
    simp only [Nat.cast_le] at raw
    apply raw.trans
    simp only [mul_one_div] at hfrac'
    calc
      _ ≤ 420*((K:ℝ)/((n:ℝ)^2*L)+K*(4/((n:ℝ)^2*L))) := by linarith only [hfrac']
      _ = _ := by ring
  have hsum := sum_le_sum layer
  rw [← mul_sum] at hsum
  have hseries := PSScratch.HBSpacing.sum_inv_sq_tail (J+1) T (by omega)
  have hcoef : 0 ≤ 2100*(K:ℝ)/L := by positivity
  have hjpos : 0 < (J:ℝ)+1 := by positivity
  have hratio : 1/(L*((J:ℝ)+1)) ≤ 1/S := by
    apply (one_div_le_one_div_of_le hS)
    have hlow := (div_le_iff₀ hS).mp hj₀
    nlinarith only [mul_le_mul_of_nonneg_right hlow hS.le,hSS,hL]
  have hbig := hsum.trans (mul_le_mul_of_nonneg_left hseries hcoef)
  push_cast at hbig
  calc
    _ ≤ (K:ℝ)*J + (2100*(K:ℝ)/L)*(2/((J:ℝ)+1)) := many'.trans (add_le_add_right hbig _)
    _ ≤ (K:ℝ)*(2/S)+(4200*(K:ℝ))*(1/S) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hj₁ (by positivity))
      convert mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 4200*(K:ℝ)) using 1; field_simp; ring
    _ = _ := by ring

end
end RivatSargos2001

