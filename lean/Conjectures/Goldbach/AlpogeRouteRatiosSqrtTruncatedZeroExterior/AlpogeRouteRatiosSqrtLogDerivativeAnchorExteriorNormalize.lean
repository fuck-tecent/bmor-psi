import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.AlpogeRouteRatiosSqrtMellinShortenedExteriorAssembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.AlpogeRouteRatiosSqrtPrincipalEndpointTotient
namespace AnchorExterior
open Finset
open scoped Classical

theorem normal {N : ℕ} (hN : 4000000000000000000 ≤ N) {η : ℝ} (he' : η≤1/16) :
    (N:ℝ)^(2*η)/((N.totient:ℝ)*(2*Real.pi)^2) ≤ 1/65536 := by
  have hN0 : 0<N := by omega
  have hR : (0:ℝ)<N := by exact_mod_cast hN0
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN0
  have ht : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hratio := SqrtPrincipalEndpoint.totient_bound hN0
  have hs : (8*65536:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : (8*65536:ℝ)^2 ≤ 4000000000000000000).trans (by exact_mod_cast hN)
  have hp : (8*65536:ℝ) ≤ (N:ℝ)^(1-2*η-1/160:ℝ) :=
    hs.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  have hbig : (8*65536:ℝ)*(N:ℝ)^(1/160:ℝ) ≤ (N:ℝ)^(1-2*η) := by
    calc
      _ ≤ (N:ℝ)^(1-2*η-1/160:ℝ)*(N:ℝ)^(1/160:ℝ) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  have h2 : (N:ℝ)/N.totient ≤ (1/65536)*(N:ℝ)^(1-2*η) := by linarith only [hratio,hbig]
  have hpow : (N:ℝ)^(2*η)*(N:ℝ)^(1-2*η) = N := by rw [← Real.rpow_add hR]; norm_num
  have h3 : (N:ℝ)^(2*η)/N.totient ≤ (1/65536:ℝ) := by
    calc
      _ = ((N:ℝ)^(2*η)/(N:ℝ))*((N:ℝ)/N.totient) := by field_simp
      _ ≤ ((N:ℝ)^(2*η)/(N:ℝ))*((1/65536)*(N:ℝ)^(1-2*η)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp; nlinarith only [hpow]
  apply le_trans _ h3
  apply div_le_div_of_nonneg_left (by positivity) ht
  apply le_mul_of_one_le_right ht.le
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]

theorem collect {N : ℕ} (hN : 4000000000000000000 ≤ N) {η : ℝ} (he : 0<η) (he' : η≤1/16)
    (F : ℕ → ℝ) (hF : ∀ q ≥ 25, F q ≤ 3*(2:ℝ)^24 / ((2:ℝ)^100*(q:ℝ)^2*η^2)) :
    (N:ℝ)^(2*η)/((N.totient:ℝ)*(2*Real.pi)^2) *
      (∑ q ∈ N.divisors.filter (fun q => 25≤q), F q) ≤ 3*(2:ℝ)^(-90:ℝ)/η^2 := by
  let D := N.divisors.filter (fun q => 25≤q)
  let C := 3*(2:ℝ)^24/((2:ℝ)^100*η^2)
  have hc : 0 ≤ C := by dsimp only [C]; positivity
  have hi : (∑ q ∈ D, ((q:ℝ)^2)⁻¹) ≤ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => ((q:ℝ)^2)⁻¹) (t:=N.divisors.filter (fun q => 3≤q)) ?_ (fun q _ _ => by positivity)) (ShortCutConductor.inv_sq_sum N (by omega))
    intro q hq
    have hh := mem_filter.mp hq
    exact mem_filter.mpr ⟨hh.1,by omega⟩
  have hsum : (∑ q ∈ D,F q) ≤ C*2 := by
    calc
      _ ≤ ∑ q ∈ D,C*((q:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro q hq
        apply (hF q (mem_filter.mp hq).2).trans_eq
        dsimp only [C]; ring
      _ = C*∑ q ∈ D,((q:ℝ)^2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi hc
  calc
    _ ≤ ((N:ℝ)^(2*η)/((N.totient:ℝ)*(2*Real.pi)^2))*(C*2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1/65536)*(C*2) := mul_le_mul_of_nonneg_right (normal hN he') (by positivity)
    _ ≤ _ := by
      dsimp only [C]
      rw [show (-90:ℝ) = -(90:ℕ) by norm_num, Real.rpow_neg (by norm_num),Real.rpow_natCast]
      field_simp
      norm_num
end AnchorExterior
