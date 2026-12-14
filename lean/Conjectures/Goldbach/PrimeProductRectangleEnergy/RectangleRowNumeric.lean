import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactLayer

namespace RectangleRowNumeric

def constant : ℝ := 2^12 * 4^12 * 125^2 * 32^4 * 8^2

theorem constant_one : 1 ≤ constant := by
  unfold constant
  norm_num

theorem small {M U W L E : ℝ}
    (hM : 1 ≤ M) (hU : M^3 ≤ U) (hW : M^3 ≤ W)
    (hL : 1 ≤ L) (hE0 : 0 ≤ E) (hE : E ≤ 2*M^5) :
    E^12 ≤ (constant*L^36)*M^46*U^2*W^4 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hLU : 1 ≤ constant*L^36 := by
    simpa using mul_le_mul constant_one (one_le_pow₀ hL (n:=36)) zero_le_one
      (zero_le_one.trans constant_one)
  have hEpow := pow_le_pow_left₀ hE0 hE 12
  have h2 : (2:ℝ)^12 ≤ constant*L^36 := by
    have hh : (2:ℝ)^12 ≤ constant := by unfold constant; norm_num
    simpa only [mul_one] using mul_le_mul hh (one_le_pow₀ hL (n:=36)) zero_le_one
      (zero_le_one.trans constant_one)
  have h62 : M^60 ≤ M^64 := pow_le_pow_right₀ hM (by decide)
  calc
    _ ≤ (2*M^5)^12 := hEpow
    _ = 2^12 * M^60 := by ring
    _ ≤ (constant*L^36)*M^64 := mul_le_mul h2 h62 (by positivity)
      (zero_le_one.trans hLU)
    _ = (constant*L^36)*M^46*(M^3)^2*(M^3)^4 := by ring
    _ ≤ _ := by gcongr

theorem finish {M U W L E S N m k T R Q : ℝ}
    (hM : 1 ≤ M) (hU : M^3 ≤ U) (hW : M^3 ≤ W) (hL : 1 ≤ L)
    (hE0 : 0 ≤ E) (hE : E ≤ M^5+M*S)
    (hS : S ≤ 4*L^3*N*k*m) (hN : 0 < N) (hT : 0 < T)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hrows : (N*m)^3 ≤ R^2*Q) (hsize : R ≤ M*N)
    (hinc : (k*R)^3*T^2 ≤ 125*M^13)
    (hcubic : Q ≤ 32*W*M*T) (hweights : N*k^3 ≤ M*(8*U)) :
    E^12 ≤ (constant*L^36)*M^46*U^2*W^4 := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hU0 : 0 ≤ U := (pow_nonneg hM0 _).trans hU
  have hW0 : 0 ≤ W := (pow_nonneg hM0 _).trans hW
  by_cases hsmall : E ≤ 2*M^5
  · exact small hM hU hW hL hE0 hsmall
  have hlarge : E ≤ 2*M*S := by linarith only [hsmall,hE]
  have hh := RectangleExactLayer.exact_layer_kernel hN hT hM0 hm hk hR hQ
    (mul_nonneg (by norm_num) hU0) hW0 (by norm_num) (by norm_num)
    hrows hsize hinc hcubic hweights
  have hb : E ≤ 2*M*(4*L^3*N*k*m) := hlarge.trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*M by positivity))
  calc
    _ ≤ (2*M*(4*L^3*N*k*m))^12 := pow_le_pow_left₀ hE0 hb 12
    _ = (((2*M)*(4*L^3))^12)*(N*k*m)^12 := by ring
    _ ≤ (((2*M)*(4*L^3))^12)*(125^2*32^4*M^34*(8*U)^2*W^4) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by unfold constant; ring

end RectangleRowNumeric
