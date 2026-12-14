import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleQuotientControl
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleTriplePatterns

namespace RectangleExactLayer
open Finset
open scoped Classical

theorem fiber_weight_bound {I J : Type*} [DecidableEq J] (S : Finset I) (T : Finset J)
    (f : I → J) (b : I → ℕ) (w : J → ℕ) (D : ℕ)
    (hm : ∀ i∈S, f i∈T) (hb : ∀ i∈S, b i≤w (f i))
    (hf : ∀ j∈T, (S.filter (fun i => f i = j)).card ≤ D) :
    (∑ i∈S, b i) ≤ D * ∑ j∈T, w j := by
  calc
    _ ≤ ∑ i∈S, w (f i) := Finset.sum_le_sum hb
    _ = ∑ j∈T, ∑ i∈S.filter (fun i => f i = j), w (f i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hm _
    _ ≤ ∑ j∈T, D*w j := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ = ∑ _i∈S.filter (fun i => f i = j), w j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = (S.filter (fun i => f i = j)).card*w j := by simp
        _ ≤ D*w j := Nat.mul_le_mul_right _ (hf j hj)
    _ = _ := by rw [Finset.mul_sum]

theorem exact_class_cubes (B V : Finset ℤ) (P : Finset ℤ) (S : ℤ → Finset ℤ)
    (D : ℤ → ℤ → Finset ℤ) (T L : ℕ)
    (ha : ∀ a∈P, 0<a)
    (hS : ∀ a∈P, ∀ r∈S a, 0≤r ∧ r<a)
    (hT : ∀ a∈P, ∀ r∈S a, (V.filter (fun y => y % a=r)).card≤T)
    (hC : ∀ U F : Finset ℤ, (∑ d∈F, ((RectangleQuotientControl.addRow B U d).card)^3)≤L*U.card^2) :
    (∑ a∈P, ∑ r∈S a, ∑ d∈D a r,
      ((RectangleQuotientControl.row B V a (a*d-r)).card)^3) ≤
      L*T*(∑ a∈P, ∑ r∈S a, (V.filter (fun y => y % a=r)).card) := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a hA
  apply Finset.sum_le_sum
  intro r hR
  have h := hS a hA r hR
  refine (RectangleQuotientControl.control_per_class B V (ha a hA) h.1 h.2 (D a r) L hC).trans ?_
  rw [pow_two,←mul_assoc]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul_left _ (hT a hA r hR)

theorem exact_layer_kernel {M N m k T R Q U W C L : ℝ}
    (hN : 0 < N) (hT : 0 < T)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hW : 0 ≤ W) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hrows : (N*m)^3≤R^2*Q)
    (hsize : R≤M*N)
    (hinc : (k*R)^3*T^2≤C*M^13)
    (hcubic : Q≤L*W*M*T)
    (hweights : N*k^3≤M*U) :
    (N*k*m)^12≤C^2*L^4*M^34*U^2*W^4 := by
  have hlo : N*m^3≤L*M^3*W*T := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<N^2)
    calc
      (N*m^3)*N^2 = (N*m)^3 := by ring
      _ ≤ R^2*Q := hrows
      _ ≤ (M*N)^2*(L*W*M*T) := by gcongr
      _ = (L*M^3*W*T)*N^2 := by ring
  have hhi : (N*m)^9*k^6*T≤C^2*L^3*M^29*W^3 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<T^3)
    calc
      ((N*m)^9*k^6*T)*T^3 = ((N*m)^3)^3*(k^6*T^4) := by ring
      _ ≤ (R^2*Q)^3*(k^6*T^4) := by gcongr
      _ = ((k*R)^3*T^2)^2*Q^3 := by ring
      _ ≤ (C*M^13)^2*(L*W*M*T)^3 := by gcongr
      _ = (C^2*L^3*M^29*W^3)*T^3 := by ring
  have hmix : N^10*m^12*k^6≤C^2*L^4*M^32*W^4 := by
    apply le_of_mul_le_mul_right _ hT
    calc
      (N^10*m^12*k^6)*T = (N*m^3)*((N*m)^9*k^6*T) := by ring
      _ ≤ (L*M^3*W*T)*(C^2*L^3*M^29*W^3) := by gcongr
      _ = (C^2*L^4*M^32*W^4)*T := by ring
  calc
    (N*k*m)^12 = (N^10*m^12*k^6)*(N*k^3)^2 := by ring
    _ ≤ (C^2*L^4*M^32*W^4)*(M*U)^2 := by gcongr
    _ = _ := by ring

theorem row_to_endpoint {M E U W K₁ K₂ K₃ : ℝ}
    (hE : 0 ≤ E) (hU : 0 < U) (hW : 0 < W)
    (hM : 0 ≤ M) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂) (hK₃ : 0≤K₃)
    (h1 : E^12≤K₁*M^46*U^2*W^4)
    (h2 : E^12≤K₂*M^46*W^2*U^4)
    (h3 : E^3*(U*W)≤K₃*M^23) :
    E^42≤K₁*K₂*K₃^6*M^230 := by
  apply le_of_mul_le_mul_right _ (by positivity : 0<(U*W)^6)
  calc
    E^42*(U*W)^6 = (E^12*E^12)*(E^3*(U*W))^6 := by ring
    _ ≤ ((K₁*M^46*U^2*W^4)*(K₂*M^46*W^2*U^4))*(K₃*M^23)^6 := by gcongr
    _ = _ := by ring

theorem log_orientation {e n a b t u w : ℝ}
    (hE : e≤1+n+a+b) (hA : n+3*a≤1+u)
    (hL : n+3*b≤3+w+t)
    (hH : 3*n+2*a+3*b+t/3≤(29:ℝ)/3+w) :
    e≤(23:ℝ)/6+u/6+w/3 := by linarith

theorem strict_bound {e g u w : ℝ} (hU : u+w=2*g)
    (hP : e≤(23:ℝ)/3-(2:ℝ)*g/3)
    (hA : e≤(23:ℝ)/6+u/6+w/3) (hB : e≤(23:ℝ)/6+w/6+u/3) :
    e≤(115:ℝ)/21 := by linarith

theorem exponent_margin : (11:ℚ)/2-115/21=1/42 := by norm_num

end RectangleExactLayer
