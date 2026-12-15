import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportResidues
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- JetUnit -/
namespace Chowla02
open Polynomial

noncomputable def jetUnit (B R ξ : R3) : R3 := (R*ξ) %ₘ (B^2)

variable {B R Y D : R3}

/-- Reduction modulo B² respects multiplication by the same unit in both
coordinates, for every divisor of B². -/
theorem jetUnit_dvd_of_dvd_sq (hc : IsCoprime B R) (hD : D ∣ B^2) (c d ξ ζ : R3) :
    D ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ D ∣ d^3*ξ - c^3*ζ := by
  have hR : IsCoprime D R :=
    (show IsCoprime (B^2) R from hc.pow_left).of_isCoprime_of_dvd_left hD
  have he (t : R3) : D ∣ jetUnit B R t - R*t := hD.trans (dvd_modByMonic_sub _ _)
  refine Iff.trans ?_ hR.dvd_mul_left_iff
  apply dvd_iff_dvd_of_dvd_sub
  convert dvd_sub (dvd_mul_of_dvd_right (he ξ) (d^3))
    (dvd_mul_of_dvd_right (he ζ) (c^3)) using 1
  ring

theorem jetUnit_dvd (hc : IsCoprime B R) (hY : Y ∣ B) (c d ξ ζ : R3) :
    Y ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ Y ∣ d^3*ξ - c^3*ζ :=
  jetUnit_dvd_of_dvd_sq hc (hY.trans (dvd_pow_self _ (by decide))) c d ξ ζ

theorem jetUnit_dvd_sq (hc : IsCoprime B R) (hY : Y ∣ B) (c d ξ ζ : R3) :
    Y^2 ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ Y^2 ∣ d^3*ξ - c^3*ζ :=
  jetUnit_dvd_of_dvd_sq hc (by rw [sq, sq]; exact mul_dvd_mul hY hY) c d ξ ζ

/-- Multiplication by R permutes canonical representatives modulo B². -/
theorem jetUnit_bijective (hB : B.Monic) (hc : IsCoprime B R) :
    Function.Bijective (fun ξ : V3 (B^2).natDegree => residue3 (hB.pow 2) (R*ξ.val)) := by
  let _ := boxFintype (B^2).natDegree
  apply Function.Injective.bijective_of_finite
  intro ξ ζ he
  have hd : B^2 ∣ R*ξ.val - R*ζ.val := by
    rw [← residue3_zero (hB.pow 2), map_sub, sub_eq_zero]
    exact he
  rw [← mul_sub] at hd
  have hR : IsCoprime (B^2) R := hc.pow_left
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlow := natDegree_le_of_dvd (hR.dvd_of_dvd_mul_left hd) hn
  have hhi : (ξ.val - ζ.val).natDegree < (B^2).natDegree :=
    (natDegree_lt_iff_degree_lt hn).mpr
      (mem_degreeLT.mp ((V3 _).sub_mem ξ.property ζ.property))
  exact hhi.not_ge hlow

end Chowla02

/- JetShear -/
namespace Chowla02
open Polynomial

variable {K : Type*} [Field K] {R : R3}

/-- Pull a linear phase on the value and derivative back along multiplication by R. -/
theorem jetShear_twist (φ : R3 →+* K) (R X : R3) (l α : K) :
    l*φ (R*X) + α*φ (derivative (R*X)) =
      (l*φ R + α*φ (derivative R))*φ X + (α*φ R)*φ (derivative X) := by
  rw [derivative_mul, map_add, map_mul, map_mul, map_mul]
  ring

theorem jetShear_affine (φ : R3 →+* K) (R A X : R3) (l α : K) :
    l*φ (A + R*X) + α*φ (derivative (A + R*X)) =
      (l*φ A + α*φ (derivative A)) +
      ((l*φ R + α*φ (derivative R))*φ X + (α*φ R)*φ (derivative X)) := by
  rw [← jetShear_twist, map_add, map_add, map_add]
  ring

/-- The derivative coordinates are scaled by the same nonzero factor. -/
theorem jetShear_deriv (φ : R3 →+* K) (hR : φ R ≠ 0) (u v α β : K) :
    v*(α*φ R) - u*(β*φ R) = 0 ↔ v*α - u*β = 0 := by
  rw [show v*(α*φ R) - u*(β*φ R) = (v*α - u*β)*φ R by ring,
    mul_eq_zero, or_iff_left hR]

/-- The two simultaneous linear relations are preserved in both directions.
The first relation alone acquires a multiple of the second. -/
theorem jetShear_rows (φ : R3 →+* K) (hR : φ R ≠ 0) (u v l α k β : K) :
    (v*(l*φ R + α*φ (derivative R)) - u*(k*φ R + β*φ (derivative R)) = 0 ∧
      v*(α*φ R) - u*(β*φ R) = 0) ↔ (v*l - u*k = 0 ∧ v*α - u*β = 0) := by
  rw [jetShear_deriv φ hR]
  apply and_congr_left
  intro h
  rw [show v*(l*φ R + α*φ (derivative R)) - u*(k*φ R + β*φ (derivative R)) =
    (v*l - u*k)*φ R + (v*α - u*β)*φ (derivative R) by ring,
    h, zero_mul, add_zero, mul_eq_zero, or_iff_left hR]

theorem jetShear_W (R E F : R3) : W (R*E) (R*F) = R^2 * W E F :=
  W_mul_both R E F

theorem jetShear_W_affine (R A B E F : R3) :
    W (A + R*E) (B + R*F) =
      W A B + W A (R*F) + W (R*E) B + R^2 * W E F := by
  rw [← jetShear_W]
  simp only [W, map_add]
  ring

end Chowla02

/- JetUnitShort -/
namespace Chowla02
open Polynomial
variable {B : R3}

theorem jetUnit_affine (hB : B.Monic) (R ξ A x : R3) :
    res3 (B^2) (ξ*(A+R*x)) =
      res3 (B^2) (ξ*A) + res3 (B^2) (jetUnit B R ξ * x) := by
  rw [mul_add, res3_add, mul_left_comm ξ R x, ← mul_assoc R]
  congr 1
  symm
  apply res3_congr (hB.pow 2)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) x

theorem jetUnit_short (hB : B.Monic) (R ξ A : R3) (m : ℕ) :
    (∀ x : V3 m, res3 (B^2) (ξ*(A+R*x.val)) = res3 (B^2) (ξ*A)) ↔
    jetUnit B R ξ = 0 ∨ (jetUnit B R ξ).natDegree + m < 2*B.natDegree := by
  constructor
  · intro h
    rw [← hB.natDegree_pow]
    refine res3_short (hB.pow 2) (degree_modByMonic_lt _ (hB.pow 2)) ?_
    intro x hx
    have he := h ⟨x,mem_degreeLT.mpr hx⟩
    rw [jetUnit_affine hB, add_eq_left] at he
    exact he
  · intro hs x
    rw [jetUnit_affine hB, add_eq_left]
    rcases hs with hz | hs
    · rw [hz, zero_mul, res3_zero]
    by_cases hx : x.val = 0
    · rw [hx, mul_zero, res3_zero]
    have h := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
    apply res3_zero_of_degree
    rw [natDegree_pow]
    have : (jetUnit B R ξ * x.val).natDegree ≤ (jetUnit B R ξ).natDegree + x.val.natDegree :=
      natDegree_mul_le
    omega

end Chowla02

/- SlopeSupport -/
namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem lineMode_vanish (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z k α β : K) (hb : β ≠ 0) :
    lineMode ψ z k α β = 0 := by
  have hv : ∑ d : K, ψ (β*d) = 0 := by
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ β hb) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  unfold lineMode
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  simp only [AddChar.map_add_eq_mul, ← mul_sum, hv, mul_zero]

theorem slopeMode_support (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z u v l k α β : K)
    (h : slopeMode ψ z u v l k α β ≠ 0) : v*α-u*β = 0 := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · simp [hu,hv]
    by_cases ha : α = 0
    · simp [ha,hu]
    rw [slopeMode_swap, hu, slopeMode_axis ψ z v k l β α hv,
      lineMode_vanish ψ hp _ _ _ _ ha] at h
    exact (h rfl).elim
  have hs : β-α*(v/u) = 0 := by
    by_contra hb
    rw [slopeMode_shear ψ z u v l k α β (v/u), mul_div_cancel₀ _ hu, sub_self,
      slopeMode_axis ψ z u l _ α _ hu, lineMode_vanish ψ hp _ _ _ _ hb] at h
    exact h rfl
  rw [sub_eq_zero.mp hs, sub_eq_zero, mul_left_comm u, mul_div_cancel₀ _ hu, mul_comm]


theorem slopeMode_support_affine (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (φ : R3 →+* K) (R : R3) (hR : φ R ≠ 0)
    (z u v l k α β : K)
    (h : slopeMode ψ z u v (l*φ R + α*φ (Polynomial.derivative R))
      (k*φ R + β*φ (Polynomial.derivative R)) (α*φ R) (β*φ R) ≠ 0) :
    v*α - u*β = 0 :=
  (jetShear_deriv φ hR u v α β).mp (slopeMode_support ψ hp _ _ _ _ _ _ _ h)

end Chowla02

/- JetSplit -/
namespace Chowla02
open Polynomial

variable {P T : R3}

/-- A single pair of Bézout coefficients splits every numerator. -/
theorem jetSplit (hP : P.Monic) (hT : T.Monic) (hc : IsCoprime P T) :
    ∃ J K : R3, P ∣ T*J-1 ∧ T ∣ P*K-1 ∧
      ∀ ξ X : R3, res3 (P*T) (ξ*X) =
        res3 P (J*ξ*X) + res3 T (K*ξ*X) := by
  obtain ⟨K, J, h⟩ := hc
  refine ⟨J, K, ⟨-K, ?_⟩, ⟨-J, ?_⟩, ?_⟩
  · rw [← h]
    ring
  · rw [← h]
    ring
  intro ξ X
  rw [← res3_split hP hT]
  apply congrArg (res3 (P*T))
  calc
    ξ*X = (K*P + J*T)*(ξ*X) := by rw [h, one_mul]
    _ = T*(J*ξ*X) + P*(K*ξ*X) := by ring

/-- The same decomposition for a phase on jets modulo the squared modulus. -/
theorem jetSplit_sq (hP : P.Monic) (hT : T.Monic) (hc : IsCoprime P T) :
    ∃ J K : R3, P^2 ∣ T^2*J-1 ∧ T^2 ∣ P^2*K-1 ∧
      ∀ ξ X : R3, res3 ((P*T)^2) (ξ*X) =
        res3 (P^2) (J*ξ*X) + res3 (T^2) (K*ξ*X) := by
  rw [mul_pow]
  exact jetSplit (hP.pow 2) (hT.pow 2) hc.pow_left.pow_right

end Chowla02

/- JetLocal -/
namespace Chowla02
open Polynomial

variable {P T ξ ζ J l k α β : R3}

/-- Convert a numerator modulo P² into a value and a derivative coefficient. -/
theorem jetLocal_expand (hP : P.Monic) (hd : P ∣ ξ-derivative P*α) :
    ∃ l : R3, ∀ x : R3,
      res3 (P^2) (ξ*x) = res3 P (l*x+α*derivative x) := by
  obtain ⟨C,hC⟩ := hd
  refine ⟨C+derivative α, fun x => ?_⟩
  have he : P*((C+derivative α)*x + α*derivative x) = ξ*x + W P (α*x) := by
    rw [W, hasseDeriv_one, derivative_mul, sub_eq_iff_eq_add.mp hC]
    ring
  rw [← res3_scale hP hP, ← sq, he, res3_add, res3_W_zero hP, add_zero]

/-- Both columns can use the same inverse of T² modulo P². -/
theorem jetLocal_choice (hP : P.Monic) (hd : IsCoprime P (derivative P))
    (hJ : P^2 ∣ T^2*J-1) (ξ : R3) :
    ∃ l α : R3, P ∣ ξ-T^2*derivative P*α ∧
      ∀ x : R3, res3 (P^2) (J*ξ*x) = res3 P (l*x+α*derivative x) := by
  obtain ⟨u,v,hu⟩ := hd
  let α := v*(J*ξ)
  have ha : P ∣ J*ξ - derivative P*α := by
    refine ⟨u*(J*ξ), ?_⟩
    have ht := congrArg (fun s : R3 => s*(J*ξ)) hu
    unfold α
    linear_combination -ht
  obtain ⟨l,hl⟩ := jetLocal_expand hP ha
  refine ⟨l,α,?_,hl⟩
  have hJ' : P ∣ T^2*J-1 := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hJ
  convert dvd_sub (dvd_mul_of_dvd_right ha (T^2)) (dvd_mul_of_dvd_left hJ' ξ) using 1
  ring

theorem jetLocal_dvd (hξ : P ∣ ξ-T^2*derivative P*α)
    (hζ : P ∣ ζ-T^2*derivative P*β)
    {c d : R3} (hd : P ∣ d^3*α-c^3*β) :
    P ∣ d^3*ξ-c^3*ζ := by
  have ht := dvd_add (dvd_sub (dvd_mul_of_dvd_right hξ (d^3))
    (dvd_mul_of_dvd_right hζ (c^3))) (dvd_mul_of_dvd_right hd (T^2*derivative P))
  convert ht using 1
  ring

end Chowla02

/- JetResidueChar -/
namespace Chowla02
open Polynomial

variable {P : R3}

/-- Evaluate the top coefficient of the canonical remainder in the quotient. -/
noncomputable def jetResidueChar (hP : P.Monic) : AddChar (AdjoinRoot P) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    (((lcoeff (ZMod 3) (P.natDegree-1)).comp (AdjoinRoot.modByMonicHom hP)).toAddMonoidHom)

theorem jetResidueChar_mk (hP : P.Monic) (x : R3) :
    jetResidueChar hP (AdjoinRoot.mk P x) = ZMod.stdAddChar (res3 P x) := by
  change ZMod.stdAddChar ((AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P x)).coeff
    (P.natDegree-1)) = _
  rw [AdjoinRoot.modByMonicHom_mk]
  rfl

theorem jetResidueChar_ne_one (hP : P.Monic) (hd : 0 < P.natDegree) :
    jetResidueChar hP ≠ 1 := by
  have hlt : ((X : R3)^(P.natDegree-1)).degree < P.degree := by
    rw [degree_X_pow, degree_eq_natDegree hP.ne_zero, Nat.cast_lt]
    omega
  intro he
  have h := DFunLike.congr_fun he (AdjoinRoot.mk P (X^(P.natDegree-1)))
  rw [jetResidueChar_mk, res3, (modByMonic_eq_self_iff hP).mpr hlt, coeff_X_pow_self,
    one_apply, ← AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)] at h
  exact one_ne_zero (ZMod.injective_stdAddChar h)

theorem jetResidueChar_exists (hP : P.Monic) (hi : Irreducible P) :
    ∃ ψ : AddChar (AdjoinRoot P) ℂ, ψ ≠ 1 ∧
      ∀ x : R3, ψ (AdjoinRoot.mk P x) = ZMod.stdAddChar (res3 P x) :=
  ⟨jetResidueChar hP, jetResidueChar_ne_one hP hi.natDegree_pos, jetResidueChar_mk hP⟩

end Chowla02

/- JetSupportDivisor -/
namespace Chowla02
open Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A nonvanishing local transform forces the raw polynomial congruence,
also after a common affine change of the two columns. -/
theorem jetSupportDivisor {P T ξ ζ α β : R3}
    (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (R c d : R3) (hR : φ R ≠ 0) (z l k : K)
    (hξ : P ∣ ξ-T^2*derivative P*α) (hζ : P ∣ ζ-T^2*derivative P*β)
    (h : slopeMode ψ z ((φ c)^3) ((φ d)^3) (l*φ R + φ α*φ (derivative R))
      (k*φ R + φ β*φ (derivative R)) (φ α*φ R) (φ β*φ R) ≠ 0) :
    P ∣ d^3*ξ-c^3*ζ := by
  apply jetLocal_dvd hξ hζ
  rw [← hφ, map_sub, map_mul, map_mul, map_pow, map_pow]
  exact slopeMode_support_affine ψ hp φ R hR _ _ _ _ _ _ _ h

/-- The value-derivative phase and the residual phase at T are obtained
from the very same modulus-square frequency. -/
theorem jetChar_split {P T : R3} (hP : P.Monic) (hT : T.Monic)
    (hc : IsCoprime P T) (hd : IsCoprime P (derivative P)) (ξ : R3) :
    ∃ l α s : R3, P ∣ ξ-T^2*derivative P*α ∧
      ∀ x : R3, ZMod.stdAddChar (res3 ((P*T)^2) (ξ*x)) =
        jetResidueChar hP (AdjoinRoot.mk P l * AdjoinRoot.mk P x +
          AdjoinRoot.mk P α * AdjoinRoot.mk P (derivative x)) *
        ZMod.stdAddChar (res3 (T^2) (s*x)) := by
  obtain ⟨J,K',hJ,_,hs⟩ := jetSplit_sq hP hT hc
  obtain ⟨l,α,hα,hl⟩ := jetLocal_choice hP hd hJ ξ
  refine ⟨l,α,K'*ξ,hα,fun x => ?_⟩
  rw [hs, hl, AddChar.map_add_eq_mul, ← map_mul (AdjoinRoot.mk P),
    ← map_mul (AdjoinRoot.mk P), ← map_add (AdjoinRoot.mk P), jetResidueChar_mk]

end Chowla02

/- Local source credit: Chowla02, Task02Twist.lean. The proof text is included here. -/
