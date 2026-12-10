import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreQuotient
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFrobeniusMatrix

namespace LiouvilleEvenInput

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27b2C
open scoped Classical

variable {K : Type*} [Field K]

/-- Units do not affect either a square divisibility mask or the sign of its quotient. -/
theorem masked_C_mul {L : ℕ} (h d : Fin L → K[X]) (F : K[X]) {s : K} (hs : s ≠ 0) :
    LiouvilleFrobeniusMatrix.masked (fun i => C s * h i) d (C s*F) = LiouvilleFrobeniusMatrix.masked h d F := by
  unfold LiouvilleFrobeniusMatrix.masked
  simp only [← mul_add]
  have hu : IsUnit (C s : K[X]) := (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  have hdvd (i) : d i ^ 2 ∣ C s * (F+h i) ↔ d i ^2 ∣ F+h i := by
    exact hu.dvd_mul_left
  simp_rw [hdvd]
  split_ifs with hh
  · apply prod_congr rfl
    intro i _
    change muK ((C s*(F+h i)) / (d i)^2) = _
    rw [EuclideanDomain.mul_div_assoc _ (hh i), muK_C_mul hs]
    rfl
  · rfl

variable [Fintype K] [CharP K 2]

/-- The degree and leading coefficient used by the even infinite-place sign survive
division by the same short monic polynomial. -/
theorem quotient_sign {c : K} (hc : c ≠ 0) {m k : ℕ} (hk : 1 ≤ k)
    {Fbase δ M Z d : K[X]} (hF : Fbase.Monic) (hFd : Fbase.natDegree = m)
    (hM : M.Monic) (hMd : M.natDegree = m-k)
    (hd : d.Monic) (hdm : 2*k+d.natDegree ≤ m) (hδ : δ.natDegree ≤ m-2*k)
    (hcop : IsCoprime ((C c⁻¹*(Fbase+δ)) /ₘ d) (M /ₘ d))
    (hZ : (M /ₘ d)^2 ∣ ((C c⁻¹*(Fbase+δ)) /ₘ d)*Z-1) :
    muK ((((C c⁻¹*(Fbase+δ)) /ₘ d)^2 + X*(M /ₘ d)^2)) =
      evenInfSignK (Fbase /ₘ d) (C c*(M /ₘ d)) *
        signZ2 (trK (phiDFK (M /ₘ d) ((C c⁻¹*(Fbase+δ)) /ₘ d) Z)) := by
  let B := Fbase /ₘ d
  let Δ := δ /ₘ d
  let N := M /ₘ d
  have hmB : B.Monic := by
    unfold B Monic
    have hbound : d.natDegree ≤ Fbase.natDegree := by omega
    rw [leadingCoeff_divByMonic_of_monic hd (by
      rw [degree_eq_natDegree hd.ne_zero, degree_eq_natDegree hF.ne_zero]
      exact_mod_cast hbound), hF.leadingCoeff]
  have hmN : N.Monic := by
    unfold N Monic
    have hbound : d.natDegree ≤ M.natDegree := by omega
    rw [leadingCoeff_divByMonic_of_monic hd (by
      rw [degree_eq_natDegree hd.ne_zero, degree_eq_natDegree hM.ne_zero]
      exact_mod_cast hbound), hM.leadingCoeff]
  have hhB : B.natDegree=m-d.natDegree := by dsimp only [B]; rw [natDegree_divByMonic _ hd,hFd]
  have hhN : N.natDegree=m-k-d.natDegree := by dsimp only [N]; rw [natDegree_divByMonic _ hd,hMd]
  have hhΔ : Δ.natDegree=δ.natDegree-d.natDegree := natDegree_divByMonic _ hd
  have he (V : K[X]) : (C c⁻¹*V) /ₘ d = C c⁻¹*(V /ₘ d) := by
    simpa only [smul_eq_C_mul] using (Polynomial.smul_divByMonic (q := d) c⁻¹ V)
  have heq : (C c⁻¹*(Fbase+δ)) /ₘ d = C c⁻¹*(B+Δ) := by rw [he,add_divByMonic]
  rw [heq] at hcop hZ ⊢
  have hCG : C c*(C c⁻¹*(B+Δ))=B+Δ := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have hcC : IsCoprime (C c) N := ⟨C c⁻¹, 0, by simp [← map_mul, inv_mul_cancel₀ hc]⟩
  have hcop' : IsCoprime (B+Δ) N := hCG ▸ hcC.mul_left hcop
  have hscale : (B+Δ)^2 + X*(C c*N)^2 = C (c^2) * ((C c⁻¹*(B+Δ))^2+X*N^2) := by
    conv_lhs => rw [← hCG]
    rw [map_pow]; ring
  have hmu := muK_frob_single_even hmB hhB hc hmN hhN rfl (by omega) (by omega) hcop' hZ
  rw [hscale,muK_C_mul (pow_ne_zero 2 hc)] at hmu
  exact hmu

end LiouvilleEvenInput
