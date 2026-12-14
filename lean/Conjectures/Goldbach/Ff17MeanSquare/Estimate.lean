import Conjectures.Goldbach.Ff17MeanSquare.Representation
import Conjectures.Goldbach.FqMonicThreeIrreducibles.CircleMethodPart1
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox FqMonicThree.Jet
open scoped BigOperators Classical
namespace FfBinary
noncomputable section

def err (n l : ℕ) := 5 * (n:ℝ) * Real.sqrt ((2:ℝ)^l * 2^(n-n/2))
theorem scaleEstimate {n l d j k : ℕ} (hn : 0<n) (hd : d+j ≤ n-n/2) :
    2*(2:ℝ)^(l/2) + (2:ℝ)^l *
      (((d+j-1:ℕ):ℝ)*Real.sqrt ((2:ℝ)^(d+j-k)/(2:ℝ)^l) + 2*d/(2:ℝ)^l) ≤ err n l := by
  let Q := (2:ℝ)^l
  let U := (2:ℝ)^(n-n/2)
  let S := Real.sqrt (Q*U)
  have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hU : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hqu : 1 ≤ Q*U := one_le_mul_of_one_le_of_one_le hQ hU
  have hs : S^2 = Q*U := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ S := Real.sqrt_nonneg _
  have hs1 : 1 ≤ S := by nlinarith
  have half : (2:ℝ)^(l/2) ≤ S := by
    apply le_of_sq_le_sq _ hs0
    rw [←pow_mul,hs]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show l/2*2≤l by omega)).trans
      (le_mul_of_one_le_right (by linarith : 0 ≤ Q) hU)
  have hq0 : 0<Q := by linarith
  have hrad : Q*Real.sqrt ((2:ℝ)^(d+j-k)/Q) ≤ S := by
    apply le_of_sq_le_sq _ hs0
    rw [mul_pow,Real.sq_sqrt (by positivity),hs]
    have hpow : (2:ℝ)^(d+j-k) ≤ U := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ = Q * 2^(d+j-k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hq0.le
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : ((d+j-1:ℕ):ℝ) ≤ n := by exact_mod_cast (show d+j-1≤n by omega)
  have h3 : (d:ℝ) ≤ n := by exact_mod_cast (show d≤n by omega)
  have hr := mul_le_mul h2 hrad (by positivity) (Nat.cast_nonneg n)
  change _ + Q * (_ * Real.sqrt (_ / Q) + 2*d/Q) ≤ 5*(n:ℝ)*S
  rw [mul_add,mul_div_cancel₀ _ hq0.ne']
  nlinarith [mul_le_mul_of_nonneg_right h1 hs0, mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α:=ℝ) n)]

variable (ψ : AddChar K ℂ)
theorem truncate (l : ℕ) (hl : 0<l) (a : V l) :
    ‖B ψ l l a - (2:ℂ)^l * realSpectrum a ψ none‖ ≤ 2*(2:ℝ)^(l/2) := by
  let w := fun p : F => (polyMangoldt K p : ℂ)*ψ (inputLinear a p)
  have e : B ψ l l a = ∑ p ∈ ps l, w p := by
    unfold B rawCoeffFourier
    apply Finset.sum_congr rfl; intro p hp
    have hm := ((mem_monicDegreePolys_iff K l p).mp (Finset.mem_filter.mp hp).1).1
    obtain ⟨hd,hi⟩ := (ps_iff l p).mp hp
    unfold w
    rw [polyMangoldt_eq_natDegree_of_irreducible hm hi,hd,input_character]
  have er : (2:ℂ)^l * realSpectrum a ψ none = ∑ p ∈ monicDegreePolys K l, w p := by
    rw [spectrum_as_true_sum]
    simp [w,flagNumber,actualTest,matchCoeff]
    field_simp
  rw [e,er,← Finset.sum_filter_add_sum_filter_not (monicDegreePolys K l) Irreducible w,ps,
    sub_add_cancel_left, norm_neg]
  apply (norm_sum_le _ _).trans
  have h := (properPower_mass_lt_two K l hl).le
  rw [cardK] at h
  simp only [w,norm_mul,AddChar.norm_apply,mul_one,Complex.norm_natCast]
  exact_mod_cast h

theorem compareB {n l d j k : ℕ} (hn : 0<n) (hl : 0<l) (hd : d+j≤n-n/2)
    (a : V l) (Z : ℂ)
    (h : ‖realSpectrum a ψ none-Z‖ ≤
      ((d+j-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(d+j-k)/(Fintype.card K:ℝ)^l)
        +2*d/(Fintype.card K:ℝ)^l) :
    ‖B ψ l l a - (2:ℂ)^l*Z‖ ≤ err n l := by
  rw [sizeK] at h
  norm_num only [Nat.cast_ofNat] at h
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((2:ℂ)^l*realSpectrum a ψ none) _).trans
  rw [←mul_sub,norm_mul,norm_pow,Complex.norm_ofNat]
  exact (add_le_add (truncate ψ l hl a) (mul_le_mul_of_nonneg_left h (by positivity))).trans
    (scaleEstimate hn hd)
end
end FfBinary
