import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.PhysicalStrip
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Budget
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
namespace Estermann
noncomputable section

theorem reciprocal_sum_bound {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    ∑ q ∈ Icc 1 N, (q:ℝ)⁻¹ ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  exact h.trans (add_le_add_right (Real.log_le_log (by exact_mod_cast hN)
    (by exact_mod_cast hNM)) _)

private theorem dyadic_factor {T : ℕ} {F x : ℝ} (ht : 0 < T) (hF : 1 ≤ F)
    (hx : 1 ≤ x) (hle : (T:ℝ) ≤ F*x) :
    1 + (Nat.log 2 T:ℝ) ≤ (1+(1+Real.log F)/Real.log 2)*(1+Real.log x) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (2:ℝ)^(Nat.log 2 T) ≤ T := by exact_mod_cast Nat.pow_log_le_self 2 ht.ne'
  have hl := (Real.le_log_of_pow_le (by norm_num : (0:ℝ)<2) hp).trans
    (Real.log_le_log (by exact_mod_cast ht) hle)
  rw [Real.log_mul (by linarith) (by linarith)] at hl
  have hle' : (Nat.log 2 T:ℝ) ≤ ((1+Real.log F)*(1+Real.log x))/Real.log 2 :=
    (le_div_iff₀ h2).2 (by nlinarith [mul_nonneg (Real.log_nonneg hF) (Real.log_nonneg hx)])
  calc
    _ ≤ (1+Real.log x) + ((1+Real.log F)*(1+Real.log x))/Real.log 2 := add_le_add (by linarith [Real.log_nonneg hx]) hle'
    _ = _ := by ring

theorem total_strip_budget (f : ℕ) (hf : 0 < f) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, 2 ≤ M →
    ∑ q ∈ Icc 1 M.sqrt, |(points q f M:ℝ)-mass q f M| ≤ A *
      (((M:ℝ)^(3/4+1/96:ℝ)*(M:ℝ)^(1/8:ℝ)+(M:ℝ)/(M:ℝ)^(1/8:ℝ))*(1+Real.log M)^2) := by
  obtain ⟨C,hC,box⟩ := fixed_modulus f hf (1/48) (by norm_num)
  let F := 1+(f:ℝ)
  let D := 1+(1+Real.log F)/Real.log 2
  have hF : 1 ≤ F := by dsimp [F]; linarith [Nat.cast_nonneg (α:=ℝ) f]
  have hFp : 0 < F := zero_lt_one.trans_le hF
  have hD : 0 < D := by
    dsimp [D]
    have := Real.log_nonneg hF
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let B := 3*C + F*C + 5*F*f
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro M hM
  let x : ℝ := M
  let Y := x^(1/2:ℝ)
  let U := x^(25/96:ℝ)
  let P := x^(1/8:ℝ)
  let Z := x/P
  let L := 1+Real.log x
  let T := (M+f).sqrt
  let K := ⌈P⌉₊
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ M by omega)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hP : 1 ≤ P := Real.one_le_rpow hx (by norm_num)
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hY : 0 < Y := Real.rpow_pos_of_pos hxp _
  have hU : 0 < U := Real.rpow_pos_of_pos hxp _
  have hZ : 0 < Z := div_pos hxp hPp
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hQ : (M.sqrt:ℝ) ≤ Y := by simpa [Y,x,← Real.sqrt_eq_rpow] using
    (Real.nat_sqrt_le_real_sqrt (a:=M))
  have hMF : x+f ≤ F*x := by
    dsimp [F]; nlinarith [mul_nonneg (Nat.cast_nonneg f) (sub_nonneg.mpr hx)]
  have hTac : (T:ℝ) ≤ F*x := (by dsimp [T,x]; exact_mod_cast (Nat.sqrt_le_self (M+f)) :
    (T:ℝ) ≤ x+f) |>.trans hMF
  have hT : (T:ℝ) ≤ F*Y := by
    calc
      (T:ℝ) ≤ Real.sqrt (x+f) := by simpa [T,x] using (Real.nat_sqrt_le_real_sqrt (a:=M+f))
      _ ≤ Real.sqrt (F*x) := Real.sqrt_le_sqrt hMF
      _ = Real.sqrt F * Y := by rw [Real.sqrt_mul hFp.le, Real.sqrt_eq_rpow x]
      _ ≤ F*Y := by
        apply mul_le_mul_of_nonneg_right _ hY.le
        rw [Real.sqrt_eq_rpow]
        simpa using Real.rpow_le_rpow_of_exponent_le hF (by norm_num : (1/2:ℝ) ≤ 1)
  have hK : P ≤ (K:ℝ) := Nat.le_ceil _
  have hKpos : 0 < K := by exact_mod_cast (hPp.trans_le hK)
  have hK2 : (K:ℝ) ≤ 2*P := (Nat.ceil_lt_add_one hPp.le).le.trans (by linarith)
  have hYz : Y ≤ Z := by
    apply (le_div_iff₀ hPp).2
    dsimp [Y,P]
    rw [← Real.rpow_add hxp]
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2+1/8:ℝ) ≤ 1)
  have hzK : (x+f)/(K:ℝ) ≤ F*Z := by
    calc
      _ ≤ (F*x)/P := by gcongr
      _ = _ := by dsimp [Z]; ring
  have hdy : 1+(Nat.log 2 T:ℝ) ≤ D*L :=
    dyadic_factor (Nat.sqrt_pos.mpr (by omega)) hF hx hTac
  let V := F*Y*C*U + 5*F*Z*f
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hsingle (q : ℕ) (hq : q ∈ Icc 1 M.sqrt) :
      |(points q f M:ℝ)-mass q f M| ≤ (D*L)*(3*P*C*U + V*(q:ℝ)⁻¹) := by
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
    have hqp : 0 < (q:ℝ) := by exact_mod_cast hq1
    have hqpow : (q:ℝ)^(1/2+1/48:ℝ) ≤ U := by
      calc
        _ ≤ Y^(1/2+1/48:ℝ) := Real.rpow_le_rpow hqp.le
          ((by exact_mod_cast hq2 : (q:ℝ) ≤ M.sqrt).trans hQ) (by norm_num)
        _ = U := by dsimp [Y,U]; rw [← Real.rpow_mul hxp.le]; norm_num
    have hs := box M q K hM hq1 (by simpa [pow_two] using Nat.le_sqrt.mp hq2) hKpos
    change _ ≤ (1+(Nat.log 2 T:ℝ))*((1+(K:ℝ)+(T:ℝ)/q)*(C*(q:ℝ)^(1/2+1/48:ℝ))+
      (2*(T:ℝ)+3*((M:ℝ)+f)/K)*(f/q:ℝ)) at hs
    have hb : 1+(K:ℝ)+(T:ℝ)/q ≤ 3*P+F*Y/q := by
      have := div_le_div_of_nonneg_right hT hqp.le
      linarith
    have he : 2*(T:ℝ)+3*(x+f)/K ≤ 5*F*Z := by
      have h1 := hT.trans (mul_le_mul_of_nonneg_left hYz hFp.le)
      linarith only [h1,hzK,show 3*(x+f)/(K:ℝ) = 3*((x+f)/K) by ring]
    refine hs.trans (mul_le_mul hdy ?_ (by positivity) (by positivity))
    calc
      _ ≤ (3*P+F*Y/q)*(C*U) + (5*F*Z)*(f/q:ℝ) := add_le_add (mul_le_mul hb (mul_le_mul_of_nonneg_left hqpow hC.le)
          (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right he (by positivity))
      _ = _ := by dsimp [V]; simp only [div_eq_mul_inv]; ring
  have hrec := reciprocal_sum_bound (N:=M.sqrt) (M:=M)
    (Nat.sqrt_pos.mpr (by omega)) (Nat.sqrt_le_self M)
  have hsum :
      ∑ q ∈ Icc 1 M.sqrt, (3*P*C*U + V*(q:ℝ)⁻¹) ≤ Y*(3*P*C*U) + V*L := by
    rw [sum_add_distrib,← mul_sum (Icc 1 M.sqrt) (fun q : ℕ => (q:ℝ)⁻¹) V]
    simp only [sum_const, nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel]
    exact add_le_add (mul_le_mul_of_nonneg_right hQ (by positivity))
      (mul_le_mul_of_nonneg_left hrec hV)
  let W := Y*U*P + Z
  have h1 : Y*(3*P*C*U) ≤ (3*C)*W := by dsimp [W]; nlinarith [mul_nonneg hC.le hZ.le]
  have h2 : Y*U ≤ W := by
    dsimp [W]; nlinarith [mul_nonneg (mul_nonneg hY.le hU.le) (sub_nonneg.mpr hP)]
  have h3 : Z ≤ W := by dsimp [W]; linarith [mul_nonneg (mul_nonneg hY.le hU.le) hPp.le]
  have hvw : V ≤ (F*C+5*F*f)*W := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ F*C by positivity)
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 5*F*(f:ℝ) by positivity)
    dsimp [V]; linarith only [‹F*C*(Y*U) ≤ _›,‹5*F*↑f*Z ≤ _›]
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have htotal : Y*(3*P*C*U)+V*L ≤ B*W*L := by
    have h1' := h1.trans (le_mul_of_one_le_right (show 0 ≤ 3*C*W by positivity) hL)
    have h2' := mul_le_mul_of_nonneg_right hvw (zero_lt_one.trans_le hL).le
    dsimp [B]; linarith only [h1',h2']
  have hWU : Y*U = x^(3/4+1/96:ℝ) := by dsimp [Y,U]; rw [← Real.rpow_add hxp]; norm_num
  calc
    _ ≤ ∑ q ∈ Icc 1 M.sqrt, (D*L)*(3*P*C*U + V*(q:ℝ)⁻¹) := sum_le_sum hsingle
    _ = _ := (mul_sum ..).symm
    _ ≤ (D*L)*(B*W*L) := mul_le_mul_of_nonneg_left (hsum.trans htotal) (by positivity)
    _ = _ := by dsimp only [W]; rw [hWU]; dsimp only [P,Z,L,x]; ring

theorem total_strip (f : ℕ) (hf : 0 < f) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, 2 ≤ M →
      ∑ q ∈ Icc 1 M.sqrt, |(points q f M:ℝ)-mass q f M| ≤ A * (M:ℝ)^(29/32:ℝ) := by
  obtain ⟨C,hC,h⟩ := total_strip_budget f hf
  refine ⟨C*(2*97^2),by positivity,fun M hM => ?_⟩
  have hx : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  exact (h M hM).trans ((mul_le_mul_of_nonneg_left (budget_absorption hx) hC.le).trans_eq
    (mul_assoc ..).symm)

end
end Estermann
