import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSError
open Finset Filter Real ChenG3SwitchedUpper ConvBV
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {x R L M K : ℕ} {η σ γ C : ℝ} {D : Finset ℕ}

lemma radius_ok (hg : 0 < γ) (hs : 2*γ < σ) (hu : σ < 1/2) :
    ∀ᶠ x : ℕ in atTop, let R := radius γ (2*x)
      1 ≤ R ∧ R < x ∧ R^2 ≤ ⌊(x:ℝ)^σ⌋₊ ∧ ⌊(x:ℝ)^σ⌋₊ ≤ x := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop ((2:ℝ)^(2*γ))]
    with x hx ht
  intro R
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have h₂ : (1:ℝ) ≤ (2*x:ℕ) := by exact_mod_cast (show 1 ≤ 2*x by omega)
  have h₁ : 1 ≤ R := Nat.le_floor (by simpa using Real.one_le_rpow h₂ hg.le)
  have h₃ : R^2 ≤ ⌊(x:ℝ)^σ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ (((2*x:ℕ):ℝ)^γ)^2 := by gcongr;exact Nat.floor_le (by positivity)
      _ = (2:ℝ)^(2*γ) * (x:ℝ)^(2*γ) := by
        rw [←Real.rpow_mul_natCast (by positivity)]
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity),mul_comm γ]
      _ ≤ (x:ℝ)^(σ-2*γ) * (x:ℝ)^(2*γ) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by rw [←Real.rpow_add (by positivity),sub_add_cancel]
  have h₄ : ⌊(x:ℝ)^σ⌋₊ < x := by
    apply (Nat.floor_lt (by positivity)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt hx' (show σ < 1 by linarith)
  exact ⟨h₁,lt_of_le_of_lt (Nat.le_self_pow (by decide : 2≠0) R) (h₃.trans_lt h₄),h₃,h₄.le⟩

lemma residual_size (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ x : ℕ in atTop,
      (log x)^2 * (C*x*(log x)^(-(16:ℝ)) + 2*(1+log x)^9*(4*x/(x:ℝ)^η)) ≤
        x/(log x)^12 := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (23:ℝ) hη).def
    (show 0 < (1:ℝ)/8192 by norm_num)
  filter_upwards [Boundary.log_inf.eventually_ge_atTop 1,
    Boundary.log_inf.eventually_ge_atTop (2*C),eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually hsmall] with x hl hc hx hh
  change 1 ≤ log x at hl
  change 2*C ≤ log x at hc
  have hl' : 0 < log x := by linarith
  change ‖(log x)^(23:ℝ)‖ ≤ (1:ℝ)/8192 * ‖(x:ℝ)^η‖ at hh
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at hh
  have h₁ : (log x)^23 ≤ (1:ℝ)/8192 * (x:ℝ)^η := by exact_mod_cast hh
  have h₂ : 2 * C ≤ (log x)^2 := hc.trans (le_self_pow₀ hl (by decide))
  have h₃ : (1+log x)^9 ≤ (2*log x)^9 := by gcongr;linarith
  rw [mul_add,Real.rpow_neg hl'.le]
  have h₄ : (log x)^(16:ℝ) = (log x)^16 := by norm_cast
  rw [h₄]
  apply le_trans (b:=x/(log x)^12/2+x/(log x)^12/2) _ (by linarith)
  apply add_le_add
  · field_simp
    linarith
  apply le_trans (b:=(log x)^2 * (2*(2*log x)^9*(4*x/(x:ℝ)^η)))
  · gcongr
  field_simp
  norm_num
  linarith only [h₁]

structure Block (x : ℕ) (η : ℝ) (D : Finset ℕ) (K L M : ℕ) : Prop where
  order : L ≤ M
  lower : (x:ℝ)^η ≤ L
  large : (x:ℝ)^η ≤ K
  top : (M:ℝ) ≤ (x:ℝ)^(1-η)
  height : (K:ℝ) ≤ (x:ℝ)^(1-η)
  area : (M:ℝ)*K ≤ 2*x
  rows : SmoothRows D K ((x:ℝ)^η)

lemma Block.prime_rows (h : Block x η D K L M) : SmoothRows (prim L M) M ((x:ℝ)^η) := by
  constructor
  · intro q hq
    exact mem_Icc.mpr ⟨(mem_filter.mp hq).2.one_le,(mem_Ioc.mp (mem_filter.mp hq).1).2⟩
  intro q hq t ht hd
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq ht hq').mp hd]
  exact h.lower.trans (Nat.cast_le.mpr (mem_Ioc.mp hq).1.le)

end Upper
end PrimeSimplex
end
