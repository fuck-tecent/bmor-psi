import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.RegularMplus
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs

open Filter Finset KcThm26
noncomputable section
namespace GoldbachPowers113

private theorem changeLevel_on_coprime_base {m N q : ℕ} (ξ : DirichletCharacter ℂ q) (hm : m.Coprime N) :
    (DirichletCharacter.changeLevel (dvd_mul_left q N) ξ) (m:ZMod (N*q)) = ξ (m:ZMod q) := by
  classical
  by_cases hq : m.Coprime q
  · have hfull : IsCoprime (m:ℤ) ((N*q:ℕ):ℤ) := by rw [Nat.isCoprime_iff_coprime]; exact hm.mul_right hq
    simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ (dvd_mul_left q N) hfull
  · have hfull : ¬m.Coprime (N*q) := fun hc => hq ((Nat.coprime_mul_iff_right.mp hc).2)
    rw [MulChar.map_nonunit _ (fun hu => hfull ((ZMod.isUnit_iff_coprime ..).mp hu)),
      MulChar.map_nonunit _ (fun hu => hq ((ZMod.isUnit_iff_coprime ..).mp hu))]

def roughMobiusCoeff (N M a b : ℕ) (z σ v : ℝ) (m : ℕ) : ℂ := by
  classical
  exact if a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, z < p then
    (M:ℂ)^(σ:ℂ) * ((ArithmeticFunction.moebius m:ℤ):ℂ) *
      (m:ℂ)^(((-σ:ℝ):ℂ)+(v:ℂ)*Complex.I) else 0

/-- Convert the regular-target estimate (16.7) on level Nq to condition M on each small level q. -/
theorem small_twists {δ A₀ A₁ G₀ ζ : ℝ}
    (hδ : 0 < δ) (hhalf : δ ≤ 1/2) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hG : 0 < G₀) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ (M a b : ℕ), (N:ℝ)^δ ≤ M → M ≤ N → M ≤ a → b ≤ 2*M →
      ∀ v σ : ℝ, |v| ≤ (Real.log N)^G₀ → 0 ≤ σ → σ ≤ 1 →
      CondM N A₀ A₁ M (roughMobiusCoeff N M a b (Real.exp ((Real.log N)^ζ)) σ v) := by
  classical
  filter_upwards [eventually_mplus hδ hhalf hA₀ hA₁ hG hζ hζ1,
    eventually_ge_atTop (1:ℕ)] with N hs hN
  haveI : NeZero N := ⟨by omega⟩
  intro M a b hM hMN hMa hbM v σ hv hσ hσ1 q _ ξ hq t ht u w hu hw
  let L := Real.log (N:ℝ)
  let z := Real.exp (L^ζ)
  have hnn : 0 ≤ (M:ℝ)*L^(-A₁) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg N) _)
  by_cases hab : a < b
  swap
  · apply le_trans _ hnn
    suffices hzero : (∑ m ∈ Ioc u w, roughMobiusCoeff N M a b z σ v m * ξ (m:ZMod q) *
        (m:ℂ)^(Complex.I*(t:ℂ))) = 0 by rw [hzero,norm_zero]
    apply sum_eq_zero; intro m _
    simp only [roughMobiusCoeff,show ¬(a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, z < p) by intro h; omega,ite_false,zero_mul]
  by_cases huw : u < w
  swap
  · simpa [Ioc_eq_empty huw] using hnn
  let χ := DirichletCharacter.changeLevel (dvd_mul_left q N) ξ
  have hNq : NeZero (N*q) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne _)⟩
  have h := hs M hM (by exact_mod_cast hMN) (a+1) b (by exact_mod_cast (by omega : M < a+1))
    (by exact_mod_cast hbM) (by omega) v σ hv hσ hσ1 q (NeZero.pos q) hq χ t ht
    (u+1) w (by omega) (by exact_mod_cast (by omega : M < u+1)) (by exact_mod_cast hw)
  convert h using 2
  rw [sum_filter]
  change (∑ m ∈ Ioc u w, _) = ∑ m ∈ Icc (u+1) w, _
  rw [Icc_add_one_left_eq_Ioc]
  apply sum_congr rfl
  intro m hm
  by_cases hh : a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, z < p
  · have hh' : a+1 ≤ m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, z < p := by simpa [Nat.succ_le_iff] using hh
    have hχm : χ (m:ZMod (N*q)) = ξ (m:ZMod q) := changeLevel_on_coprime_base ξ hh.2.2.1
    have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    dsimp only [z,L] at hh hh'
    unfold roughMobiusCoeff
    rw [if_pos hh,if_pos hh',hχm]
    simp only [Complex.ofReal_natCast]
    have hp : (m:ℂ)^(((-σ:ℝ):ℂ)+(v:ℂ)*Complex.I) * (m:ℂ)^(Complex.I*(t:ℂ)) =
        (m:ℂ)^(((-σ:ℝ):ℂ)+((v+t:ℝ):ℂ)*Complex.I) := by
      rw [← Complex.cpow_add _ _ hm0]; push_cast; congr 1; ring
    linear_combination ((M:ℂ)^(σ:ℂ)*((ArithmeticFunction.moebius m:ℤ):ℂ)*ξ (m:ZMod q))*hp
  · have hh' : ¬(a+1 ≤ m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, z < p) := by simpa [Nat.succ_le_iff] using hh
    dsimp only [z,L] at hh hh'
    simp only [roughMobiusCoeff,hh,hh',ite_false,zero_mul]

end GoldbachPowers113
