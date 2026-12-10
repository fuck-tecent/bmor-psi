import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.PerronBox
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.LogScales

open Finset Filter
noncomputable section
namespace GoldbachPowers113.PerronBoundary

theorem tau_budget : ∀ᶠ N : ℕ in atTop,
    (∑ y ∈ Icc 1 N, (y.divisors.card:ℝ)^2) ≤ N*(Real.log (N:ℝ))^4 := by
  obtain ⟨K,hK,n₀,h⟩ := KcMaj.tau_bound
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (n₀+4),hl.eventually_ge_atTop (16*K)] with N hN hL
  let X := N+n₀+4
  let L := Real.log (N:ℝ)
  have hx : (X:ℝ) ≤ 2*N := by exact_mod_cast (show X ≤ 2*N by dsimp [X]; omega)
  have hp : 0 < (X:ℝ) := by dsimp [X]; positivity
  have hn : (2:ℝ) ≤ N := by exact_mod_cast (by omega : 2≤N)
  have he : Real.log X ≤ 2*L := calc
    _ ≤ Real.log ((N:ℝ)^2) := Real.log_le_log hp (hx.trans (by nlinarith only [hn,sq_nonneg ((N:ℝ)-2)]))
    _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hxl : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hln := Real.log_natCast_nonneg N
  change 16*K ≤ L at hL
  apply (h N).trans
  change K*X*Real.log X^3 ≤ N*L^4
  calc _ ≤ K*(2*N)*(2*L)^3 := mul_le_mul (mul_le_mul_of_nonneg_left hx hK.le)
          (pow_le_pow_left₀ hxl he 3) (pow_nonneg hxl _) (by positivity)
       _ = (16*K)*(N*L^3) := by ring
       _ ≤ L*(N*L^3) := mul_le_mul_of_nonneg_right hL (by dsimp [L]; positivity)
       _ = _ := by ring

def edgeWidth (N : ℕ) (d : ℝ) : ℕ := ⌈(N:ℝ)*(Real.log (N:ℝ))^(-(2*d+20))⌉₊

theorem width_budget (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    let X := (N:ℝ)*(Real.log (N:ℝ))^(-(2*d+20))
    1 ≤ X ∧ X ≤ edgeWidth N d ∧ (edgeWidth N d:ℝ) ≤ 2*X := by
  have hf := (isLittleO_log_rpow_rpow_atTop (2*d+20) (by norm_num : (0:ℝ)<1)).bound zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hf,eventually_ge_atTop (2:ℕ)] with N hn hN
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  change ‖L^(2*d+20)‖ ≤ 1*‖(N:ℝ)^(1:ℝ)‖ at hn
  rw [Real.rpow_one,one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] at hn
  let X := (N:ℝ)*L^(-(2*d+20))
  have hX : 1 ≤ X := by
    dsimp [X]; rw [Real.rpow_neg hL.le,←div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hL _)).mpr hn
  exact ⟨hX,Nat.le_ceil X,(Nat.ceil_lt_add_one (by linarith : 0≤X)).le.trans (by linarith)⟩

/-- Uniform total error when the mode estimate is truncated at a fixed power of log N. -/
theorem error_budget {N L d H S P A D : ℝ} (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hH : 1 ≤ N*L^(-(2*d+20))) (hlo : N*L^(-(2*d+20)) ≤ H)
    (hhi : H ≤ 2*(N*L^(-(2*d+20)))) (hS : 0 ≤ S) (hS' : S ≤ N*L^4)
    (hP : 0 ≤ P) (hP' : P ≤ 4*N) (hA : 0 ≤ A) (hA' : A ≤ L)
    (hD : 0 ≤ D) (hD' : D ≤ L^d) :
    D*(A*Real.sqrt ((4*H+2)*S) + P*(4*N/(L^(3*d+28)*H))) ≤ 32*N*L^(-7:ℝ) := by
  have hp : 0 < L := by linarith
  have hpH : 0 < H := by linarith
  have hpwr (s t : ℝ) := Real.rpow_add hp s t
  have hnear : Real.sqrt ((4*H+2)*S) ≤ 4*N*L^(-d-8) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul (by linarith only [hH,hhi] : 4*H+2 ≤ 10*(N*L^(-(2*d+20))))
      hS' hS (by positivity)
    apply h.trans
    have e : L^(-(2*d+20))*(L^4) = (L^(-d-8))^2 := by
      rw [← Real.rpow_natCast L 4,← hpwr,← Real.rpow_natCast (L^(-d-8)) 2,← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    calc _ = 10*N^2*(L^(-(2*d+20))*L^4) := by ring
         _ ≤ _ := by rw [e]; nlinarith only [mul_nonneg (sq_nonneg N) (sq_nonneg (L^(-d-8)))]
  have hfar : 4*N/(L^(3*d+28)*H) ≤ 4*L^(-d-8) := by
    apply (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hpH)).mpr
    calc 4*N = 4*L^(-d-8)*(L^(3*d+28)*(N*L^(-(2*d+20)))) := by
          have e : L^(-d-8)*L^(3*d+28)*L^(-(2*d+20)) = 1 := by
            rw [← hpwr,← hpwr,show -d-8+(3*d+28)+ -(2*d+20)=0 by ring,Real.rpow_zero]
          linear_combination -4*N*e
         _ ≤ _ := by gcongr
  have hinner := add_le_add (mul_le_mul hA' hnear (Real.sqrt_nonneg _) hp.le)
    (mul_le_mul hP' hfar (by positivity) (by positivity))
  apply (mul_le_mul_of_nonneg_left hinner hD).trans
  apply (mul_le_mul_of_nonneg_right hD' (by positivity)).trans
  have e : L^d*L^(-d-8) = L^(-8:ℝ) := by rw [←hpwr]; congr 1; ring
  have e' : L*L^(-8:ℝ) = L^(-7:ℝ) := by
    nth_rw 1 [←Real.rpow_one L]; rw [←hpwr]; norm_num
  have e'' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-8:ℝ)≤ -7)
  calc _ = 4*N*(L*(L^d*L^(-d-8))) + 16*N*(L^d*L^(-d-8)) := by ring
       _ ≤ _ := by rw [e,e']; nlinarith only [mul_le_mul_of_nonneg_left e'' hN,mul_nonneg hN (Real.rpow_nonneg hp.le (-7))]

end GoldbachPowers113.PerronBoundary
