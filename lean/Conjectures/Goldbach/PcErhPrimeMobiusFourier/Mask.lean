import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Rates
import Conjectures.NegMoments.ExpsumUniformGrhClosure

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic
open scoped Classical
namespace PCFourier

def ft (X : ℕ) (F : ℕ → ℂ) (θ : ℝ) := ∑ n ∈ range X, F n * ee ((n : ℝ) * θ)

def mask (b : ℕ) (F : ℕ → ℂ) (n : ℕ) := if n.Coprime b then F n else 0

def indicator (b : ℕ) (y : ZMod b) : ℂ := if IsUnit y then 1 else 0

def weight (b : ℕ) [NeZero b] (j : ZMod b) : ℂ :=
  (b : ℂ)⁻¹ * ZMod.dft (indicator b) j

theorem add_char {b : ℕ} [NeZero b] (j : ZMod b) (n : ℕ) :
    ZMod.stdAddChar (j * (n : ZMod b)) = ee ((n : ℝ) * ((j.val : ℝ) / b)) := by
  have h : j * (n : ZMod b) = ((j.val * n : ℕ) : ZMod b) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ee]
  push_cast
  congr 1
  ring

theorem mask_eq {b : ℕ} [NeZero b] (F : ℕ → ℂ) (n : ℕ) :
    mask b F n = ∑ j : ZMod b, weight b j * (F n * ee ((n:ℝ) * ((j.val:ℝ)/b))) := by
  have hinv := congrFun (ZMod.dft.symm_apply_apply (indicator b)) (n : ZMod b)
  rw [ZMod.invDFT_apply,smul_eq_mul] at hinv
  have h₀ : mask b F n = F n * indicator b (n : ZMod b) := by
    by_cases hn : n.Coprime b
    · rw [mask, ite_eq_left hn, indicator, ite_eq_left ((ZMod.isUnit_iff_coprime n b).mpr hn), mul_one]
    · rw [mask, ite_eq_right hn, indicator,
        ite_eq_right (mt (ZMod.isUnit_iff_coprime n b).mp hn), mul_zero]
  rw [h₀,← hinv,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [smul_eq_mul, add_char, weight]
  ring

theorem mask_ft {b : ℕ} [NeZero b] (X : ℕ) (F : ℕ → ℂ) (θ : ℝ) :
    ft X (mask b F) θ = ∑ j : ZMod b, weight b j * ft X F (θ + (j.val:ℝ)/b) := by
  simp only [ft,mask_eq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
  rw [mul_add,ee_add]
  ring

theorem mask_le {b : ℕ} [NeZero b] {X : ℕ} {F : ℕ → ℂ} {T : ℝ}
    (h : ∀ θ, ‖ft X F θ‖ ≤ T) (θ : ℝ) :
    ‖ft X (mask b F) θ‖ ≤ (∑ j : ZMod b, ‖weight b j‖) * T := by
  rw [mask_ft,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

def intF (g : ArithmeticFunction ℤ) (n : ℕ) := ((g n : ℤ) : ℂ)

theorem intF_ft (g : ArithmeticFunction ℤ) {X : ℕ} (hx : 1 ≤ X) (θ : ℝ) :
    ft X (intF g) θ =
      ∑ n ∈ Icc 1 ⌊((X-1:ℕ):ℝ)⌋₊,
        ((g n : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
  have hset : range X = insert 0 (Icc 1 (X-1)) := by
    ext n
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [ft,hset,sum_insert (by simp),Nat.floor_natCast]
  simp only [intF, ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_add,
    Complex.ofReal_intCast, ee]

theorem liouville_eq (n : ℕ) :
    intF liouville n = if n = 0 then 0 else (-1 : ℂ) ^ (n.factorization.sum fun _ k => k) := by
  by_cases hn : n = 0
  · simp [intF,hn]
  · rw [intF,liouville_apply hn,cardFactors_eq_sum_factorization,ite_eq_right hn]
    push_cast
    rfl

theorem budget_nonneg {X : ℕ} (hx : 256 ≤ X) : 0 ≤ budget X := by
  have h := zero_le_one.trans (one_le_logs (X := X) (by omega))
  exact mul_nonneg (scale_nonneg X) (pow_nonneg h _)

theorem budget_cmp {X : ℕ} (hx : 256 ≤ X) :
    ((X-1:ℕ):ℝ) ^ (3/4:ℝ) * Real.log ((X-1:ℕ):ℝ) ^ (3/4:ℝ) ≤ budget X := by
  have h1 : (1:ℝ) ≤ ((X-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ X-1 by omega)
  have h2 : ((X-1:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.sub_le X 1
  have h3 : 0 ≤ Real.log ((X-1:ℕ):ℝ) := Real.log_nonneg h1
  have h4 := Real.log_le_log (zero_lt_one.trans_le h1) h2
  have hl := one_le_logs (show 10 ≤ X by omega)
  have h5 : Real.log ((X-1:ℕ):ℝ) ≤ logs X := by unfold logs; linarith
  unfold budget
  apply mul_le_mul _ _ (by positivity) (scale_nonneg _)
  · exact (Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ) ≤ 3/4)).trans (scale_mono hx)
  · rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow h3 h5 (by norm_num : (0:ℝ) ≤ 3/4)).trans
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))

theorem multiplicative_bound (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, ∃ X₀ : ℕ, 0 < C ∧ 256 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ θ : ℝ,
      ‖ft X (intF moebius) θ‖ ≤ C * budget X ∧
      ‖ft X (intF liouville) θ‖ ≤ C * budget X := by
  obtain ⟨C,x₀,hC,_,h⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure grh
  obtain ⟨N,hN⟩ := exists_nat_gt x₀
  refine ⟨C, max 256 (N+1), hC, by omega, ?_⟩
  intro X hX θ
  have hx : 256 ≤ X := by omega
  have hx' : x₀ ≤ ((X-1:ℕ):ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ X-1 by omega))
  obtain ⟨hm,hl⟩ := h _ θ hx'
  have hc := mul_le_mul_of_nonneg_left (budget_cmp hx) hC.le
  rw [← mul_assoc] at hc
  rw [intF_ft _ (by omega), intF_ft _ (by omega)]
  exact ⟨hm.trans hc,hl.trans hc⟩

end PCFourier
