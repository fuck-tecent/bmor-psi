import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenAnnulus
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.WindowTail
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.InfiniteCompletion
import Mathlib.Tactic.Ring

open MeasureTheory Finset AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval FourierTransform
namespace SignedArcs

noncomputable def wholeWindowKernel (X : ℝ) (n : ℤ) : ℂ :=
  ∫ v, FrozenPeakWeight.Wfun v^2*e (-(n:ℝ)*(v/X))

theorem annulus_kernel_completion_fixed_one:
    ∃ D : ℝ, 0≤D ∧ ∀ X : ℝ, ∀ n : ℤ, ∀ R : ℝ, 0<R →
      ‖windowKernel FrozenPeakWeight.Wfun X n R-wholeWindowKernel X n‖≤D/R := by
  obtain ⟨D,hD,h⟩ := FrozenPeakWeight.Wfun_kernel_completion 1
  refine ⟨D,hD,fun X n R hR => ?_⟩
  have hc : Continuous (fun v : ℝ => e (-(n:ℝ)*(v/X))) :=
    continuous_e.comp (continuous_const.mul (continuous_id.div_const _))
  simpa [windowKernel,wholeWindowKernel] using h (fun v => e (-(n:ℝ)*(v/X))) hc (fun _ => norm_e _) hR

theorem annulus_core_completion (A : ℕ → ℂ) (hA : Summable (fun q => ‖A q‖))
    (X K : ℝ) (n : ℤ) {Q : ℕ} (hQ : 0<Q) (hQK : (Q:ℝ)≤K)
    {L H D : ℝ} (hL : (∑' q : ℕ, ‖A q‖)≤L)
    (hH : (∑' j : ℕ, ‖A (j+⌊Real.sqrt K⌋₊+1)‖)≤H)
    (hD : 0≤D)
    (hWin : ∀ R : ℝ, 0<R → ‖windowKernel FrozenPeakWeight.Wfun X n R-wholeWindowKernel X n‖≤D/R) :
    let G := (∑ q∈Icc 1 ⌊K⌋₊, A q*windowKernel FrozenPeakWeight.Wfun X n (2*K/(q:ℝ))) -
      (∑ q∈Icc 1 Q, A q*windowKernel FrozenPeakWeight.Wfun X n Q)
    ‖G - (∑' j : ℕ,A (j+Q+1))*wholeWindowKernel X n‖ ≤
      L*(D/Real.sqrt K+D/(Q:ℝ)) + H*(D+‖wholeWindowKernel X n‖) := by
  dsimp only
  let P := ⌊Real.sqrt K⌋₊
  let N := ⌊K⌋₊
  let S := Icc 1 N
  let T := Icc 1 Q
  let J := wholeWindowKernel X n
  let V (q : ℕ) := windowKernel FrozenPeakWeight.Wfun X n (2*K/(q:ℝ))
  let M (_q : ℕ) := windowKernel FrozenPeakWeight.Wfun X n Q
  have hK1 : 1≤K := (show (1:ℝ)≤Q by exact_mod_cast hQ).trans hQK
  have hK : 0<K := zero_lt_one.trans_le hK1
  have hS : 0<Real.sqrt K := Real.sqrt_pos.mpr hK
  have hQN : Q≤N := (Nat.le_floor_iff hK.le).2 hQK
  have hTS : T⊆S := fun q hq => mem_Icc.mpr ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans hQN⟩
  have hPN : P≤N := Nat.floor_mono (by rw [Real.sqrt_eq_rpow]; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK1 (show (1/2:ℝ)≤1 by norm_num))
  have hsBound (F : Finset ℕ) : ∑ q∈F, ‖A q‖≤L :=
    (hA.sum_le_tsum F (fun _ _ => norm_nonneg _)).trans hL
  have hlarge : (∑ q∈S.filter (fun q => ¬ q≤P), ‖A q‖)≤H := by
    simpa only [not_le] using (finite_tail_norm_le_tsum A S P hA).trans hH
  have hEn : ‖(∑ q∈S,A q*V q)-(∑ q∈S,A q)*J‖≤L*(D/Real.sqrt K)+H*D := by
    apply weighted_completion_error S (·≤P) A V J (by positivity) hD
      (hsBound _) hlarge
    · intro q hq hqP
      have hqp : (0:ℝ)<q := by exact_mod_cast (mem_Icc.mp hq).1
      have hqq := (Nat.le_floor_iff hS.le).1 hqP
      have hr : Real.sqrt K≤2*K/(q:ℝ) := by
        apply (le_div_iff₀ hqp).2
        have hh := mul_le_mul_of_nonneg_left hqq hS.le
        rw [← pow_two,Real.sq_sqrt hK.le] at hh
        linarith only [hh,hK]
      exact (hWin _ (by positivity)).trans (div_le_div_of_nonneg_left hD hS hr)
    · intro q hq _
      have hqp : (0:ℝ)<q := by exact_mod_cast (mem_Icc.mp hq).1
      have hqK := (Nat.le_floor_iff hK.le).1 (mem_Icc.mp hq).2
      have hr : 1≤2*K/(q:ℝ) := (le_div_iff₀ hqp).2 (by linarith only [hqK,hK])
      exact (hWin _ (by positivity)).trans ((div_le_div_of_nonneg_left hD zero_lt_one hr).trans_eq (div_one _))
  have hOld : ‖(∑ q∈T,A q*M q)-(∑ q∈T,A q)*J‖≤L*(D/(Q:ℝ)) := by
    rw [sum_mul,← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (norm_sum_le ..).trans ?_
    have hq0 : (0:ℝ)<Q := by exact_mod_cast hQ
    calc _ ≤ ∑ q∈T, ‖A q‖*(D/(Q:ℝ)) := by
            apply sum_le_sum
            intro q hq
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hWin _ hq0) (norm_nonneg _)
         _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hsBound _) (by positivity)
  have hDiff := weighted_difference_completion_error S T hTS A V M J hEn hOld
  have hI : S \ T = Ioc Q N := by
    ext q
    simp only [S,T,mem_Icc,mem_Ioc,mem_sdiff]
    omega
  have hH' : (∑' j : ℕ, ‖A (j+N+1)‖)≤H := by
    let i : ℕ → ℕ := fun j => j+(N-P)
    have hi : Function.Injective i := by intro a b he; dsimp [i] at he; omega
    have hG : Function.Injective (fun j : ℕ => j+P+1) := by intro a b he; change a+P+1=b+P+1 at he; omega
    have ht := hA.comp_injective hG
    have he j : i j+P+1=j+N+1 := by dsimp [i]; omega
    have huu := (ht.comp_injective hi).tsum_le_tsum_of_inj i hi
      (fun _ _ => norm_nonneg _) (fun _ => le_rfl) ht
    have hx : (∑' j : ℕ, ‖A (j+N+1)‖) =
        ∑' j : ℕ, ‖A (i j+P+1)‖ := by simp_rw [he]
    exact (hx.le.trans huu).trans hH
  have hTail := cutoff_tsum_completion_bound A hA hQN hH'
  rw [hI] at hDiff
  have htw : ‖((∑ q∈Ioc Q N,A q)-(∑' j : ℕ,A (j+Q+1)))*J‖≤H*‖J‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hTail (norm_nonneg _)
  change ‖((∑ q∈S,A q*V q)-(∑ q∈T,A q*M q))-(∑' j : ℕ,A (j+Q+1))*J‖≤_
  have hre : ((∑ q∈S,A q*V q)-(∑ q∈T,A q*M q))-(∑' j : ℕ,A (j+Q+1))*J =
      (((∑ q∈S,A q*V q)-(∑ q∈T,A q*M q))-(∑ q∈Ioc Q N,A q)*J) +
      ((∑ q∈Ioc Q N,A q)-(∑' j : ℕ,A (j+Q+1)))*J := by ring
  rw [hre]
  exact (norm_add_le _ _).trans ((add_le_add hDiff htw).trans_eq (by ring))

end SignedArcs
