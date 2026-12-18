import Conjectures.TriangleLogSaving.Am29.Spectrum
import Mathlib.Data.Nat.Log

/-
AM29, centered.triangle.log.saving v1. The large-block first moment
comes from dyadic smoothing, the unconditional short-shift sieve, and
RH explicit-formula spectral estimates. No additional analytic assumptions.
-/

namespace LogMoment
open CutAvg StepVariance Finset
noncomputable section

theorem absolute_triangle (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ Y : ℕ, 4≤Y →
      (∑ n∈Icc Y (Y^2), |S n|/(n:ℝ)^2)≤C*(Real.log Y)^3 := by
  obtain ⟨A,hA,hR⟩ := R_bound rh
  obtain ⟨B,hB,hWin⟩ := real_energy_all rh
  refine ⟨A+2+B*15^3,by positivity,?_⟩
  intro Y hY
  let N := Y^2
  let K := Nat.log 2 N
  let H : ℕ := 2^(K+1)
  let I := range (K+1)
  let J := Icc Y N
  let f := fun (i x : ℕ) => (D (2^i) x)^2/(2:ℝ)^i
  have hN : 0<N := by dsimp [N]; positivity
  have hH : N≤H := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hHp : (0:ℝ)<(2:ℝ)^(K+1) := by positivity
  have hL : 1≤Real.log Y := logN hY
  have hK : (K:ℝ)+10≤15*Real.log Y := by
    have hk₀ : (2:ℝ)^K≤(Y:ℝ)^2 := by exact_mod_cast (Nat.pow_log_le_self 2 hN.ne')
    have hk₁ := Real.log_le_log (by positivity : (0:ℝ)<2^K) hk₀
    rw [Real.log_pow,Real.log_pow] at hk₁
    have q := mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_two_gt_d9] : (1:ℝ)/2≤Real.log 2) (Nat.cast_nonneg (α:=ℝ) K)
    norm_num at hk₁
    linarith only [hL,hk₁,q]
  have hPt (n : ℕ) (hn : n∈J) :
      |S n|/(n:ℝ)^2 ≤
        (∑ i∈I, (∑ x∈Ico 1 n, f i x)/(n:ℝ)^2) + A/(2:ℝ)^(K+1) := by
    have hn' := mem_Icc.mp hn
    have hNH := hn'.2.trans hH
    have h₀ : S n = (∑ i∈I, layer n (2^i))+avg n H := by
      have h := telescope n (K+1)
      change (∑ i∈I, layer n (2^i)) = S n-avg n H at h
      linarith only [h]
    have hA' : |avg n H| ≤ A*(n:ℝ)^2/(2:ℝ)^(K+1) := by
      rw [avg_id,Nat.sub_eq_zero_of_le hNH,show R 0=0 by simp [R],sub_zero,abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
      simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using
        div_le_div_of_nonneg_right (hR n) (Nat.cast_nonneg (α:=ℝ) H)
    have hM (i : ℕ) : |layer n (2^i)| ≤ ∑ x∈Ico 1 n, f i x := by
      rw [layer_id _ _ (by positivity),abs_div,
        abs_of_nonneg (show 0≤2*((2^i:ℕ):ℝ) by positivity)]
      push_cast
      have hP : (0:ℝ)<(2:ℝ)^i := by positivity
      calc
        _ ≤ (∑ x∈Ico 1 n, (D (2^i) x)^2)/((2:ℝ)^i) :=
          (div_le_div_of_nonneg_right (mirror_square _ _) (by positivity)).trans
            (div_le_div_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _)) hP (by linarith only [hP]))
        _ = _ := by rw [sum_div]
    have h₁ := (abs_add_le (∑ i∈I, layer n (2^i)) (avg n H)).trans (add_le_add
      ((abs_sum_le_sum_abs (fun i => layer n (2^i)) I).trans (sum_le_sum (fun i _ => hM i))) hA')
    have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [h₀]
    refine (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
    rw [add_div,sum_div]
    have hEq : A*(n:ℝ)^2/(2:ℝ)^(K+1)/(n:ℝ)^2 = A/(2:ℝ)^(K+1) := by
      field_simp [hp.ne']
    rw [hEq]
  have hTail : (∑ _n∈J, A/(2:ℝ)^(K+1)) ≤ A := by
    rw [sum_const,nsmul_eq_mul]
    have hCard : (J.card:ℝ)≤(2:ℝ)^(K+1) := by
      have hh : J.card≤H := by
        unfold J
        rw [Nat.card_Icc]
        exact (show N+1-Y≤N by omega).trans hH
      exact_mod_cast hh
    rw [show (J.card:ℝ)*(A/(2:ℝ)^(K+1)) = ((J.card:ℝ)/(2:ℝ)^(K+1))*A by ring]
    exact mul_le_of_le_one_left hA.le ((div_le_one hHp).mpr hCard)
  have hSpace (i : ℕ) :
      (∑ x∈Ico 1 N, f i x/(x:ℝ)) ≤ 1/(2:ℝ)^i+
        ∑ j∈range K, realEnergy (2^j) (2^i)/((2:ℝ)^j*2^i) := by
    refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hH)
      (fun x _ _ => div_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (by positivity))).trans ?_
    have hHH : 2≤H := by
      dsimp [H]
      rw [pow_succ']
      have q : 1≤(2:ℕ)^K := one_le_pow₀ (by norm_num)
      omega
    rw [←Ico_union_Ico_eq_Ico (show 1≤2 by omega) hHH,
      sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
    have hx₁ : f i 1/((1:ℕ):ℝ)=1/(2:ℝ)^i := by
      have he : 1-(2:ℕ)^i=0 := Nat.sub_eq_zero_of_le (one_le_pow₀ (by norm_num))
      norm_num [f,D,he,E_one,E_zero]
    rw [show Ico 1 2 = {1} by ext x;simp only [mem_Ico,mem_singleton];omega,sum_singleton,
        hx₁,dyadic_partition]
    apply add_le_add_right
    apply sum_le_sum
    intro j _
    unfold realEnergy
    rw [sum_div]
    apply sum_le_sum
    intro x hx
    have hxm := (mem_Ico.mp hx).1
    have hm : (2:ℝ)^j≤x := by exact_mod_cast (show (2:ℕ)^j≤x by omega)
    have hnum : 0≤(D (2^i) x)^2/(2:ℝ)^i := by positivity
    refine (div_le_div_of_nonneg_left hnum (by positivity) hm).trans_eq ?_
    ring
  have hI : ∀ i∈I, (1:ℝ)≤2^i := fun i _ => one_le_pow₀ (by norm_num)
  have hTot := hWin K I
  change (∑ n∈J, |S n|/(n:ℝ)^2)≤_
  calc
    _ ≤ ∑ n∈J, ((∑ i∈I, (∑ x∈Ico 1 n, f i x)/(n:ℝ)^2) + A/(2:ℝ)^(K+1)) := sum_le_sum hPt
    _ = (∑ i∈I, ∑ n∈J, (∑ x∈Ico 1 n, f i x)/(n:ℝ)^2) +
        (∑ _n∈J, A/(2:ℝ)^(K+1)) := by rw [sum_add_distrib,sum_comm (s:=J) (t:=I)]
    _ ≤ (∑ i∈I, ∑ x∈Ico 1 N, f i x/(x:ℝ))+A := add_le_add
      (sum_le_sum (fun i _ => inverse_fubini (f i) (fun _ => by dsimp [f];positivity) (by omega))) hTail
    _ ≤ (∑ i∈I, (1/(2:ℝ)^i +
        ∑ j∈range K, realEnergy (2^j) (2^i)/((2:ℝ)^j*2^i)))+A := add_le_add_left
      (sum_le_sum (fun i _ => hSpace i)) A
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm (s:=I) (t:=range K)]
      have h1 : (∑ i∈I, 1/(2:ℝ)^i)≤2 := by
        simpa only [div_one] using tail_dyadic (show (0:ℝ)<1 by norm_num) hI
      have h2 := pow_le_pow_left₀ (by positivity : 0≤(K:ℝ)+10) hK 3
      have h3 := mul_le_mul_of_nonneg_left h2 hB.le
      have h4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n:=3))
        (show 0≤A+2 by positivity)
      nlinarith only [h1,hTot,h3,h4]

theorem log_first_moment (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X →
      (∑ n∈Icc 2 X, |S n|/((n:ℝ)^2*(Real.log n)^2))≤C*Real.log X := by
  obtain ⟨C,hC,h⟩ := absolute_triangle rh
  let f := fun n : ℕ => |S n|/((n:ℝ)^2*(Real.log n)^2)
  apply positive_log_blocks f (fun n => by dsimp [f]; positivity) hC
  intro Y hY
  have hL := logN hY
  have hL₀ : 0<Real.log Y := zero_lt_one.trans_le hL
  have hLp : 0<(Real.log Y)^2 := pow_pos hL₀ _
  calc
    _ ≤ ∑ n∈Icc Y (Y^2), (|S n|/(n:ℝ)^2)/(Real.log Y)^2 := by
      apply sum_le_sum
      intro n hn
      have hyn : (Y:ℝ)≤n := by exact_mod_cast (mem_Icc.mp hn).1
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<Y) hyn
      unfold f
      rw [←div_div]
      exact div_le_div_of_nonneg_left (by positivity) hLp (pow_le_pow_left₀ (by linarith) hlog 2)
    _ ≤ _ := by
      rw [←sum_div]
      refine (div_le_div_of_nonneg_right (h Y hY) hLp.le).trans_eq ?_
      field_simp [hL₀.ne']

end
end LogMoment

theorem Conjectures.TriangleLogSaving.Am29 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b

∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
(∑ n ∈ Finset.Icc 2 X, |S n| / ((n:ℝ)^2 * (Real.log n)^2)) ≤ C*Real.log X
) := by
  exact LogMoment.log_first_moment
