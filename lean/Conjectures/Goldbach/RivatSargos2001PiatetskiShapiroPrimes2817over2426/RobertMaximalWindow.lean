import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertLocalWindow
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertDisjointMoment

/-! A single dyadic decomposition controls the sixth moment of the maximum
over all initial subintervals. -/
namespace RivatSargos2001

open Finset MeasureTheory
noncomputable section

def rsBlock (S : Finset ℕ) (j b : ℕ) : Finset ℕ :=
  S.filter (fun n => b*2^j ≤ n ∧ n < (b+1)*2^j)

def rsPrefix (S : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) : ℂ := ∑ n ∈ S.filter (· < q), f n

def rsCut (q j : ℕ) : ℕ := (q/2^j)*2^j

private theorem rs_prefix_step (S : Finset ℕ) (f : ℕ → ℂ) (j b : ℕ) :
    rsPrefix S f ((b+1)*2^j) - rsPrefix S f (b*2^j) = ∑ n ∈ rsBlock S j b, f n := by
  have h : S.filter (· < (b+1)*2^j) = S.filter (· < b*2^j) ∪ rsBlock S j b := by
    have hh : b*2^j ≤ (b+1)*2^j := Nat.mul_le_mul_right _ (Nat.le_succ _)
    ext n
    by_cases hn : n ∈ S
    · simp only [rsBlock,mem_union,mem_filter,hn,true_and]
      omega
    · simp [rsBlock,hn]
  have hd : Disjoint (S.filter (· < b*2^j)) (rsBlock S j b) := by
    apply disjoint_left.mpr
    intro n hn h'
    exact (not_le_of_gt (mem_filter.mp hn).2) (mem_filter.mp h').2.1
  rw [rsPrefix,h,sum_union hd,rsPrefix,add_sub_cancel_left]

theorem rs_prefix_dyadic_sixth (S : Finset ℕ) (f : ℕ → ℂ) {q K : ℕ} (hq : q < 2^K) :
    ‖rsPrefix S f q‖^6 ≤ (K:ℝ)^5 * ∑ j ∈ range K,
      ∑ b ∈ range (2^K), ‖∑ n ∈ rsBlock S j b, f n‖^6 := by
  let P := rsPrefix S f
  let G := fun j => P (rsCut q j) - P (rsCut q (j+1))
  have htel : ∑ j ∈ range K, G j = P q := by
    have h := Finset.sum_range_sub' (fun j => P (rsCut q j)) K
    simpa [G,rsCut,Nat.div_eq_of_lt hq,P,rsPrefix] using h
  have hj (j : ℕ) : ‖G j‖^6 ≤ ∑ b ∈ range (2^K), ‖∑ n ∈ rsBlock S j b, f n‖^6 := by
    let B := q/2^j
    let b := B/2*2
    have h0 : rsCut q j = B*2^j := rfl
    have h1 : rsCut q (j+1) = b*2^j := by
      simp only [rsCut,pow_succ,← Nat.div_div_eq_div_mul,b,B]
      ring
    have hb : b ≤ B := by dsimp [b]; omega
    have hB : B ≤ q := Nat.div_le_self _ _
    have hB' : B ≤ b+1 := by dsimp [b]; omega
    by_cases he : B=b
    · simp only [G,h0,h1,he,sub_self,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
      exact sum_nonneg fun _ _ => by positivity
    · have he' : B=b+1 := by omega
      rw [show G j = ∑ n ∈ rsBlock S j b, f n by dsimp only [G]; rw [h0,h1,he']; exact rs_prefix_step S f j b]
      apply single_le_sum (f := fun u => ‖∑ n ∈ rsBlock S j u, f n‖^6) (fun _ _ => by positivity)
      exact mem_range.mpr (by omega)
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := fun j => ‖G j‖) (range K)
    (by norm_num : (1:ℝ) ≤ (6:ℝ)) (fun _ _ => norm_nonneg _)
  norm_num only [show (6:ℝ)-1=5 by norm_num,Real.rpow_ofNat,card_range] at hsum
  calc
    ‖P q‖^6 = ‖∑ j ∈ range K, G j‖^6 := by rw [htel]
    _ ≤ (∑ j ∈ range K, ‖G j‖)^6 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := hsum
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hj j) (by positivity)

end
end RivatSargos2001

/-! The logarithmic sixth-power maximal inequality on the critical window
of Robert–Sargos, Part I, §3, uniformly in fixed coefficients and translations. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

def rsWave (a : ℕ → ℂ) (p : ℝ × ℝ) (n : ℕ) : ℂ :=
  a n * typeIPhase ((n:ℝ)^2*p.2+(n:ℝ)^4*p.1)

def rsMaxSixth (S : Finset ℕ) (a : ℕ → ℂ) (K : ℕ) (p : ℝ × ℝ) : ℝ :=
  (range (2^K)).sup' (nonempty_range_iff.mpr (by positivity))
    (fun q => ‖rsPrefix S (rsWave a p) q‖^6)

theorem rs_max_sixth_continuous (S : Finset ℕ) (a : ℕ → ℂ) (K : ℕ) :
    Continuous (rsMaxSixth S a K) := by
  unfold rsMaxSixth
  apply Continuous.finset_sup'_apply
  intro q _
  unfold rsPrefix rsWave typeIPhase
  fun_prop

private theorem rs_block_disjoint (S : Finset ℕ) (j b c : ℕ) (hbc : b ≠ c) :
    Disjoint (rsBlock S j b) (rsBlock S j c) := by
  apply disjoint_left.mpr
  intro n hb hc
  have ⟨hb0,hb1⟩ := (mem_filter.mp hb).2
  have ⟨hc0,hc1⟩ := (mem_filter.mp hc).2
  rcases lt_or_gt_of_ne hbc with h|h
  · have ht := Nat.mul_le_mul_right (2^j) (show b+1 ≤ c by omega)
    omega
  · have ht := Nat.mul_le_mul_right (2^j) (show c+1 ≤ b by omega)
    omega

/-- The inner integral takes the maximum before integrating either variable.
The 2^K available endpoints contribute exactly six powers of K. -/
theorem rs_local_max_sixth (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (K : ℕ) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    (∫ y : ℝ in t..t+2*L, ∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x)) ≤
      8*(K:ℝ)^6*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) := by
  let G := fun j y => ∑ b ∈ range (2^K), rsProfile (rsBlock S j b) a y
  have hcont (j : ℕ) : Continuous (G j) := continuous_finsetSum _ (fun b _ => rs_profile_continuous _ _)
  have hF : Continuous (fun y => ∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => rsMaxSixth S a K (y,x))
      (rs_max_sixth_continuous S a K) 0 1
  have hlevel (j : ℕ) : (∫ y : ℝ in t..t+2*L, G j y) ≤ 8*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y) :=
    rs_disjoint_translated_sixth _ (rsBlock S j) S (fun b _ => filter_subset _ _)
      (fun b _ c _ h => rs_block_disjoint S j b c h) a ha hL t
  have hinner (y : ℝ) : (∫ x : ℝ in 0..1, rsMaxSixth S a K (y,x)) ≤ (K:ℝ)^5*∑ j ∈ range K, G j y := by
    let W := fun (j b : ℕ) (x : ℝ) => ‖∑ n ∈ rsBlock S j b, rsWave a (y,x) n‖^6
    have hw (j b : ℕ) : Continuous (W j b) := by dsimp [W,rsWave,typeIPhase]; fun_prop
    have hwj (j : ℕ) : Continuous (fun x => ∑ b ∈ range (2^K), W j b x) :=
      continuous_finsetSum _ (fun b _ => hw j b)
    have hw' : Continuous (fun x => (K:ℝ)^5*∑ j ∈ range K, ∑ b ∈ range (2^K), W j b x) :=
      continuous_const.mul (continuous_finsetSum (range K) (fun j _ => hwj j))
    calc
      _ ≤ ∫ x : ℝ in 0..1, (K:ℝ)^5*∑ j ∈ range K, ∑ b ∈ range (2^K), W j b x := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (((rs_max_sixth_continuous S a K).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          (hw'.intervalIntegrable _ _)
        intro x _
        unfold rsMaxSixth
        apply Finset.sup'_le (nonempty_range_iff.mpr (by positivity))
        intro q hq
        exact rs_prefix_dyadic_sixth S (rsWave a (y,x)) (mem_range.mp hq)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => (hwj j).intervalIntegrable _ _)]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_finsetSum (fun b _ => (hw j b).intervalIntegrable _ _)]
        rfl
  calc
    _ ≤ ∫ y : ℝ in t..t+2*L, (K:ℝ)^5*∑ j ∈ range K, G j y := by
      apply intervalIntegral.integral_mono_on (by linarith) (hF.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_finsetSum (range K) (fun j _ => hcont j))).intervalIntegrable _ _)
      exact fun y _ => hinner y
    _ = (K:ℝ)^5 * ∑ j ∈ range K, ∫ y : ℝ in t..t+2*L, G j y := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable _ _)]
    _ ≤ (K:ℝ)^5*∑ _j ∈ range K, (8*(∫ y : ℝ in -L..L, rsProfile S (fun _ => 1) y)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hlevel j) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]; ring

end
end RivatSargos2001
