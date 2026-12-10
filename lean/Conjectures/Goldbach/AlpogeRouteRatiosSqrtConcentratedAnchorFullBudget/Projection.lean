import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic

/- Uses DeletedPrimeProjection.assembled, blob 02e7fd2c, and the arithmetic
progression estimate cong_sum, blob 3a40eb3e, from public commit bf0c4eff. -/
namespace ConcAnchorBudget
open Finset DeletedPrimeProjection
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux
open scoped Classical
noncomputable section

def big (N : ℕ) := N.divisors.filter (fun q => 3 ≤ q)
def proj (N m n : ℕ) := ∑ q ∈ big N, K q m n
def major (N m n : ℕ) : ℝ := 600 + ∑ d ∈ N.divisors, if d ∣ m+n then (d:ℝ) else 0

lemma major_nonneg (N m n : ℕ) : 0 ≤ major N m n := by
  unfold major
  positivity

lemma major_comm (N m n : ℕ) : major N m n = major N n m := by simp [major, Nat.add_comm]

lemma norm_K (q m n : ℕ) : ‖K q m n‖ ≤ q := by
  by_cases hq : q=0
  · simp [K,hq]
  letI : NeZero q := ⟨hq⟩
  let P := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  simp only [K,dif_neg hq]
  calc
    _ ≤ ∑ χ ∈ P, ‖χ (-1 : ZMod q) * χ (m : ZMod q) * (star χ) (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ P,(1:ℝ) := by
      apply sum_le_sum
      intro χ _
      simp only [norm_mul]
      calc
        _ ≤ (1:ℝ)*1*1 := mul_le_mul
          (mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one)
          ((star χ).norm_le_one _) (norm_nonneg _) (by norm_num)
        _ = _ := by norm_num
    _ ≤ _ := by simpa [P] using (show (P.card:ℝ) ≤ q by exact_mod_cast SmallConductorMain.local_count q)

lemma proj_le {N : ℕ} (hN : 0 < N) (m n : ℕ) : ‖proj N m n‖ ≤ major N m n := by
  let S := N.divisors.filter (fun q => ¬3 ≤ q)
  have hcard : S.card ≤ 25 := by
    apply (Finset.card_le_card (t:=range 25) _).trans_eq (card_range _)
    intro q hq
    exact mem_range.mpr (by have := (mem_filter.mp hq).2; omega)
  have hsmall : ‖∑ q ∈ S, K q m n‖ ≤ 600 := by
    calc
      _ ≤ ∑ q ∈ S, ‖K q m n‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ S,(24:ℝ) := sum_le_sum (fun q hq => (norm_K q m n).trans
        (by exact_mod_cast (show q ≤ 24 by have := (mem_filter.mp hq).2; omega)))
      _ ≤ 600 := by
        simp only [sum_const,nsmul_eq_mul]
        have h : (S.card:ℝ) ≤ 25 := by exact_mod_cast hcard
        linarith
  have he : proj N m n + ∑ q ∈ S,K q m n = ∑ q ∈ N.divisors,K q m n :=
    sum_filter_add_sum_filter_not _ _ _
  let D := strip N (m*n)
  have hfull : ‖∑ q ∈ N.divisors, K q m n‖ ≤ ∑ d ∈ N.divisors, if d ∣ m+n then (d:ℝ) else 0 := by
    rw [assembled N hN]
    by_cases h : D ∣ m+n
    · rw [if_pos h]
      calc
        _ = (D.totient:ℝ) := by simp [D]
        _ ≤ D := by exact_mod_cast D.totient_le
        _ = (if D ∣ m+n then (D:ℝ) else 0) := (if_pos h).symm
        _ ≤ _ := single_le_sum (f:=fun d : ℕ => if d ∣ m+n then (d:ℝ) else 0)
          (fun d _ => by split <;> positivity) (Nat.mem_divisors.mpr ⟨strip_dvd hN.ne' _,hN.ne'⟩)
    · rw [if_neg h,norm_zero]
      exact sum_nonneg fun d _ => by split <;> positivity
  rw [eq_sub_of_add_eq he]
  exact (norm_sub_le _ _).trans (by unfold major; linarith)

def row (N m n : ℕ) := major N m n * ee 1 N n

lemma row_sum {N : ℕ} (hN : 0 < N) (m : ℕ) :
    Summable (row N m) ∧ ∑' n, row N m n ≤ 2*(N:ℝ)*(600+N.divisors.card) := by
  have hR : (0:ℝ)<N := by exact_mod_cast hN
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN
  apply tsum_le_of_range _ _ (fun n => mul_nonneg (major_nonneg _ _ _) (ee_pos _ _ _).le)
  intro B
  have hbase := cong_sum 1 m B (by decide) (1/(N:ℝ)) (by positivity)
  have hbase' : ∑ n ∈ range B, ee 1 N n ≤ 1+(N:ℝ) := by simpa [ee,one_div] using hbase
  have hd (d : ℕ) (hd : d ∈ N.divisors) :
      ∑ n ∈ range B, (if d ∣ m+n then (d:ℝ) else 0) * ee 1 N n ≤ 2*N := by
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdR : (0:ℝ)<d := by exact_mod_cast hd0
    have hle : (d:ℝ) ≤ N := by exact_mod_cast Nat.divisor_le hd
    have hc := cong_sum d m B hd0 (1/(N:ℝ)) (by positivity)
    calc
      _ = (d:ℝ) * ∑ n ∈ (range B).filter (fun n => d ∣ m+n), ee 1 N n := by
        simp only [Finset.mul_sum,Finset.sum_filter]
        apply sum_congr rfl
        intro n _
        split_ifs <;> simp
      _ ≤ (d:ℝ)*(1+1/(1/(N:ℝ)*d)) := mul_le_mul_of_nonneg_left hc hdR.le
      _ = d+(N:ℝ) := by field_simp <;> ring
      _ ≤ _ := by linarith
  calc
    _ = 600 * (∑ n ∈ range B, ee 1 N n) +
        ∑ d ∈ N.divisors, ∑ n ∈ range B, (if d ∣ m+n then (d:ℝ) else 0) * ee 1 N n := by
      simp only [row,major,add_mul,sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm (s:=range B) (t:=N.divisors)]
    _ ≤ 600*(1+(N:ℝ))+∑ d ∈ N.divisors, 2*(N:ℝ) :=
      (add_le_add (mul_le_mul_of_nonneg_left hbase' (by norm_num)) (sum_le_sum hd))
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; nlinarith only [h1]

end
end ConcAnchorBudget
