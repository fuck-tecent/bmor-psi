import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

/- Odd convolution increments. At least one summand is even, hence every nonzero Mangoldt product contains a power of two. Their total Mangoldt mass is bounded by summing over divisors of the largest admissible power of two. For the linear terms we invoke the verified Goldbach Schoenfeld bound under RH. -/


open ArithmeticFunction Finset
noncomputable section
namespace Odd75

def z (a : ℕ) := vonMangoldt a - 1
def S (n : ℕ) := ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n-a), z a * z b
def T (n : ℕ) := ∑ a ∈ Icc 1 (n-1), vonMangoldt a * vonMangoldt (n-a)
def E (a : ℕ) := if 2 ∣ a then vonMangoldt a else 0
def D (n : ℕ) := (∑ a ∈ Icc 1 (n-1), vonMangoldt a) - ((n-1:ℕ):ℝ)

lemma reflect (n : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ Icc 1 (n-1), g (n-a) = ∑ a ∈ Icc 1 (n-1), g a := by
  refine sum_bij' (fun a _ => n-a) (fun a _ => n-a) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [mem_Icc]; intros; omega

lemma step (n : ℕ) (hn : 3 ≤ n) :
    S n - S (n-1) + n = T n - 2*D n + 1 := by
  have ht : S n = ∑ a ∈ Icc 1 (n-1), ∑ b ∈ Icc 1 (n-a), z a * z b := by
    have hh := sum_Icc_succ_top (show 1 ≤ (n-1)+1 by omega)
      (fun a => ∑ b ∈ Icc 1 (n-a), z a * z b)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    simpa [S] using hh
  have hs : S n - S (n-1) = ∑ a ∈ Icc 1 (n-1), z a * z (n-a) := by
    rw [ht, S, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨_,ha'⟩ := Finset.mem_Icc.mp ha
    have hh := Finset.sum_Icc_succ_top (show 1 ≤ (n-1-a)+1 by omega) (fun b => z a * z b)
    rw [show n-1-a+1 = n-a by omega] at hh
    exact sub_eq_iff_eq_add'.mpr hh
  rw [hs]
  have he (a : ℕ) : z a * z (n-a) =
      vonMangoldt a * vonMangoldt (n-a) - vonMangoldt a - vonMangoldt (n-a) + 1 := by
    unfold z; ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, reflect n (fun a => vonMangoldt a),
    sum_const, nsmul_eq_mul, Nat.card_Icc]
  unfold D T
  rw [show n-1+1-1 = n-1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  ring

lemma even_mass (n : ℕ) (hn : 3 ≤ n) :
    ∑ a ∈ Icc 1 (n-1), E a ≤ Real.log n := by
  let M : ℕ := 2^Nat.log 2 n
  have hm : 0 < M := by unfold M; positivity
  have hu : M ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hs (a : ℕ) (ha : a ∈ Icc 1 (n-1)) (he : E a ≠ 0) : a ∈ M.divisors := by
    unfold E at he
    split at he
    next h =>
      obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff a).mp (vonMangoldt_ne_zero_iff.mp he)
      have h₂ : p = 2 := (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h) |>.resolve_left
        (by norm_num) |>.symm
      subst p
      have hkn : k ≤ Nat.log 2 n :=
        Nat.le_log_of_pow_le (by decide) ((mem_Icc.mp ha).2.trans (Nat.sub_le _ _))
      exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 hkn, hm.ne'⟩
    next => contradiction
  calc
    _ = ∑ a ∈ (Icc 1 (n-1)).filter (fun a => E a ≠ 0), E a := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro a ha he
      by_contra h
      exact he (mem_filter.mpr ⟨ha,h⟩)
    _ ≤ ∑ a ∈ M.divisors, vonMangoldt a := by
      refine le_trans (Finset.sum_le_sum (g := fun a => vonMangoldt a) ?_) ?_
      · intro a _
        unfold E
        split
        · exact le_rfl
        · exact vonMangoldt_nonneg
      · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
        intro a ha; exact hs a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    _ = Real.log M := vonMangoldt_sum
    _ ≤ _ := Real.log_le_log (by positivity) (by exact_mod_cast hu)

lemma poslog (n : ℕ) (hn : 3 ≤ n) : 1/2 ≤ Real.log n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h, Real.log_two_gt_d9]

lemma L_bound (n a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    vonMangoldt a ≤ Real.log n :=
  vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast han))

lemma T_bound (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    |T n| ≤ 2 * Real.log n ^ 2 := by
  have he (a : ℕ) : 0 ≤ E a := by unfold E; split; exact vonMangoldt_nonneg; exact le_rfl
  have hp : 0 ≤ Real.log n := by linarith [poslog n hn]
  have ht : 0 ≤ T n := sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  rw [abs_of_nonneg ht]
  calc
    _ ≤ ∑ a ∈ Icc 1 (n-1), (E a + E (n-a))*Real.log n := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
      obtain ⟨r,hr⟩ := ho
      by_cases h : 2 ∣ a
      · have heq : E a = vonMangoldt a := by rw [E, ite_eq_left h]
        exact mul_le_mul (by linarith [he (n-a)]) (L_bound n (n-a) (by omega) (by omega))
          vonMangoldt_nonneg (add_nonneg (he _) (he _))
      · have heq : E (n-a) = vonMangoldt (n-a) := by rw [E, ite_eq_left (by omega : 2 ∣ n-a)]
        rw [mul_comm (vonMangoldt a)]
        exact mul_le_mul (by linarith [he a]) (L_bound n a ha₁ (by omega))
          vonMangoldt_nonneg (add_nonneg (he _) (he _))
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, reflect n E]
      nlinarith [mul_le_mul_of_nonneg_right (even_mass n hn) hp]

end Odd75
end

open ArithmeticFunction Finset Real
noncomputable section

namespace Odd75

lemma psibound (hRH : RiemannHypothesis) (n : ℕ) (hn : 3 ≤ n) :
    |D n| ≤ 500*Real.sqrt n*(Real.log n)^2 := by
  have hin : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have him : (1:ℝ) ≤ ((n-1 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hm : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hs := Real.one_le_sqrt.mpr hin
  have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log n))
  by_cases h : (73.2:ℝ) ≤ ((n-1:ℕ):ℝ)
  · have hz : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
      intro s h₁ h₂ he
      have hntriv : ¬ ∃ j : ℕ, s = -2 * ((j:ℂ)+1) := by
        rintro ⟨j,rfl⟩
        simp at h₁
        linarith [Nat.cast_nonneg (α := ℝ) j]
      exact h₁.ne' (hRH s he hntriv h₂)
    have hu := Conjectures.Goldbach.RhSchoenfeldPsi hz _ h
    rw [Nat.floor_natCast] at hu
    have hL := Real.log_nonneg him
    refine hu.trans ((div_le_self (by positivity : 0 ≤ Real.sqrt ((n-1:ℕ):ℝ)*
      (Real.log ((n-1:ℕ):ℝ))^2) (by linarith [pi_gt_three] : 1 ≤ 8*π)).trans ?_)
    exact mul_le_mul ((Real.sqrt_le_sqrt hm).trans (by linarith))
      (pow_le_pow_left₀ hL (Real.log_le_log (by linarith) hm) 2) (sq_nonneg _) (by positivity)
  · have hl := poslog n hn
    have hu : ∑ a ∈ Icc 1 (n-1), vonMangoldt a ≤ 74*Real.log n := by
      calc
        _ ≤ ∑ _a ∈ Icc 1 (n-1), Real.log n := by
          apply sum_le_sum
          intro a ha
          obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
          exact L_bound n a ha₁ (by omega)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show n-1+1-1=n-1 by omega]
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hv : 0 ≤ ∑ a ∈ Icc 1 (n-1), vonMangoldt a :=
      sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hlog : Real.log n ≤ 2 * Real.log n^2 := by nlinarith
    have hlog' : 1/4 ≤ Real.log n^2 := by nlinarith
    unfold D
    rw [abs_le]
    constructor <;> linarith

theorem main (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → Odd n →
      |S n - S (n-1) + n| ≤ C*Real.sqrt n*(Real.log n)^2 := by
  refine ⟨1006, by norm_num, ?_⟩
  intro n hn ho
  have hin : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs := Real.one_le_sqrt.mpr hin
  have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log n))
  have hl : 1/4 ≤ Real.log n^2 := by nlinarith [poslog n hn]
  have h1 := abs_le.mp (T_bound n hn ho)
  have h2 := abs_le.mp (psibound hRH n hn)
  rw [step n hn, abs_le]
  constructor <;> linarith

end Odd75
end

theorem Conjectures.TriangleLogSaving.Am75 : open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b

∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → Odd n →
 |S n-S (n-1)+n| ≤ C*Real.sqrt n*(Real.log n)^2 := by
  intro hRH z S
  exact Odd75.main hRH
