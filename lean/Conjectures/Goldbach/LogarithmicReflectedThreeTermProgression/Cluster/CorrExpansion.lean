import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.PolyBasic

/- Derived from FixedDiameterClusterPowerExceptions.CorrExpansion in the same project. -/

/-!
Expand a product of sparse polynomials by denominator tuples. We include
the constant term as denominator one, but separate this one tuple before
bounding the other contributions in absolute value.
-/

namespace FixedCluster.Corr
open Finset

noncomputable section

def den (D Z : ℕ) := insert 1 (ds D Z)

theorem den_mem {D Z d : ℕ} (hd : d ∈ den D Z) : d = 1 ∨ d ∈ ds D Z :=
  mem_insert.mp hd

theorem den_bounds {D Z d : ℕ} (hZ : 1 ≤ Z) (hd : d ∈ den D Z) : 1 ≤ d ∧ d ≤ Z := by
  rcases den_mem hd with rfl | hd
  · exact ⟨le_rfl, hZ⟩
  · obtain ⟨h, h'⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact ⟨le_trans (by decide : 1 ≤ 2) h, h'⟩

theorem den_good {D Z d : ℕ} (hd : d ∈ den D Z) :
    d.Coprime (primorial D) ∧ Squarefree d := by
  rcases den_mem hd with rfl | hd
  · simp
  · exact (mem_filter.mp hd).2.symm

theorem den_card (D : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) : (den D Z).card ≤ Z := by
  have hs : den D Z ⊆ Icc 1 Z := fun _ hd => mem_Icc.mpr (den_bounds hZ hd)
  simpa using card_le_card hs

theorem den_expand {D Z : ℕ} {A : Finset ℤ} {C ε : ℝ} {f : ℤ → ℝ}
    (he : ε ≤ 1) (hf : Poly D Z A C ε f) :
    ∃ F : ℕ → ℤ → ℝ, (∀ n, |F 1 n - 1| ≤ ε) ∧
      (∀ d ∈ den D Z, Atomic d A (2 * C ^ d.primeFactors.card) (F d)) ∧
      ∀ n, f n = ∑ d ∈ den D Z, F d n := by
  obtain ⟨c, G, hc, hG, hf⟩ := hf
  refine ⟨fun d n => if d = 1 then c else G d n, fun _ => by simpa using hc, ?_, ?_⟩
  · intro d hd
    rcases den_mem hd with rfl | hd
    · have hc' : |c| ≤ 2 := by
        rw [abs_le] at hc ⊢
        constructor <;> linarith
      refine ⟨Unit, univ, fun _ => c, fun _ _ => 0, ?_, ?_, ?_⟩
      · simp
      · simpa using hc'
      · simp [mon]
    · have hn : d ≠ 1 := ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
      obtain ⟨κ, s, c', g, hg, hc', hG'⟩ := hG d hd
      refine ⟨κ, s, c', g, hg, ?_, fun n => by simpa [hn] using hG' n⟩
      have hn' : 0 ≤ ∑ i ∈ s, |c' i| := sum_nonneg fun _ _ => abs_nonneg _
      linarith
  · intro n
    have h : 1 ∉ ds D Z := by simp [ds]
    rw [hf, den, sum_insert h]
    simp only [ite_true]
    refine congrArg (c + ·) (sum_congr rfl fun d hd => ?_)
    rw [ite_eq_right (show d ≠ 1 by rintro rfl; exact h hd)]

variable {ι : Type}

private theorem prod_close {f : ι → ℝ} {ε : ℝ} (he : ε ≤ 1)
    (hf : ∀ i, |f i - 1| ≤ ε) (s : Finset ι) :
    |(∏ i ∈ s, f i) - 1| ≤ (2 ^ s.card - 1) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' : |f i| ≤ 2 := by
      have h := abs_le.mp (hf i)
      rw [abs_le]
      constructor <;> linarith
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ,
      show f i * (∏ j ∈ s, f j) - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 2 * ((2 ^ s.card - 1) * ε) + ε :=
        by exact add_le_add (mul_le_mul hi' ih (abs_nonneg _) (by norm_num)) (hf i)
      _ = _ := by ring

variable [Fintype ι]

theorem constant_error {ε : ℝ} {F : ι → ℤ → ℝ} (hk : Fintype.card ι ≤ 4)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hf : ∀ i n, |F i n - 1| ≤ ε) (S : Finset ℕ) :
    |(∑ n ∈ S, ∏ i, F i n) - (S.card : ℝ)| ≤ (S.card : ℝ) * (16 * ε) := by
  calc
    _ = |∑ n ∈ S, ((∏ i, F i n) - 1)| := by rw [sum_sub_distrib]; simp
    _ ≤ ∑ _ ∈ S, 16 * ε := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      refine (prod_close (f := fun i => F i n) he' (fun i => hf i n) univ).trans ?_
      rw [card_univ]
      have h : (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ 4 :=
        pow_le_pow_right₀ (by norm_num) hk
      exact mul_le_mul_of_nonneg_right (by linarith) he
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem atomic_bound {d : ι → ℕ} {A : ι → Finset ℤ} {B : ι → ℝ}
    {F : ι → ℤ → ℝ} {S : Finset ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ i, Atomic (d i) (A i) (B i) (F i))
    (hmon : ∀ h : ι → ℕ → ℤ, (∀ i, ∀ p ∈ (d i).primeFactors, h i p ∈ A i) →
      |∑ n ∈ S, ∏ i, mon (d i) (h i) n| ≤ T) :
    |∑ n ∈ S, ∏ i, F i n| ≤ (∏ i, B i) * T := by
  classical
  unfold Atomic at hF
  choose κ s c g hg hc hF using hF
  have hprod (n : ℕ) :
      (∏ i, F i n) = ∑ j ∈ Fintype.piFinset s,
        (∏ i, c i (j i)) * (∏ i, mon (d i) (g i (j i)) n) := by
    simp_rw [hF]
    rw [prod_univ_sum]
    exact sum_congr rfl fun _ _ => prod_mul_distrib
  simp_rw [hprod]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ Fintype.piFinset s, (∏ i, |c i (j i)|) * T := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      rw [← mul_sum, abs_mul, abs_prod]
      exact mul_le_mul_of_nonneg_left (hmon (fun i => g i (j i))
        (fun i => hg i _ (Fintype.mem_piFinset.mp hj i)))
        (prod_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← prod_univ_sum s (fun i j => |c i j|)]
      exact mul_le_mul_of_nonneg_right (prod_le_prod₀
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => hc i)) hT

end
end FixedCluster.Corr
