import Conjectures.Erdos.P100.Part014

section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def samplingMomentCost (m k : ℕ) : ℝ :=
  2 * ((8 * (m : ℝ)) ^ m * (k : ℝ) ^ (m - 1) * k * 2 ^ (2 * m))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem samplingMomentCost_nonneg (m k : ℕ) : 0 ≤ samplingMomentCost m k := by
  unfold samplingMomentCost
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem samplingMomentCost_error {m k : ℕ} (hm : 0 < m) {epsilon : ℝ}
    (hsize : 256 * (m : ℝ) ≤ epsilon ^ 2 * k) :
    2 ^ (2 * m) * samplingMomentCost m k ≤ (k : ℝ) ^ (2 * m) * epsilon ^ (2 * m) := by
  have hkpow : (k : ℝ) ^ (m - 1) * k = (k : ℝ) ^ m := pow_sub_one_mul hm.ne' _
  have hcoeff : (2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (8 * (m : ℝ)) ^ m =
      (128 * (m : ℝ)) ^ m := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    ring
  have hidentity : (2 : ℝ) ^ (2 * m) * samplingMomentCost m k =
      2 * (128 * (m : ℝ)) ^ m * (k : ℝ) ^ m := by
    unfold samplingMomentCost
    calc
      _ = 2 * ((2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (8 * (m : ℝ)) ^ m) *
          ((k : ℝ) ^ (m - 1) * k) := by ring
      _ = _ := by rw [hcoeff, hkpow]
  have htwo : (2 : ℝ) ≤ 2 ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (1 : ℝ) ≤ 2)
      (show 1 ≤ m by omega)
  have hbase : 2 * (128 * (m : ℝ)) ≤ epsilon ^ 2 * k := by linarith
  have hpower := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (128 * (m : ℝ))) hbase m
  have hnum : 2 * (128 * (m : ℝ)) ^ m ≤ epsilon ^ (2 * m) * (k : ℝ) ^ m := by
    calc
      _ ≤ 2 ^ m * (128 * (m : ℝ)) ^ m := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ ≤ (epsilon ^ 2 * k) ^ m := by simpa only [mul_pow] using hpower
      _ = _ := by rw [mul_pow, ← pow_mul]
  rw [hidentity]
  calc
    _ ≤ (epsilon ^ (2 * m) * (k : ℝ) ^ m) * (k : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by rw [pow_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def crootSisaskSampleSize (m : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈256 * (m : ℝ) / epsilon ^ 2⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crootSisaskSampleSize_pos {m : ℕ} (hm : 0 < m) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < crootSisaskSampleSize m epsilon := by
  apply Nat.ceil_pos.mpr
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crootSisaskSampleSize_bound (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    256 * (m : ℝ) ≤ epsilon ^ 2 * crootSisaskSampleSize m epsilon := by
  have h := Nat.le_ceil (256 * (m : ℝ) / epsilon ^ 2)
  have h' := (div_le_iff₀ (sq_pos_of_pos hepsilon)).mp h
  simpa only [crootSisaskSampleSize, mul_comm] using h'
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicMZ
open Finset Fintype Nat
variable {ι : Type*} {A : Finset ι} {m n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_one (hA : A.Nonempty) (f : ι → ℝ) (a : Fin n → ι)
    (hf : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), f (a i) = 0) :
    |∑ i, f (a i)| ^ (m + 1) ≤
      (∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), |∑ i, (f (a i) - f (b i))| ^ (m + 1)) / (A.card) ^ n := by
  let B := (Fintype.piFinset fun _ : Fin n ↦ A)
  calc
    |∑ i, f (a i)| ^ (m + 1) =
        |∑ i, (f (a i) - (∑ b ∈ B, f (b i)) / (B.card))| ^ (m + 1) := by
      simp only [B, hf, sub_zero, zero_div]
    _ = |(∑ b ∈ B, ∑ i, (f (a i) - f (b i))) / (B.card)| ^ (m + 1) := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_const, sub_div, Finset.sum_comm, Finset.sum_div, nsmul_eq_mul, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow, mul_div_cancel_left₀]
      positivity
    _ = |∑ b ∈ B, ∑ i, (f (a i) - f (b i))| ^ (m + 1) / (B.card) ^ (m + 1) := by
      rw [abs_div, div_pow, Nat.abs_cast]
    _ ≤ (∑ b ∈ B, |∑ i, (f (a i) - f (b i))|) ^ (m + 1) / (B.card) ^ (m + 1) := by
      gcongr
      exact IsAbsoluteValue.abv_sum _ _ _
    _ = (∑ b ∈ B, |∑ i, (f (a i) - f (b i))|) ^ (m + 1) / (B.card) ^ m / (B.card) := by
      rw [div_div, ← Erdos100Aux.rootPowerSuccessor]
    _ ≤ (∑ b ∈ B, |∑ i, (f (a i) - f (b i))| ^ (m + 1)) / (B.card) := by
      gcongr
      exact pow_sum_div_card_le_sum_pow (fun _ _ ↦ abs_nonneg _) _
    _ = _ := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_one' (hA : A.Nonempty) (f : ι → ℝ)
    (hf : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), f (a i) = 0) (m : ℕ) (a : Fin n → ι) :
    |∑ i, f (a i)| ^ m ≤
      (∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), |∑ i, (f (a i) - f (b i))| ^ m) / (A.card) ^ n := by
  cases m
  · simp only [Erdos100Aux.rootPowerZero, Finset.sum_const, Finset.prod_const, Nat.smul_one_eq_cast,
      Finset.card_fin, Fintype.card_piFinset, ← Nat.cast_pow]
    rw [div_self]
    rw [Nat.cast_ne_zero, ← pos_iff_ne_zero]
    exact pow_pos (Finset.card_pos.2 hA) _
  exact step_one hA f a hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_two_aux (A : Finset ι) (f : ι → ℝ) (ε : Fin n → ℝ)
    (hε : ε ∈ (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℝ))) (g : (Fin n → ℝ) → ℝ) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), g (ε * (f ∘ a - f ∘ b)) =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), g (f ∘ a - f ∘ b) := by
  rw [← sum_product', ← sum_product']
  let swapper : (Fin n → ι) × (Fin n → ι) → (Fin n → ι) × (Fin n → ι) := by
    intro xy
    exact (fun i ↦ if ε i = 1 then xy.1 i else xy.2 i,
      fun i ↦ if ε i = 1 then xy.2 i else xy.1 i)
  have h₁ : ∀ a ∈ ((Fintype.piFinset fun _ : Fin n ↦ A)) ×ˢ ((Fintype.piFinset fun _ : Fin n ↦ A)), swapper a ∈ ((Fintype.piFinset fun _ : Fin n ↦ A)) ×ˢ ((Fintype.piFinset fun _ : Fin n ↦ A)) := by
    simp only [mem_product, mem_piFinset, ← forall_and, swapper]
    intro a h i
    split_ifs
    · exact h i
    · exact (h i).symm
  have h₂ : ∀ a ∈ ((Fintype.piFinset fun _ : Fin n ↦ A)) ×ˢ ((Fintype.piFinset fun _ : Fin n ↦ A)), swapper (swapper a) = a := fun a _ ↦ by
    ext <;> simp only [swapper] <;> split_ifs <;> rfl
  refine sum_nbij' swapper swapper h₁ h₁ h₂ h₂ ?_
  rintro ⟨a, b⟩ _
  congr with i : 1
  simp only [mem_piFinset, mem_insert, mem_singleton] at hε
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, swapper]
  split_ifs with h
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, h]
  rw [(hε i).resolve_right h]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_two (f : ι → ℝ) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, (f (a i) - f (b i))) ^ (2 * m) =
      2⁻¹ ^ n * ∑ ε ∈ (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℝ)),
        ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A),
          (∑ i, ε i * (f (a i) - f (b i))) ^ (2 * m) := by
  let B := (Fintype.piFinset fun _ : Fin n ↦ A)
  have h : ∀ ε ∈ (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℝ)),
      ∑ a ∈ B, ∑ b ∈ B, (∑ i, ε i * (f (a i) - f (b i))) ^ (2 * m) =
        ∑ a ∈ B, ∑ b ∈ B, (∑ i, (f (a i) - f (b i))) ^ (2 * m) :=
    fun ε hε ↦ step_two_aux A f _ hε fun z : Fin n → ℝ ↦ univ.sum z ^ (2 * m)
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_piFinset_const, card_pair, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_two, inv_pow, inv_mul_cancel_left₀]
  · positivity
  · norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_three (f : ι → ℝ) :
    ∑ ε ∈ (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℝ)),
      ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A),
        (∑ i, ε i * (f (a i) - f (b i))) ^ (2 * m) =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ k ∈ piAntidiag univ (2 * m),
        (multinomial univ k * ∏ t, (f (a t) - f (b t)) ^ k t) *
          ∑ ε ∈ (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℝ)), ∏ t, ε t ^ k t := by
  simp only [@Finset.sum_comm _ _ (Fin n → ℝ) _ _ ((Fintype.piFinset fun _ : Fin n ↦ A)), Finset.sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun a _ ↦ ?_
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [mul_pow, prod_mul_distrib, @Finset.sum_comm _ _ (Fin n → ℝ), ← Finset.mul_sum, ← sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_right_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_four {k : Fin n → ℕ} :
    ∑ ε ∈ (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℝ)), ∏ t, ε t ^ k t =
      2 ^ n * ite (∀ i, Even (k i)) 1 0 := by
  calc
    _ = ∏ i, ∑ j ∈ ({-1, 1} : Finset ℝ), j ^ k i := by rw [← Finset.sum_prod_piFinset]
    _ = ∏ i, if Even (k i) then 2 else 0 := by
      congr with i
      split_ifs <;> simp_all [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Finset.sum_pair (show (-1 : ℝ) ≠ 1 by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]), one_add_one_eq_two]
    _ = _ := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Fintype.prod_ite_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_six {f : ι → ℝ} {a b : Fin n → ι} :
    ∑ k ∈ piAntidiag univ m,
        (multinomial univ fun a ↦ 2 * k a : ℝ) *
          ∏ i, (f (a i) - f (b i)) ^ (2 * k i) ≤
      m ^ m * (∑ i, (f (a i) - f (b i)) ^ 2) ^ m := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  rw [mem_piAntidiag] at hk
  simp only [← mul_assoc, pow_mul]
  gcongr
  norm_cast
  refine multinomial_two_mul_le_mul_multinomial.trans ?_
  rw [hk.1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_seven {f : ι → ℝ} {a b : Fin n → ι} :
    m ^ m * (∑ i, (f (a i) - f (b i)) ^ 2 : ℝ) ^ m ≤
      m ^ m * 2 ^ m * (∑ i, (f (a i) ^ 2 + f (b i) ^ 2)) ^ m := by
  rw [← mul_pow, ← mul_pow, ← mul_pow, mul_assoc, Finset.mul_sum _ _ (2 : ℝ)]
  gcongr with i
  exact add_sq_le.trans_eq (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_eight {f : ι → ℝ} {a b : Fin n → ι} :
    m ^ m * 2 ^ m * (∑ i, (f (a i) ^ 2 + f (b i) ^ 2)) ^ m ≤
      m ^ m * 2 ^ (m + (m - 1)) *
        ((∑ i, f (a i) ^ 2) ^ m + (∑ i, f (b i) ^ 2) ^ m) := by
  rw [pow_add, ← mul_assoc _ _ (2 ^ _), mul_assoc _ (2 ^ (m - 1)), sum_add_distrib]
  gcongr
  refine add_pow_le ?_ ?_ m <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma end_step {f : ι → ℝ} (hm : 1 ≤ m) (hA : A.Nonempty) :
    (∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ k ∈ piAntidiag univ m,
      ↑(multinomial univ fun i ↦ 2 * k i) *
        ∏ t, (f (a t) - f (b t)) ^ (2 * k t)) / (A.card) ^ n ≤
      (4 * m) ^ m * ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, f (a i) ^ 2) ^ m := by
  let B := (Fintype.piFinset fun _ : Fin n ↦ A)
  calc
    (∑ a ∈ B, ∑ b ∈ B, ∑ k ∈ piAntidiag univ m,
      (multinomial univ fun i ↦ 2 * k i : ℝ) *
        ∏ t, (f (a t) - f (b t)) ^ (2 * k t)) / (A.card) ^ n ≤
      (∑ a ∈ B, ∑ b ∈ B, m ^ m * 2 ^ (m + (m - 1)) *
        ((∑ i, f (a i) ^ 2) ^ m + (∑ i, f (b i) ^ 2) ^ m) : ℝ) / (A.card) ^ n := by
        gcongr
        exact step_six.trans <| step_seven.trans step_eight
    _ = _ := by
      simp only [mul_add, sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← mul_add, ← two_mul, ← mul_assoc 2, ← mul_assoc 2, mul_right_comm 2,
        ← pow_succ' (2 : ℝ) (m + (m - 1)), add_assoc, Nat.sub_add_cancel hm, pow_add, ← mul_pow, ← mul_pow,
        Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
        mul_div_cancel_left₀]
      · norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
        dsimp [B]
      · positivity
namespace Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marcinkiewicz_zygmund' (m : ℕ) (f : ι → ℝ)
    (hf : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), f (a i) = 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, f (a i)) ^ (2 * m) ≤
      (4 * m) ^ m * ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, f (a i) ^ 2) ^ m := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have hm' : 1 ≤ m := by rwa [Nat.succ_le_iff]
  obtain rfl | hA := A.eq_empty_or_nonempty
  · cases n <;> cases m <;> simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  let B := (Fintype.piFinset fun _ : Fin n ↦ A)
  calc
    ∑ a ∈ B, (∑ i, f (a i)) ^ (2 * m) ≤
        ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A),
          (∑ b ∈ B, |∑ i, (f (a i) - f (b i))| ^ (2 * m)) / (A.card) ^ n := by
      gcongr
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, pow_mul, sq_abs] using step_one' hA f hf (2 * m) _
    _ = (∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A),
        ∑ k ∈ piAntidiag univ (2 * m) with ∀ i, 2 ∣ k i,
          multinomial univ (fun i ↦ k i) * ∏ t, (f (a t) - f (b t)) ^ k t) / (A.card) ^ n := by
      rw [← Finset.sum_div]
      simp_rw [pow_abs_two_mul]
      rw [step_two, step_three, mul_comm, inv_pow, ← div_eq_mul_inv, div_div]
      simp only [step_four, mul_ite, mul_zero, mul_one, ← sum_filter, ← sum_mul,
        even_iff_two_dvd]
      rw [mul_comm, mul_div_mul_left]
      positivity
    _ = (∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A),
        ∑ k ∈ (piAntidiag univ m).map
          ⟨(2 • ·), fun _ _ h ↦ funext fun i ↦
            mul_right_injective₀ two_ne_zero (congr_fun h i)⟩,
          multinomial univ (fun i ↦ k i) * ∏ t, (f (a t) - f (b t)) ^ k t) / (A.card) ^ n := by
      rw [map_nsmul_piAntidiag_univ m (ι := Fin n) (n := 2) two_ne_zero]
      apply congrArg (fun s : ℝ => s / (A.card : ℝ)^n)
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter]
    _ = (∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ k ∈ piAntidiag univ m,
        multinomial univ (fun i ↦ 2 * k i) *
          ∏ t, (f (a t) - f (b t)) ^ (2 * k t)) / (A.card) ^ n := by
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    _ ≤ _ := end_step hm' hA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marcinkiewicz_zygmund (hm : m ≠ 0) (f : ι → ℝ)
    (hf : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), f (a i) = 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, f (a i)) ^ (2 * m) ≤
      (4 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ i, f (a i) ^ (2 * m) := by
  obtain _ | m := m
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] at hm
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  calc
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, f (a i)) ^ (2 * (m + 1)) ≤
        (4 * ↑(m + 1)) ^ (m + 1) *
          ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), (∑ i, f (a i) ^ 2) ^ (m + 1) :=
      marcinkiewicz_zygmund' _ f hf
    _ ≤ (4 * ↑(m + 1)) ^ (m + 1) *
        (∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), n ^ m * ∑ i, f (a i) ^ (2 * (m + 1))) := by
      gcongr with a
      rw [← div_le_iff₀' (by positivity)]
      simpa only [Finset.card_fin, pow_mul] using
        pow_sum_div_card_le_sum_pow (f := fun i ↦ f (a i) ^ 2)
          (s := univ) (fun i _ ↦ by positivity) m
    _ ≤ (4 * ↑(m + 1)) ^ (m + 1) * n ^ m *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ i, f (a i) ^ (2 * (m + 1)) := by
      simp_rw [mul_assoc, Finset.mul_sum]
      rfl
end Real
namespace RCLike
variable {𝕜 : Type*} [RCLike 𝕜]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marcinkiewicz_zygmund (hm : m ≠ 0) (f : ι → 𝕜)
    (hf : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), f (a i) = 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ‖∑ i, f (a i)‖ ^ (2 * m) ≤
      (8 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ A), ∑ i, ‖f (a i)‖ ^ (2 * m) := by
  let f₁ x : ℝ := Erdos100Aux.rootRealPart (f x)
  let f₂ x : ℝ := Erdos100Aux.rootImaginaryPart (f x)
  let B := (Fintype.piFinset fun _ : Fin n ↦ A)
  have hf₁ i : ∑ a ∈ B, f₁ (a i) = 0 := by rw [← map_sum, hf, map_zero]
  have hf₂ i : ∑ a ∈ B, f₂ (a i) = 0 := by rw [← map_sum, hf, map_zero]
  have h₁ := Real.marcinkiewicz_zygmund hm _ hf₁
  have h₂ := Real.marcinkiewicz_zygmund hm _ hf₂
  dsimp [f₁, f₂] at h₁ h₂
  simp only [pow_mul, RCLike.norm_sq_eq_def, ← sq, map_sum, map_sum]
  calc
    ∑ a ∈ B, ((∑ i, Erdos100Aux.rootRealPart (f (a i))) ^ 2 +
        (∑ i, Erdos100Aux.rootImaginaryPart (f (a i))) ^ 2) ^ m ≤
        ∑ a ∈ B, 2 ^ (m - 1) *
          (((∑ i, Erdos100Aux.rootRealPart (f (a i))) ^ 2) ^ m +
            ((∑ i, Erdos100Aux.rootImaginaryPart (f (a i))) ^ 2) ^ m) := by
      gcongr with a
      apply add_pow_le <;> positivity
    _ = 2 ^ (m - 1) *
        (∑ a ∈ B, (∑ i, Erdos100Aux.rootRealPart (f (a i))) ^ (2 * m) +
          ∑ a ∈ B, (∑ i, Erdos100Aux.rootImaginaryPart (f (a i))) ^ (2 * m)) := by
      simp only [← sum_add_distrib, Finset.mul_sum, pow_mul]
    _ ≤ 2 ^ (m - 1) *
        ((4 * m) ^ m * n ^ (m - 1) *
            ∑ a ∈ B, ∑ i, Erdos100Aux.rootRealPart (f (a i)) ^ (2 * m) +
          (4 * m) ^ m * n ^ (m - 1) *
            ∑ a ∈ B, ∑ i, Erdos100Aux.rootImaginaryPart (f (a i)) ^ (2 * m)) := by
      gcongr
    _ = 2 ^ (m - 1) * ((4 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ B, ∑ i,
          (Erdos100Aux.rootRealPart (f (a i)) ^ (2 * m) +
            Erdos100Aux.rootImaginaryPart (f (a i)) ^ (2 * m))) := by
      simp_rw [sum_add_distrib, mul_add]
    _ ≤ 2 ^ (m - 1) * ((4 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ B, ∑ i,
          2 * (Erdos100Aux.rootRealPart (f (a i)) ^ 2 +
            Erdos100Aux.rootImaginaryPart (f (a i)) ^ 2) ^ m) := by
      simp_rw [pow_mul]
      gcongr
      apply pow_add_pow_le' <;> positivity
    _ = (8 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ B, ∑ i,
          (Erdos100Aux.rootRealPart (f (a i)) ^ 2 +
            Erdos100Aux.rootImaginaryPart (f (a i)) ^ 2) ^ m := by
      simp_rw [← Finset.mul_sum, show (8 : ℝ) = 2 * 4 by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies], mul_pow,
        ← pow_sub_one_mul hm (2 : ℝ)]
      ring
end RCLike
end Erdos3.CyclicMZ
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open Finset Fintype
open scoped BigOperators Pointwise
namespace CyclicCrootSisask
variable {N k m : ℕ} [NeZero N]
section LargeShifts
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A S : Finset G} {r : ℕ}
end LargeShifts
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def setAverageTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (∑ a ∈ A, f (x - a)) / A.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def centeredTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x a : ZMod N) : ℝ :=
  f (x - a) - setAverageTranslate A f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def sampleDeviation
    (A : Finset (ZMod N)) (f : ZMod N → ℝ)
    (a : Fin k → ZMod N) (x : ZMod N) : ℝ :=
  ∑ i, centeredTranslate A f x (a i)
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_centeredTranslate_eq_zero
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ) (x : ZMod N) :
    ∑ a ∈ A, centeredTranslate A f x a = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hA
  unfold centeredTranslate setAverageTranslate
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pointwise_sampleDeviation_moment
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    (hm : m ≠ 0) (x : ZMod N) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
  let g : ZMod N → ℝ := centeredTranslate A f x
  have hg : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), g (a i) = 0 := by
    intro i
    rw [Fintype.sum_piFinset_apply]
    rw [show ∑ b ∈ A, g b = 0 by
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, g] using sum_centeredTranslate_eq_zero hA f x]
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have h := Erdos3.CyclicMZ.RCLike.marcinkiewicz_zygmund
    (A := A) (n := k) hm g hg
  simpa only [Real.norm_eq_abs, sampleDeviation, g] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_sampleDeviation_moment
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    (hm : m ≠ 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
  rw [Finset.sum_comm]
  calc
    ∑ x : ZMod N, ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), |sampleDeviation A f a x| ^ (2 * m) ≤
        ∑ x : ZMod N, (8 * m) ^ m * k ^ (m - 1) *
          ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ i,
            |centeredTranslate A f x (a i)| ^ (2 * m) := by
      exact Finset.sum_le_sum fun x _ ↦ pointwise_sampleDeviation_moment hA f hm x
    _ = (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_setAverageTranslate_le
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (x : ZMod N) :
    |setAverageTranslate A f x| ≤ M := by
  have hcard : (0 : ℝ) < A.card := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hsum : ∑ a ∈ A, |f (x - a)| ≤ ∑ _a ∈ A, M := by
    exact Finset.sum_le_sum fun a _ ↦ hf (x - a)
  unfold setAverageTranslate
  calc
    |(∑ a ∈ A, f (x - a)) / (A.card : ℝ)| =
        |∑ a ∈ A, f (x - a)| / (A.card : ℝ) := by
      rw [abs_div, abs_of_pos hcard]
    _ ≤ (∑ a ∈ A, |f (x - a)|) / (A.card : ℝ) := by
      gcongr
      exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ _a ∈ A, M) / (A.card : ℝ) := by gcongr
    _ = M := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markov_card_good
    {ι : Type*} {S : Finset ι} {g : ι → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hg : ∀ a ∈ S, 0 ≤ g a)
    (h : ∑ a ∈ S, g a ≤ ε * c * S.card) :
    (1 - ε) * S.card ≤ (S.filter fun a ↦ g a ≤ c).card := by
  classical
  have hbad := h.trans'
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun a ↦ ¬g a ≤ c) S) fun i hi _ ↦ hg i hi)
  have hcount :=
    (Finset.card_nsmul_le_sum (S.filter fun a ↦ ¬g a ≤ c) g c
      (by simp +contextual [le_of_lt])).trans hbad
  rw [nsmul_eq_mul, mul_right_comm] at hcount
  have hcount' := le_of_mul_le_mul_right hcount hc
  rw [Finset.filter_not, Finset.cast_card_sdiff (Finset.filter_subset _ _)] at hcount'
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def goodSamples
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (k m : ℕ) (C : ℝ) :
    Finset (Fin k → ZMod N) :=
  ((Fintype.piFinset fun _ : Fin k ↦ A)).filter fun a ↦
    (∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m)) ≤ C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_goodSamples
    {A : Finset (ZMod N)} {f : ZMod N → ℝ} {C : ℝ}
    {a : Fin k → ZMod N} :
    a ∈ goodSamples A f k m C ↔
      a ∈ (Fintype.piFinset fun _ : Fin k ↦ A) ∧
        (∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m)) ≤ C := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, goodSamples]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sampleDeviation_sub_const_identity
    (A : Finset (ZMod N)) (f : ZMod N → ℝ)
    (a : Fin k → ZMod N) (t x : ZMod N) :
    sampleDeviation A f (a - fun _ ↦ t) x -
        sampleDeviation A f a (x + t) =
      (k : ℝ) *
        (setAverageTranslate A f (x + t) - setAverageTranslate A f x) := by
  unfold sampleDeviation centeredTranslate
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have harg (i : Fin k) : x - (a i - t) = x + t - a i := by abel
  simp_rw [harg]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goodSamples_give_almost_period
    {A : Finset (ZMod N)} {f : ZMod N → ℝ} {C : ℝ}
    {a : Fin k → ZMod N} {t : ZMod N}
    (ha : a ∈ goodSamples A f k m C)
    (hat : (a - fun _ ↦ t) ∈ goodSamples A f k m C) :
    (k : ℝ) ^ (2 * m) *
        ∑ x : ZMod N,
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
      2 ^ (2 * m) * C := by
  have haMoment := (mem_goodSamples (N := N) (k := k) (m := m)).1 ha |>.2
  have hatMoment := (mem_goodSamples (N := N) (k := k) (m := m)).1 hat |>.2
  have hshift :
      (∑ x : ZMod N, |sampleDeviation A f a (x + t)| ^ (2 * m)) =
        ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) := by
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl
  by_cases hm : m = 0
  · subst m
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using haMoment
  have hpne : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  calc
    (k : ℝ) ^ (2 * m) *
        ∑ x : ZMod N,
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) =
      ∑ x : ZMod N,
        ((k : ℝ) ^ (2 * m) *
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m)) := by
      rw [Finset.mul_sum]
    _ = ∑ x : ZMod N,
        |sampleDeviation A f (a - fun _ ↦ t) x -
          sampleDeviation A f a (x + t)| ^ (2 * m) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_pow]
      have hkabs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
      rw [← hkabs, ← abs_mul, ← sampleDeviation_sub_const_identity]
    _ ≤ ∑ x : ZMod N, 2 ^ (2 * m - 1) *
        (|sampleDeviation A f (a - fun _ ↦ t) x| ^ (2 * m) +
          |sampleDeviation A f a (x + t)| ^ (2 * m)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc
        |sampleDeviation A f (a - fun _ ↦ t) x -
            sampleDeviation A f a (x + t)| ^ (2 * m) ≤
          (|sampleDeviation A f (a - fun _ ↦ t) x| +
            |sampleDeviation A f a (x + t)|) ^ (2 * m) := by
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub _ _)
            _
        _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) _
    _ = 2 ^ (2 * m - 1) *
        ((∑ x : ZMod N,
            |sampleDeviation A f (a - fun _ ↦ t) x| ^ (2 * m)) +
          ∑ x : ZMod N, |sampleDeviation A f a (x + t)| ^ (2 * m)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 ^ (2 * m - 1) * (C + C) := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add hatMoment (by rwa [hshift])
      · positivity
    _ = 2 ^ (2 * m) * C := by
      conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_add, pow_one]
      ring
end CyclicCrootSisask
end Erdos3
end
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_shift_fiber {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) {k : ℕ}
    (L : Finset (Fin k → G)) (hL : L.Nonempty) (hLA : L ⊆ (Fintype.piFinset fun _ : Fin k ↦ A)) :
    ∃ (x : Fin k → G) (T : Finset G), T ⊆ S ∧ T.Nonempty ∧
      ((L.card : ℝ) * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card ∧
      ∀ t ∈ T, (x - fun _ => t) ∈ L := by
  classical
  let P := L ×ˢ S
  let X := (Fintype.piFinset fun _ : Fin k ↦ (A + S))
  let φ : ((Fin k → G) × G) → (Fin k → G) := fun z => z.1 + fun _ => z.2
  have hX : X.Nonempty := (hA.add hS).piFinset_const
  have hmap : ∀ z ∈ P, φ z ∈ X := by
    rintro ⟨a, t⟩ hat
    obtain ⟨ha, ht⟩ := Finset.mem_product.mp hat
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.add_mem_add (Fintype.mem_piFinset.mp (hLA ha) i) ht
  have hXcard : (X.card : ℝ) = ((A + S).card : ℝ) ^ k := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, X]
  have hXne : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  have hpigeon : ∃ x ∈ X, ((L.card : ℝ) * S.card) / X.card ≤
      ∑ z ∈ P with φ z = x, (1 : ℝ) := by
    apply Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmap hX
    simp only [nsmul_eq_mul, sum_const, P, card_product, Nat.cast_mul]
    rw [mul_comm (X.card : ℝ), div_mul_cancel₀ _ hXne, mul_one]
  obtain ⟨x, _hx, hx⟩ := hpigeon
  let Q := P.filter (fun z => φ z = x)
  let T := Q.image Prod.snd
  have hQcard : (Q.card : ℝ) = ∑ z ∈ P with φ z = x, (1 : ℝ) := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Q]
  have hinj : Erdos100Aux.rootInjOn Prod.snd (Q : Set ((Fin k → G) × G)) := by
    rintro ⟨a, s⟩ has ⟨b, t⟩ hbt hst
    have hab : a + (fun _ => s) = b + fun _ => t :=
      (Finset.mem_filter.mp has).2.trans (Finset.mem_filter.mp hbt).2.symm
    cases hst
    apply Prod.ext
    · funext i
      exact add_right_cancel (congrFun hab i)
    · rfl
  have hTcard : T.card = Q.card := Finset.card_image_iff.mpr hinj
  have hQpos : (0 : ℝ) < Q.card := by
    have hratio : 0 < ((L.card : ℝ) * S.card) / X.card := by
      apply div_pos
      · exact mul_pos (by exact_mod_cast hL.card_pos) (by exact_mod_cast hS.card_pos)
      · exact_mod_cast hX.card_pos
    exact hratio.trans_le (by simpa only [← hQcard] using hx)
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, hTcard]
    exact_mod_cast hQpos
  refine ⟨x, T, ?_, hT, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  · rw [← hXcard, hTcard, hQcard]
    exact hx
  · intro t ht
    obtain ⟨⟨a, s⟩, has, hst⟩ := Finset.mem_image.mp ht
    have hax := (Finset.mem_filter.mp has).2
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp has).1).1
    have heq : (x - fun _ => t) = a := by
      funext i
      have h := congrFun hax i
      change a i + s = x i at h
      change s = t at hst
      simp only [Pi.sub_apply]
      rw [← h, hst, add_sub_cancel_right]
    rw [heq]
    exact ha
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators
variable {N k m : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_setAverageTranslate_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (n : ℕ) :
    ∑ x, |setAverageTranslate A f x| ^ n ≤ ∑ x, |f x| ^ n := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  cases n with
  | zero => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  | succ n =>
    have hpoint (x : ZMod N) : |setAverageTranslate A f x| ^ (n + 1) ≤
        (∑ a ∈ A, |f (x - a)| ^ (n + 1)) / A.card := by
      have habs : |setAverageTranslate A f x| ≤ (∑ a ∈ A, |f (x - a)|) / A.card := by
        rw [setAverageTranslate, abs_div, abs_of_pos hc]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
      have hj := pow_sum_div_card_le_sum_pow (s := A)
        (fun a _ => abs_nonneg (f (x - a))) n
      calc
        _ ≤ ((∑ a ∈ A, |f (x - a)|) / A.card) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = (∑ a ∈ A, |f (x - a)|) ^ (n + 1) / (A.card : ℝ) ^ n / A.card := by
          rw [div_pow, pow_succ (A.card : ℝ) n, div_mul_eq_div_div]
        _ ≤ _ := div_le_div_of_nonneg_right hj hc.le
    calc
      _ ≤ ∑ x, (∑ a ∈ A, |f (x - a)| ^ (n + 1)) / A.card :=
        Finset.sum_le_sum (fun x _ => hpoint x)
      _ = (∑ a ∈ A, ∑ x, |f (x - a)| ^ (n + 1)) / A.card := by
        rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ _a ∈ A, ∑ x, |f x| ^ (n + 1)) / A.card := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
      _ = _ := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hc.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_centeredTranslate_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (a : ZMod N) (hm : m ≠ 0) :
    ∑ x, |centeredTranslate A f x a| ^ (2 * m) ≤
      2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  have hpoint (x : ZMod N) : |centeredTranslate A f x a| ^ (2 * m) ≤
      2 ^ (2 * m - 1) * (|f (x - a)| ^ (2 * m) + |setAverageTranslate A f x| ^ (2 * m)) := by
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _).trans
    exact add_pow_le (abs_nonneg _) (abs_nonneg _) _
  have hshift : (∑ x, |f (x - a)| ^ (2 * m)) = ∑ x, |f x| ^ (2 * m) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ x, 2 ^ (2 * m - 1) *
        (|f (x - a)| ^ (2 * m) + |setAverageTranslate A f x| ^ (2 * m)) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = 2 ^ (2 * m - 1) * ((∑ x, |f x| ^ (2 * m)) +
        ∑ x, |setAverageTranslate A f x| ^ (2 * m)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    _ ≤ 2 ^ (2 * m - 1) * ((∑ x, |f x| ^ (2 * m)) + ∑ x, |f x| ^ (2 * m)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (sum_setAverageTranslate_pow_le hA f _)) (by positivity)
    _ = _ := by
      rw [← pow_sub_one_mul (show 2 * m ≠ 0 by omega) (2 : ℝ)]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_sampleDeviation_input_moment {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (hm : m ≠ 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ x, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) * (A.card : ℝ) ^ k * k *
        (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
  apply (global_sampleDeviation_moment (k := k) hA f hm).trans
  have hsum (a : Fin k → ZMod N) :
      ∑ x, ∑ i, |centeredTranslate A f x (a i)| ^ (2 * m) ≤
        k * (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : Fin k, 2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m) :=
        Finset.sum_le_sum (fun i _ => sum_centeredTranslate_pow_le hA f (a i) hm)
      _ = _ := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  calc
    _ ≤ (8 * m) ^ m * k ^ (m - 1) *
        ∑ _a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), k * (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum (fun a _ => hsum a)
      · positivity
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset_const, Nat.cast_pow]
      ring
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setAverageTranslate_sub (A : Finset (ZMod N)) (f g : ZMod N → ℝ) (x : ZMod N) :
    setAverageTranslate A (fun y => f y - g y) x =
      setAverageTranslate A f x - setAverageTranslate A g x := by
  simp only [setAverageTranslate, Finset.sum_sub_distrib, sub_div]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setAverageTranslate_rightTranslate (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x t : ZMod N) :
    setAverageTranslate A (fun y => f (y + t)) x = setAverageTranslate A f (x + t) := by
  unfold setAverageTranslate
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change f (x - a + t) = f (x + t - a)
  rw [show x - a + t = x + t - a by abel]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setAverageTranslate_abs_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (x : ZMod N) (n : ℕ) :
    |setAverageTranslate A f x| ^ n ≤ (∑ a ∈ A, |f (x - a)| ^ n) / A.card := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  cases n with
  | zero => simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hc.ne']
  | succ n =>
    have habs : |setAverageTranslate A f x| ≤ (∑ a ∈ A, |f (x - a)|) / A.card := by
      rw [setAverageTranslate, abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    have hj := pow_sum_div_card_le_sum_pow (s := A) (fun a _ => abs_nonneg (f (x - a))) n
    calc
      _ ≤ ((∑ a ∈ A, |f (x - a)|) / A.card) ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) habs _
      _ = (∑ a ∈ A, |f (x - a)|) ^ (n + 1) / (A.card : ℝ) ^ n / A.card := by
        rw [div_pow, pow_succ (A.card : ℝ) n, div_mul_eq_div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hj hc.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setAverageTranslate_abs_pow_le_total {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (x : ZMod N) (n : ℕ) :
    |setAverageTranslate A f x| ^ n ≤ (∑ y, |f y| ^ n) / A.card := by
  apply (setAverageTranslate_abs_pow_le hA f x n).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ y, |f (x - y)| ^ n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) (fun _ _ _ => by positivity)
    _ = _ := Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolution_period_moment_bound {L : Finset (ZMod N)} (hL : L.Nonempty)
    (u : ZMod N → ℝ) (t x : ZMod N) (n : ℕ) {E : ℝ}
    (hperiod : ∑ y, |u (y + t) - u y| ^ n ≤ E) :
    |setAverageTranslate L u (x + t) - setAverageTranslate L u x| ^ n ≤ E / L.card := by
  have h := setAverageTranslate_abs_pow_le_total hL (fun y => u (y + t) - u y) x n
  rw [setAverageTranslate_sub, setAverageTranslate_rightTranslate] at h
  exact h.trans (div_le_div_of_nonneg_right hperiod (Nat.cast_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def realSetIndicator (M : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ M then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_realSetIndicator_moment (M : Finset (ZMod N)) {n : ℕ} (hn : n ≠ 0) :
    (∑ x, |realSetIndicator M x| ^ n) = (M.card : ℝ) := by
  have hp (x : ZMod N) : |realSetIndicator M x| ^ n = if x ∈ M then 1 else 0 := by
    by_cases hx : x ∈ M <;> simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, realSetIndicator, hx, hn]
  simp only [hp]
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_period_moment_bound {L : Finset (ZMod N)} (hL : L.Nonempty)
    (A M : Finset (ZMod N)) (t x : ZMod N) {n : ℕ} (hn : n ≠ 0) {epsilon : ℝ}
    (hperiod : ∑ y,
      |setAverageTranslate A (realSetIndicator M) (y + t) -
        setAverageTranslate A (realSetIndicator M) y| ^ n ≤
          epsilon ^ n * ∑ y, |realSetIndicator M y| ^ n) :
    |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + t) -
      setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ^ n ≤
        epsilon ^ n * ((M.card : ℝ) / L.card) := by
  have h := convolution_period_moment_bound hL
    (setAverageTranslate A (realSetIndicator M)) t x n hperiod
  simpa only [sum_realSetIndicator_moment M hn, mul_div_assoc] using h
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_card_le_filter_of_sum_le {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ a ∈ S, 0 ≤ g a)
    (htotal : ∑ a ∈ S, g a ≤ (1 / 2 : ℝ) * C * S.card) :
    (S.card : ℝ) / 2 ≤ (S.filter (fun a => g a ≤ C)).card := by
  classical
  by_cases hpos : 0 < C
  · have h := markov_card_good hpos hg htotal
    norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] at h
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using h
  · have hzero : C = 0 := le_antisymm (not_lt.mp hpos) hC
    have hsum : ∑ a ∈ S, g a = 0 := by
      apply le_antisymm
      · simpa only [hzero, mul_zero, zero_mul] using htotal
      · exact Finset.sum_nonneg hg
    have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hsum
    have hfilter : S.filter (fun a => g a ≤ C) = S := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      rw [hpoint a ha, hzero]
    rw [hfilter]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
variable {N k m : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_samples_good_input_moment {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (hm : m ≠ 0) :
    (A.card : ℝ) ^ k / 2 ≤
      (goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m))).card := by
  let C := samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)
  have hC : 0 ≤ C := mul_nonneg (samplingMomentCost_nonneg _ _)
    (Finset.sum_nonneg (fun _ _ => by positivity))
  have htotal : ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ A), ∑ x, |sampleDeviation A f a x| ^ (2 * m) ≤
      (1 / 2 : ℝ) * C * ((Fintype.piFinset fun _ : Fin k ↦ A)).card := by
    apply (global_sampleDeviation_input_moment (k := k) hA f hm).trans_eq
    simp only [C, samplingMomentCost, Fintype.card_piFinset_const, Nat.cast_pow]
    ring
  have h := half_card_le_filter_of_sum_le ((Fintype.piFinset fun _ : Fin k ↦ A))
    (fun a => ∑ x, |sampleDeviation A f a x| ^ (2 * m)) hC
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) htotal
  simpa only [goodSamples, C, Fintype.card_piFinset_const, Nat.cast_pow] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem goodSamples_relative_moment_bound {A : Finset (ZMod N)} {f : ZMod N → ℝ}
    (hm : 0 < m) (hk : 0 < k) {epsilon : ℝ}
    (hsize : 256 * (m : ℝ) ≤ epsilon ^ 2 * k)
    {a : Fin k → ZMod N} {t : ZMod N}
    (ha : a ∈ goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)))
    (hat : (a - fun _ => t) ∈
      goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m))) :
    ∑ x, |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
      epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  have hraw := goodSamples_give_almost_period ha hat
  have hbudget := samplingMomentCost_error hm hsize
  have hS : (0 : ℝ) ≤ ∑ x, |f x| ^ (2 * m) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hupper := mul_le_mul_of_nonneg_right hbudget hS
  have hfinal : (k : ℝ) ^ (2 * m) *
      (∑ x, |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m)) ≤
        (k : ℝ) ^ (2 * m) * (epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
    apply hraw.trans
    simpa only [mul_assoc] using hupper
  exact le_of_mul_le_mul_left hfinal (pow_pos (by exact_mod_cast hk) _)
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
variable {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def convolutionMomentOrder (M L : Finset (ZMod N)) : ℕ :=
  ⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolutionMomentOrder_pos (M L : Finset (ZMod N)) :
    0 < convolutionMomentOrder M L := by
  apply Nat.ceil_pos.mpr
  have h := Real.log_nonneg (le_max_left 1 ((M.card : ℝ) / L.card))
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cardinal_ratio_le_exp_momentOrder (M L : Finset (ZMod N)) :
    (M.card : ℝ) / L.card ≤ Real.exp (2 * (convolutionMomentOrder M L : ℝ)) := by
  let R : ℝ := max 1 ((M.card : ℝ) / L.card)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (le_max_left _ _)
  have hceil : 1 + Real.log R ≤ (convolutionMomentOrder M L : ℝ) := Nat.le_ceil _
  have hm : (0 : ℝ) ≤ convolutionMomentOrder M L := Nat.cast_nonneg _
  calc
    _ ≤ R := le_max_right _ _
    _ = Real.exp (Real.log R) := (Real.exp_log hR).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolution_moment_to_pointwise (M L : Finset (ZMod N)) {delta z : ℝ}
    (hdelta : 0 < delta)
    (hz : |z| ^ (2 * convolutionMomentOrder M L) ≤
      (delta / Real.exp 1) ^ (2 * convolutionMomentOrder M L) * ((M.card : ℝ) / L.card)) :
    |z| ≤ delta := by
  let m := convolutionMomentOrder M L
  have hm : 0 < m := convolutionMomentOrder_pos M L
  have hexp : Real.exp (2 * (m : ℝ)) = Real.exp 1 ^ (2 * m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 (2 * m)
  apply le_of_pow_le_pow_left₀ (show 2 * m ≠ 0 by omega) hdelta.le
  calc
    _ ≤ (delta / Real.exp 1) ^ (2 * m) * ((M.card : ℝ) / L.card) := hz
    _ ≤ (delta / Real.exp 1) ^ (2 * m) * Real.exp (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (cardinal_ratio_le_exp_momentOrder M L) (by positivity)
    _ = delta ^ (2 * m) := by
      rw [hexp, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_ne_zero _))]
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators
variable {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setAverageTranslate_approx_of_shifts {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ}
    (hshift : ∀ t ∈ A, ∀ x, |u (x + t) - u x| ≤ delta) (x : ZMod N) :
    |setAverageTranslate A u x - u x| ≤ delta := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have heq : setAverageTranslate A u x - u x =
      (∑ t ∈ A, (u (x - t) - u x)) / A.card := by
    rw [setAverageTranslate, Finset.sum_sub_distrib, sub_div]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hpoint (t : ZMod N) (ht : t ∈ A) : |u (x - t) - u x| ≤ delta := by
    have h := hshift t ht (x - t)
    simpa only [sub_add_cancel, abs_sub_comm] using h
  rw [heq, abs_div, abs_of_pos hc]
  calc
    _ ≤ (∑ t ∈ A, |u (x - t) - u x|) / A.card :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    _ ≤ (∑ _t ∈ A, delta) / A.card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hc.le
    _ = delta := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hc.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def iteratedSetAverage (A : Finset (ZMod N)) (u : ZMod N → ℝ) :
    ℕ → ZMod N → ℝ
  | 0 => u
  | n + 1 => setAverageTranslate A (iteratedSetAverage A u n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iteratedSetAverage_uniform_error {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hstep : ∀ x, |setAverageTranslate A u x - u x| ≤ delta) (n : ℕ) :
    ∀ x, |iteratedSetAverage A u n x - u x| ≤ n * delta := by
  induction n with
  | zero => intro x; simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, iteratedSetAverage]
  | succ n ih =>
    intro x
    change |setAverageTranslate A (iteratedSetAverage A u n) x - u x| ≤ _
    have herror : |setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x| ≤
        n * delta := by
      rw [← setAverageTranslate_sub]
      exact abs_setAverageTranslate_le hA (fun y => iteratedSetAverage A u n y - u y)
        (mul_nonneg (Nat.cast_nonneg _) hdelta) ih x
    calc
      _ = |(setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x) +
          (setAverageTranslate A u x - u x)| := by congr 1; ring
      _ ≤ |setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x| +
          |setAverageTranslate A u x - u x| := abs_add_le _ _
      _ ≤ n * delta + delta := add_le_add herror (hstep x)
      _ = _ := by push_cast; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iteratedSetAverage_approx_of_shifts {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hshift : ∀ t ∈ A, ∀ x, |u (x + t) - u x| ≤ delta) (n : ℕ) (x : ZMod N) :
    |iteratedSetAverage A u n x - u x| ≤ n * delta :=
  iteratedSetAverage_uniform_error hA u hdelta (setAverageTranslate_approx_of_shifts hA u hshift) n x
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators Pointwise
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_almostPeriods {A S : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (f : ZMod N → ℝ)
    {m : ℕ} (hm : 0 < m) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let k := crootSisaskSampleSize m epsilon
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ s ∈ T, ∀ t ∈ T,
        ∑ x, |setAverageTranslate A f (x + (t - s)) - setAverageTranslate A f x| ^ (2 * m) ≤
          epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  classical
  intro k
  let C := samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)
  let L := goodSamples A f k m C
  have hhalf : (A.card : ℝ) ^ k / 2 ≤ L.card := half_samples_good_input_moment hA f hm.ne'
  have hLpos : (0 : ℝ) < L.card :=
    (div_pos (pow_pos (by exact_mod_cast hA.card_pos) _) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])).trans_le hhalf
  have hL : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast hLpos)
  have hLA : L ⊆ (Fintype.piFinset fun _ : Fin k ↦ A) := Finset.filter_subset _ _
  obtain ⟨x, T, hTS, hT, hcount, hgood⟩ := exists_local_shift_fiber hA hS L hL hLA
  refine ⟨T, hTS, hT, ?_, ?_⟩
  · apply le_trans _ hcount
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)) (by positivity)
  · intro s hs t ht
    have hbase : (x - fun _ => s) ∈ goodSamples A f k m C := hgood s hs
    have hshift : ((x - fun _ => s) - fun _ => t - s) ∈ goodSamples A f k m C := by
      have heq : ((x - fun _ => s) - fun _ => t - s) = x - fun _ => t := by
        funext i
        simp only [Pi.sub_apply]
        abel
      rw [heq]
      exact hgood t ht
    exact goodSamples_relative_moment_bound hm (crootSisaskSampleSize_pos hm hepsilon)
      (crootSisaskSampleSize_bound m hepsilon) hbase hshift
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open scoped BigOperators Pointwise
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_triple_almostPeriods {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m (delta / Real.exp 1)
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ s ∈ T, ∀ t ∈ T, ∀ x : ZMod N,
        |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + (t - s)) -
          setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ≤ delta := by
  intro m k
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := exists_local_almostPeriods hA hS (realSetIndicator M)
    (convolutionMomentOrder_pos M L) (div_pos hdelta (Real.exp_pos _))
  refine ⟨T, hTS, hT, hcount, ?_⟩
  intro s hs t ht x
  apply convolution_moment_to_pointwise M L hdelta
  exact triple_period_moment_bound hL A M (t - s) x
    (show 2 * m ≠ 0 by have := convolutionMomentOrder_pos M L; dsimp only [m]; omega)
    (hperiod s hs t ht)
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3.CyclicCrootSisask
open Finset
open scoped BigOperators Pointwise
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_boosted_triple_almostPeriods {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T X : Finset (ZMod N)) (z : ZMod N), T ⊆ S ∧ z ∈ T ∧
      X = T.map (Equiv.subRight z).toEmbedding ∧ 0 ∈ X ∧ X ⊆ S - S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ x, |iteratedSetAverage X u q x - u x| ≤ delta := by
  intro m k u
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdeltaq : 0 < delta / (q : ℝ) := div_pos hdelta hqR
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := exists_local_triple_almostPeriods hA hS hL M hdeltaq
  obtain ⟨z, hz⟩ := hT
  let X := T.map (Equiv.subRight z).toEmbedding
  have hzero : (0 : ZMod N) ∈ X := by
    apply Finset.mem_map.mpr
    exact ⟨z, hz, sub_self z⟩
  have hXS : X ⊆ S - S := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.sub_mem_sub (hTS ha) (hTS hz)
  refine ⟨T, X, z, hTS, hz, rfl, hzero, hXS, hcount, ?_⟩
  have hshift : ∀ t ∈ X, ∀ x, |u (x + t) - u x| ≤ delta / (q : ℝ) := by
    intro t ht x
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact hperiod z hz a ha x
  intro x
  have h := iteratedSetAverage_approx_of_shifts (show X.Nonempty from ⟨0, hzero⟩)
    u hdeltaq.le hshift q x
  have hcancel : (q : ℝ) * (delta / q) = delta := by field_simp
  exact h.trans_eq hcancel
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicBohr.Set
open Finset
open scoped BigOperators NNReal
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterBasis (Delta : Finset (AddChar (ZMod N) ℂ))
    (r : ℝ≥0) : Set N :=
  ofFrequencies (Delta.map AddChar.zmodAddEquiv.symm.toEmbedding) r r.coe_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_characterBasis (Delta : Finset (AddChar (ZMod N) ℂ)) (r : ℝ≥0) :
    (characterBasis Delta r).rank = Delta.card := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, characterBasis]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_characterBasis (Delta : Finset (AddChar (ZMod N) ℂ)) (r : ℝ≥0) :
    (characterBasis Delta r).radius = r := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_one_sub_le_of_mem_characterBasis
    {Delta : Finset (AddChar (ZMod N) ℂ)} {r : ℝ≥0} {x : ZMod N}
    (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ characterBasis Delta r) {psi : AddChar (ZMod N) ℂ} (hpsi : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); psi ∈ Delta) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    ‖1 - psi x‖ ≤ r := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  have hmem : AddChar.zmodAddEquiv.symm psi ∈
      Delta.map AddChar.zmodAddEquiv.symm.toEmbedding :=
    Finset.mem_map.mpr ⟨psi, hpsi, rfl⟩
  have h := mem_iff.mp hx _ hmem
  simpa only [characterBasis, radius_ofFrequencies, character,
    AddEquiv.apply_symm_apply] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_one_sub_le_of_mem_characterBasis_addSpan
    {Delta : Finset (AddChar (ZMod N) ℂ)} {r : ℝ≥0} {x : ZMod N}
    (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ characterBasis Delta r) {psi : AddChar (ZMod N) ℂ}
    (hpsi : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); psi ∈ Delta.addSpan) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    ‖1 - psi x‖ ≤ (Delta.card : ℝ) * r := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  obtain ⟨epsilon, hepsilon, hsum⟩ := Finset.mem_addSpan.mp hpsi
  rw [← hsum, AddChar.sum_apply]
  calc
    ‖1 - ∏ gamma ∈ Delta, (epsilon gamma • gamma) x‖ ≤
        ∑ gamma ∈ Delta, ‖1 - (epsilon gamma • gamma) x‖ :=
      norm_one_sub_prod_le_sum Delta _ (fun gamma _ => by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
    _ ≤ ∑ _gamma ∈ Delta, (r : ℝ) := by
      apply Finset.sum_le_sum
      intro gamma hgamma
      have h := norm_one_sub_le_of_mem_characterBasis hx hgamma
      rcases hepsilon gamma with hneg | hzero | hone
      · rw [hneg, neg_one_zsmul, AddChar.neg_apply, AddChar.map_neg_eq_conj]
        have heq : ‖1 - (starRingEnd ℂ) (gamma x)‖ = ‖1 - gamma x‖ := by
          simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using (RCLike.norm_conj (1 - gamma x))
        rwa [heq]
      · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hzero]
      · simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hone] using h
    _ = (Delta.card : ℝ) * r := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def adjoinCharacters (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) : Set N :=
  (B.ndilate sigma).meet (characterBasis Delta r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_adjoinCharacters_le (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) :
    (adjoinCharacters B Delta sigma r).rank ≤ B.rank + Delta.card := by
  simpa only [adjoinCharacters, rank_ndilate, rank_characterBasis] using
    rank_meet_le (B.ndilate sigma) (characterBasis Delta r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem radius_adjoinCharacters (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) :
    (adjoinCharacters B Delta sigma r).radius = min ((sigma : ℝ) * B.radius) r := by
  simp only [adjoinCharacters, radius_meet, radius_ndilate, radius_characterBasis]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinCharacters_subset_ndilate (B : Set N)
    (Delta : Finset (AddChar (ZMod N) ℂ)) (sigma r : ℝ≥0) :
    (adjoinCharacters B Delta sigma r).carrier ⊆ (B.ndilate sigma).carrier :=
  carrier_meet_subset_left _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_one_sub_le_of_relative_cover
    (B : Set N) (hBreg : B.IsRankRegular)
    {Delta Q : Finset (AddChar (ZMod N) ℂ)} {sigma r : ℝ≥0}
    (hsigma : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (hcover : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); ∀ psi ∈ Q, ∃ z ∈ Delta.addSpan,
      ∃ s ∈ Chang.largeSpectrum B.carrier (1 / 2), psi = z + s)
    {x : ZMod N} (hx : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); x ∈ adjoinCharacters B Delta sigma r)
    {psi : AddChar (ZMod N) ℂ} (hpsi : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); psi ∈ Q) : letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N);
    ‖1 - psi x‖ ≤ (Delta.card : ℝ) * r +
      800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := letI := OAI.Erdos3.CyclicBohr.Set.instMembershipZMod (N := N); by
  obtain ⟨z, hz, s, hs, rfl⟩ := hcover psi hpsi
  have hxB := adjoinCharacters_subset_ndilate B Delta sigma r hx
  have hxDelta : x ∈ characterBasis Delta r :=
    carrier_meet_subset_right (B.ndilate sigma) (characterBasis Delta r) hx
  have hzbound := norm_one_sub_le_of_mem_characterBasis_addSpan hxDelta hz
  have hsbound := Erdos3.norm_one_sub_le_of_mem_largeSpectrum_half hBreg hsigma hs hxB
  rw [AddChar.add_apply]
  exact (norm_one_sub_mul_of_norm_le_one (by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])).trans (add_le_add hzbound hsbound)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_regular_bohr_of_relative_cover
    (B : Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {Delta Q : Finset (AddChar (ZMod N) ℂ)} {sigma r : ℝ≥0}
    (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0))
    (hcover : ∀ psi ∈ Q, ∃ z ∈ Delta.addSpan,
      ∃ s ∈ Chang.largeSpectrum B.carrier (1 / 2), psi = z + s) :
    ∃ R : Set N, R.IsRankRegular ∧ R.rank ≤ B.rank + Delta.card ∧
      min ((sigma : ℝ) * B.radius) r / 2 ≤ R.radius ∧
      R.radius ≤ min ((sigma : ℝ) * B.radius) r ∧
      R.carrier ⊆ (B.ndilate sigma).carrier ∧
      ∀ x ∈ R.carrier, ∀ psi ∈ Q,
        ‖1 - psi x‖ ≤ (Delta.card : ℝ) * r +
          800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by
  let D := adjoinCharacters B Delta sigma r
  have hDpos : 0 < D.radius := by
    rw [radius_adjoinCharacters]
    exact lt_min (mul_pos (by exact_mod_cast hsigma0) hBpos) (by exact_mod_cast hr0)
  obtain ⟨R, hfreq, hRreg, hlo, hhi, hsub, _⟩ :=
    exists_controlled_regular_subdilate D hDpos 1 (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_one, OAI.Erdos3.CyclicBohr.Set.radius_adjoinCharacters, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) le_rfl
  have hRD : R.carrier ⊆ D.carrier := by simpa only [ndilate_one] using hsub
  have hrank : R.rank = D.rank := congrArg Finset.card hfreq
  refine ⟨R, hRreg, hrank.le.trans (rank_adjoinCharacters_le B Delta sigma r), ?_, ?_,
    hRD.trans (adjoinCharacters_subset_ndilate B Delta sigma r), ?_⟩
  · simpa only [NNReal.coe_one, one_mul, D, radius_adjoinCharacters] using hlo
  · simpa only [NNReal.coe_one, one_mul, D, radius_adjoinCharacters] using hhi
  · intro x hx psi hpsi
    exact norm_one_sub_le_of_relative_cover B hBreg hsigma hcover (hRD hx) hpsi
end Erdos3.CyclicBohr.Set
end
section
namespace Erdos3.RelativeChangSanders
open scoped NNReal
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localChangBaseScale_pos (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) :
    0 < localChangBaseScale B X eta := by
  unfold localChangBaseScale
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_regular_relative_spectrum_controller
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    (X : Finset (ZMod N)) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (eta : ℝ) (heta : 0 < eta) (sigma r : ℝ≥0)
    (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    ∃ rho : ℝ≥0, ∃ C : CyclicBohr.Set N,
      ∃ Delta : Finset (AddChar (ZMod N) ℂ), ∃ R : CyclicBohr.Set N,
        1 / 2 ≤ rho ∧ rho ≤ 1 ∧
        C = B.ndilate (rho * localChangBaseScale B X eta) ∧
        C.IsRankRegular ∧
        (Delta.card : ℝ) ≤ localChangDimension B X eta ∧
        Delta ⊆ Chang.largeSpectrum X eta ∧
        R.IsRankRegular ∧ R.rank ≤ B.rank + Delta.card ∧
        min ((sigma : ℝ) * ((localChangBaseScale B X eta : ℝ) * B.radius / 2)) r / 2 ≤
          R.radius ∧
        R.radius ≤ min ((sigma : ℝ) * ((localChangBaseScale B X eta : ℝ) * B.radius)) r ∧
        R.carrier ⊆ (C.ndilate sigma).carrier ∧
        ∀ x ∈ R.carrier, ∀ psi ∈ Chang.largeSpectrum X eta,
          ‖1 - psi x‖ ≤ localChangDimension B X eta * r +
            800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by
  obtain ⟨rho, C, Delta, hrho0, hrho1, hC, hCreg, hcard, hDelta, hcover⟩ :=
    exists_relativeLargeSpectrum_cover B hBpos hBreg X hX hXB eta heta
  have hCrank : C.rank = B.rank := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hC]
  have hrho0R : (1 / 2 : ℝ) ≤ rho := by exact_mod_cast hrho0
  have hrho1R : (rho : ℝ) ≤ 1 := by exact_mod_cast hrho1
  have ha : (0 : ℝ) < localChangBaseScale B X eta := by
    exact_mod_cast localChangBaseScale_pos B X eta
  have hCradius : C.radius = (rho : ℝ) * ((localChangBaseScale B X eta : ℝ) * B.radius) := by
    simp only [hC, CyclicBohr.Set.radius_ndilate, NNReal.coe_mul, mul_assoc]
  have hCpos : 0 < C.radius := by
    rw [hCradius]
    exact mul_pos (by linarith) (mul_pos ha hBpos)
  have hClo : (localChangBaseScale B X eta : ℝ) * B.radius / 2 ≤ C.radius := by
    rw [hCradius]
    nlinarith [mul_nonneg ha.le hBpos.le]
  have hChi : C.radius ≤ (localChangBaseScale B X eta : ℝ) * B.radius := by
    rw [hCradius]
    nlinarith [mul_nonneg ha.le hBpos.le]
  have hsigmaC : sigma ≤ 1 / (100 * (2 * max C.rank 1 : ℕ) : ℝ≥0) := by
    simpa only [hCrank] using hsigma
  obtain ⟨R, hRreg, hRrank, hRlo, hRhi, hRsub, hRphase⟩ :=
    CyclicBohr.Set.exists_regular_bohr_of_relative_cover
      C hCpos hCreg hsigma0 hr0 hsigmaC hcover
  refine ⟨rho, C, Delta, R, hrho0, hrho1, hC, hCreg, hcard, hDelta, hRreg,
    ?_, ?_, ?_, hRsub, ?_⟩
  · simpa only [hCrank] using hRrank
  · apply le_trans _ hRlo
    exact div_le_div_of_nonneg_right
      (min_le_min_right (r : ℝ) (mul_le_mul_of_nonneg_left hClo sigma.coe_nonneg))
      (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
  · apply hRhi.trans
    exact min_le_min_right (r : ℝ) (mul_le_mul_of_nonneg_left hChi sigma.coe_nonneg)
  · intro x hx psi hpsi
    have hphase := hRphase x hx psi hpsi
    rw [hCrank] at hphase
    exact hphase.trans (add_le_add
      (mul_le_mul_of_nonneg_right hcard r.coe_nonneg) le_rfl)
end Erdos3.RelativeChangSanders
end
section
open scoped BigOperators
namespace Erdos3
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierCoeff_finiteIndicator (A : Finset G) (psi : AddChar G ℂ) :
    finiteFourierCoeff (finiteIndicator A) psi =
      (∑ a ∈ A, star (psi a)) / (Fintype.card G : ℂ) := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, finiteFourierCoeff, Fintype.expect_eq_sum_div_card, finiteIndicator, ite_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierCoeff_averagingKernel {A : Finset G} (hA : A.Nonempty)
    (psi : AddChar G ℂ) :
    finiteFourierCoeff (averagingKernel A) psi = setFourierMultiplier A psi := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have heq : finiteFourierCoeff (averagingKernel A) psi =
      ((Fintype.card G : ℂ) / A.card) * finiteFourierCoeff (finiteIndicator A) psi := by
    unfold finiteFourierCoeff averagingKernel
    simp only [mul_assoc, Finset.mul_expect]
  rw [heq, finiteFourierCoeff_finiteIndicator, setFourierMultiplier,
    Finset.expect_eq_sum_div_card]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_sq_setFourierMultiplier {A : Finset G} (hA : A.Nonempty) :
    (∑ psi : AddChar G ℂ, ‖setFourierMultiplier A psi‖ ^ 2) =
      (Fintype.card G : ℝ) / A.card := by
  simp_rw [← finiteFourierCoeff_averagingKernel hA]
  rw [finiteFourier_parseval, mean_averagingKernel_norm_sq hA]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourierL1_triple_average_sq_le {A L : Finset G}
    (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset G) :
    fourierL1 (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) ^ 2 ≤
      (M.card : ℝ) / L.card := by
  let s : ℝ := ∑ psi : AddChar G ℂ,
    ‖setFourierMultiplier L psi‖ * ‖finiteFourierCoeff (finiteIndicator M) psi‖
  have hbound : fourierL1 (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) ≤ s := by
    unfold fourierL1
    apply Finset.sum_le_sum
    intro psi _
    rw [finiteFourierCoeff_finiteSetAverage, finiteFourierCoeff_finiteSetAverage]
    simp only [norm_mul]
    have hAone := norm_setFourierMultiplier_le_one hA psi
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) hAone) (norm_nonneg _)
  have hnonneg : 0 ≤ fourierL1
      (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hCS : s ^ 2 ≤
      (∑ psi : AddChar G ℂ, ‖setFourierMultiplier L psi‖ ^ 2) *
        ∑ psi : AddChar G ℂ, ‖finiteFourierCoeff (finiteIndicator M) psi‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  rw [sum_sq_setFourierMultiplier hL, finiteFourier_parseval, mean_indicator_norm_sq] at hCS
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcancel : ((Fintype.card G : ℝ) / L.card) * (M.card / (Fintype.card G : ℝ)) =
      (M.card : ℝ) / L.card := by field_simp
  exact (pow_le_pow_left₀ hnonneg hbound 2).trans (hCS.trans_eq hcancel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourierL1_triple_average_le {A L : Finset G}
    (hA : A.Nonempty) (hL : L.Nonempty) (M : Finset G) :
    fourierL1 (finiteSetAverage L (finiteSetAverage A (finiteIndicator M))) ≤
      Real.sqrt ((M.card : ℝ) / L.card) :=
  Real.le_sqrt_of_sq_le (fourierL1_triple_average_sq_le hA hL M)
end Erdos3
end
section
namespace Erdos3.CyclicCrootSisask
open scoped BigOperators
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteSetAverage_ofReal (A : Finset (ZMod N)) (u : ZMod N → ℝ) :
    finiteSetAverage A (fun x => (u x : ℂ)) = fun x => (setAverageTranslate A u x : ℂ) := by
  funext x
  rw [finiteSetAverage, Finset.expect_eq_sum_div_card, setAverageTranslate]
  push_cast
  rfl
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem iteratedFiniteSetAverage_ofReal (A : Finset (ZMod N)) (u : ZMod N → ℝ) (q : ℕ) :
    iteratedFiniteSetAverage A (fun x => (u x : ℂ)) q =
      fun x => (iteratedSetAverage A u q x : ℂ) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [iteratedFiniteSetAverage, ih, finiteSetAverage_ofReal]
      rfl
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteIndicator_eq_ofReal_realSetIndicator (M : Finset (ZMod N)) :
    finiteIndicator M = fun x => (realSetIndicator M x : ℂ) := by
  funext x
  by_cases hx : x ∈ M <;> simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, finiteIndicator, realSetIndicator, hx]
omit [NeZero N] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_average_ofReal (A L M : Finset (ZMod N)) :
    finiteSetAverage L (finiteSetAverage A (finiteIndicator M)) =
      fun x => (setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x : ℂ) := by
  rw [finiteIndicator_eq_ofReal_realSetIndicator, finiteSetAverage_ofReal, finiteSetAverage_ofReal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triple_translate_le_of_iterated_approx
    {A L X : Finset (ZMod N)} (hA : A.Nonempty) (hL : L.Nonempty) (hX : X.Nonempty)
    (M : Finset (ZMod N)) (q : ℕ) {delta eta theta : ℝ}
    (heta : 0 ≤ eta) (htheta : 0 ≤ theta) (t x : ZMod N) :
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    (∀ y, |iteratedSetAverage X u q y - u y| ≤ delta) →
    (∀ psi ∈ Chang.largeSpectrum X eta, ‖1 - psi t‖ ≤ theta) →
    |u (x - t) - u x| ≤
      2 * delta + (theta + 2 * eta ^ q) * Real.sqrt ((M.card : ℝ) / L.card) := by
  intro u happrox hphase
  let f := finiteSetAverage L (finiteSetAverage A (finiteIndicator M))
  have hf : f = fun y => (u y : ℂ) := triple_average_ofReal A L M
  have happrox' : ∀ y, ‖iteratedFiniteSetAverage X f q y - f y‖ ≤ delta := by
    intro y
    rw [hf, iteratedFiniteSetAverage_ofReal]
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using happrox y
  have h := translate_le_of_iteratedFiniteSetAverage_approx hX q f heta htheta t x happrox' hphase
  have hreal : |u (x - t) - u x| ≤ 2 * delta + (theta + 2 * eta ^ q) * fourierL1 f := by
    simpa only [hf, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
  exact hreal.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (fourierL1_triple_average_le hA hL M)
      (add_nonneg htheta (mul_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (pow_nonneg heta q)))))
end Erdos3.CyclicCrootSisask
end
section
namespace Erdos3
open scoped BigOperators NNReal Pointwise
variable {N : ℕ} [NeZero N]
namespace RelativeChangSanders
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localChangBaseScale_le_one
    (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) :
    localChangBaseScale B X eta ≤ 1 := by
  have hd : (1 : ℝ≥0) ≤ (2 * max B.rank 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ 2 * max B.rank 1 by omega)
  have hk : (1 : ℝ≥0) ≤ (2 * localChangCap B X eta + 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ 2 * localChangCap B X eta + 1 by omega)
  unfold localChangBaseScale
  rw [← one_div, div_le_one (by positivity)]
  nlinarith
end RelativeChangSanders
namespace CyclicCrootSisask
open RelativeChangSanders
end CyclicCrootSisask
end Erdos3
end
section
namespace Erdos3.CyclicCrootSisask
open scoped BigOperators NNReal Pointwise
open RelativeChangSanders
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_bohr_triple_almostPeriods_relative
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    {A S L : Finset (ZMod N)} (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (hSB : S ⊆ B.carrier) (M : Finset (ZMod N))
    (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta)
    (sigma r : ℝ≥0) (hsigma0 : 0 < sigma) (hr0 : 0 < r)
    (hsigma : sigma ≤ 1 / (100 * (2 * max B.rank 1 : ℕ) : ℝ≥0)) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T : Finset (ZMod N)) (R : CyclicBohr.Set N),
      T.Nonempty ∧ T ⊆ S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      R.IsRankRegular ∧ (R.rank : ℝ) ≤ B.rank + localChangDimension B T (1 / 2) ∧
      min ((sigma : ℝ) * ((localChangBaseScale B T (1 / 2) : ℝ) * B.radius / 2)) r / 2 ≤
        R.radius ∧
      R.radius ≤ r ∧
      R.carrier ⊆ B.carrier ∧
      ∀ t ∈ R.carrier, ∀ x,
        |u (x + t) - u x| ≤ 2 * delta +
          (localChangDimension B T (1 / 2) * r +
            800 * ((max B.rank 1 : ℕ) : ℝ) * sigma + 2 * (1 / 2 : ℝ) ^ q) *
              Real.sqrt ((M.card : ℝ) / L.card) := by
  intro m k u
  obtain ⟨T, X, z, hTS, hz, hXeq, hzero, hXS, hcount, happrox⟩ :=
    exists_local_boosted_triple_almostPeriods hA hS hL M q hq hdelta
  have hX : X.Nonempty := ⟨0, hzero⟩
  have hT : T.Nonempty := ⟨z, hz⟩
  obtain ⟨rho, C, Delta, R, hrho0, hrho1, hC, hCreg, hcard, hDelta,
      hRreg, hRrank, hRwidth, hRupper, hRsub, hphase⟩ :=
    exists_regular_relative_spectrum_controller B hBpos hBreg T hT (hTS.trans hSB)
      (1 / 2) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.ndilate_one, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) sigma r hsigma0 hr0 hsigma
  have hsigma1 : sigma ≤ 1 := by
    apply hsigma.trans
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 100 * (2 * max B.rank 1) by omega)
  have ha1 := localChangBaseScale_le_one B T (1 / 2)
  have hscale : sigma * (rho * localChangBaseScale B T (1 / 2)) ≤ 1 := by
    calc
      sigma * (rho * localChangBaseScale B T (1 / 2)) ≤ 1 * (1 * 1) :=
        mul_le_mul hsigma1 (mul_le_mul hrho1 ha1 (by positivity) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.ndilate_one, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]))
          (by positivity) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.ndilate_one, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
      _ = 1 := by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.ndilate_one, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have hCB : (C.ndilate sigma).carrier ⊆ B.carrier := by
    rw [hC, CyclicBohr.Set.ndilate_ndilate]
    simpa only [CyclicBohr.Set.ndilate_one] using
      CyclicBohr.Set.carrier_ndilate_mono (B := B) hscale
  have hdim0 : 0 ≤ localChangDimension B T (1 / 2) :=
    (Nat.cast_nonneg Delta.card).trans hcard
  refine ⟨T, R, hT, hTS, hcount, hRreg, ?_, hRwidth,
    hRupper.trans (min_le_right _ _), hRsub.trans hCB, ?_⟩
  · have hRrankR : (R.rank : ℝ) ≤ B.rank + Delta.card := by exact_mod_cast hRrank
    exact hRrankR.trans (add_le_add le_rfl hcard)
  · intro t ht x
    have htheta : 0 ≤ localChangDimension B T (1 / 2) * (r : ℝ) +
        800 * ((max B.rank 1 : ℕ) : ℝ) * sigma := by positivity
    have h := triple_translate_le_of_iterated_approx hA hL hX M q
      (eta := (1 / 2 : ℝ)) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.ndilate_one, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) htheta t (x + t) happrox
      (fun psi hpsi => hphase t ht psi (by
        rw [hXeq] at hpsi
        exact (Chang.mem_largeSpectrum_map_subRight_iff T z (1 / 2) psi).1 hpsi))
    simpa only [add_sub_cancel_right, abs_sub_comm] using h
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
open scoped BigOperators Pointwise
variable {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem setAverageTranslate_eq_expect (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) :
    setAverageTranslate A f x = 𝔼 a ∈ A, f (x - a) := by
  rw [setAverageTranslate, Finset.expect_eq_sum_div_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def differenceEventProbability
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) : ℝ :=
  𝔼 a ∈ A₁, 𝔼 b ∈ A₂, realSetIndicator K (a - b + t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem differenceEventProbability_eq_triple
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N) :
    differenceEventProbability A₁ A₂ K t =
      setAverageTranslate (-A₁) (setAverageTranslate A₂ (realSetIndicator K)) t := by
  rw [differenceEventProbability, setAverageTranslate_eq_expect, Finset.expect_neg_index]
  apply Finset.expect_congr rfl
  intro a _
  rw [setAverageTranslate_eq_expect]
  apply Finset.expect_congr rfl
  intro b _
  congr 1
  abel
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
open scoped BigOperators Pointwise
variable {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem differenceEventProbability_self_zero (A : Finset (ZMod N)) (hA : A.Nonempty) :
    differenceEventProbability A A (A - A) 0 = 1 := by
  unfold differenceEventProbability
  have hone : ∀ a ∈ A, ∀ b ∈ A, realSetIndicator (A - A) (a - b + 0) = 1 := by
    intro a ha b hb
    simp only [add_zero, realSetIndicator, ite_eq_left (Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩)]
  calc
    (𝔼 a ∈ A, 𝔼 b ∈ A, realSetIndicator (A - A) (a - b + 0)) =
        𝔼 _a ∈ A, 𝔼 _b ∈ A, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro a ha
      apply Finset.expect_congr rfl
      intro b hb
      exact hone a ha b hb
    _ = 1 := by rw [Finset.expect_const hA, Finset.expect_const hA]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_difference_event_of_probability_pos
    (A₁ A₂ K : Finset (ZMod N)) (t : ZMod N)
    (h : 0 < differenceEventProbability A₁ A₂ K t) :
    ∃ a ∈ A₁, ∃ b ∈ A₂, a - b + t ∈ K := by
  classical
  by_contra hnone
  push Not at hnone
  have hz : differenceEventProbability A₁ A₂ K t = 0 := by
    unfold differenceEventProbability
    calc
      (𝔼 a ∈ A₁, 𝔼 b ∈ A₂, realSetIndicator K (a - b + t)) =
          𝔼 _a ∈ A₁, 𝔼 _b ∈ A₂, (0 : ℝ) := by
        apply Finset.expect_congr rfl
        intro a ha
        apply Finset.expect_congr rfl
        intro b hb
        simp only [realSetIndicator, ite_eq_right (hnone a ha b hb)]
      _ = 0 := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_fourfold_difference_of_probability_pos (A : Finset (ZMod N)) (t : ZMod N)
    (h : 0 < differenceEventProbability A A (A - A) t) : t ∈ 2 • A - 2 • A := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_difference_event_of_probability_pos A A (A - A) t h
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_sub.mp hab
  have htwo : 2 • A = A + A := two_nsmul A
  rw [htwo]
  apply Finset.mem_sub.mpr
  refine ⟨c + b, Finset.mem_add.mpr ⟨c, hc, b, hb, rfl⟩,
    d + a, Finset.mem_add.mpr ⟨d, hd, a, ha, rfl⟩, ?_⟩
  calc
    (c + b) - (d + a) = (c - d) - (a - b) := by abel
    _ = (a - b + t) - (a - b) := by rw [hcd]
    _ = t := by abel
end Erdos3.CyclicCrootSisask
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.LocalConvolution
end Erdos3.LocalConvolution
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.CyclicCrootSisask
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem crootSisaskSampleSize_le (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (crootSisaskSampleSize m epsilon : ℝ) ≤ 256 * (m : ℝ) / epsilon ^ 2 + 1 := by
  apply (Nat.ceil_lt_add_one (show 0 ≤ 256 * (m : ℝ) / epsilon ^ 2 by positivity)).le
variable {N : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolutionMomentOrder_le (M L : Finset (ZMod N)) :
    (convolutionMomentOrder M L : ℝ) ≤ 2 + Real.log (max 1 ((M.card : ℝ) / L.card)) := by
  have hlog := Real.log_nonneg (le_max_left 1 ((M.card : ℝ) / L.card))
  have h := Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log (max 1 ((M.card : ℝ) / L.card)) by linarith)
  change (⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊ : ℝ) ≤ _
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem convolutionMomentOrder_le_of_ratio (M L : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp p) :
    (convolutionMomentOrder M L : ℝ) ≤ p + 2 := by
  have hmax : max 1 ((M.card : ℝ) / L.card) ≤ Real.exp p :=
    max_le (Real.one_le_exp_iff.mpr hp) hratio
  have hpos : (0 : ℝ) < max 1 ((M.card : ℝ) / L.card) :=
    lt_of_lt_of_le (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (le_max_left _ _)
  have hlog := Real.log_le_log hpos hmax
  rw [Real.log_exp] at hlog
  exact (convolutionMomentOrder_le M L).trans (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem localBoostedSampleSize_le (M L : Finset (ZMod N)) {p delta : ℝ}
    (hp : 0 ≤ p) (hratio : (M.card : ℝ) / L.card ≤ Real.exp p)
    (hdelta : 0 < delta) (q : ℕ) (hq : 0 < q) :
    (crootSisaskSampleSize (convolutionMomentOrder M L) ((delta / q) / Real.exp 1) : ℝ) ≤
      (256 * Real.exp 1 ^ 2 / delta ^ 2) * (p + 2) * (q : ℝ) ^ 2 + 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < (delta / (q : ℝ)) / Real.exp 1 := by positivity
  have hm := convolutionMomentOrder_le_of_ratio M L hp hratio
  apply (crootSisaskSampleSize_le _ he).trans
  have hid : 256 * (convolutionMomentOrder M L : ℝ) / ((delta / q) / Real.exp 1) ^ 2 + 1 =
      (256 * Real.exp 1 ^ 2 / delta ^ 2) * (convolutionMomentOrder M L : ℝ) * (q : ℝ) ^ 2 + 1 := by
    field_simp
  rw [hid]
  gcongr
end Erdos3.CyclicCrootSisask
end
end OAI
end

