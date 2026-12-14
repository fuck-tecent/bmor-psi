import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadPrimes

namespace GBDiag

noncomputable section
open Finset Filter

/-- Product retaining just the primes on which the affine slope is invertible. -/
def ellFree (w : ℕ) (K : ℝ) (a n : ℤ) : ℝ :=
  ∏ p ∈ n.natAbs.primeFactors.filter (fun p => w < p ∧ Nat.Coprime p a.natAbs), (1 + K / p)

theorem ellFree_ge_one (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (a n : ℤ) :
    1 ≤ ellFree w K a n :=
  one_le_prod₀ (fun p _ => le_add_of_nonneg_right (div_nonneg hK (Nat.cast_nonneg p)))

theorem ell_le_free (w : ℕ) {K : ℝ} (hK : 0 ≤ K) {a : ℤ} (ha : a ≠ 0) (n : ℤ) :
    ell w K n ≤ ell w K a * ellFree w K a n := by
  let S := n.natAbs.primeFactors.filter (w < ·)
  unfold ell ellFree
  rw [← prod_filter_mul_prod_filter_not S (fun p => ¬Nat.Coprime p a.natAbs)]
  apply mul_le_mul_of_nonneg_right _ (by unfold S; exact prod_nonneg fun _ _ => by positivity)
    |>.trans
  · exact le_of_eq (congrArg _ (by simp [S, filter_filter]))
  · refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (div_nonneg hK (Nat.cast_nonneg p)))
    intro p hp
    obtain ⟨hp', hd⟩ := mem_filter.mp hp
    obtain ⟨hp'', hw⟩ := mem_filter.mp hp'
    have hpr := Nat.prime_of_mem_primeFactors hp''
    exact mem_filter.mpr ⟨hpr.mem_primeFactors (not_not.mp (hpr.coprime_iff_not_dvd.not.mp hd))
      (Int.natAbs_ne_zero.mpr ha), hw⟩

private lemma pow_le_one_add {K p : ℝ} (hK : 0 ≤ K) (hp : 1 ≤ p) (k : ℕ) :
    (1 + K / p) ^ k ≤ 1 + (1 + K)^k / p := by
  have hp0 : 0 < p := by linarith
  induction k with
  | zero => simpa using show (0:ℝ) ≤ 1 / p by positivity
  | succ k ih =>
    have hle : (1 + K / p) ^ k ≤ (1 + K) ^ k :=
      pow_le_pow_left₀ (by positivity) (by gcongr; exact div_le_self hK hp) k
    rw [pow_succ, pow_succ]
    calc
      _ = (1 + K / p)^k + (1 + K / p)^k * (K / p) := by ring
      _ ≤ (1 + (1 + K)^k / p) + (1 + K)^k * (K / p) := by gcongr
      _ = _ := by ring

/-- Each active prime contributes a power saving even after a fixed high moment. -/
private theorem ellFree_pow_le {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ a n : ℤ,
      (ellFree w K a n)^k ≤
      ∏ p ∈ n.natAbs.primeFactors.filter (fun p => w < p ∧ Nat.Coprime p a.natAbs),
        (1 + (p:ℝ)^((-31:ℝ)/32)) := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 1/32 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((1+K)^k))] with w hw a n
  unfold ellFree
  rw [← prod_pow]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  obtain ⟨hp', hw', _⟩ := mem_filter.mp hp
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp'
  apply (pow_le_one_add hK hp1 k).trans
  apply add_le_add_right
  rw [show (-31:ℝ) / 32 = 1 / 32 - 1 by norm_num, Real.rpow_sub (by linarith : (0:ℝ) < p),
    Real.rpow_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_trans hw (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ w)
    (by exact_mod_cast hw'.le) (by norm_num))

/-- Expand a product over nonempty subsets, inject them into the corresponding
    positive divisors, and retain only the congruence with invertible slope. -/
theorem ellFree_divisor_majorant {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ (M : ℕ) (a n : ℤ), n.natAbs ≤ M →
      (ellFree w K a n)^k - 1 ≤
        ∑ q ∈ (Ioc w M).filter (fun q => Nat.Coprime q a.natAbs),
          if (q:ℤ) ∣ n then (q:ℝ)^((-31:ℝ)/32) else 0 := by
  filter_upwards [ellFree_pow_le hK k] with w hw M a n hM
  let S := n.natAbs.primeFactors.filter (fun p => w < p ∧ Nat.Coprime p a.natAbs)
  have hS : ∀ t ∈ S.powerset.erase ∅, t ⊆ S :=
    fun t ht => mem_powerset.mp (mem_of_mem_erase ht)
  have hpr : ∀ t ∈ S.powerset.erase ∅, ∀ p ∈ t, Nat.Prime p :=
    fun t ht _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (hS t ht hp)).1
  let f := fun t : Finset ℕ => ∏ p ∈ t, p
  have hd : ∀ t ∈ S.powerset.erase ∅, f t ∣ n.natAbs := by
    intro t ht
    exact (prod_dvd_prod_of_subset _ _ _ ((hS t ht).trans (filter_subset _ _))).trans
      (Nat.prod_primeFactors_dvd _)
  apply (sub_le_sub (hw a n) (le_refl 1)).trans
  rw [prod_one_add, ← sum_erase_add S.powerset _ (mem_powerset.mpr (empty_subset S)),
    prod_empty, add_sub_cancel_right]
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ ?_
  · intro t ht s hs h
    exact (Nat.primeFactors_prod (hpr t ht)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hpr s hs)))
  · intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1
    have hf : 0 < f t := prod_pos fun b hb => (hpr t ht b hb).pos
    have hpn : p ∈ n.natAbs.primeFactors := (mem_filter.mp (hS t ht hp)).1
    have hfn := Nat.le_of_dvd (Nat.mem_primeFactors.mp hpn).2.2.bot_lt (hd t ht)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, hfn.trans hM⟩, ?_⟩
    · exact ((mem_filter.mp (hS t ht hp)).2.1).trans_le
        (Nat.le_of_dvd hf (dvd_prod_of_mem _ hp))
    · exact Nat.coprime_prod_left_iff.mpr fun q hq => (mem_filter.mp (hS t ht hq)).2.2
  · intro t ht
    rw [ite_eq_left (Int.natCast_dvd.mpr (hd t ht)), Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    simp [f]
  · intro q _ _
    split <;> positivity

end
end GBDiag
