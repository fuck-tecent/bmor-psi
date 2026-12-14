import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.CorrExpansion
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.LocalMean

/- Derived from FixedDiameterClusterPowerExceptions.CorrUnion in the same project. -/

/-!
For each prime in the union of the denominator supports, there are at
most sixteen choices of occupied positions. A squarefree denominator is
recovered from its support. This bounds the cost of all nonconstant terms
by the excess over one in a single Euler product.
-/

namespace FixedCluster.Corr
open Finset

noncomputable section

variable {ι : Type} [Fintype ι] {D V : ℕ} {Z d : ι → ℕ} {C : ℝ}

def primes (d : ι → ℕ) : Finset ℕ :=
  univ.biUnion fun i => (d i).primeFactors

def charge (C : ℝ) (d : ι → ℕ) : ℝ :=
  ∏ i, (2 * C ^ (d i).primeFactors.card)

theorem primes_sub (d : ι → ℕ) (i : ι) : (d i).primeFactors ⊆ primes d :=
  fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩

theorem primes_ok {p : ℕ} (hp : p ∈ primes d) : p.Prime := by
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hi

theorem primes_range (hZ : ∀ i, 1 ≤ Z i) (hd : ∀ i, d i ∈ den D (Z i)) :
    primes d ⊆ (Nat.primesLE (∏ i, Z i)).filter (D<·) := by
  intro p hp
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  rcases den_mem (hd i) with h | h
  · simp [h] at hi
  obtain ⟨hu, ht⟩ := mem_filter.mp (pf_subset_of_mem_ds h hi)
  obtain ⟨hl, hp'⟩ := Nat.mem_primesLE.mp hu
  have hle : Z i ≤ ∏ j, Z j :=
    single_le_prod (f := Z) (fun j _ => hZ j) (mem_univ i)
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hl.trans hle, hp'⟩, ht⟩

theorem primes_ne (hd : ∀ i, d i ∈ den D (Z i)) (h : d ≠ fun _ => 1) : primes d ≠ ∅ := by
  intro ht
  refine h (funext fun i => ?_)
  have he := primes_sub d i
  rw [ht, subset_empty] at he
  rw [← Nat.prod_primeFactors_of_squarefree (den_good (hd i)).2, he, prod_empty]

theorem charge_nonneg (hC : 1 ≤ C) (d : ι → ℕ) : 0 ≤ charge C d := by
  have h : 0 ≤ C := zero_le_one.trans hC
  exact prod_nonneg fun _ _ => by positivity

theorem charge_primes (hk : Fintype.card ι ≤ 4) (hC : 1 ≤ C) (d : ι → ℕ) :
    charge C d ≤ 16 * (C^4) ^ (primes d).card := by
  have h : 0 ≤ C := zero_le_one.trans hC
  calc
    _ ≤ ∏ _i : ι, (2 * C ^ (primes d).card) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (card_le_card (primes_sub d i)))
        (by norm_num)
    _ ≤ (2 * C ^ (primes d).card) ^ 4 := by
      rw [prod_const, card_univ]
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ hC)) hk
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (primes d).card, pow_mul]; norm_num

theorem charge_den (hk : Fintype.card ι ≤ 4) (hC : 1 ≤ C) (hD : C ≤ D)
    (hd : ∀ i, d i ∈ den D (Z i)) :
    charge C d ≤ 16 * ∏ i, (d i : ℝ) := by
  have h : 0 ≤ C := zero_le_one.trans hC
  have hc : ∀ i, C ^ (d i).primeFactors.card ≤ (d i : ℝ) := by
    intro i
    rcases den_mem (hd i) with h' | h'
    · simp [h']
    · exact pow_card_le_of_mem_ds h' h hD
  unfold charge
  rw [prod_mul_distrib, prod_const, card_univ]
  have htwo : (2 : ℝ)^Fintype.card ι ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num)
  exact mul_le_mul htwo (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hc i)
    (prod_nonneg fun _ _ => by positivity) (by norm_num)

private theorem fibre_card {s : Finset (ι → ℕ)} (hk : Fintype.card ι ≤ 4)
    (hs : ∀ d ∈ s, ∀ i, d i ∈ den D (Z i)) (P : Finset ℕ) :
    (s.filter (fun d => primes d = P)).card ≤ 16 ^ P.card := by
  classical
  let φ : (ι → ℕ) → ι → Finset ℕ := fun d i => (d i).primeFactors
  calc
    _ ≤ (Fintype.piFinset fun _ : ι => P.powerset).card := by
      apply card_le_card_of_injOn φ
      · intro d hd
        obtain ⟨-, he⟩ := mem_filter.mp hd
        exact Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (he ▸ primes_sub d i)
      · intro a ha b hb e
        funext i
        have h₁ := (den_good (hs a (mem_filter.mp ha).1 i)).2
        have h₂ := (den_good (hs b (mem_filter.mp hb).1 i)).2
        have he : (a i).primeFactors = (b i).primeFactors := congrFun e i
        rw [← Nat.prod_primeFactors_of_squarefree h₁, he,
          Nat.prod_primeFactors_of_squarefree h₂]
    _ ≤ (2 ^ P.card) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, card_powerset]
      exact Nat.pow_le_pow_right (by positivity) hk
    _ = _ := by rw [← pow_mul, mul_comm P.card, pow_mul]; norm_num

private theorem factor_le (C : ℝ) (V : ℕ) {p : ℕ} (hp : p.Prime) :
    1 + 16 * C ^ 4 * localBound V p ≤
      1 + 48 * C ^ 4 / ((p : ℝ) - 1)^2 +
        (if p ∣ V then 48 * C ^ 4 / ((p : ℝ) - 1) else 0) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 0 < (p : ℝ) - 1 := by linarith
  unfold localBound
  split
  · have hh : 0 ≤ C ^ 4 / ((p : ℝ) - 1) := by positivity
    simp only [div_eq_mul_inv, ← inv_pow] at hh ⊢
    linarith only [hh]
  · simp only [div_eq_mul_inv, ← inv_pow]
    exact le_of_eq (by ring)

private theorem sum_primes_le (D M V : ℕ) (C : ℝ) :
    (∑ t ∈ ((Nat.primesLE M).filter (D<·)).powerset.erase ∅,
      ∏ p ∈ t, 16 * C ^ 4 * localBound V p) ≤ corrEuler D M V (48 * C^4) - 1 := by
  let P := (Nat.primesLE M).filter (D<·)
  let g : ℕ → ℝ := fun p => 16 * C ^ 4 * localBound V p
  have h : ∅ ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  rw [le_sub_iff_add_le]
  calc
    _ = ∑ t ∈ P.powerset, ∏ p ∈ t, g p := by
      simpa only [prod_empty] using sum_erase_add _ (fun t => ∏ p ∈ t, g p) h
    _ = ∏ p ∈ P, (1 + g p) := (prod_one_add P).symm
    _ ≤ _ := by
      refine prod_le_prod₀ ?_ fun _ hp => factor_le C V (Nat.prime_of_mem_primesLE
        (mem_filter.mp hp).1)
      intro p hp
      have hh := localBound_nonneg V (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le
      dsimp [g]
      positivity

theorem sum_charges {s : Finset (ι → ℕ)} (hk : Fintype.card ι ≤ 4)
    (hC : 1 ≤ C) (hZ : ∀ i, 1 ≤ Z i) (hs : ∀ d ∈ s, ∀ i, d i ∈ den D (Z i))
    (hne : ∀ d ∈ s, d ≠ fun _ => 1) (V : ℕ) :
    (∑ d ∈ s, charge C d * ∏ p ∈ primes d, localBound V p) ≤
      16 * (corrEuler D (∏ i, Z i) V (48 * C ^ 4) - 1) := by
  let P := (Nat.primesLE (∏ i, Z i)).filter (D<·)
  have hmap : ∀ d ∈ s, primes d ∈ P.powerset.erase ∅ := fun d hd =>
    mem_erase.mpr ⟨primes_ne (hs d hd) (hne d hd), mem_powerset.mpr (primes_range hZ (hs d hd))⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_primes_le _ _ _ _) (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hsub := mem_powerset.mp (mem_erase.mp ht).2
  have ht' : 0 ≤ ∏ p ∈ t, localBound V p :=
    prod_nonneg fun _ hp => localBound_nonneg V
      (Nat.prime_of_mem_primesLE (mem_filter.mp (hsub hp)).1).two_le
  calc
    _ ≤ ∑ _d ∈ s.filter (fun d => primes d = t),
        16 * (C ^ 4) ^ t.card * ∏ p ∈ t, localBound V p := by
      refine sum_le_sum fun d hd => ?_
      rw [← (mem_filter.mp hd).2]
      exact mul_le_mul_of_nonneg_right (charge_primes hk hC d)
        ((mem_filter.mp hd).2.symm ▸ ht')
    _ ≤ 16 ^ t.card * (16 * (C ^ 4) ^ t.card * ∏ p ∈ t, localBound V p) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast fibre_card hk hs t
    _ = _ := by rw [prod_mul_distrib, prod_const, mul_pow]; ring

end
end FixedCluster.Corr
