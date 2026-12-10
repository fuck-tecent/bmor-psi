import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunControls
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof2

namespace Dyadic2k.RI
noncomputable section

open Filter Finset
open Dyadic2k.P3star (primeInterval primeInterval_reciprocal_le primeCounting_eventually_le)

def oddPrimesUpTo (z : ℕ) : Finset ℕ := (range (z + 1)).filter (fun p => p.Prime ∧ Odd p)

def primePresieveBlock (z : ℕ) (j : Fin (FareyBrun.blockCount z)) : Finset ℕ :=
  (oddPrimesUpTo z).filter (fun p =>
    FareyBrun.edge z (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge z j.val)

theorem primePresieveBlock_disjoint {z : ℕ} (hz : 1 ≤ z) :
    Pairwise (fun i j : Fin (FareyBrun.blockCount z) =>
      Disjoint (primePresieveBlock z i) (primePresieveBlock z j)) := by
  intro i j hne
  refine disjoint_left.mpr fun p hi hj => ?_
  have hi2 := (mem_filter.mp hi).2
  have hj2 := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hlt
  · exact (not_lt_of_ge (hj2.2.trans (FareyBrun.edge_antitone hz (by omega : i.val + 1 ≤ j.val)))) hi2.1
  · exact (not_lt_of_ge (hi2.2.trans (FareyBrun.edge_antitone hz (by omega : j.val + 1 ≤ i.val)))) hj2.1

theorem primePresieveBlock_cover {z : ℕ} (hz : 2 ≤ z) :
    Finset.univ.biUnion (primePresieveBlock z) = oddPrimesUpTo z := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hj).1
  · intro hp
    have hpPrime := (mem_filter.mp hp).2.1
    have hpLez := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
    let Q : ℕ → Prop := fun j => FareyBrun.edge (z : ℝ) (j + 1) < p
    let M := FareyBrun.blockCount z
    have hM : 0 < M := by dsimp [M, FareyBrun.blockCount]; omega
    have hlast : Q (M - 1) := by
      dsimp [Q]
      rw [Nat.sub_add_cancel hM]
      exact (FareyBrun.last_edge hz).trans_le h2p
    have hex : ∃ j, Q j := ⟨M - 1, hlast⟩
    let j := Nat.find hex
    have hlow : Q j := Nat.find_spec hex
    have hjle : j ≤ M - 1 := Nat.find_min' hex hlast
    have hupp : (p : ℝ) ≤ FareyBrun.edge z j := by
      by_cases hj0 : j = 0
      · rw [hj0, FareyBrun.edge]
        simp only [pow_zero, div_one, Real.exp_log (show (0 : ℝ) < z by exact_mod_cast (by omega : 0 < z))]
        exact_mod_cast hpLez
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        change ¬ FareyBrun.edge z (j - 1 + 1) < (p : ℝ) at hmin
        rw [Nat.sub_add_cancel (by omega)] at hmin
        exact le_of_not_gt hmin
    exact mem_biUnion.mpr ⟨⟨j, by omega⟩, mem_univ _, mem_filter.mpr ⟨hp, hlow, hupp⟩⟩

private theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 ∧
      1 / ((p : ℝ) - 1) ≤ 2 / p := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  apply (div_le_div_iff₀ hpos (by linarith : (0 : ℝ) < p)).mpr
  linarith

private theorem primeSquareBlock_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Odd p ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ L ^ 2) →
      (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (primeCounting_eventually_le 1 (by norm_num))
  let B := max X (Real.exp 1)
  let C : ℝ := max 8 ((⌊B ^ 2⌋₊ + 1 : ℕ) : ℝ)
  have hB : 1 < B := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (le_max_right _ _)
  refine ⟨C, (by norm_num : (0 : ℝ) ≤ 8).trans (le_max_left _ _), ?_⟩
  intro L hL P hp
  by_cases hLB : B ≤ L
  · have hL' := hB.trans_le hLB
    have hLsq : L ≤ L ^ 2 := by nlinarith only [hL, mul_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ L - 1)]
    have hpi := primeInterval_reciprocal_le hL' hLsq (B := 2)
      (fun x hx => by norm_num at hX; exact hX x ((le_max_left _ _).trans (hLB.trans hx.1)))
    have hsub : P ⊆ primeInterval ⌊L⌋₊ ⌊L ^ 2⌋₊ := by
      intro p hp'
      obtain ⟨hpr, _, hlo, hhi⟩ := hp p hp'
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt' hpr.ne_zero).mpr hlo,
        (Nat.le_floor_iff' hpr.ne_zero).mpr hhi⟩, hpr⟩
    have hlog : 1 ≤ Real.log L := by
      have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hLB)
      simpa using h
    have hlog2 : Real.log (L ^ 2) = 2 * Real.log L := by rw [Real.log_pow]; norm_num
    rw [hlog2, Real.log_mul (by norm_num) (by linarith : Real.log L ≠ 0), add_sub_cancel_right] at hpi
    have hcap : (2 * Real.log L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hlogtwo : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    calc
      _ ≤ ∑ p ∈ P, 2 * (p : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp'
        exact (primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.2.trans_eq (div_eq_mul_inv ..)
      _ ≤ ∑ p ∈ primeInterval ⌊L⌋₊ ⌊L ^ 2⌋₊, 2 * (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 8 := by rw [← mul_sum]; linarith
      _ ≤ _ := le_max_left _ _
  · have hsub : P ⊆ range (⌊B ^ 2⌋₊ + 1) := by
      intro p hp'
      have hp0 := (hp p hp').1.ne_zero
      have hpB : (p : ℝ) ≤ B ^ 2 := (hp p hp').2.2.2.trans
        (pow_le_pow_left₀ (zero_le_one.trans hL) (le_of_lt (lt_of_not_ge hLB)) 2)
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff' hp0).mpr hpB))
    calc
      _ ≤ ∑ p ∈ P, (1 : ℝ) := sum_le_sum (fun p hp' =>
        ((primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.1).trans (by norm_num))
      _ ≤ ∑ p ∈ range (⌊B ^ 2⌋₊ + 1), (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
      _ = (⌊B ^ 2⌋₊ + 1 : ℕ) := by simp
      _ ≤ _ := le_max_right _ _

theorem primePresieveBlock_uniform_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℕ, 2 ≤ z → ∀ j : Fin (FareyBrun.blockCount z),
      (∑ p ∈ primePresieveBlock z j, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨C, hC, h⟩ := primeSquareBlock_bound
  refine ⟨C, hC, fun z hz j => ?_⟩
  let L := FareyBrun.edge z (j.val + 1)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have he : FareyBrun.edge (z : ℝ) j.val = L ^ 2 := by
    unfold L FareyBrun.edge
    rw [← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  apply h L hL
  intro p hp
  obtain ⟨hp', hlo, hhi⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp hp').2.1, (mem_filter.mp hp').2.2, hlo, he ▸ hhi⟩

/-- This constructs the auxiliary weights for all odd primes up to `z`.
    The exponent on the support is fixed before `z` varies. -/
theorem exists_smallPrime_sieve_weights (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∃ lower upper : ArithmeticFunction ℝ,
        (∀ n, ¬ (Odd n ∧ n ≤ U) → lower n = 0 ∧ upper n = 0) ∧
        (∀ n, |lower n| ≤ 1 ∧ |upper n| ≤ 1) ∧
        (∀ n p, p ∈ n.primeFactors → p ∉ oddPrimesUpTo z → lower n = 0 ∧ upper n = 0) ∧
        (∀ m, m ≠ 0 → divisorSum lower m ≤ sieveSetIndicator (oddPrimesUpTo z) m ∧
          sieveSetIndicator (oddPrimesUpTo z) m ≤ divisorSum upper m) ∧
        let V := ∏ p ∈ oddPrimesUpTo z, (1 - 1 / ((p : ℝ) - 1))
        V * (1 - e * Real.exp e) ≤ oddTotientMass U lower ∧
          oddTotientMass U upper ≤ V * Real.exp e ∧ V ≤ oddTotientMass U upper ∧
          oddTotientMass U lower ≤ oddTotientMass U upper := by
  classical
  obtain ⟨C, hC, hDensity⟩ := primePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro z U hz hzU
  let P := primePresieveBlock z
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  have hd := primePresieveBlock_disjoint hz1
  have hcover := primePresieveBlock_cover hz
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (mem_filter.mp hp).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ _ := by exact_mod_cast hzU
  have hTail := hL _ P (fun p => 1 / ((p : ℝ) - 1))
    (fun j p hp => ⟨(primeDensity_bounds (hpr j p hp).1 (hpr j p hp).2).1,
      (primeDensity_bounds (hpr j p hp).1 (hpr j p hp).2).2.1⟩) (hDensity z hz)
  refine ⟨brunLowerWeight P r, brunUpperWeight P r,
    brunWeights_supported P r hpr hd U B hB hBp hbudget, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨brunLowerWeight_abs_le_one P r (fun j p hp => (hpr j p hp).1) hd n,
      brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd n⟩
  · intro n p hp hnot
    exact brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp (fun h => hnot (hcover ▸ h))
  · intro m hm
    have h := brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ oddPrimesUpTo z, ¬ p ∣ m := by
      constructor
      · intro h p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hcover.symm ▸ hp)
        exact h j p hpj
      · intro h j p hp
        exact h p (hcover ▸ mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
    unfold sieveSetIndicator
    split at h
    · rename_i hzero
      rw [ite_eq_left (hI.mp hzero)]
      exact h
    · rename_i hzero
      rw [ite_eq_right (fun x => hzero (hI.mpr x))]
      exact h
  · have h := brunWeights_totient_bounds P r hpr hd U B hB hBp hbudget e hTail
    have heq : (∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))) =
        ∏ p ∈ oddPrimesUpTo z, (1 - 1 / ((p : ℝ) - 1)) := by
      rw [← prod_biUnion (fun i _ j _ hne => hd hne), hcover]
    simpa only [heq] using h

end
end Dyadic2k.RI
