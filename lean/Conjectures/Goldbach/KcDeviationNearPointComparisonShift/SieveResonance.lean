import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.ScaleCoefficientBounds

/- Exact finite character and product algebra over the published P12 spectral cube.
No frequency is assumed reduced; no new target hypothesis is introduced. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

theorem generatorCharacter_nsmul (k : ComplexSieveCube m) (q : ℕ) :
    generatorCharacter m (q • k) = (generatorCharacter m k) ^ q := by
  simp only [generatorCharacter, tensorAdditiveChar, Pi.neg_apply,
    Pi.smul_apply, localAdditiveChar, neg_neg, mul_one]
  simp_rw [AddChar.map_nsmul_eq_pow]
  exact Finset.prod_pow _ _ _

theorem generatorCharacter_zero : generatorCharacter m 0 = 1 := by
  simp [generatorCharacter, tensorAdditiveChar, localAdditiveChar]

theorem resonance_nsmul_zero (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℕ) (k : ComplexSieveCube m)
    (hres : unitExp ((q : ℝ) * sieveFrequency m k) = 1) : q • k = 0 := by
  apply generatorCharacter_injective m hm hcop
  calc
    generatorCharacter m (q • k) = (generatorCharacter m k) ^ q :=
      generatorCharacter_nsmul m k q
    _ = unitExp ((q : ℝ) * sieveFrequency m k) := by
      rw [generatorCharacter_unitExp, unitExp_nat_mul]
    _ = 1 := hres
    _ = generatorCharacter m 0 := (generatorCharacter_zero m).symm

theorem resonance_coordinate_zero (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (q : ℕ) (k : ComplexSieveCube m)
    (hres : unitExp ((q : ℝ) * sieveFrequency m k) = 1)
    (i : ι) (hnot : ¬m i ∣ q) : k i = 0 := by
  letI : Fact (m i).Prime := ⟨hprime i⟩
  have hz := resonance_nsmul_zero m (fun j => (hprime j).pos) hcop q k hres
  have hi := congrFun hz i
  have hmul : (q : ZMod (m i)) * k i = 0 := by
    simpa only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] using hi
  rcases mul_eq_zero.mp hmul with hq | hk
  · exact False.elim (hnot ((CharP.cast_eq_zero_iff (ZMod (m i)) (m i) q).mp hq))
  · exact hk

private theorem zmod_coordinate_sum (i : ι) (a : ℝ) :
    (∑ u : ZMod (m i), if u = 0 then (1 : ℝ) else a) =
      1 + ((m i : ℝ) - 1) * a := by
  classical
  calc
    _ = ∑ u : ZMod (m i), (a + if u = 0 then 1 - a else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = 0 <;> simp [hu]
    _ = (m i : ℝ) * a + (1 - a) := by
      simp [Finset.sum_add_distrib, ZMod.card]
    _ = _ := by ring

/-- Exact product sum for a cube with all coordinates outside J fixed at zero. -/
theorem restricted_frequency_product_sum (J : Finset ι) (a : ι → ℝ) :
    (∑ k : ComplexSieveCube m with (∀ i, i ∉ J → k i = 0),
      ∏ i ∈ frequencySupport m k, a i) =
        ∏ i, if i ∈ J then (1 + ((m i : ℝ) - 1) * a i) else 1 := by
  classical
  let f (i : ι) (u : ZMod (m i)) : ℝ :=
    if i ∈ J then (if u = 0 then 1 else a i) else (if u = 0 then 1 else 0)
  have hpoint (k : ComplexSieveCube m) :
      (if (∀ i, i ∉ J → k i = 0) then (∏ i ∈ frequencySupport m k, a i) else 0) =
        ∏ i, f i (k i) := by
    split_ifs with hg
    · simp only [frequencySupport, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ J
      · by_cases hk : k i = 0 <;> simp [f, hi, hk]
      · have hk := hg i hi
        simp [f, hi, hk]
    · push_neg at hg
      obtain ⟨i, hi, hk⟩ := hg
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, hi, hk]
  rw [Finset.sum_filter]
  simp_rw [hpoint]
  calc
    _ = ∏ i, ∑ u : ZMod (m i), f i u := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ J
      · simp only [f, if_pos hi]
        exact zmod_coordinate_sum m i (a i)
      · simp [f, hi]

/-- The complete resonant mass bound before converting the finite prime count to q. -/
theorem scaled_resonant_coefficient_sum_bound
    (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (R : ℝ) (hR : 1 < R) (q : ℕ) :
    (∑ k : ComplexSieveCube m with unitExp ((q : ℝ) * sieveFrequency m k) = 1,
      |sieveMass m R * integerSieveCoefficient m R k|) ≤
        (5 : ℝ) ^ ((Finset.univ.filter (fun i => m i ∣ q)).card) := by
  classical
  let J : Finset ι := Finset.univ.filter (fun i => m i ∣ q)
  let a (i : ι) : ℝ := 4 / ((m i : ℝ) - 1)
  have hm1 : ∀ i, 1 < m i := fun i => (hprime i).one_lt
  have ha (i : ι) : 0 ≤ a i := by
    dsimp [a]
    have hmi : (1 : ℝ) < m i := by exact_mod_cast hm1 i
    positivity
  have hsub :
      (Finset.univ.filter (fun k : ComplexSieveCube m =>
        unitExp ((q : ℝ) * sieveFrequency m k) = 1)) ⊆
      (Finset.univ.filter (fun k : ComplexSieveCube m => ∀ i, i ∉ J → k i = 0)) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    have hnot : ¬m i ∣ q := by simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    exact resonance_coordinate_zero m hprime hcop q k (Finset.mem_filter.mp hk).2 i hnot
  calc
    _ ≤ ∑ k : ComplexSieveCube m with unitExp ((q : ℝ) * sieveFrequency m k) = 1,
          (∏ i ∈ frequencySupport m k, a i) := by
      apply Finset.sum_le_sum
      intro k _
      exact scaled_integerSieveCoefficient_product_bound m hm1 R hR k
    _ ≤ ∑ k : ComplexSieveCube m with (∀ i, i ∉ J → k i = 0),
          (∏ i ∈ frequencySupport m k, a i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k _ _
      exact Finset.prod_nonneg (fun i _ => ha i)
    _ = ∏ i, if i ∈ J then (1 + ((m i : ℝ) - 1) * a i) else 1 :=
      restricted_frequency_product_sum m J a
    _ = ∏ i, if i ∈ J then (5 : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ J
      · simp only [if_pos hi]
        dsimp [a]
        have hne : (m i : ℝ) - 1 ≠ 0 := by
          have hmi : (1 : ℝ) < m i := by exact_mod_cast hm1 i
          linarith
        field_simp
        ring
      · simp [hi]
    _ = (5 : ℝ) ^ J.card := by
      rw [← Finset.prod_filter]
      simp

end KcNpcShift
