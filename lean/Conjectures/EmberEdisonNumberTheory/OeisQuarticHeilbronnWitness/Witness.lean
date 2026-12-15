import Mathlib.Data.Finset.Range
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.NumberField.Norm






























 

open scoped NumberField

namespace QuarticWitness


 
def IsNormEuclidean (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ ξ : K, ∃ η : 𝓞 K, |Algebra.norm ℚ (ξ - (η : K))| < 1



 
def IsWitness (m : ℕ) (a : ℤ) (allowed : ℕ → Prop) : Prop :=
  ∀ n ∈ Finset.range m, allowed n →
    (n : ZMod m) ≠ (a : ZMod m) ^ 4 ∧ (n : ZMod m) ≠ -(a : ZMod m) ^ 4

instance instDecidableIsWitness {m : ℕ} {a : ℤ} {allowed : ℕ → Prop} [DecidablePred allowed] :
    Decidable (IsWitness m a allowed) := by
  unfold IsWitness
  infer_instance

 
theorem isWitness_iff (m : ℕ) (a : ℤ) (allowed : ℕ → Prop) :
    IsWitness m a allowed ↔
      ∀ n, allowed n → n < m →
        (n : ZMod m) ≠ (a : ZMod m) ^ 4 ∧ (n : ZMod m) ≠ -(a : ZMod m) ^ 4 := by
  constructor
  · intro h n ha hn
    exact h n (Finset.mem_range.mpr hn) ha
  · intro h n hn ha
    exact h n ha (Finset.mem_range.mp hn)

 
def witnessCheck (m : ℕ) (a : ℤ) (allowed : ℕ → Bool) : Bool :=
  decide (IsWitness m a (fun n => allowed n = true))


 
theorem witnessCheck_eq_true_iff (m : ℕ) (a : ℤ) (allowed : ℕ → Bool) :
    witnessCheck m a allowed = true ↔ IsWitness m a (fun n => allowed n = true) := by
  simp [witnessCheck]


 
def IsHeilbronnWitness (m : ℕ) (a : ℤ) (idealNorm : ℕ → Prop) : Prop :=
  IsWitness m a (fun n => 0 < n ∧ n.Coprime m ∧ idealNorm n)

 
theorem isHeilbronnWitness_iff (m : ℕ) (a : ℤ) (idealNorm : ℕ → Prop) :
    IsHeilbronnWitness m a idealNorm ↔
      ∀ n, 0 < n → n < m → n.Coprime m → idealNorm n →
        (n : ZMod m) ≠ (a : ZMod m) ^ 4 ∧ (n : ZMod m) ≠ -(a : ZMod m) ^ 4 := by
  constructor
  · intro h n hpos hn hcop hnorm
    exact h n (Finset.mem_range.mpr hn) ⟨hpos, hcop, hnorm⟩
  · intro h n hn hallowed
    exact h n hallowed.1 (Finset.mem_range.mp hn) hallowed.2.1 hallowed.2.2

 
theorem natAbs_cast_eq_or_eq_neg (m : ℕ) (z : ℤ) :
    (z.natAbs : ZMod m) = (z : ZMod m) ∨ (z.natAbs : ZMod m) = -(z : ZMod m) := by
  rcases abs_cases z with h | h
  · left
    rw [← Int.cast_natCast, Int.natCast_natAbs, h.1]
  · right
    rw [← Int.cast_natCast, Int.natCast_natAbs, h.1, Int.cast_neg]


 
theorem natAbs_ge_of_witness {m : ℕ} {a : ℤ} {allowed : ℕ → Prop}
    (hw : IsWitness m a allowed) {z : ℤ} (hz : (z : ZMod m) = (a : ZMod m) ^ 4)
    (hmem : allowed z.natAbs) : m ≤ z.natAbs := by
  by_contra hlt
  have hlt' : z.natAbs < m := by omega
  have h := hw z.natAbs (Finset.mem_range.mpr hlt') hmem
  rcases natAbs_cast_eq_or_eq_neg m z with hs | hs
  · exact h.1 (hs.trans hz)
  · exact h.2 (hs.trans (congrArg Neg.neg hz))


 
theorem natAbs_coprime_of_congr {m : ℕ} {a z : ℤ} (ha : IsCoprime a (m : ℤ))
    (hz : (z : ZMod m) = (a : ZMod m) ^ 4) : z.natAbs.Coprime m := by
  have hau : IsUnit (a : ZMod m) := by
    have h := ha.map (algebraMap ℤ (ZMod m))
    change IsCoprime (a : ZMod m) ((m : ℤ) : ZMod m) at h
    rw [Int.cast_natCast, ZMod.natCast_self, isCoprime_zero_right] at h
    exact h
  have hzu : IsUnit (z : ZMod m) := by
    rw [hz]
    exact hau.pow 4
  have hnu : IsUnit (z.natAbs : ZMod m) := by
    rcases natAbs_cast_eq_or_eq_neg m z with h | h
    · rw [h]
      exact hzu
    · rw [h]
      rw [IsUnit.neg_iff]
      exact hzu
  rw [ZMod.isUnit_iff_coprime] at hnu
  exact hnu


 
theorem norm_ge_of_witness
    {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (a : ℤ) (β : 𝓞 K) (allowed : ℕ → Prop)
    (hw : IsWitness m a allowed)
    (hcongr : ∀ η : 𝓞 K,
      (Algebra.norm ℤ ((a : 𝓞 K) - η * β) : ZMod m) = (a : ZMod m) ^ 4)
    (hmem : ∀ η : 𝓞 K, allowed (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs) :
    ∀ η : 𝓞 K, m ≤ (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs :=
  fun η => natAbs_ge_of_witness hw (hcongr η) (hmem η)


 
theorem norm_ge_of_heilbronn_witness
    {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (a : ℤ) (ha : IsCoprime a (m : ℤ)) (β : 𝓞 K) (idealNorm : ℕ → Prop)
    (hw : IsHeilbronnWitness m a idealNorm)
    (hcongr : ∀ η : 𝓞 K,
      (Algebra.norm ℤ ((a : 𝓞 K) - η * β) : ZMod m) = (a : ZMod m) ^ 4)
    (hmem : ∀ η : 𝓞 K,
      0 < (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs ∧
        idealNorm (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs) :
    ∀ η : 𝓞 K, m ≤ (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs := by
  intro η
  exact natAbs_ge_of_witness hw (hcongr η)
    ⟨(hmem η).1, natAbs_coprime_of_congr ha (hcongr η), (hmem η).2⟩


 
theorem exists_norm_lt_of_normEuclidean
    {K : Type*} [Field K] [NumberField K]
    (hE : IsNormEuclidean K) (a : ℤ) (β : 𝓞 K) {m : ℕ} (hm : 0 < m)
    (hβ : (Algebra.norm ℤ β).natAbs = m) :
    ∃ η : 𝓞 K, (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs < m := by
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero, Int.natAbs_zero] at hβ
    omega
  have hb : (β : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ0
  obtain ⟨η, hη⟩ := hE ((a : K) / (β : K))
  refine ⟨η, ?_⟩
  have hcoset : (((a : 𝓞 K) - η * β : 𝓞 K) : K) = (a : K) - (η : K) * (β : K) := by
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_intCast]
  have hmul : ((a : K) / (β : K) - (η : K)) * (β : K) = (((a : 𝓞 K) - η * β : 𝓞 K) : K) := by
    rw [sub_mul, div_mul_cancel₀ _ hb, hcoset]
  have hnorm : Algebra.norm ℚ ((a : K) / (β : K) - (η : K)) * Algebra.norm ℚ (β : K) =
      Algebra.norm ℚ (((a : 𝓞 K) - η * β : 𝓞 K) : K) := by
    rw [← map_mul, hmul]
  have hβabs : |Algebra.norm ℚ (β : K)| = (m : ℚ) := by
    rw [← Algebra.coe_norm_int β, ← hβ, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hlt : |Algebra.norm ℚ (((a : 𝓞 K) - η * β : 𝓞 K) : K)| < (m : ℚ) := by
    have h1 : |Algebra.norm ℚ (((a : 𝓞 K) - η * β : 𝓞 K) : K)| =
        |Algebra.norm ℚ ((a : K) / (β : K) - (η : K))| * |Algebra.norm ℚ (β : K)| := by
      rw [← hnorm, abs_mul]
    rw [h1, hβabs]
    calc |Algebra.norm ℚ ((a : K) / (β : K) - (η : K))| * (m : ℚ)
        < 1 * (m : ℚ) := mul_lt_mul_of_pos_right hη (by exact_mod_cast hm)
      _ = (m : ℚ) := one_mul _
  have habs : |Algebra.norm ℚ (((a : 𝓞 K) - η * β : 𝓞 K) : K)| =
      ((Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs : ℚ) := by
    rw [← Algebra.coe_norm_int, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs] at hlt
  exact_mod_cast hlt





 
theorem heilbronn_obstruction
    {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : 0 < m) (a : ℤ) (ha : IsCoprime a (m : ℤ)) (β : 𝓞 K)
    (hβ : (Algebra.norm ℤ β).natAbs = m) (idealNorm : ℕ → Prop)
    (hw : IsHeilbronnWitness m a idealNorm)
    (hcongr : ∀ η : 𝓞 K,
      (Algebra.norm ℤ ((a : 𝓞 K) - η * β) : ZMod m) = (a : ZMod m) ^ 4)
    (hmem : ∀ η : 𝓞 K,
      0 < (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs ∧
        idealNorm (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs) :
    (∀ η : 𝓞 K, m ≤ (Algebra.norm ℤ ((a : 𝓞 K) - η * β)).natAbs) ∧ ¬ IsNormEuclidean K := by
  have hbound := norm_ge_of_heilbronn_witness a ha β idealNorm hw hcongr hmem
  refine ⟨hbound, fun hE => ?_⟩
  obtain ⟨η, hη⟩ := exists_norm_lt_of_normEuclidean hE a β hm hβ
  exact not_lt_of_ge (hbound η) hη

end QuarticWitness
