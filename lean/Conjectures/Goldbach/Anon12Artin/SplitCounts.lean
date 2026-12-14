import Conjectures.Goldbach.Anon12Artin.Representations
import Conjectures.Goldbach.Anon12Artin.Scales

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Filter Finset Module Beal55Split NumberField

noncomputable section

def indicator (test : Prop) : ℝ := @ite ℝ test (Classical.propDecidable _) 1 0

def correction (d : ℕ) : ℝ := if d = 1 then 0 else 1

def invDegree (K : Type) [Field K] [NumberField K] := (finrank ℚ K : ℝ)⁻¹

def logRoot (K : Type) [Field K] [NumberField K] :=
  Real.log |(NumberField.discr K : ℝ)| / (finrank ℚ K : ℝ)

def radicalSize (q : ℕ) : ℝ := 2 * q * ((q : ℝ) - 1)

def RayRealization (b : ℤ) (q d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
    (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
    logRoot K ≤ ((q : ℝ) * d)^8 ∧ logRoot L ≤ ((q : ℝ) * d)^8 ∧
    invDegree K - correction d * invDegree L = localMass (probability false) d / radicalSize q ∧
    ∀ p : ℕ, p.Prime → (q*d)^8 < p → indicator (detected b q d p) =
      indicator (isSplitPrime K p) - correction d * indicator (isSplitPrime L p)

lemma count_indicator (S : Finset ℕ) (test : ℕ → Prop) :
    count S test = ∑ p ∈ S, indicator (test p) := by
  let : DecidablePred test := fun _ => Classical.propDecidable _
  exact (sum_boole test S).symm

lemma dyadic_split : ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∀ X : ℕ, 200 ≤ X → ∀ D : ℝ, logRoot K ≤ D →
    |count (dyadic X) (isSplitPrime K) - invDegree K * (dyadic X).card| ≤
      C * Real.sqrt X * (Real.log X + D) := by
  classical
  obtain ⟨base,hbase,hsplit⟩ := beal55_split_prime_estimate_main
  refine ⟨2*base,by positivity, fun K _ _ _ X hx D hD => ?_⟩
  have hbound (Y : ℕ) (hy : 100 ≤ Y) (hle : Y ≤ X) :
      |count (primesUpTo Y) (isSplitPrime K) - invDegree K * (primesUpTo Y).card| ≤
        base * Real.sqrt X * (Real.log X + D) := by
    have hy0 : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
    have hle' : (Y : ℝ) ≤ X := Nat.cast_le.mpr hle
    have he : count (primesUpTo Y) (isSplitPrime K) =
        (((primesUpTo Y).filter (isSplitPrime K)).card : ℝ) := rfl
    rw [he,invDegree,inv_mul_eq_div]
    have hp : 0 ≤ logRoot K := div_nonneg (Real.log_nonneg (by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))) (by positivity)
    have hl : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
    refine (hsplit K Y hy).trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle')
      hbase.le) (add_le_add (Real.log_le_log hy0 hle') hD) (add_nonneg hl hp) (by positivity))
  have hsub : primesUpTo (X/2) ⊆ primesUpTo X := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.div_le_self _ _)⟩,hp⟩
  have he : count (dyadic X) (isSplitPrime K) = count (primesUpTo X) (isSplitPrime K) -
      count (primesUpTo (X/2)) (isSplitPrime K) := by
    simp only [count_indicator, dyadic, sum_sdiff_eq_sub hsub]
  have he' : ((dyadic X).card : ℝ) = (primesUpTo X).card - ((primesUpTo (X/2)).card : ℝ) := by
    rw [dyadic,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub)]
  rw [he, he', abs_le]
  constructor <;> linarith only [abs_le.mp (hbound X (by omega) le_rfl),
    abs_le.mp (hbound (X/2) (by omega) (Nat.div_le_self _ _))]

lemma ray_counts : ∃ C : ℝ, 0 < C ∧ ∀ (b : ℤ) (q d X : ℕ), 200 ≤ X →
    (q*d)^8 ≤ X/2 → RayRealization b q d →
    |multiples (samples false b X q) (probe false) d - localMass (probability false) d *
      ((dyadic X).card / radicalSize q)| ≤ C * Real.sqrt X * (Real.log X + ((q : ℝ)*d)^8) := by
  obtain ⟨base,hbase,hmain⟩ := dyadic_split
  refine ⟨2*base,by positivity,fun b q d X hx hle hfields => ?_⟩
  obtain ⟨K,hk,hnk,hgk,L,hl,hnl,hgl,hDk,hDl,hdeg,hchar⟩ := hfields
  have he : count (dyadic X) (detected b q d) = count (dyadic X) (isSplitPrime K) -
      correction d * count (dyadic X) (isSplitPrime L) := by
    simp only [count_indicator, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => hchar p (mem_dyadic.mp hp).1 ?_
    exact hle.trans_lt (by have := (mem_dyadic.mp hp).2.1; omega)
  have hprod : localMass (probability false) d * ((dyadic X).card / radicalSize q) =
      (invDegree K - correction d * invDegree L) * (dyadic X).card := by rw [hdeg]; ring
  have h₁ := abs_le.mp (hmain K X hx _ hDk)
  have h₂ := abs_le.mp (hmain L X hx _ hDl)
  rw [small_count (by omega) b q d, he, hprod, abs_le]
  unfold correction
  split <;> constructor <;> linarith only [h₁,h₂]

lemma dyadic_main : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime →
    0 ≤ ((dyadic X).card : ℝ) / radicalSize q ∧
    ((dyadic X).card : ℝ) / radicalSize q ≤ C * budget false X q * Real.log X ^ dimension false := by
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4 + 1,by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le
    (show (0 : ℝ) < 1 by norm_num)),log_eventual 1] with X hpi hl
  intro q hq
  have hl0 : 0 < Real.log X := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hsize : (q : ℝ)^2 ≤ radicalSize q := by unfold radicalSize; nlinarith
  have hs : 0 < radicalSize q := lt_of_lt_of_le (by positivity) hsize
  have hsub : dyadic X ⊆ Nat.primesLE X := by
    intro p hp
    obtain ⟨hpr,_,hle⟩ := mem_dyadic.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle,hpr⟩
  have hcard := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  rw [Nat.floor_natCast] at hpi
  refine ⟨by positivity, (div_le_div₀ (by positivity) ((Nat.cast_le.mpr hcard).trans hpi)
    (by positivity) hsize).trans_eq ?_⟩
  simp only [budget, scale, secondFactor, dimension, Bool.false_eq_true, ite_false, pow_one]
  field_simp

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
