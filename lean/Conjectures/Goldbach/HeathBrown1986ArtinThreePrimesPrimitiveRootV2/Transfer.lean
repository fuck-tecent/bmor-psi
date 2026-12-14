import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.FactorPatterns
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.ExplicitDensity
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Orders
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.RankThree
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.LowerBound
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.SwitchUpper
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Balanced
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.APHigh

/-!
# An explicit constant for the union of the three primitive root sets

We keep only the primes congruent to 53 modulo 120. The lower sieve
and the switched upper sieve leave a difference of 0.060 on the same
scale. Of this, 0.001 suffices for the balanced semiprimes and the two
small-order exceptions combined. Passing from the dyadic sequence to
all large cutoffs loses a factor of at most two.
-/

noncomputable section
namespace HBArtin
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

def goodPrimes (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun p => p.Prime ∧ p % 120 = 53 ∧ hit p)

private theorem sifted_le {H : ℕ} {δ : ℝ} (hd : δ ≤ 1/10000) :
    ((lowerSet H).card:ℝ) ≤ ((goodPrimes H).card:ℝ) +
      ((exception H (smallOne H δ)).card:ℝ) + ((exception H (smallThree H δ)).card:ℝ) +
      ((balanced H δ).card:ℝ) + ((switchSet H).card:ℝ) := by
  let A := goodPrimes H
  let B := exception H (smallOne H δ)
  let C := exception H (smallThree H δ)
  let D := balanced H δ
  let E := switchSet H
  have hs : lowerSet H ⊆ A ∪ B ∪ C ∪ D ∪ E := by
    intro p hp
    rcases mem_union.mp (lower_cover hd hp) with hs|he
    · refine mem_union_left _ ?_
      rcases mem_union.mp hs with hs|hd'
      · refine mem_union_left _ ?_
        obtain ⟨hI,hs⟩ := mem_filter.mp hs
        have hr := (mem_filter.mp hp).2.2.1
        by_cases h : hit p
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hI,hs.1,hr,h⟩))
        rcases orders hs (mem_Icc.mp hI).2 h with h₁|h₃
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hI,hs.1,hs.2.1,h₁⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hI,hs.1,hs.2.1,h₃⟩)
      · exact mem_union_right _ hd'
    · exact mem_union_right _ he
  have h : (lowerSet H).card ≤ A.card + B.card + C.card + D.card + E.card := by
    have h₁ := card_le_card hs
    have h₂ := card_union_le A B
    have h₃ := card_union_le (A ∪ B) C
    have h₄ := card_union_le (A ∪ B ∪ C) D
    have h₅ := card_union_le (A ∪ B ∪ C ∪ D) E
    omega
  exact_mod_cast h

theorem dyadic_count (hg : DirichletGRH) :
    ∀ᶠ k : ℕ in atTop, (1/350:ℝ) * 2 * mass (2^k) ≤ ((goodPrimes (2^k)).card:ℝ) := by
  let ε := (1/3000:ℝ) * sieveDensity
  have he : 0 < ε := mul_pos (by norm_num) density_pos
  obtain ⟨δ₀,hδ₀,hbal⟩ := balanced_small ε he
  let δ : ℝ := min δ₀ (1/10000)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hd : δ ≤ 1/10000 := min_le_right _ _
  have hd' : δ ≤ 1/10 := by linarith
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [lower_bound hg high_estimate,ht.eventually (switch_upper hg),
    ht.eventually (hbal δ hδ (min_le_left _ _)),ht.eventually (rank_one hδ hd' ε he),
    ht.eventually (rank_three hδ hd' ε he)] with k hlo hsw hb h₁ h₃
  have hm : 0 ≤ mass (2^k) := by unfold mass; positivity
  refine (mul_le_mul_of_nonneg_right density_floor hm).trans ?_
  dsimp only [Function.comp_apply,ε,sieveDensity] at *
  linarith only [sifted_le (H := 2^k) hd,hlo,hsw,hb,h₁,h₃]

private theorem mass_dyadic {H X : ℕ} (hH : 1 < H) (hle : H ≤ X) (hu : X < 2*H) :
    mass X ≤ 2 * mass H := by
  have h : (1:ℝ) < H := by exact_mod_cast hH
  have hpos := Real.log_pos h
  have hlo := Real.log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr hle)
  unfold mass
  rw [← mul_div_assoc]
  exact div_le_div₀ (by positivity) (by exact_mod_cast hu.le) (sq_pos_of_pos hpos)
    ((sq_le_sq₀ hpos.le (hpos.le.trans hlo)).mpr hlo)

theorem explicit_count (hg : DirichletGRH) :
    ∀ᶠ X : ℕ in atTop, (1/350:ℝ) * (X:ℝ) / (Real.log X)^2 ≤
      ((goodPrimes X).card:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (dyadic_count hg)
  filter_upwards [eventually_ge_atTop (2^K),eventually_ge_atTop 2] with X hx hx₂
  let k := Nat.log 2 X
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hx
  have hle : 2^k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hu : X < 2 * 2^k := by
    simpa only [k,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hH : 1 < 2^k := by
    have hk₁ : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hx₂)
    exact one_lt_pow₀ (by decide) (by omega : k ≠ 0)
  have hs : goodPrimes (2^k) ⊆ goodPrimes X :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hle)
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mass_dyadic hH hle hu) (by norm_num : (0:ℝ) ≤ 1/350)).trans ?_
  rw [← mul_assoc]
  exact (hK k hk).trans (Nat.cast_le.mpr (card_le_card hs))

end HBArtin
