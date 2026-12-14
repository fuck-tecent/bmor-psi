import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationDivisorSums
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationAbel
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.PrimeDistributionChebyshev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors

/- Adapted from AnalyticNumberTheory.ExponentialSums.VaughanIdentity, lixiang90 and contributors, Apache 2.0. -/
noncomputable section

open Complex Finset
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.ExponentialSums

section VaughanAlgebraicIdentity

def moebiusTrunc (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

def moebiusTail (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then (μ n : ℝ) else 0, by simp⟩

def vonMangoldtTrunc (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then Λ n else 0, by simp⟩

def vonMangoldtTail (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then Λ n else 0, by simp⟩

@[simp]
theorem moebiusTrunc_apply (U n : ℕ) :
    moebiusTrunc U n = if n ≤ U then (μ n : ℝ) else 0 := rfl

@[simp]
theorem moebiusTail_apply (U n : ℕ) :
    moebiusTail U n = if U < n then (μ n : ℝ) else 0 := rfl

@[simp]
theorem vonMangoldtTrunc_apply (V n : ℕ) :
    vonMangoldtTrunc V n = if n ≤ V then Λ n else 0 := rfl

@[simp]
theorem vonMangoldtTail_apply (V n : ℕ) :
    vonMangoldtTail V n = if V < n then Λ n else 0 := rfl

end VaughanAlgebraicIdentity

section DivisorSecondMomentAndLinearBounds

theorem sum_Icc_card_divisors_sq_le (Y : ℕ) :
    ∑ m ∈ Finset.Icc 1 Y, ((Nat.divisors m).card : ℝ) ^ 2 ≤
      (Y : ℝ) * (1 + Real.log (max Y 1 : ℕ)) ^ 3 := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  · have hmax : max Y 1 = Y := max_eq_left hY
    rw [hmax]
    let B := Finset.Icc 1 Y
    have hsq : ∀ m ∈ B, ((Nat.divisors m).card : ℝ) ^ 2 =
        ∑ p ∈ m.divisors ×ˢ m.divisors, (1 : ℝ) := by
      intro m _
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
    have hswap : ∑ m ∈ B, ((Nat.divisors m).card : ℝ) ^ 2 =
        ∑ p ∈ B ×ˢ B, (((B.filter (fun m => Nat.lcm p.1 p.2 ∣ m)).card : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl hsq]
      have hcomm :
          ∑ m ∈ B, ∑ p ∈ m.divisors ×ˢ m.divisors, (1 : ℝ) =
            ∑ m ∈ B, ∑ p ∈ B ×ˢ B, if Nat.lcm p.1 p.2 ∣ m then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
        have hm_le : m ≤ Y := (Finset.mem_Icc.mp hm).2
        have hsub : m.divisors ×ˢ m.divisors ⊆ B ×ˢ B := by
          intro p hp
          simp only [Finset.mem_product, Nat.mem_divisors] at hp
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hp.1.1 hm_pos,
            (Nat.le_of_dvd hm_pos hp.1.1).trans hm_le⟩,
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hp.2.1 hm_pos,
              (Nat.le_of_dvd hm_pos hp.2.1).trans hm_le⟩⟩
        have hfilt : (B ×ˢ B).filter (fun p => Nat.lcm p.1 p.2 ∣ m) = m.divisors ×ˢ m.divisors := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hlcm⟩
            exact ⟨⟨(Nat.dvd_lcm_left p.1 p.2).trans hlcm, hm_pos.ne'⟩,
              ⟨(Nat.dvd_lcm_right p.1 p.2).trans hlcm, hm_pos.ne'⟩⟩
          · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
            exact ⟨⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1 hm_pos, (Nat.le_of_dvd hm_pos h1).trans hm_le⟩,
              Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h2 hm_pos, (Nat.le_of_dvd hm_pos h2).trans hm_le⟩⟩,
              Nat.lcm_dvd h1 h2⟩
        rw [← hfilt, Finset.sum_filter]
      rw [hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : ∀ p ∈ B ×ˢ B,
        (((B.filter (fun m => Nat.lcm p.1 p.2 ∣ m)).card : ℕ) : ℝ) ≤
          (Y : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc, B] at hp
      let L := Nat.lcm p.1 p.2
      have hL_pos : 0 < L := Nat.lcm_pos hp.1.1 hp.2.1
      have hinj : Finset.card (B.filter (fun m => L ∣ m)) ≤ (Finset.Icc 1 (Y / L)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m / L) ?_ ?_
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, B] at hm
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hL_pos,
            Nat.div_le_div_right hm.1.2⟩
        · intro m₁ hm₁ m₂ hm₂ h
          dsimp only at h
          simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          calc m₁ = L * (m₁ / L) := (Nat.mul_div_cancel' hm₁.2).symm
            _ = L * (m₂ / L) := by rw [h]
            _ = m₂ := Nat.mul_div_cancel' hm₂.2
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hinj
      have hinjR : ((B.filter (fun m => L ∣ m)).card : ℝ) ≤ ((Y / L : ℕ) : ℝ) := by
        exact_mod_cast hinj
      exact hinjR.trans (Nat.cast_div_le (m := Y) (n := L))
    let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
    have hφ_inj : ∀ p₁ ∈ B ×ˢ B, ∀ p₂ ∈ B ×ˢ B, φ p₁ = φ p₂ → p₁ = p₂ := by
      intro p₁ _ p₂ _ heq
      have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg Prod.fst heq
      have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 :=
        congrArg (fun x => x.2.1) heq
      have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 :=
        congrArg (fun x => x.2.2) heq
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
          _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [hu, hg]
          _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
      have h2 : p₁.2 = p₂.2 := by
        calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
          _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [hv, hg]
          _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
      exact Prod.ext h1 h2
    have hφ_mem : (B ×ˢ B).image φ ⊆ B ×ˢ (B ×ˢ B) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc, B] at hp ⊢
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp.1.1
      have hg_le : Nat.gcd p.1 p.2 ≤ Y :=
        (Nat.le_of_dvd hp.1.1 (Nat.gcd_dvd_left p.1 p.2)).trans hp.1.2
      exact ⟨⟨hg_pos, hg_le⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hp.1.1 (Nat.gcd_dvd_left p.1 p.2)) hg_pos,
          (Nat.div_le_self p.1 _).trans hp.1.2⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd hp.2.1 (Nat.gcd_dvd_right p.1 p.2)) hg_pos,
          (Nat.div_le_self p.2 _).trans hp.2.2⟩⟩⟩
    have hlcm_eq : ∀ p ∈ B ×ˢ B,
        (Nat.lcm p.1 p.2 : ℝ) = ((φ p).1 : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2 : ℝ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc, B] at hp
      have hg_lcm := Nat.gcd_mul_lcm p.1 p.2
      have h1 : p.1 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
      have h2 : p.2 = Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
      have hmul : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 =
          Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by
        calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := hg_lcm
          _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
                (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [← h1, ← h2]
          _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by ring
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp.1.1
      exact_mod_cast Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have hY_R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hharm := sum_inv_le_one_add_log hY_R
    rw [Nat.floor_natCast] at hharm
    have hharm_nn : 0 ≤ ∑ n ∈ B, (n : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ m ∈ B, ((Nat.divisors m).card : ℝ) ^ 2
        = ∑ p ∈ B ×ˢ B, (((B.filter (fun m => Nat.lcm p.1 p.2 ∣ m)).card : ℕ) : ℝ) := hswap
      _ ≤ ∑ p ∈ B ×ˢ B, (Y : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := Finset.sum_le_sum hcard_le
      _ = ∑ p ∈ B ×ˢ B, (Y : ℝ) / (((φ p).1 : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2 : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_; rw [hlcm_eq p hp]
      _ = ∑ t ∈ (B ×ˢ B).image φ, (Y : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
          symm; exact Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj p₁ hp₁ p₂ hp₂ h)
      _ ≤ ∑ t ∈ B ×ˢ (B ×ˢ B), (Y : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_mem fun _ _ _ => by positivity
      _ = (Y : ℝ) * (∑ n ∈ B, (n : ℝ)⁻¹) ^ 3 := by
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product]
          simp only [div_eq_mul_inv, mul_inv, mul_assoc]
          have hliftY :
              ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (Y : ℝ) * ((g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹)) =
                (Y : ℝ) * ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
            calc ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (Y : ℝ) * ((g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹))
                = ∑ g ∈ B, ∑ u ∈ B, (Y : ℝ) * ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
                    rw [← Finset.mul_sum]
              _ = ∑ g ∈ B, (Y : ℝ) * ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                    refine Finset.sum_congr rfl fun g _ => by rw [← Finset.mul_sum]
              _ = (Y : ℝ) * ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                    rw [← Finset.mul_sum]
          rw [hliftY]
          congr 1
          rw [pow_three]
          calc ∑ g ∈ B, ∑ u ∈ B, ∑ v ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹)
              = ∑ g ∈ B, ∑ u ∈ B, (g : ℝ)⁻¹ * ((u : ℝ)⁻¹ * ∑ v ∈ B, (v : ℝ)⁻¹) := by
                  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
                  simp only [← mul_assoc]; rw [← Finset.mul_sum]
            _ = ∑ g ∈ B, (g : ℝ)⁻¹ * ((∑ u ∈ B, (u : ℝ)⁻¹) * ∑ v ∈ B, (v : ℝ)⁻¹) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [← Finset.mul_sum]
                  congr 1
                  rw [← Finset.sum_mul]
            _ = (∑ g ∈ B, (g : ℝ)⁻¹) * ((∑ u ∈ B, (u : ℝ)⁻¹) * ∑ v ∈ B, (v : ℝ)⁻¹) := by
                  rw [← Finset.sum_mul]
      _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
          gcongr

end DivisorSecondMomentAndLinearBounds

section BilinearTypeIAndTypeII

end BilinearTypeIAndTypeII

section VinogradovPrimeExpSum

end VinogradovPrimeExpSum

end AnalyticNumberTheory.ExponentialSums
