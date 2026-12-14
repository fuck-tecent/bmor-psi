import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryCoverClasses
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryFourierCount
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryIsolation

namespace Goldbach.IsolatedLoggap

open Finset Filter MinorArc
open scoped ArithmeticFunction

noncomputable def ternaryTaskWeight (N m : ℕ) : ℝ := Real.sqrt ((m : ℝ) / N) * Λ m

def ternaryTaskWindow (N : ℕ) : Finset ℕ := Icc 1 (2 * N)

noncomputable def ternaryTaskCount {M : ℕ} (N : ℕ) (b₁ b₂ b₃ : ZMod M) : ℝ :=
  ∑ t ∈ restrictedTernaryTuples N (ternaryTaskWindow N) (ternaryTaskWindow N)
      (ternaryTaskWindow N) b₁ b₂ b₃,
    ternaryTaskWeight N t.1 * ternaryTaskWeight N t.2.1 * ternaryTaskWeight N t.2.2

theorem ternaryTask_full_integral_re {M : ℕ} (N : ℕ) (b₁ b₂ b₃ : ZMod M) (s : ℝ) :
    (∫ α in s..s+1, restrictedSum b₁ (ternaryTaskWindow N) (fun m => (ternaryTaskWeight N m : ℂ)) α *
        restrictedSum b₂ (ternaryTaskWindow N) (fun m => (ternaryTaskWeight N m : ℂ)) α *
        restrictedSum b₃ (ternaryTaskWindow N) (fun m => (ternaryTaskWeight N m : ℂ)) α *
        phase (-(N : ℝ) * α)).re = ternaryTaskCount N b₁ b₂ b₃ :=
  restricted_ternary_full_integral_re N _ _ _ b₁ b₂ b₃ _ _ _ s



def UniformTernaryTaskCountLower (κ c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Odd N → ∀ M : ℕ, 0 < M → 2 ∣ M → (M : ℝ) ≤ (N : ℝ)^κ →
    ∀ b₁ b₂ b₃ : ZMod M, IsUnit b₁ → IsUnit b₂ → IsUnit b₃ →
      b₁ + b₂ + b₃ = (N : ZMod M) → c * (N : ℝ)^(2-2*κ : ℝ) ≤ ternaryTaskCount N b₁ b₂ b₃

private theorem ternaryTaskWeight_bound {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    0 ≤ ternaryTaskWeight N m ∧ ternaryTaskWeight N m ≤ Λ m := by
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt : Real.sqrt ((m : ℝ) / N) ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one hpos).mpr (by exact_mod_cast hm))
  refine ⟨by unfold ternaryTaskWeight; positivity, ?_⟩
  exact (mul_le_mul_of_nonneg_right hsqrt ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)

private theorem cover_of_residue {M r m : ℕ} {a : ℤ} {B : ℝ}
    (hm : (m : ZMod M) = (a : ZMod M))
    (hcover : ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ r → j ≠ 0 →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ B ∧ p ∣ M ∧ (p : ℤ) ∣ a+j) :
    HasPuncturedCover B r m := by
  have hdiff : (M : ℤ) ∣ (m : ℤ) - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a (m : ℤ) M).mp
    (by simpa only [Int.cast_natCast] using hm.symm)
  intro j hj₁ hj₂ hj₀
  obtain ⟨p, hp, hpB, hpM, hpj⟩ := hcover j hj₁ hj₂ hj₀
  refine ⟨p, hp, hpB, ?_⟩
  rw [show (m : ℤ) + j = (a + j) + ((m : ℤ) - a) by ring]
  exact dvd_add hpj ((Int.natCast_dvd_natCast.mpr hpM).trans hdiff)

private theorem eventually_isolated_ternary_of_uniformTaskCountLower {κ c : ℝ}
    (hκ₁ : κ < 1/4) (hc : 0 < c) (hcount : UniformTernaryTaskCountLower κ c)
    (K : ℝ) (hK : 0 < K) (hclasses : HasTernaryCoverClasses K κ) :
    ∀ᶠ N : ℕ in atTop, Odd N →
      ∃ p₁ p₂ p₃ : ℕ, N = p₁ + p₂ + p₃ ∧ p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        LogIsolated K p₁ ∧ LogIsolated K p₂ ∧ LogIsolated K p₃ := by
  filter_upwards [hcount, hclasses,
    eventually_ternaryRejectedBound_lt hκ₁ hc, eventually_ge_atTop (1 : ℕ)] with N hcount hcover hbudget hN
  intro hodd
  obtain ⟨M, a, b, r, B, hM, hMe, hMκ, ha, hb, hsum, hr, hsize, hoff⟩ := hcover hodd
  let H := ⌊Real.sqrt (N : ℝ)⌋₊
  let A := ternaryTaskWindow N
  let T := restrictedTernaryTuples N A A A (a : ZMod M) (a : ZMod M) (b : ZMod M)
  have hau : IsUnit (a : ZMod M) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
    (Int.isCoprime_iff_gcd_eq_one.mpr ha).symm
  have hbu : IsUnit (b : ZMod M) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
    (Int.isCoprime_iff_gcd_eq_one.mpr hb).symm
  have habN : (a : ZMod M) + (a : ZMod M) + (b : ZMod M) = (N : ZMod M) := by
    simpa only [Int.cast_add, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ZMod M)) (show a + a + b = (N : ℤ) by omega)
  have htotal (t) (ht : t ∈ T) : t.1 + t.2.1 + t.2.2 = N :=
    (mem_restrictedTernaryTuples.mp ht).2.2.2.2.2.2
  have htcover (t) (ht : t ∈ T) :
      HasPuncturedCover B r t.1 ∧ HasPuncturedCover B r t.2.1 ∧ HasPuncturedCover B r t.2.2 := by
    obtain ⟨_, ht₁, _, ht₂, _, ht₃, _⟩ := mem_restrictedTernaryTuples.mp ht
    exact ⟨cover_of_residue ht₁ (fun j h₁ h₂ h₀ => (hoff j h₁ h₂ h₀).1),
      cover_of_residue ht₂ (fun j h₁ h₂ h₀ => (hoff j h₁ h₂ h₀).1),
      cover_of_residue ht₃ (fun j h₁ h₂ h₀ => (hoff j h₁ h₂ h₀).2)⟩
  have hcut : (H : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hlower := hcount hodd M hM hMe hMκ (a : ZMod M) (a : ZMod M) (b : ZMod M) hau hau hbu habN
  have hweight (m : ℕ) (hm : m ≤ N) := ternaryTaskWeight_bound hN hm
  exact ternary_isolation_of_weighted_count hK.le hN hsize hr htotal htcover hweight hweight hweight
    ((hbudget H hcut).trans_le hlower)



theorem isolated_loggap_ternary_of_uniformTaskCountLower {κ c : ℝ}
    (hκ₁ : κ < 1/4) (hc : 0 < c) (hcount : UniformTernaryTaskCountLower κ c)
    (hcover : ∀ K : ℝ, 0 < K → HasTernaryCoverClasses K κ) :
    ∀ K : ℝ, 0 < K →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
            2 * n + 1 = p₁ + p₂ + p₃ ∧
            (∀ q : ℕ, q.Prime → q ≠ p₁ → K * Real.log (p₁ : ℝ) < |(q : ℝ) - (p₁ : ℝ)|) ∧
            (∀ q : ℕ, q.Prime → q ≠ p₂ → K * Real.log (p₂ : ℝ) < |(q : ℝ) - (p₂ : ℝ)|) ∧
            (∀ q : ℕ, q.Prime → q ≠ p₃ → K * Real.log (p₃ : ℝ) < |(q : ℝ) - (p₃ : ℝ)|) := by
  intro K hK
  obtain ⟨N₀, hN₀, hrep⟩ := isolated_loggap_ternary_of_eventually
    (fun K hK => eventually_isolated_ternary_of_uniformTaskCountLower hκ₁ hc hcount K hK (hcover K hK)) K hK
  refine ⟨N₀, hN₀, ?_⟩
  intro n hn
  obtain ⟨p₁, p₂, p₃, hsum, hp₁, hp₂, hp₃, hi₁, hi₂, hi₃⟩ := hrep n hn
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum, hi₁, hi₂, hi₃⟩

end Goldbach.IsolatedLoggap
