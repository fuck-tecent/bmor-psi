import Mathlib
import Conjectures.TwinPrimes.PrimeSquareMinusTwoUpperSieve

theorem Conjectures.TwinPrimes.RedWeakChenSquareWitnessUpperSieve : (by
  classical
  exact
    ((7 : ℕ).Prime ∧ (3 : ℕ).Prime ∧ (7 : ℕ)+2 = 3^2 ∧
      ∀ s t : ℕ, 0 < s → s < t → (3 : ℕ)^s < 3^t) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let A := (Finset.range (X+1)).filter (fun p => p.Prime ∧ X < 2*(p+2) ∧
        p+2 ≤ X ∧ ∃ r : ℕ, r.Prime ∧ p+2=r^2)
      (A.card : ℝ) ≤ C*Real.sqrt (X : ℝ)/(Real.log (X : ℝ))^2)) := by
  classical
  constructor
  · exact ⟨by decide, by decide, by decide, fun _ _ _ h => Nat.pow_lt_pow_right (by decide) h⟩
  obtain ⟨C, hC, sieve⟩ := Conjectures.TwinPrimes.PrimeSquareMinusTwoUpperSieve
  refine ⟨16*C, by positivity, 256, by decide, ?_⟩
  intro X hX
  let U := X.sqrt / 2 + 1
  have hs := Nat.sqrt_le' X
  have ht := Nat.lt_succ_sqrt' X
  have hs16 : 16 ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
  have hu : 3 ≤ U := by dsimp [U]; omega
  have hlow : 2*U ≤ X.sqrt + 2 := by dsimp [U]; omega
  have hhigh : X.sqrt + 1 ≤ 2*U := by dsimp [U]; omega
  let R := (Finset.Ioc U (2*U)).filter fun r : ℕ => r.Prime ∧ (r^2-2).Prime
  have hin : ((Finset.range (X+1)).filter (fun p : ℕ => p.Prime ∧ X < 2*(p+2) ∧
      p+2 ≤ X ∧ ∃ r : ℕ, r.Prime ∧ p+2=r^2)) ⊆ R.image (fun r => r^2-2) := by
    intro p hp
    obtain ⟨_, hp', h1, h2, r, hr, he⟩ := Finset.mem_filter.mp hp
    have he' : r^2-2 = p := by omega
    refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hr, he' ▸ hp'⟩, he'⟩
    · by_contra! h
      have h3 : 2*r ≤ X.sqrt+2 := by omega
      have h4 := Nat.pow_le_pow_left h3 2
      nlinarith [Nat.mul_self_le_mul_self (show 16 ≤ X.sqrt by omega),
        Nat.zero_le ((X.sqrt-4)^2), Nat.mul_le_mul_right X.sqrt hs16]
    · have : r ≤ X.sqrt := Nat.le_sqrt.mpr (by nlinarith)
      omega
  have hcard := (Finset.card_le_card hin).trans Finset.card_image_le
  have hUreal : (U : ℝ) ≤ Real.sqrt X := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (by nlinarith [Nat.pow_le_pow_left (show U ≤ X.sqrt by omega) 2] : U^2 ≤ X)
  have hXpow : X ≤ U^4 := by
    have h₁ := Nat.pow_le_pow_left hhigh 2
    have h₂ : 2*U ≤ U^2 := by nlinarith
    nlinarith [Nat.pow_le_pow_left h₂ 2]
  have hlog : Real.log X ≤ 4*Real.log U := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < X) (show (X:ℝ) ≤ (U:ℝ)^4 by exact_mod_cast hXpow)
    simpa [Real.log_pow] using hh
  have lx : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have lu : 0 < Real.log U := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  calc
    _ ≤ (R.card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := sieve U hu
    _ ≤ _ := by
      apply (div_le_div_iff₀ (sq_pos_of_pos lu) (sq_pos_of_pos lx)).mpr
      have hh : (Real.log X)^2 ≤ (4*Real.log U)^2 := by gcongr
      calc
        _ ≤ C * (Real.sqrt X) * (4*Real.log U)^2 := by gcongr
        _ = _ := by ring
