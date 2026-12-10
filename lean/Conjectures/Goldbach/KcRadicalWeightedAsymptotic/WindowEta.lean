import Mathlib
import Main
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.DefsAndAFacts
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.ZeroFreeHalf
import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangular
import Conjectures.Goldbach.KcTargetThm12Existence.C7MinContrAt
import Conjectures.Goldbach.KcTargetThm12Existence.V26Major
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorBad
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorTransfer
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorFiber
import Conjectures.Goldbach.KcTargetThm12Existence.VLowerOfRh
import Conjectures.Goldbach.KcTargetThm12Existence.PerronRefined
import Conjectures.Goldbach.KcTargetThm12Existence.DivisorWeightBound
import Conjectures.Goldbach.KcTargetThm12Existence.Cor28Elementary
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2
import Conjectures.Goldbach.KcTargetLem25SmallCharacters

namespace KcRadWAsym

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

def CharacterEstimate23 : Prop :=
  ∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (A₀ A₁ θ₂ : ℝ), 0 < A₀ → 0 < A₁ → 0 < θ₂ → θ₂ < 1 / 2 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      let L := Real.log (N : ℝ);
      ∀ lam : ℝ, (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) * Real.log L ≤ lam → lam ≤ L ^ θ₂ →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
          ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P : ℝ, Real.exp lam / 2 ≤ P → P ≤ Real.exp (2 * lam) →
              ∀ u v : ℕ, u ≤ v → P ≤ (u : ℝ) → (v : ℝ) < 2 * P →
                ‖∑ p ∈ (Finset.Icc u v).filter (fun p : ℕ => Nat.Prime p),
                  (χ (p : ZMod (N * κ))) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤ P * L ^ (-A₁)

def CharacterEstimate25 : Prop := (∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (δ C₀ A₀ A₁ ζ : ℝ), 0 < δ → 0 < C₀ → 0 < A₀ → 0 < A₁ → 0 < ζ → ζ < 1 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      let L := Real.log (N : ℝ);
      let z := Real.exp (L ^ ζ);
      ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
        ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
          ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ C₀ → 0 ≤ σ → σ ≤ 1 →
            ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L ^ A₀ → ∀ [NeZero q] (ξ : DirichletCharacter ℂ q),
              ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
                ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                    ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                  ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                    ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁))

/-- Windowed rough bilinear bound valid for every fixed `0 < η ≤ 1 / 2`. -/
def FixedKRoughWindowBoundEta (θ₂ ζ _C E Alam ν : ℝ) (k : ℕ) : Prop :=
  ∃ B₀ : ℝ, 2 ≤ B₀ ∧
    ∀ δ η W σ τ : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 → 0 < W → 0 < τ →
    0 ≤ E / 2 + σ / 2 - ν - τ →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L := Real.log (N : ℝ)
    let z := Real.exp (L ^ ζ)
    ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ →
      (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
      lam k ≤ Alam * L ^ ν →
    let G := KcThm26.MinRed.fixedKDivisorWeight N k lam
    ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) → M₁ * M₂ ≤ N →
    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
    ∀ u v : ℕ, η * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η) * (N : ℝ) →
    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
      (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ (n = 1 ∨ z < (n.minFac : ℝ))) →
    ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → KcThm26.MinRed.CoeffMeanSquare N c W σ →
      ‖∑ m ∈ Ioc a b,
          (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0) *
          ∑ n ∈ (Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
            β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-(E / 2 + σ / 2 - ν - τ))

private theorem eventually_log_poly_le_rpow_eta (a b γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, a + b * Real.log x ≤ x ^ γ := by
  have hlog := (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => 1 / x ^ γ) atTop (𝓝 0) := by
    simpa only [one_div, Real.rpow_neg] using
      ((tendsto_rpow_neg_atTop hγ).congr' ((eventually_ge_atTop (0 : ℝ)).mono
        (fun x hx => Real.rpow_neg hx γ)))
  have hsum : Tendsto (fun x : ℝ => (a + b * Real.log x) / x ^ γ) atTop (𝓝 0) := by
    simpa only [add_div, div_eq_mul_inv, add_mul, mul_assoc, mul_zero, add_zero, one_mul] using
      (hinv.const_mul a).add (hlog.const_mul b)
  filter_upwards [hsum.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  exact (div_le_one (Real.rpow_pos_of_pos hx0 γ)).mp hx

/-- Perron truncation budget generalized from `η = 1 / 4` to any fixed `0 < η ≤ 1 / 2`. -/
theorem eventually_perron_budget_eta {η A γ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N : ℝ)
      let Δ := Nat.ceil ((N : ℝ) / L ^ P)
      let T := L ^ (2 * P)
      1 ≤ N ∧ 1 ≤ Δ ∧ 1 ≤ T ∧ T ≤ (N : ℝ) ∧ ∀ (u v M R : ℕ),
        η * (N : ℝ) ≤ (u : ℝ) → u ≤ v → v ≤ N → M * R ≤ N →
        let K₀ := Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2
        K₀ ≤ L ^ γ ∧
          (K₀ + 1) * (4 * (Δ : ℝ) + 2 * (min M R : ℕ)) +
              (N : ℝ) * (16 * (N : ℝ) / (T * (Δ : ℝ))) ≤ 36 * (N : ℝ) * L ^ (-A) := by
  let P := A + γ + 1
  have hP : 0 < P := by dsimp [P]; linarith
  refine ⟨P, hP, ?_⟩
  have hlogTrend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow := hlogTrend.eventually (eventually_ge_atTop (1 : ℝ))
  have hlogs := hlogTrend.eventually (eventually_log_poly_le_rpow_eta (Real.log (4 / η) + 2) (4 * P) γ hγ)
  have hlo := (isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hNcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpowN := hNcast.eventually hlo
  have hNeta : ∀ᶠ N : ℕ in atTop, max 4 (2 / η) ≤ (N : ℝ) :=
    hNcast.eventually (eventually_ge_atTop (max 4 (2 / η)))
  filter_upwards [hNeta, hlow, hlogs, hpowN] with N hN hL hlogs hpowN
  let L := Real.log (N : ℝ)
  let X := (N : ℝ) / L ^ P
  let Δ := Nat.ceil X
  let T := L ^ (2 * P)
  change 1 ≤ N ∧ 1 ≤ Δ ∧ 1 ≤ T ∧ T ≤ (N : ℝ) ∧ _
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN2η : 2 / η ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hNnat : 4 ≤ N := by exact_mod_cast hN4
  have hL0 : 0 < L := by change 1 ≤ L at hL; linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hLP : 0 < L ^ P := Real.rpow_pos_of_pos hL0 _
  have hLγ : (1 : ℝ) ≤ L ^ γ := Real.one_le_rpow hL hγ.le
  have hT : 1 ≤ T := Real.one_le_rpow hL (by positivity)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hsqrt : L ^ P ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    change ‖L ^ P‖ ≤ 1 * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hpowN
    simpa only [one_mul, Real.norm_of_nonneg hLP.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le (1 / 2 : ℝ))] using hpowN
  have hTdef : T = L ^ P * L ^ P := by
    rw [← Real.rpow_add hL0]; simp only [T, two_mul]
  have hTN : T ≤ (N : ℝ) := by
    rw [hTdef]
    exact (mul_le_mul hsqrt hsqrt hLP.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN0.le)
  have hsqrtX : Real.sqrt (N : ℝ) ≤ X := by
    apply (le_div_iff₀ hLP).2
    calc Real.sqrt (N : ℝ) * L ^ P ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt hN0.le
  have hX1 : (1 : ℝ) ≤ X := (Real.one_le_sqrt.mpr (by linarith)).trans hsqrtX
  have hXΔ : X ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ1 : 1 ≤ Δ := by exact_mod_cast hX1.trans hXΔ
  have hΔ2 : (Δ : ℝ) ≤ 2 * X := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hX1)
    dsimp [Δ]; linarith
  refine ⟨by omega, hΔ1, hT, hTN, fun u v M R hu huv hv hMR => ?_⟩
  let α := (u : ℝ) - 1 / 2
  let β := ((v + 1 : ℕ) : ℝ) - 1 / 2
  let K₀ := Real.log (β / α) + 2 * Real.log T + 2
  change K₀ ≤ L ^ γ ∧ _
  have hηN1 : (2 : ℝ) ≤ η * (N : ℝ) := by
    have := (div_le_iff₀ hη).mp hN2η; linarith
  have hαl : η * (N : ℝ) / 2 ≤ α := by dsimp [α]; linarith
  have hα : 0 < α := (by positivity : 0 < η * (N : ℝ) / 2).trans_le hαl
  have hαβ : α ≤ β := by
    have h : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    dsimp [α, β]; push_cast; linarith
  have hβu : β ≤ 2 * (N : ℝ) := by
    have h : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv
    dsimp [β]; push_cast; linarith
  have hratio : β / α ≤ 4 / η := by
    apply (div_le_iff₀ hα).2
    have h1 : (4 / η) * (η * (N : ℝ) / 2) = 2 * (N : ℝ) := by field_simp; ring
    have h2 : (4 / η) * (η * (N : ℝ) / 2) ≤ (4 / η) * α :=
      mul_le_mul_of_nonneg_left hαl (by positivity)
    linarith
  have hK : K₀ ≤ L ^ γ := by
    have hψ := Real.log_le_log (div_pos (hα.trans_le hαβ) hα) hratio
    dsimp [K₀]
    rw [show Real.log T = (2 * P) * Real.log L from Real.log_rpow hL0 (2 * P)]
    change Real.log (4 / η) + 2 + 4 * P * Real.log L ≤ L ^ γ at hlogs
    linarith
  have hmin : ((min M R : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hprod : min M R * min M R ≤ N :=
      (Nat.mul_le_mul (min_le_left M R) (min_le_right M R)).trans hMR
    have hreal : ((min M R : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by rw [pow_two]; exact_mod_cast hprod
    exact (Real.le_sqrt (Nat.cast_nonneg _) hN0.le).mpr hreal
  have hnear : (K₀ + 1) * (4 * (Δ : ℝ) + 2 * (min M R : ℕ)) ≤ 20 * (N : ℝ) * L ^ (-A) := by
    have hspan : 4 * (Δ : ℝ) + 2 * (min M R : ℕ) ≤ 10 * X := by
      linarith only [hΔ2, hmin.trans hsqrtX]
    have hfac : K₀ + 1 ≤ 2 * L ^ γ := by linarith
    have hidentity : L ^ γ / L ^ P = L ^ (γ - P) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; rfl
    calc _ ≤ (2 * L ^ γ) * (10 * X) := mul_le_mul hfac hspan (by positivity) (by positivity)
      _ = 20 * (N : ℝ) * L ^ (γ - P) := by
        rw [← hidentity]; simp only [X, div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [P]; linarith)) (by positivity)
  have hTΔ : (N : ℝ) * L ^ P ≤ T * (Δ : ℝ) := by
    calc (N : ℝ) * L ^ P = T * X := by rw [hTdef]; dsimp [X]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hXΔ hT0.le
  have hfar : (N : ℝ) * (16 * (N : ℝ) / (T * (Δ : ℝ))) ≤ 16 * (N : ℝ) * L ^ (-A) := by
    calc _ ≤ (N : ℝ) * (16 * (N : ℝ) / ((N : ℝ) * L ^ P)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hTΔ) hN0.le
      _ = 16 * (N : ℝ) * L ^ (-P) := by rw [Real.rpow_neg hL0.le]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [P]; linarith)) (by positivity)
  exact ⟨hK, by linarith only [hnear, hfar]⟩

private theorem twisted_rough_block_eta (N M₂ a' b' c' d' : ℕ) (z L C B t : ℝ) (A₀ A₁ : ℝ)
    (β : ℕ → ℂ) (G : (ℕ → ℂ) → ℕ → ℂ) (c : ℕ → ℂ)
    (hLC : 1 ≤ L ^ C) (hβ : ∀ n, ‖β n‖ ≤ L ^ C)
    (hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0)
    (hrough : ∀ n, β n ≠ 0 → n = 1 ∨ z < (n.minFac : ℝ))
    (hc1 : M₂ ≤ c') (hd1 : d' ≤ 2 * M₂)
    (hd : ∀ α : ℕ → ℂ, (α = fun m => if a' < m ∧ m ≤ b' then
        ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) →
        ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤ (a' : ℝ) * L ^ (-A₁))
    (hT26 : ∀ α β' : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β' n‖ ≤ L ^ C) →
        (∀ m, ¬ (a' < m ∧ m ≤ b' ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) →
        (∀ n, ¬ (c' < n ∧ n ≤ d' ∧ Nat.Coprime n N) → β' n = 0) →
        (∀ n ∈ Ioc c' d', β' n ≠ 0 → n = 1 ∨ z < (n.minFac : ℝ)) →
        (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤ (a' : ℝ) * L ^ (-A₁)) →
        ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d', α m * β' n * G c (N - m * n)‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d',
      ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n)) *
        ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B := by
  let α : ℕ → ℂ := fun m => if a' < m ∧ m ≤ b' then
      ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0
  let β' : ℕ → ℂ := fun n => if c' < n ∧ n ≤ d' then β n * (n : ℂ) ^ (Complex.I * (t : ℂ)) else 0
  have hLC0 : (0 : ℝ) ≤ L ^ C := zero_le_one.trans hLC
  have hαb : ∀ m, ‖α m‖ ≤ L ^ C := by
    intro m; dsimp only [α]
    by_cases hm : a' < m ∧ m ≤ b'
    · rw [if_pos hm, norm_mul, KcCor28.norm_cpow_It (by omega) t, mul_one]
      exact (KcCor28.norm_nu_cop_le _ _ m).trans hLC
    · rw [if_neg hm, norm_zero]; exact hLC0
  have hβb : ∀ n, ‖β' n‖ ≤ L ^ C := by
    intro n; dsimp only [β']
    by_cases hn : c' < n ∧ n ≤ d'
    · rw [if_pos hn, norm_mul, KcCor28.norm_cpow_It (by omega) t, mul_one]; exact hβ n
    · rw [if_neg hn, norm_zero]; exact hLC0
  have hαs : ∀ m, ¬ (a' < m ∧ m ≤ b' ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0 := by
    intro m hm; dsimp only [α]
    by_cases h1 : a' < m ∧ m ≤ b'
    · rw [if_pos h1]
      by_cases h2 : m = 1 ∨ z < (m.minFac : ℝ)
      · rw [if_pos h2, if_neg (fun h3 => hm ⟨h1.1, h1.2, h2, h3⟩), mul_zero, zero_mul]
      · rw [if_neg h2, zero_mul, zero_mul]
    · rw [if_neg h1]
  have hβs' : ∀ n, ¬ (c' < n ∧ n ≤ d' ∧ Nat.Coprime n N) → β' n = 0 := by
    intro n hn; dsimp only [β']
    by_cases h1 : c' < n ∧ n ≤ d'
    · rw [if_pos h1, hβs n (fun h => hn ⟨h1.1, h1.2, h.2.2⟩), zero_mul]
    · rw [if_neg h1]
  have hrough' : ∀ n ∈ Ioc c' d', β' n ≠ 0 → n = 1 ∨ z < (n.minFac : ℝ) := by
    intro n _ hn0
    apply hrough n
    intro h0; exact hn0 (by simp [β', h0])
  refine le_of_eq_of_le (congrArg norm ?_) (hT26 α β' hαb hβb hαs hβs' hrough' (hd α rfl))
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Ioc] at hm hn
  dsimp only [α, β']
  rw [if_pos hm, if_pos hn]; ring

private theorem subblock_geom_eta {N M₁ M₂ a' b' c' d' u v K h₁ h₂ : ℕ} {η δ : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hN3 : 3 ≤ N) (hM₁ : (N : ℝ) ^ δ ≤ M₁) (hM₂ : (N : ℝ) ^ δ ≤ M₂)
    (he3 : 16 / η ≤ (N : ℝ) ^ δ) (hK16 : 16 / η ≤ (K : ℝ)) (hh₁ : h₁ ≤ M₁ / K + 1)
    (hh₂ : h₂ ≤ M₂ / K + 1) (ha1 : M₁ ≤ a') (hb2 : b' ≤ a' + h₁)
    (hc1 : M₂ ≤ c') (hd2 : d' ≤ c' + h₂) (hu : η * (N : ℝ) ≤ (u : ℝ))
    (hv : (v : ℝ) ≤ (1 - η) * (N : ℝ))
    {m₀ n₀ : ℕ} (hm₀ : m₀ ∈ Ioc a' b') (hn₀ : n₀ ∈ Ioc c' d')
    (hu₀ : u ≤ m₀ * n₀) (hv₀ : m₀ * n₀ ≤ v) :
    1 ≤ M₁ ∧ 1 ≤ M₂ ∧ b' ≤ 2 * a' ∧ d' ≤ 2 * c' ∧
    (N : ℝ) ^ δ ≤ a' ∧ (N : ℝ) ^ δ ≤ c' ∧
    η ^ 2 / 2 * (N : ℝ) ≤ (a' : ℝ) * c' ∧ (a' : ℝ) * c' ≤ N ∧
    (a' : ℝ) ≤ N ∧ 1 ≤ u ∧ u ≤ v ∧ v ≤ N ∧
    (∀ m ∈ Ioc a' b', ∀ n ∈ Ioc c' d', (m : ℝ) * n ≤ (1 - η ^ 2 / 2) * N) := by
  rw [Finset.mem_Ioc] at hm₀ hn₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM₁r : 16 / η ≤ (M₁ : ℝ) := he3.trans hM₁
  have hM₂r : 16 / η ≤ (M₂ : ℝ) := he3.trans hM₂
  have e16 : η * (16 / η) = 16 := by field_simp
  have hηM₁ : 16 ≤ η * M₁ := by linarith only [mul_le_mul_of_nonneg_left hM₁r hη.le, e16]
  have hηM₂ : 16 ≤ η * M₂ := by linarith only [mul_le_mul_of_nonneg_left hM₂r hη.le, e16]
  have hM₁1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ M₁ := by nlinarith only [hηM₁, hη2, hη, (Nat.cast_nonneg M₁ : (0 : ℝ) ≤ M₁)]
    exact_mod_cast this
  have hM₂1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ M₂ := by nlinarith only [hηM₂, hη2, hη, (Nat.cast_nonneg M₂ : (0 : ℝ) ≤ M₂)]
    exact_mod_cast this
  have ha'r : (M₁ : ℝ) ≤ a' := by exact_mod_cast ha1
  have hc'r : (M₂ : ℝ) ≤ c' := by exact_mod_cast hc1
  have hKdiv : ∀ x : ℝ, 0 ≤ x → x / K ≤ η * x / 16 := fun x hx => by
    calc x / K ≤ x / (16 / η) := div_le_div_of_nonneg_left hx (by positivity) hK16
      _ = η * x / 16 := by field_simp
  have hh₁r : (h₁ : ℝ) ≤ η * a' / 8 := by
    have h1 : ((M₁ / K : ℕ) : ℝ) ≤ η * M₁ / 16 :=
      Nat.cast_div_le.trans (hKdiv _ (Nat.cast_nonneg _))
    have h2 : (h₁ : ℝ) ≤ ((M₁ / K : ℕ) : ℝ) + 1 := by exact_mod_cast hh₁
    nlinarith only [h1, h2, hηM₁, ha'r, hη]
  have hh₂r : (h₂ : ℝ) ≤ η * c' / 8 := by
    have h1 : ((M₂ / K : ℕ) : ℝ) ≤ η * M₂ / 16 :=
      Nat.cast_div_le.trans (hKdiv _ (Nat.cast_nonneg _))
    have h2 : (h₂ : ℝ) ≤ ((M₂ / K : ℕ) : ℝ) + 1 := by exact_mod_cast hh₂
    nlinarith only [h1, h2, hηM₂, hc'r, hη]
  have hb'r : (b' : ℝ) ≤ a' * (1 + η / 8) := by
    have : (b' : ℝ) ≤ a' + h₁ := by exact_mod_cast hb2
    linarith only [this, hh₁r]
  have hd'r : (d' : ℝ) ≤ c' * (1 + η / 8) := by
    have : (d' : ℝ) ≤ c' + h₂ := by exact_mod_cast hd2
    linarith only [this, hh₂r]
  have hb'2 : b' ≤ 2 * a' := by
    have : (b' : ℝ) ≤ 2 * (a' : ℝ) := by nlinarith only [hb'r, hη2, (Nat.cast_nonneg a' : (0 : ℝ) ≤ a')]
    exact_mod_cast this
  have hd'2 : d' ≤ 2 * c' := by
    have : (d' : ℝ) ≤ 2 * (c' : ℝ) := by nlinarith only [hd'r, hη2, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
    exact_mod_cast this
  have hac_lt : a' * c' < v := lt_of_lt_of_le (Nat.mul_lt_mul'' hm₀.1 hn₀.1) hv₀
  have hacv : (a' : ℝ) * c' ≤ (1 - η) * N := by
    have : ((a' * c' : ℕ) : ℝ) ≤ v := by exact_mod_cast hac_lt.le
    push_cast at this; linarith only [this, hv]
  have hacN : (a' : ℝ) * c' ≤ N := by linarith only [hacv, mul_nonneg hη.le hNpos.le]
  have hsq : (1 + η / 8) ^ 2 ≤ 2 := by nlinarith only [hη, hη2]
  have hm₀n₀ : (u : ℝ) ≤ (b' : ℝ) * d' := by
    have : (u : ℝ) ≤ ((m₀ * n₀ : ℕ) : ℝ) := by exact_mod_cast hu₀
    have h1 : (m₀ : ℝ) ≤ b' := by exact_mod_cast hm₀.2
    have h2 : (n₀ : ℝ) ≤ d' := by exact_mod_cast hn₀.2
    push_cast at this
    have h3 : (m₀ : ℝ) * n₀ ≤ b' * d' := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [this, h3]
  have hbd : (b' : ℝ) * d' ≤ a' * c' * (1 + η / 8) ^ 2 := by
    calc (b' : ℝ) * d' ≤ (a' * (1 + η / 8)) * (c' * (1 + η / 8)) :=
          mul_le_mul hb'r hd'r (by positivity) (by positivity)
      _ = a' * c' * (1 + η / 8) ^ 2 := by ring
  have hηac : η ^ 2 / 2 * N ≤ (a' : ℝ) * c' := by
    have h1 : η * N ≤ (a' : ℝ) * c' * (1 + η / 8) ^ 2 := hu.trans (hm₀n₀.trans hbd)
    have h2 : (a' : ℝ) * c' * (1 + η / 8) ^ 2 ≤ (a' : ℝ) * c' * 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h3 : η * N / 2 * η ≤ η * N / 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hη2]) (by positivity)
    have h4 : η ^ 2 / 2 * N = η * N / 2 * η := by ring
    linarith only [h1, h2, h3, h4]
  have hmnall : ∀ m ∈ Ioc a' b', ∀ n ∈ Ioc c' d', (m : ℝ) * n ≤ (1 - η ^ 2 / 2) * N := by
    intro m hm n hn
    rw [Finset.mem_Ioc] at hm hn
    have h1 : (m : ℝ) ≤ b' := by exact_mod_cast hm.2
    have h2 : (n : ℝ) ≤ d' := by exact_mod_cast hn.2
    have h3 : (m : ℝ) * n ≤ b' * d' := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (1 - η) * (1 + η / 8) ^ 2 ≤ 1 - η ^ 2 / 2 := by nlinarith only [hη, hη2]
    have h5 : (a' : ℝ) * c' * (1 + η / 8) ^ 2 ≤ (1 - η) * N * (1 + η / 8) ^ 2 :=
      mul_le_mul_of_nonneg_right hacv (by positivity)
    have h6 : (1 - η) * N * (1 + η / 8) ^ 2 ≤ (1 - η ^ 2 / 2) * N := by nlinarith only [h4, hNpos]
    linarith only [h3, hbd, h5, h6]
  have ha'N : (a' : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ c' := (by exact_mod_cast hM₂1 : (1 : ℝ) ≤ M₂).trans hc'r
    nlinarith only [h1, hacN, (Nat.cast_nonneg a' : (0 : ℝ) ≤ a')]
  have hu1 : 1 ≤ u := by
    have : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
    exact_mod_cast this
  have hvn : v ≤ N := by
    have : (v : ℝ) ≤ N := by linarith only [hv, mul_nonneg hη.le hNpos.le]
    exact_mod_cast this
  exact ⟨hM₁1, hM₂1, hb'2, hd'2, hM₁.trans ha'r, hM₂.trans hc'r, hηac, hacN, ha'N,
    hu1, hu₀.trans hv₀, hvn, hmnall⟩

private theorem perron_rpow_combine {L τ E σ ν C₀ N : ℝ} {k : ℕ}
    (hL0 : 0 < L) (hC₀ : 0 ≤ C₀) (hN : 0 ≤ N) {K₀ BB WB Err : ℝ}
    (hBBdef : BB = C₀ * N * L ^ (-(E / 2 + σ / 2 - ν)))
    (hWBdef : WB = (4 : ℝ) ^ k * L ^ k)
    (hKb : K₀ ≤ L ^ τ)
    (hErr : Err ≤ 36 * N * L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ)))) :
    K₀ * BB + WB * Err ≤ (C₀ + 36 * (4 : ℝ) ^ k) * N * L ^ (-(E / 2 + σ / 2 - ν - τ)) := by
  have hBB : 0 ≤ BB := by rw [hBBdef]; positivity
  have hWB : 0 ≤ WB := by rw [hWBdef]; positivity
  calc K₀ * BB + WB * Err
      ≤ L ^ τ * BB + WB * (36 * N * L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ)))) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hKb hBB) (mul_le_mul_of_nonneg_left hErr hWB)
    _ = (C₀ + 36 * (4 : ℝ) ^ k) * N * L ^ (-(E / 2 + σ / 2 - ν - τ)) := by
      rw [hBBdef, hWBdef, ← Real.rpow_natCast (x := L) k]
      have hp₁ : L ^ τ * L ^ (-(E / 2 + σ / 2 - ν)) = L ^ (-(E / 2 + σ / 2 - ν - τ)) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      have hp₂ : L ^ (k : ℝ) * L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ))) =
          L ^ (-(E / 2 + σ / 2 - ν - τ)) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      calc _ = C₀ * N * (L ^ τ * L ^ (-(E / 2 + σ / 2 - ν))) +
            (36 * (4 : ℝ) ^ k) * N * (L ^ (k : ℝ) * L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ)))) := by ring
        _ = _ := by rw [hp₁, hp₂]; ring

private theorem cut_grid_sum_eta {a b M₁ M₂ K h₁ h₂ : ℕ} {Bnd : ℝ} (hBnd : 0 ≤ Bnd)
    (hKpos : 0 < K) (haM : M₁ ≤ a) (hbM : b ≤ 2 * M₁)
    (hh₁ : h₁ = (b - a) / K + 1) (hh₂ : h₂ = M₂ / K + 1) (g : ℕ → ℕ → ℂ)
    (hblock : ∀ a' b' c' d' : ℕ, M₁ ≤ a' → b' ≤ 2 * M₁ → b' ≤ a' + h₁ → M₂ ≤ c' → d' ≤ 2 * M₂ →
      d' ≤ c' + h₂ → ‖∑ m ∈ Ioc a' b', ∑ n ∈ Ioc c' d', g m n‖ ≤ Bnd) :
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc M₂ (2 * M₂), g m n‖ ≤ (K : ℝ) ^ 2 * Bnd := by
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  have hcut1 : b ≤ a + K * h₁ := by have := Nat.lt_mul_div_succ (b - a) hKpos; rw [hh₁]; omega
  have hcut2 : 2 * M₂ ≤ M₂ + K * h₂ := by have := Nat.lt_mul_div_succ M₂ hKpos; rw [hh₂]; omega
  rw [KcCor28.sum_Ioc_cut _ a b h₁ K hab hcut1]
  have hinner : ∀ m, ∑ n ∈ Ioc M₂ (2 * M₂), g m n = ∑ j ∈ range K,
      ∑ n ∈ Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun m => KcCor28.sum_Ioc_cut (g m) M₂ (2 * M₂) h₂ K (by omega) hcut2
  simp_rw [hinner]
  have hswap : ∀ i ∈ range K, ∑ m ∈ Ioc (min b (a + i * h₁)) (min b (a + (i + 1) * h₁)),
      ∑ j ∈ range K, ∑ n ∈ Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n =
      ∑ j ∈ range K, ∑ m ∈ Ioc (min b (a + i * h₁)) (min b (a + (i + 1) * h₁)),
      ∑ n ∈ Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hpiece : ∀ (lo hi h i : ℕ), lo ≤ hi → lo ≤ min hi (lo + i * h) ∧
      min hi (lo + (i + 1) * h) ≤ hi ∧ min hi (lo + (i + 1) * h) ≤ min hi (lo + i * h) + h := by
    intro lo hi h i hlh
    refine ⟨le_min hlh (Nat.le_add_right _ _), min_le_left _ _, ?_⟩
    rcases le_total hi (lo + i * h) with h1 | h1
    · rw [min_eq_left h1]; omega
    · rw [min_eq_right h1]
      have : min hi (lo + (i + 1) * h) ≤ lo + (i + 1) * h := min_le_right _ _
      have e : lo + (i + 1) * h = lo + i * h + h := by ring
      omega
  calc _ ≤ ∑ _i ∈ range K, ∑ _j ∈ range K, Bnd := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        obtain ⟨p1, p2, p3⟩ := hpiece a b h₁ i hab
        obtain ⟨q1, q2, q3⟩ := hpiece M₂ (2 * M₂) h₂ j (by omega)
        exact hblock _ _ _ _ (haM.trans p1) (p2.trans hbM) p3 q1 q2 q3
    _ = (K : ℝ) ^ 2 * Bnd := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Generalization of `KcThm26.MinRed.window_of_rectangular` to any `0 < η ≤ 1 / 2`. -/
theorem window_of_rectangular_eta {θ₂ ζ C E A₀ Alam ν : ℝ} {k : ℕ}
    (hZ : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (hθ0 : 0 < θ₂) (hθ : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ : ζ < 1)
    (hC : 0 < C) (hk1 : 1 ≤ k) (hA₀ : 0 < A₀)
    (hInput23 : CharacterEstimate23)
    (hInput25 : CharacterEstimate25)
    (h : KcThm26.MinRed.FixedKRectangularBound θ₂ ζ C E A₀ Alam ν k)
    (hVL : KcThm26.VLowerStmt) :
    FixedKRoughWindowBoundEta θ₂ ζ C E Alam ν k := by
  obtain ⟨β₀, hβ₀, hZ'⟩ := hZ
  obtain ⟨A₁, B₀, hA₁, hB₀, _, hB⟩ := h
  let Bout := max B₀ ((A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)))
  refine ⟨Bout, hB₀.trans (le_max_left _ _), ?_⟩
  intro δ η W σ τ hδ hδ2 hη hη2 hW hτ hA
  let A := E / 2 + σ / 2 - ν - τ
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hB B₀ le_rfl δ (η ^ 2 / 2) W σ hδ hδ2
    (by positivity) (by nlinarith) hW
  obtain ⟨N₂, h23⟩ := hInput23 β₀ hβ₀ hZ' A₀ A₁ θ₂ hA₀ hA₁ hθ0 hθ
  obtain ⟨N₃, h25⟩ := hInput25 β₀ hβ₀ hZ' δ (2 * k + 5) A₀ A₁ ζ
    hδ (by positivity) hA₀ hA₁ (by linarith) hζ
  obtain ⟨NV, hVlo⟩ := hVL ⟨β₀, hβ₀, hZ'⟩ θ₂ hθ0 hθ
  obtain ⟨PerrExp, _, hPer⟩ := eventually_perron_budget_eta hη hη2 (A := (k : ℝ) + A)
    (by change 0 ≤ A at hA; positivity) hτ
  obtain ⟨NP, hNP⟩ := Filter.eventually_atTop.mp hPer
  have hTrend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hTrend' : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp (show ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧ 1 ≤ Real.log (N : ℝ) ∧ 16 / η ≤ (N : ℝ) ^ δ by
    filter_upwards [eventually_ge_atTop 3, hTrend.eventually_ge_atTop (1 : ℝ),
      hTrend'.eventually_ge_atTop (16 / η)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩)
  let K : ℕ := Nat.ceil (16 / η)
  have hK16 : 16 / η ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : 0 < K := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 16 / η) hK16)
  let CB : ℝ := C₀ + 36 * (4 : ℝ) ^ k
  refine ⟨(K : ℝ) ^ 2 * CB, by unfold CB; positivity,
    max (max NV NP) (max (max N₁ N₂) (max N₃ N₄)), ?_⟩
  intro N hN' L z lam hlam1 hlamk hlam7 hlamSmall G M₁ M₂ hM₁ hM₂ hBox a b haM hbM u v hu hv β hβ hβrough c hc hcSq
  have hN := (le_max_right _ _).trans hN'
  have hNV := (le_max_left NV NP).trans ((le_max_left _ _).trans hN')
  have hNP' := (le_max_right NV NP).trans ((le_max_left _ _).trans hN')
  obtain ⟨e1, e2, e3⟩ := hN₄ N ((le_max_right N₃ N₄).trans ((le_max_right _ _).trans hN))
  have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0 := by
    intro n hn; by_contra hne
    obtain ⟨hn1, hn2, hcop, _⟩ := hβrough n hne
    exact hn ⟨hn1, hn2, hcop⟩
  let F : ℕ → ℕ → ℂ := fun m n =>
    ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n))
  let g : ℕ → ℕ → ℂ := fun m n => if u ≤ m * n ∧ m * n ≤ v then F m n else 0
  have hS1 : (∑ m ∈ Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N then (1 : ℂ) else 0) *
      ∑ n ∈ (Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
        β n * G c (N - m * n)) = ∑ m ∈ Ioc a b, ∑ n ∈ Ioc M₂ (2 * M₂), g m n := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcop : Nat.Coprime n N
    · by_cases hin : u ≤ m * n ∧ m * n ≤ v
      · rw [if_pos ⟨hcop, hin⟩]; simp only [g, F, if_pos hin]
      · rw [if_neg (fun h => hin h.2)]; simp only [g, if_neg hin]
    · rw [if_neg (fun h => hcop h.1)]
      simp only [g, F, hβs n (fun h => hcop h.2.2), zero_mul, mul_zero, ite_self]
  have hL0 : 0 < L := lt_of_lt_of_le one_pos e2
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg e2
  have hlam1pos : 0 ≤ lam 1 :=
    (mul_nonneg (by positivity) hlogL).trans hlam1
  have hmono := KcCor28.lam_nonneg_mono lam k hlam1pos hlam7
  have hPhyp : KcThm26.HypP N A₀ A₁ (lam 1) := by
    intro κ hκ hκ' _ χ hχ t ht P₀ hP1 hP2 u' v' hu' hv'
    have hP0 : 0 ≤ P₀ := le_trans (by positivity) hP1
    rcases lt_or_ge v' u' with hvu | huv
    · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]; positivity
    have hlamA : (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) * Real.log L ≤ lam 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL).trans hlam1
    have h23' := h23 N ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)) e1 (lam 1) hlamA
      ((hmono k hk1 le_rfl).2.1.trans hlamk) κ hκ hκ' χ hχ t ht P₀ hP1 hP2 u' v' huv hu' hv'
    refine le_of_eq_of_le ?_ h23'
    congr 1; refine Finset.sum_congr rfl fun p hp => ?_
    rw [KcCor28.cpow_It_exp p (Finset.mem_filter.mp hp).2.pos t]
  have hVi := hVlo N hNV k lam ⟨(mul_le_mul_of_nonneg_right (hB₀.trans (le_max_left _ _)) hlogL).trans hlam1,
    hlamk, hlam7⟩
  have hV : ((1 : ℝ) / 2) ^ k ≤ KcThm26.Vmass N k lam := by
    have h : ∏ _i : Fin k, ((1 : ℝ) / 2) ≤ KcThm26.Vmass N k lam :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hVi i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  let h₁ : ℕ := (b - a) / K + 1
  let h₂ : ℕ := M₂ / K + 1
  have hblock : ∀ a' b' c' d' : ℕ, M₁ ≤ a' → b' ≤ 2 * M₁ → b' ≤ a' + h₁ → M₂ ≤ c' → d' ≤ 2 * M₂ →
      d' ≤ c' + h₂ → ‖∑ m ∈ Ioc a' b', ∑ n ∈ Ioc c' d', g m n‖ ≤ CB * (N : ℝ) * L ^ (-A) := by
    intro a' b' c' d' ha1 hb1 hb2 hc1 hd1 hd2
    by_cases hgood : ∃ m ∈ Ioc a' b', ∃ n ∈ Ioc c' d', u ≤ m * n ∧ m * n ≤ v
    swap
    · push_neg at hgood
      rw [Finset.sum_eq_zero, norm_zero]
      · have : 0 ≤ L := zero_le_one.trans e2; unfold CB; positivity
      intro m hm; refine Finset.sum_eq_zero fun n hn => ?_
      dsimp only [g]; rw [if_neg]; rintro ⟨h1, h2⟩; exact absurd h2 (not_le.mpr (hgood m hm n hn h1))
    obtain ⟨m₀, hm₀, n₀, hn₀, hu₀, hv₀⟩ := hgood
    have hh₁le : h₁ ≤ M₁ / K + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    obtain ⟨hM₁1, hM₂1, hb'2, hd'2, hδa', hδc', hηac, hacN, ha'N, hu1, huv, hvn, hmnall⟩ :=
      subblock_geom_eta hη hη2 e1 hM₁ hM₂ e3 hK16 hh₁le le_rfl ha1 hb2 hc1 hd2 hu hv hm₀ hn₀ hu₀ hv₀
    obtain ⟨_, hΔ, hT, hTN, hBudget⟩ := hNP N hNP'
    let T := L ^ (2 * PerrExp)
    let Δ := Nat.ceil ((N : ℝ) / L ^ PerrExp)
    let WB := (4 : ℝ) ^ k * L ^ k
    have hD : ∀ m ∈ Ioc a' b', ∀ n ∈ Ioc c' d', ‖F m n‖ ≤ WB := by
      intro m hm n hn
      have hmn := hmnall m hm n hn
      have hlt : m * n < N := by
        have hposN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hgapN : 0 < η ^ 2 / 2 * (N : ℝ) := by positivity
        have hreal : (m : ℝ) * n < N := by linarith
        exact_mod_cast hreal
      have hG : ‖G c (N - m * n)‖ ≤ WB :=
        KcThm26.norm_divisorWeight_le c hc (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) hV
      rw [show F m n = ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n)) from rfl, norm_mul, norm_mul (β n)]
      calc _ ≤ 1 * (1 * WB) := mul_le_mul (KcCor28.norm_nu_cop_le _ _ m)
            (mul_le_mul (hβ n) hG (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = WB := by ring
    let AB : ℝ := E / 2 + σ / 2 - ν
    let BB := C₀ * (N : ℝ) * L ^ (-AB)
    have hLC : 1 ≤ L ^ C := Real.one_le_rpow e2 hC.le
    have hS : ∀ t : ℝ, |t| ≤ T → ‖∑ m ∈ Ioc a' b', ∑ n ∈ Ioc c' d',
        F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ BB := by
      intro t ht
      have : NeZero N := ⟨by omega⟩
      have hTr : |t| ≤ (N : ℝ) ^ ((2 : ℝ) * k + 5) :=
        ht.trans (hTN.trans (by
          nth_rw 1 [← Real.rpow_one (N : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega)
            (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      refine twisted_rough_block_eta N M₂ a' b' c' d' z L C BB t A₀ A₁ β G c hLC
        (fun n => (hβ n).trans hLC) hβs (fun n hn => (hβrough n hn).2.2.2) hc1 hd1
        (KcCor28.block_cond_d N a' b' z L δ A₀ A₁ t ((2 : ℝ) * k + 5)
          (h25 N ((le_max_left N₃ N₄).trans ((le_max_right _ _).trans hN)) e1)
          hL0 hδa' ha'N hb'2 (hM₁1.trans ha1) hTr) ?_
      intro α β' ha hb ha0 hb0 hRough hd
      have hfam : KcThm26.Family N k lam B₀ θ₂ :=
        ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL).trans hlam1, hlamk, hlam7⟩
      have hRang : KcThm26.Ranges N δ (η ^ 2 / 2) a' c' a' b' c' d' :=
        ⟨hδa', hδc', hηac, hacN, le_rfl, hb'2, le_rfl, hd'2, hmnall⟩
      exact hN₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN)) lam hfam hlamSmall
        a' c' a' b' c' d' hRang α β' ⟨ha, hb, ha0, hb0⟩ hRough hd hPhyp c hcSq
    obtain ⟨hKb, hErr⟩ := hBudget u v M₁ M₂ hu huv hvn hBox
    have hsSub : Ioc a' b' ⊆ Ioc M₁ (2 * M₁) := fun m hm =>
      Finset.mem_Ioc.mpr ⟨ha1.trans_lt (Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2.trans hb1⟩
    have hrSub : Ioc c' d' ⊆ Ioc M₂ (2 * M₂) := fun n hn =>
      Finset.mem_Ioc.mpr ⟨hc1.trans_lt (Finset.mem_Ioc.mp hn).1, (Finset.mem_Ioc.mp hn).2.trans hd1⟩
    have hBP := KcSieveInterior.block_perron_refined (Δ := Δ) (by omega) (by omega) (by omega)
      hBox hΔ hu1 huv hvn (Ioc a' b') (Ioc c' d') hsSub hrSub F T hT BB WB (by dsimp [WB]; positivity) hS hD
    exact hBP.trans (perron_rpow_combine hL0 hC₀.le (Nat.cast_nonneg N) rfl rfl hKb hErr)
  rw [hS1]
  have hCB0 : 0 ≤ CB * (N : ℝ) * L ^ (-A) := by
    have : 0 ≤ L := zero_le_one.trans e2; unfold CB; positivity
  exact (cut_grid_sum_eta hCB0 hKpos haM hbM rfl rfl g hblock).trans_eq (by ring)

private theorem fixedK_prop34_k8 (k : ℕ) (hk : 8 ≤ k) :
    KcThm26.MinRed.Prop34At (1 / 100) (99 / 100) (96 / 100) (98 / 100)
      (1 / 100) (544 / 100) (35 / 10 + 2) k KcThm26.bump0 KcThm26.cutoff0 := by
  have hk1 : 1 ≤ k := by omega
  have hkr : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hF1 : (35 / 10 : ℝ) < (96 / 100 : ℝ) * (k : ℝ) / 2 := by linarith
  have hF2 : (35 / 10 : ℝ) < (96 / 100 : ℝ) * (k : ℝ) - (98 / 100 : ℝ) := by linarith
  have hContr := KcThm26.minContrAt_strong (θ₂ := 1 / 100) (ζ := (99 / 100 : ℝ))
    (ι := 96 / 100) (ϱ := 98 / 100) (k := k) hk1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 35 / 10) hF1 hF2
    KcThm26.bump0 KcThm26.cutoff0
    KcThm26.isBump_bump0 KcThm26.isCutoff_cutoff0
  exact KcThm26.MinRed.prop34_mass_of_split
    (θ₂ := 1 / 100) (ζ := 99 / 100) (ι := 96 / 100) (ϱ := 98 / 100)
    (C := 1 / 100) (E := 544 / 100) (E₀ := 35 / 10) (A₀ := 35 / 10 + 2) (k := k)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk1
    KcThm26.isBump_bump0 KcThm26.isCutoff_cutoff0
    (KcThm26.minBad_of_fiber KcThm26.fiberEqui)
    (KcThm26.minTransfer_of_fiber KcThm26.fiberEqui) hContr

/-- Instantiation of `FixedKRoughWindowBoundEta` for any fixed `k ≥ 8` with parameters
`θ₂ = 1/100`, `ζ = 99/100`, `C = 1/100`, `E = 544/100`, `Alam = 1`, `ν = 1/200`. -/
theorem fixedK_window_for_k8 (k : ℕ) (hk : 8 ≤ k) :
    FixedKRoughWindowBoundEta (1 / 100) (99 / 100) (1 / 100) (544 / 100) 1 (1 / 200) k := by
  have hk1 : 1 ≤ k := by omega
  have hRect : KcThm26.MinRed.FixedKRectangularBound (1 / 100) (99 / 100) (1 / 100) (544 / 100)
      (35 / 10 + 2) 1 (1 / 200) k :=
    KcThm26.MinRed.fixedK_rectangular_of_blocks
      (θ₂ := 1 / 100) (ζ := 99 / 100) (ι := 96 / 100) (ϱ := 98 / 100)
      (C := 1 / 100) (E := 544 / 100) (A₀ := 35 / 10 + 2) (Alam := 1) (ν := 1 / 200) (k := k)
      zeroFree_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk1 KcThm26.prop33 (fixedK_prop34_k8 k hk) (KcThm26.vLowerOfRh riemannHypothesis)
  exact window_of_rectangular_eta zeroFree_half
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk1 (by norm_num)
    Conjectures.Goldbach.KcTargetLem23CharacterSumsV2
    Conjectures.Goldbach.KcTargetLem25SmallCharacters
    hRect (KcThm26.vLowerOfRh riemannHypothesis)

end

end KcRadWAsym
