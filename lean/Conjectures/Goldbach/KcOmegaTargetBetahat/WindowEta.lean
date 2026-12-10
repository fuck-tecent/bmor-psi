import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat.BetahatAndMertens
import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangular
import Conjectures.Goldbach.KcTargetThm12Existence.C7MinContrAt
import Conjectures.Goldbach.KcTargetThm12Existence.V26Major
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorBad
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorTransfer
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorFiber
import Conjectures.Goldbach.KcTargetThm12Existence.PerronRefined
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2
import Conjectures.Goldbach.KcTargetLem25SmallCharacters

/-! Windowed rough bilinear Type II estimates for arbitrary `k ≥ 7` and `0 < θ₂ < γ_k`,
    nested-weight block/chain definitions matching `KcOmegaNestedWeightV2`, and
    uniform `T3` bounds for both `cJ1` (prime cofactor) and `cJ2` (coprime model cofactor). -/

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. General windowed rough bilinear bound for any `0 < η ≤ 1 / 2` -/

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

private theorem eventually_perron_budget_eta {η A γ : ℝ} (hη : 0 < η) (_hη2 : η ≤ 1 / 2)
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
    (_hc1 : M₂ ≤ c') (_hd1 : d' ≤ 2 * M₂)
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
    · rw [if_pos hm, norm_mul, norm_cpow_It (by omega) t, mul_one]
      exact (norm_nu_cop_le _ _ m).trans hLC
    · rw [if_neg hm, norm_zero]; exact hLC0
  have hβb : ∀ n, ‖β' n‖ ≤ L ^ C := by
    intro n; dsimp only [β']
    by_cases hn : c' < n ∧ n ≤ d'
    · rw [if_pos hn, norm_mul, norm_cpow_It (by omega) t, mul_one]; exact hβ n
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
    intro n _ hn0; apply hrough n; intro h0; exact hn0 (by simp [β', h0])
  refine le_of_eq_of_le (congrArg norm ?_) (hT26 α β' hαb hβb hαs hβs' hrough' (hd α rfl))
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Ioc] at hm hn; dsimp only [α, β']; rw [if_pos hm, if_pos hn]; ring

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
    have h1 : ((M₁ / K : ℕ) : ℝ) ≤ η * M₁ / 16 := Nat.cast_div_le.trans (hKdiv _ (Nat.cast_nonneg _))
    have h2 : (h₁ : ℝ) ≤ ((M₁ / K : ℕ) : ℝ) + 1 := by exact_mod_cast hh₁
    nlinarith only [h1, h2, hηM₁, ha'r, hη]
  have hh₂r : (h₂ : ℝ) ≤ η * c' / 8 := by
    have h1 : ((M₂ / K : ℕ) : ℝ) ≤ η * M₂ / 16 := Nat.cast_div_le.trans (hKdiv _ (Nat.cast_nonneg _))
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
      ≤ L ^ τ * BB + WB * (36 * N * L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ)))) :=
        by exact add_le_add (mul_le_mul_of_nonneg_right hKb hBB) (mul_le_mul_of_nonneg_left hErr hWB)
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
  rw [sum_Ioc_cut _ a b h₁ K hab hcut1]
  have hinner : ∀ m, ∑ n ∈ Ioc M₂ (2 * M₂), g m n = ∑ j ∈ range K,
      ∑ n ∈ Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun m => sum_Ioc_cut (g m) M₂ (2 * M₂) h₂ K (by omega) hcut2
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
  have hlam1pos : 0 ≤ lam 1 := (mul_nonneg (by positivity) hlogL).trans hlam1
  have hmono := lam_nonneg_mono lam k hlam1pos hlam7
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
    rw [cpow_It_exp p (Finset.mem_filter.mp hp).2.pos t]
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
    · push Not at hgood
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
        norm_divisorWeight_le c hc (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) hV
      rw [show F m n = ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n)) from rfl, norm_mul, norm_mul (β n)]
      calc _ ≤ 1 * (1 * WB) := mul_le_mul (norm_nu_cop_le _ _ m)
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
        (block_cond_d N a' b' z L δ A₀ A₁ t ((2 : ℝ) * k + 5)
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

/-! ### 2. Instantiation of `FixedKRoughWindowBoundEta` for ANY `k ≥ 7` and `0 < θ₂ < γ_k` -/

def gapK (k : ℕ) (θ₂ : ℝ) : ℝ := (k : ℝ) - 6 - (2 * (k : ℝ) + 4) * θ₂

def etaK (k : ℕ) (θ₂ : ℝ) : ℝ := gapK k θ₂ / (100 * (k : ℝ) ^ 2)

theorem gapK_pos {k : ℕ} (hk : 7 ≤ k) {θ₂ : ℝ} (hθg : θ₂ < gamma k) : 0 < gapK k θ₂ := by
  unfold gamma at hθg; rw [ite_eq_left hk] at hθg
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < 2 * (k : ℝ) + 4 := by linarith
  have h1 := (lt_div_iff₀ hden).mp hθg
  unfold gapK; linarith

theorem fixedK_window_for_theta {k : ℕ} (hk : 7 ≤ k) {θ₂ ζ : ℝ}
    (hθ0 : 0 < θ₂) (hθg : θ₂ < gamma k) (hζlo : 1 - etaK k θ₂ ≤ ζ) (hζ1 : ζ < 1) :
    let η₀ := etaK k θ₂
    let E := ((1 - 2 * θ₂ - 2 * η₀) * (k : ℝ) / 2 - η₀) + 2 * ζ - 4 * η₀
    0 < η₀ ∧
    FixedKRoughWindowBoundEta θ₂ ζ η₀ E 1 θ₂ k ∧
    1 + gapK k θ₂ / 8 ≤ (E / 2 + (1 - η₀) / 2 - θ₂ - η₀) - 2 ∧
    ∀ A : ℝ, 0 ≤ A → A + 1 / 2 + gapK k θ₂ / 8 ≤ (E / 2 + (2 * A - η₀) / 2 - θ₂ - η₀) - 2 := by
  intro η₀ E
  have hk1 : 1 ≤ k := by omega
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap0 : 0 < gapK k θ₂ := gapK_pos hk hθg
  have hgap_lt : gapK k θ₂ < (k : ℝ) := by unfold gapK; nlinarith
  have hη₀0 : 0 < η₀ := by dsimp [η₀, etaK]; positivity
  have hk2_pos : (0 : ℝ) < 100 * (k : ℝ) ^ 2 := by positivity
  have hη₀_k : (k : ℝ) * η₀ < 1 / 100 := by
    dsimp [η₀, etaK]
    rw [mul_div_assoc', div_lt_iff₀ hk2_pos]; nlinarith
  have hη₀_small : η₀ < 1 / 700 := by
    dsimp [η₀, etaK]; rw [div_lt_iff₀ hk2_pos]; nlinarith
  have hθ_half : θ₂ < 1 / 2 := hθg.trans (gamma_lt_half k)
  have hθζ : θ₂ < ζ := by linarith
  have hk12 : (k : ℝ) * (1 - 2 * θ₂) = gapK k θ₂ + 6 + 4 * θ₂ := by unfold gapK; ring
  let ι : ℝ := 1 - 2 * θ₂ - 2 * η₀
  let ϱ : ℝ := 1 - θ₂ - η₀
  let E₀ : ℝ := ι * (k : ℝ) / 2 - η₀
  have hιk : ι * (k : ℝ) = gapK k θ₂ + 6 + 4 * θ₂ - 2 * ((k : ℝ) * η₀) := by dsimp [ι]; nlinarith
  have hιk5 : 5 < ι * (k : ℝ) := by linarith
  have hι0 : 0 < ι := by nlinarith
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [ι, ϱ]; linarith
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [ϱ]; linarith
  have hE₀0 : 0 < E₀ := by dsimp [E₀]; linarith
  have hF1 : E₀ < ι * (k : ℝ) / 2 := by dsimp [E₀]; linarith
  have hF2 : E₀ < ι * (k : ℝ) - ϱ := by dsimp [E₀, ϱ]; linarith
  have hE0 : 0 < E := by dsimp [E]; change 0 < E₀ + 2 * ζ - 4 * η₀; linarith
  have hEacc : E + 4 * η₀ - 2 * ζ ≤ E₀ := by dsimp [E, E₀, ι]; linarith
  have hContr := KcThm26.minContrAt_strong (θ₂ := θ₂) (ζ := ζ) (ι := ι) (ϱ := ϱ) (k := k) hk1
    hθ0 hθ_half hι0 hθιϱ hϱ1 hE₀0 hF1 hF2 KcThm26.bump0 KcThm26.cutoff0
    KcThm26.isBump_bump0 KcThm26.isCutoff_cutoff0
  have hProp34 : KcThm26.MinRed.Prop34At θ₂ ζ ι ϱ η₀ E (E₀ + 2) k KcThm26.bump0 KcThm26.cutoff0 :=
    KcThm26.MinRed.prop34_mass_of_split
      (θ₂ := θ₂) (ζ := ζ) (ι := ι) (ϱ := ϱ) (C := η₀) (E := E) (E₀ := E₀) (A₀ := E₀ + 2) (k := k)
      hθ0 hθ_half hθζ hζ1 hι0 hθιϱ hϱ1 hη₀0 hE0 hE₀0 hEacc (by linarith) hk1
      KcThm26.isBump_bump0 KcThm26.isCutoff_cutoff0
      (KcThm26.minBad_of_fiber KcThm26.fiberEqui)
      (KcThm26.minTransfer_of_fiber KcThm26.fiberEqui) hContr
  have hRect : KcThm26.MinRed.FixedKRectangularBound θ₂ ζ η₀ E (E₀ + 2) 1 θ₂ k :=
    KcThm26.MinRed.fixedK_rectangular_of_blocks
      (θ₂ := θ₂) (ζ := ζ) (ι := ι) (ϱ := ϱ) (C := η₀) (E := E) (A₀ := E₀ + 2) (Alam := 1) (ν := θ₂) (k := k)
      zeroFree_half hθ0 hθ_half hθζ hζ1 hη₀0 hE0 (by linarith) one_pos hθ0.le hk1
      KcThm26.prop33 hProp34 vLower_of_mertens
  have hWin : FixedKRoughWindowBoundEta θ₂ ζ η₀ E 1 θ₂ k :=
    window_of_rectangular_eta zeroFree_half hθ0 hθ_half hθζ hζ1 hη₀0 hk1 (by linarith)
      Conjectures.Goldbach.KcTargetLem23CharacterSumsV2
      Conjectures.Goldbach.KcTargetLem25SmallCharacters hRect vLower_of_mertens
  have hk10 : ((k : ℝ) + 10) * η₀ ≤ gapK k θ₂ / 4 := by
    dsimp [η₀, etaK]
    rw [mul_div_assoc', div_le_div_iff₀ hk2_pos (by norm_num)]
    have hk4 : ((k : ℝ) + 10) * 4 ≤ 100 * (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hEge : gapK k θ₂ / 2 + 5 + 2 * θ₂ - ((k : ℝ) + 7) * η₀ ≤ E := by
    dsimp [E]; nlinarith
  refine ⟨hη₀0, hWin, ?_, fun A _ => ?_⟩ <;> linarith

/-! ### 3. Dyadic boxes and uniform `T3` bound for arbitrary admissible `lam` and `c` -/

private def BoxCanMeetEta (η : ℝ) (N M₁ M₂ : ℕ) : Prop :=
  KcSieveInterior.u0 η N ≤ 4 * M₁ * M₂ ∧ M₁ * M₂ ≤ N

private theorem boxCanMeetEta_of_product {η : ℝ} (hη : 0 < η) {N M₁ M₂ d r : ℕ}
    (hd : d ∈ Finset.Ioc M₁ (2 * M₁)) (hr : r ∈ Finset.Ioc M₂ (2 * M₂))
    (hlo : KcSieveInterior.u0 η N ≤ d * r) (hhi : d * r ≤ KcSieveInterior.v0 η N) :
    BoxCanMeetEta η N M₁ M₂ := by
  obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
  obtain ⟨hr1, hr2⟩ := Finset.mem_Ioc.mp hr
  have hvN : KcSieveInterior.v0 η N ≤ N := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  refine ⟨?_, (Nat.mul_le_mul hd1.le hr1.le).trans (hhi.trans hvN)⟩
  calc KcSieveInterior.u0 η N ≤ d * r := hlo
    _ ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hd2 hr2
    _ = 4 * M₁ * M₂ := by ring

private theorem active_box_card_eta {η : ℝ} (hη : 0 < η) {N M R n : ℕ} (hM : 0 < M) (hR : 0 < R) :
    ((Finset.range n).filter (fun j => BoxCanMeetEta η N M (R * 2 ^ j))).card ≤
      Nat.ceil (4 / η) + 1 := by
  let A := (Finset.range n).filter (fun j => BoxCanMeetEta η N M (R * 2 ^ j))
  change A.card ≤ Nat.ceil (4 / η) + 1
  by_cases hA : A.Nonempty
  · let j₀ := A.min' hA
    have hj₀ : j₀ ∈ A := A.min'_mem hA
    have hlo₀ : KcSieveInterior.u0 η N ≤ 4 * M * (R * 2 ^ j₀) := (Finset.mem_filter.mp hj₀).2.1
    have hsub : A ⊆ Finset.Icc j₀ (j₀ + Nat.ceil (4 / η)) := by
      intro j hj
      have hjge : j₀ ≤ j := A.min'_le j hj
      have htop : M * (R * 2 ^ j) ≤ N := (Finset.mem_filter.mp hj).2.2
      have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hM (Nat.mul_pos hR (Nat.two_pow_pos j))) htop
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hηN : η * (N : ℝ) ≤ (4 * M * (R * 2 ^ j₀) : ℝ) := by
        have h1 : η * (N : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) := Nat.le_ceil _
        have h2 : (KcSieveInterior.u0 η N : ℝ) ≤ ((4 * M * (R * 2 ^ j₀) : ℕ) : ℝ) := by exact_mod_cast hlo₀
        push_cast at h2; linarith
      have hmul : 2 ^ (j - j₀) * (M * (R * 2 ^ j₀)) = M * (R * 2 ^ j) := by
        have : j₀ + (j - j₀) = j := Nat.add_sub_of_le hjge
        calc 2 ^ (j - j₀) * (M * (R * 2 ^ j₀)) = M * (R * (2 ^ j₀ * 2 ^ (j - j₀))) := by ring
          _ = M * (R * 2 ^ (j₀ + (j - j₀))) := by rw [← pow_add]
          _ = M * (R * 2 ^ j) := by rw [this]
      have hpow_le : ((2 ^ (j - j₀) : ℕ) : ℝ) * (4 * M * (R * 2 ^ j₀)) ≤ 4 * (N : ℝ) := by
        have h1 : 4 * (2 ^ (j - j₀) * (M * (R * 2 ^ j₀))) ≤ 4 * N := by rw [hmul]; omega
        have h2 : ((4 * (2 ^ (j - j₀) * (M * (R * 2 ^ j₀))) : ℕ) : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2 ⊢; linarith
      have h2d : ((2 ^ (j - j₀) : ℕ) : ℝ) ≤ 4 / η := by
        have h1 : ((2 ^ (j - j₀) : ℕ) : ℝ) * (η * (N : ℝ)) ≤ 4 * (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hηN (by positivity)).trans hpow_le
        have h2 : ((2 ^ (j - j₀) : ℕ) : ℝ) * η ≤ 4 := by nlinarith only [h1, hN0]
        exact (le_div_iff₀ hη).mpr h2
      have hdj : (j - j₀ : ℝ) ≤ 4 / η :=
        (by exact_mod_cast (Nat.lt_two_pow_self (n := j - j₀)).le : (j - j₀ : ℝ) ≤ ((2 ^ (j - j₀) : ℕ) : ℝ)).trans h2d
      have hdj_nat : j - j₀ ≤ Nat.ceil (4 / η) := by exact_mod_cast hdj.trans (Nat.le_ceil _)
      exact Finset.mem_Icc.mpr ⟨hjge, by omega⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]; omega

private theorem typeII_dyadic (g : ℕ → ℂ) (D n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x =
      ∑ x ∈ Finset.Ioc D (D * 2 ^ n), g x := by
  induction n with
  | zero => simp [Finset.Ioc_eq_empty_of_le]
  | succ n ih =>
    have h : D * 2 ^ (n + 1) = 2 * (D * 2 ^ n) := by ring
    rw [Finset.sum_range_succ, ih, h]
    exact Finset.sum_Ioc_consecutive g (Nat.le_mul_of_pos_right D (Nat.two_pow_pos n))
      (Nat.le_mul_of_pos_left _ (by norm_num))

private theorem typeII_sum_dyadic (g : ℕ → ℂ) (D N n : ℕ) (hN : N ≤ D * 2 ^ n)
    (hg : ∀ x, N < x → g x = 0) :
    ∑ x ∈ Finset.Icc (D + 1) N, g x =
      ∑ i ∈ Finset.range n, ∑ x ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)), g x := by
  rw [typeII_dyadic, Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hN) (fun x hx hx' => hg x ?_)
  rw [Finset.mem_Ioc] at hx hx'
  exact lt_of_not_ge (fun h => hx' ⟨hx.1, h⟩)

private theorem typeII_sum_dyadic2 (f : ℕ → ℕ → ℂ) (D R N n : ℕ)
    (hND : N ≤ D * 2 ^ n) (hNR : N ≤ R * 2 ^ n)
    (hf : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0) :
    ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r := by
  have h1 : ∑ d ∈ Finset.Icc (D + 1) N, ∑ r ∈ Finset.Icc (R + 1) N, f d r =
      ∑ i ∈ Finset.range n, ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
        ∑ r ∈ Finset.Icc (R + 1) N, f d r := by
    refine typeII_sum_dyadic (fun d => ∑ r ∈ Finset.Icc (R + 1) N, f d r) D N n hND
      (fun d hd => Finset.sum_eq_zero (fun r hr => ?_))
    have hr1 : 1 ≤ r := le_trans (Nat.le_add_left 1 R) (Finset.mem_Icc.mp hr).1
    exact hf d r (by omega) hr1 (Or.inl hd)
  rw [h1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm (s := Finset.range n)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
  exact typeII_sum_dyadic (fun r => f d r) R N n hNR (fun r hr => hf d r hd1 (by omega) (Or.inr hr))

private theorem typeII_eventually : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    2 ≤ N ∧ (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((KcSieveInterior.D0 N : ℕ) : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((KcSieveInterior.R0 N : ℕ) : ℝ) ∧ 3 ≤ Real.log (N : ℝ) := by
  refine ⟨2 ^ 100, fun N hN => ?_⟩
  have hN' : ((2 : ℝ) ^ (100 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hN'
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    have h : ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) := h.symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1 (by norm_num)
  have h3 : (N : ℝ) ^ ((3 : ℝ) / 50) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [← Real.rpow_add hN0]; congr 1; norm_num
  have h4 : (N : ℝ) ^ ((2 : ℝ) / 5) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((7 : ℝ) / 20) := by
    rw [← Real.rpow_add hN0]; congr 1; norm_num
  have h5 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((7 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h6 : (N : ℝ) ^ ((3 : ℝ) / 50) < ((KcSieveInterior.D0 N : ℕ) : ℝ) + 1 := by
    unfold KcSieveInterior.D0 KcSieveInterior.U0; exact Nat.lt_floor_add_one _
  have h7 : (N : ℝ) ^ ((2 : ℝ) / 5) < ((KcSieveInterior.R0 N : ℕ) : ℝ) + 1 := by
    unfold KcSieveInterior.R0 KcSieveInterior.V0; exact Nat.lt_floor_add_one _
  have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := le_trans zero_le_one h1
  refine ⟨le_trans (by norm_num) hN, ?_, ?_, ?_⟩
  · rw [h3] at h6; linarith [mul_le_mul_of_nonneg_left h2 h0]
  · rw [h4] at h7; linarith [mul_le_mul_of_nonneg_left (le_trans h2 h5) h0]
  · have h8 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN'
    rw [Real.log_pow] at h8; have h9 := Real.log_two_gt_d9; push_cast at h8; linarith

private theorem typeII_count (N : ℕ) (hN : 2 ≤ N) (hL : 3 ≤ Real.log (N : ℝ)) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
  push_cast; linarith

private theorem typeII_nu_eq (z : ℝ) (m : ℕ) :
    KcSieveInterior.nu z m = (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  unfold KcSieveInterior.nu KcSieveInterior.Rz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases h1 : m = 1
  · subst h1; simp
  have hiff : (∀ p ∈ m.primeFactors, z < (p : ℝ)) ↔ z < (m.minFac : ℝ) := by
    constructor
    · intro h; exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, Nat.minFac_dvd m, hm.ne'⟩)
    · intro h p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have hle' : ((m.minFac : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1
      exact lt_of_lt_of_le h hle'
  by_cases h : z < (m.minFac : ℝ)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left (Or.inr h), mul_one]
  · have hor : ¬ (m = 1 ∨ z < (m.minFac : ℝ)) := by rintro (h' | h') <;> [exact h1 h'; exact h h']
    rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right hor, mul_zero]

private def vaughanBeta (ζ : ℝ) (N R r : ℕ) : ℂ :=
  if R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ r ≤ N then
    (KcSieveInterior.cV (KcSieveInterior.V0 N) r * KcSieveInterior.Rz (KcSieveInterior.zz ζ N) r) /
      (Real.log (N : ℝ) : ℂ)
  else 0

private theorem vaughanBeta_norm_le_one {ζ : ℝ} {N : ℕ} (hN : 2 ≤ N) (R r : ℕ) :
    ‖vaughanBeta ζ N R r‖ ≤ 1 := by
  unfold vaughanBeta
  split_ifs with h
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast show 1 ≤ r by omega
    have hrN : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.2.2
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
    have hcV : ‖KcSieveInterior.cV (KcSieveInterior.V0 N) r‖ ≤ Real.log (r : ℝ) := by
      unfold KcSieveInterior.cV
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ ℓ : ℕ, ‖((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt ℓ := fun ℓ => by
        rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      simp only [h1]
      rw [← ArithmeticFunction.vonMangoldt_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hRz : ‖KcSieveInterior.Rz (KcSieveInterior.zz ζ N) r‖ ≤ 1 := by
      unfold KcSieveInterior.Rz; split_ifs <;> simp
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_one hL]
    calc _ ≤ Real.log (r : ℝ) * 1 := mul_le_mul hcV hRz (norm_nonneg _) (Real.log_nonneg hr1)
      _ ≤ Real.log (N : ℝ) := by simpa using Real.log_le_log (by positivity) hrN
  · simp

private theorem vaughanBeta_support {ζ : ℝ} {N R r : ℕ} (h : vaughanBeta ζ N R r ≠ 0) :
    R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ (r = 1 ∨ KcSieveInterior.zz ζ N < (r.minFac : ℝ)) := by
  unfold vaughanBeta at h
  split_ifs at h with hR
  · refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
    by_contra! hbad
    have hp : r.minFac ∈ r.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hbad.1, Nat.minFac_dvd r, by omega⟩
    have hzero : KcSieveInterior.Rz (KcSieveInterior.zz ζ N) r = 0 := by
      unfold KcSieveInterior.Rz; exact ite_eq_right fun hall => (not_lt.mpr hbad.2) (hall _ hp)
    simp [hzero] at h
  · exact False.elim (h rfl)

private theorem norm_active_box_sum_eta {η : ℝ} (hη : 0 < η) {N D R n : ℕ}
    (hD : 0 < D) (hR : 0 < R) {Bnd : ℝ} (hBnd : 0 ≤ Bnd) (F : ℕ → ℕ → ℂ)
    (hzero : ∀ i j, ¬ BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) → F i j = 0)
    (hbound : ∀ i j, BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) → ‖F i j‖ ≤ Bnd) :
    ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j‖ ≤
      ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (n : ℝ) * Bnd := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range n, ‖∑ j ∈ Finset.range n, F i j‖
      ≤ ∑ _i ∈ Finset.range n, ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * Bnd := by
        refine Finset.sum_le_sum fun i _ => ?_
        let A := (Finset.range n).filter (fun j => BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j))
        have hA : (A.card : ℝ) ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) := by
          exact_mod_cast active_box_card_eta hη (Nat.mul_pos hD (Nat.two_pow_pos i)) hR
        have hsum : ∑ j ∈ Finset.range n, F i j = ∑ j ∈ A, F i j := by
          dsimp only [A]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j)
          · rw [if_pos hj]
          · rw [if_neg hj, hzero i j hj]
        rw [hsum]
        calc ‖∑ j ∈ A, F i j‖ ≤ ∑ j ∈ A, ‖F i j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ A, Bnd := Finset.sum_le_sum fun j hj => hbound i j (Finset.mem_filter.mp hj).2
          _ = (A.card : ℝ) * Bnd := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * Bnd := mul_le_mul_of_nonneg_right hA hBnd
    _ = ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (n : ℝ) * Bnd := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem typeII_T3_of_window_lam {θ₂ ζ C E η W σ τ B₀ : ℝ} {k : ℕ}
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hW : 0 < W) (hτ : 0 < τ)
    (hE : 0 ≤ E / 2 + σ / 2 - θ₂ - τ)
    (hw : ∀ δ η' W' σ' τ' : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < η' → η' ≤ 1 / 2 → 0 < W' → 0 < τ' →
      0 ≤ E / 2 + σ' / 2 - θ₂ - τ' →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ →
        (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
        lam k ≤ 1 * L ^ θ₂ →
      let G := KcThm26.MinRed.fixedKDivisorWeight N k lam
      ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) → M₁ * M₂ ≤ N →
      ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
      ∀ u v : ℕ, η' * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η') * (N : ℝ) →
      ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 1) →
        (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ (n = 1 ∨ z < (n.minFac : ℝ))) →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → KcThm26.MinRed.CoeffMeanSquare N c W' σ' →
        ‖∑ m ∈ Ioc a b,
            (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
            (if Nat.Coprime m N then (1 : ℂ) else 0) *
            ∑ n ∈ (Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
              β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-(E / 2 + σ' / 2 - θ₂ - τ'))) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ lam : ℕ → ℝ, B₀ * Real.log (Real.log (N : ℝ)) ≤ lam 1 →
        lam k ≤ (Real.log (N : ℝ)) ^ θ₂ →
        (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
        (∀ a ∈ Finset.Icc 1 N, KcThm26.InA N k lam a → Nat.Coprime a N) →
      ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → (∀ n, ¬ Nat.Coprime n N → c n = 0) →
        KcThm26.MinRed.CoeffMeanSquare N c W σ →
        ‖KcSieveInterior.T3 ζ N (fun v =>
            if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then
              KcThm26.MinRed.fixedKDivisorWeight N k lam c (N - v) else 0)‖ ≤
          K * (N : ℝ) * Real.log (N : ℝ) ^ (-((E / 2 + σ / 2 - θ₂ - τ) - 2)) := by
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hw (1 / 20) η W σ τ (by norm_num) (by norm_num) hη (by linarith) hW hτ hE
  obtain ⟨N₂, hN₂⟩ := typeII_eventually
  let a := E / 2 + σ / 2 - θ₂ - τ
  refine ⟨3 * ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * C₀, by positivity, max N₁ N₂,
    fun N hN lam hlam1 hlamk hlam7 hcopA c hc hc0 hcSq => ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hN2, hD, hR, hL3⟩ := hN₂ N hNN₂
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  let D := KcSieveInterior.D0 N
  let R := KcSieveInterior.R0 N
  let n := Nat.log 2 N + 1
  have hDpos : 0 < D := by exact_mod_cast (hpow.trans hD : (1 : ℝ) ≤ D)
  have hRpos : 0 < R := by exact_mod_cast (hpow.trans hR : (1 : ℝ) ≤ R)
  have hvN : KcSieveInterior.v0 η N ≤ N := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hsize : N < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) N
  let G := KcThm26.MinRed.fixedKDivisorWeight N k lam
  let Fc : ℕ → ℂ := fun v => if KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N then G c (N - v) else 0
  have hFc_zero : ∀ v, v ≤ N → ¬ Nat.Coprime v N → Fc v = 0 := by
    intro v hv hcop; dsimp only [Fc]; split_ifs
    · unfold G KcThm26.MinRed.fixedKDivisorWeight
      suffices hsum : ∑ a' ∈ (Finset.Icc 1 N).filter (fun a' => KcThm26.InA N k lam a' ∧ a' ∣ N - v),
          c ((N - v) / a') = 0 by rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun a' ha' => ?_
      obtain ⟨haI, haA, hdvd⟩ := Finset.mem_filter.mp ha'
      apply hc0; intro hq; apply hcop
      have hprod : Nat.Coprime (a' * ((N - v) / a')) N := (hcopA a' haI haA).mul_left hq
      rw [Nat.mul_div_cancel' hdvd] at hprod
      exact (Nat.coprime_self_sub_left hv).mp hprod
    · rfl
  let f : ℕ → ℕ → ℂ := fun d r =>
    KcSieveInterior.nu (KcSieveInterior.zz ζ N) d *
      KcSieveInterior.cV (KcSieveInterior.V0 N) r *
      KcSieveInterior.Rz (KcSieveInterior.zz ζ N) r * Fc (d * r)
  have hvanish : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0 := by
    intro d r hd hr h
    have hdr : N < d * r := h.elim (fun h' => h'.trans_le (Nat.le_mul_of_pos_right d hr))
      (fun h' => h'.trans_le (Nat.le_mul_of_pos_left r hd))
    have hout : ¬ (KcSieveInterior.u0 η N ≤ d * r ∧ d * r ≤ KcSieveInterior.v0 η N) :=
      fun hh => (not_le.mpr hdr) (hh.2.trans hvN)
    simp only [f, Fc, ite_eq_right hout, mul_zero]
  let F : ℕ → ℕ → ℂ := fun i j => ∑ d ∈ Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
    ∑ r ∈ Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r
  have hT : KcSieveInterior.T3 ζ N Fc = ∑ i ∈ range n, ∑ j ∈ range n, F i j :=
    typeII_sum_dyadic2 f D R N n (hsize.le.trans (Nat.le_mul_of_pos_left _ hDpos))
      (hsize.le.trans (Nat.le_mul_of_pos_left _ hRpos)) hvanish
  have hzero : ∀ i j, ¬ BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) → F i j = 0 := by
    intro i j hij; refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
    have hout : ¬ (KcSieveInterior.u0 η N ≤ d * r ∧ d * r ≤ KcSieveInterior.v0 η N) :=
      fun hh => hij (boxCanMeetEta_of_product hη hd hr hh.1 hh.2)
    simp only [f, Fc, ite_eq_right hout, mul_zero]
  have hF : ∀ i j, BoxCanMeetEta η N (D * 2 ^ i) (R * 2 ^ j) →
      ‖F i j‖ ≤ Real.log (N : ℝ) * (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a)) := by
    intro i j hij
    have hi : (N : ℝ) ^ (1 / 20 : ℝ) ≤ ((D * 2 ^ i : ℕ) : ℝ) :=
      hD.trans (by exact_mod_cast Nat.le_mul_of_pos_right D (Nat.two_pow_pos i))
    have hj : (N : ℝ) ^ (1 / 20 : ℝ) ≤ ((R * 2 ^ j : ℕ) : ℝ) :=
      hR.trans (by exact_mod_cast Nat.le_mul_of_pos_right R (Nat.two_pow_pos j))
    have hu : η * (N : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) := Nat.le_ceil _
    have hv : (KcSieveInterior.v0 η N : ℝ) ≤ (1 - η) * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg N))
    have hbox := hN₁ N hNN₁ lam hlam1 hlamk hlam7 (by simpa [one_mul] using hlamk)
      (D * 2 ^ i) (R * 2 ^ j) hi hj hij.2 (D * 2 ^ i) (2 * (D * 2 ^ i)) le_rfl le_rfl
      (KcSieveInterior.u0 η N) (KcSieveInterior.v0 η N) hu hv
      (vaughanBeta ζ N (R * 2 ^ j)) (fun r => vaughanBeta_norm_le_one hN2 (R * 2 ^ j) r)
      (fun _ hr => vaughanBeta_support hr) c hc hcSq
    have hLc : (Real.log (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
    have hFeq : F i j = (Real.log (N : ℝ) : ℂ) * ∑ m ∈ Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
        (if m = 1 ∨ KcSieveInterior.zz ζ N < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0) *
        ∑ r ∈ (Ioc (R * 2 ^ j) (2 * (R * 2 ^ j))).filter
          (fun r => Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N),
          vaughanBeta ζ N (R * 2 ^ j) r * G c (N - m * r) := by
      dsimp only [F, f]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmpos : 0 < m := (Finset.mem_Ioc.mp hm).1.pos
      rw [← typeII_nu_eq (KcSieveInterior.zz ζ N) m, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨hRr, hrR⟩ := Finset.mem_Ioc.mp hr
      by_cases hwin : KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N
      · have hmrN : m * r ≤ N := hwin.2.trans hvN
        have hrN : r ≤ N := (Nat.le_mul_of_pos_left r hmpos).trans hmrN
        by_cases hcop : Nat.Coprime m N ∧ Nat.Coprime r N
        · have hcond : Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N :=
            ⟨hcop.2, hwin⟩
          have hvb : R * 2 ^ j < r ∧ r ≤ 2 * (R * 2 ^ j) ∧ Nat.Coprime r N ∧ r ≤ N := ⟨hRr, hrR, hcop.2, hrN⟩
          simp only [Fc, ite_eq_left hwin, ite_eq_left hcop.1, ite_eq_left hcond, vaughanBeta, ite_eq_left hvb]
          field_simp [hLc]
        · have hnotcop : ¬ Nat.Coprime (m * r) N := fun h => hcop ⟨h.coprime_mul_right, h.coprime_mul_left⟩
          rw [hFc_zero (m * r) hmrN hnotcop, mul_zero]
          by_cases hmcop : Nat.Coprime m N
          · have hrcop : ¬ Nat.Coprime r N := fun h => hcop ⟨hmcop, h⟩
            simp [hrcop]
          · simp [hmcop]
      · simp only [Fc, ite_eq_right hwin, mul_zero]
        have hcond : ¬ (Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N) :=
          fun h => hwin h.2
        simp [hcond]
    rw [hFeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLp.le]
    refine mul_le_mul_of_nonneg_left ?_ hLp.le
    have hnorm_eq :
        ‖∑ m ∈ Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
            ((if m = 1 ∨ KcSieveInterior.zz ζ N < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
              if m.Coprime N then (1 : ℂ) else 0) *
            ∑ r ∈ (Ioc (R * 2 ^ j) (2 * (R * 2 ^ j))).filter
              (fun r => Nat.Coprime r N ∧ KcSieveInterior.u0 η N ≤ m * r ∧ m * r ≤ KcSieveInterior.v0 η N),
              vaughanBeta ζ N (R * 2 ^ j) r * G c (N - m * r)‖ =
        ‖∑ m ∈ Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
            ((if m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
              if m.Coprime N then (1 : ℂ) else 0) *
            ∑ n ∈ (Ioc (R * 2 ^ j) (2 * (R * 2 ^ j))).filter
              (fun n => Nat.Coprime n N ∧ KcSieveInterior.u0 η N ≤ m * n ∧ m * n ≤ KcSieveInterior.v0 η N),
              vaughanBeta ζ N (R * 2 ^ j) n * KcThm26.MinRed.fixedKDivisorWeight N k lam c (N - m * n)‖ := by
      congr 1
    exact hnorm_eq.le.trans hbox
  have hcount : (n : ℝ) ≤ 3 * Real.log (N : ℝ) := typeII_count N hN2 hL3
  have hpow' : Real.log (N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-a)) =
      Real.log (N : ℝ) ^ (-(a - 2)) := by
    calc Real.log (N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-a))
        = (Real.log (N : ℝ) ^ (1 : ℝ) * Real.log (N : ℝ) ^ (1 : ℝ)) * Real.log (N : ℝ) ^ (-a) := by
            simp [Real.rpow_one, mul_assoc]
      _ = Real.log (N : ℝ) ^ (-(a - 2)) := by
            rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]; congr 1; ring
  rw [hT]
  calc ‖∑ i ∈ range n, ∑ j ∈ range n, F i j‖
      ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (n : ℝ) *
          (Real.log (N : ℝ) * (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a))) :=
        norm_active_box_sum_eta hη hDpos hRpos (by positivity) F hzero hF
    _ ≤ ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * (3 * Real.log (N : ℝ)) *
          (Real.log (N : ℝ) * (C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-a))) := by gcongr
    _ = 3 * ((Nat.ceil (4 / η) + 1 : ℕ) : ℝ) * C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(a - 2)) := by
        rw [← hpow']; ring


end

end KcOmegaBH
