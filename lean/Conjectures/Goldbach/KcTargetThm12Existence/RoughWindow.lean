import Conjectures.Goldbach.KcTargetThm12Existence.Cor28Elementary
import Conjectures.Goldbach.KcTargetThm12Existence.RoughWindowDefs
import Conjectures.Goldbach.KcTargetThm12Existence.PerronRefined
import Conjectures.Goldbach.KcTargetThm12Existence.PerronBudget
import Conjectures.Goldbach.KcTargetThm12Existence.DivisorWeightBound

/-! Adapt the Corollary 2.8 reduction from Goldbach-Proofs/goldbach-work at af0002313
to a fixed mark count, rough second coefficients, and a polylogarithmic Perron height. -/

noncomputable section

open scoped BigOperators
open Complex Finset Classical

namespace KcThm26.MinRed

open KcCor28 KcThm26

private theorem twisted_rough_block (N M₂ a' b' c' d' : ℕ) (z L C B t : ℝ) (A₀ A₁ : ℝ)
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
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℂ, α = fun m => if a' < m ∧ m ≤ b' then
      ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0 := ⟨_, rfl⟩
  obtain ⟨β', hβ'def⟩ : ∃ β' : ℕ → ℂ,
      β' = fun n => if c' < n ∧ n ≤ d' then β n * (n : ℂ) ^ (Complex.I * (t : ℂ)) else 0 := ⟨_, rfl⟩
  have hLC0 : (0 : ℝ) ≤ L ^ C := le_trans zero_le_one hLC
  have hαb : ∀ m, ‖α m‖ ≤ L ^ C := by
    intro m
    rw [hαdef]
    simp only
    by_cases hm : a' < m ∧ m ≤ b'
    · rw [if_pos hm, norm_mul, norm_cpow_It (by omega) t, mul_one]
      exact le_trans (norm_nu_cop_le (m = 1 ∨ z < (m.minFac : ℝ)) (Nat.Coprime m N) m) hLC
    · rw [if_neg hm, norm_zero]; exact hLC0
  have hβb : ∀ n, ‖β' n‖ ≤ L ^ C := by
    intro n
    rw [hβ'def]
    simp only
    by_cases hn : c' < n ∧ n ≤ d'
    · rw [if_pos hn, norm_mul, norm_cpow_It (by omega) t, mul_one]; exact hβ n
    · rw [if_neg hn, norm_zero]; exact hLC0
  have hαs : ∀ m, ¬ (a' < m ∧ m ≤ b' ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0 := by
    intro m hm
    rw [hαdef]
    simp only
    by_cases h1 : a' < m ∧ m ≤ b'
    · rw [if_pos h1]
      by_cases h2 : (m = 1 ∨ z < (m.minFac : ℝ))
      · rw [if_pos h2, if_neg (fun h3 => hm ⟨h1.1, h1.2, h2, h3⟩), mul_zero, zero_mul]
      · rw [if_neg h2, zero_mul, zero_mul]
    · rw [if_neg h1]
  have hβs' : ∀ n, ¬ (c' < n ∧ n ≤ d' ∧ Nat.Coprime n N) → β' n = 0 := by
    intro n hn
    rw [hβ'def]
    simp only
    by_cases h1 : c' < n ∧ n ≤ d'
    · rw [if_pos h1]
      have : β n = 0 := hβs n (fun h => hn ⟨h1.1, h1.2, h.2.2⟩)
      rw [this, zero_mul]
    · rw [if_neg h1]
  have hrough' : ∀ n ∈ Ioc c' d', β' n ≠ 0 → n = 1 ∨ z < (n.minFac : ℝ) := by
    intro n hn hn0
    apply hrough n
    intro h0
    exact hn0 (by simp [hβ'def, h0])
  refine le_of_eq_of_le (congrArg norm ?_) (hT26 α β' hαb hβb hαs hβs' hrough' (hd α hαdef))
  apply Finset.sum_congr rfl; intro m hm; apply Finset.sum_congr rfl; intro n hn
  rw [Finset.mem_Ioc] at hm hn
  rw [hαdef, hβ'def]
  simp only
  rw [if_pos hm, if_pos hn]
  ring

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

set_option maxHeartbeats 3000000 in
theorem window_of_rectangular {θ₂ ζ C E A₀ Alam ν : ℝ} {k : ℕ}
    (hZ : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)
    (hθ0 : 0 < θ₂) (hθ : θ₂ < 1 / 2) (hθζ : θ₂ < ζ) (hζ : ζ < 1)
    (hC : 0 < C) (hk1 : 1 ≤ k) (hA₀ : 0 < A₀)
    (hInput23 : CharacterEstimate23) (hInput25 : CharacterEstimate25)
    (h : FixedKRectangularBound θ₂ ζ C E A₀ Alam ν k) (hVL : VLowerStmt) :
    FixedKRoughWindowBound θ₂ ζ C E Alam ν k := by
  obtain ⟨β₀, hβ₀, hZ'⟩ := hZ
  obtain ⟨A₁, B₀, hA₁, hB₀, hB₀A, hB⟩ := h
  let Bout := max B₀ ((A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)))
  refine ⟨Bout, hB₀.trans (le_max_left _ _), ?_⟩
  intro δ η W σ τ hδ hδ2 hη4 hη2 hW hτ hA
  have hη : 0 < η := by linarith
  let A := E / 2 + σ / 2 - ν - τ
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hB B₀ le_rfl δ (η ^ 2 / 2) W σ hδ hδ2
    (by positivity) (by nlinarith) hW
  obtain ⟨N₂, h23⟩ := hInput23 β₀ hβ₀ hZ' A₀ A₁ θ₂ hA₀ hA₁ hθ0 hθ
  obtain ⟨N₃, h25⟩ := hInput25 β₀ hβ₀ hZ' δ (2 * k + 5) A₀ A₁ ζ
    hδ (by positivity) hA₀ hA₁ (by linarith) hζ
  obtain ⟨NV, hVlo⟩ := hVL ⟨β₀, hβ₀, hZ'⟩ θ₂ hθ0 hθ
  obtain ⟨PerrExp, _, hPer⟩ := KcSieveInterior.eventually_perron_budget (A := (k : ℝ) + A)
    (by change 0 ≤ A at hA; positivity) hτ
  obtain ⟨NP, hNP⟩ := Filter.eventually_atTop.mp hPer
  have hTrend : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hTrend' : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ N ∧ 1 ≤ Real.log (N : ℝ) ∧ 16 / η ≤ (N : ℝ) ^ δ := by
    filter_upwards [Filter.eventually_ge_atTop 3, hTrend.eventually_ge_atTop (1 : ℝ),
      hTrend'.eventually_ge_atTop (16 / η)] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp hev
  set K : ℕ := Nat.ceil (16 / η) with hKdef
  have hK16 : 16 / η ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : 0 < K := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 16 / η) hK16)
  let CB : ℝ := C₀ + 36 * (4 : ℝ) ^ k
  refine ⟨(K : ℝ) ^ 2 * CB, by unfold CB; positivity, max (max NV NP) (max (max N₁ N₂) (max N₃ N₄)), ?_⟩
  intro N hN' L z lam hlam1 hlamk hlam7 hlamSmall G M₁ M₂ hM₁ hM₂ hBox a b haM hbM u v hu hv β hβ hβrough c hc hcSq
  have hN := (le_max_right _ _).trans hN'
  have hNV := (le_max_left NV NP).trans ((le_max_left _ _).trans hN')
  have hNP' := (le_max_right NV NP).trans ((le_max_left _ _).trans hN')
  obtain ⟨e1, e2, e3⟩ := hN₄ N ((le_max_right N₃ N₄).trans ((le_max_right _ _).trans hN))
  have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0 := by
    intro n hn
    by_contra hne
    obtain ⟨hn1, hn2, hcop, _⟩ := hβrough n hne
    exact hn ⟨hn1, hn2, hcop⟩
  set F : ℕ → ℕ → ℂ := fun m n =>
    ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n)) with hF
  set g : ℕ → ℕ → ℂ := fun m n => if u ≤ m * n ∧ m * n ≤ v then F m n else 0 with hg
  have hS1 : (∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N then (1 : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
        β n * G c (N - m * n)) = ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂), g m n := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hcop : Nat.Coprime n N
    · by_cases hin : u ≤ m * n ∧ m * n ≤ v
      · rw [if_pos ⟨hcop, hin⟩]
        simp only [hg, hF, if_pos hin]
      · rw [if_neg (fun h => hin h.2)]
        simp only [hg, if_neg hin]
    · have h0 : β n = 0 := hβs n (fun h => hcop h.2.2)
      rw [if_neg (fun h => hcop h.1)]
      simp only [hg, hF, h0, zero_mul, mul_zero, ite_self]
  have hL1 : 1 ≤ L := e2
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlam1' : max B₀ ((A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6))) * Real.log L ≤ lam 1 := hlam1
  have hlam1pos : 0 ≤ lam 1 :=
    le_trans (mul_nonneg (le_trans (by norm_num) (le_trans hB₀ (le_max_left _ _))) hlogL) hlam1'
  have hmono := lam_nonneg_mono lam k hlam1pos hlam7
  have hPhyp : ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
      ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P₀ : ℝ, Real.exp (lam 1) / 2 ≤ P₀ → P₀ ≤ Real.exp (2 * lam 1) →
        ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
          ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime, χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
            P₀ * L ^ (-A₁) := by
    intro κ hκ hκ' _ χ hχ t ht P₀ hP1 hP2 u' v' hu' hv'
    have hP0 : 0 ≤ P₀ := le_trans (by positivity) hP1
    rcases lt_or_ge v' u' with hvu | huv
    · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
      positivity
    have hlamA : (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) * Real.log L ≤ lam 1 :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL) hlam1'
    have := h23 N (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hN)) e1 (lam 1) hlamA
      (le_trans (hmono k hk1 le_rfl).2.1 hlamk) κ hκ hκ' χ hχ t ht P₀ hP1 hP2 u' v' huv hu' hv'
    refine le_of_eq_of_le ?_ this
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : 0 < p := (Finset.mem_filter.mp hp).2.pos
    rw [cpow_It_exp p hp' t]
  have hB0 : 0 ≤ CB * (N : ℝ) * L ^ (-A) := by
    have : 0 ≤ L := le_trans zero_le_one e2
    positivity
  set h₁ : ℕ := (b - a) / K + 1 with hh₁
  set h₂ : ℕ := M₂ / K + 1 with hh₂
  have hblock : ∀ a' b' c' d' : ℕ, M₁ ≤ a' → b' ≤ 2 * M₁ → b' ≤ a' + h₁ → M₂ ≤ c' → d' ≤ 2 * M₂ →
      d' ≤ c' + h₂ → ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d', g m n‖ ≤
        CB * (N : ℝ) * L ^ (-A) := by
    intro a' b' c' d' ha1 hb1 hb2 hc1 hd1 hd2
    by_cases hgood : ∃ m ∈ Finset.Ioc a' b', ∃ n ∈ Finset.Ioc c' d', u ≤ m * n ∧ m * n ≤ v
    swap
    · push Not at hgood
      rw [Finset.sum_eq_zero, norm_zero]
      · exact hB0
      intro m hm
      apply Finset.sum_eq_zero
      intro n hn
      simp only [hg]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact absurd h2 (not_le.mpr (hgood m hm n hn h1))
    obtain ⟨m₀, hm₀, n₀, hn₀, hu₀, hv₀⟩ := hgood
    rw [Finset.mem_Ioc] at hm₀ hn₀
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast e1
    have hNpos : (0 : ℝ) < N := by linarith
    have hM₁r : 16 / η ≤ (M₁ : ℝ) := le_trans e3 hM₁
    have hM₂r : 16 / η ≤ (M₂ : ℝ) := le_trans e3 hM₂
    have e16 : η * (16 / η) = 16 := by field_simp
    have hηM₁ : 16 ≤ η * M₁ := by linarith only [mul_le_mul_of_nonneg_left hM₁r hη.le, e16]
    have hηM₂ : 16 ≤ η * M₂ := by linarith only [mul_le_mul_of_nonneg_left hM₂r hη.le, e16]
    have hM₁1 : 1 ≤ M₁ := by
      have : (1 : ℝ) ≤ M₁ := by nlinarith only [hηM₁, hη2, hη, (Nat.cast_nonneg M₁ : (0:ℝ) ≤ M₁)]
      exact_mod_cast this
    have hM₂1 : 1 ≤ M₂ := by
      have : (1 : ℝ) ≤ M₂ := by nlinarith only [hηM₂, hη2, hη, (Nat.cast_nonneg M₂ : (0:ℝ) ≤ M₂)]
      exact_mod_cast this
    have ha'r : (M₁ : ℝ) ≤ a' := by exact_mod_cast ha1
    have hc'r : (M₂ : ℝ) ≤ c' := by exact_mod_cast hc1
    have hKdiv : ∀ x : ℝ, 0 ≤ x → x / K ≤ η * x / 16 := by
      intro x hx
      calc x / K ≤ x / (16 / η) := div_le_div_of_nonneg_left hx (by positivity) hK16
        _ = η * x / 16 := by field_simp
    have hh₁r : (h₁ : ℝ) ≤ η * a' / 8 := by
      have hba : b - a ≤ M₁ := by omega
      have h1 : (((b - a) / K : ℕ) : ℝ) ≤ η * M₁ / 16 :=
        le_trans Nat.cast_div_le (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hba) (by positivity))
          (hKdiv _ (by positivity)))
      have : (h₁ : ℝ) = (((b - a) / K : ℕ) : ℝ) + 1 := by rw [hh₁]; push_cast; ring
      rw [this]; nlinarith only [h1, hηM₁, ha'r, hη]
    have hh₂r : (h₂ : ℝ) ≤ η * c' / 8 := by
      have h1 : ((M₂ / K : ℕ) : ℝ) ≤ η * M₂ / 16 := le_trans Nat.cast_div_le (hKdiv _ (by positivity))
      have : (h₂ : ℝ) = ((M₂ / K : ℕ) : ℝ) + 1 := by rw [hh₂]; push_cast; ring
      rw [this]; nlinarith only [h1, hηM₂, hc'r, hη]
    have hb'r : (b' : ℝ) ≤ a' * (1 + η / 8) := by
      have : (b' : ℝ) ≤ a' + h₁ := by exact_mod_cast hb2
      linarith only [this, hh₁r]
    have hd'r : (d' : ℝ) ≤ c' * (1 + η / 8) := by
      have : (d' : ℝ) ≤ c' + h₂ := by exact_mod_cast hd2
      linarith only [this, hh₂r]
    have hb'2 : b' ≤ 2 * a' := by omega
    have hd'2 : d' ≤ 2 * c' := by omega
    have hac_lt : a' * c' < v := lt_of_lt_of_le (Nat.mul_lt_mul'' hm₀.1 hn₀.1) hv₀
    have hvN : (v : ℝ) ≤ (1 - η) * N := hv
    have hacN : (a' : ℝ) * c' ≤ N := by
      have : ((a' * c' : ℕ) : ℝ) ≤ v := by exact_mod_cast hac_lt.le
      push_cast at this; linarith only [this, hvN, hη, hNpos, mul_nonneg hη.le hNpos.le]
    have ha'0 : (0 : ℝ) ≤ a' := by positivity
    have hc'0 : (0 : ℝ) ≤ c' := by positivity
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
      have h1 : η * N ≤ (a' : ℝ) * c' * (1 + η / 8) ^ 2 := le_trans hu (le_trans hm₀n₀ hbd)
      have h2 : (a' : ℝ) * c' * (1 + η / 8) ^ 2 ≤ (a' : ℝ) * c' * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have h3 : η * N / 2 * η ≤ η * N / 2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hη2]) (by positivity)
      have h4 : η ^ 2 / 2 * N = η * N / 2 * η := by ring
      linarith only [h1, h2, h3, h4]
    have hacv : (a' : ℝ) * c' ≤ (1 - η) * N := by
      have : ((a' * c' : ℕ) : ℝ) ≤ v := by exact_mod_cast hac_lt.le
      push_cast at this; linarith
    have hmnall : ∀ m ∈ Finset.Ioc a' b', ∀ n ∈ Finset.Ioc c' d', (m : ℝ) * n ≤ (1 - η ^ 2 / 2) * N := by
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
      have : (1 : ℝ) ≤ c' := le_trans (by exact_mod_cast hM₂1) hc'r
      nlinarith only [this, hacN, ha'0]
    have hc'N : (c' : ℝ) ≤ N := by
      have : (1 : ℝ) ≤ a' := le_trans (by exact_mod_cast hM₁1) ha'r
      nlinarith only [this, hacN, hc'0]
    have hδa' : (N : ℝ) ^ δ ≤ a' := le_trans hM₁ ha'r
    have hδc' : (N : ℝ) ^ δ ≤ c' := le_trans hM₂ hc'r
    have hu1 : 1 ≤ u := by
      have : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
      exact_mod_cast this
    have huv : u ≤ v := le_trans hu₀ hv₀
    have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    let T := L ^ (2 * PerrExp)
    let Δ := Nat.ceil ((N : ℝ) / L ^ PerrExp)
    have hPerT := hNP N hNP'
    obtain ⟨_, hΔ, hT, hTN, hBudget⟩ := hPerT
    have hvN' : (v : ℝ) ≤ N := by linarith only [hvN, mul_nonneg hη.le hNpos.le]
    have hvn : v ≤ N := by exact_mod_cast hvN'
    have hu4 : (N : ℝ) / 4 ≤ (u : ℝ) := by nlinarith only [hη4, hu, hNpos]
    have hsSub : Ioc a' b' ⊆ Ioc M₁ (2 * M₁) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Ioc.mpr ⟨ha1.trans_lt hm1, hm2.trans hb1⟩
    have hrSub : Ioc c' d' ⊆ Ioc M₂ (2 * M₂) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Ioc.mpr ⟨hc1.trans_lt hn1, hn2.trans hd1⟩
    have hVi := hVlo N hNV k lam ⟨(mul_le_mul_of_nonneg_right (hB₀.trans (le_max_left _ _)) hlogL).trans hlam1',
      hlamk, hlam7⟩
    have hV : ((1 : ℝ) / 2) ^ k ≤ Vmass N k lam := by
      have hh : ∏ _ : Fin k, ((1 : ℝ) / 2) ≤ Vmass N k lam :=
        Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hVi i)
      simpa using hh
    let WB := (4 : ℝ) ^ k * L ^ k
    have hWB : 0 ≤ WB := by dsimp [WB]; positivity
    have hD : ∀ m ∈ Ioc a' b', ∀ n ∈ Ioc c' d', ‖F m n‖ ≤ WB := by
      intro m hm n hn
      have hmn := hmnall m hm n hn
      have hlt : m * n < N := by
        have he : 0 < η ^ 2 / 2 * (N : ℝ) := by positivity
        have hreal : (m : ℝ) * n < N := by linarith only [hmn, he]
        exact_mod_cast hreal
      have hG : ‖G c (N - m * n)‖ ≤ WB :=
        norm_divisorWeight_le c hc (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) hV
      have hν := norm_nu_cop_le (m = 1 ∨ z < (m.minFac : ℝ)) (Nat.Coprime m N) m
      rw [hF, norm_mul, norm_mul (β n)]
      calc
        _ ≤ 1 * (1 * WB) := mul_le_mul hν (mul_le_mul (hβ n) hG (norm_nonneg _) zero_le_one)
            (by positivity) zero_le_one
        _ = _ := by ring
    let AB : ℝ := E / 2 + σ / 2 - ν
    let BB := C₀ * (N : ℝ) * L ^ (-AB)
    have hBB : 0 ≤ BB := by dsimp [BB]; positivity
    have hS : ∀ t : ℝ, |t| ≤ T → ‖∑ m ∈ Ioc a' b', ∑ n ∈ Ioc c' d',
        F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ BB := by
      intro t ht
      haveI : NeZero N := ⟨by omega⟩
      have hTr : |t| ≤ (N : ℝ) ^ ((2 : ℝ) * k + 5) := by
        refine ht.trans (hTN.trans ?_)
        nth_rw 1 [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega)
          (by
            have hkn : 0 ≤ (k : ℝ) := by positivity
            linarith only [hkn])
      refine twisted_rough_block N M₂ a' b' c' d' z L C BB t A₀ A₁ β G c hLC
        (fun n => (hβ n).trans hLC) hβs (fun n hn => (hβrough n hn).2.2.2) hc1 hd1
        (block_cond_d N a' b' z L δ A₀ A₁ t ((2 : ℝ) * k + 5)
          (h25 N (le_trans (le_max_left N₃ N₄) (le_trans (le_max_right _ _) hN)) e1)
          hL0 hδa' ha'N hb'2 (le_trans hM₁1 ha1) hTr) ?_
      intro α β' ha hb ha0 hb0 hRough hd
      have hfam : Family N k lam B₀ θ₂ :=
        ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL).trans hlam1', hlamk, hlam7⟩
      have hRang : Ranges N δ (η ^ 2 / 2) a' c' a' b' c' d' :=
        ⟨hδa', hδc', hηac, hacN, le_rfl, hb'2, le_rfl, hd'2, hmnall⟩
      exact hN₁ N ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN)) lam hfam hlamSmall
        a' c' a' b' c' d' hRang α β' ⟨ha, hb, ha0, hb0⟩ hRough hd hPhyp c hcSq
    obtain ⟨hKb, hErr⟩ := hBudget u v M₁ M₂ hu4 huv hvn hBox
    have hBP := KcSieveInterior.block_perron_refined (Δ := Δ) (by omega) (by omega) (by omega)
      hBox hΔ hu1 huv hvn (Ioc a' b') (Ioc c' d') hsSub hrSub F T hT BB WB hWB hS hD
    refine (le_of_eq_of_le rfl hBP).trans ?_
    calc _ ≤ L ^ τ * BB + WB * (36 * (N : ℝ) * L ^ (-((k : ℝ) + A))) :=
          (add_le_add (mul_le_mul_of_nonneg_right hKb hBB) (mul_le_mul_of_nonneg_left hErr hWB))
      _ = _ := by
        dsimp only [BB, WB, CB, AB, A]
        rw [← Real.rpow_natCast (x := L) k]
        have hp₁ : L ^ τ * L ^ (-(E / 2 + σ / 2 - ν)) = L ^ (-(E / 2 + σ / 2 - ν - τ)) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        have hp₂ : L ^ (k : ℝ) * L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ))) =
            L ^ (-(E / 2 + σ / 2 - ν - τ)) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        calc _ = C₀ * N * (L ^ τ * L ^ (-(E / 2 + σ / 2 - ν))) +
              (36 * (4 : ℝ) ^ k) * N * (L ^ (k : ℝ) *
                L ^ (-((k : ℝ) + (E / 2 + σ / 2 - ν - τ)))) := by ring
          _ = _ := by rw [hp₁, hp₂]; ring
  rw [hS1]
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hcut1 : b ≤ a + K * h₁ := by
    have := Nat.lt_mul_div_succ (b - a) hKpos
    rw [hh₁]; omega
  have hcut2 : 2 * M₂ ≤ M₂ + K * h₂ := by
    have := Nat.lt_mul_div_succ M₂ hKpos
    rw [hh₂]; omega
  rw [sum_Ioc_cut _ a b h₁ K hab hcut1]
  have hinner : ∀ m, ∑ n ∈ Finset.Ioc M₂ (2 * M₂), g m n = ∑ j ∈ Finset.range K,
      ∑ n ∈ Finset.Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun m => sum_Ioc_cut (g m) M₂ (2 * M₂) h₂ K (by omega) hcut2
  simp_rw [hinner]
  have hswap : ∀ i ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h₁)) (min b (a + (i + 1) * h₁)),
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n =
      ∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h₁)) (min b (a + (i + 1) * h₁)),
      ∑ n ∈ Finset.Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun i _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hpiece : ∀ (lo hi h i : ℕ), lo ≤ hi → lo ≤ min hi (lo + i * h) ∧ min hi (lo + (i + 1) * h) ≤ hi ∧
      min hi (lo + (i + 1) * h) ≤ min hi (lo + i * h) + h := by
    intro lo hi h i hlh
    refine ⟨le_min hlh (Nat.le_add_right _ _), min_le_left _ _, ?_⟩
    rcases le_total hi (lo + i * h) with h1 | h1
    · rw [min_eq_left h1]; omega
    · rw [min_eq_right h1]
      have : min hi (lo + (i + 1) * h) ≤ lo + (i + 1) * h := min_le_right _ _
      have e : lo + (i + 1) * h = lo + i * h + h := by ring
      omega
  calc _ ≤ ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, CB * (N : ℝ) * L ^ (-A) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
        obtain ⟨p1, p2, p3⟩ := hpiece a b h₁ i hab
        obtain ⟨q1, q2, q3⟩ := hpiece M₂ (2 * M₂) h₂ j (by omega)
        exact hblock _ _ _ _ (le_trans haM p1) (le_trans p2 hbM) p3 q1 q2 q3
    _ = (K : ℝ) ^ 2 * CB * (N : ℝ) * L ^ (-A) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := le_of_eq (by ring)


end KcThm26.MinRed
