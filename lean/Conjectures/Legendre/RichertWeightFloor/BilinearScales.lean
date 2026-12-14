import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.BilinearDyadic

section BilinearBasePart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

/-- Two power savings from the reciprocal phase of the second B-process. -/
def GoodOrder (τ μ ν : ℝ) (r : ℕ) : Prop :=
  let t := 1 - μ - 2 * ν
  let g := ((r : ℝ) * t - 1/2) / ((2 : ℝ) ^ r - 2)
  1/2 - μ + τ ≤ g ∧ 1/2 - μ + τ ≤ t / (2 : ℝ) ^ (r - 2) - g

/-- An admissible pair of lengths, measured at the reference point X. -/
def Good (τ X M N : ℝ) : Prop :=
  ∃ μ ν : ℝ, M = X ^ μ ∧ N = X ^ ν ∧ 0 ≤ μ ∧ 0 ≤ ν ∧
    μ ≤ 1/2 - τ ∧ ν ≤ 22/100 - τ ∧
    (ν ≤ 1/6 - τ ∨ μ + 2 * ν ≤ 3/4 - τ ∨
      ∃ r : ℕ, (r = 4 ∨ r = 5) ∧ GoodOrder τ μ ν r)

/-- Smoothed estimate for one convolution, uniform in the position and width
of the smoothing and in all pointwise admissible supports. -/
def SmoothBound (τ ε : ℝ) (J : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧
    ∀ (X x y : ℝ) (edge : ℕ) (f g : ArithmeticFunction ℝ),
      X₀ ≤ X → X/2 ≤ x → x ≤ 2*X → X/2 ≤ edge → (edge : ℝ) ≤ 2*X →
      x ^ ((1:ℝ)/2 - ε) ≤ y → y ≤ x ^ ((1:ℝ)/2) →
      (∀ m : ℕ, |f m| ≤ (m.divisors.card : ℝ) ^ J) →
      (∀ m : ℕ, |g m| ≤ (m.divisors.card : ℝ) ^ J) →
      (∀ m k : ℕ, f m ≠ 0 → g k ≠ 0 → Good τ X m k) →
      |∑ d ∈ Ioc 0 edge,
        (f*g) d * remA (fWeight (⌈4 / ε⌉₊ + 4) x y) ⌊x⌋₊ d (y / 2)| ≤
          C * y * x ^ (-δ)

end
end LegendreFloor.Bilinear

end BilinearBasePart

section BilinearBlockReductionPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

/-- The normalized reciprocal-phase derivative bound at scales `K` and `Y`. -/
def inverseBlockFactor (r : ℕ) (K Y : ℝ) : ℝ :=
  1 + Y * (K / Y ^ (r - 1)) ^ (1 / ((2 : ℝ) ^ r - 2)) +
    Y ^ (1 - (2 : ℝ) ^ ((2 : ℝ) - r)) * (K / Y ^ (r - 1)) ^ (-(1 / ((2 : ℝ) ^ r - 2)))

theorem one_le_inverseBlockFactor (r : ℕ) {K Y : ℝ} (hK : 0 ≤ K) (hY : 0 ≤ Y) :
    1 ≤ inverseBlockFactor r K Y := by
  unfold inverseBlockFactor
  have ha : 0 ≤ Y * (K / Y ^ (r - 1)) ^ (1 / ((2 : ℝ) ^ r - 2)) := by positivity
  have hb : 0 ≤ Y ^ (1 - (2 : ℝ) ^ ((2 : ℝ) - r)) *
      (K / Y ^ (r - 1)) ^ (-(1 / ((2 : ℝ) ^ r - 2))) := by positivity
  linarith only [ha, hb]

/-- A square-root phase bound uniform in the first Poisson index. -/
def SqrtBlockBound (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (c α Y : ℝ) (K J : ℕ), 0 < c → 1 ≤ K → K < J → J ≤ 2 * K →
      10 ≤ Y → Y ^ 2 / 5 ≤ c / (K : ℝ) → c / (K : ℝ) ≤ 5 * Y ^ 2 →
      ‖∑ k ∈ Ioc K J, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
        C * (Real.sqrt ((K : ℝ) / Y) * inverseBlockFactor r (K : ℝ) Y +
          (Real.log (2 + Y) + 1))

/-- The first Poisson expansion with a separate initial-sum bound for each index. -/
def LiuBlockOfSqrt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (M q K K₁ : ℕ) (ξ α : ℝ), 2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
      let Y := ξ / ((q : ℝ) * (M : ℝ))
      let T := (K : ℝ) * ξ / (q : ℝ)
      10 ≤ Y → (M : ℝ) ^ (11 / 10 : ℝ) ≤ T →
      ∀ U : ℕ → ℝ,
        (∀ ℓ ∈ Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊,
          ∀ j ∈ Ioc K K₁, ‖∑ k ∈ Ioc K j,
            eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ))‖ ≤ U ℓ) →
        ‖∑ k ∈ Ioc K K₁,
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
        C * (Real.sqrt ((M : ℝ) ^ 3 / T) *
          (∑ ℓ ∈ Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊, U ℓ) + (K : ℝ) / (M : ℝ))

theorem liu_block_of_sqrt (hL3p : Lemma3PoissonProp) : LiuBlockOfSqrt := by
  obtain ⟨Cp, hCppos, hLp⟩ := hL3p (1 / 10) (by norm_num)
  refine ⟨2 * Cp, by positivity, ?_⟩
  intro M q K K₁ ξ α hM hq hK hKK₁ hK₁2 R T hR hTge U hU
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hRpos : 0 < R := by linarith only [hR]
  have hξ : 0 < ξ := by
    have hqM : 0 < (q : ℝ) * (M : ℝ) := by positivity
    exact (div_pos_iff_of_pos_right hqM).mp hRpos
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTge' : (M : ℝ) ^ (1 + (1 : ℝ) / 10) ≤ T := by convert hTge using 2; norm_num
  obtain ⟨b, hb_bound, hb_lip, hb_approx⟩ := hLp (M : ℝ) T hM2 hTge'
  let Lset := Finset.Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊
  let approx (k : ℕ) : ℂ :=
    ((Real.sqrt ((M : ℝ) ^ 3 / T) : ℝ) : ℂ) *
      ∑ ℓ ∈ Lset, b ((k : ℝ) * ξ / (q : ℝ)) ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ))))
  have hmem_Ioc : ∀ k ∈ Finset.Ioc K K₁, (k : ℝ) * ξ / (q : ℝ) ∈ Set.Ioc T (2 * T) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    have hk1 : (K : ℝ) < (k : ℝ) := by exact_mod_cast h1
    have hk2 : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (h2.trans hK₁2)
    refine ⟨by dsimp [T]; gcongr, ?_⟩
    dsimp [T]; calc (k : ℝ) * ξ / (q : ℝ) ≤ (2 * (K : ℝ)) * ξ / (q : ℝ) := by gcongr
      _ = 2 * ((K : ℝ) * ξ / (q : ℝ)) := by ring
  have hsplit_err : ‖∑ k ∈ Finset.Ioc K K₁,
      eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      ‖∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k‖ + Cp * ((K : ℝ) / (M : ℝ)) := by
    have hdiff : (∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))) -
        (∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k) =
        ∑ k ∈ Finset.Ioc K K₁,
          eC (-α * (k : ℝ)) *
            (phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)) - approx k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have herr : ‖∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) *
          (phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)) - approx k)‖ ≤
        Cp * ((K : ℝ) / (M : ℝ)) := by
      calc _ ≤ ∑ k ∈ Finset.Ioc K K₁,
            ‖eC (-α * (k : ℝ)) *
              (phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)) - approx k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ioc K K₁, (Cp / (M : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, norm_eC, one_mul]
            exact hb_approx _ (hmem_Ioc k hk)
        _ = ((K₁ - K : ℕ) : ℝ) * (Cp / (M : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (Cp / (M : ℝ)) := by
            gcongr; exact_mod_cast (show K₁ - K ≤ K by omega)
        _ = Cp * ((K : ℝ) / (M : ℝ)) := by ring
    have htri := norm_le_norm_add_norm_sub'
      (∑ k ∈ Finset.Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ)))
      (∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k)
    rw [hdiff] at htri
    linarith
  have hmain_swap : (∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k) =
      ((Real.sqrt ((M : ℝ) ^ 3 / T) : ℝ) : ℂ) *
        ∑ ℓ ∈ Lset, ∑ k ∈ Finset.Ioc K K₁,
          b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
            eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ)) := by
    dsimp [approx]
    simp_rw [← mul_assoc, mul_comm (eC _), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun k _ => ?_
    have harg : 2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ))) + (-α * (k : ℝ)) =
        2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ) := by
      have : (ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ)) = ((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ) := by ring
      rw [this]; ring
    calc eC (-α * (k : ℝ)) *
          (b ((k : ℝ) * ξ / (q : ℝ)) ℓ * eC (2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ)))))
        = b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
          (eC (2 * Real.sqrt ((ℓ : ℝ) * ((k : ℝ) * ξ / (q : ℝ)))) * eC (-α * (k : ℝ))) := by ring
      _ = b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
          eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ)) := by
          rw [← eC_add, harg]
  have hinner_ell : ∀ ℓ ∈ Lset,
      ‖∑ k ∈ Finset.Ioc K K₁,
        b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
          eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ))‖ ≤
      (2 * Cp) * U ℓ := by
    intro ℓ hℓ
    let c : ℝ := (ℓ : ℝ) * ξ / (q : ℝ)
    have hUpos : 0 ≤ U ℓ := (norm_nonneg _).trans (hU ℓ hℓ K₁ (mem_Ioc.mpr ⟨hKK₁, le_rfl⟩))
    have habel := abel_summation_Ioc hKK₁
      (f := fun k => b ((k : ℝ) * ξ / (q : ℝ)) ℓ)
      (g := fun k => eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ)))
      (M_f := Cp) (D_f := Cp / (K : ℝ)) (B_g := U ℓ)
      hCppos.le (by positivity) hUpos
      (hb_bound _ (hmem_Ioc K₁ (Finset.mem_Ioc.mpr ⟨hKK₁, le_rfl⟩)) ℓ hℓ)
      (fun k hk => by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        have ht1 := hmem_Ioc k (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have ht2 := hmem_Ioc (k + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hle12 : (k : ℝ) * ξ / (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ξ / (q : ℝ) := by
          gcongr; exact_mod_cast Nat.le_succ k
        have hlip := hb_lip ℓ hℓ _ _ ht1.1 hle12 ht2.2
        refine hlip.trans_eq ?_
        dsimp [T]; push_cast; field_simp [hqpos.ne', hKpos.ne', hξ.ne']; ring)
      (fun j hj => hU ℓ hℓ j hj)
    have hpref : Cp + ((K₁ - K : ℕ) : ℝ) * (Cp / (K : ℝ)) ≤ 2 * Cp := by
      have hKdiff : ((K₁ - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show K₁ - K ≤ K by omega)
      calc Cp + ((K₁ - K : ℕ) : ℝ) * (Cp / (K : ℝ))
          ≤ Cp + (K : ℝ) * (Cp / (K : ℝ)) := by gcongr
        _ = 2 * Cp := by field_simp [hKpos.ne']; ring
    exact habel.trans (mul_le_mul_of_nonneg_right hpref hUpos)
  have hmain_bound : ‖∑ k ∈ Finset.Ioc K K₁, eC (-α * (k : ℝ)) * approx k‖ ≤
      (2 * Cp) * (Real.sqrt ((M : ℝ) ^ 3 / T) * ∑ ℓ ∈ Lset, U ℓ) := by
    rw [hmain_swap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt ((M : ℝ) ^ 3 / T) *
          ∑ ℓ ∈ Lset, ‖∑ k ∈ Finset.Ioc K K₁,
            b ((k : ℝ) * ξ / (q : ℝ)) ℓ *
              eC (2 * Real.sqrt (((ℓ : ℝ) * ξ / (q : ℝ)) * (k : ℝ)) - α * (k : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt ((M : ℝ) ^ 3 / T) * ∑ ℓ ∈ Lset, (2 * Cp) * U ℓ :=
        mul_le_mul_of_nonneg_left (sum_le_sum hinner_ell) (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_sum]; ring
  change _ ≤ (2 * Cp) * (Real.sqrt ((M : ℝ) ^ 3 / T) * (∑ ℓ ∈ Lset, U ℓ) + (K : ℝ) / (M : ℝ))
  exact hsplit_err.trans ((add_le_add hmain_bound
    (mul_le_mul_of_nonneg_right (by linarith only [hCppos] : Cp ≤ 2 * Cp) (by positivity))).trans_eq
    (by ring))

theorem poissonIndex_scale {M q K ℓ : ℕ} {ξ : ℝ} (hMpos : (0 : ℝ) < M)
    (hqpos : (0 : ℝ) < q) (hKpos : (0 : ℝ) < K) (hξ : 0 < ξ)
    (hℓ : ℓ ∈ Ioc ⌊((K : ℝ) * ξ / (q : ℝ)) / (5 * (M : ℝ) ^ 2)⌋₊
      ⌊5 * ((K : ℝ) * ξ / (q : ℝ)) / (M : ℝ) ^ 2⌋₊) :
    let R := ξ / ((q : ℝ) * (M : ℝ))
    let c := (ℓ : ℝ) * ξ / (q : ℝ)
    0 < c ∧ R ^ 2 / 5 ≤ c / (K : ℝ) ∧ c / (K : ℝ) ≤ 5 * R ^ 2 := by
  intro R c
  let T := (K : ℝ) * ξ / (q : ℝ)
  have hTpos : 0 < T := by dsimp [T]; positivity
  change ℓ ∈ Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊ at hℓ
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Ioc.mp hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ_lb : T / (5 * (M : ℝ) ^ 2) < (ℓ : ℝ) := by
    have h1 : T / (5 * (M : ℝ) ^ 2) < (⌊T / (5 * (M : ℝ) ^ 2)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (⌊T / (5 * (M : ℝ) ^ 2)⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by
      exact_mod_cast (show ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ + 1 ≤ ℓ by omega)
    linarith
  have hℓ_ub : (ℓ : ℝ) ≤ 5 * T / (M : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hℓ2).trans (Nat.floor_le (by positivity))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hscale_lo : R ^ 2 / 5 ≤ c / (K : ℝ) := by
    calc
      R ^ 2 / 5 = (T / (5 * (M : ℝ) ^ 2)) * ξ / (q : ℝ) / (K : ℝ) := by
        dsimp [R, T]
        field_simp [hqpos.ne', hKpos.ne', hMpos.ne']
      _ ≤ (ℓ : ℝ) * ξ / (q : ℝ) / (K : ℝ) := by gcongr
  have hscale_hi : c / (K : ℝ) ≤ 5 * R ^ 2 := by
    calc
      c / (K : ℝ) ≤ (5 * T / (M : ℝ) ^ 2) * ξ / (q : ℝ) / (K : ℝ) := by
        dsimp [c]
        gcongr
      _ = 5 * R ^ 2 := by
        dsimp [R, T]
        field_simp [hqpos.ne', hKpos.ne', hMpos.ne']
  exact ⟨hc_pos, hscale_lo, hscale_hi⟩

theorem poissonIndex_mass {M q K : ℕ} {ξ : ℝ} (hMpos : (0 : ℝ) < M)
    (hqpos : (0 : ℝ) < q) (hKpos : (0 : ℝ) < K) (hξ : 0 < ξ) :
    let R := ξ / ((q : ℝ) * (M : ℝ))
    let T := (K : ℝ) * ξ / (q : ℝ)
    let Lset := Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊
    Real.sqrt ((M : ℝ) ^ 3 / T) * (Lset.card : ℝ) ≤ 5 * Real.sqrt ((K : ℝ) * R) := by
  intro R T Lset
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hLcard : (Lset.card : ℝ) ≤ 5 * T / (M : ℝ) ^ 2 := by
    have h1 : Lset.card ≤ ⌊5 * T / (M : ℝ) ^ 2⌋₊ := by
      dsimp [Lset]; rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hsqrt_L : Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2) =
      5 * Real.sqrt ((K : ℝ) * R) := by
    have hKR : (K : ℝ) * R = T / (M : ℝ) := by dsimp [T, R]; field_simp [hqpos.ne', hMpos.ne']
    have hsq : Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2) = 5 * Real.sqrt ((K : ℝ) * R) := by
      rw [hKR]
      have h1 : Real.sqrt ((M : ℝ) ^ 3 / T) * (5 * T / (M : ℝ) ^ 2) =
          5 * Real.sqrt (((M : ℝ) ^ 3 / T) * (T / (M : ℝ) ^ 2) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
      rw [h1]
      congr 2; field_simp [hMpos.ne', hTpos.ne']
    exact hsq
  exact (mul_le_mul_of_nonneg_left hLcard (Real.sqrt_nonneg _)).trans_eq hsqrt_L

/-- The dyadic block estimate from the first Poisson expansion and the square-root phase bound. -/
theorem dyadic_U_block_bound_of_sqrt (hL3p : Lemma3PoissonProp) (r : ℕ)
    (hSqrt : SqrtBlockBound r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M q K K₁ : ℕ) (ξ α : ℝ), 2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
        let Y := ξ / ((q : ℝ) * (M : ℝ))
        10 ≤ Y → (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (K : ℝ) * ξ / (q : ℝ) →
        ‖∑ k ∈ Ioc K K₁,
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
        C * ((K : ℝ) * inverseBlockFactor r (K : ℝ) Y +
          Real.sqrt ((K : ℝ) * Y) * (Real.log (2 + Y) + 1) + (K : ℝ) / (M : ℝ)) := by
  obtain ⟨Cp, hCppos, hLp⟩ := liu_block_of_sqrt hL3p
  obtain ⟨Cs, hCspos, hS⟩ := hSqrt
  let C : ℝ := Cp * max (5 * Cs) 1
  refine ⟨C, mul_pos hCppos (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro M q K K₁ ξ α hM hq hK hKK₁ hK₁2 R hR hTge
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hRpos : 0 < R := by linarith only [hR]
  have hξ : 0 < ξ := (div_pos_iff_of_pos_right (mul_pos hqpos hMpos)).mp hRpos
  let T : ℝ := (K : ℝ) * ξ / (q : ℝ)
  let Lset := Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊
  let F := inverseBlockFactor r (K : ℝ) R
  let A := Real.log (2 + R) + 1
  have hF0 : 0 ≤ F := zero_le_one.trans (one_le_inverseBlockFactor r hKpos.le hRpos.le)
  have hA0 : 0 ≤ A := by
    have h := Real.log_nonneg (by linarith only [hR] : (1 : ℝ) ≤ 2 + R)
    dsimp [A]; linarith only [h]
  let B := Real.sqrt ((K : ℝ) / R) * F + A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hP := hLp M q K K₁ ξ α hM hq hK hKK₁ hK₁2 hR hTge (fun _ => Cs * B)
    (by
      intro ℓ hℓ j hj
      obtain ⟨hc, hlo, hhi⟩ := poissonIndex_scale hMpos hqpos hKpos hξ hℓ
      exact hS _ α R K j hc hK (mem_Ioc.mp hj).1 ((mem_Ioc.mp hj).2.trans hK₁2) hR hlo hhi)
  change _ ≤ Cp * (Real.sqrt ((M : ℝ) ^ 3 / T) * (∑ _ℓ ∈ Lset, Cs * B) + (K : ℝ) / M) at hP
  have hsqrt_prod : Real.sqrt ((K : ℝ) * R) * Real.sqrt ((K : ℝ) / R) = (K : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (K : ℝ) * R * ((K : ℝ) / R) = (K : ℝ) ^ 2 := by field_simp [hRpos.ne']
    rw [heq, Real.sqrt_sq hKpos.le]
  have hmain : Real.sqrt ((M : ℝ) ^ 3 / T) * (∑ _ℓ ∈ Lset, Cs * B) ≤
      (5 * Cs) * ((K : ℝ) * F + Real.sqrt ((K : ℝ) * R) * A) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    calc
      _ ≤ (5 * Real.sqrt ((K : ℝ) * R)) * (Cs * B) :=
        mul_le_mul_of_nonneg_right (poissonIndex_mass hMpos hqpos hKpos hξ) (by positivity)
      _ = _ := by
        dsimp only [B]
        linear_combination 5 * Cs * F * hsqrt_prod
  change _ ≤ C * ((K : ℝ) * F + Real.sqrt ((K : ℝ) * R) * A + (K : ℝ) / M)
  apply hP.trans
  dsimp only [C]
  rw [mul_assoc Cp]
  apply mul_le_mul_of_nonneg_left _ hCppos.le
  rw [mul_add (max (5 * Cs) 1)]
  exact add_le_add (hmain.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

end

end LegendreFloor.Bilinear

end BilinearBlockReductionPart

section BilinearBlockScalePart

namespace LegendreFloor.Bilinear

noncomputable section

theorem inverseBlockFactor_fourth (K Y : ℝ) :
    inverseBlockFactor 4 K Y =
      1 + Y * (K / Y ^ 3) ^ (1 / 14 : ℝ) + Y ^ (3 / 4 : ℝ) * (K / Y ^ 3) ^ (-(1 / 14 : ℝ)) := by
  unfold inverseBlockFactor
  rw [show (2 : ℝ) - (4 : ℕ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
    Real.rpow_two]
  norm_num

theorem inverseBlockFactor_fifth (K Y : ℝ) :
    inverseBlockFactor 5 K Y =
      1 + Y * (K / Y ^ 4) ^ (1 / 30 : ℝ) + Y ^ (7 / 8 : ℝ) * (K / Y ^ 4) ^ (-(1 / 30 : ℝ)) := by
  unfold inverseBlockFactor
  rw [show (2 : ℝ) - (5 : ℕ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
  norm_num

private theorem inverseFactor_monomial {K Y : ℝ} (hK : 0 ≤ K) (hY : 0 < Y)
    (n : ℕ) (a b : ℝ) :
    Y ^ a * (K / Y ^ n) ^ b = K ^ b * Y ^ (a - (n : ℝ) * b) := by
  rw [Real.div_rpow hK (by positivity), ← Real.rpow_natCast Y n, ← Real.rpow_mul hY.le,
    div_eq_mul_inv, ← Real.rpow_neg hY.le, mul_left_comm, ← Real.rpow_add hY, sub_eq_add_neg]

private theorem rpow_le_nine_mul_rpow {U Y a : ℝ} (hU : 0 ≤ U) (hY : 0 ≤ Y)
    (hUY : U ≤ 3 * Y) (ha : 0 ≤ a) (ha₂ : a ≤ 2) : U ^ a ≤ 9 * Y ^ a := by
  calc
    U ^ a ≤ (3 * Y) ^ a := Real.rpow_le_rpow hU hUY ha
    _ = (3 : ℝ) ^ a * Y ^ a := Real.mul_rpow (by norm_num) hY
    _ ≤ 9 * Y ^ a := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ha₂

private theorem inverseFactor_scale {K U Y a b : ℝ} (n : ℕ) (hK : 0 ≤ K) (hU : 0 < U)
    (hY : 0 < Y) (hUY : U ≤ 3 * Y) (ha : 0 ≤ a - (n : ℝ) * b)
    (ha₂ : a - (n : ℝ) * b ≤ 2) :
    U ^ a * (K / U ^ n) ^ b ≤ 9 * (Y ^ a * (K / Y ^ n) ^ b) := by
  rw [inverseFactor_monomial hK hU, inverseFactor_monomial hK hY, mul_left_comm (9 : ℝ)]
  exact mul_le_mul_of_nonneg_left (rpow_le_nine_mul_rpow hU.le hY.le hUY ha ha₂) (by positivity)

theorem inverseBlockFactor_le_of_le_mul {r : ℕ} (hr : r = 4 ∨ r = 5) {K U Y : ℝ}
    (hK : 0 ≤ K) (hU : 0 < U) (hY : 0 < Y) (hUY : U ≤ 3 * Y) :
    inverseBlockFactor r K U ≤ 9 * inverseBlockFactor r K Y := by
  rcases hr with rfl | rfl
  · simp only [inverseBlockFactor_fourth]
    have h₁ := inverseFactor_scale (a := 1) (b := 1 / 14) 3 hK hU hY hUY
      (by norm_num) (by norm_num)
    have h₂ := inverseFactor_scale (a := 3 / 4) (b := -(1 / 14)) 3 hK hU hY hUY
      (by norm_num) (by norm_num)
    simp only [Real.rpow_one] at h₁
    linarith only [h₁, h₂]
  · simp only [inverseBlockFactor_fifth]
    have h₁ := inverseFactor_scale (a := 1) (b := 1 / 30) 4 hK hU hY hUY
      (by norm_num) (by norm_num)
    have h₂ := inverseFactor_scale (a := 7 / 8) (b := -(1 / 30)) 4 hK hU hY hUY
      (by norm_num) (by norm_num)
    simp only [Real.rpow_one] at h₁
    linarith only [h₁, h₂]

theorem reciprocalScale_eq {c K U : ℝ} (hc : c = K * U ^ 2) (hU : 0 < U)
    {r : ℕ} (hr : r = 4 ∨ r = 5) :
    c / U ^ (r + 1) = K / U ^ (r - 1) := by
  rcases hr with rfl | rfl <;> rw [hc] <;> norm_num <;>
    field_simp [hU.ne']

/-- Comparison of the local square-root phase scales with the dyadic scale. -/
theorem sqrtBlock_scales {c K Y : ℝ} (hc : 0 < c) (hK : 0 < K) (hY : 10 ≤ Y)
    (hlo : Y ^ 2 / 5 ≤ c / K) (hhi : c / K ≤ 5 * Y ^ 2) :
    let U := Real.sqrt c / Real.sqrt K
    2 ≤ U ∧ U ≤ 3 * Y ∧ c = K * U ^ 2 ∧
      Real.sqrt (K / U) ≤ 2 * Real.sqrt (K / Y) ∧
      Real.log (2 + U) + 1 ≤ 3 * (Real.log (2 + Y) + 1) := by
  intro U
  have hU : 0 < U := by dsimp [U]; positivity
  have hY₀ : 0 < Y := by linarith only [hY]
  have hsq : U ^ 2 = c / K := by
    dsimp [U]
    rw [div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hK.le]
  have hUlo : Y / 3 ≤ U := by
    have h₁ : (Y / 3) ^ 2 ≤ U ^ 2 := by
      rw [hsq]
      nlinarith only [hlo, sq_nonneg Y]
    nlinarith only [h₁, hY₀, hU, sq_nonneg (U - Y / 3)]
  have hUhi : U ≤ 3 * Y := by
    have h₁ : U ^ 2 ≤ (3 * Y) ^ 2 := by
      rw [hsq]
      nlinarith only [hhi, sq_nonneg Y]
    nlinarith only [h₁, hY₀, hU, sq_nonneg (U - 3 * Y)]
  have hcsq : c = K * U ^ 2 := by rw [hsq]; field_simp
  refine ⟨by linarith only [hY, hUlo], hUhi, hcsq, ?_, ?_⟩
  · have hdiv : K / U ≤ 4 * (K / Y) := by
      calc
        K / U ≤ K / (Y / 3) := div_le_div_of_nonneg_left hK.le (by positivity) hUlo
        _ = 3 * (K / Y) := by field_simp
        _ ≤ 4 * (K / Y) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      Real.sqrt (K / U) ≤ Real.sqrt (4 * (K / Y)) := Real.sqrt_le_sqrt hdiv
      _ = 2 * Real.sqrt (K / Y) := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  · have hl₀ : 0 ≤ Real.log (2 + Y) := Real.log_nonneg (by linarith only [hY])
    have h₃ : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      norm_num at h
      exact h
    have hl := Real.log_le_log (show 0 < 2 + U by positivity)
      (show 2 + U ≤ 3 * (2 + Y) by linarith only [hUhi])
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity)] at hl
    linarith only [hl, hl₀, h₃]

end

end LegendreFloor.Bilinear

end BilinearBlockScalePart

section BilinearSupportPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

def DyadicBound (τ ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧
    ∀ (x y : ℝ) (M N : ℕ) (a b : ℕ → ℝ),
      X₀ ≤ x → x ^ ((1 : ℝ)/2 - ε) ≤ y → y ≤ x ^ ((1 : ℝ)/2) →
      1 ≤ M → 1 ≤ N → Good τ x M N →
      (∀ m, |a m| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        a m * b n * remA (fWeight (⌈4 / ε⌉₊ + 4) x y) ⌊x⌋₊ (m * n) (y / 2)| ≤
      C * y * x ^ (-δ)

private lemma dyadic_exponent {τ X x M m μ : ℝ}
    (hx : 1 < x) (hxτ : 4 ≤ x ^ (τ/16)) (hX : X/2 ≤ x) (hxX : x ≤ 2*X)
    (hM : 1 ≤ M) (hMm : M ≤ m) (hmM : m ≤ 2*M)
    (he : m = X ^ μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ u : ℝ, M = x ^ u ∧ 0 ≤ u ∧ u ≤ μ + τ/16 ∧ μ ≤ u + τ/16 := by
  have hxp : 0 < x := by linarith
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := by linarith
  have htwo : (2 : ℝ) ^ μ ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hμ1
  refine ⟨Real.logb x M, (Real.rpow_logb hxp hx.ne' hMp).symm, Real.logb_nonneg hx hM, ?_, ?_⟩
  · rw [← Real.rpow_le_rpow_left_iff hx, Real.rpow_logb hxp hx.ne' hMp,
      Real.rpow_add hxp, mul_comm]
    calc
      M ≤ X ^ μ := hMm.trans_eq he
      _ ≤ (2*x) ^ μ := Real.rpow_le_rpow hXp.le (by linarith) hμ0
      _ = (2 : ℝ)^μ * x^μ := Real.mul_rpow (by norm_num) hxp.le
      _ ≤ x ^ (τ / 16) * x ^ μ := by gcongr; linarith
  · rw [← Real.rpow_le_rpow_left_iff hx, Real.rpow_add hxp, Real.rpow_logb hxp hx.ne' hMp]
    calc
      x ^ μ ≤ (2*X) ^ μ := Real.rpow_le_rpow hxp.le hxX hμ0
      _ = (2 : ℝ)^μ * X^μ := Real.mul_rpow (by norm_num) hXp.le
      _ ≤ 2 * (2*M) := by rw [← he]; gcongr; linarith
      _ = M * 4 := by ring
      _ ≤ M * x ^ (τ/16) := by gcongr

lemma good_at_dyadic {τ X x M N m n : ℝ} (hτ : 0 < τ)
    (hx : 1 < x) (hxτ : 4 ≤ x ^ (τ/16)) (hX : X/2 ≤ x) (hxX : x ≤ 2*X)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMm : M ≤ m) (hmM : m ≤ 2*M)
    (hNn : N ≤ n) (hnN : n ≤ 2*N) (h : Good τ X m n) : Good (τ/2) x M N := by
  obtain ⟨μ, ν, he, hf, hμ, hν, hμ', hν', hshape⟩ := h
  obtain ⟨u, hu, hu0, hu1, hu2⟩ :=
    dyadic_exponent hx hxτ hX hxX hM hMm hmM he hμ (by linarith)
  obtain ⟨v, hv, hv0, hv1, hv2⟩ :=
    dyadic_exponent hx hxτ hX hxX hN hNn hnN hf hν (by linarith)
  refine ⟨u, v, hu, hv, hu0, hv0, by linarith, by linarith, ?_⟩
  rcases hshape with ha | hb | ⟨r, hr, ho⟩
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · refine Or.inr (Or.inr ⟨r, hr, ?_⟩)
    rcases hr with rfl | rfl <;> norm_num [GoodOrder] at ho ⊢ <;> constructor <;> linarith

end
end LegendreFloor.Bilinear

end BilinearSupportPart

section BilinearScalesPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

/-- The phase estimate after applying the optimal reciprocal derivative order.
The factor 1000 encompasses all elementary growth and logarithmic bounds. -/
def WideBlock (Cb : ℝ) : Prop :=
  ∀ {τ ε μ ν x : ℝ} {r : ℕ}, (r = 4 ∨ r = 5) →
    0 < ε → 50 * ε ≤ τ → τ < 1/1000 → 16 ≤ x →
    μ ≤ 1/2 - τ → ν ≤ 22/100 - τ → 3/4 - τ ≤ μ + 2*ν → GoodOrder τ μ ν r →
    ∀ (M q K K₁ : ℕ) (ξ α : ℝ), (M : ℝ) = x ^ μ →
      2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2*K →
      (K : ℝ) ≤ x ^ (μ + 2 * ν - 1/2 + 2*ε) →
      ξ / ((q : ℝ) * (M : ℝ)) ≤ x ^ (1 - μ - 2*ν) →
      10 ≤ ξ / ((q : ℝ) * (M : ℝ)) →
      (M : ℝ) ^ ((11 : ℝ) / 10) ≤ (K : ℝ) * ξ / (q : ℝ) →
      ‖∑ k ∈ Ioc K K₁, eC (-α * (k : ℝ)) *
        phiSumBR (phiOrderBR (1/10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      Cb * (1000 * x ^ (μ - ε))

lemma product_pow {x M N μ ν : ℝ} (hx : 0 < x) (hm : M = x ^ μ) (hn : N = x ^ ν) :
    M * N ^ 2 = x ^ (μ + 2*ν) := by
  rw [hm, hn, ← Real.rpow_natCast (x ^ ν) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

lemma frequency_scales {τ ε μ ν x ξ M N : ℝ}
    (hε : 0 < ε) (hτ : 50 * ε ≤ τ) (hτ1 : τ < 1/1000)
    (hx : 16 ≤ x) (hxη : (1000 : ℝ) ≤ x ^ (ε / 20)) (hξ : x / 2 ≤ ξ)
    (hm : M = x ^ μ) (hn : N = x ^ ν) (hμ : μ ≤ 1/2 - τ) (hν : ν ≤ 22/100 - τ) :
    80 * (M * N ^ 2) ≤ x ∧ M ^ ((11 : ℝ) / 10) ≤ (2 / 3) * (ξ / (4 * N ^ 2)) := by
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hnp : 0 < N := hn.symm ▸ Real.rpow_pos_of_pos hxp _
  have haux : ∀ a : ℝ, a ≤ 1 - ε/20 → 80 * x ^ a ≤ x := by
    intro a ha
    calc
      80 * x ^ a ≤ x ^ (ε/20) * x ^ a := by gcongr; linarith only [hxη]
      _ = x ^ (ε/20+a) := (Real.rpow_add hxp _ _).symm
      _ ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show ε/20+a ≤ 1 by linarith)
  refine ⟨by rw [product_pow hxp hm hn]; exact haux _ (by linarith), ?_⟩
  have hb : 80 * (M ^ ((11 : ℝ) / 10) * N ^ 2) ≤ x := by
    have hm' : M ^ ((11 : ℝ) / 10) = x ^ (μ * (11/10)) := by
      rw [hm, Real.rpow_mul hxp.le]
    rw [product_pow hxp hm' hn]
    exact haux _ (by linarith)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [hb, hξ, hxp]

lemma short_product {τ ε μ ν x y M N : ℝ}
    (hε : 0 < ε) (hτ : 50 * ε ≤ τ) (hx : 16 ≤ x)
    (hy : x ^ ((1:ℝ)/2 - ε) ≤ y) (hm : M = x ^ μ) (hn : N = x ^ ν)
    (h : μ + 2 * ν ≤ 3/4 - τ) :
    M * N ^ 2 ≤ y ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)) := by
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  rw [product_pow hxp hm hn]
  calc
    _ ≤ (x ^ ((1:ℝ)/2 - ε)) ^ ((5 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2 - 6 * (ε / 20)) := by
      rw [← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ ≤ _ := by gcongr

lemma difference_scales {τ ε μ ν x y M N H : ℝ}
    (hε : 0 < ε) (hτ : 50 * ε ≤ τ) (hτ1 : τ < 1/1000)
    (hx : 16 ≤ x) (hxη : (1000 : ℝ) ≤ x ^ (ε / 20))
    (hy : x ^ ((1:ℝ)/2 - ε) ≤ y)
    (hm : M = x ^ μ) (hn : N = x ^ ν) (hμ : μ ≤ 1/2 - τ) (hν : ν ≤ 22/100 - τ)
    (hH : H ≤ 8 * (M * N) / y * x ^ (2 * (ε / 20))) :
    4 * H * N ≤ x ^ (μ + 2 * ν - 1/2 + 2*ε) ∧ 4 * H * N + 1 ≤ x ∧
    x / (M * N ^ 2) = x ^ (1 - μ - 2*ν) := by
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have hnp : 0 < N := by rw [hn]; positivity
  have hyp : 0 < y := (Real.rpow_pos_of_pos hxp _).trans_le hy
  have h₁ : 4 * H * N ≤ x ^ (μ + 2 * ν - 1/2 + 2*ε) := by
    calc
      4 * H * N ≤ 4 * (8 * (M * N) / y * x ^ (2 * (ε / 20))) * N := by gcongr
      _ = 32 * ((M * N ^ 2) / y) * x ^ (2 * (ε / 20)) := by ring
      _ = 32 * (x ^ (μ + 2*ν) / y) * x ^ (2 * (ε / 20)) := by rw [product_pow hxp hm hn]
      _ ≤ x ^ (ε / 20) * (x ^ (μ + 2*ν) / x ^ ((1:ℝ)/2 - ε)) * x ^ (2 * (ε / 20)) := by
        gcongr
        linarith only [hxη]
      _ ≤ x ^ (μ + 2 * ν - 1/2 + 2*ε) := by
        rw [← Real.rpow_sub hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  refine ⟨h₁, ?_, ?_⟩
  · have hs : x ^ (μ + 2 * ν - 1/2 + 2*ε) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hr : (4:ℝ) ≤ Real.sqrt x := by
      rw [show (4:ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hx
    nlinarith only [h₁, hs, hr, Real.sq_sqrt hxp.le]
  · rw [product_pow hxp hm hn, show (1:ℝ) - μ - 2*ν = 1 - (μ + 2*ν) by ring,
      Real.rpow_sub hxp, Real.rpow_one]

lemma block_cost {Ct Cl Cb τ ε μ ν x : ℝ}
    (hCt : 0 < Ct) (hCl : 0 < Cl) (hCb : 0 < Cb)
    (hε : 0 < ε) (hτ : 50 * ε ≤ τ) (hτ1 : τ < 1/1000)
    (hx : 16 ≤ x) (hν : ν ≤ 22/100 - τ) (hl : 3/4 - τ ≤ μ + 2*ν) :
    x ^ (2 * (ε / 20)) * (2 * Ct * Real.sqrt (x ^ (1 - μ - 2*ν)) +
      (Cl * x ^ (ε / 20)) * (Cb * (1000 * x ^ (μ - ε)))) ≤
      (2 * Ct + Cl * Cb * 1000) * x ^ μ * x ^ (-(ε / 20)) := by
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  have h₁ : x ^ (2 * (ε / 20)) * Real.sqrt (x ^ (1 - μ - 2*ν)) ≤
      x ^ μ * x ^ (-(ε / 20)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h₂ : x ^ (2 * (ε / 20)) * x ^ (ε / 20) * x ^ (μ - ε) ≤
      x ^ μ * x ^ (-(ε / 20)) := by
    rw [← Real.rpow_add hxp, ← Real.rpow_add hxp, ← Real.rpow_add hxp]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h₁ hCt.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hCl hCb).le]

end
end LegendreFloor.Bilinear

end BilinearScalesPart
