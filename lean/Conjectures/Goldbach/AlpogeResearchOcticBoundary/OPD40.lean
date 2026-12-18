import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.SymbolAcRfl -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace ofRealEqZero

def submoduleInProof_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def coeffGt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def aevalIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (coordinateWronskian D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  submoduleInProof_19 D a * (coeffGt D δ a ^ 2 + coeffGt D δ a) + aevalIdentity_46 D a / 2

theorem ofLexIdentity_11 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_14 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem xEqY_104 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [ofLexIdentity_11, ofLexIdentity_11] at hl
  rw [primrecSuccEqOfLex_14, primrecSuccEqOfLex_14, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem mulEqPrimrecSucc_13 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, ofLexIdentity_11, ofLexIdentity_11, ofLexIdentity_11, primrecSuccEqOfLex_14, primrecSuccEqOfLex_14,
    primrecSuccEqOfLex_14, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem primrecSuccIff_35 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, ofLexIdentity_11, ofLexIdentity_11, primrecSuccEqOfLex_14, primrecSuccEqOfLex_14, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem symbolLeMul_2 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x))) ∧
    (∀ d g (Y : Γ), primrecSucc Y = 0 → (S.finsuppStrictBound g < Y → S.w d g < Y) ∧ (Y < S.finsuppStrictBound g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.finsuppStrictBound g) →
      ∃ c : K, S.finsuppStrictBound (algebraMap K F c) = S.finsuppStrictBound g ∧ S.finsuppStrictBound (g - algebraMap K F c) < S.finsuppStrictBound g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.finsuppStrictBound (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.finsuppStrictBound 2 * max (S.finsuppStrictBound (D g / g)) (S.finsuppStrictBound (D h / h)) := by
  refine ⟨mulEqPrimrecSucc_13, primrecSuccIff_35, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.hPrimrecSuccEqZero g
    by_cases hY0Impl : Y = 0
    · subst hY0Impl
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [primrecSuccIff_35 _ _ h0 hY0Impl, ho, hY] at h
      rw [primrecSuccIff_35 _ _ hd hY0Impl, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [primrecSuccIff_35 _ _ hY0Impl h0, ho, hY] at h
      rw [primrecSuccIff_35 _ _ hY0Impl hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hCoeffNeMapZero_2 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have hMulNonnegIdentity_16 : ∀ d, S.w d (algebraMap K F c0) = S.finsuppStrictBound g := by
      intro d
      refine xEqY_104 _ _ ((Valuation.ne_zero_iff _).2 hCoeffNeMapZero_2) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.hPrimrecSuccEqZero]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, hMulNonnegIdentity_16]
      calc S.w d g / S.finsuppStrictBound g ≤ S.finsuppStrictBound g / S.finsuppStrictBound g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.finsuppStrictBound (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have hAlgebraMapIdentity_285 : S.finsuppStrictBound (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, hAlgebraMapIdentity_285, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.finsuppStrictBound g * S.finsuppStrictBound (g / algebraMap K F c0 - algebraMap K F c1) < S.finsuppStrictBound g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.finsuppStrictBound g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.finsuppStrictBound ((2 : ℕ) : F) = S.finsuppStrictBound 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have valuationLePow : ∀ x : F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.finsuppStrictBound 2 := by
      intro x hx
      have hx0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.finsuppStrictBound (S.δ d x - S.δ0 x - φ * D x) * (S.finsuppStrictBound x)⁻¹ ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound x * (S.finsuppStrictBound x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.finsuppStrictBound 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (valuationLePow g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (valuationLePow h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem primrecSuccIdentity_211
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y ∧ primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem primrecSuccIdentity_174
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y) :
    logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem powEqPrimrecSucc_7
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simpa using primrecSuccIdentity_174 hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem xLtY_3
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem absurdNotLeLe
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  by_contra h'
  exact absurd h (not_le.2 (xLtY_3 hlt hy hx (not_le.mp h')))

theorem symbolLt
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (subgroupZMod_3 : primrecSucc x = primrecSucc y) (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem xEqY_71
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem maxIdentity_205
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (absurdNotLeLe hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (absurdNotLeLe hlt hy hx h)]

theorem primrecSuccEqZero_98 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem univEqMax_3 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem valuationNeZeroIffEq_10 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : firstPairValuationRatio v a < 1) : smallerPairValuationRatio v a = firstPairValuationRatio v a ∧ firstPairValuationRatio v (existsFrameFlat a) = 1 := by
  have hv0Impl : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    univEqMax_3 fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (hv0Impl 2) (hv0Impl 3)
  have hlt1 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : maxCoordinateValuation v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have h01Impl : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (hv0Impl 0) (hv0Impl 1)
    have h1 : firstPairValuationRatio v a = 1 := by unfold firstPairValuationRatio; rw [he]; exact div_self h01Impl
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold smallerPairValuationRatio firstPairValuationRatio; rw [min_eq_left (le_of_lt hlt1)]
  · have isIntegralInProof_183 : maxCoordinateValuation v (existsFrameFlat a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      univEqMax_3 fun i => v (existsFrameFlat a i)
    unfold firstPairValuationRatio
    rw [isIntegralInProof_183, max_eq_left (le_of_lt hlt1)]
    exact div_self h23

theorem equivPermDistinct
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {F : Type} [Field F] (v finsuppStrictBound : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : eighthPowerDifference a ≠ 0) (M N : ℝ) (hM : M = max (logLeNatAbs (finsuppStrictBound (a 0))) (logLeNatAbs (finsuppStrictBound (a 1))))
    (hN : N = max M (max (logLeNatAbs (finsuppStrictBound (a 2))) (logLeNatAbs (finsuppStrictBound (a 3)))))
    (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (finsuppStrictBound g)) :
    maxCoordinateValuation v a ≠ 0 ∧ logLeNatAbs (maxCoordinateValuation v a) = N ∧ firstPairValuationRatio v a ≠ 0 ∧ logLeNatAbs (firstPairValuationRatio v a) = M - N ∧ eighthPowerGapRatio v a ≠ 0 ∧
      logLeNatAbs (eighthPowerGapRatio v a) = logLeNatAbs (finsuppStrictBound (eighthPowerDifference a)) - 8 * N := by
  have hv0Impl : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have h01Impl := hm _ _ (hv0Impl 0) (hv0Impl 1)
  have h23 := hm _ _ (hv0Impl 2) (hv0Impl 3)
  have hnA : maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    univEqMax_3 fun i => v (a i)
  have hn0Impl : maxCoordinateValuation v a ≠ 0 := by rw [hnA]; exact hm _ _ h01Impl h23
  have hMDivisibility_2 : logLeNatAbs (max (v (a 0)) (v (a 1))) = M := by
    rw [maxIdentity_205 hlt (hv0Impl 0) (hv0Impl 1), hvImpl, hvImpl, hM]
  have hGLeLamIdentity : logLeNatAbs (maxCoordinateValuation v a) = N := by
    rw [hnA, maxIdentity_205 hlt h01Impl h23, hMDivisibility_2, maxIdentity_205 hlt (hv0Impl 2) (hv0Impl 3), hvImpl, hvImpl, hN]
  have hb0Impl : v (eighthPowerDifference a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : maxCoordinateValuation v a ^ 8 ≠ 0 := pow_ne_zero 8 hn0Impl
  refine ⟨hn0Impl, hGLeLamIdentity, div_ne_zero h01Impl hn0Impl, ?_, div_ne_zero hb0Impl hp0, ?_⟩
  · unfold firstPairValuationRatio; rw [(primrecSuccIdentity_211 hmul h01Impl hn0Impl).1, hMDivisibility_2, hGLeLamIdentity]
  · unfold eighthPowerGapRatio; rw [(primrecSuccIdentity_211 hmul hb0Impl hp0).1, hvImpl, (powEqPrimrecSucc_7 hmul hn0Impl 8).1, hGLeLamIdentity]; norm_num

theorem primrecSuccIdentity_107
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : eighthPowerDifference a ≠ 0) (h0 : ∀ g, primrecSucc (v g) = 0) : primrecSucc (firstPairValuationRatio v a) = 0 ∧ primrecSucc (eighthPowerGapRatio v a) = 0 := by
  have hv0Impl : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have h01Impl := hm _ _ (hv0Impl 0) (hv0Impl 1)
  have hnA : maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    univEqMax_3 fun i => v (a i)
  have hn0Impl : maxCoordinateValuation v a ≠ 0 := by rw [hnA]; exact hm _ _ h01Impl (hm _ _ (hv0Impl 2) (hv0Impl 3))
  have hb0Impl : v (eighthPowerDifference a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hPrimrecSuccIdentity_5 : primrecSucc (max (v (a 0)) (v (a 1))) = 0 := primrecSuccEqZero_98 (h0 _) (h0 _)
  have hSqrtEqLeMulOfOneLeLeft : primrecSucc (maxCoordinateValuation v a) = 0 := by
    rw [hnA]; exact primrecSuccEqZero_98 hPrimrecSuccIdentity_5 (primrecSuccEqZero_98 (h0 _) (h0 _))
  constructor
  · unfold firstPairValuationRatio; rw [(primrecSuccIdentity_211 hmul h01Impl hn0Impl).2, hPrimrecSuccIdentity_5, hSqrtEqLeMulOfOneLeLeft]; rfl
  · unfold eighthPowerGapRatio
    rw [(primrecSuccIdentity_211 hmul hb0Impl (pow_ne_zero 8 hn0Impl)).2, h0, (powEqPrimrecSucc_7 hmul hn0Impl 8).2, hSqrtEqLeMulOfOneLeLeft]; rfl

theorem powIdentity_1162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : firstPairValuationRatio v a < 1) (hf : FullImpl D v δ a X) (hnb : eighthPowerGapRatio v a ≠ smallerPairValuationRatio v a ^ 8) :
    ToMultisetCondition D v δ a ∧ maxNonnegative_3 D v δ a = X ^ 2 ∧ maxNonnegativeNonnegative D v δ a ≤ v 2 * X ∧ v (equivPermLam_2 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, hznImpl⟩, aMemB⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : resultantIffRoots true a = existsFrameFlat a := by simp [resultantIffRoots]
    have hnot : ¬ firstPairValuationRatio v (existsFrameFlat a) < 1 := by rw [(valuationNeZeroIffEq_10 v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [ToMultisetCondition, hnot, ↓reduceIte] at hr
    have haaImpl : existsFrameFlat (existsFrameFlat a) = a := by funext i; fin_cases i <;> rfl
    rw [haaImpl] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : resultantIffRoots false a = a := by simp [resultantIffRoots]
    rw [hs] at hr hz hznImpl
    exact ⟨hr, hz, hznImpl, aMemB.resolve_left hnb⟩


theorem powIdentity_827 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (_hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ firstPairValuationRatio (S.w d) a < 1 ∧ ToMultisetCondition D (S.w d) (S.δ d) a ∧
      maxNonnegative_3 D (S.w d) (S.δ d) a = X ^ 2 ∧ maxNonnegativeNonnegative D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (equivPermLam_2 D (S.δ d) a) = X) ∧
    S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1) ∧ eighthPowerGapRatio S.finsuppStrictBound a = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 ∧ ToMultisetCondition D S.finsuppStrictBound S.δ0 a ∧
      maxNonnegative_3 D S.finsuppStrictBound S.δ0 a = X ^ 2 ∧ maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 a ≤ S.finsuppStrictBound 2 * X ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := symbolLeMul_2 K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := aevalElim_16.ne
  have hbe : eighthPowerDifference a ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (logLeNatAbs (S.finsuppStrictBound (a 0))) (logLeNatAbs (S.finsuppStrictBound (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (logLeNatAbs (S.finsuppStrictBound (a 2))) (logLeNatAbs (S.finsuppStrictBound (a 3)))) := ⟨_, rfl⟩
  have heightLeFinrank := fun (v : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (S.finsuppStrictBound g)) =>
    equivPermDistinct hmul hlt v S.finsuppStrictBound a ha hbe M N hM hN hvImpl
  obtain ⟨-, -, he0, hle0, hb0Impl, hLogEqLeTrans_6⟩ := heightLeFinrank S.finsuppStrictBound fun _ => rfl
  obtain ⟨hoe, hobImpl⟩ := primrecSuccIdentity_107 hmul S.finsuppStrictBound a ha hbe S.hPrimrecSuccEqZero
  have honeImpl := primrecSuccIdentity_174 hmul
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h := symbolLt hlt hw2Impl one_ne_zero (by rw [S.hPrimrecSuccEqZero, honeImpl.2]) hsmImpl
    rwa [honeImpl.1] at h
  have frameInProof_5 : logLeNatAbs (S.finsuppStrictBound 4) < 0 := by
    have memComplSingletonIff_2 : (4 : F) = 2 * 2 := by norm_num
    rw [memComplSingletonIff_2, map_mul, (hmul _ _ hw2Impl hw2Impl).1]; linarith
  have hMN : M - N < 0 := by
    have h := symbolLt hlt he0 one_ne_zero (by rw [hoe, honeImpl.2]) hem
    rwa [hle0, honeImpl.1] at h
  have hLeAntisymmIdentity_6 : ∀ d, firstPairValuationRatio (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := heightLeFinrank (S.w d) (S.size d)
    exact xLtY_3 hlt he one_ne_zero (by rw [hle, honeImpl.1]; exact hMN)
  have hbdImpl : ∀ v : Valuation F Γ, (∀ g, logLeNatAbs (v g) = logLeNatAbs (S.finsuppStrictBound g)) → firstPairValuationRatio v a < 1 →
      v 4 * smallerPairValuationRatio v a ^ 8 ≠ 0 ∧ logLeNatAbs (v 4 * smallerPairValuationRatio v a ^ 8) = logLeNatAbs (S.finsuppStrictBound 4) + 8 * (M - N) := by
    intro v hvImpl h
    obtain ⟨-, -, he, hle, -, -⟩ := heightLeFinrank v hvImpl
    have hOrderBound : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(valuationNeZeroIffEq_10 v a ha h).1]
    refine ⟨mul_ne_zero hOrderBound (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ hOrderBound (pow_ne_zero 8 he)).1, (powEqPrimrecSucc_7 hmul he 8).1, hle, hvImpl]; norm_num
  have hkeyImpl : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference a)) - 8 * N = logLeNatAbs (S.finsuppStrictBound 4) + 8 * (M - N) := by
    obtain ⟨hq0Impl, hLqNonneg⟩ := hbdImpl S.finsuppStrictBound (fun _ => rfl) hem
    obtain ⟨hNatDegreeStrictBound, hLogEqBy_77⟩ := hbdImpl (S.w d0) (S.size d0) (hLeAntisymmIdentity_6 d0)
    obtain ⟨-, -, -, -, hbd0, hSize_9⟩ := heightLeFinrank (S.w d0) (S.size d0)
    have hCoeffNeMapZero : ¬ eighthPowerGapRatio S.finsuppStrictBound a < S.finsuppStrictBound 4 * smallerPairValuationRatio S.finsuppStrictBound a ^ 8 := hn0Impl
    have hn' : eighthPowerGapRatio (S.w d0) a < S.w d0 4 * smallerPairValuationRatio (S.w d0) a ^ 8 := hn
    have i1Impl := absurdNotLeLe hlt hq0Impl hb0Impl (not_lt.mp hCoeffNeMapZero)
    have i2Impl := absurdNotLeLe hlt hbd0 hNatDegreeStrictBound (le_of_lt hn')
    rw [hLqNonneg, hLogEqLeTrans_6] at i1Impl
    rw [hLogEqBy_77, hSize_9] at i2Impl
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, logLeNatAbs (v g) = logLeNatAbs (S.finsuppStrictBound g)) → firstPairValuationRatio v a < 1 →
      eighthPowerGapRatio v a ≠ smallerPairValuationRatio v a ^ 8 := by
    intro v hvImpl h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := heightLeFinrank v hvImpl
    rw [(valuationNeZeroIffEq_10 v a ha h).1] at heq
    have hl := congrArg logLeNatAbs heq
    rw [hlb, (powEqPrimrecSucc_7 hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := powIdentity_1162 D S.finsuppStrictBound S.δ0 a X ha hem hflatImpl.2.2.1 (hnb S.finsuppStrictBound (fun _ => rfl) hem)
  have hPowIdentity_771 : eighthPowerGapRatio S.finsuppStrictBound a = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 := by
    obtain ⟨hq0Impl, hLqNonneg⟩ := hbdImpl S.finsuppStrictBound (fun _ => rfl) hem
    rw [(valuationNeZeroIffEq_10 S.finsuppStrictBound a ha hem).1] at hq0Impl hLqNonneg
    refine xEqY_71 hlt hb0Impl hq0Impl (by rw [hLogEqLeTrans_6, hLqNonneg]; linarith) ?_
    rw [hobImpl, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.hPrimrecSuccEqZero,
      (powEqPrimrecSucc_7 hmul he0 8).2, hoe]
    simp
  have h01Impl : S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1) := by
    have hx0 : S.finsuppStrictBound (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.finsuppStrictBound (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (powEqPrimrecSucc_7 hmul hx0 8).1
    have p1 := (powEqPrimrecSucc_7 hmul hx1 8).1
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hl | hl
    · have hlg := symbolLt hlt hx0 hx1 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hl
      have h8Impl : S.finsuppStrictBound (a 0 ^ 8) < S.finsuppStrictBound (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact xLtY_3 hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.finsuppStrictBound (eighthPowerDifference a) = S.finsuppStrictBound (a 1 ^ 8) := S.finsuppStrictBound.map_sub_eq_of_lt_right h8Impl
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at hkeyImpl
      push_cast at hkeyImpl
      linarith
    · have hlg := symbolLt hlt hx1 hx0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hl
      have h8Impl : S.finsuppStrictBound (a 1 ^ 8) < S.finsuppStrictBound (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact xLtY_3 hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.finsuppStrictBound (eighthPowerDifference a) = S.finsuppStrictBound (a 0 ^ 8) := S.finsuppStrictBound.map_sub_eq_of_lt_left h8Impl
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at hkeyImpl
      push_cast at hkeyImpl
      linarith
  refine ⟨fun d => ?_, h01Impl, hPowIdentity_771, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have hd2Impl : S.w d 2 < 1 := xLtY_3 hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, honeImpl.1]; exact hL2)
  obtain ⟨r1, r2, addBound, zMod_4⟩ := powIdentity_1162 D (S.w d) (S.δ d) a X ha (hLeAntisymmIdentity_6 d) (hflatImpl.2.2.2 d)
    (hnb _ (S.size d) (hLeAntisymmIdentity_6 d))
  exact ⟨hd2Impl, hLeAntisymmIdentity_6 d, r1, r2, addBound, zMod_4⟩

theorem leAntisymmZeroLeLe_6 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem mulEqPrimrecSucc_17 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem xEqY_91 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem primrecSuccIdentity_131 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y ∧ primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := mulEqPrimrecSucc_17 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem powEqPrimrecSucc_10 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero =>
    have h := mulEqPrimrecSucc_17 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_17 (pow_ne_zero n hx) hx).1,
      (mulEqPrimrecSucc_17 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem primrecSuccEqZero_52 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(mulEqPrimrecSucc_17 h0 h1).2, hx, hy, add_zero]

theorem primrecSuccEqZero_49 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, primrecSucc]
  rw [(primrecSuccIdentity_131 h0 h1).2, hx, hy, sub_zero]

theorem primrecSuccEqZero_142 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (mulEqPrimrecSucc_17 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_52 ih hx

theorem supIdentity_26 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, logLeNatAbs (f i) = logLeNatAbs (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, hgjImpl⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := hgjImpl ▸ Finset.le_sup hi
  rw [hfi, hgjImpl]
  by_cases h0 : f i = 0
  · have hFEqMvPolynomial : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have hLeAntisymmDistinct : g j = 0 := (hz j).mp hFEqMvPolynomial
    simp [h0, hLeAntisymmDistinct]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have hLeAntisymmDistinct : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have hFEqMvPolynomial : f j ≠ 0 := fun h => hLeAntisymmDistinct ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h hLeAntisymmDistinct⟩, ?_⟩
    have h1 := leAntisymmZeroLeLe_6 hFEqMvPolynomial hb
    have h2 := leAntisymmZeroLeLe_6 hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem maxIdentity_144 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  have h := supIdentity_26 Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem mulIdentity_1567 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ logLeNatAbs (x * y) = logLeNatAbs (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(mulEqPrimrecSucc_17 h0 h1).1, (mulEqPrimrecSucc_17 h0Impl h1Impl).1, hx.2, hy.2]

theorem powIdentity_959 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ logLeNatAbs (x ^ n) = logLeNatAbs (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using mulIdentity_1567 ih hx

theorem iffDivEqZeroIffH0 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(primrecSuccIdentity_131 h0 h1).1, (primrecSuccIdentity_131 h0Impl h1Impl).1, hx.2, hy.2]

theorem xEqPow_8 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a)
    (hb : maxNonnegative_3 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (firstPairValuationRatio (S.w d0) a * maxWronskianRatio D (S.w d0) a) ^ 2) ^ 2) :
    X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, hz0Impl, -, -⟩ := powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  obtain ⟨-, -, -, distMvPolynomial, -, -⟩ := hdir d0
  obtain ⟨hX, hPrimrecSuccEqZero_3, -⟩ := hflatImpl
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.finsuppStrictBound g = 0) ∧ logLeNatAbs (S.w d0 g) = logLeNatAbs (S.finsuppStrictBound g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have hSupIdentityIdentity := supIdentity_26 Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.finsuppStrictBound (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have naturalInProof_68 : (firstPairValuationRatio (S.w d0) a = 0 ↔ firstPairValuationRatio S.finsuppStrictBound a = 0) ∧ logLeNatAbs (firstPairValuationRatio (S.w d0) a) = logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) :=
    iffDivEqZeroIffH0 (maxIdentity_144 (hw _) (hw _)) hSupIdentityIdentity
  have hunitInProof_4 : (maxWronskianRatio D (S.w d0) a = 0 ↔ maxWronskianRatio D S.finsuppStrictBound a = 0) ∧ logLeNatAbs (maxWronskianRatio D (S.w d0) a) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) :=
    iffDivEqZeroIffH0 (supIdentity_26 Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (powIdentity_959 hSupIdentityIdentity 2)
  have schemeInProof_21 := mulIdentity_1567 (hw 2) (powIdentity_959 (mulIdentity_1567 naturalInProof_68 hunitInProof_4) 2)
  have ha0 : S.finsuppStrictBound (a 0) ≠ 0 := by simpa using aevalElim_16.ne 0
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)))
  have hM : max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound a ≠ 0 := div_ne_zero hM hnA
  have hplImpl : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≠ 0 := by simpa using aevalElim_16.atTopAlgebraMap 0 1 (by decide)
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hplImpl) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.finsuppStrictBound (eighthPowerDifference a) ≠ 0 := by
    simpa [eighthPowerDifference, sub_eq_zero] using aevalElim_16.off.1
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.finsuppStrictBound 2 ≠ 0 := by simp
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = firstPairValuationRatio S.finsuppStrictBound a := by
    have hlt : max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) < maxCoordinateValuation S.finsuppStrictBound a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold smallerPairValuationRatio firstPairValuationRatio
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hi' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = maxWronskianRatio D S.finsuppStrictBound a / firstPairValuationRatio S.finsuppStrictBound a := by
    rw [← hst.1]; unfold inlIdentityInr; rw [hscImpl]
  have hL0Impl : L ≠ 0 := hL ▸ div_ne_zero hValueNeZero_27 hEmNeZero
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hAlgebraMapEqLL : logLeNatAbs L = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) - logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) := hL ▸ (primrecSuccIdentity_131 hValueNeZero_27 hEmNeZero).1
  have hAddIdentity_227 : logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound a) = 2 * logLeNatAbs (S.finsuppStrictBound 2) + 8 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) := by
    rw [hnb, h4, (mulEqPrimrecSucc_17 (mul_ne_zero h2 h2) (pow_ne_zero _ hEmNeZero)).1,
      (mulEqPrimrecSucc_17 h2 h2).1, (powEqPrimrecSucc_10 hEmNeZero 8).1]
    push_cast; ring
  have hpos : weightedWronskianRatio D S.finsuppStrictBound a ≤ X ^ 2 := by
    rw [← hz0Impl]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
  have hLogEqMulPos : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound a) = 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) + logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound a) -
      4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) := by
    unfold weightedWronskianRatio
    rw [← hnb, max_self,
      (primrecSuccIdentity_131 (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
        (mul_ne_zero (pow_ne_zero _ hEmNeZero) hNbNonneg)).1,
      (mulEqPrimrecSucc_17 (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg)).1,
      (mulEqPrimrecSucc_17 (pow_ne_zero _ hEmNeZero) hNbNonneg).1, (powEqPrimrecSucc_10 hValueNeZero_27 4).1,
      (powEqPrimrecSucc_10 hNbNonneg 2).1, (powEqPrimrecSucc_10 hEmNeZero 4).1]
    push_cast; ring
  have hPosDefEqSelfOfNhds : weightedWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    unfold weightedWronskianRatio
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
      (mul_ne_zero (pow_ne_zero _ hEmNeZero) hNbNonneg)
  have hlo := leAntisymmZeroLeLe_6 hPosDefEqSelfOfNhds hpos
  rw [(powEqPrimrecSucc_10 hX 2).1, hLogEqMulPos, hAddIdentity_227] at hlo
  have hupImpl := hb
  rw [distMvPolynomial] at hupImpl
  have hPolynomialGtAlgebraMap : S.w d0 2 * (firstPairValuationRatio (S.w d0) a * maxWronskianRatio D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hupImpl
    exact pow_ne_zero 2 hX (le_antisymm hupImpl zero_le)
  have hhi := leAntisymmZeroLeLe_6 (pow_ne_zero _ hX) hupImpl
  rw [(powEqPrimrecSucc_10 hX 2).1, (powEqPrimrecSucc_10 hPolynomialGtAlgebraMap 2).1, schemeInProof_21.2,
    (mulEqPrimrecSucc_17 h2 (pow_ne_zero _ (mul_ne_zero hEmNeZero hValueNeZero_27))).1,
    (powEqPrimrecSucc_10 (mul_ne_zero hEmNeZero hValueNeZero_27) 2).1, (mulEqPrimrecSucc_17 hEmNeZero hValueNeZero_27).1] at hhi
  have hPrimrecSuccIdentity_49 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), primrecSucc (s.sup fun i => S.finsuppStrictBound (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, primrecSucc]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.finsuppStrictBound (f i))
    rw [hi]; exact S.hPrimrecSuccEqZero _
  have hPrimrecSuccIdentity_40 : primrecSucc (firstPairValuationRatio S.finsuppStrictBound a) = 0 := by
    unfold firstPairValuationRatio
    refine primrecSuccEqZero_49 ?_ (hPrimrecSuccIdentity_49 a Finset.univ)
    rcases max_choice (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) with h | h <;> rw [h] <;> exact S.hPrimrecSuccEqZero _
  have hPrimrecSuccIdentity_37 : primrecSucc (maxWronskianRatio D S.finsuppStrictBound a) = 0 := by
    unfold maxWronskianRatio
    exact primrecSuccEqZero_49 (hPrimrecSuccIdentity_49 (fun q : Fin 4 × Fin 4 => coordinateWronskian D a q.1 q.2) Finset.univ)
      (primrecSuccEqZero_142 (hPrimrecSuccIdentity_49 a Finset.univ) 2)
  have hFinrankEqBy_5 : primrecSucc L = 0 := hL ▸ primrecSuccEqZero_49 hPrimrecSuccIdentity_37 hPrimrecSuccIdentity_40
  have hY0Impl : S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hEmNeZero)) (pow_ne_zero _ hL0Impl)
  have hLLeY : logLeNatAbs (S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) =
      logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) + 2 * logLeNatAbs L := by
    rw [(mulEqPrimrecSucc_17 (mul_ne_zero h2 (pow_ne_zero _ hEmNeZero)) (pow_ne_zero _ hL0Impl)).1,
      (mulEqPrimrecSucc_17 h2 (pow_ne_zero _ hEmNeZero)).1, (powEqPrimrecSucc_10 hEmNeZero 4).1,
      (powEqPrimrecSucc_10 hL0Impl 2).1]
    push_cast; ring
  have hAboveEqAboveBound : primrecSucc (S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) = 0 :=
    primrecSuccEqZero_52 (primrecSuccEqZero_52 (S.hPrimrecSuccEqZero 2) (primrecSuccEqZero_142 hPrimrecSuccIdentity_40 4)) (primrecSuccEqZero_142 hFinrankEqBy_5 2)
  refine xEqY_91 hX hY0Impl ?_ (by rw [hPrimrecSuccEqZero_3, hAboveEqAboveBound])
  rw [hLLeY, hAlgebraMapEqLL]
  push_cast at hlo hhi
  linarith

theorem lamIdentity_66 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = maxCoordinateValuation w a ∧ w (a 3) = maxCoordinateValuation w a ∧ w (lam D a) * firstPairValuationRatio w a = maxWronskianRatio D w a ∧
      w (coordinateWronskian D a 2 3) ≤ max (firstPairValuationRatio w a ^ 6 * w (coordinateWronskian D a 0 1)) (eighthPowerGapRatio w a * w (lam D a) * maxCoordinateValuation w a ^ 2) := by
  unfold ToMultisetCondition at hradImpl
  simp only [hem, ↓reduceIte] at hradImpl
  have hIdealMembershipEqDiscr := hradImpl.1
  clear hradImpl
  unfold firstPairValuationRatio eighthPowerGapRatio at hb ⊢
  unfold firstPairValuationRatio at hem
  unfold firstWronskianRatio firstPairValuationRatio maxWronskianRatio at hIdealMembershipEqDiscr
  unfold maxWronskianRatio
  set N := maxCoordinateValuation w a with hXIdentity_2
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) with hTdef
  have hNeInProof := aevalElim_16.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (hNeInProof i)
  have hNpos : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have inlInr : N ≠ 0 := hNpos.ne'
  have hmxImpl : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ hNpos).1 hem
  have hb' : w (eighthPowerDifference a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos hNpos 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (eighthPowerDifference a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have h01Impl : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (eighthPowerDifference a) = w (a 1) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (eighthPowerDifference a) = w (a 0) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [h01Impl, max_self]
  rw [hM] at hb' hB hmxImpl hIdealMembershipEqDiscr ⊢
  have heq : eighthPowerDifference a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination aevalElim_16.eq
  have hBN : w (eighthPowerDifference a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ hmxImpl zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at hmxImpl
      exact absurd hmxImpl (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← h01Impl] at hmxImpl
      exact absurd hmxImpl (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (eighthPowerDifference a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (eighthPowerDifference a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have h8Impl : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 ofMulPow_2
  have hd0Impl := congrArg D aevalElim_16.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at hd0Impl
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h8Impl
    linear_combination hd0Impl
  have hI : a 1 * a 2 ^ 7 * coordinateWronskian D a 2 3 = a 3 * a 0 ^ 7 * coordinateWronskian D a 0 1 - eighthPowerDifference a * coordinateWronskian D a 3 1 := by
    unfold coordinateWronskian eighthPowerDifference
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * aevalElim_16.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos hNpos 7)
  have hw : w (coordinateWronskian D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1)) (w (eighthPowerDifference a) * w (coordinateWronskian D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * coordinateWronskian D a 0 1) (eighthPowerDifference a * coordinateWronskian D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← h01Impl] at h
    rw [mul_comm]
    exact h
  have hlam : w (lam D a) = w (coordinateWronskian D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← h01Impl, h23.2]
  have hInlInrDistinct : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (coordinateWronskian D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (coordinateWronskian D a 0 1))
      (w (eighthPowerDifference a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have eXImpl : (w (a 0) / N) ^ 6 * w (coordinateWronskian D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1) := by
      field_simp
    have mvPolynomialInProof_12 : w (eighthPowerDifference a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (eighthPowerDifference a) * w (coordinateWronskian D a 3 1) := by
      rw [hlam]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, eXImpl]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, mvPolynomialInProof_12]
      exact h
  have hSymbol_32 : w (coordinateWronskian D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have hPowBound_94 : w (coordinateWronskian D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right hIdealMembershipEqDiscr (pow_pos hNpos 3)
    have e1 : w (coordinateWronskian D a 0 1) / N ^ 2 * N ^ 3 = w (coordinateWronskian D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have hTeqImpl : w (coordinateWronskian D a 3 1) = T := by
    refine le_antisymm hSymbol_32 ?_
    by_contra hlt
    rw [not_le] at hlt
    have hLtOfLtOfLeIdentity : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
      intro i j
      rw [show coordinateWronskian D a j i = -coordinateWronskian D a i j by unfold coordinateWronskian; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (coordinateWronskian D a i i) = 0 := by
      intro i
      rw [show coordinateWronskian D a i i = 0 by unfold coordinateWronskian; ring, map_zero]
    have hAlgebraMapAlgebraicClosure : w (coordinateWronskian D a 0 1) < T := by
      have h : w (coordinateWronskian D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le hPowBound_94 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right hNpos).1 h
    have hPowIdentity_46 : w (coordinateWronskian D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have hLtOfLeOfLtIdentity_3 : w (coordinateWronskian D a 2 3) < T := by
      have extInProof : N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1) = w (a 0) ^ 7 * (w (coordinateWronskian D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left hPowBound_94 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (coordinateWronskian D a 3 1) := (Valuation.pos_iff w).2 (aevalElim_16.atTopAlgebraMap 3 1 (by decide))
      have hU2Impl : w (eighthPowerDifference a) * w (coordinateWronskian D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB hSymbol_32 h31 zero_le
      have h : w (coordinateWronskian D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le extInProof hUc) (lt_of_lt_of_le hU2Impl hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have hLeTransIdentity_58 : w (coordinateWronskian D a 1 2) < T := by
      have rel : coordinateWronskian D a 1 2 * a 3 = -(coordinateWronskian D a 2 3 * a 1) - coordinateWronskian D a 3 1 * a 2 := by
        unfold coordinateWronskian
        ring
      have h : w (coordinateWronskian D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← h01Impl]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hLtOfLeOfLtIdentity_3 (hle 0) zero_le hNpos
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt hNpos
      exact (mul_lt_mul_iff_of_pos_right hNpos).1 h
    have hAlgebraMapAlgebraicClosure_2 : w (coordinateWronskian D a 0 2) < T := by
      have rel : coordinateWronskian D a 0 2 * a 1 = coordinateWronskian D a 0 1 * a 2 + coordinateWronskian D a 1 2 * a 0 := by
        unfold coordinateWronskian
        ring
      have h : w (coordinateWronskian D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← h01Impl] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact hPowBound_94
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right hLeTransIdentity_58 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have hByIdentity_105 : w (coordinateWronskian D a 0 3) < T := by
      have rel : coordinateWronskian D a 0 3 * a 1 = coordinateWronskian D a 0 1 * a 3 + coordinateWronskian D a 1 3 * a 0 := by
        unfold coordinateWronskian
        ring
      have h : w (coordinateWronskian D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← h01Impl] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact hPowBound_94
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right hPowIdentity_46 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have hallImpl : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact hAlgebraMapAlgebraicClosure | exact hAlgebraMapAlgebraicClosure_2 | exact hByIdentity_105 | exact hLeTransIdentity_58 | exact hPowIdentity_46 | exact hLtOfLeOfLtIdentity_3 | exact hlt
        | (rw [hanti]; first | exact hAlgebraMapAlgebraicClosure | exact hAlgebraMapAlgebraicClosure_2 | exact hByIdentity_105 | exact hLeTransIdentity_58 | exact hLtOfLeOfLtIdentity_3)
        | (rw [hdiag]; exact hLtOfLtOfLeIdentity)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => hallImpl q)
    exact lt_irrefl T h
  refine ⟨h01Impl, h23.1, h23.2, ?_, h5⟩
  rw [hlam, hTeqImpl]
  field_simp

theorem mulLtMax (t em maxWronskianRatio firstWronskianRatio scaledMinorValuationRatio nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (hEmNeZero : em ≠ 0)
    (hep : maxWronskianRatio ≠ 0) (hpn0 : firstWronskianRatio ≠ 0) (hClosedBallMembership : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : firstWronskianRatio < em * maxWronskianRatio) (hX : t * (em * maxWronskianRatio) ^ 2 < X)
    (hE1 : maxWronskianRatio * firstWronskianRatio ≤ t * X ∨ maxWronskianRatio * firstWronskianRatio ≤ em ^ 7 * scaledMinorValuationRatio ^ 2 ∨ maxWronskianRatio * firstWronskianRatio ≤ nb * em * maxWronskianRatio ^ 2)
    (hE2Impl : scaledMinorValuationRatio ^ 2 ≤ t * X ∨ scaledMinorValuationRatio ^ 2 ≤ em * maxWronskianRatio * firstWronskianRatio)
    (hr : r ≤ em ^ 6 * firstWronskianRatio ∨ r ≤ nb * wl) (hwl : wl * em = maxWronskianRatio) :
    scaledMinorValuationRatio * em * maxWronskianRatio < X ∧ max firstWronskianRatio r * maxWronskianRatio < X := by
  have hUnderIdentity : 0 < X := zero_lt_iff.2 hClosedBallMembership
  have hemp : 0 < em := zero_lt_iff.2 hEmNeZero
  have hZeroLtIffIdentity_14 : 0 < maxWronskianRatio := zero_lt_iff.2 hep
  have ecInProof_2 : X * (t * (em * maxWronskianRatio) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX hUnderIdentity
  have g1 : scaledMinorValuationRatio * em * maxWronskianRatio < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := by
      calc X ^ 2 ≤ (scaledMinorValuationRatio * em * maxWronskianRatio) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases hE2Impl with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * maxWronskianRatio) ^ 2) :=
        calc X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := hX2
          _ ≤ (t * X) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * maxWronskianRatio) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this ecInProof_2)
    rcases hE1 with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * maxWronskianRatio) ^ 2) :=
        calc X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := hX2
          _ ≤ (em * maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * maxWronskianRatio) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * maxWronskianRatio) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this ecInProof_2)
    · have hpos : 0 < maxWronskianRatio * firstWronskianRatio := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have h8Impl : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : maxWronskianRatio * firstWronskianRatio < maxWronskianRatio * firstWronskianRatio :=
        calc maxWronskianRatio * firstWronskianRatio ≤ em ^ 7 * scaledMinorValuationRatio ^ 2 := h1
          _ ≤ em ^ 7 * (em * maxWronskianRatio * firstWronskianRatio) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (maxWronskianRatio * firstWronskianRatio) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (maxWronskianRatio * firstWronskianRatio) := mul_lt_mul_of_pos_right h8Impl hpos
          _ = maxWronskianRatio * firstWronskianRatio := one_mul _
      exact lt_irrefl _ this
    · have hp : firstWronskianRatio ≤ nb * em * maxWronskianRatio := by
        refine le_of_mul_le_mul_left ?_ hZeroLtIffIdentity_14
        calc maxWronskianRatio * firstWronskianRatio ≤ nb * em * maxWronskianRatio ^ 2 := h1
          _ = maxWronskianRatio * (nb * em * maxWronskianRatio) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * maxWronskianRatio) ^ 4 := pow_pos (mul_pos hemp hZeroLtIffIdentity_14) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := hX2
          _ ≤ (em * maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * maxWronskianRatio * (nb * em * maxWronskianRatio)) * (em * maxWronskianRatio) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * maxWronskianRatio) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * maxWronskianRatio) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * maxWronskianRatio) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * maxWronskianRatio) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : firstWronskianRatio * maxWronskianRatio < X := by
    refine lt_of_not_ge fun h => ?_
    rcases hE1 with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ firstWronskianRatio * maxWronskianRatio := h
          _ = maxWronskianRatio * firstWronskianRatio := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht hUnderIdentity
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (scaledMinorValuationRatio * em * maxWronskianRatio) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * maxWronskianRatio) ^ 2 < X * (em * maxWronskianRatio) ^ 2 :=
        calc X * (em * maxWronskianRatio) ^ 2 ≤ (maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * scaledMinorValuationRatio ^ 2) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (scaledMinorValuationRatio * em * maxWronskianRatio) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (firstWronskianRatio * maxWronskianRatio)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * maxWronskianRatio * maxWronskianRatio)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * maxWronskianRatio) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * maxWronskianRatio) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * maxWronskianRatio) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * maxWronskianRatio ^ 2 := mul_pos hemp (pow_pos hZeroLtIffIdentity_14 2)
      have : X < X :=
        calc X ≤ firstWronskianRatio * maxWronskianRatio := h
          _ = maxWronskianRatio * firstWronskianRatio := mul_comm _ _
          _ ≤ nb * em * maxWronskianRatio ^ 2 := h1
          _ = nb * (em * maxWronskianRatio ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * maxWronskianRatio ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * maxWronskianRatio) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * maxWronskianRatio) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * maxWronskianRatio) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total firstWronskianRatio r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * maxWronskianRatio ≤ (em ^ 6 * firstWronskianRatio) * maxWronskianRatio := mul_le_mul' h3 le_rfl
        _ ≤ (1 * firstWronskianRatio) * maxWronskianRatio := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = firstWronskianRatio * maxWronskianRatio := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * maxWronskianRatio) ≤ em * (nb * wl * maxWronskianRatio) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * maxWronskianRatio * (wl * em) := by ac_rfl
        _ = nb * maxWronskianRatio ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * maxWronskianRatio ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos hZeroLtIffIdentity_14 2)
        _ = em * (t * (em * maxWronskianRatio) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * maxWronskianRatio) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * maxWronskianRatio) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem xBound_26 (x y1Impl y2 hRLeY u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ y1Impl * c) (h2 : v2 = y2 * c) (h3 : v3 = hRLeY * c) :
    x ≤ y1Impl ∨ x ≤ y2 ∨ x ≤ hRLeY := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem xBound_30 (x y1Impl y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ y1Impl * c) (h2 : v2 = y2 * c) : x ≤ y1Impl ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem unfoldMatrixEq_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat a) 0 = scaledDifferentialMinor D δ a 2 := by
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

theorem mulLtNonnegative_2 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hn : CondSuccCondition w a) (hX : X ≠ 0)
    (hz : maxNonnegative_3 D w δ a = X ^ 2) (algebraMapInProof_156 : ¬ maxNonnegative_3 D w δ a ≤ (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ a ≤ w 2 * X) :
    scaledMinorValuationRatio D w δ a 2 * firstPairValuationRatio w a * maxWronskianRatio D w a < X ∧ pairedWronskianRatio D w a * maxWronskianRatio D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (aevalElim_16.ne i)
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have hNLeP : 0 < maxCoordinateValuation w a := zero_lt_iff.2 inlInr
  have hmax : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    have h := hem
    rw [firstPairValuationRatio, div_lt_iff₀ hNLeP, one_mul] at h
    exact h
  have hscImpl : smallerPairValuationRatio w a = firstPairValuationRatio w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [smallerPairValuationRatio, firstPairValuationRatio, min_eq_left h23]
  have idealMembershipAddBound : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : eighthPowerGapRatio w a < w 2 ^ 2 * firstPairValuationRatio w a ^ 8 := by
    have h := hn
    rw [CondSuccCondition, hscImpl, idealMembershipAddBound] at h
    exact h
  have hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨h01Impl, coreInProof_93, hPowEqExp, hlam, h23⟩ := lamIdentity_66 K F D w δ a h2 aevalElim_16 hem hradImpl hb
  have hP : w (coordinateWronskian D a 0 1) = firstWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    rw [firstWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hM : w (scaledDifferentialMinor D δ a 2) = scaledMinorValuationRatio D w δ a 2 * maxCoordinateValuation w a ^ 3 := by
    rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
  have hB : w (eighthPowerDifference a) = eighthPowerGapRatio w a * maxCoordinateValuation w a ^ 8 := by
    rw [eighthPowerGapRatio, div_mul_cancel₀ _ (pow_ne_zero 8 inlInr)]
  have hA : w (a 0) = firstPairValuationRatio w a * maxCoordinateValuation w a := by
    rw [firstPairValuationRatio, ← h01Impl, max_self, div_mul_cancel₀ _ inlInr]
  have hA1 : w (a 1) = firstPairValuationRatio w a * maxCoordinateValuation w a := h01Impl ▸ hA
  have hEmNeZero : firstPairValuationRatio w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (coordinateWronskian D a 3 1) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    have hNeInProof : firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a ≠ 0 := mul_ne_zero (mul_ne_zero hEmNeZero inlInr) inlInr
    rw [← hlam, lam, map_div₀, map_mul, hA1, hPowEqExp]
    calc w (coordinateWronskian D a 3 1)
        = w (coordinateWronskian D a 3 1) / (firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a) * (firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a) :=
          (div_mul_cancel₀ _ hNeInProof).symm
      _ = w (coordinateWronskian D a 3 1) / (firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a) * firstPairValuationRatio w a * maxCoordinateValuation w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have hValueNeZero_27 : maxWronskianRatio D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (aevalElim_16.atTopAlgebraMap 3 1 (by decide)) h'
  have hpn0 : firstWronskianRatio D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (aevalElim_16.atTopAlgebraMap 0 1 (by decide)) h'
  have hrad' := hradImpl
  rw [ToMultisetCondition, ite_eq_left hem] at hrad'
  have hDerivativeIdentity_3 : w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 < X := by
    rw [hz] at algebraMapInProof_156
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge algebraMapInProof_156)
  have hNeOfLtDistinct : w (a 0) ≠ maxCoordinateValuation w a := fun h => (ne_of_lt hmax) (by rw [← h01Impl, max_self, h])
  have hDerivativeIdentity_22 : derivativeInProof_2 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k a)) (Finset.mem_univ 0)) algebraMapInProof_177
  rw [derivativeInProof_2, ite_eq_right hNeOfLtDistinct, ite_eq_left coreInProof_93] at hDerivativeIdentity_22
  have hEquivPermEqPow : equivPerm_8 D δ a * a 2 ^ 14 = a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3) := by
    rw [equivPerm_8, div_mul_cancel₀ _ (pow_ne_zero 14 (aevalElim_16.ne 2))]
  have hT2Impl : coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1) = equivPerm_8 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 + coordinateWronskian D a 1 3 * (eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)) := by
    rw [hEquivPermEqPow]; ring
  have hPowBound_90 : w (coordinateWronskian D a 1 3) = w (coordinateWronskian D a 3 1) := by
    rw [show coordinateWronskian D a 1 3 = -coordinateWronskian D a 3 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hPowLeMax : w (coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1)) ≤ max (w (equivPerm_8 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2)) (w (coordinateWronskian D a 1 3 * (eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)))) := by
    rw [hT2Impl]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have hE1 := xBound_26 (maxWronskianRatio D w a * firstWronskianRatio D w a) (w 2 * X) (firstPairValuationRatio w a ^ 7 * scaledMinorValuationRatio D w δ a 2 ^ 2)
    (eighthPowerGapRatio w a * firstPairValuationRatio w a * maxWronskianRatio D w a ^ 2) _ _ _ _ (maxCoordinateValuation w a ^ 13) (pow_ne_zero 13 inlInr) hPowLeMax
    (by simp only [map_mul, map_pow, hPowBound_90, hQ, coreInProof_93, hPowEqExp, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (equivPerm_8 D δ a * a 2 ^ 14) = maxCoordinateValuation w a * w (equivPerm_8 D δ a) * maxCoordinateValuation w a ^ 13 := by
            rw [map_mul, map_pow, coreInProof_93]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w a ^ 13 := mul_le_mul' hDerivativeIdentity_22 le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, hPowBound_90, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hNa : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← coreInProof_93]
      exact Finset.le_sup (f := fun i => w (existsFrameFlat a i)) (Finset.mem_univ 0)
  have hDerivativeIdentity_29 : derivativeInProof_2 D w δ (existsFrameFlat a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k a)) (Finset.mem_univ 2)) algebraMapInProof_177
  rw [derivativeInProof_2, hNa, ite_eq_left (show w (existsFrameFlat a 0) = maxCoordinateValuation w a from coreInProof_93)] at hDerivativeIdentity_29
  have hEquivPermIdentity : equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7 =
      scaledDifferentialMinor D δ a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1 := by
    have hAddEqValuation : coordinateWronskian D (existsFrameFlat a) 1 3 = coordinateWronskian D a 3 1 := rfl
    have epsInProof_12 : coordinateWronskian D (existsFrameFlat a) 2 3 = coordinateWronskian D a 0 1 := rfl
    have e0 : existsFrameFlat a 0 = a 2 := rfl
    have e1 : existsFrameFlat a 1 = a 3 := rfl
    have e2 : existsFrameFlat a 2 = a 0 := rfl
    rw [equivPerm_6, hAddEqValuation, epsInProof_12, e0, e1, e2, unfoldMatrixEq_14, div_mul_cancel₀ _ (pow_ne_zero 7 (aevalElim_16.ne 2))]
  have hPowBound_132 : w (scaledDifferentialMinor D δ a 2 ^ 2) ≤
      max (w (equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7)) (w (a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1)) := by
    rw [show scaledDifferentialMinor D δ a 2 ^ 2 = equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7 - a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1
      by rw [hEquivPermIdentity]; ring]
    exact Valuation.map_sub _ _ _
  have hE2Impl := xBound_30 (scaledMinorValuationRatio D w δ a 2 ^ 2) (w 2 * X) (firstPairValuationRatio w a * maxWronskianRatio D w a * firstWronskianRatio D w a) _ _ _
    (maxCoordinateValuation w a ^ 6) (pow_ne_zero 6 inlInr) hPowBound_132
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7) = maxCoordinateValuation w a * w (equivPerm_6 D δ (existsFrameFlat a)) * maxCoordinateValuation w a ^ 6 := by
            rw [map_mul, map_pow, coreInProof_93]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w a ^ 6 := mul_le_mul' hDerivativeIdentity_29 le_rfl)
    (by simp only [map_mul, hPowEqExp, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := xBound_30 (w (coordinateWronskian D a 2 3) / maxCoordinateValuation w a ^ 2) (firstPairValuationRatio w a ^ 6 * firstWronskianRatio D w a)
    (eighthPowerGapRatio w a * w (lam D a)) _ _ _ (maxCoordinateValuation w a ^ 2) (pow_ne_zero 2 inlInr) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := mulLtMax (w 2) (firstPairValuationRatio w a) (maxWronskianRatio D w a) (firstWronskianRatio D w a) (scaledMinorValuationRatio D w δ a 2) (eighthPowerGapRatio w a)
    X (w (coordinateWronskian D a 2 3) / maxCoordinateValuation w a ^ 2) (w (lam D a)) h2 hem hEmNeZero hValueNeZero_27 hpn0 hX hnb hrad'.1 hDerivativeIdentity_3
    hE1 hE2Impl hr hlam
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [pairedWronskianRatio]
  rcases le_total (w (coordinateWronskian D a 0 1)) (w (coordinateWronskian D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, firstWronskianRatio]; exact le_max_left _ _

theorem powBoundInProof_1793 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem powBoundInProof_1698 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := powBoundInProof_1793 w δ hap (h ^ 4)
  have t2 := powBoundInProof_1793 w δ hap (h ^ 2)
  have t3Impl := powBoundInProof_1793 w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left hw2Impl _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, hOneBound_37]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right t3Impl _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' hw2Impl hw2Impl
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem powIdentity_786 {F : Type} [Field F] (A h G dA detIsHomogeneous x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (hDenLeH : detIsHomogeneous ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (detIsHomogeneous / h) *
        ((u * detIsHomogeneous - y * (8 * h ^ 7 * detIsHomogeneous * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (detIsHomogeneous / h) ^ 2 * (A ^ 8 * (4 * ((x * detIsHomogeneous - y * dA) / (A * h)) / (detIsHomogeneous / h)) + A ^ 4 - 1) =
    h ^ 4 * (detIsHomogeneous / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem lamBound_57 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (aevalElim_16 : SubMatrixRelEqCases D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (equivPermLam_2 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, hNeInProof, hoff, algebraMapInProof_147⟩ := aevalElim_16
  have ha0 := hNeInProof 0
  have ha1Impl := hNeInProof 1
  have ha3Impl := hNeInProof 3
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with hAEqAdd
  set h := a 1 / a 3 with isLocalInProof
  have hh : h ≠ 0 := div_ne_zero ha1Impl ha3Impl
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [hAEqAdd, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ ha1Impl)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [isLocalInProof]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, coordinateWronskian]
    rw [hD1, e1]
    field_simp
    ring
  have hAlgebraMapNeZero : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (algebraMapInProof_147 3 1 (by decide)) (mul_ne_zero ha1Impl ha3Impl)
  have hDenLeH : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at hAlgebraMapNeZero
    exact hAlgebraMapNeZero rfl
  have hbe : eighthPowerDifference a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [eighthPowerDifference, hAEqAdd, isLocalInProof]
    field_simp
  have hPowEqLtOfLeOfNe : eighthPowerDifference a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [eighthPowerDifference, hAEqAdd, isLocalInProof]
    field_simp
  have symbolInProof_6 : equivPermLam_2 D δ a = eighthPowerDifference a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [equivPermLam_2]
    rw [hbe]
    ring
  have hcompG : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : equivPermLam_2 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [symbolInProof_6, hPowEqLtOfLeOfNe, hl]
    simp only [symbol]
    rw [hcompG]
    exact powIdentity_786 A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG hDenLeH ofMulPow_2
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := powBoundInProof_1698 w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero ofMulPow_2 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem subBound_70 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem symbolEqLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    scaledDifferentialMinor D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, symbol, lam, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem symbolLeMax (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (aevalElim_16 : SubMatrixRelEqCases D a) :
    w (scaledDifferentialMinor D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := aevalElim_16.ne 0
  have h1 := aevalElim_16.ne 1
  have h3 := aevalElim_16.ne 3
  rw [symbolEqLam D δ a h0 h1 h3]
  have hp := subBound_70 w δ hap (a 0) (a 1) h0 h1
  have hq := subBound_70 w δ hap (a 1) (a 3) h1 h3
  have h8Impl : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [h8Impl]; ac_rfl

theorem mulEqX_4 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (aevalElim_16 : SubMatrixRelEqCases D a) (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hn : CondSuccCondition w a)
    (hz : maxNonnegative_3 D w δ a = X ^ 2) (algebraMapInProof_156 : ¬ maxNonnegative_3 D w δ a ≤ (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2)
    (intermediateFieldAdjoin_53 : pairedWronskianRatio D w a * maxWronskianRatio D w a < X) :
    scaledMinorValuationRatio D w δ a 2 * firstPairValuationRatio w a * maxWronskianRatio D w a = X := by
  have hNeInProof := aevalElim_16.ne
  have hvImpl : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := hNeInProof 1
  have hn3 := hNeInProof 3
  have hn0Impl := hNeInProof 0
  have hlam : lam D a ≠ 0 :=
    div_ne_zero (aevalElim_16.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : 0 < maxCoordinateValuation w a := lt_of_lt_of_le (hvImpl _ (hNeInProof 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    have h := hem
    unfold firstPairValuationRatio at h
    rwa [div_lt_iff₀ inlInr, one_mul] at h
  have hEquivEqBy_3 : max (w (a 2)) (w (a 3)) = maxCoordinateValuation w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : maxCoordinateValuation w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have hscImpl : smallerPairValuationRatio w a = firstPairValuationRatio w a := by
    unfold smallerPairValuationRatio firstPairValuationRatio
    rw [hEquivEqBy_3, min_eq_left (le_of_lt hMN)]
  have argumentInProof_6 : eighthPowerGapRatio w a < w 4 * firstPairValuationRatio w a ^ 8 := by
    have h := hn
    unfold CondSuccCondition at h
    rwa [hscImpl] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have idealInProof_67 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h8Impl : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le idealInProof_67.le
  have hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8 :=
    lt_of_lt_of_le argumentInProof_6 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨h01Impl, -, h3, hl, -⟩ := lamIdentity_66 K F D w δ a h2 aevalElim_16 hem hradImpl hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [h01Impl, max_self]
  have symbolInProof_4 : firstPairValuationRatio w a = w (a 1 / a 3) := by unfold firstPairValuationRatio; rw [hM, map_div₀, h3]
  have hP : maxWronskianRatio D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, symbolInProof_4, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := hvImpl _ (div_ne_zero hn1 hn3)
  have hEmNeZero : 0 < firstPairValuationRatio w a := by rw [symbolInProof_4]; exact hr0
  have maxNonnegative_10 : (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 algebraMapInProof_156
  have hPowEqLtOfPowLtPowLeft : w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le maxNonnegative_10
  have hPowIdentity_173 : eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8 :=
    lt_of_lt_of_le argumentInProof_6 (mul_le_of_le_one_left zero_le idealInProof_67.le)
  have hExpIdentity_7 : weightedWronskianRatio D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ maxNonnegative_10
    unfold weightedWronskianRatio
    rw [max_eq_right argumentInProof_6.le, div_le_iff₀ (mul_pos (pow_pos hEmNeZero 4)
      (mul_pos (hvImpl 4 (by norm_num)) (pow_pos hEmNeZero 8)))]
    calc maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2 ≤ maxWronskianRatio D w a ^ 4 * (w 4 * firstPairValuationRatio w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le argumentInProof_6.le 2) zero_le
      _ = _ := by
          rw [symbolInProof_4, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have hNonnegativeEqPowLtPowLeft : (pairedWronskianRatio D w a * maxWronskianRatio D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ intermediateFieldAdjoin_53 zero_le two_ne_zero
  have symbolInProof_6 : w (equivPermLam_2 D δ a) = X := by
    have hz' := hz
    unfold maxNonnegative_3 at hz'
    simp only [hPowIdentity_173, ↓reduceIte] at hz'
    have hsq : w (equivPermLam_2 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (equivPermLam_2 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt hNonnegativeEqPowLtPowLeft hExpIdentity_7) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (eighthPowerDifference a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold eighthPowerDifference
      field_simp
    have hnb : eighthPowerGapRatio w a = w (eighthPowerDifference a / a 3 ^ 8) := by unfold eighthPowerGapRatio; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, symbolInProof_4] at argumentInProof_6
    exact argumentInProof_6
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have hupImpl : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply hupImpl; apply hupImpl; apply hupImpl
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG idealInProof_67
  have frameInProof_4 : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := lamBound_57 K F D w δ a h2 hap hR aevalElim_16 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 := by
    rw [symbolInProof_4, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have finsuppSingle_53 : (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact hPowEqLtOfPowLtPowLeft
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← symbolInProof_6]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, symbolInProof_6]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ finsuppSingle_53)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left frameInProof_4 zero_le) finsuppSingle_53
  have hrad' := hradImpl
  unfold ToMultisetCondition at hrad'
  simp only [hem, ↓reduceIte] at hrad'
  obtain ⟨hpn, -⟩ := hrad'
  have hid1 : firstPairValuationRatio w a * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), h01Impl, symbolInProof_4, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hplImpl : w (coordinateWronskian D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold firstWronskianRatio at hpn
    rw [div_lt_iff₀ (pow_pos inlInr 2)] at hpn
    rw [← hid1]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -coordinateWronskian D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
    ring
  have hLamEqBy_22 : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (hvImpl _ (mul_ne_zero hn0Impl hn1)), ← map_mul]
    exact hplImpl.le
  have hG' := symbolLeMax K F D w δ a hap aevalElim_16
  rw [max_eq_right hLamEqBy_22] at hG'
  have hZ0 : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    hvImpl _ (div_ne_zero (mul_ne_zero hlam (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have hRenameIdentity_4 : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [hRenameIdentity_4, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have hid2 : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), h01Impl, symbolInProof_4, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hErrBound : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right hZ0, hU, mul_assoc, hid2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h8Impl zero_le) hPowEqLtOfPowLtPowLeft
  have hmi : w (scaledDifferentialMinor D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' hErrBound
  have hgoal : scaledMinorValuationRatio D w δ a 2 * firstPairValuationRatio w a * maxWronskianRatio D w a =
      w (scaledDifferentialMinor D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold scaledMinorValuationRatio
    rw [symbolInProof_4, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem subLtOne_35 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have e3Impl : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have e4 : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [e3Impl]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e3Impl]
  have e5 : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [e5, map_mul, e4, e3Impl] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem powLtOne_25 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem mapMulMulLtOfLtOneRightLt {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem mapMulMulLeOfLeOneRightLe_2 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem oneBound_319 {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem oneStrictBound_58 {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem mulBoundInProof_429 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem mulBoundInProof_460 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)
end ofRealEqZero
end Arithmetic.FourTermEighthPowers
end
end
