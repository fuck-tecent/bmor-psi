import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.DetFinThreeSuccAbove -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

def multiplicativeInProof_7 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def withZeroMultiplicative_3 : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' multiplicativeInProof_7

def multiplicativeInProof_5 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def withZeroMultiplicative_9 : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' multiplicativeInProof_5

namespace arithmeticCarrier_2

lemma monotoneInProof_35 : Monotone withZeroMultiplicative_3 := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma maxIdentity_118 (x y : Γ) : withZeroMultiplicative_3 (max x y) = max (withZeroMultiplicative_3 x) (withZeroMultiplicative_3 y) := monotoneInProof_35.map_max

lemma supIdentity_21 {β : Type*} (s : Finset β) (f : β → Γ) : withZeroMultiplicative_3 (s.sup f) = s.sup (fun b => withZeroMultiplicative_3 (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (withZeroMultiplicative_3 : Γ → WithZero (Multiplicative ℝ))
    (fun x y => maxIdentity_118 x y) (map_zero withZeroMultiplicative_3)
  exact this

lemma iffWithZeroRecZeroCoe_3 {x : Γ} : withZeroMultiplicative_3 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [withZeroMultiplicative_3] at h
  · rintro rfl; exact map_zero withZeroMultiplicative_3

def Z (x : Γ) : Prop := withZeroMultiplicative_9 x = 0 ∨ withZeroMultiplicative_9 x = 1

lemma inlMapZero_3 : Z 0 := Or.inl (map_zero withZeroMultiplicative_9)
lemma inrMapOne : Z 1 := Or.inr (map_one withZeroMultiplicative_9)
lemma unfoldMapMul_2 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma unfoldMapInv {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma divEqMulInvSucc {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact unfoldMapMul_2 hx (unfoldMapInv hy)
lemma succPowSucc_15 {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using inrMapOne
  | succ n ih => rw [pow_succ]; exact unfoldMapMul_2 ih hx
lemma maxInProof_69 {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma supInProof_3 {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction inlMapZero_3 (fun _ h1 _ h2 => maxInProof_69 h1 h2) (fun b _ => h b)

lemma withZeroRecZeroCoe {x : Γ} (h : primrecSucc x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact inlMapZero_3
  | coe u =>
    right
    simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [withZeroMultiplicative_9, WithZero.map'_coe]
    congr 1

lemma withZeroRecZeroCoeLt {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : withZeroMultiplicative_3 x < withZeroMultiplicative_3 y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using iffWithZeroRecZeroCoe_3.mp h0)
    | coe u =>
      simp only [withZeroMultiplicative_3, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [withZeroMultiplicative_9] at hx
      rcases hy with hy | hy
      · simp [withZeroMultiplicative_9] at hy
      simp only [withZeroMultiplicative_9, WithZero.map'_coe] at hx hy
      have hx' : multiplicativeInProof_5 u = 1 := by exact_mod_cast hx
      have hy' : multiplicativeInProof_5 v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma xLtY_7 {x y : Γ} (h : withZeroMultiplicative_3 x < withZeroMultiplicative_3 y) : x < y := by
  by_contra h'
  exact absurd (monotoneInProof_35 (not_lt.mp h')) (not_le.mpr h)

lemma withZeroRecZeroCoeEq {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : logLeNatAbs x = logLeNatAbs y) : withZeroMultiplicative_3 x = withZeroMultiplicative_3 y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [withZeroMultiplicative_3, WithZero.map'_coe]
      congr 1

end arithmeticCarrier_2

namespace arithmeticCarrier_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma supIdentityEq_2 (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (maxCoordinateValuation w' a) = withZeroMultiplicative_3 (maxCoordinateValuation w a) := by
  simp only [maxCoordinateValuation, supIdentity_21, H]

lemma mapDivMapPowEq (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (maxWronskianRatio D w' a) = withZeroMultiplicative_3 (maxWronskianRatio D w a) := by
  simp only [maxWronskianRatio, map_div₀, map_pow, supIdentity_21, H, supIdentityEq_2 w w' H]

lemma nonnegativeIdentity_28 (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (pairedWronskianRatio D w' a) = withZeroMultiplicative_3 (pairedWronskianRatio D w a) := by
  simp only [pairedWronskianRatio, map_div₀, map_pow, maxIdentity_118, H, supIdentityEq_2 w w' H]

lemma mapDivMaxIdentityEq (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (firstPairValuationRatio w' a) = withZeroMultiplicative_3 (firstPairValuationRatio w a) := by
  simp only [firstPairValuationRatio, map_div₀, maxIdentity_118, H, supIdentityEq_2 w w' H]

lemma mapDivMapPowEq_4 (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (eighthPowerGapRatio w' a) = withZeroMultiplicative_3 (eighthPowerGapRatio w a) := by
  simp only [eighthPowerGapRatio, map_div₀, map_pow, H, supIdentityEq_2 w w' H]

lemma mapDivMapPowEq_2 (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (firstWronskianRatio D w' a) = withZeroMultiplicative_3 (firstWronskianRatio D w a) := by
  simp only [firstWronskianRatio, map_div₀, map_pow, H, supIdentityEq_2 w w' H]

lemma mapDivMapMulEq (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (weightedWronskianRatio D w' a) = withZeroMultiplicative_3 (weightedWronskianRatio D w a) := by
  simp only [weightedWronskianRatio, map_div₀, map_mul, map_pow, maxIdentity_118, mapDivMapPowEq w w' H, mapDivMapPowEq_4 w w' H, mapDivMaxIdentityEq w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma supNonnegative_2 (a : Fin 4 → F) : Z (maxCoordinateValuation w a) := supInProof_3 _ _ fun _ => hw _
lemma supSupNonnegative (a : Fin 4 → F) : Z (maxWronskianRatio D w a) :=
  divEqMulInvSucc (supInProof_3 _ _ fun _ => hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma nonnegativeInProof_8 (a : Fin 4 → F) : Z (pairedWronskianRatio D w a) := divEqMulInvSucc (maxInProof_69 (hw _) (hw _)) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma maxSupNonnegative (a : Fin 4 → F) : Z (firstPairValuationRatio w a) := divEqMulInvSucc (maxInProof_69 (hw _) (hw _)) (supNonnegative_2 w hw a)
lemma supNonnegative (a : Fin 4 → F) : Z (eighthPowerGapRatio w a) := divEqMulInvSucc (hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma supNonnegativeSup (a : Fin 4 → F) : Z (firstWronskianRatio D w a) := divEqMulInvSucc (hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma supNonnegativeSup_2 (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (scaledMinorValuationRatio D w δ a k) :=
  divEqMulInvSucc (hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma supInProof_4 (δ : F → F) (a : Fin 4 → F) : Z (maxScaledMinorRatio D w δ a) := supInProof_3 _ _ fun k => supNonnegativeSup_2 w hw δ a k

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma mapDivMapPowEq_3 (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : withZeroMultiplicative_3 (scaledMinorValuationRatio D w' δ a k) = withZeroMultiplicative_3 (scaledMinorValuationRatio D w δ a k) := by
  simp only [scaledMinorValuationRatio, map_div₀, map_pow, H, supIdentityEq_2 w w' H]

lemma supIdentityEq (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (δ : F → F) (a : Fin 4 → F) :
    withZeroMultiplicative_3 (maxScaledMinorRatio D w' δ a) = withZeroMultiplicative_3 (maxScaledMinorRatio D w δ a) := by
  simp only [maxScaledMinorRatio, supIdentity_21, mapDivMapPowEq_3 w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

omit [Field F] in
lemma finCasesEq_10 (b : Fin 4 → F) (i : Fin 4) : existsFrameFlat b i = b (σ i) := by
  fin_cases i <;> rfl

lemma iIdentity_6 (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

omit [Field F] in
lemma aIdentity_28 (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext i; rw [finCasesEq_10, finCasesEq_10, iIdentity_6]

lemma unfoldLeAntisymmEq (w : Valuation F Γ) (b : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [finCasesEq_10]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = existsFrameFlat b (σ i) := by rw [finCasesEq_10, iIdentity_6]
      rw [this]; exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ _)

lemma equivPermIdentity_10 (b : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D (existsFrameFlat b) i j = coordinateWronskian D b (σ i) (σ j) := by
  simp only [coordinateWronskian, finCasesEq_10]

lemma unfoldLeAntisymmEq_2 (w : Valuation F Γ) (b : Fin 4 → F) : maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [equivPermIdentity_10]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : coordinateWronskian D b q.1 q.2 = coordinateWronskian D (existsFrameFlat b) (σ q.1) (σ q.2) := by rw [equivPermIdentity_10, iIdentity_6, iIdentity_6]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma matrixDetFinThreeEq (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat b) 2 = scaledDifferentialMinor D δ b 0 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring_nf
  simp

lemma subEqMul_13 (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k = 4 * deletedCoordinateMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma succAboveIdentity_3 (a e : Fin 4 → F) (k : Fin 4) : deletedCoordinateMinor D a e k =
    e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]
  ring

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma leSupMemUnivLe (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ maxCoordinateValuation w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma valueNeZero_157 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  intro h
  have := leSupMemUnivLe w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma powBoundInProof_53 (w : Valuation F Γ) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma oneBound_480 (w : Valuation F Γ) (a : Fin 4 → F) : firstPairValuationRatio w a ≤ 1 := by
  unfold firstPairValuationRatio
  by_cases hn : maxCoordinateValuation w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (leSupMemUnivLe w a 0) (leSupMemUnivLe w a 1)

lemma divEqMulInvMulLeMulLeftLe_4 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma nonnegativeBound_14 (w : Valuation F Γ) (a : Fin 4 → F) : firstWronskianRatio D w a ≤ pairedWronskianRatio D w a :=
  divEqMulInvMulLeMulLeftLe_4 (le_max_left _ _)

lemma nonnegativeBound_17 (w : Valuation F Γ) (b : Fin 4 → F) : firstWronskianRatio D w (existsFrameFlat b) ≤ pairedWronskianRatio D w b := by
  unfold firstWronskianRatio pairedWronskianRatio
  rw [unfoldLeAntisymmEq, equivPermIdentity_10]
  exact divEqMulInvMulLeMulLeftLe_4 (le_max_right _ _)

lemma leSupMemUnivLe_7 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    scaledMinorValuationRatio D w δ a k ≤ maxScaledMinorRatio D w δ a :=
  Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)

lemma unfoldEqInProof_66 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    scaledMinorValuationRatio D w δ (existsFrameFlat b) 2 = scaledMinorValuationRatio D w δ b 0 := by
  unfold scaledMinorValuationRatio; rw [matrixDetFinThreeEq, unfoldLeAntisymmEq]

lemma maxBound_89 {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (divEqMulInvMulLeMulLeftLe_4 h) (le_max_left _ _)
  · refine le_trans (divEqMulInvMulLeMulLeftLe_4 h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma mulIdentity_213 (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma logLeMax (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (k : Fin 4) :
    w (scaledDifferentialMinor D δ' a k) ≤ max (w (scaledDifferentialMinor D δ a k)) (w 8 * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by
  have e := subEqMul_13 (D := D) δ δ' φ a k
  have e' : scaledDifferentialMinor D δ' a k =
      scaledDifferentialMinor D δ a k + 4 * deletedCoordinateMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, succAboveIdentity_3]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * coordinateWronskian D a j l) ≤
      w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * maxCoordinateValuation w a) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (leSupMemUnivLe w a i) _)) (powBoundInProof_53 w a hn j l)
      _ = w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [mulIdentity_213]; ac_rfl

lemma maxBound_110 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (k : Fin 4) :
    scaledMinorValuationRatio D w δ' a k ≤ max (scaledMinorValuationRatio D w δ a k) (w 8 * maxWronskianRatio D w a) := by
  unfold scaledMinorValuationRatio
  apply maxBound_89 (pow_ne_zero _ hn)
  exact logLeMax w δ δ' φ hc a hn k

lemma maxBound_173 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) :
    maxScaledMinorRatio D w δ' a ≤ max (maxScaledMinorRatio D w δ a) (w 8 * maxWronskianRatio D w a) :=
  Finset.sup_le fun k _ => le_trans (maxBound_110 w δ δ' φ hc a hn k)
    (max_le_max (leSupMemUnivLe_7 w δ a k) le_rfl)

lemma addIdentity_717 (a e : Fin 4 → F) :
    deletedCoordinateMinor D a e 2 = e 0 * coordinateWronskian D a 1 3 - e 1 * coordinateWronskian D a 0 3 + e 3 * coordinateWronskian D a 0 1 := by
  rw [succAboveIdentity_3]; rfl

lemma maxBound_68 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) :
    scaledMinorValuationRatio D w δ' a 2 ≤ max (scaledMinorValuationRatio D w δ a 2) (w 8 * max (firstPairValuationRatio w a * maxWronskianRatio D w a) (firstWronskianRatio D w a)) := by
  unfold scaledMinorValuationRatio
  apply maxBound_89 (pow_ne_zero _ hn)
  have e := subEqMul_13 (D := D) δ δ' φ a 2
  have e' : scaledDifferentialMinor D δ' a 2 =
      scaledDifferentialMinor D δ a 2 + 4 * deletedCoordinateMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, addIdentity_717]
  set M := max (firstPairValuationRatio w a * maxWronskianRatio D w a) (firstWronskianRatio D w a)
  have hem : firstPairValuationRatio w a * maxCoordinateValuation w a = max (w (a 0)) (w (a 1)) := by unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  have hpn : firstWronskianRatio D w a * maxCoordinateValuation w a ^ 2 = w (coordinateWronskian D a 0 1) := by
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * coordinateWronskian D a j l) ≤
      w 2 * (M * maxCoordinateValuation w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ firstPairValuationRatio w a * maxCoordinateValuation w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (firstPairValuationRatio w a * maxCoordinateValuation w a)) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (powBoundInProof_53 w a hn j l)
      _ = w 2 * ((firstPairValuationRatio w a * maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * maxCoordinateValuation w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * coordinateWronskian D a 0 1) ≤ w 2 * (M * maxCoordinateValuation w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * maxCoordinateValuation w a) * (firstWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (leSupMemUnivLe w a 3) _)) le_rfl
      _ = w 2 * (firstWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * maxCoordinateValuation w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * maxCoordinateValuation w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * maxCoordinateValuation w a ^ 3 := by rw [mulIdentity_213]; ac_rfl

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma oneStrictBound_43 (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma aevalMembership_14 (finsuppStrictBound w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (hZImpl : ∀ g, Z (finsuppStrictBound g))
    (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (finsuppStrictBound g)) (hc : ∀ g, finsuppStrictBound (δ' g - δ0 g - φ * D g) ≤ finsuppStrictBound 2 * finsuppStrictBound g)
    (h2 : finsuppStrictBound 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : ToMultisetCondition D finsuppStrictBound δ0 b) :
    ToMultisetCondition D w' δ' b ∨ (¬ firstPairValuationRatio finsuppStrictBound b < 1 ∧ ToMultisetCondition D w' δ' (existsFrameFlat b)) := by
  have hn : maxCoordinateValuation finsuppStrictBound b ≠ 0 := valueNeZero_157 finsuppStrictBound b hb
  have h8Impl := oneStrictBound_43 finsuppStrictBound h2
  unfold ToMultisetCondition at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold ToMultisetCondition
    have symbolInProof_4 : firstPairValuationRatio w' b < 1 := by
      apply xLtY_7
      rw [mapDivMaxIdentityEq finsuppStrictBound w' H, map_one]
      simpa using withZeroRecZeroCoeLt (maxSupNonnegative finsuppStrictBound hZImpl b) inrMapOne hem
    rw [ite_eq_left symbolInProof_4]
    have hpos : 0 < firstPairValuationRatio finsuppStrictBound b * maxWronskianRatio D finsuppStrictBound b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply xLtY_7
      rw [mapDivMapPowEq_2 finsuppStrictBound w' H, map_mul, mapDivMaxIdentityEq finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H, ← map_mul]
      exact withZeroRecZeroCoeLt (supNonnegativeSup finsuppStrictBound hZImpl b) (unfoldMapMul_2 (maxSupNonnegative finsuppStrictBound hZImpl b) (supSupNonnegative finsuppStrictBound hZImpl b)) r1
    · have hm : scaledMinorValuationRatio D finsuppStrictBound δ' b 2 < firstPairValuationRatio finsuppStrictBound b * maxWronskianRatio D finsuppStrictBound b := by
        refine lt_of_le_of_lt (maxBound_68 finsuppStrictBound δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos h8Impl
      apply xLtY_7
      rw [mapDivMapPowEq_3 finsuppStrictBound w' H, map_mul, mapDivMaxIdentityEq finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H, ← map_mul]
      exact withZeroRecZeroCoeLt (supNonnegativeSup_2 finsuppStrictBound hZImpl δ' b 2) (unfoldMapMul_2 (maxSupNonnegative finsuppStrictBound hZImpl b) (supSupNonnegative finsuppStrictBound hZImpl b)) hm
  · obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ := R
    have e1 : firstPairValuationRatio finsuppStrictBound b = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp hem)
    have hep : 0 < maxWronskianRatio D finsuppStrictBound b := lt_of_le_of_lt zero_le r2
    have hjm : maxScaledMinorRatio D finsuppStrictBound δ' b < maxWronskianRatio D finsuppStrictBound b :=
      lt_of_le_of_lt (maxBound_173 finsuppStrictBound δ0 δ' φ hc b hn) (max_lt addBound (mul_lt_of_lt_one_left hep h8Impl))
    have hMapOneIdentity_3 : withZeroMultiplicative_3 (firstPairValuationRatio w' b) = 1 := by rw [mapDivMaxIdentityEq finsuppStrictBound w' H, e1, map_one]
    have hMapOneIdentity_4 : withZeroMultiplicative_3 (firstPairValuationRatio w' (existsFrameFlat b)) = 1 := by rw [mapDivMaxIdentityEq finsuppStrictBound w' H, tendstoGtAtTop, map_one]
    have hNonnegativeEqBy_10 : withZeroMultiplicative_3 (pairedWronskianRatio D w' b) < withZeroMultiplicative_3 (maxWronskianRatio D w' b) := by
      rw [nonnegativeIdentity_28 finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H]; exact withZeroRecZeroCoeLt (nonnegativeInProof_8 finsuppStrictBound hZImpl b) (supSupNonnegative finsuppStrictBound hZImpl b) r2
    have hByIdentity_394 : withZeroMultiplicative_3 (maxScaledMinorRatio D w' δ' b) < withZeroMultiplicative_3 (maxWronskianRatio D w' b) := by
      rw [supIdentityEq finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H]; exact withZeroRecZeroCoeLt (supInProof_4 finsuppStrictBound hZImpl δ' b) (supSupNonnegative finsuppStrictBound hZImpl b) hjm
    have hNonnegativeEqMonotone : withZeroMultiplicative_3 (firstWronskianRatio D w' b) ≤ withZeroMultiplicative_3 (pairedWronskianRatio D w' b) := monotoneInProof_35 (nonnegativeBound_14 w' b)
    have hMonotoneIdentity_6 : withZeroMultiplicative_3 (scaledMinorValuationRatio D w' δ' b 2) ≤ withZeroMultiplicative_3 (maxScaledMinorRatio D w' δ' b) := monotoneInProof_35 (leSupMemUnivLe_7 w' δ' b 2)
    by_cases hb1 : firstPairValuationRatio w' b < 1
    · left; unfold ToMultisetCondition; rw [ite_eq_left hb1]
      constructor
      · apply xLtY_7; rw [map_mul, hMapOneIdentity_3, one_mul]; exact lt_of_le_of_lt hNonnegativeEqMonotone hNonnegativeEqBy_10
      · apply xLtY_7; rw [map_mul, hMapOneIdentity_3, one_mul]; exact lt_of_le_of_lt hMonotoneIdentity_6 hByIdentity_394
    · by_cases hx1 : firstPairValuationRatio w' (existsFrameFlat b) = 1
      · left; unfold ToMultisetCondition; rw [ite_eq_right hb1]
        refine ⟨hx1, ?_, xLtY_7 hNonnegativeEqBy_10, xLtY_7 hByIdentity_394⟩
        apply xLtY_7
        rw [mapDivMapPowEq_4 finsuppStrictBound w' H, map_one]
        simpa using withZeroRecZeroCoeLt (supNonnegative finsuppStrictBound hZImpl b) inrMapOne r1
      · right
        refine ⟨hem, ?_⟩
        have hx : firstPairValuationRatio w' (existsFrameFlat b) < 1 := lt_of_le_of_ne (oneBound_480 _ _) hx1
        unfold ToMultisetCondition; rw [ite_eq_left hx, unfoldLeAntisymmEq_2]
        constructor
        · apply xLtY_7; rw [map_mul, hMapOneIdentity_4, one_mul]
          exact lt_of_le_of_lt (monotoneInProof_35 (nonnegativeBound_17 w' b)) hNonnegativeEqBy_10
        · apply xLtY_7; rw [map_mul, hMapOneIdentity_4, one_mul, unfoldEqInProof_66]
          exact lt_of_le_of_lt (monotoneInProof_35 (leSupMemUnivLe_7 w' δ' b 0)) hByIdentity_394

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

lemma withZeroRecZeroCoeEq_3 {x y : Γ} (h : withZeroMultiplicative_3 x = withZeroMultiplicative_3 y) : logLeNatAbs x = logLeNatAbs y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (iffWithZeroRecZeroCoe_3.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (iffWithZeroRecZeroCoe_3.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [withZeroMultiplicative_3, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma notTrueFalseEqTrueEq (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    subMemSubmodule a ζ (i, !s) = existsFrameFlat (subMemSubmodule a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [subMemSubmodule, resultantIffRoots, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [aIdentity_28]

lemma finCasesMatrixEq (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (existsFrameFlat b) k = scaledDifferentialMinor D δ b (σ k) := by
  fin_cases k <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove, σ] <;> ring_nf <;>
    simp

lemma unfoldLeAntisymmEq_56 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat b) = maxScaledMinorRatio D w δ b := by
  have e : ∀ k, scaledMinorValuationRatio D w δ (existsFrameFlat b) k = scaledMinorValuationRatio D w δ b (σ k) := by
    intro k; unfold scaledMinorValuationRatio; rw [finCasesMatrixEq, unfoldLeAntisymmEq]
  unfold maxScaledMinorRatio
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact leSupMemUnivLe_7 w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← iIdentity_6 k, ← e]; exact leSupMemUnivLe_7 w δ (existsFrameFlat b) _

lemma nonnegativeIdentity_5 (w : Valuation F Γ) (b : Fin 4 → F) : pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio; rw [unfoldLeAntisymmEq, equivPermIdentity_10, equivPermIdentity_10, max_comm]; rfl

lemma unfoldEqInProof_12 (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio; rw [unfoldLeAntisymmEq]
  congr 2
  unfold eighthPowerDifference
  simp only [finCasesEq_10]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma unfoldIfNeg_2 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : ToMultisetCondition D w δ b) (hem : ¬ firstPairValuationRatio w b < 1) :
    ToMultisetCondition D w δ (existsFrameFlat b) := by
  unfold ToMultisetCondition at R ⊢
  rw [ite_eq_right hem] at R
  obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ := R
  rw [ite_eq_right (by rw [tendstoGtAtTop]; exact lt_irrefl 1), aIdentity_28, unfoldEqInProof_12 w b hb, nonnegativeIdentity_5,
    unfoldLeAntisymmEq_2, unfoldLeAntisymmEq_56]
  exact ⟨le_antisymm (oneBound_480 _ _) (not_lt.mp hem), r1, r2, addBound⟩

lemma nonnegativeNeZero (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) : pairedWronskianRatio D w b ≠ 0 := by
  unfold pairedWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_157 w b hs.ne))
  intro h
  have := le_max_left (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.atTopAlgebraMap 0 1 (by decide) this

lemma valueNeZero_346 (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) : firstWronskianRatio D w b ≠ 0 := by
  unfold firstWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_157 w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.atTopAlgebraMap 0 1 (by decide)

lemma valueNeZero_266 (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) : maxWronskianRatio D w b ≠ 0 := by
  intro h
  have := powBoundInProof_53 (D := D) w b (valueNeZero_157 w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.atTopAlgebraMap 0 1 (by decide) this

lemma valueNeZero_600 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) :
    maxNonnegative_3 D w δ b ≠ 0 := by
  have h : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (nonnegativeNeZero w b hs) (valueNeZero_266 w b hs))
  have hle : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≤ maxNonnegative_3 D w δ b := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma valueNeZero_387 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : SubMatrixRelEqCases D a)
    (hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a ζ q)) : xi2 D w δ a ζ ≠ 0 := by
  unfold xi2
  split_ifs with h1 h2
  · exact valueNeZero_600 w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (valueNeZero_346 w _ (hs _)) (valueNeZero_266 w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (valueNeZero_266 w a ha)

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

def RealRangeCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) → ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
  eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 8 →
  logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) =
    logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))

def SearchProcedureCondition_2 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

theorem reduce (hI : RealRangeCondition) (hO : SearchProcedureCondition_2) : AlgPlaceMaxCondition := by
  intro arithmeticAllDegreesForm hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ d g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun d g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : ∀ d, S.w d 2 < 1 := fun d => xLtY_7 (by
    rw [H d, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ ha
  have carrierInProof_16 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (h2InProof_3 d) (S.ap d) hζ ha
  have hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q => (hC0Impl q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨valueNeZero_387 _ _ a _ ha hs, fun d => ⟨valueNeZero_387 _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) →
        ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
        logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) =
          logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
      intro q tendstoGtAtTop fractionRingAlgebraMap
      rw [((carrierInProof_16 d) q).2 fractionRingAlgebraMap |>.1, (hC0Impl q).2 tendstoGtAtTop |>.1]
      by_cases hnb :
          eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha arithmeticAllDegreesForm hC tendstoGtAtTop fractionRingAlgebraMap hnb
      · have hNbNonneg :
            ¬ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply xLtY_7
          rw [mapDivMapPowEq_4 _ _ (H d), map_pow, mapDivMaxIdentityEq _ _ (H d), ← map_pow]
          exact withZeroRecZeroCoeLt (supNonnegative _ hZImpl _) (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8) h
        apply withZeroRecZeroCoeEq_3
        unfold maxNonnegative_3
        rw [ite_eq_right hnb, ite_eq_right hNbNonneg]
        simp only [maxIdentity_118, map_pow, map_mul, map_zero, nonnegativeIdentity_28 _ _ (H d), mapDivMapPowEq _ _ (H d),
          mapDivMapMulEq _ _ (H d)]
    by_cases hR : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases aevalMembership_14 S.finsuppStrictBound (S.w d) S.δ0 (S.δ d) φ hZImpl (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, !s)) := by
          rw [notTrueFalseEqTrueEq]; exact unfoldIfNeg_2 _ _ _ (hs _).eq hq hem
        have h1Impl : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, !s)) := by
          rw [notTrueFalseEqTrueEq]; exact h1
        exact key _ hq' h1Impl
    · exact hO K F D S a z d hz ha arithmeticAllDegreesForm hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases aevalMembership_14 S.finsuppStrictBound (S.w d) S.δ0 (S.δ d) φ hZImpl (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [notTrueFalseEqTrueEq]; exact h1⟩

end arithmeticCarrier_2

namespace arithmeticCarrier_2

def IsAlgClosedCharZeroCondition_11 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  (∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

def DepDistCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  (¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) →
  (∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma maxIdentity_251 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : maxCoordinateValuation w a ≠ 0) : max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ' a) = max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) := by
  have h8Impl : w 8 ≤ 1 := (oneStrictBound_43 w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * maxWronskianRatio D w a) → max (maxWronskianRatio D w a) x ≤ max (maxWronskianRatio D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le h8Impl) (le_max_left _ _)
  exact le_antisymm (hle _ _ (maxBound_173 w δ δ' φ hc a hn)) (hle _ _ (maxBound_173 w δ' δ (-φ) hc' a hn))

end

theorem algebraMapInProof_90 (hR : IsAlgClosedCharZeroCondition_11) (hC : DepDistCondition) : SearchProcedureCondition_2 := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl
  by_cases hInsertNotMem : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem
  by_cases detFinThree_13 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem detFinThree_13
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have hE0 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply detFinThree_13
    refine ⟨q, xLtY_7 ?_⟩
    rw [mapDivMaxIdentityEq _ _ H, map_one]
    simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hq
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold xi2
  rw [dite_eq_right hInsertNotMem, dite_eq_right detFinThree_13, dite_eq_right hR0Impl, dite_eq_right hE0]
  apply withZeroRecZeroCoeEq_3
  rw [map_pow, map_pow, maxIdentity_118, maxIdentity_118, mapDivMapPowEq _ _ H, supIdentityEq _ _ H, ← maxIdentity_118, ← maxIdentity_118,
    maxIdentity_251 S.finsuppStrictBound S.δ0 (S.δ d) φ hc h2 a (valueNeZero_157 _ a ha.ne)]

theorem reduceAlgebraMap (hI : RealRangeCondition) (hR : IsAlgClosedCharZeroCondition_11) (hC : DepDistCondition) : AlgPlaceMaxCondition := reduce hI (algebraMapInProof_90 hR hC)

end arithmeticCarrier_2

namespace arithmeticCarrier_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma oneIdentity_122 (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma maxIdentity_208 (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (leSupMemUnivLe w b 0) (leSupMemUnivLe w b 1)) (max_le (leSupMemUnivLe w b 2) (leSupMemUnivLe w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma oneIdentityMaxIdentityEq (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := by
  have h1 := oneIdentity_122 w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [maxIdentity_208, maxIdentity_208]
  fin_cases i <;> cases s <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, h1, max_comm, max_left_comm]

lemma iffOneIdentityUnfold (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : maxCoordinateValuation w a ≠ 0)
    (q : Fin 3 × Bool) :
    firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 ↔ w (a (P q).1) < maxCoordinateValuation w a ∧ w (a (P q).2) < maxCoordinateValuation w a := by
  have h1 := oneIdentity_122 w ζ hζ
  unfold firstPairValuationRatio
  rw [oneIdentityMaxIdentityEq w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, h1, P]

lemma mIdentity_62 (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma aevalIdentity_8 (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (_hn : maxCoordinateValuation w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < maxCoordinateValuation w a) (h2 : w (a j) < maxCoordinateValuation w a) (h3 : w (a k) < maxCoordinateValuation w a) : False := by
  have hl : ∃ l, w (a l) = maxCoordinateValuation w a ∧ ∀ m, m ≠ l → w (a m) < maxCoordinateValuation w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := mIdentity_62 i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < maxCoordinateValuation w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have hLogEqLogNonneg_13 : w (a l ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this

lemma qIdentity_41 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordinateValuation w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) (h' : firstPairValuationRatio w (subMemSubmodule a ζ q') < 1) : q = q' := by
  rw [iffOneIdentityUnfold w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (aevalIdentity_8 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (aevalIdentity_8 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim



end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma derivationLeibnizEq_2 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (coordinateWronskian D (subMemSubmodule a ζ (2, false)) 0 1) = w (coordinateWronskian D a 0 3) := by
  have e : coordinateWronskian D (subMemSubmodule a ζ (2, false)) 0 1 = ζ * coordinateWronskian D a 0 3 := by
    simp [coordinateWronskian, subMemSubmodule, resultantIffRoots, evalEqZero_3, Derivation.leibniz, hD]; ring
  rw [e, map_mul, oneIdentity_122 w ζ hζ, one_mul]

lemma derivationLeibnizEq_4 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (coordinateWronskian D (subMemSubmodule a ζ (2, true)) 0 1) = w (coordinateWronskian D a 2 1) := by
  have e : coordinateWronskian D (subMemSubmodule a ζ (2, true)) 0 1 = ζ * coordinateWronskian D a 2 1 := by
    simp [coordinateWronskian, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Derivation.leibniz, hD]; ring
  rw [e, map_mul, oneIdentity_122 w ζ hζ, one_mul]

lemma finCasesDoneEq_2 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (coordinateWronskian D (subMemSubmodule a ζ q) 0 1) = w (coordinateWronskian D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [coordinateWronskian, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, P]; done)
    | exact derivationLeibnizEq_2 w a ζ hζ hD
    | exact derivationLeibnizEq_4 w a ζ hζ hD

lemma unfoldDivLeIffLe_2 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool) : firstWronskianRatio D w (subMemSubmodule a ζ q) ≤ maxWronskianRatio D w a := by
  unfold firstWronskianRatio
  rw [oneIdentityMaxIdentityEq w a ζ hζ, finCasesDoneEq_2 w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact powBoundInProof_53 w a hn _ _

lemma maxIdentity_22 {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma maxIdentity_219 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool)
    (hs : SubMatrixRelEqCases D (subMemSubmodule a ζ q)) (he : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) (hR : ¬ ToMultisetCondition D w δ (subMemSubmodule a ζ q)) :
    max (firstWronskianRatio D w (subMemSubmodule a ζ q) * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ' (subMemSubmodule a ζ q) 2 ^ 2) =
      max (firstWronskianRatio D w (subMemSubmodule a ζ q) * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ (subMemSubmodule a ζ q) 2 ^ 2) := by
  set c := subMemSubmodule a ζ q
  have hnc : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := maxBound_68 w δ δ' φ hc c hnc
  have e2 := maxBound_68 w δ' δ (-φ) hc' c hnc
  have h8Impl := oneStrictBound_43 w h2
  unfold ToMultisetCondition at hR
  rw [ite_eq_left he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (firstPairValuationRatio w c * maxWronskianRatio D w c) (firstWronskianRatio D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine maxIdentity_22 e1 e2 ?_
    calc (w 8 * firstWronskianRatio D w c) ^ 2 ≤ firstWronskianRatio D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le h8Impl.le) 2
      _ = firstWronskianRatio D w c * firstWronskianRatio D w c := sq _
      _ ≤ firstWronskianRatio D w c * maxWronskianRatio D w a := mul_le_mul_right (unfoldDivLeIffLe_2 w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < firstPairValuationRatio w c * maxWronskianRatio D w c := lt_of_le_of_lt zero_le hB
    have hm0 : firstPairValuationRatio w c * maxWronskianRatio D w c ≤ scaledMinorValuationRatio D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (firstPairValuationRatio w c * maxWronskianRatio D w c) < scaledMinorValuationRatio D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos h8Impl) hm0
    have hle : scaledMinorValuationRatio D w δ c 2 ≤ scaledMinorValuationRatio D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have hgeImpl : scaledMinorValuationRatio D w δ' c 2 ≤ scaledMinorValuationRatio D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm hgeImpl hle]

end

lemma maxIdentity_233 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, withZeroMultiplicative_3 (w' g) = withZeroMultiplicative_3 (w g)) (δ : F → F) (a c : Fin 4 → F) :
    withZeroMultiplicative_3 (max (firstWronskianRatio D w' c * maxWronskianRatio D w' a) (scaledMinorValuationRatio D w' δ c 2 ^ 2) ^ 2) =
      withZeroMultiplicative_3 (max (firstWronskianRatio D w c * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, maxIdentity_118, map_mul, mapDivMapPowEq_2 w w' H, mapDivMapPowEq w w' H, mapDivMapPowEq_3 w w' H]

def ArithmeticCarrier_5 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  (¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) →
  (¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) →
  (∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

theorem algebraMapSwap (hV : ArithmeticCarrier_5) : DepDistCondition := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem detFinThree_13
  by_cases hE0 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q =>
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hq0Impl := hE0.choose_spec
  have hNatDegreeStrictBound := detFinThree_13.choose_spec
  have hAlgebraMapEqBy_64 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) hE0.choose) < 1 := by
    apply xLtY_7
    rw [mapDivMaxIdentityEq _ _ H, map_one]
    simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hq0Impl
  have heq : detFinThree_13.choose = hE0.choose :=
    qIdentity_41 (S.w d) a _ hζ ha.eq (valueNeZero_157 _ a ha.ne) _ _ hNatDegreeStrictBound hAlgebraMapEqBy_64
  unfold xi2
  rw [dite_eq_right hInsertNotMem, dite_eq_left detFinThree_13, dite_eq_right hR0Impl, dite_eq_left hE0, heq]
  apply withZeroRecZeroCoeEq_3
  rw [maxIdentity_233 S.finsuppStrictBound (S.w d) H,
    maxIdentity_219 S.finsuppStrictBound S.δ0 (S.δ d) φ hc h2 a _ hζ hD (valueNeZero_157 _ a ha.ne) _ (hs _) hq0Impl
    (fun h => hR0Impl ⟨_, h⟩)]

theorem detFinThree_9 (hI : RealRangeCondition) (hR : IsAlgClosedCharZeroCondition_11) (hV : ArithmeticCarrier_5) : AlgPlaceMaxCondition := reduceAlgebraMap hI hR (algebraMapSwap hV)

end arithmeticCarrier_2

namespace arithmeticCarrier_2

lemma zeroLtIffPowNeZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = maxCoordinateValuation w c := by
  have hN := valueNeZero_157 w c hs.ne
  have hNLeP : 0 < maxCoordinateValuation w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hEquivPermEqLtTrans : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    have h1 : eighthPowerGapRatio w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (oneBound_480 w c))
    unfold eighthPowerGapRatio at h1; rwa [div_lt_one₀ hNLeP] at h1
  have h01Impl : w (c 0) = w (c 1) := by
    by_contra hNeInProof
    have key : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold eighthPowerDifference
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by unfold eighthPowerGapRatio firstPairValuationRatio; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    unfold ToMultisetCondition at hr
    split_ifs at hr with hem
    · have h4 := maxIdentity_208 w c
      have hlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
        unfold firstPairValuationRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (leSupMemUnivLe w c 2) (leSupMemUnivLe w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold firstPairValuationRatio at h1
      rw [unfoldLeAntisymmEq, div_eq_one_iff_eq hN] at h1
      simpa [existsFrameFlat] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra hNeInProof
    have e : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
    have key : w (eighthPowerDifference c) = maxCoordinateValuation w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt hEquivPermEqLtTrans)
  refine ⟨h01Impl, ?_⟩
  rw [← hm, h23, max_self]

lemma subEqEquivPerm_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : eighthPowerDifference c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    equivPermLam_2 D δ' c - equivPermLam_2 D δ c =
      eighthPowerDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (coordinateWronskian D c 3 1 / p) ^ 2 *
        ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) /
          (2 * (eighthPowerDifference c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (eighthPowerDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (coordinateWronskian D c 3 1 / p) ^ 2 -
          coordinateWronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have h8Impl : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have realInProof_52 : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hEquivPermEqPow_5 : D (eighthPowerDifference c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold eighthPowerDifference; rw [map_sub, h8Impl, h8Impl]
  have hcompG : D (eighthPowerDifference c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      eighthPowerDifference c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hEquivPermEqPow_5, h8Impl]
    field_simp
  unfold equivPermLam_2 symbol lam
  rw [hcompG, realInProof_52]
  generalize δ' (eighthPowerDifference c / c 3 ^ 8) = x1
  generalize δ (eighthPowerDifference c / c 3 ^ 8) = x2Impl
  generalize δ' (c 1 / c 3) = powBoundInProof_2
  generalize δ (c 1 / c 3) = powBoundInProof_8
  have hSubEqMvPolynomial : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold eighthPowerDifference coordinateWronskian
  field_simp
  ring

theorem powLeMax_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) :
    w (equivPermLam_2 D δ' c - equivPermLam_2 D δ c) ^ 2 ≤ max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) := by
  by_cases memComplSingletonIff : (2 : F) = 0
  · have e : ∀ d : F → F, equivPermLam_2 D d c = 0 := fun d => by simp [equivPermLam_2, memComplSingletonIff]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have hNeInProof := hs.ne
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨h01Impl, h3⟩ := zeroLtIffPowNeZeroEq D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (coordinateWronskian D c q.1 q.2))
  have hIsMaximalEqIdeal : ∀ i j, w (coordinateWronskian D c i j) ≤ w (coordinateWronskian D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := coordinateWronskian D c q.1 q.2 with hSpanIdentity
  have hAddNeOff_2 : w (coordinateWronskian D c 0 1) ≠ 0 := hw0 (hs.atTopAlgebraMap 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := hIsMaximalEqIdeal 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact hAddNeOff_2 this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := by
    rcases le_total (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have hIooIdentity_2 : w (coordinateWronskian D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at hIooIdentity_2
    exact hAddNeOff_2 hIooIdentity_2
  have hem : firstPairValuationRatio w c = w (c 1 / c 3) := by unfold firstPairValuationRatio; rw [h01Impl, max_self, map_div₀, h3]
  have hEquivPermIdentity_2 : eighthPowerGapRatio w c = w (eighthPowerDifference c / c 3 ^ 8) := by unfold eighthPowerGapRatio; rw [map_div₀, map_pow, h3]
  have hEquivIdentity_6 : maxWronskianRatio D w c = w (p / c 3 ^ 2) := by unfold maxWronskianRatio; rw [hq, map_div₀, map_pow, h3]
  have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w c = w (r / c 3 ^ 2) := by unfold pairedWronskianRatio; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with hAEqAdd
  set B := eighthPowerDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with hBdefImpl
  have hExpEqBy_4 : w 8 ≤ 1 := (oneStrictBound_43 w h2).le
  have hs1 : w (coordinateWronskian D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact hIsMaximalEqIdeal 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (hNeInProof 3)), h3]; exact leSupMemUnivLe w c 1
  have ht1Impl : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, h01Impl, div_self (hw0 (hNeInProof 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact hIooIdentity_2)
      _ = 1 := one_mul 1
  have hG : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNeInProof 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hu1 : w ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) /
      (2 * (eighthPowerDifference c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero memComplSingletonIff hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero memComplSingletonIff hH)), map_mul]; exact hc _
  have hBs : w (B * (coordinateWronskian D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (coordinateWronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 ht1Impl) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (equivPermLam_2 D δ' c - equivPermLam_2 D δ c) ≤ max (w A) (w B) := by
    rw [subEqEquivPerm_5 D δ δ' φ c p r hNeInProof hbe memComplSingletonIff hp0 hr0, ← hBdefImpl, ← hAEqAdd]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have hinImpl : w (B * (coordinateWronskian D c 3 1 / p) ^ 2 -
          coordinateWronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' hExpEqBy_4 hu2) hinImpl
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by rw [hem]; exact hw0 hH
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := by rw [hEquivPermIdentity_2]; exact hw0 hG
  have hExpIdentity_7 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) ≤ weightedWronskianRatio D w c := by
    unfold weightedWronskianRatio
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hEmNeZero)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hNbNonneg) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * firstPairValuationRatio w c ^ 8 ≤ 1 * firstPairValuationRatio w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = firstPairValuationRatio w c ^ 8 := one_mul _
  have hPowEqSqSqrt_2 : w B ^ 2 = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) := by
    rw [hEquivIdentity_6, hEquivPermIdentity_2, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [hBdefImpl]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have hMvPolynomialIdentity_6 : w A = pairedWronskianRatio D w c * maxWronskianRatio D w c := by rw [hNonnegativeEqUnfold_2, hEquivIdentity_6, hAEqAdd, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, hPowEqSqSqrt_2] at hsq
    exact le_trans hsq (le_trans hExpIdentity_7 (le_max_right _ _))
  · rw [max_eq_left h, hMvPolynomialIdentity_6] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma mulBoundInProof_294 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma powBoundInProof_1388 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := mulBoundInProof_294 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma powBoundInProof_1133 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := powBoundInProof_1388 w δ hap h2 x (δ x) (by simp)
  have s2 := powBoundInProof_1388 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have s3Impl := powBoundInProof_1388 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have e3Impl : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, e3Impl] at s3Impl
  exact s3Impl

lemma subLtOne_45 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have p3Impl : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have primrecGtPair : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, p3Impl, one_mul]
  have primrecGt : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ primrecGtPair
  have mulVecAddMulVecSmul : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, primrecGtPair, primrecGt, one_mul]
  rw [mulVecAddMulVecSmul] at h8Impl
  exact lt_irrefl _ h8Impl

lemma powBoundInProof_1894 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (tailInProof_5 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := subLtOne_45 w h2 A hA tailInProof_5
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have hEvalDistinct : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have hAlgebraMapMembership := hR A hA1
  have hPowBoundIdentity_17 := powBoundInProof_1133 w δ hap h2 h
  set G := A ^ 8 - 1 with hGdef
  have hG1Impl : w G ≤ 1 := tailInProof_5.le
  have hMulBoundIdentity_10 := mulBoundInProof_294 w δ hap (h ^ 8) G
  have inlEqInr_2 := mulBoundInProof_294 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [hGdef, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hD2Impl : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, hD2Impl]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = e3Impl at inlEqInr_2
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at hAlgebraMapMembership
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at hPowBoundIdentity_17
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at hMulBoundIdentity_10
  have r1 : w (4 * A ^ 7 * e3Impl / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hEvalDistinct, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w e3Impl ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' hOneBound_37 inlEqInr_2
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' hw2Impl le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans hAlgebraMapMembership (max_le ?_ (max_le hOneBound_37 hG1Impl))
      rw [map_mul]
      exact mul_le_one' hw2Impl (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have addBound : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero memComplSingletonIff (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' hG1Impl hPowBoundIdentity_17
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := hMulBoundIdentity_10
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hG1Impl)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have lastInProof_6 : w (-(4 * A ^ 7 * e3Impl / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) addBound
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) lastInProof_6
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem powLeMax_17 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c) (hem : firstPairValuationRatio w c < 1)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) :
    w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4) := by
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hnp : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have hmxImpl : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
    have := hem; unfold firstPairValuationRatio at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold eighthPowerGapRatio firstPairValuationRatio at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have h01Impl : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (eighthPowerDifference c) = w (c 1) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (eighthPowerDifference c) = w (c 0) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = maxCoordinateValuation w c := by
    apply le_antisymm (leSupMemUnivLe w c 3)
    by_contra h3Impl
    have hlt := not_le.mp h3Impl
    have e4 := maxIdentity_208 w c
    have h2n : w (c 2) = maxCoordinateValuation w c := by
      apply le_antisymm (leSupMemUnivLe w c 2)
      by_contra h2'
      have := max_lt hmxImpl (max_lt (not_le.mp h2') hlt)
      rw [← e4] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(eighthPowerDifference c) := by unfold eighthPowerDifference; linear_combination hs.eq
    have hvImpl : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at hvImpl
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < maxCoordinateValuation w c ^ 8 := pow_lt_pow_left₀ hmxImpl zero_le (by norm_num)
    rw [hvImpl] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, hh1Impl⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have hAevalDistinct_3 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [hh1Impl, mul_zero])
  obtain ⟨A, hA0Impl⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have derivationInProof_133 : w (c 1) = w (c 3) * w h := by rw [hh1Impl, map_mul]
  have symbolInProof_4 : firstPairValuationRatio w c = w h := by
    unfold firstPairValuationRatio; rw [h01Impl, max_self, ← h3, derivationInProof_133, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := h01Impl
      rw [hA0Impl, hh1Impl, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr hAevalDistinct_3)) e
  have hbeqImpl : A ^ 8 - 1 = eighthPowerDifference c / (c 3 * h) ^ 8 := by
    unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
  have hG0Impl : A ^ 8 - 1 ≠ 0 := by
    rw [hbeqImpl]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 hAevalDistinct_3))
    unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  have tailInProof_5 : w (A ^ 8 - 1) < 1 := by
    rw [hbeqImpl, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 hAevalDistinct_3)))), ← hh1Impl]
    rwa [h01Impl, max_self] at hbe
  have symbolInProof_6 : equivPermLam_2 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : eighthPowerDifference c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
    have hq : c 1 / c 3 = h := by rw [hh1Impl]; field_simp
    unfold equivPermLam_2 symbol lam coordinateWronskian
    rw [hg, hq]
    unfold eighthPowerDifference
    rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hradImpl := hr
  unfold ToMultisetCondition at hradImpl
  rw [ite_eq_left hem] at hradImpl
  have hmn := hradImpl.2
  have hT : w (D h) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 1 = c 3 ^ 2 * D h := by
      unfold coordinateWronskian; rw [hh1Impl, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hTuImpl : w (D (h * A)) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold coordinateWronskian; rw [hA0Impl, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * maxWronskianRatio D w c := by
    have hPowIdentity_550 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaledDifferentialMinor D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaledDifferentialMinor
      rw [addIdentity_717]
      simp only [Function.comp_apply]
      unfold coordinateWronskian
      rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaledDifferentialMinor D δ c 2) ≤ w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      have e : w (scaledDifferentialMinor D δ c 2) = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3 := by
        unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← symbolInProof_4]; exact mul_le_mul' le_rfl hmn.le
    have e4 := mulBoundInProof_294 w δ hap (c 3) (h * A)
    have e5 := mulBoundInProof_294 w δ hap (c 3) h
    have hw2Impl : w 2 ≤ 1 := h2.le
    have hOneBound_37 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at e4
    have hrestImpl : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [map_mul, map_mul, map_pow]
      have hinImpl : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * maxWronskianRatio D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' e4 hT
        · rw [map_mul]; exact mul_le_mul' e5 hTuImpl
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * maxWronskianRatio D w c) :=
            mul_le_mul' (mul_le_mul' hOneBound_37 le_rfl) (le_trans hinImpl
              (mul_le_mul' (mul_le_mul' hw2Impl le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have hallImpl : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [hPowIdentity_550]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) hrestImpl
    rw [map_mul, map_pow] at hallImpl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hallImpl
  have hbound := powBoundInProof_1894 D w δ hap h2 memComplSingletonIff ((arithmeticAllDegreesForm K F w δ h2 hap).2) h A hAevalDistinct_3 hA tailInProof_5
    (maxWronskianRatio D w c) hT hY
  rw [← symbolInProof_6, ← symbolInProof_4] at hbound
  calc w (equivPermLam_2 D δ c) ^ 2 ≤ ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma xLeY_31 {x y : Γ} (hx : Z x) (hy : Z y) (h : withZeroMultiplicative_3 x ≤ withZeroMultiplicative_3 y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (withZeroRecZeroCoeLt hy hx (not_le.mp h')))

lemma unfoldLeAntisymmEq_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : maxCoordinateValuation w c = maxCoordinateValuation w a) (hp : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D a (π i) (π j))) :
    maxWronskianRatio D w c = maxWronskianRatio D w a := by
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma mulIdentity_1173 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (coordinateWronskian D (fun k => u k * a (π k)) i j) = w (coordinateWronskian D a (π i) (π j)) := by
  have e : coordinateWronskian D (fun k => u k * a (π k)) i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
    simp only [coordinateWronskian, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma oneIdentityKeyEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 := oneIdentity_122 w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ subMemSubmodule a ζ q = fun k => u k * a (π k) := by
    have oneMemPow : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have powBoundInProof : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have z1Impl : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have z2Impl : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, z1Impl, z2Impl, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, z1Impl, z2Impl, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  obtain ⟨u, π, hπ, hu, hValuationEqOne, hc⟩ := key
  refine unfoldLeAntisymmEq_38 w a _ π hπ (oneIdentityMaxIdentityEq w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact mulIdentity_1173 w a u π hu hValuationEqOne i j

lemma powEqEquivPerm_4 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * coordinateWronskian D b 2 3 = b 3 * b 1 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 0 3 ∧
    b 1 * b 3 ^ 7 * coordinateWronskian D b 2 3 = b 2 * b 0 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination hd
  constructor
  · unfold coordinateWronskian eighthPowerDifference; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold coordinateWronskian eighthPowerDifference; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma nonnegativeLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (he : firstPairValuationRatio w b < 1) : pairedWronskianRatio D w b ≤ max (firstWronskianRatio D w b) (firstPairValuationRatio w b * maxWronskianRatio D w b) := by
  have hn : maxCoordinateValuation w b ≠ 0 := valueNeZero_157 w b hs.ne
  have hn0Impl : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := powBoundInProof_53 w b hn
  have hpn : w (coordinateWronskian D b 0 1) = firstWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hTendstoEqBy : firstPairValuationRatio w b * maxCoordinateValuation w b = max (w (b 0)) (w (b 1)) := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  have subIff_4 : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
    have := he; unfold firstPairValuationRatio at this; rwa [div_lt_one₀ hn0Impl] at this
  have hbe : w (eighthPowerDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (eighthPowerDifference b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := maxCoordinateValuation w b with natDegreeInProof_33
  set M := max (firstWronskianRatio D w b) (firstPairValuationRatio w b * maxWronskianRatio D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) subIff_4
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) subIff_4
  have h2 : w (b 2) = n := le_antisymm (leSupMemUnivLe w b 2) (not_lt.mp fun h =>
    aevalIdentity_8 w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (leSupMemUnivLe w b 3) (not_lt.mp fun h =>
    aevalIdentity_8 w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (coordinateWronskian D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le subIff_4.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (coordinateWronskian D b 0 1)) (t ^ 8 * y) →
      y ≤ maxWronskianRatio D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (coordinateWronskian D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (maxWronskianRatio D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (firstPairValuationRatio w b * n) * (maxWronskianRatio D w b * n ^ 2) := by
          rw [hTendstoEqBy, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((firstPairValuationRatio w b * maxWronskianRatio D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro h0Impl
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, h0Impl, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have ht0Impl : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := powEqEquivPerm_4 (D := D) b hs.eq
  have hSymbol_7 : w (coordinateWronskian D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ ht0Impl
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have htbImpl : t = w (b 0) := max_eq_left h
      apply key _ (w (coordinateWronskian D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (coordinateWronskian D b 2 3) = w (b 0 * b 2 ^ 7 * coordinateWronskian D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, htbImpl]
        _ = w (b 3 * b 1 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * coordinateWronskian D b 0 1)) (w (eighthPowerDifference b * coordinateWronskian D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have htbImpl : t = w (b 1) := max_eq_right h
      apply key _ (w (coordinateWronskian D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (coordinateWronskian D b 2 3) = w (b 1 * b 3 ^ 7 * coordinateWronskian D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, htbImpl]
        _ = w (b 2 * b 0 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * coordinateWronskian D b 0 1)) (w (eighthPowerDifference b * coordinateWronskian D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold pairedWronskianRatio
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 hSymbol_7

lemma powBoundInProof_1320 {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) : eighthPowerGapRatio w b ≤ firstPairValuationRatio w b ^ 8 := by
  unfold eighthPowerGapRatio firstPairValuationRatio
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (eighthPowerDifference b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma powBoundInProof_1469 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    weightedWronskianRatio D w b ≤ (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 4 := by
  unfold weightedWronskianRatio
  set E := firstPairValuationRatio w b
  set P := maxWronskianRatio D w b
  set N := eighthPowerGapRatio w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := powBoundInProof_1320 w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem algebraMapIdentity_263 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (_arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hp : ¬ firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, withZeroMultiplicative_3 (S.w d g) = withZeroMultiplicative_3 (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have hs : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hn : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hnc : maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := valueNeZero_157 _ _ hs.ne
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  have hAlgebraMapNeRatFunc : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := ⟨q, hE0⟩
  have hch : hAlgebraMapNeRatFunc.choose = q := qIdentity_41 S.finsuppStrictBound a _ hζ ha.eq hn _ _ hAlgebraMapNeRatFunc.choose_spec hE0
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a)
        (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold xi2; rw [dite_eq_right hR0Impl, dite_eq_left hAlgebraMapNeRatFunc, hch]
  have detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := xLtY_7 (by
    rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hE0)
  have hPowIdentity_132 := hInsertNotMem
  unfold ToMultisetCondition at hPowIdentity_132
  rw [ite_eq_left detFinThree_13] at hPowIdentity_132
  obtain ⟨r1, r2⟩ := hPowIdentity_132
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  set E := firstPairValuationRatio S.finsuppStrictBound c with hBallIdentity_2
  set P := maxWronskianRatio D S.finsuppStrictBound c with hPdef
  have hMulIdentity_505 : Z (E * P) := unfoldMapMul_2 (maxSupNonnegative _ hZImpl _) (supSupNonnegative _ hZImpl _)
  have hP : maxWronskianRatio D S.finsuppStrictBound a = P := (oneIdentityKeyEq S.finsuppStrictBound a _ hζ hD q).symm
  have hpn : firstWronskianRatio D S.finsuppStrictBound c = E * P := by
    refine le_antisymm (xLeY_31 (supNonnegativeSup _ hZImpl _) hMulIdentity_505 ?_) (not_lt.mp hp)
    have := monotoneInProof_35 r1.le
    rwa [mapDivMapPowEq_2 _ _ H, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, ← map_mul] at this
  have hm : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ E * P := by
    have hmdImpl : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ≤ E * P := by
      refine xLeY_31 (supNonnegativeSup_2 _ hZImpl _ _ _) hMulIdentity_505 ?_
      have := monotoneInProof_35 r2.le
      rwa [mapDivMapPowEq_3 _ _ H, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, ← map_mul] at this
    have := maxBound_68 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le hmdImpl (mul_le_of_le_one_left zero_le (oneStrictBound_43 _ h2).le))
  have hN : pairedWronskianRatio D S.finsuppStrictBound c = E * P := by
    refine le_antisymm ?_ (hpn ▸ nonnegativeBound_14 _ _)
    have := nonnegativeLeMax_2 S.finsuppStrictBound c hs hE0
    rwa [hpn, max_self] at this
  have hE1 : E ≤ 1 := oneBound_480 _ _
  have numInProof_6 : E * P ≤ P := mul_le_of_le_one_left zero_le hE1
  set T := (pairedWronskianRatio D S.finsuppStrictBound c * P) ^ 2 with hT
  have hClosedBallMembership : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl numInProof_6
  have hPowEqBy_391 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl numInProof_6) 2
  have hpos : weightedWronskianRatio D S.finsuppStrictBound c ≤ T := le_trans (powBoundInProof_1469 S.finsuppStrictBound c hnc) hPowEqBy_391
  have hA : withZeroMultiplicative_3 (max ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) (weightedWronskianRatio D (S.w d) c)) = withZeroMultiplicative_3 T := by
    rw [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, ← map_mul, ← map_pow,
      ← maxIdentity_118, max_eq_left hpos]
  rw [hxd, hClosedBallMembership]
  apply withZeroRecZeroCoeEq_3
  unfold maxNonnegative_3
  split_ifs with hPowIdentity_156
  · have hb := hB (S.w d) (S.δ d) c h2InProof_3 (S.ap d) hs hInsertNotMem detFinThree_13 hPowIdentity_156
    have hb' : withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2) ≤ withZeroMultiplicative_3 T := by
      have := monotoneInProof_35 hb
      have e4 : withZeroMultiplicative_3 ((firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 4) = withZeroMultiplicative_3 ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H]
      rw [maxIdentity_118, hA, e4, ← maxIdentity_118, max_eq_left hPowEqBy_391] at this
      exact this
    rw [maxIdentity_118, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma valueNeZero_673 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma powIdentity_855 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * coordinateWronskian D a 2 3 = a 1 ^ 7 * coordinateWronskian D a 3 1 - a 0 ^ 7 * coordinateWronskian D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h8Impl := valueNeZero_673 (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h8Impl
    · exact h'
  unfold coordinateWronskian
  linear_combination a 3 * hD - D (a 3) * ha

lemma subLtOne_50 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma powBoundInProof_1858 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma powBoundInProof_1867 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := powBoundInProof_1858 w δ hm h2 x (δ x) (by simp)
  have h3 := powBoundInProof_1858 w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := powBoundInProof_1858 w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma xLeY_22 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma xLtY_6 {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma maxUnfoldLt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordinateValuation w a ≠ 0) (hem : firstPairValuationRatio w a < 1) :
    w (a 0) < maxCoordinateValuation w a ∧ w (a 1) < maxCoordinateValuation w a ∧ w (a 2) = maxCoordinateValuation w a ∧ w (a 3) = maxCoordinateValuation w a := by
  have h01Impl : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    unfold firstPairValuationRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) h01Impl
  have h1 := lt_of_le_of_lt (le_max_right _ _) h01Impl
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact aevalIdentity_8 w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (leSupMemUnivLe w a 2) h)
  · by_contra h
    exact aevalIdentity_8 w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (leSupMemUnivLe w a 3) h)
end arithmeticCarrier_2
end Arithmetic.FourTermEighthPowers
end
end
