import Mathlib
import Conjectures.Erdos.Ms19HeightLower
import Conjectures.Erdos.Ms19MinimumFrame
import Conjectures.Erdos.Ms19CanonicalLimit
import Conjectures.Erdos.Ms19HighEndpoints
import Conjectures.Erdos.Ms19NorthcottCode
import Conjectures.Erdos.SkolemTupleDiscriminant
import Conjectures.Erdos.Ms19HeightDenominator
import Conjectures.Erdos.Ms19SmallPoints.BakerCollision

open scoped Matrix NumberField Classical

namespace Ms19SmallPointsProof

abbrev VojtaStmt : Prop :=
  ∃ C L : ℕ × ℕ → ℕ, Computable C ∧ Computable L ∧
  ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
  ∃ P : MvPolynomial (Fin m) ℚ, P ≠ 0 ∧ P.totalDegree ≤ L (m, D) ∧
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
  ∀ t : Fin m → K, (∀ i, t i ≠ 0 ∧ t i ≠ 1) → MvPolynomial.aeval t P ≠ 0 →
  let n := (Module.finrank ℚ K : ℝ)
  let S := {w : NumberField.FinitePlace K |
    ∃ i : Fin m, w (t i) ≠ 1 ∨ w (t i - 1) < 1}
  ∃ T : Finset (NumberField.FinitePlace K), (T : Set _) = S ∧
  (∑ i : Fin m, Height.logHeight ![t i, (1 : K)] / n) / 2 ≤
    Real.log |(NumberField.discr K : ℝ)| / n +
    (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / n) + (C (m, D) : ℝ)

abbrev HeightInvStmt : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
    (ι : Type) [Fintype ι] (v : ι → E),
    Height.logHeight (fun i => algebraMap E K (v i)) / (Module.finrank ℚ K : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

section Parameters

def powBound (n : ℕ) : ℕ := (n + 1) ^ n

lemma fact_le_powBound (n : ℕ) : n.factorial ≤ powBound n := by
  unfold powBound
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul (by omega) ?_
    exact ih.trans (Nat.pow_le_pow_left (by omega) n)

lemma real_log_nat_le (n : ℕ) : Real.log (n : ℝ) ≤ (n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    linarith [Real.log_le_sub_one_of_pos hpos]

lemma two_pow_ge_sq {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ']
    have h1 : (n + 1) * (n + 1) ≤ 2 * (n * n) := by nlinarith
    omega

def Rnat (d : ℕ) : ℕ := 2 * d + powBound (2 * d)
def bnat (d : ℕ) : ℕ := 1 + Rnat d
def denom0 (d : ℕ) : ℕ := 2 * (2 * d + 1) * (d + 1)
def LfcNat (d D : ℕ) : ℕ := D * (bnat d + 2 * (D + 1)) + (D + 1)
def CdiscNat (d D : ℕ) : ℕ := D * (2 + 2 * (D + 1) * LfcNat d D)
def mParam (p : ℕ × ℕ) : ℕ := max 1 (2 * denom0 p.1 * (CdiscNat p.1 p.2 + Rnat p.1 + 4))
def Kfac (p : ℕ × ℕ) : ℕ := 6 + 96 * mParam p * (p.1 + 1)

def MkParam (L : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  max (24 * (p.1 + 1) + 8 * p.1 + 4)
    (max (16 * (p.1 + 1) * (L (mParam p, p.2) + 1))
      (2 * Kfac p * p.1 * Rnat p.1 + 1))

def kParam (L : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  max 4 (2 * MkParam L p)

def cParam (p : ℕ × ℕ) : ℕ :=
  max 1 (2 * Kfac p * p.1 + p.1)

def H0Param (C L : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  2 * (1 + powBound (2 * p.1 + 1)) +
    2 * Kfac p * powBound (p.1 ^ kParam L p) +
    C (mParam p, p.2) + 2

def UParam (C L : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  2 ^ p.2 * 3 ^ (p.2 * bnat p.1 * H0Param C L p) + 1

def BParam (C L : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  max (p.1 ^ kParam L p) (1 + p.2 * (2 * UParam C L p + 1) ^ (p.2 + 1))

lemma computable_pow2 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp

lemma computable_add2 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) :=
  Primrec.nat_add.to₂.to_comp

lemma computable_mul2 : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) :=
  Primrec.nat_mul.to₂.to_comp

lemma computable_max2 : Computable₂ (@max ℕ _) := by
  have h : Primrec (fun p : ℕ × ℕ => p.1 + (p.2 - p.1)) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  have hmax : Primrec (fun p : ℕ × ℕ => max p.1 p.2) :=
    h.of_eq fun ⟨a, b⟩ => by dsimp; omega
  exact hmax.to₂.to_comp

lemma computable_comp_add {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  computable_add2.comp hf hg

lemma computable_comp_mul {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  computable_mul2.comp hf hg

lemma computable_comp_pow {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x ^ g x) :=
  computable_pow2.comp hf hg

lemma computable_comp_max {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => max (f x) (g x)) :=
  computable_max2.comp hf hg

lemma computable_powBound : Computable powBound :=
  computable_comp_pow (computable_comp_add Computable.id (Computable.const 1)) Computable.id

lemma computable_Rnat : Computable Rnat :=
  computable_comp_add
    (computable_comp_mul (Computable.const 2) Computable.id)
    (computable_powBound.comp (computable_comp_mul (Computable.const 2) Computable.id))

lemma computable_bnat : Computable bnat :=
  computable_comp_add (Computable.const 1) computable_Rnat

lemma computable_denom0 : Computable denom0 :=
  computable_comp_mul
    (computable_comp_mul (Computable.const 2)
      (computable_comp_add (computable_comp_mul (Computable.const 2) Computable.id) (Computable.const 1)))
    (computable_comp_add Computable.id (Computable.const 1))

lemma computable_LfcNat : Computable (fun p : ℕ × ℕ => LfcNat p.1 p.2) := by
  unfold LfcNat
  exact computable_comp_add
    (computable_comp_mul Computable.snd
      (computable_comp_add (computable_bnat.comp Computable.fst)
        (computable_comp_mul (Computable.const 2)
          (computable_comp_add Computable.snd (Computable.const 1)))))
    (computable_comp_add Computable.snd (Computable.const 1))

lemma computable_CdiscNat : Computable (fun p : ℕ × ℕ => CdiscNat p.1 p.2) := by
  unfold CdiscNat
  exact computable_comp_mul Computable.snd
    (computable_comp_add (Computable.const 2)
      (computable_comp_mul
        (computable_comp_mul (Computable.const 2)
          (computable_comp_add Computable.snd (Computable.const 1)))
        computable_LfcNat))

lemma computable_mParam : Computable mParam := by
  unfold mParam
  exact computable_comp_max (Computable.const 1)
    (computable_comp_mul
      (computable_comp_mul (Computable.const 2) (computable_denom0.comp Computable.fst))
      (computable_comp_add
        (computable_comp_add computable_CdiscNat (computable_Rnat.comp Computable.fst))
        (Computable.const 4)))

lemma computable_Kfac : Computable Kfac := by
  unfold Kfac
  exact computable_comp_add (Computable.const 6)
    (computable_comp_mul
      (computable_comp_mul (Computable.const 96) computable_mParam)
      (computable_comp_add Computable.fst (Computable.const 1)))

lemma computable_cParam : Computable cParam := by
  unfold cParam
  exact computable_comp_max (Computable.const 1)
    (computable_comp_add
      (computable_comp_mul
        (computable_comp_mul (Computable.const 2) computable_Kfac)
        Computable.fst)
      Computable.fst)

lemma computable_MkParam {L : ℕ × ℕ → ℕ} (hL : Computable L) : Computable (MkParam L) := by
  unfold MkParam
  have h1 : Computable (fun p : ℕ × ℕ => 24 * (p.1 + 1) + 8 * p.1 + 4) :=
    computable_comp_add
      (computable_comp_add
        (computable_comp_mul (Computable.const 24)
          (computable_comp_add Computable.fst (Computable.const 1)))
        (computable_comp_mul (Computable.const 8) Computable.fst))
      (Computable.const 4)
  have hLm : Computable (fun p : ℕ × ℕ => L (mParam p, p.2)) :=
    hL.comp (computable_mParam.pair Computable.snd)
  have h2 : Computable (fun p : ℕ × ℕ => 16 * (p.1 + 1) * (L (mParam p, p.2) + 1)) :=
    computable_comp_mul
      (computable_comp_mul (Computable.const 16)
        (computable_comp_add Computable.fst (Computable.const 1)))
      (computable_comp_add hLm (Computable.const 1))
  have h3 : Computable (fun p : ℕ × ℕ => 2 * Kfac p * p.1 * Rnat p.1 + 1) :=
    computable_comp_add
      (computable_comp_mul
        (computable_comp_mul
          (computable_comp_mul (Computable.const 2) computable_Kfac)
          Computable.fst)
        (computable_Rnat.comp Computable.fst))
      (Computable.const 1)
  exact computable_comp_max h1 (computable_comp_max h2 h3)

lemma computable_kParam {L : ℕ × ℕ → ℕ} (hL : Computable L) : Computable (kParam L) :=
  computable_comp_max (Computable.const 4)
    (computable_comp_mul (Computable.const 2) (computable_MkParam hL))

lemma computable_H0Param {C L : ℕ × ℕ → ℕ} (hC : Computable C) (hL : Computable L) :
    Computable (H0Param C L) := by
  unfold H0Param
  have h1 : Computable (fun p : ℕ × ℕ => 2 * (1 + powBound (2 * p.1 + 1))) :=
    computable_comp_mul (Computable.const 2)
      (computable_comp_add (Computable.const 1)
        (computable_powBound.comp
          (computable_comp_add (computable_comp_mul (Computable.const 2) Computable.fst)
            (Computable.const 1))))
  have hq : Computable (fun p : ℕ × ℕ => p.1 ^ kParam L p) :=
    computable_comp_pow Computable.fst (computable_kParam hL)
  have h2 : Computable (fun p : ℕ × ℕ => 2 * Kfac p * powBound (p.1 ^ kParam L p)) :=
    computable_comp_mul
      (computable_comp_mul (Computable.const 2) computable_Kfac)
      (computable_powBound.comp hq)
  have hCm : Computable (fun p : ℕ × ℕ => C (mParam p, p.2)) :=
    hC.comp (computable_mParam.pair Computable.snd)
  exact computable_comp_add (computable_comp_add (computable_comp_add h1 h2) hCm)
    (Computable.const 2)

lemma computable_UParam {C L : ℕ × ℕ → ℕ} (hC : Computable C) (hL : Computable L) :
    Computable (UParam C L) := by
  unfold UParam
  exact computable_comp_add
    (computable_comp_mul
      (computable_comp_pow (Computable.const 2) Computable.snd)
      (computable_comp_pow (Computable.const 3)
        (computable_comp_mul
          (computable_comp_mul Computable.snd (computable_bnat.comp Computable.fst))
          (computable_H0Param hC hL))))
    (Computable.const 1)

lemma computable_BParam {C L : ℕ × ℕ → ℕ} (hC : Computable C) (hL : Computable L) :
    Computable (BParam C L) := by
  unfold BParam
  have hq : Computable (fun p : ℕ × ℕ => p.1 ^ kParam L p) :=
    computable_comp_pow Computable.fst (computable_kParam hL)
  have hU := computable_UParam hC hL
  have h2 : Computable (fun p : ℕ × ℕ => 1 + p.2 * (2 * UParam C L p + 1) ^ (p.2 + 1)) :=
    computable_comp_add (Computable.const 1)
      (computable_comp_mul Computable.snd
        (computable_comp_pow
          (computable_comp_add (computable_comp_mul (Computable.const 2) hU) (Computable.const 1))
          (computable_comp_add Computable.snd (Computable.const 1))))
  exact computable_comp_max hq h2

end Parameters

section ConjugacyAndSubfield

noncomputable def mobiusEquiv {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    Option K ≃ Option K where
  toFun := fun x => projK (M *ᵥ liftK x)
  invFun := fun y => projK (M⁻¹ *ᵥ liftK y)
  left_inv := by
    intro x
    dsimp only
    have hMN : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
    have hMv : M *ᵥ liftK x ≠ 0 := by
      intro h0
      have := congrArg (M⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact liftK_ne_zero x this
    obtain ⟨c, hc, hvec⟩ := liftK_projK_exists_smul hMv
    have h1 : M⁻¹ *ᵥ liftK (projK (M *ᵥ liftK x)) = c⁻¹ • liftK x := by
      calc
        M⁻¹ *ᵥ liftK (projK (M *ᵥ liftK x))
          = M⁻¹ *ᵥ (c⁻¹ • (M *ᵥ liftK x)) := by
              conv_rhs => rw [hvec]
              rw [inv_smul_smul₀ hc]
        _ = c⁻¹ • (M⁻¹ *ᵥ (M *ᵥ liftK x)) := Matrix.mulVec_smul _ _ _
        _ = c⁻¹ • liftK x := by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    rw [h1, projK_smul (inv_ne_zero hc), projK_liftK]
  right_inv := by
    intro y
    dsimp only
    have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
    have hMv : M⁻¹ *ᵥ liftK y ≠ 0 := by
      intro h0
      have := congrArg (M *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact liftK_ne_zero y this
    obtain ⟨c, hc, hvec⟩ := liftK_projK_exists_smul hMv
    have h1 : M *ᵥ liftK (projK (M⁻¹ *ᵥ liftK y)) = c⁻¹ • liftK y := by
      calc
        M *ᵥ liftK (projK (M⁻¹ *ᵥ liftK y))
          = M *ᵥ (c⁻¹ • (M⁻¹ *ᵥ liftK y)) := by
              conv_rhs => rw [hvec]
              rw [inv_smul_smul₀ hc]
        _ = c⁻¹ • (M *ᵥ (M⁻¹ *ᵥ liftK y)) := Matrix.mulVec_smul _ _ _
        _ = c⁻¹ • liftK y := by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
    rw [h1, projK_smul (inv_ne_zero hc), projK_liftK]

lemma height_mobius_diff_bound {K : Type} [Field K] [NumberField K]
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ x : Option K,
      |Height.logHeight (liftK (projK (M *ᵥ liftK x))) / (Module.finrank ℚ K : ℝ) -
        Height.logHeight (liftK x) / (Module.finrank ℚ K : ℝ)| ≤ C_M := by
  let flat (A : Matrix (Fin 2) (Fin 2) K) : Fin 2 × Fin 2 → K := fun p => A p.1 p.2
  have h1 : ∀ (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K),
      Height.logHeight (A *ᵥ v) ≤
        (Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight (flat A) + Height.logHeight v := by
    intro A v
    have hlin := Height.logHeight_linearMap_apply_le (flat A) v
    rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_fin] at hlin
    have hveq : A *ᵥ v = fun j => ∑ i : Fin 2, flat A (j, i) * v i :=
      funext fun j => by simp [Matrix.mulVec, dotProduct, flat]
    rw [hveq]
    exact hlin
  let C_M : ℝ := (Real.log 2 +
    (Height.logHeight (flat M) + Height.logHeight (flat M⁻¹)) / (Module.finrank ℚ K : ℝ))
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hCM_nn : 0 ≤ C_M := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hM1 : 0 ≤ Height.logHeight (flat M) := Height.logHeight_nonneg _
    have hM2 : 0 ≤ Height.logHeight (flat M⁻¹) := Height.logHeight_nonneg _
    positivity
  refine ⟨C_M, hCM_nn, fun x => ?_⟩
  have hnorm : Height.logHeight (liftK (projK (M *ᵥ liftK x))) =
      Height.logHeight (M *ᵥ liftK x) := CobaltHeight.normalizeHeight (M *ᵥ liftK x)
  rw [hnorm]
  have hup := h1 M (liftK x)
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hdn : Height.logHeight (liftK x) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight (flat M⁻¹) +
        Height.logHeight (M *ᵥ liftK x) := by
    have := h1 M⁻¹ (M *ᵥ liftK x)
    rwa [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at this
  have hM1 : 0 ≤ Height.logHeight (flat M) := Height.logHeight_nonneg _
  have hM2 : 0 ≤ Height.logHeight (flat M⁻¹) := Height.logHeight_nonneg _
  rw [abs_le]
  constructor
  · have hsub : Height.logHeight (liftK x) - Height.logHeight (M *ᵥ liftK x) ≤
        C_M * (Module.finrank ℚ K : ℝ) := by
      have hrew : C_M * (Module.finrank ℚ K : ℝ) =
          (Module.finrank ℚ K : ℝ) * Real.log 2 +
            (Height.logHeight (flat M) + Height.logHeight (flat M⁻¹)) := by
        unfold C_M; field_simp
      linarith
    have := (div_le_iff₀ hfin_pos).mpr hsub
    rw [sub_div] at this
    linarith
  · have hsub : Height.logHeight (M *ᵥ liftK x) - Height.logHeight (liftK x) ≤
        C_M * (Module.finrank ℚ K : ℝ) := by
      have hrew : C_M * (Module.finrank ℚ K : ℝ) =
          (Module.finrank ℚ K : ℝ) * Real.log 2 +
            (Height.logHeight (flat M) + Height.logHeight (flat M⁻¹)) := by
        unfold C_M; field_simp
      linarith
    have := (div_le_iff₀ hfin_pos).mpr hsub
    rw [sub_div] at this
    linarith

lemma conjugacy_canon_eq {K : Type} [Field K] [NumberField K] {d : ℕ} (hd : 2 ≤ d)
    {F G : Co K d} {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    (hconj : ∀ x : Option K, actK G (projK (M *ᵥ liftK x)) = projK (M *ᵥ liftK (actK F x)))
    {uF uG : Option K → ℝ}
    (huF : ∀ x, Filter.Tendsto (fun n : ℕ =>
      Height.logHeight (liftK ((actK F)^[n] x)) / (Module.finrank ℚ K : ℝ) / (d : ℝ) ^ n)
      Filter.atTop (nhds (uF x)))
    (huG : ∀ y, Filter.Tendsto (fun n : ℕ =>
      Height.logHeight (liftK ((actK G)^[n] y)) / (Module.finrank ℚ K : ℝ) / (d : ℝ) ^ n)
      Filter.atTop (nhds (uG y))) :
    ∀ x : Option K, uG (projK (M *ᵥ liftK x)) = uF x := by
  intro x
  obtain ⟨C_M, hCM_nn, hdiff⟩ := height_mobius_diff_bound M hM
  have hiter : ∀ n : ℕ, (actK G)^[n] (projK (M *ᵥ liftK x)) = projK (M *ᵥ liftK ((actK F)^[n] x)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
  have h0 : Filter.Tendsto (fun n : ℕ =>
      (Height.logHeight (liftK ((actK G)^[n] (projK (M *ᵥ liftK x)))) / (Module.finrank ℚ K : ℝ) / (d : ℝ) ^ n) -
      (Height.logHeight (liftK ((actK F)^[n] x)) / (Module.finrank ℚ K : ℝ) / (d : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => C_M / (d : ℝ) ^ n) ?_ ?_
    · intro n
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      rw [Real.norm_eq_abs, hiter n, ← sub_div, abs_div, abs_of_pos (pow_pos hd_pos n)]
      exact div_le_div_of_nonneg_right (hdiff ((actK F)^[n] x)) (pow_nonneg (Nat.cast_nonneg d) n)
    · have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have hinv : Filter.Tendsto (fun n : ℕ => ((d : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hd1)
      have hmul := hinv.const_mul C_M
      simp only [mul_zero, inv_pow, ← div_eq_mul_inv] at hmul
      exact hmul
  have hsub := (huG (projK (M *ᵥ liftK x))).sub (huF x)
  have heq : uG (projK (M *ᵥ liftK x)) - uF x = 0 := tendsto_nhds_unique hsub h0
  linarith

lemma exists_prefix_subset {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) {q : ℕ} (hq : 4 ≤ q) (hS : q ≤ S.card) :
    ∃ S0 Q : Finset α, S0 ⊆ S ∧ S0 ∪ S0.image f ⊆ Q ∧ Q ⊆ S ∪ S.image f ∧
      Q.card = q ∧ q - 1 ≤ (S0 ∪ S0.image f).card := by
  have haux : ∀ n : ℕ, ∀ A : Finset α, A ⊆ S → (A ∪ A.image f).card ≤ q →
      (S \ A).card = n →
      ∃ S0 : Finset α, S0 ⊆ S ∧ q - 1 ≤ (S0 ∪ S0.image f).card ∧ (S0 ∪ S0.image f).card ≤ q := by
    intro n
    induction n with
    | zero =>
      intro A hAS hAle hdiff
      have hSA : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have hge : q ≤ (A ∪ A.image f).card :=
        hS.trans ((Finset.card_le_card hSA).trans (Finset.card_le_card Finset.subset_union_left))
      exact ⟨A, hAS, by omega, hAle⟩
    | succ n ih =>
      intro A hAS hAle hdiff
      by_cases hdone : q - 1 ≤ (A ∪ A.image f).card
      · exact ⟨A, hAS, hdone, hAle⟩
      · have hne : (S \ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hne
        rw [Finset.mem_sdiff] at hx
        let A' := insert x A
        have hA'S : A' ⊆ S := Finset.insert_subset hx.1 hAS
        have hstep : (A' ∪ A'.image f).card ≤ (A ∪ A.image f).card + 2 := by
          have hun : A' ∪ A'.image f = insert x (insert (f x) (A ∪ A.image f)) := by
            ext y
            simp only [A', Finset.mem_union, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ((rfl | hy) | ⟨a, rfl | ha, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl hy))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))
            · rintro (rfl | rfl | hy | ⟨a, ha, rfl⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨x, Or.inl rfl, rfl⟩
              · exact Or.inl (Or.inr hy)
              · exact Or.inr ⟨a, Or.inr ha, rfl⟩
          rw [hun]
          calc
            (insert x (insert (f x) (A ∪ A.image f))).card
              ≤ (insert (f x) (A ∪ A.image f)).card + 1 := Finset.card_insert_le _ _
            _ ≤ (A ∪ A.image f).card + 1 + 1 := by linarith [Finset.card_insert_le (f x) (A ∪ A.image f)]
            _ = (A ∪ A.image f).card + 2 := by omega
        have hA'le : (A' ∪ A'.image f).card ≤ q := by omega
        have hdiff' : (S \ A').card = n := by
          have hs : S \ A' = (S \ A).erase x := by
            ext y; simp [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          rw [hs, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hdiff]
          omega
        exact ih A' hA'S hA'le hdiff'
  obtain ⟨S0, hS0S, hlo, hhi⟩ := haux S.card ∅ (Finset.empty_subset S) (by simp) (by simp)
  let T0 := S0 ∪ S0.image f
  have hT0_sub : T0 ⊆ S ∪ S.image f :=
    Finset.union_subset_union hS0S (Finset.image_subset_image hS0S)
  by_cases heq : T0.card = q
  · exact ⟨S0, T0, hS0S, Finset.Subset.rfl, hT0_sub, heq, hlo⟩
  · have hT0_eq : T0.card = q - 1 := by dsimp [T0] at *; omega
    have hbig : q ≤ (S ∪ S.image f).card := hS.trans (Finset.card_le_card Finset.subset_union_left)
    have hex : ((S ∪ S.image f) \ T0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hT0_sub]
      omega
    obtain ⟨z, hz⟩ := hex
    rw [Finset.mem_sdiff] at hz
    refine ⟨S0, insert z T0, hS0S, Finset.subset_insert z T0, Finset.insert_subset hz.1 hT0_sub, ?_, hlo⟩
    rw [Finset.card_insert_of_notMem hz.2, hT0_eq]
    omega

lemma sylvMat_map {R S : Type} [Field R] [Field S] (φ : R →+* S) {d : ℕ} (G : Co R d) :
    sylvMat (fun p => φ (G p)) = φ.mapMatrix (sylvMat G) := by
  ext rr kk
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  induction rr using Fin.addCases with
  | left j =>
    simp only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester,
      Matrix.of_apply, Fin.addCases_left]
    by_cases hmem : kk.val ∈ Set.Icc j.val (j.val + d)
    · simp only [hmem, ↓reduceIte]
      rw [Set.mem_Icc] at hmem
      rw [coeffPolK (fun p => φ (G p)) 1 (kk.val - j.val) (by omega),
        coeffPolK G 1 (kk.val - j.val) (by omega)]
    · simp [hmem]
  | right j =>
    simp only [sylvMat, Matrix.transpose_apply, Polynomial.sylvester,
      Matrix.of_apply, Fin.addCases_right]
    by_cases hmem : kk.val ∈ Set.Icc j.val (j.val + d)
    · simp only [hmem, ↓reduceIte]
      rw [Set.mem_Icc] at hmem
      rw [coeffPolK (fun p => φ (G p)) 0 (kk.val - j.val) (by omega),
        coeffPolK G 0 (kk.val - j.val) (by omega)]
    · simp [hmem]

lemma goodK_of_sylvMat_det_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (G : Co K d) (hdet : (sylvMat G).det ≠ 0) : goodK G := by
  intro x y hxy
  by_contra hall
  push Not at hall
  let L := AlgebraicClosure K
  let emb := algebraMap K L
  let FL : Co L d := fun p => emb (G p)
  have hout0 : ∀ i : Fin 2, evalK FL ![x, y] i = 0 := fun i => by
    simpa [evalK, FL] using hall i
  have hmv : sylvMat FL *ᵥ vecK ![x, y] d = 0 := by
    funext rr
    obtain ⟨p, hp⟩ := sylvMat_imageval FL ![x, y] rr
    rw [hp, hout0 p.1, zero_mul]
    rfl
  have hdetL : (sylvMat FL).det ≠ 0 := by
    rw [show sylvMat FL = emb.mapMatrix (sylvMat G) from sylvMat_map emb G,
      ← RingHom.map_det emb]
    exact (map_ne_zero emb).mpr hdet
  have hvec0 : vecK ![x, y] d = 0 := by
    have h1 := congrArg ((sylvMat FL).adjugate *ᵥ ·) hmv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    funext rr
    have hrr := congrFun h1 rr
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrr
    exact (mul_eq_zero.mp hrr).resolve_left hdetL
  rcases hxy with hx0 | hy0
  · have := congrFun hvec0 ⟨d + d - 1, by omega⟩
    simp only [vecK, monK, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self,
      pow_zero, mul_one, Pi.zero_apply] at this
    exact pow_ne_zero _ hx0 this
  · have := congrFun hvec0 ⟨0, by omega⟩
    simp only [vecK, monK, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero,
      one_mul, Nat.sub_zero, Pi.zero_apply] at this
    exact pow_ne_zero _ hy0 this

lemma goodK_of_subring_emb {E K : Type} [Field E] [Field K] [Algebra E K] {d : ℕ} (hd : 2 ≤ d)
    (GE : Co E d) (hG : goodK (fun p => algebraMap E K (GE p))) : goodK GE := by
  have hdetK : (sylvMat (fun p => algebraMap E K (GE p))).det ≠ 0 := sylvMat_detGood _ hG
  rw [sylvMat_map (algebraMap E K) GE, ← RingHom.map_det (algebraMap E K)] at hdetK
  have hdetE : (sylvMat GE).det ≠ 0 := fun h0 => hdetK (by rw [h0, map_zero])
  exact goodK_of_sylvMat_det_ne_zero hd GE hdetE

lemma absHeight_algebraMap (hHeightInv : HeightInvStmt) {E K : Type} [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] {ι : Type} [Fintype ι] (v : ι → E) :
    Height.logHeight (fun i => algebraMap E K (v i)) / (Module.finrank ℚ K : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ) :=
  hHeightInv E K ι v

private lemma field_cost_of_heightInv (hHeightInv : HeightInvStmt)
    (K : Type) [Field K] [NumberField K]
    (D : ℕ) (hD : 1 ≤ D) (hd : Module.finrank ℚ K ≤ D)
    (b H : ℝ) (hb : 1 ≤ b) (hH : 1 ≤ H) (T : Finset K)
    (ht : ∀ x ∈ T, Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ b * H) :
    let E := IntermediateField.adjoin ℚ (T : Set K)
    let L := (D : ℝ) * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)
    let C := ((D : ℝ) - 1) * (Real.log 2 + 2 * (D + 1) * L)
    0 ≤ C ∧ Real.log |(NumberField.discr E : ℝ)| / (Module.finrank ℚ E : ℝ) ≤ C * H := by
  classical
  intro E L C
  have hm : 0 ≤ b * H := mul_nonneg (by linarith) (by linarith)
  have hed : Module.finrank ℚ E ≤ D :=
    (LinearMap.finrank_le_finrank_of_injective (f := E.val.toLinearMap) E.val.injective).trans hd
  have hgen : ∃ y : Fin D → E,
      (∀ i, (y i : K) ∈ T ∨ y i = 0) ∧
      (∀ i, Height.logHeight₁ (y i) / (Module.finrank ℚ E : ℝ) ≤ b * H) ∧
      Function.Injective (fun σ : E →ₐ[ℚ] ℂ => fun i => σ (y i)) := by
    let U : Set E := {x | (x : K) ∈ T}
    obtain ⟨B, hB, hspan, hli⟩ := exists_linearIndependent ℚ U
    have : Finite B := hli.finite
    let : Fintype B := Fintype.ofFinite B
    have hcard : Fintype.card B ≤ Fintype.card (Fin D) := by
      rw [Fintype.card_fin]
      exact hli.fintype_card_le_finrank.trans hed
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    let y : Fin D → E := Function.extend e Subtype.val (fun _ => 0)
    have hy (x : B) : y (e x) = x.val := e.injective.extend_apply _ _ _
    have hmem : ∀ i, (y i : K) ∈ T ∨ y i = 0 := by
      intro i
      by_cases hi : ∃ x, e x = i
      · obtain ⟨x, rfl⟩ := hi
        rw [hy]
        exact Or.inl (hB x.property)
      · exact Or.inr (Function.extend_apply' _ _ _ hi)
    have hscale : ∀ x : E, Height.logHeight₁ x / (Module.finrank ℚ E : ℝ) =
        Height.logHeight₁ (x : K) / (Module.finrank ℚ K : ℝ) := by
      intro x
      rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight]
      have hvec : (fun i : Fin 2 => algebraMap E K (![x, (1 : E)] i)) = ![(x : K), (1 : K)] := by
        funext i; fin_cases i <;> simp
      rw [← hvec]
      exact (hHeightInv E K (Fin 2) ![x, (1 : E)]).symm
    refine ⟨y, hmem, fun i => ?_, ?_⟩
    · rw [hscale (y i)]
      rcases hmem i with h | h
      · exact ht _ h
      · rw [h]
        simpa using hm
    · intro σ τ he
      have hsame : Set.EqOn σ.toLinearMap τ.toLinearMap B := by
        intro x hx
        have he' : σ (y (e ⟨x, hx⟩)) = τ (y (e ⟨x, hx⟩)) := congrFun he _
        rw [hy] at he'
        exact he'
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro x hx
      have hmx : (⟨x, IntermediateField.subset_adjoin ℚ (T : Set K) hx⟩ : E) ∈
          Submodule.span ℚ B := by
        rw [hspan]
        exact Submodule.subset_span (show (⟨x, _⟩ : E) ∈ U from hx)
      exact LinearMap.eqOn_span hsame hmx
  obtain ⟨y, _, hy, hsep⟩ := hgen
  choose n hn _ hi hσ using fun i =>
    Conjectures.Erdos.Ms19HeightDenominator E D hD hed (b * H) hm (y i) (hy i)
  let x : Fin D → E := fun i => (n i : E) * y i
  have hx : Function.Injective (fun σ : E →ₐ[ℚ] ℂ => fun i => σ (x i)) := by
    intro σ τ h
    apply hsep
    funext i
    have hi' : σ ((n i : E) * y i) = τ ((n i : E) * y i) := congrFun h i
    rw [map_mul, map_mul, map_natCast, map_natCast] at hi'
    exact mul_left_cancel₀ (by exact_mod_cast (show n i ≠ 0 from Nat.ne_of_gt (hn i)) :
      (n i : ℂ) ≠ 0) hi'
  have hnum : 0 ≤ C ∧
      ((D : ℝ) - 1) * Real.log (2 * (D : ℝ) * (D : ℝ) ^ 2 * Real.exp (2 * D * (b * H))) ≤ C * H := by
    dsimp only [C, L]
    have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hd0 : 0 < (D : ℝ) := by linarith
    have hb0 : 0 < b := by linarith
    have hh0 : 0 < H := by linarith
    have ht2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hs : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hmlog : Real.log (D : ℝ) ≤ Real.log ((D : ℝ) + 1) := Real.log_le_log hd0 (by linarith)
    refine ⟨mul_nonneg (sub_nonneg.mpr hd1) (by positivity), ?_⟩
    rw [mul_assoc ((D : ℝ) - 1)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hd1)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hd0.ne']
    have h₁ := mul_le_mul_of_nonneg_left hH
      (show 0 ≤ Real.log 2 + 3 * Real.log ((D : ℝ) + 1) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (show Real.log 2 + 3 * Real.log ((D : ℝ) + 1) + 2 * D * b ≤
        Real.log 2 + 2 * (D + 1) * ((D : ℝ) * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)) by
        linarith only [hs, hb0, mul_nonneg (sub_nonneg.mpr hd1) hs,
          mul_nonneg (sq_nonneg (D : ℝ)) hs, mul_nonneg (show 0 ≤ (D : ℝ) by positivity) hs,
          mul_nonneg (sq_nonneg (D : ℝ)) hb0.le]) hh0.le
    push_cast
    linarith only [hmlog, h₁, h₂]
  have hr : 1 ≤ Real.exp (2 * D * (b * H)) := Real.one_le_exp (by positivity)
  exact ⟨hnum.1, (Conjectures.Erdos.SkolemTupleDiscriminant E D D hD hed x _ hr hi hx
    (fun σ i => hσ i σ)).trans hnum.2⟩

lemma conjugacy_lift_from_subfield {E K : Type} [Field E] [NumberField E]
    [Field K] [Algebra E K] {d : ℕ}
    (GE G1 : Co E d) (hGE : goodK GE) (hG1 : goodK G1)
    (G1K GEK : Co K d) (hG1K_eq : G1K = fun p => algebraMap E K (G1 p))
    (hGEK_eq : GEK = fun p => algebraMap E K (GE p))
    (hG1K_good : goodK G1K) (hGEK_good : goodK GEK)
    (M1 : Matrix (Fin 2) (Fin 2) E) (hM1 : M1.det ≠ 0)
    (hconj1 : ∀ x : Option E, actK G1 (projK (M1 *ᵥ liftK x)) = projK (M1 *ᵥ liftK (actK GE x))) :
    let M1K : Matrix (Fin 2) (Fin 2) K := M1.map (algebraMap E K)
    ∀ x : Option K, actK G1K (projK (M1K *ᵥ liftK x)) = projK (M1K *ᵥ liftK (actK GEK x)) := by
  intro M1K
  have hM1K_det : M1K.det ≠ 0 := by
    change ((algebraMap E K).mapMatrix M1).det ≠ 0
    rw [← RingHom.map_det (algebraMap E K) M1]
    exact (map_ne_zero _).mpr hM1
  let Pdet : Polynomial E :=
    let L0 : Polynomial E := Polynomial.C (M1 0 0) * Polynomial.X + Polynomial.C (M1 0 1)
    let L1 : Polynomial E := Polynomial.C (M1 1 0) * Polynomial.X + Polynomial.C (M1 1 1)
    let A0 : Polynomial E := ∑ j : Fin (d + 1), Polynomial.C (G1 (0, j)) * L0 ^ j.val * L1 ^ (d - j.val)
    let A1 : Polynomial E := ∑ j : Fin (d + 1), Polynomial.C (G1 (1, j)) * L0 ^ j.val * L1 ^ (d - j.val)
    let B0 : Polynomial E := ∑ j : Fin (d + 1), Polynomial.C (GE (0, j)) * Polynomial.X ^ j.val
    let B1 : Polynomial E := ∑ j : Fin (d + 1), Polynomial.C (GE (1, j)) * Polynomial.X ^ j.val
    let C0 : Polynomial E := Polynomial.C (M1 0 0) * B0 + Polynomial.C (M1 0 1) * B1
    let C1 : Polynomial E := Polynomial.C (M1 1 0) * B0 + Polynomial.C (M1 1 1) * B1
    A0 * C1 - A1 * C0
  have hPdet_eval : ∀ z : E, Pdet.eval z = 0 := by
    intro z
    have hcz := hconj1 (some z)
    have hmvz : M1 *ᵥ liftK (some z) ≠ 0 := by
      intro h0
      have hNM := Matrix.nonsing_inv_mul M1 (isUnit_iff_ne_zero.mpr hM1)
      have := congrArg (M1⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact liftK_ne_zero (some z) this
    obtain ⟨c1, hc1, hv1⟩ := liftK_projK_exists_smul hmvz
    have hev1 : evalK G1 (M1 *ᵥ liftK (some z)) =
        (c1 ^ d) • evalK G1 (liftK (projK (M1 *ᵥ liftK (some z)))) := by
      conv_lhs => rw [hv1]
      funext i
      simp only [evalK, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val + (d - j.val) = d := by have := j.isLt; omega
      rw [mul_pow, mul_pow]
      calc
        G1 (i, j) * (c1 ^ j.val * liftK _ 0 ^ j.val) * (c1 ^ (d - j.val) * liftK _ 1 ^ (d - j.val))
          = (c1 ^ j.val * c1 ^ (d - j.val)) * (G1 (i, j) * liftK _ 0 ^ j.val * liftK _ 1 ^ (d - j.val)) := by ring
        _ = c1 ^ d * _ := by rw [← pow_add, hj]
    have hev2 : evalK GE (liftK (some z)) ≠ 0 := evalK_ne_zero hGE (liftK_ne_zero _)
    obtain ⟨c2, hc2, hv2⟩ := liftK_projK_exists_smul hev2
    have hmv2 : M1 *ᵥ evalK GE (liftK (some z)) = c2 • (M1 *ᵥ liftK (actK GE (some z))) := by
      rw [hv2, Matrix.mulVec_smul]; rfl
    have hproj_eq : projK (evalK G1 (M1 *ᵥ liftK (some z))) =
        projK (M1 *ᵥ evalK GE (liftK (some z))) := by
      rw [hev1, projK_smul (pow_ne_zero d hc1), hmv2, projK_smul hc2]
      exact hcz
    have hdet0 : det2 (evalK G1 (M1 *ᵥ liftK (some z))) (M1 *ᵥ evalK GE (liftK (some z))) = 0 := by
      have hnz1 : evalK G1 (M1 *ᵥ liftK (some z)) ≠ 0 := evalK_ne_zero hG1 hmvz
      have hnz2 : M1 *ᵥ evalK GE (liftK (some z)) ≠ 0 := by
        intro h0
        have hNM := Matrix.nonsing_inv_mul M1 (isUnit_iff_ne_zero.mpr hM1)
        have := congrArg (M1⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hev2 this
      obtain ⟨a1, _, ha1⟩ := liftK_projK_exists_smul hnz1
      obtain ⟨a2, _, ha2⟩ := liftK_projK_exists_smul hnz2
      rw [ha1, ha2, hproj_eq, det2]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hpeq : Pdet.eval z =
        det2 (evalK G1 (M1 *ᵥ liftK (some z))) (M1 *ᵥ evalK GE (liftK (some z))) := by
      simp only [Pdet, det2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        evalK, Matrix.mulVec, dotProduct, Fin.sum_univ_two, liftK, Option.elim_some,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    rw [hpeq, hdet0]
  have hPdet0 : Pdet = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set E).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set E) ⊆ (Pdet.roots.toFinset : Set E) := by
      intro z _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hPdet_eval z
    exact hinf ((Pdet.roots.toFinset.finite_toSet).subset hsub)
  let ι : Option E → Option K := Option.map (algebraMap E K)
  have hact_map : ∀ (A : Co E d) (AK : Co K d), AK = (fun p => algebraMap E K (A p)) →
      ∀ y : Option E, actK AK (ι y) = ι (actK A y) := by
    intro A AK hAK y
    have hl : liftK (ι y) = fun i => algebraMap E K (liftK y i) := by
      cases y <;> funext i <;> fin_cases i <;> simp [ι, liftK]
    have hev : evalK AK (liftK (ι y)) = fun i => algebraMap E K (evalK A (liftK y) i) := by
      funext i; simp only [evalK, hAK, hl, map_sum, map_mul, map_pow]
    change projK (evalK AK (liftK (ι y))) = Option.map (algebraMap E K) (projK (evalK A (liftK y)))
    rw [hev]
    unfold projK
    by_cases h1 : evalK A (liftK y) 1 = 0
    · simp [h1]
    · have h1' : algebraMap E K (evalK A (liftK y) 1) ≠ 0 := (map_ne_zero _).mpr h1
      simp only [h1, h1', ↓reduceIte, Option.map_some, map_div₀]
  have hmob_map : ∀ y : Option E, projK (M1K *ᵥ liftK (ι y)) = ι (projK (M1 *ᵥ liftK y)) := by
    intro y
    have hl : liftK (ι y) = fun i => algebraMap E K (liftK y i) := by
      cases y <;> funext i <;> fin_cases i <;> simp [ι, liftK]
    have hmv : M1K *ᵥ liftK (ι y) = fun i => algebraMap E K ((M1 *ᵥ liftK y) i) := by
      funext i; simp [M1K, hl, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmv]
    unfold projK
    by_cases h1 : (M1 *ᵥ liftK y) 1 = 0
    · simp [h1, ι]
    · have h1' : algebraMap E K ((M1 *ᵥ liftK y) 1) ≠ 0 := (map_ne_zero _).mpr h1
      simp only [h1, h1', ↓reduceIte, ι, Option.map_some, map_div₀]
  intro x
  cases x with
  | none =>
    change actK G1K (projK (M1K *ᵥ liftK (ι none))) = projK (M1K *ᵥ liftK (actK GEK (ι none)))
    rw [hact_map GE GEK hGEK_eq, hmob_map, hmob_map, hact_map G1 G1K hG1K_eq, hconj1 none]
  | some z =>
    have hpeval : Polynomial.aeval z Pdet = 0 := by rw [hPdet0, map_zero]
    have hdet0 : det2 (evalK G1K (M1K *ᵥ liftK (some z))) (M1K *ᵥ evalK GEK (liftK (some z))) = 0 := by
      have hpeq : Polynomial.aeval z Pdet =
          det2 (evalK G1K (M1K *ᵥ liftK (some z))) (M1K *ᵥ evalK GEK (liftK (some z))) := by
        simp only [Pdet, det2, map_sub, map_mul, map_add, map_sum, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, evalK, hG1K_eq, hGEK_eq, M1K,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, liftK,
          Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
      rw [← hpeq, hpeval]
    have hmvz : M1K *ᵥ liftK (some z) ≠ 0 := by
      intro h0
      have hNM := Matrix.nonsing_inv_mul M1K (isUnit_iff_ne_zero.mpr hM1K_det)
      have := congrArg (M1K⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact liftK_ne_zero (some z) this
    obtain ⟨c1, hc1, hv1⟩ := liftK_projK_exists_smul hmvz
    have hev1 : evalK G1K (M1K *ᵥ liftK (some z)) =
        (c1 ^ d) • evalK G1K (liftK (projK (M1K *ᵥ liftK (some z)))) := by
      conv_lhs => rw [hv1]
      funext i
      simp only [evalK, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val + (d - j.val) = d := by have := j.isLt; omega
      rw [mul_pow, mul_pow]
      calc
        G1K (i, j) * (c1 ^ j.val * liftK _ 0 ^ j.val) * (c1 ^ (d - j.val) * liftK _ 1 ^ (d - j.val))
          = (c1 ^ j.val * c1 ^ (d - j.val)) * (G1K (i, j) * liftK _ 0 ^ j.val * liftK _ 1 ^ (d - j.val)) := by ring
        _ = c1 ^ d * _ := by rw [← pow_add, hj]
    have hev2 : evalK GEK (liftK (some z)) ≠ 0 := evalK_ne_zero hGEK_good (liftK_ne_zero _)
    obtain ⟨c2, hc2, hv2⟩ := liftK_projK_exists_smul hev2
    have hmv2 : M1K *ᵥ evalK GEK (liftK (some z)) = c2 • (M1K *ᵥ liftK (actK GEK (some z))) := by
      rw [hv2, Matrix.mulVec_smul]; rfl
    have hnz1 : evalK G1K (M1K *ᵥ liftK (some z)) ≠ 0 := evalK_ne_zero hG1K_good hmvz
    have hnz2 : M1K *ᵥ evalK GEK (liftK (some z)) ≠ 0 := by
      intro h0
      have hNM := Matrix.nonsing_inv_mul M1K (isUnit_iff_ne_zero.mpr hM1K_det)
      have := congrArg (M1K⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hev2 this
    obtain ⟨a1, ha1_ne, ha1⟩ := liftK_projK_exists_smul hnz1
    obtain ⟨a2, ha2_ne, ha2⟩ := liftK_projK_exists_smul hnz2
    rw [ha1, ha2, det2] at hdet0
    simp only [Pi.smul_apply, smul_eq_mul] at hdet0
    have hdet_l : det2 (liftK (projK (evalK G1K (M1K *ᵥ liftK (some z)))))
        (liftK (projK (M1K *ᵥ evalK GEK (liftK (some z))))) = 0 := by
      have hmul : a1 * a2 * det2 (liftK (projK (evalK G1K (M1K *ᵥ liftK (some z)))))
          (liftK (projK (M1K *ᵥ evalK GEK (liftK (some z))))) = 0 := by
        unfold det2
        linear_combination hdet0
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha1_ne ha2_ne)
    have hpeq : projK (evalK G1K (M1K *ᵥ liftK (some z))) =
        projK (M1K *ᵥ evalK GEK (liftK (some z))) := by
      by_contra hne
      exact (det2_ne_zero_iff _ _).mpr hne hdet_l
    rw [hev1, projK_smul (pow_ne_zero d hc1), hmv2, projK_smul hc2] at hpeq
    exact hpeq

end ConjugacyAndSubfield

set_option maxHeartbeats 1600000 in
theorem small_points_of_vojta (hVojta : VojtaStmt) (hHeightInv : HeightInvStmt) : (by
  classical
  exact
  ∃ c B : ℕ × ℕ → ℕ, Computable c ∧ Computable B ∧
  ∀ d D : ℕ, 2 ≤ d → 1 ≤ D → 1 ≤ c (d,D) ∧ 1 ≤ B (d,D) ∧
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  let a := H / (c (d,D) : ℝ)
  ∃ u : Option K → ℝ, (∀ x, Filter.Tendsto
    (fun n : ℕ => h (f^[n] x) / (d : ℝ)^n) Filter.atTop (nhds (u x))) ∧
  {x : Option K | u x ≤ a}.encard ≤ (B (d,D) : ENat)) := by
  classical
  obtain ⟨Cv, Lv, hCv_comp, hLv_comp, hVoj⟩ := hVojta
  refine ⟨cParam, BParam Cv Lv, computable_cParam, computable_BParam hCv_comp hLv_comp, ?_⟩
  intro d D hd hD
  refine ⟨le_max_left 1 _, ?_, ?_⟩
  · exact le_trans (by omega : 1 ≤ 1 + D * (2 * UParam Cv Lv (d, D) + 1) ^ (D + 1)) (le_max_right _ _)
  intro K _ _ hKD C lift proj eval good act h ht F hF f H a
  obtain ⟨uF, huF⟩ := Conjectures.Erdos.Ms19CanonicalLimit d hd K F hF
  refine ⟨uF, fun x => (huF x).1, ?_⟩
  obtain ⟨G, hG, hHG, M0, hM0, hconj0⟩ := Conjectures.Erdos.Ms19MinimumFrame d hd K F hF
  change H = 1 + ht G at hHG
  obtain ⟨uG, huG⟩ := Conjectures.Erdos.Ms19CanonicalLimit d hd K G hG
  have hH_ge_one : (1 : ℝ) ≤ H := by
    rw [hHG]
    have : 0 ≤ ht G := div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hu_conj : ∀ x : Option K, uG (projK (M0 *ᵥ liftK x)) = uF x :=
    conjugacy_canon_eq hd hM0 hconj0 (fun x => (huF x).1) (fun y => (huG y).1)
  have hencard_eq : {x : Option K | uF x ≤ a}.encard = {y : Option K | uG y ≤ a}.encard := by
    let eM := mobiusEquiv M0 hM0
    refine Set.encard_congr
      { toFun := fun x => ⟨eM x.1, by
          change uG (projK (M0 *ᵥ liftK x.1)) ≤ a
          rw [hu_conj]
          exact x.2⟩
        invFun := fun y => ⟨eM.symm y.1, by
          change uF (eM.symm y.1) ≤ a
          have hy : uG y.1 ≤ a := y.2
          have h1 : uG (eM (eM.symm y.1)) = uF (eM.symm y.1) := hu_conj (eM.symm y.1)
          rw [eM.apply_symm_apply] at h1
          linarith only [hy, h1]⟩
        left_inv := fun x => Subtype.ext (eM.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eM.apply_symm_apply y.1) }
  rw [hencard_eq]
  have hR_le : (2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ)) / ((d : ℝ) - 1) ≤ (Rnat d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlog : Real.log ((2 * d).factorial : ℝ) ≤ (powBound (2 * d) : ℝ) :=
      (real_log_nat_le _).trans (by exact_mod_cast fact_le_powBound (2 * d))
    have hnum : 2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ) ≤ (Rnat d : ℝ) := by
      unfold Rnat; push_cast; linarith
    have hnn : 0 ≤ 2 * (d : ℝ) + Real.log ((2 * d).factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * d).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * d)
      linarith [Real.log_nonneg h1]
    exact (div_le_self hnn hd1).trans hnum
  have hG_err : ∀ x : Option K, |h x - uG x| ≤ (Rnat d : ℝ) * H := by
    intro x
    have h1 := (huG x).2.2
    rw [← hHG] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hR_le (by linarith))
  have hc_ge_d : (d : ℝ) ≤ (cParam (d, D) : ℝ) := by
    exact_mod_cast le_trans (by omega : d ≤ 2 * Kfac (d, D) * d + d) (le_max_right _ _)
  have hc_pos : (0 : ℝ) < (cParam (d, D) : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ha_le_H : (d : ℝ) * a ≤ H := by
    unfold a
    rw [mul_div_assoc', div_le_iff₀ hc_pos]
    nlinarith
  -- Show any Finset S inside {y | uG y ≤ a} has card ≤ BParam Cv Lv (d, D)
  suffices hfin_cap : ∀ S : Finset (Option K), (∀ x ∈ S, uG x ≤ a) →
      S.card ≤ BParam Cv Lv (d, D) by
    by_contra hgt
    have hlt : (BParam Cv Lv (d, D) : ENat) < {y : Option K | uG y ≤ a}.encard :=
      lt_of_not_ge hgt
    have hex_fin : ∃ S : Finset (Option K), (S : Set (Option K)) ⊆ {y : Option K | uG y ≤ a} ∧
        S.card = BParam Cv Lv (d, D) + 1 := by
      have hle : ((BParam Cv Lv (d, D) + 1 : ℕ) : ENat) ≤ {y : Option K | uG y ≤ a}.encard := by
        exact Order.add_one_le_of_lt hlt
      obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq hle
      have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
      refine ⟨ht_fin.toFinset, by simpa using ht_sub, ?_⟩
      have h1 : (ht_fin.toFinset.card : ENat) = ((BParam Cv Lv (d, D) + 1 : ℕ) : ENat) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, ht_card]
      exact Nat.cast_injective h1
    obtain ⟨S, hS_sub, hS_card⟩ := hex_fin
    have hle := hfin_cap S (fun x hx => hS_sub hx)
    omega
  intro S hS
  by_cases hHlow : H ≤ (H0Param Cv Lv (d, D) : ℝ)
  · -- LOW HEIGHT REGIME: Northcott count
    let L_nc : ℝ := (bnat d : ℝ) * (H0Param Cv Lv (d, D) : ℝ)
    have hL_nn : 0 ≤ L_nc := by positivity
    have hS_ht : ∀ z : K, some z ∈ S → Height.logHeight₁ z / (Module.finrank ℚ K : ℝ) ≤ L_nc := by
      intro z hz
      have hu : uG (some z) ≤ H := by
        have h1 := hS (some z) hz
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        have hda : a ≤ (d : ℝ) * a := by
          have ha_nn : 0 ≤ a := div_nonneg (by linarith) hc_pos.le
          nlinarith
        linarith
      have hh : h (some z) ≤ (bnat d : ℝ) * H := by
        have herr := hG_err (some z)
        have h1 := (abs_le.mp herr).2
        unfold bnat
        push_cast
        linarith
      have hsame : Height.logHeight₁ z / (Module.finrank ℚ K : ℝ) = h (some z) := by
        change Height.logHeight₁ z / (Module.finrank ℚ K : ℝ) =
          Height.logHeight ![z, (1 : K)] / (Module.finrank ℚ K : ℝ)
        rw [Height.logHeight₁_eq_logHeight]
      rw [hsame]
      exact hh.trans (mul_le_mul_of_nonneg_left hHlow (Nat.cast_nonneg _))
    have hU_gt : (2 : ℝ) ^ D * Real.exp ((D : ℝ) * L_nc) < (UParam Cv Lv (d, D) : ℝ) := by
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      let Nexp : ℕ := D * bnat d * H0Param Cv Lv (d, D)
      have hDL : (D : ℝ) * L_nc = (Nexp : ℝ) := by
        unfold L_nc Nexp; push_cast; ring
      have hexpN : Real.exp (Nexp : ℝ) ≤ (3 : ℝ) ^ Nexp := by
        rw [show (Nexp : ℝ) = (Nexp : ℝ) * 1 by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le Nexp
      have h2D : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
      have hmul : (2 : ℝ) ^ D * Real.exp ((D : ℝ) * L_nc) ≤ (2 : ℝ) ^ D * (3 : ℝ) ^ Nexp := by
        rw [hDL]
        exact mul_le_mul_of_nonneg_left hexpN h2D.le
      have hU_eq : (UParam Cv Lv (d, D) : ℝ) = (2 : ℝ) ^ D * (3 : ℝ) ^ Nexp + 1 := by
        unfold UParam Nexp; push_cast; ring
      linarith
    obtain ⟨emb⟩ := Conjectures.Erdos.Ms19NorthcottCode K D hD hKD L_nc hL_nn
      (UParam Cv Lv (d, D)) hU_gt S hS_ht
    have hcard : S.card ≤ 1 + D * (2 * UParam Cv Lv (d, D) + 1) ^ (D + 1) := by
      have h1 := Fintype.card_le_of_injective emb emb.injective
      simp only [Fintype.card_coe, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] at h1
      linarith
    exact hcard.trans (le_max_right _ _)
  · -- HIGH HEIGHT REGIME: Contradiction via Baker + HighEndpoints + FieldCost + Vojta
    push Not at hHlow
    by_contra hbig
    push Not at hbig
    let k := kParam Lv (d, D)
    let q := d ^ k
    have hk4 : 4 ≤ k := le_max_left 4 _
    have hk1 : 1 ≤ k := by omega
    have hMk_le : 2 * MkParam Lv (d, D) ≤ k := le_max_right 4 _
    have hq_sq : k * k ≤ q :=
      (two_pow_ge_sq hk4).trans (Nat.pow_le_pow_left hd k)
    have hq_ge_Mk : 2 * MkParam Lv (d, D) * k ≤ q := by
      have : 2 * MkParam Lv (d, D) * k ≤ k * k := Nat.mul_le_mul_right k hMk_le
      omega
    have hq4 : 4 ≤ q := by nlinarith
    have hSq : q ≤ S.card := by
      have : q ≤ BParam Cv Lv (d, D) := le_max_left _ _
      omega
    obtain ⟨S0, Q, hS0S, hT0Q, hQT, hQcard, hT0lo⟩ := exists_prefix_subset S (act G) hq4 hSq
    -- Normalize G to G' with an entry = 1
    have hGne : G ≠ 0 := goodK_ne_zero hG
    have hex_nz : ∃ p0 : Fin 2 × Fin (d + 1), G p0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hGne (funext hall)
    obtain ⟨p0G, hp0G⟩ := hex_nz
    let G' : C := (G p0G)⁻¹ • G
    have hG'_good : good G' := by
      intro x y hxy
      obtain ⟨i, hi⟩ := hG x y hxy
      refine ⟨i, ?_⟩
      have hfactor :
          ∑ j : Fin (d + 1), algebraMap K (AlgebraicClosure K) (G' (i, j)) * x ^ j.val * y ^ (d - j.val) =
          algebraMap K (AlgebraicClosure K) (G p0G)⁻¹ *
            ∑ j : Fin (d + 1), algebraMap K (AlgebraicClosure K) (G (i, j)) * x ^ j.val * y ^ (d - j.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [G', Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      rw [hfactor]
      exact mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero hp0G)) hi
    have hG'_act : ∀ x : Option K, act G' x = act G x := by
      intro x
      change projK (evalK ((G p0G)⁻¹ • G) (liftK x)) = projK (evalK G (liftK x))
      have hev : evalK ((G p0G)⁻¹ • G) (liftK x) = (G p0G)⁻¹ • evalK G (liftK x) := by
        funext i
        simp only [evalK, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hev, projK_smul (inv_ne_zero hp0G)]
    have hG'_ht : ht G' = ht G := by
      unfold ht G'
      rw [Height.logHeight_smul_eq_logHeight G (inv_ne_zero hp0G)]
    have hG'_entry_ht : ∀ p : Fin 2 × Fin (d + 1),
        Height.logHeight₁ (G' p) / (Module.finrank ℚ K : ℝ) ≤ (bnat d : ℝ) * H := by
      intro p
      have h1 : Height.logHeight₁ (G' p) ≤ Height.logHeight G' := by
        rw [Height.logHeight₁_eq_logHeight]
        apply CobaltHeight.select G' ![G' p, (1 : K)]
        intro j
        fin_cases j
        · exact Or.inr ⟨p, rfl⟩
        · exact Or.inr ⟨p0G, by simp [G', inv_mul_cancel₀ hp0G]⟩
      have h2 : Height.logHeight₁ (G' p) / (Module.finrank ℚ K : ℝ) ≤ ht G' :=
        div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      rw [hG'_ht] at h2
      have hbn : (1 : ℝ) ≤ (bnat d : ℝ) := by unfold bnat; push_cast; linarith
      nlinarith
    have hQ_u : ∀ x ∈ Q, uG x ≤ (d : ℝ) * a := by
      intro x hx
      have hx' := hQT hx
      rw [Finset.mem_union] at hx'
      rcases hx' with hxS | hxImg
      · have h1 := hS x hxS
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
        have ha_nn : 0 ≤ a := div_nonneg (by linarith) hc_pos.le
        nlinarith
      · rw [Finset.mem_image] at hxImg
        obtain ⟨y, hyS, rfl⟩ := hxImg
        rw [(huG y).2.1]
        exact mul_le_mul_of_nonneg_left (hS y hyS) (Nat.cast_nonneg d)
    have hQ_ht : ∀ x ∈ Q, h x ≤ (bnat d : ℝ) * H := by
      intro x hx
      have h1 := (abs_le.mp (hG_err x)).2
      have h2 := (hQ_u x hx).trans ha_le_H
      unfold bnat
      push_cast
      linarith
    -- Build subfield E = Q(G', Q)
    let Tgen : Finset K :=
      Finset.univ.image G' ∪ Q.biUnion (fun x => Option.elim x ∅ (fun z => {z}))
    have hTgen_ht : ∀ z ∈ Tgen, Height.logHeight₁ z / (Module.finrank ℚ K : ℝ) ≤ (bnat d : ℝ) * H := by
      intro z hz
      rw [Finset.mem_union] at hz
      rcases hz with h1 | h2
      · rw [Finset.mem_image] at h1
        obtain ⟨p, _, rfl⟩ := h1
        exact hG'_entry_ht p
      · rw [Finset.mem_biUnion] at h2
        obtain ⟨x, hxQ, hxz⟩ := h2
        cases x with
        | none => simp at hxz
        | some w =>
          simp only [Option.elim_some, Finset.mem_singleton] at hxz
          subst hxz
          have := hQ_ht (some z) hxQ
          simpa [h, lift, Height.logHeight₁_eq_logHeight] using this
    let E := IntermediateField.adjoin ℚ (Tgen : Set K)
    have hED : Module.finrank ℚ E ≤ D :=
      (LinearMap.finrank_le_finrank_of_injective (f := E.val.toLinearMap) E.val.injective).trans hKD
    have hE_discr : Real.log |(NumberField.discr E : ℝ)| / (Module.finrank ℚ E : ℝ) ≤
        (CdiscNat d D : ℝ) * H := by
      have hbn1 : (1 : ℝ) ≤ (bnat d : ℝ) := by unfold bnat; push_cast; linarith
      have hfc := (field_cost_of_heightInv hHeightInv K D hD hKD (bnat d : ℝ) H hbn1 hH_ge_one
        Tgen hTgen_ht).2
      have hlogD1 : Real.log ((D : ℝ) + 1) ≤ (D : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using real_log_nat_le (D + 1)
      have hlog2 : Real.log 2 ≤ 2 := by
        simpa using real_log_nat_le 2
      have hLle : (D : ℝ) * ((bnat d : ℝ) + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1) ≤
          (LfcNat d D : ℝ) := by
        unfold LfcNat; push_cast; nlinarith
      have hCle : ((D : ℝ) - 1) * (Real.log 2 + 2 * ((D : ℝ) + 1) *
          ((D : ℝ) * ((bnat d : ℝ) + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1))) ≤
          (CdiscNat d D : ℝ) := by
        unfold CdiscNat; push_cast
        have hpos_in : 0 ≤ Real.log 2 + 2 * ((D : ℝ) + 1) *
            ((D : ℝ) * ((bnat d : ℝ) + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1)) := by
          have : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          positivity
        have h1 : Real.log 2 + 2 * ((D : ℝ) + 1) *
            ((D : ℝ) * ((bnat d : ℝ) + 2 * Real.log ((D : ℝ) + 1)) + Real.log ((D : ℝ) + 1)) ≤
            2 + 2 * ((D : ℝ) + 1) * (LfcNat d D : ℝ) := by nlinarith
        exact mul_le_mul (by linarith) h1 hpos_in (Nat.cast_nonneg D)
      exact hfc.trans (mul_le_mul_of_nonneg_right hCle (by linarith))
    -- Pull G', Q, S0 down into E
    let GE : Co E d := fun p =>
      ⟨G' p, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem G' (Finset.mem_univ p)))⟩
    have hGE_val : (fun p => algebraMap E K (GE p)) = G' := funext fun _ => rfl
    have hGE_good : goodK GE := goodK_of_subring_emb hd GE (by rw [hGE_val]; exact hG'_good)
    have hGE_ht : Height.logHeight GE / (Module.finrank ℚ E : ℝ) = ht G := by
      rw [← hG'_ht, ← hGE_val]
      exact (absHeight_algebraMap hHeightInv GE).symm
    let ιE : Option E → Option K := Option.map E.val
    have hιE_inj : Function.Injective ιE := Option.map_injective E.val.injective
    have hιE_act : ∀ x : Option E, act G (ιE x) = ιE (actK GE x) := by
      intro x
      rw [← hG'_act]
      have hl : liftK (ιE x) = fun i => algebraMap E K (liftK x i) := by
        cases x <;> funext i <;> fin_cases i <;> simp [ιE, liftK]
      have hev : evalK G' (liftK (ιE x)) = fun i => algebraMap E K (evalK GE (liftK x) i) := by
        funext i
        simp only [evalK, hl, ← hGE_val, map_sum, map_mul, map_pow]
      change projK (evalK G' (liftK (ιE x))) = Option.map E.val (projK (evalK GE (liftK x)))
      rw [hev]
      unfold projK
      by_cases h1 : evalK GE (liftK x) 1 = 0
      · simp [h1]
      · have h1' : algebraMap E K (evalK GE (liftK x) 1) ≠ 0 :=
          (map_ne_zero (algebraMap E K)).mpr h1
        simp only [h1, h1', ↓reduceIte, Option.map_some, map_div₀]
        rfl
    have hιE_h : ∀ x : Option E,
        Height.logHeight (liftK x) / (Module.finrank ℚ E : ℝ) = h (ιE x) := by
      intro x
      have hl : liftK (ιE x) = fun i => algebraMap E K (liftK x i) := by
        cases x <;> funext i <;> fin_cases i <;> simp [ιE, liftK]
      change Height.logHeight (liftK x) / (Module.finrank ℚ E : ℝ) =
        Height.logHeight (liftK (ιE x)) / (Module.finrank ℚ K : ℝ)
      rw [hl]
      exact (absHeight_algebraMap hHeightInv (liftK x)).symm
    -- Every element of Q lies in the image of ιE
    have hQ_memE : ∀ x ∈ Q, ∃ y : Option E, ιE y = x := by
      intro x hx
      cases x with
      | none => exact ⟨none, rfl⟩
      | some z =>
        have hz : z ∈ Tgen := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨some z, hx, Finset.mem_singleton_self z⟩)
        exact ⟨some ⟨z, IntermediateField.subset_adjoin ℚ _ hz⟩, rfl⟩
    choose pullQ hpullQ using fun x : ↥Q => hQ_memE x.1 x.2
    let QE : Finset (Option E) := Finset.univ.image pullQ
    have hQE_img : QE.image ιE = Q := by
      ext x
      simp only [QE, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
        rw [hpullQ ⟨y, hy⟩]
        exact hy
      · intro hx
        exact ⟨pullQ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hpullQ ⟨x, hx⟩⟩
    have hQE_card : QE.card = q := by
      have := Finset.card_image_of_injective QE hιE_inj
      rw [hQE_img, hQcard] at this
      exact this.symm
    let S0E : Finset (Option E) := QE.filter (fun x => ιE x ∈ S0)
    have hS0E_img : S0E.image ιE = S0 := by
      ext x
      simp only [S0E, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
      · intro hx
        have hxQ : x ∈ Q := hT0Q (Finset.mem_union_left _ hx)
        rw [← hQE_img, Finset.mem_image] at hxQ
        obtain ⟨y, hyQE, rfl⟩ := hxQ
        exact ⟨y, ⟨hyQE, hx⟩, rfl⟩
    let T0E : Finset (Option E) := S0E ∪ S0E.image (actK GE)
    have hT0E_img : T0E.image ιE = S0 ∪ S0.image (act G) := by
      ext x
      simp only [T0E, Finset.image_union, Finset.mem_union, hS0E_img, Finset.mem_image]
      constructor
      · rintro (h1 | ⟨y, ⟨z, hz, rfl⟩, rfl⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨ιE z, by rw [← hS0E_img]; exact Finset.mem_image_of_mem ιE hz, hιE_act z⟩
      · rintro (h1 | ⟨z, hz, rfl⟩)
        · exact Or.inl h1
        · rw [← hS0E_img, Finset.mem_image] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          exact Or.inr ⟨actK GE y, ⟨y, hy, rfl⟩, (hιE_act y).symm⟩
    have hT0E_sub_QE : T0E ⊆ QE := by
      intro x hx
      have hx' : ιE x ∈ Q := hT0Q (by rw [← hT0E_img]; exact Finset.mem_image_of_mem ιE hx)
      rw [← hQE_img, Finset.mem_image] at hx'
      obtain ⟨y, hy, heq⟩ := hx'
      rwa [← hιE_inj heq]
    have hT0E_card_lo : q - 1 ≤ T0E.card := by
      have := Finset.card_image_of_injective T0E hιE_inj
      rw [hT0E_img] at this
      omega
    have hS0E_card : 4 * d ≤ S0E.card := by
      have h1 : T0E.card ≤ S0E.card + (S0E.image (actK GE)).card := Finset.card_union_le _ _
      have h2 : (S0E.image (actK GE)).card ≤ S0E.card := Finset.card_image_le
      have hq_big : 8 * d + 2 ≤ q := by
        have hMk1 : 24 * (d + 1) + 8 * d + 4 ≤ MkParam Lv (d, D) := le_max_left _ _
        nlinarith only [hMk1, hk4, hq_ge_Mk]
      omega
    -- Check H_E = H
    let setHE : Set ℝ := {r : ℝ | ∃ G1 : Co E d, goodK G1 ∧
      Height.logHeight G1 / (Module.finrank ℚ E : ℝ) = r ∧
      ∃ M : Matrix (Fin 2) (Fin 2) E, M.det ≠ 0 ∧
      ∀ x : Option E, actK G1 (projK (M *ᵥ liftK x)) = projK (M *ᵥ liftK (actK GE x))}
    let HE : ℝ := 1 + sInf setHE
    have hHE_eq : HE = H := by
      have hmem_self : Height.logHeight GE / (Module.finrank ℚ E : ℝ) ∈ setHE := by
        refine ⟨GE, hGE_good, rfl, 1, by rw [Matrix.det_one]; exact one_ne_zero, fun x => ?_⟩
        rw [Matrix.one_mulVec, Matrix.one_mulVec, projK_liftK, projK_liftK]
      have hbdd : BddBelow setHE := by
        refine ⟨0, ?_⟩
        rintro r ⟨G1, _, rfl, _⟩
        exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
      have hle : HE ≤ H := by
        unfold HE
        rw [hHG, ← hGE_ht]
        linarith [csInf_le hbdd hmem_self]
      have hge : H ≤ HE := by
        unfold HE
        have hsetK_bdd : BddBelow {r : ℝ | ∃ G1 : C, good G1 ∧ ht G1 = r ∧
            ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
            ∀ x : Option K, act G1 (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))} := by
          refine ⟨0, ?_⟩
          rintro r ⟨G1, _, rfl, _⟩
          exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
        have hsub : setHE ⊆ {r : ℝ | ∃ G1 : C, good G1 ∧ ht G1 = r ∧
            ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
            ∀ x : Option K, act G1 (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))} := by
          rintro r ⟨G1, hG1, hr, M1, hM1, hconj1⟩
          let G1K : C := fun p => algebraMap E K (G1 p)
          let M1K : Matrix (Fin 2) (Fin 2) K := M1.map (algebraMap E K)
          have hG1K_good : good G1K := by
            have hdet1 : (sylvMat G1).det ≠ 0 := sylvMat_detGood G1 hG1
            have hdetK : (sylvMat G1K).det ≠ 0 := by
              rw [show sylvMat G1K = (algebraMap E K).mapMatrix (sylvMat G1) from
                sylvMat_map (algebraMap E K) G1, ← RingHom.map_det (algebraMap E K)]
              exact (map_ne_zero (algebraMap E K)).mpr hdet1
            exact goodK_of_sylvMat_det_ne_zero hd G1K hdetK
          have hG1K_ht : ht G1K = r := by
            rw [← hr]
            exact absHeight_algebraMap hHeightInv G1
          have hM1K_det : M1K.det ≠ 0 := by
            change ((algebraMap E K).mapMatrix M1).det ≠ 0
            rw [← RingHom.map_det (algebraMap E K) M1]
            exact (map_ne_zero _).mpr hM1
          have hconj1K : ∀ x : Option K, act G1K (proj (M1K *ᵥ lift x)) = proj (M1K *ᵥ lift (act G x)) := by
            intro x
            rw [← hG'_act]
            exact conjugacy_lift_from_subfield GE G1 hGE_good hG1 G1K G' rfl hGE_val.symm
              hG1K_good hG'_good M1 hM1 hconj1 x
          refine ⟨G1K, hG1K_good, hG1K_ht, M1K * M0, by rw [Matrix.det_mul]; exact mul_ne_zero hM1K_det hM0, ?_⟩
          intro x
          have hmob_comp : ∀ y : Option K, proj (M1K *ᵥ lift (proj (M0 *ᵥ lift y))) =
              proj ((M1K * M0) *ᵥ lift y) := by
            intro y
            have hMv : M0 *ᵥ liftK y ≠ 0 := by
              intro h0
              have hNM := Matrix.nonsing_inv_mul M0 (isUnit_iff_ne_zero.mpr hM0)
              have := congrArg (M0⁻¹ *ᵥ ·) h0
              rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.mulVec_zero] at this
              exact liftK_ne_zero y this
            obtain ⟨c, hc, hvec⟩ := liftK_projK_exists_smul hMv
            have h1 : M1K *ᵥ liftK (projK (M0 *ᵥ liftK y)) = c⁻¹ • ((M1K * M0) *ᵥ liftK y) := by
              calc
                M1K *ᵥ liftK (projK (M0 *ᵥ liftK y))
                  = M1K *ᵥ (c⁻¹ • (M0 *ᵥ liftK y)) := by
                      conv_rhs => rw [hvec]
                      rw [inv_smul_smul₀ hc]
                _ = c⁻¹ • (M1K *ᵥ (M0 *ᵥ liftK y)) := Matrix.mulVec_smul _ _ _
                _ = c⁻¹ • ((M1K * M0) *ᵥ liftK y) := by rw [Matrix.mulVec_mulVec]
            change projK (M1K *ᵥ liftK (projK (M0 *ᵥ liftK y))) = projK ((M1K * M0) *ᵥ liftK y)
            rw [h1, projK_smul (inv_ne_zero hc)]
          have hconj0x : act G (proj (M0 *ᵥ lift x)) = proj (M0 *ᵥ lift (f x)) := hconj0 x
          rw [← hmob_comp x, hconj1K (proj (M0 *ᵥ lift x)), hconj0x, hmob_comp (f x)]
        unfold H
        linarith [csInf_le_csInf hsetK_bdd ⟨_, hmem_self⟩ hsub]
      exact le_antisymm hle hge
    -- Apply Baker collision bound on (E, GE, QE)
    have hE_can : ∀ x ∈ QE, ∀ i : ℕ,
        Height.logHeight (liftK ((actK GE)^[i] x)) / (Module.finrank ℚ E : ℝ) ≤
          (d : ℝ) ^ i * ((d : ℝ) * a) + (Rnat d : ℝ) * H := by
      intro x hx i
      have hiterE : (act G)^[i] (ιE x) = ιE ((actK GE)^[i] x) := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hιE_act]
      have hu_iter : ∀ n : ℕ, uG ((act G)^[n] (ιE x)) = (d : ℝ) ^ n * uG (ιE x) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hstep : uG (act G ((act G)^[n] (ιE x))) = (d : ℝ) * uG ((act G)^[n] (ιE x)) :=
            (huG ((act G)^[n] (ιE x))).2.1
          rw [Function.iterate_succ_apply', hstep, ih, pow_succ']
          ring
      rw [hιE_h, ← hiterE]
      have h1 := (abs_le.mp (hG_err ((act G)^[i] (ιE x)))).2
      have hxu : uG (ιE x) ≤ (d : ℝ) * a := hQ_u (ιE x) (by rw [← hQE_img]; exact Finset.mem_image_of_mem ιE hx)
      rw [hu_iter i] at h1
      have hmul := mul_le_mul_of_nonneg_left hxu (pow_nonneg (Nat.cast_nonneg d) i)
      linarith only [h1, hmul]
    have hbaker_raw := baker_collision_sum_bound hd hk1 GE hGE_good QE hQE_card
    have hbaker_sum :
        ∑ x ∈ QE, ∑ y ∈ QE, goodE GE hGE_good x y ≤
          2 * ((q : ℝ) * ((q : ℝ) - 1) * ((d : ℝ) * a) +
            (q : ℝ) * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H +
            Real.log (q.factorial : ℝ)) := by
      have hgeom : ((d : ℝ) - 1) * ∑ i ∈ Finset.range k, (d : ℝ) ^ i = (q : ℝ) - 1 := by
        rw [mul_comm, geom_sum_mul (d : ℝ) k]
        push_cast [q]; rfl
      have hinner :
          ∑ x ∈ QE, ∑ i ∈ Finset.range k,
            (Height.logHeight (liftK ((actK GE)^[i] x)) / (Module.finrank ℚ E : ℝ)) ≤
          (q : ℝ) * ((∑ i ∈ Finset.range k, (d : ℝ) ^ i) * ((d : ℝ) * a) +
            (k : ℝ) * ((Rnat d : ℝ) * H)) := by
        calc
          ∑ x ∈ QE, ∑ i ∈ Finset.range k,
              (Height.logHeight (liftK ((actK GE)^[i] x)) / (Module.finrank ℚ E : ℝ))
            ≤ ∑ _x ∈ QE, ∑ i ∈ Finset.range k, ((d : ℝ) ^ i * ((d : ℝ) * a) + (Rnat d : ℝ) * H) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i _ => hE_can x hx i
          _ = (q : ℝ) * ((∑ i ∈ Finset.range k, (d : ℝ) ^ i) * ((d : ℝ) * a) +
                (k : ℝ) * ((Rnat d : ℝ) * H)) := by
              rw [Finset.sum_const, hQE_card, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hd1_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinner hd1_nn
      have hrew : ((d : ℝ) - 1) * ((q : ℝ) * ((∑ i ∈ Finset.range k, (d : ℝ) ^ i) * ((d : ℝ) * a) +
            (k : ℝ) * ((Rnat d : ℝ) * H))) =
          (q : ℝ) * ((q : ℝ) - 1) * ((d : ℝ) * a) +
            (q : ℝ) * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H := by
        linear_combination (q : ℝ) * ((d : ℝ) * a) * hgeom
      rw [hrew] at hmul
      linarith
    -- Select low-energy triple (p0, p1, pinf) in QE
    obtain ⟨p0, hp0, p1, hp1, pinf, hpinf, h01, h0i, h1i, htriple_e, htriple_deg⟩ :=
      select_low_energy_triple QE (by omega) (goodE GE hGE_good)
        (goodE_nonneg GE hGE_good) (goodE_symm GE hGE_good) (goodE_self GE hGE_good)
    let avg : ℝ := (∑ x ∈ QE, ∑ y ∈ QE, goodE GE hGE_good x y) / ((q : ℝ) * ((q : ℝ) - 1))
    rw [hQE_card] at htriple_e htriple_deg
    change goodE GE hGE_good p0 p1 + goodE GE hGE_good p0 pinf + goodE GE hGE_good p1 pinf ≤ 6 * avg at htriple_e
    change ∑ x ∈ QE, (goodE GE hGE_good x p0 + goodE GE hGE_good x p1 + goodE GE hGE_good x pinf) ≤
      6 * (q : ℝ) * avg at htriple_deg
    -- Apply Ms19HighEndpoints on (E, GE, S0E, M = mobiusMat p0 p1 pinf)
    let M := mobiusMat p0 p1 pinf
    have hM_det : M.det ≠ 0 := mobiusMat_det_ne_zero h01 h0i h1i
    have hHE_large : 2 * (1 + Real.log ((2 * d + 1).factorial : ℝ)) < HE := by
      rw [hHE_eq]
      have h1 : Real.log ((2 * d + 1).factorial : ℝ) ≤ (powBound (2 * d + 1) : ℝ) :=
        (real_log_nat_le _).trans (by exact_mod_cast fact_le_powBound (2 * d + 1))
      have h2 : (2 * (1 + powBound (2 * d + 1)) : ℕ) ≤ H0Param Cv Lv (d, D) := by
        dsimp only [H0Param]; omega
      have h2r : 2 * (1 + (powBound (2 * d + 1) : ℝ)) ≤ (H0Param Cv Lv (d, D) : ℝ) := by
        exact_mod_cast h2
      linarith only [h1, h2r, hHlow]
    have hhigh_raw := Conjectures.Erdos.Ms19HighEndpoints d hd E GE hGE_good hHE_large
      S0E hS0E_card M hM_det
    let high := T0E.filter fun x =>
      HE / (2 * (2 * (d : ℝ) + 1) * ((d : ℝ) + 1)) ≤
        Height.logHeight (liftK (projK (M *ᵥ liftK x))) / (Module.finrank ℚ E : ℝ)
    dsimp only at hhigh_raw
    have hhigh_card : T0E.card ≤ 4 * (d + 1) * high.card := by
      refine le_trans (le_of_eq (congrArg Finset.card ?_))
        (le_trans hhigh_raw (Nat.mul_le_mul_left _ (le_of_eq (congrArg Finset.card ?_))))
      · ext x
        simp only [T0E, Finset.mem_union, Finset.mem_image]
        rfl
      · ext x
        simp only [high, T0E, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        rfl
    let U : Finset (Option E) := ((high.erase p0).erase p1).erase pinf
    have hU_sub_high : U ⊆ high :=
      (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hU_sub_QE : U ⊆ QE := hU_sub_high.trans ((Finset.filter_subset _ _).trans hT0E_sub_QE)
    have hU_card : q ≤ 8 * (d + 1) * U.card := by
      have h1 : high.card - 3 ≤ U.card := by
        have ha : high.card - 1 ≤ (high.erase p0).card := Finset.pred_card_le_card_erase
        have hb : (high.erase p0).card - 1 ≤ ((high.erase p0).erase p1).card :=
          Finset.pred_card_le_card_erase
        have hc : ((high.erase p0).erase p1).card - 1 ≤ U.card := Finset.pred_card_le_card_erase
        omega
      have h1' : high.card ≤ U.card + 3 := by omega
      have hT0' : q ≤ T0E.card + 1 := by omega
      have hq_24 : 24 * (d + 1) + 2 ≤ q := by
        have hMk1 : 24 * (d + 1) + 8 * d + 4 ≤ MkParam Lv (d, D) := le_max_left _ _
        nlinarith only [hMk1, hk4, hq_ge_Mk]
      nlinarith only [h1', hT0', hq_24, hhigh_card]
    -- Apply Markov on U
    let wU : Option E → ℝ := fun x =>
      goodE GE hGE_good x p0 + goodE GE hGE_good x p1 + goodE GE hGE_good x pinf
    have hwU_nn : ∀ x ∈ U, 0 ≤ wU x := fun x _ => by
      linarith only [goodE_nonneg GE hGE_good x p0, goodE_nonneg GE hGE_good x p1,
        goodE_nonneg GE hGE_good x pinf]
    have havg_nn : 0 ≤ avg := by
      unfold avg
      have hE_nn : 0 ≤ ∑ x ∈ QE, ∑ y ∈ QE, goodE GE hGE_good x y :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => goodE_nonneg GE hGE_good x y
      have hq_pos : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by
        have hq4r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
        nlinarith only [hq4r]
      exact div_nonneg hE_nn hq_pos.le
    have hU_sum : ∑ x ∈ U, wU x ≤ 6 * (q : ℝ) * avg := by
      calc
        ∑ x ∈ U, wU x ≤ ∑ x ∈ QE, wU x :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_sub_QE fun x _ _ => by
            linarith only [goodE_nonneg GE hGE_good x p0, goodE_nonneg GE hGE_good x p1,
              goodE_nonneg GE hGE_good x pinf]
        _ ≤ 6 * (q : ℝ) * avg := htriple_deg
    have hmarkov := markov_half_subset U wU hwU_nn (6 * (q : ℝ) * avg) (by positivity) hU_sum
    let U' := U.filter (fun x => (U.card : ℝ) * wU x ≤ 2 * (6 * (q : ℝ) * avg))
    change U.card ≤ 2 * U'.card at hmarkov
    have hU'_sub_U : U' ⊆ U := Finset.filter_subset _ _
    have hU'_w : ∀ x ∈ U', wU x ≤ 96 * ((d : ℝ) + 1) * avg := by
      intro x hx
      have h1 := (Finset.mem_filter.mp hx).2
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by
        have hUgt : 0 < U.card := by nlinarith only [hq4, hU_card]
        exact_mod_cast hUgt
      have hqU : (q : ℝ) ≤ 8 * ((d : ℝ) + 1) * (U.card : ℝ) := by exact_mod_cast hU_card
      have h2 : (U.card : ℝ) * wU x ≤ (U.card : ℝ) * (96 * ((d : ℝ) + 1) * avg) := by
        nlinarith only [h1, hqU, havg_nn]
      exact le_of_mul_le_mul_left h2 hUpos
    -- Apply Vojta avoidance polynomial P on U'.image (crossRatio p0 p1 pinf)
    let m := mParam (d, D)
    have hm1 : 1 ≤ m := le_max_left 1 _
    obtain ⟨P, hP_ne, hP_deg, hP_vojta⟩ := hVoj m D hm1 hD
    have hU'_gt_L : P.totalDegree < U'.card := by
      have hMk2 : 16 * (d + 1) * (Lv (m, D) + 1) ≤ MkParam Lv (d, D) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hqL : 16 * (d + 1) * (Lv (m, D) + 1) ≤ q := by nlinarith only [hMk2, hk4, hq_ge_Mk]
      have h1 : q ≤ 16 * (d + 1) * U'.card := by nlinarith only [hU_card, hmarkov]
      have h2 : Lv (m, D) + 1 ≤ U'.card := by nlinarith only [hqL, h1]
      omega
    have hcr_inj : Set.InjOn (crossRatio p0 p1 pinf) (U' : Set (Option E)) := by
      intro x hx y hy hxy
      have hxi : x ≠ pinf := by
        have hxU : x ∈ U := hU'_sub_U hx
        exact (Finset.mem_erase.mp hxU).1
      have hyi : y ≠ pinf := by
        have hyU : y ∈ U := hU'_sub_U hy
        exact (Finset.mem_erase.mp hyU).1
      have hp1 := projK_mobiusMat_eq_some h01 hxi
      have hp2 := projK_mobiusMat_eq_some h01 hyi
      have hpeq : mobiusEquiv M hM_det x = mobiusEquiv M hM_det y := by
        change projK (M *ᵥ liftK x) = projK (M *ᵥ liftK y)
        rw [hp1, hp2, hxy]
      exact (mobiusEquiv M hM_det).injective hpeq
    let Vcr : Finset E := U'.image (crossRatio p0 p1 pinf)
    have hVcr_card : Vcr.card = U'.card := Finset.card_image_of_injOn hcr_inj
    obtain ⟨t, htV, htP⟩ := exists_aeval_ne_zero m P hP_ne Vcr (by omega)
    choose xs hxsU' hxs_eq using fun i : Fin m => Finset.mem_image.mp (htV i)
    have hxs_ne : ∀ i : Fin m, xs i ≠ p0 ∧ xs i ≠ p1 ∧ xs i ≠ pinf := by
      intro i
      have hxU : xs i ∈ U := hU'_sub_U (hxsU' i)
      have h1 := Finset.mem_erase.mp hxU
      have h2 := Finset.mem_erase.mp h1.2
      have h3 := Finset.mem_erase.mp h2.2
      exact ⟨h3.1, h2.1, h1.1⟩
    have ht_ne : ∀ i : Fin m, t i ≠ 0 ∧ t i ≠ 1 := fun i => by
      rw [← hxs_eq i]
      exact crossRatio_ne_zero_one h01 h0i h1i (hxs_ne i).1 (hxs_ne i).2.1 (hxs_ne i).2.2
    obtain ⟨T_E, hTE_set, hvoj_ineq⟩ := hP_vojta E hED t ht_ne htP
    -- Lower bound Vojta LHS via HighEndpoints
    have hlhs : ((m : ℝ) / (2 * (denom0 d : ℝ))) * H ≤
        (∑ i : Fin m, Height.logHeight ![t i, (1 : E)] / (Module.finrank ℚ E : ℝ)) / 2 := by
      have hterm : ∀ i : Fin m, H / (denom0 d : ℝ) ≤
          Height.logHeight ![t i, (1 : E)] / (Module.finrank ℚ E : ℝ) := by
        intro i
        have hxi : xs i ∈ high := hU_sub_high (hU'_sub_U (hxsU' i))
        have hhi := (Finset.mem_filter.mp hxi).2
        rw [projK_mobiusMat_eq_some h01 (hxs_ne i).2.2, hxs_eq i] at hhi
        have hdenom : 2 * (2 * (d : ℝ) + 1) * ((d : ℝ) + 1) = (denom0 d : ℝ) := by
          unfold denom0; push_cast; ring
        rw [hHE_eq, hdenom] at hhi
        exact hhi
      have hsum : (m : ℝ) * (H / (denom0 d : ℝ)) ≤
          ∑ i : Fin m, Height.logHeight ![t i, (1 : E)] / (Module.finrank ℚ E : ℝ) := by
        calc
          (m : ℝ) * (H / (denom0 d : ℝ)) = ∑ _i : Fin m, (H / (denom0 d : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin m, Height.logHeight ![t i, (1 : E)] / (Module.finrank ℚ E : ℝ) :=
            Finset.sum_le_sum fun i _ => hterm i
      have hlhs_eq : ((m : ℝ) / (2 * (denom0 d : ℝ))) * H =
          ((m : ℝ) * (H / (denom0 d : ℝ))) / 2 := by ring
      rw [hlhs_eq]
      exact div_le_div_of_nonneg_right hsum (by norm_num)
    -- Upper bound Vojta RHS via FieldCost + BadReduction + CrossRatio + Baker
    have hTE_cond : ∀ w ∈ T_E, ∃ i : Fin m,
        w (crossRatio p0 p1 pinf (xs i)) ≠ 1 ∨ w (crossRatio p0 p1 pinf (xs i) - 1) < 1 := by
      intro w hw
      have hw' : w ∈ (T_E : Set _) := hw
      rw [hTE_set] at hw'
      obtain ⟨i, hi⟩ := hw'
      exact ⟨i, by rwa [hxs_eq i]⟩
    have hplaces_le := place_sum_le_bad_plus_goodE GE hGE_good h01 h0i h1i xs
      (fun i => (hxs_ne i).1) (fun i => (hxs_ne i).2.1) (fun i => (hxs_ne i).2.2) T_E hTE_cond
    have hbad_le : (∑ w ∈ badPlaces GE hGE_good, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (Module.finrank ℚ E : ℝ) ≤ (Rnat d : ℝ) * H := by
      have h1 := badPlaces_sum_bound GE hGE_good
      rw [hGE_ht] at h1
      have hht_le : ht G ≤ H := by linarith only [hHG]
      have hlog : Real.log ((2 * d).factorial : ℝ) ≤ (powBound (2 * d) : ℝ) :=
        (real_log_nat_le _).trans (by exact_mod_cast fact_le_powBound (2 * d))
      have hlogH : Real.log ((2 * d).factorial : ℝ) ≤ (powBound (2 * d) : ℝ) * H :=
        hlog.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hH_ge_one)
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      unfold Rnat; push_cast; nlinarith only [h1, hht_le, hlogH, hd_nn]
    have hgood_xs_le :
        goodE GE hGE_good p0 p1 + goodE GE hGE_good p0 pinf + goodE GE hGE_good p1 pinf +
        ∑ i : Fin m, (goodE GE hGE_good (xs i) p0 + goodE GE hGE_good (xs i) p1 +
          goodE GE hGE_good (xs i) pinf) ≤
        (Kfac (d, D) : ℝ) * avg := by
      have hsum_xs : ∑ i : Fin m, wU (xs i) ≤ (m : ℝ) * (96 * ((d : ℝ) + 1) * avg) := by
        calc
          ∑ i : Fin m, wU (xs i) ≤ ∑ _i : Fin m, (96 * ((d : ℝ) + 1) * avg) :=
            Finset.sum_le_sum fun i _ => hU'_w (xs i) (hxsU' i)
          _ = (m : ℝ) * (96 * ((d : ℝ) + 1) * avg) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hKf : (Kfac (d, D) : ℝ) = 6 + 96 * (m : ℝ) * ((d : ℝ) + 1) := by
        unfold Kfac m; push_cast; ring
      rw [hKf]
      linarith only [htriple_e, hsum_xs]
    have hKfac_avg : (Kfac (d, D) : ℝ) * avg + (Cv (m, D) : ℝ) ≤ 3 * H := by
      have hq4r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
      have hq1_pos : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith only [hq4r]
      have havg_le : avg ≤
          2 * ((d : ℝ) * a) +
          2 * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H / ((q : ℝ) - 1) +
          2 * Real.log (q.factorial : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        unfold avg
        rw [div_le_iff₀ hq1_pos]
        have hq_ne : (q : ℝ) ≠ 0 := by linarith only [hq4r]
        have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith only [hq4r]
        have hrhs_eq :
            (2 * ((d : ℝ) * a) +
              2 * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H / ((q : ℝ) - 1) +
              2 * Real.log (q.factorial : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) *
              ((q : ℝ) * ((q : ℝ) - 1)) =
            2 * ((q : ℝ) * ((q : ℝ) - 1) * ((d : ℝ) * a) +
              (q : ℝ) * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H +
              Real.log (q.factorial : ℝ)) := by
          have hq1_prod_ne : (q : ℝ) * ((q : ℝ) - 1) ≠ 0 := mul_ne_zero hq_ne hq1_ne
          rw [add_mul, add_mul, div_mul_cancel₀ _ hq1_prod_ne,
            show 2 * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H / ((q : ℝ) - 1) *
                ((q : ℝ) * ((q : ℝ) - 1)) =
              (2 * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H * (q : ℝ)) *
                (((q : ℝ) - 1) / ((q : ℝ) - 1)) by ring,
            div_self hq1_ne, mul_one]
          ring
        rw [hrhs_eq]
        exact hbaker_sum
      -- Term 1: Kfac * 2 * (d * a) ≤ H
      have ht1 : (Kfac (d, D) : ℝ) * (2 * ((d : ℝ) * a)) ≤ H := by
        unfold a
        have hc_ge : (2 * Kfac (d, D) * d : ℝ) ≤ (cParam (d, D) : ℝ) := by
          exact_mod_cast le_trans (by omega : 2 * Kfac (d, D) * d ≤ 2 * Kfac (d, D) * d + d)
            (le_max_right _ _)
        rw [show (Kfac (d, D) : ℝ) * (2 * ((d : ℝ) * (H / (cParam (d, D) : ℝ)))) =
            ((2 * Kfac (d, D) * d : ℝ) / (cParam (d, D) : ℝ)) * H by ring]
        have hfrac : (2 * Kfac (d, D) * d : ℝ) / (cParam (d, D) : ℝ) ≤ 1 :=
          (div_le_one hc_pos).mpr hc_ge
        nlinarith only [hfrac, hH_ge_one]
      -- Term 2: Kfac * 2 * (d - 1) * k * Rnat d * H / (q - 1) ≤ H
      have ht2 : (Kfac (d, D) : ℝ) * (2 * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H / ((q : ℝ) - 1)) ≤ H := by
        have hq1_pos' : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq4r]
        have hMk3 : 2 * Kfac (d, D) * d * Rnat d + 1 ≤ MkParam Lv (d, D) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hnum_le : 2 * (Kfac (d, D) : ℝ) * (d : ℝ) * (Rnat d : ℝ) * (k : ℝ) ≤ (q : ℝ) - 1 := by
          have hnat : 2 * Kfac (d, D) * d * Rnat d * k + 1 ≤ q := by nlinarith only [hMk3, hk4, hq_ge_Mk]
          have hnatr : 2 * (Kfac (d, D) : ℝ) * (d : ℝ) * (Rnat d : ℝ) * (k : ℝ) + 1 ≤ (q : ℝ) := by
            exact_mod_cast hnat
          linarith only [hnatr]
        rw [show (Kfac (d, D) : ℝ) * (2 * ((d : ℝ) - 1) * (k : ℝ) * (Rnat d : ℝ) * H / ((q : ℝ) - 1)) =
            ((2 * (Kfac (d, D) : ℝ) * ((d : ℝ) - 1) * (Rnat d : ℝ) * (k : ℝ)) / ((q : ℝ) - 1)) * H by ring]
        have hnum_le' : 2 * (Kfac (d, D) : ℝ) * ((d : ℝ) - 1) * (Rnat d : ℝ) * (k : ℝ) ≤ (q : ℝ) - 1 := by
          have hnn : 0 ≤ 2 * (Kfac (d, D) : ℝ) * (Rnat d : ℝ) * (k : ℝ) := by positivity
          nlinarith only [hnum_le, hnn]
        have hfrac : (2 * (Kfac (d, D) : ℝ) * ((d : ℝ) - 1) * (Rnat d : ℝ) * (k : ℝ)) / ((q : ℝ) - 1) ≤ 1 :=
          (div_le_one hq1_pos').mpr hnum_le'
        nlinarith only [hfrac, hH_ge_one]
      -- Term 3: Kfac * 2 * log(q!) / (q*(q-1)) + Cv(m, D) ≤ H0 < H
      have ht3 : (Kfac (d, D) : ℝ) * (2 * Real.log (q.factorial : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
          (Cv (m, D) : ℝ) ≤ H := by
        have hq1_ge1 : (1 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) := by nlinarith only [hq4r]
        have hlog_nn : 0 ≤ Real.log (q.factorial : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.factorial_pos q)
        have hlog_le : Real.log (q.factorial : ℝ) ≤ (powBound q : ℝ) :=
          (real_log_nat_le _).trans (by exact_mod_cast fact_le_powBound q)
        have hdiv : 2 * Real.log (q.factorial : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 2 * (powBound q : ℝ) :=
          (div_le_self (by linarith only [hlog_nn]) hq1_ge1).trans (by linarith only [hlog_le])
        have hH0_ge : 2 * (Kfac (d, D) : ℝ) * (powBound q : ℝ) + (Cv (m, D) : ℝ) ≤
            (H0Param Cv Lv (d, D) : ℝ) := by
          have hnat : 2 * Kfac (d, D) * powBound q + Cv (m, D) ≤ H0Param Cv Lv (d, D) := by
            dsimp only [H0Param, q, k, m]; omega
          exact_mod_cast hnat
        have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (Kfac (d, D)))
        linarith only [hmul, hH0_ge, hHlow]
      have hmul_avg := mul_le_mul_of_nonneg_left havg_le (Nat.cast_nonneg (Kfac (d, D)))
      linarith only [hmul_avg, ht1, ht2, ht3]
    -- Final contradiction!
    have hT_div : ∑ w ∈ T_E, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / (Module.finrank ℚ E : ℝ) =
        (∑ w ∈ T_E, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) / (Module.finrank ℚ E : ℝ) :=
      (Finset.sum_div T_E _ _).symm
    have hm_large : ((CdiscNat d D : ℝ) + (Rnat d : ℝ) + 4) * H ≤
        ((m : ℝ) / (2 * (denom0 d : ℝ))) * H := by
      have hdenom_pos : (0 : ℝ) < 2 * (denom0 d : ℝ) := by
        unfold denom0; positivity
      have hm_ge : (2 * denom0 d * (CdiscNat d D + Rnat d + 4) : ℕ) ≤ m := le_max_right _ _
      have hm_ger : (2 * (denom0 d : ℝ)) * ((CdiscNat d D : ℝ) + (Rnat d : ℝ) + 4) ≤ (m : ℝ) := by
        exact_mod_cast hm_ge
      have hdiv : (CdiscNat d D : ℝ) + (Rnat d : ℝ) + 4 ≤ (m : ℝ) / (2 * (denom0 d : ℝ)) :=
        (le_div_iff₀ hdenom_pos).mpr (by linarith only [hm_ger])
      nlinarith only [hdiv, hH_ge_one]
    rw [hT_div] at hvoj_ineq
    linarith only [hlhs, hvoj_ineq, hE_discr, hplaces_le, hbad_le, hgood_xs_le, hKfac_avg, hm_large, hH_ge_one]

end Ms19SmallPointsProof
