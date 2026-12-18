import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.PortSrc -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Arithmetic.FourTermSeventhPowers
open Classical

namespace baseSubalgebra

def SrcSubMembershipConstSrcData {F : Type} [Field F] (T : Set F) (w w' : Valuation F Γ) : Prop :=
  ∃ len : ℝ, 0 < len ∧ ∀ g ∈ T, primrecSucc (w' g) = -primrecSucc (w g) ∧ logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) ∧
    (w g ≤ 1 ↔ w' g ≤ 1)

theorem lenInProof_7 {F : Type} [Field F] {T : Set F} {w w' : Valuation F Γ} (h : SrcSubMembershipConstSrcData T w w') :
    SrcSubMembershipConstSrcData T w' w := by
  obtain ⟨len, hl, h⟩ := h
  refine ⟨len, hl, fun g hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h g hg
  refine ⟨by rw [h1]; ring, ?_, h3.symm⟩
  rw [h2, h1]
  push_cast
  ring

structure cardCharZero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (base : Set F) (T : A.I × PadicAlgCl p → Set F) (j : A.I) where
  V : Type
  finite : Finite V
  S : V → DualNumberInProof p (PadicAlgCl p) F D
  src : (Σ x, (S x).Dir) → A.I × PadicAlgCl p
  mvPolynomialEqLam : ∀ e, A.SubmoduleMatrixCondition_3 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  edge : ∀ e e', Edge e e' → src e = src e' ∧ SrcSubMembershipConstSrcData (T (src e)) ((S e.1).w e.2) ((S e'.1).w e'.2)
  port : Bool → Σ x, (S x).Dir
  hSrcIdentity : ∀ b, src (port b) = (j, 0)
  link : ∀ b, (b = false → A.c j ≠ 0) → ∀ w, (A.H j).Germ b w →
    SrcSubMembershipConstSrcData (T (j, 0)) w ((S (port b).1).w (port b).2)
  kinds : ∀ e, (∃ e', Edge e e') ∨ (∃ b, (b = false → A.c j ≠ 0) ∧ e = port b) ∨
    A.HyperbolicNumberFieldCondition base (src e) ((S e.1).w e.2) ∨ A.PlacePrimrecSuccCondition_2 (T (src e)) (src e) ((S e.1).w e.2)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) (port true).1 x
  core : V → Prop
  up : ∀ x, (S x).Dir
  toFunInvFun : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ MeasureSubgroupEquivCondition (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = toFunInvFun e.1 b)
  hNeInProof_4 : ∀ b, (b = false → A.c j ≠ 0) →
    (¬ core (port b).1 ∧ (port b).2 = up (port b).1) ∨
    (A.c j ≠ 0 ∧ core (port b).1 ∧ MeasureSubgroupEquivCondition (S (port b).1) (port b).2 ∧
      A.drop (j, 0) ((S (port b).1).w (port b).2) ≤ 0 ∧ ∃ b', (port b).2 = toFunInvFun (port b).1 b')
  subCard : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, ∀ a, subalgebraInProof (A.c j) a → 0 < primrecSucc ((A.H j).u a (g / h)) →
    ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ a, subalgebraInProof (A.c j) a → (∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0) →
    ∃ e, src e = (j, a) ∧ A.PlacePrimrecSuccCondition_2 (T (j, a)) (j, a) ((S e.1).w e.2)

section Cut
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D) (j : A.I)
def SubmoduleMvPolynomialCondition (c a ρ : (PadicAlgCl p)) (o : Bool) : Prop := (subalgebraInProof c a ∨ a = 0) ∧ ρ ≠ 0 ∧
  if o then ‖ρ‖ < 1 ∧ ‖c‖ ≤ max ‖a‖ ‖ρ‖ else ‖ρ‖ ≤ 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖
def NumberFieldCloseLogHeightSetupData (a ρ : (PadicAlgCl p)) (o : Bool) (w : Valuation F Γ) : Prop := ∀ g, g ≠ 0 → ∃ ε > (0 : ℝ), ∀ σ, IntegralIdentityLogCondition (A.c j) a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε →
  logLeNatAbs ((A.H j).v a σ g) = logLeNatAbs (w g) - primrecSucc (w g) * |Real.log ‖σ‖ - Real.log ‖ρ‖|

structure DualNumberDirTopPortData (a ρ : (PadicAlgCl p)) (pick : (PadicAlgCl p) → (PadicAlgCl p)) where
  S : DualNumberInProof p (PadicAlgCl p) F D
  isMaximalIffAlgebraMap : S.Dir → (PadicAlgCl p)
  top : S.Dir
  totalDegreeIffEval : (PadicAlgCl p) → S.Dir
  finsuppStrictBound : S.finsuppStrictBound = (A.H j).v a ρ
  side : ∀ d, NumberFieldCloseLogHeightSetupData A j (isMaximalIffAlgebraMap d) ρ (d = top) (S.w d) ∧ S.δ d = (A.H j).δ (isMaximalIffAlgebraMap d)
  hTopEqA : isMaximalIffAlgebraMap top = a
  hTopDistinct : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → totalDegreeIffEval b ≠ top ∧ isMaximalIffAlgebraMap (totalDegreeIffEval b) = pick b
  all : ∀ d, d ≠ top → ‖isMaximalIffAlgebraMap d - a‖ ≤ ‖ρ‖ ∧ d = totalDegreeIffEval (isMaximalIffAlgebraMap d)

namespace dropBound_2

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem valuationIffComap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' ≤ primrecSucc γ) := by
  rw [multiplicativeIdentity h, multiplicativeIdentity h', WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_le_toLex, neg_le_neg_iff]
  simp [logLeNatAbs, primrecSucc]

theorem mulBoundInProof_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by
  simp only [logLeNatAbs, one_ne_zero, ↓reduceDIte]
  rfl

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  simp only [primrecSucc, one_ne_zero, ↓reduceDIte]
  rfl

theorem iffHoLtOrEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = 0) (ho' : primrecSucc γ' = 0) :
    γ ≤ γ' ↔ logLeNatAbs γ ≤ logLeNatAbs γ' := by
  rw [valuationIffComap h h', ho, ho']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem xEqY_2 {v : Valuation F Γ} {x y : F} (h : v (x / y - 1) < 1) : v x = v y := by
  have h1 : v (x / y) = 1 := by
    have := Valuation.map_add_eq_of_lt_right v (x := x / y - 1) (y := 1) (by simpa using h)
    simpa using this
  have hy : v y ≠ 0 := by
    intro hy
    rw [Valuation.zero_iff] at hy
    simp [hy] at h1
  rw [map_div₀] at h1
  exact (div_eq_one_iff_eq hy).1 h1

theorem aevalIdentity_16 {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂) (h1 : r₂ ≤ 1) :
    ∃ x : (PadicAlgCl p), r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  obtain ⟨π, hValueNeZero, primrecSuccPolynomial⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have hr₂ : 0 < r₂ := h0.trans h
  have hq0Impl : 0 ≤ r₁ / r₂ := (div_pos h0 hr₂).le
  have hq : r₁ / r₂ < 1 := (div_lt_one hr₂).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hValueNeZero hq
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq π n.succ_pos
  have hynImpl : ‖y‖ ^ (n + 1) = ‖π‖ := by rw [← norm_pow, hy]
  have hs1 : ‖y‖ < 1 := by
    by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := n + 1) hc
    linarith
  have hsq : r₁ / r₂ < ‖y‖ := by
    by_contra hc
    push Not at hc
    have h2 := pow_le_pow_left₀ (norm_nonneg y) hc (n + 1)
    have h3 : (r₁ / r₂) ^ (n + 1) ≤ (r₁ / r₂) ^ n := pow_le_pow_of_le_one hq0Impl hq.le (Nat.le_succ n)
    linarith
  have hs0 : 0 < ‖y‖ := hq0Impl.trans_lt hsq
  have ex : ∃ k : ℕ, ‖y‖ ^ k < r₂ := exists_pow_lt_of_lt_one hr₂ hs1
  refine ⟨y ^ Nat.find ex, ?_, by rw [norm_pow]; exact Nat.find_spec ex⟩
  have hk : Nat.find ex ≠ 0 := by
    intro hk
    have := Nat.find_spec ex
    rw [hk, pow_zero] at this
    linarith
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hminImpl : r₂ ≤ ‖y‖ ^ k := by
    have := Nat.find_min ex (m := k) (by omega)
    push Not at this
    exact this
  rw [norm_pow, hk', pow_succ]
  have : r₁ / r₂ * r₂ = r₁ := div_mul_cancel₀ _ hr₂.ne'
  nlinarith

theorem isOpenMemTarget {c a ρ : (PadicAlgCl p)} {o : Bool} (h : SubmoduleMvPolynomialCondition c a ρ o) {m : ℝ} (hm : 0 < m) :
    ∃ σ, IntegralIdentityLogCondition c a σ ∧ (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) ∧
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < m := by
  obtain ⟨hinImpl, hρ, ho⟩ := h
  have kInProof : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ho ⊢
    set r₁ := max (‖ρ‖ * Real.exp (-m)) (if ‖c‖ < ‖ρ‖ then ‖c‖ else 0) with hr₁
    have h1 : 0 < r₁ := lt_max_of_lt_left (mul_pos kInProof (Real.exp_pos _))
    have he : Real.exp (-m) < 1 := by
      have := Real.exp_lt_exp.2 (show -m < 0 by linarith)
      simpa using this
    have h2 : r₁ < ‖ρ‖ := by
      refine max_lt (by nlinarith) ?_
      split_ifs with hc
      · exact hc
      · exact kInProof
    obtain ⟨σ, hs1, hs2Impl⟩ := aevalIdentity_16 (p := p) h1 h2 ho.1
    have algebraMapInProof_146 : 0 < ‖σ‖ := h1.trans hs1
    refine ⟨σ, ⟨hinImpl, norm_pos_iff.1 algebraMapInProof_146, hs2Impl.trans_le ho.1, ?_⟩, hs2Impl, ?_⟩
    · by_cases hc : ‖c‖ < ‖ρ‖
      · have : ‖c‖ ≤ r₁ := by
          rw [hr₁, ite_eq_left_iff.mpr (fun h' => absurd hc h')]
          exact le_max_right _ _
        exact lt_max_of_lt_right (this.trans_lt hs1)
      · have : ‖c‖ < ‖a‖ := by
          rcases lt_max_iff.1 ho.2 with h | h
          · exact h
          · exact absurd h hc
        exact lt_max_of_lt_left this
    · have hl : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log algebraMapInProof_146 hs2Impl
      have hl2Impl : Real.log (‖ρ‖ * Real.exp (-m)) < Real.log ‖σ‖ :=
        Real.log_lt_log (mul_pos kInProof (Real.exp_pos _)) ((le_max_left _ _).trans_lt hs1)
      rw [Real.log_mul kInProof.ne' (Real.exp_pos _).ne', Real.log_exp] at hl2Impl
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  · simp only [ite_true] at ho ⊢
    have he : 1 < Real.exp m := by
      have := Real.exp_lt_exp.2 hm
      simpa using this
    have h2 : ‖ρ‖ < min 1 (‖ρ‖ * Real.exp m) := lt_min ho.1 (by nlinarith)
    obtain ⟨σ, hs1, hs2Impl⟩ := aevalIdentity_16 (p := p) kInProof h2 (min_le_left _ _)
    have algebraMapInProof_146 : 0 < ‖σ‖ := kInProof.trans hs1
    refine ⟨σ, ⟨hinImpl, norm_pos_iff.1 algebraMapInProof_146, hs2Impl.trans_le (min_le_left _ _), ?_⟩, hs1, ?_⟩
    · rcases hinImpl with ⟨-, hc0 | hca⟩ | rfl
      · rw [hc0, norm_zero]
        exact lt_max_of_lt_right algebraMapInProof_146
      · exact lt_max_of_lt_left hca
      · have := ho.2
        rw [norm_zero, max_eq_right (norm_nonneg _)] at this ⊢
        exact this.trans_lt hs1
    · have hl : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log kInProof hs1
      have hl2Impl : Real.log ‖σ‖ < Real.log (‖ρ‖ * Real.exp m) :=
        Real.log_lt_log algebraMapInProof_146 (hs2Impl.trans_le (min_le_right _ _))
      rw [Real.log_mul kInProof.ne' (Real.exp_pos _).ne', Real.log_exp] at hl2Impl
      rw [abs_sub_lt_iff]
      constructor <;> linarith

end dropBound_2

namespace dropBound_2

theorem valuationIdentity_5 {a ρ : (PadicAlgCl p)} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o)
    (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) {g : F} (hg : g ≠ 0) {α β δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → logLeNatAbs ((A.H j).v a σ g) = α + β * Real.log ‖σ‖) :
    (primrecSucc (w g) : ℝ) = if o then -β else β := by
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨σ₁, ha₁, hs₁, hl₁⟩ := isOpenMemTarget (p := p) h (lt_min hε hδ)
  have hp₁ : 0 < ‖σ₁‖ := norm_pos_iff.2 ha₁.2.1
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hNeInProof : Real.log ‖σ₁‖ ≠ Real.log ‖ρ‖ := by
    intro he
    have := Real.log_injOn_pos (Set.mem_Ioi.2 hp₁) (Set.mem_Ioi.2 hρ) he
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hs₁
      linarith
    · simp only [ite_true] at hs₁
      linarith
  have ht₁ : 0 < |Real.log ‖σ₁‖ - Real.log ‖ρ‖| := abs_pos.2 (sub_ne_zero.2 hNeInProof)
  obtain ⟨σ₂, ha₂, hs₂, hl₂⟩ := isOpenMemTarget (p := p) h ht₁
  have hp₂ : 0 < ‖σ₂‖ := norm_pos_iff.2 ha₂.2.1
  have e₁ := hs σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_left _ _))
  have f₁ := hf σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_right _ _))
  have e₂ := hs σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_left _ _)))
  have f₂ := hf σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_right _ _)))
  cases o
  · simp only [Bool.false_eq_true, ite_false] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖σ₁‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₁ hs₁
    have l₂ : Real.log ‖σ₂‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₂ hs₂
    rw [abs_of_neg (sub_neg.2 l₁)] at e₁ hl₂
    rw [abs_of_neg (sub_neg.2 l₂)] at e₂ hl₂
    have key : (β - primrecSucc (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith
  · simp only [ite_true] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖ρ‖ < Real.log ‖σ₁‖ := Real.log_lt_log hρ hs₁
    have l₂ : Real.log ‖ρ‖ < Real.log ‖σ₂‖ := Real.log_lt_log hρ hs₂
    rw [abs_of_pos (sub_pos.2 l₁)] at e₁ hl₂
    rw [abs_of_pos (sub_pos.2 l₂)] at e₂ hl₂
    have key : (β + primrecSucc (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith

theorem mono {a ρ : (PadicAlgCl p)} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o)
    (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) (g g' : F)
    (hle : ∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (A.H j).v a σ g ≤ (A.H j).v a σ g') : w g ≤ w g' := by
  by_cases hg : g = 0
  · simp [hg]
  have hg0 : ∀ σ, (A.H j).v a σ g ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg
  by_cases hg' : g' = 0
  · obtain ⟨σ, ha, -, -⟩ := isOpenMemTarget (p := p) h one_pos
    have := hle σ ha
    rw [hg', map_zero, le_zero_iff] at this
    exact absurd this (hg0 σ)
  have hDivNeZeroDistinct : ∀ σ, (A.H j).v a σ g' ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg'
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨ε', hε', hs'⟩ := hw g' hg'
  have key : ∀ m, 0 < m → ∃ t : ℝ, 0 < t ∧ t < m ∧
      logLeNatAbs (w g) - primrecSucc (w g) * t ≤ logLeNatAbs (w g') - primrecSucc (w g') * t := by
    intro m hm
    obtain ⟨σ, ha, hsdImpl, hl⟩ := isOpenMemTarget (p := p) h (lt_min hm (lt_min hε hε'))
    refine ⟨|Real.log ‖σ‖ - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 ?_),
      hl.trans_le (min_le_left _ _), ?_⟩
    · intro he
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 ha.2.1))
        (Set.mem_Ioi.2 (norm_pos_iff.2 h.2.1)) he
      cases o
      · simp only [Bool.false_eq_true, ite_false] at hsdImpl
        linarith
      · simp only [ite_true] at hsdImpl
        linarith
    · have hl' := hl.trans_le (min_le_right _ _)
      rw [← hs σ ha hsdImpl (hl'.trans_le (min_le_left _ _)),
        ← hs' σ ha hsdImpl (hl'.trans_le (min_le_right _ _)),
        ← iffHoLtOrEq (hg0 σ) (hDivNeZeroDistinct σ) ((A.H j).real _ _ _) ((A.H j).real _ _ _)]
      exact hle σ ha
  rw [valuationIffComap ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hg')]
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  rcases h1.lt_or_eq with h1 | h1
  · set x : ℝ := (primrecSucc (w g) : ℝ) - primrecSucc (w g')
    set d := logLeNatAbs (w g) - logLeNatAbs (w g')
    have hd : 0 < d := sub_pos.2 h1
    obtain ⟨t, ht, htm, hk⟩ := key (d / (|x| + 1)) (div_pos hd (by positivity))
    rw [lt_div_iff₀ (by positivity)] at htm
    have : x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (le_abs_self x) ht.le
    nlinarith
  · have h3 := h2 h1.symm
    obtain ⟨t, ht, -, hk⟩ := key 1 one_pos
    have h4 : ((primrecSucc (w g) : ℤ) : ℝ) < primrecSucc (w g') := by exact_mod_cast h3
    rw [h1] at hk
    nlinarith

theorem subIdentity_258 {a σ : (PadicAlgCl p)} (hσ : IntegralIdentityLogCondition (A.c j) a σ) :
    (A.H j).v a σ (A.z j - (algebraMap (PadicAlgCl p) F) a) = (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) σ) := by
  have := (A.H j).algebraicIndependentIdentity a σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
    Polynomial.coeff_X_one, map_one] at this
  have hs : (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hσ.2.1
  rw [map_div₀] at this
  exact (div_eq_one_iff_eq hs).1 this

theorem logIdentity_207 (a σ t : (PadicAlgCl p)) : logLeNatAbs ((A.H j).v a σ ((algebraMap (PadicAlgCl p) F) t)) = Real.log ‖t‖ := (A.H j).norm a σ t

end dropBound_2

namespace dropBound_2

theorem logIdentity_199 {a σ : (PadicAlgCl p)} (hσ : IntegralIdentityLogCondition (A.c j) a σ) :
    logLeNatAbs ((A.H j).v a σ (A.z j)) = Real.log (max ‖a‖ ‖σ‖) := by
  by_cases ha : a = 0
  · subst ha
    have := subIdentity_258 A j hσ
    rw [map_zero, sub_zero] at this
    rw [this, logIdentity_207, norm_zero, max_eq_right (norm_nonneg _)]
  have algebraMapInProof_146 : σ ≠ 0 := hσ.2.1
  have hsn : (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact algebraMapInProof_146
  set b := a / σ with hb
  have hb0Impl : b ≠ 0 := div_ne_zero ha algebraMapInProof_146
  have hg := (A.H j).algebraicIndependentIdentity a σ hσ (Polynomial.X + Polynomial.C b)
  have e1 : Polynomial.aeval ((A.z j - (algebraMap (PadicAlgCl p) F) a) / (algebraMap (PadicAlgCl p) F) σ) (Polynomial.X + Polynomial.C b) =
      A.z j / (algebraMap (PadicAlgCl p) F) σ := by
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hb, map_div₀]
    rw [← add_div, sub_add_cancel]
  have hcf : ∀ n, (Polynomial.X + Polynomial.C b).coeff n =
      (if n = 1 then 1 else 0) + (if n = 0 then b else 0) := by
    intro n
    simp [Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
  have hsup : (Polynomial.X + Polynomial.C b).support.sup
      (fun n => (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) ((Polynomial.X + Polynomial.C b).coeff n))) =
      max ((A.H j).v a σ ((algebraMap (PadicAlgCl p) F) b)) 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n _
      rw [hcf]
      rcases n with _ | _ | n
      · simp
      · simp
      · simp
    · apply max_le
      · have h0 : (0 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simpa using hb0Impl
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          ((algebraMap (PadicAlgCl p) F) ((Polynomial.X + Polynomial.C b).coeff n))) h0
        simpa [hcf] using this
      · have h1 : (1 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simp
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          ((algebraMap (PadicAlgCl p) F) ((Polynomial.X + Polynomial.C b).coeff n))) h1
        simpa [hcf] using this
  rw [e1, hsup, map_div₀] at hg
  have hbnImpl : (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) b) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hb0Impl
  have hCardEqLeAddRight : 0 < ‖σ‖ := norm_pos_iff.2 algebraMapInProof_146
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hNormNeNe_2 : ‖b‖ = ‖a‖ / ‖σ‖ := by rw [hb, norm_div]
  rcases le_total ‖a‖ ‖σ‖ with hle | hle
  · have hvImpl : (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) b) ≤ 1 := by
      rw [iffHoLtOrEq hbnImpl one_ne_zero ((A.H j).real _ _ _) normRightCongrRight, logIdentity_207, valueEqZero_15]
      apply Real.log_nonpos (norm_nonneg _)
      rw [hNormNeNe_2]
      exact div_le_one_of_le₀ hle hCardEqLeAddRight.le
    rw [max_eq_right hvImpl] at hg
    rw [(div_eq_one_iff_eq hsn).1 hg, logIdentity_207, max_eq_right hle]
  · have hvImpl : 1 ≤ (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) b) := by
      rw [iffHoLtOrEq one_ne_zero hbnImpl normRightCongrRight ((A.H j).real _ _ _), logIdentity_207, valueEqZero_15]
      apply Real.log_nonneg
      rw [hNormNeNe_2]
      exact (one_le_div hCardEqLeAddRight).2 hle
    rw [max_eq_left hvImpl, hb, map_div₀, map_div₀] at hg
    rw [div_left_inj₀ hsn] at hg
    rw [hg, logIdentity_207, max_eq_left hle]

end dropBound_2

namespace dropBound_2

theorem primrecSuccIdentity_32 {a ρ : (PadicAlgCl p)} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o)
    (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) :
    (primrecSucc (w (D (A.z j))) = 0 ∨ primrecSucc (w (D (A.z j))) = primrecSucc (w (A.z j - (algebraMap (PadicAlgCl p) F) a))) ∧
      (A.c j ≠ 0 → a = 0 → primrecSucc (w (D (A.z j))) = primrecSucc (w (A.z j - (algebraMap (PadicAlgCl p) F) a))) := by
  obtain ⟨κ, hκ, hst⟩ := A.dirInProof j
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hDz : D (A.z j) ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := isOpenMemTarget (p := p) h one_pos
    intro he
    have := hst a σ ha
    rw [he, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hL : ∀ σ, IntegralIdentityLogCondition (A.c j) a σ → logLeNatAbs ((A.H j).v a σ (D (A.z j))) =
      Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log (max ‖a‖ ‖σ‖) := by
    intro σ ha
    have e := xEqY_2 (hst a σ ha)
    have hNeInProof : (A.H j).v a σ ((algebraMap (PadicAlgCl p) F) κ * if A.c j = 0 then 1 else A.z j) ≠ 0 := by
      rw [← e, Valuation.ne_zero_iff]
      exact hDz
    rw [map_mul] at hNeInProof
    rw [e, map_mul, mulBoundInProof_5 (left_ne_zero_of_mul hNeInProof) (right_ne_zero_of_mul hNeInProof), logIdentity_207]
    split_ifs
    · rw [map_one, valueEqZero_15]
    · rw [logIdentity_199 A j ha]
  have hz0Impl : A.z j - (algebraMap (PadicAlgCl p) F) a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := isOpenMemTarget (p := p) h one_pos
    intro he
    have := subIdentity_258 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ha.2.1)) this.symm
  have h1 := valuationIdentity_5 A j h hw hz0Impl (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [subIdentity_258 A j ha, logIdentity_207]; ring)
  have one : ∀ δ, 0 < δ → (∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j ≠ 0 ∧ ‖a‖ ≤ ‖σ‖) →
      primrecSucc (w (D (A.z j))) = primrecSucc (w (A.z j - (algebraMap (PadicAlgCl p) F) a)) := by
    intro δ hδ hσ
    have h2 := valuationIdentity_5 A j h hw hDz (α := Real.log ‖κ‖) (β := 1) hδ (fun σ ha hs hl => by
      obtain ⟨hc, hle⟩ := hσ σ ha hs hl
      rw [hL σ ha, max_eq_right hle]
      simp [hc])
    rw [← h1] at h2
    exact_mod_cast h2
  have zero : ∀ δ, 0 < δ → (∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j = 0 ∨ ‖σ‖ ≤ ‖a‖) →
      primrecSucc (w (D (A.z j))) = 0 := by
    intro δ hδ hσ
    have h2 := valuationIdentity_5 A j h hw hDz (α := Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log ‖a‖)
      (β := 0) hδ (fun σ ha hs hl => by
        rw [hL σ ha]
        rcases hσ σ ha hs hl with hc | hle
        · simp [hc]
        · split_ifs
          · ring
          · rw [max_eq_left hle]
            ring)
    have : (primrecSucc (w (D (A.z j))) : ℝ) = 0 := by
      rw [h2]
      split_ifs <;> simp
    exact_mod_cast this
  by_cases hc : A.c j = 0
  · exact ⟨Or.inl (zero 1 one_pos fun _ _ _ _ => Or.inl hc), fun h' => absurd hc h'⟩
  by_cases ha0 : a = 0
  · have e := one 1 one_pos fun σ _ _ _ => ⟨hc, by rw [ha0, norm_zero]; exact norm_nonneg _⟩
    exact ⟨Or.inr e, fun _ _ => e⟩
  refine ⟨?_, fun _ h' => absurd h' ha0⟩
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha0
  rcases lt_trichotomy ‖a‖ ‖ρ‖ with hlt | heq | hgt
  · have differentiableOnEqExp : Real.log ‖a‖ < Real.log ‖ρ‖ := Real.log_lt_log hap hlt
    refine Or.inr (one _ (sub_pos.2 differentiableOnEqExp) fun σ ha _ hl => ⟨hc, ?_⟩)
    have hCardEqLeAddRight : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hap hCardEqLeAddRight).1 (by linarith)).le
  · cases o
    · refine Or.inl (zero 1 one_pos fun σ _ hs _ => Or.inr ?_)
      simp only [Bool.false_eq_true, ite_false] at hs
      rw [heq]
      exact hs.le
    · refine Or.inr (one 1 one_pos fun σ _ hs _ => ⟨hc, ?_⟩)
      simp only [ite_true] at hs
      rw [heq]
      exact hs.le
  · have differentiableOnEqExp : Real.log ‖ρ‖ < Real.log ‖a‖ := Real.log_lt_log hρ hgt
    refine Or.inl (zero _ (sub_pos.2 differentiableOnEqExp) fun σ ha _ hl => Or.inr ?_)
    have hCardEqLeAddRight : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hCardEqLeAddRight hap).1 (by linarith)).le

end dropBound_2

theorem dropBound_2 {a ρ : (PadicAlgCl p)} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o) (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) :
    A.SubmoduleMatrixCondition_3 (j, a) w ∧ A.drop (j, a) w ≤ 1 ∧ (A.c j ≠ 0 → a = 0 → A.drop (j, a) w ≤ 0) ∧
      (o = true → A.drop (j, a) w ≤ 0) := by
  have hz0Impl : A.z j - (algebraMap (PadicAlgCl p) F) a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := dropBound_2.isOpenMemTarget (p := p) h one_pos
    intro he
    have := dropBound_2.subIdentity_258 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero (algebraMap (PadicAlgCl p) F)).2 ha.2.1)) this.symm
  have h1 := dropBound_2.valuationIdentity_5 A j h hw hz0Impl (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [dropBound_2.subIdentity_258 A j ha, dropBound_2.logIdentity_207]; ring)
  have hn1 : primrecSucc (w (A.z j - (algebraMap (PadicAlgCl p) F) a)) = if o then -1 else 1 := by
    cases o
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      exact_mod_cast h1
    · simp only [ite_true] at h1 ⊢
      exact_mod_cast h1
  obtain ⟨h2, h3⟩ := dropBound_2.primrecSuccIdentity_32 A j h hw
  have hd : A.drop (j, a) w = primrecSucc (w (A.z j - (algebraMap (PadicAlgCl p) F) a)) - primrecSucc (w (D (A.z j))) := rfl
  refine ⟨⟨h.1, ?_, fun g g' hle => dropBound_2.mono A j h hw g g' hle⟩, ?_, ?_, ?_⟩
  · show Odd (primrecSucc (w (A.z j - (algebraMap (PadicAlgCl p) F) a)))
    rw [hn1]
    cases o <;> decide
  · rw [hd]
    rcases h2 with e | e <;> rw [e] <;> cases o <;> simp [hn1]
  · intro hc ha
    rw [hd, h3 hc ha]
    simp
  · intro ho
    subst ho
    rw [hd]
    rcases h2 with e | e <;> rw [e] <;> simp [hn1]

theorem maxLtOfLtOfLe_2 {b : Bool} {w : Valuation F Γ} (hw : (A.H j).Germ b w) :
    NumberFieldCloseLogHeightSetupData A j 0 (if b then 1 else A.c j) (!b) w := by
  obtain ⟨hc, hw⟩ := hw
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hw g hg
  have hm0 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm1 : max r (1 / 2) < (1 : ℝ) := max_lt hr1 (by norm_num)
  have hlm : Real.log (max r (1 / 2)) < 0 := Real.log_neg hm0 hm1
  refine ⟨-Real.log (max r (1 / 2)), by linarith, ?_⟩
  intro σ hσ hCardBound_12 hε
  have algebraMapInProof_146 : (0 : ℝ) < ‖σ‖ := norm_pos_iff.mpr hσ.2.1
  cases b with
  | true =>
    simp only [Bool.not_true, ite_true, norm_one, Real.log_one, sub_zero] at hCardBound_12 hε ⊢
    simp only [Bool.false_eq_true, ite_false] at hCardBound_12
    have differentiableOnEqExp : Real.log ‖σ‖ < 0 := Real.log_neg algebraMapInProof_146 hCardBound_12
    rw [abs_of_neg differentiableOnEqExp] at hε ⊢
    have hgt : max r (1 / 2) < ‖σ‖ := (Real.log_lt_log_iff hm0 algebraMapInProof_146).mp (by linarith)
    have h := hr σ hσ (by simpa using lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [ite_true] at h
    rw [h]
    ring
  | false =>
    have hc' : A.c j ≠ 0 := hc rfl
    have hc0 : (0 : ℝ) < ‖A.c j‖ := norm_pos_iff.mpr hc'
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at hCardBound_12 hε ⊢
    have differentiableOnEqExp : Real.log ‖A.c j‖ < Real.log ‖σ‖ := Real.log_lt_log hc0 hCardBound_12
    rw [abs_of_pos (by linarith)] at hε ⊢
    have hq0Impl : (0 : ℝ) < ‖A.c j‖ / ‖σ‖ := div_pos hc0 algebraMapInProof_146
    have algebraMapInProof_162 : Real.log (‖A.c j‖ / ‖σ‖) = Real.log ‖A.c j‖ - Real.log ‖σ‖ :=
      Real.log_div hc0.ne' algebraMapInProof_146.ne'
    have hgt : max r (1 / 2) < ‖A.c j‖ / ‖σ‖ :=
      (Real.log_lt_log_iff hm0 hq0Impl).mp (by rw [algebraMapInProof_162]; linarith)
    have h := hr σ hσ (by
      simp only [Bool.false_eq_true, ite_false, norm_div]
      exact lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [Bool.false_eq_true, ite_false, norm_div] at h
    rw [h, algebraMapInProof_162]
    ring


namespace baseInProof_18
open Polynomial

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_93 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem multiplicativeEqR (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  unfold logLeNatAbs; rw [dite_eq_right (valueNeZero_93 x k)]; rfl

theorem primrecSuccIdentity_3 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  unfold primrecSucc; rw [dite_eq_right (valueNeZero_93 x k)]; rfl

theorem existsOfLexMultiplicative {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative h
  rw [multiplicativeEqR, primrecSuccIdentity_3, neg_neg]

theorem multiplicativeIff_2 {x y : ℝ} {k m : ℤ} : mk x k < mk y m ↔ x < y ∨ x = y ∧ k < m := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := multiplicativeEqR 0 0

theorem mulBoundInProof_5 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative hγ
  obtain ⟨y, m, rfl⟩ := existsOfLexMultiplicative hδ
  show logLeNatAbs (mk (x + y) (k + m)) = _
  rw [multiplicativeEqR, multiplicativeEqR, multiplicativeEqR]

theorem algebraMapEqOne_2 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {t : (PadicAlgCl p)} (ht : t ≠ 0) : u ((algebraMap (PadicAlgCl p) F) t) = 1 := by
  have h0 : u ((algebraMap (PadicAlgCl p) F) t) ≠ 0 := (Valuation.ne_zero_iff u).2 ((octic_map_nonzero (algebraMap (PadicAlgCl p) F)).2 ht)
  rw [multiplicativeIdentity h0, hu.1, hu.2, neg_zero]; rfl

theorem algebraMapEqOne_4 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F} (hx : primrecSucc (u x) = 1) :
    u x ≠ 0 ∧ u x < 1 := by
  have h0 : u x ≠ 0 := by
    intro h; rw [h] at hx; simp [primrecSucc] at hx
  refine ⟨h0, ?_⟩
  rw [multiplicativeIdentity h0, hu.1, hx]
  show mk 0 (-1) < mk 0 0
  rw [multiplicativeIff_2]; right; exact ⟨rfl, by norm_num⟩

theorem subEqOne_16 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {z : F} {a r : (PadicAlgCl p)}
    (ha : primrecSucc (u (z - (algebraMap (PadicAlgCl p) F) a)) = 1) (hr : r ≠ a) : u (z - (algebraMap (PadicAlgCl p) F) r) = 1 := by
  have h1 := (algebraMapEqOne_4 hu ha).2
  have h2 : u ((algebraMap (PadicAlgCl p) F) (a - r)) = 1 := algebraMapEqOne_2 hu (sub_ne_zero.2 (Ne.symm hr))
  have e : z - (algebraMap (PadicAlgCl p) F) r = (z - (algebraMap (PadicAlgCl p) F) a) + (algebraMap (PadicAlgCl p) F) (a - r) := by rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right u (by rw [h2]; exact h1), h2]

theorem prodEqCount {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {z : F} {a : (PadicAlgCl p)}
    (ha : primrecSucc (u (z - (algebraMap (PadicAlgCl p) F) a)) = 1) (s : Multiset (PadicAlgCl p)) :
    u ((s.map fun r => z - (algebraMap (PadicAlgCl p) F) r).prod) = u (z - (algebraMap (PadicAlgCl p) F) a) ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, Multiset.count_cons]
    by_cases h : r = a
    · subst h; simp [pow_succ, mul_comm]
    · rw [subEqOne_16 hu ha h, ite_eq_right (Ne.symm h), one_mul, add_zero]

theorem aevalEqLeadingCoeff_2 (z : F) (P : (PadicAlgCl p)[X]) :
    aeval z P = (algebraMap (PadicAlgCl p) F) P.leadingCoeff * (P.roots.map fun r => z - (algebraMap (PadicAlgCl p) F) r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem rootsBound {D' : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D' z c) {g : F} {P Q : (PadicAlgCl p)[X]}
    {a t : (PadicAlgCl p)} (ha : subalgebraInProof c a) (ht : ‖t‖ < 1)
    (hu : H.u a (g * aeval z Q / aeval z P - 1 - (algebraMap (PadicAlgCl p) F) t) < 1) :
    aeval z P ≠ 0 ∧ aeval z Q ≠ 0 ∧ (H.u a g ≤ 1 → Q.roots.count a ≤ P.roots.count a) := by
  obtain ⟨hplImpl, subgroupZMod_3⟩ := H.place a ha
  have h1t : 1 + t ≠ 0 := by
    intro h0
    have : t = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht; exact lt_irrefl _ ht
  have hc1 := algebraMapEqOne_2 hplImpl h1t
  have he : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← hc1]; apply Valuation.map_eq_of_sub_lt
    rw [hc1, map_add, map_one, ← sub_sub]; exact hu
  have hNeInProof : g * aeval z Q / aeval z P ≠ 0 := by
    intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
  have hP : aeval z P ≠ 0 := by intro h0; apply hNeInProof; rw [h0, div_zero]
  have hQ : aeval z Q ≠ 0 := by intro h0; apply hNeInProof; rw [h0, mul_zero, zero_div]
  refine ⟨hP, hQ, fun hg => ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have hAevalGtElim : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨h0, hlt⟩ := algebraMapEqOne_4 hplImpl subgroupZMod_3
  have ePImpl : H.u a (aeval z P) = H.u a (z - (algebraMap (PadicAlgCl p) F) a) ^ P.roots.count a := by
    rw [aevalEqLeadingCoeff_2, map_mul, algebraMapEqOne_2 hplImpl (leadingCoeff_ne_zero.2 hP0), one_mul,
      prodEqCount hplImpl subgroupZMod_3]
  have eQImpl : H.u a (aeval z Q) = H.u a (z - (algebraMap (PadicAlgCl p) F) a) ^ Q.roots.count a := by
    rw [aevalEqLeadingCoeff_2, map_mul, algebraMapEqOne_2 hplImpl (leadingCoeff_ne_zero.2 hAevalGtElim), one_mul,
      prodEqCount hplImpl subgroupZMod_3]
  have key : H.u a g * H.u a (z - (algebraMap (PadicAlgCl p) F) a) ^ Q.roots.count a =
      H.u a (z - (algebraMap (PadicAlgCl p) F) a) ^ P.roots.count a := by
    rw [← ePImpl, ← eQImpl, ← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have : H.u a (z - (algebraMap (PadicAlgCl p) F) a) ^ P.roots.count a ≤ H.u a (z - (algebraMap (PadicAlgCl p) F) a) ^ Q.roots.count a := by
    rw [← key]; exact mul_le_of_le_one_left zero_le hg
  exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt).1 this

theorem normZeroAbsurdLt {D' : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D' z c) (a σ : (PadicAlgCl p)) {x y : (PadicAlgCl p)}
    (h : ‖x‖ < ‖y‖) : H.v a σ ((algebraMap (PadicAlgCl p) F) x) < H.v a σ ((algebraMap (PadicAlgCl p) F) y) := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg x))
  have hy' : H.v a σ ((algebraMap (PadicAlgCl p) F) y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 hy)
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]; exact zero_lt_iff.2 hy'
  have hx' : H.v a σ ((algebraMap (PadicAlgCl p) F) x) ≠ 0 := (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 hx)
  rw [multiplicativeIdentity hx', multiplicativeIdentity hy', H.norm, H.norm, H.real, H.real, multiplicativeIff_2]
  left; exact Real.log_lt_log (norm_pos_iff.2 hx) h

theorem subIdentity_306 {D' : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D' z c) {a σ : (PadicAlgCl p)}
    (h : IntegralIdentityLogCondition c a σ) : H.v a σ (z - (algebraMap (PadicAlgCl p) F) a) = H.v a σ ((algebraMap (PadicAlgCl p) F) σ) := by
  have hσ : (algebraMap (PadicAlgCl p) F) σ ≠ 0 := (octic_map_nonzero _).2 h.2.1
  have e : aeval ((z - (algebraMap (PadicAlgCl p) F) a) / (algebraMap (PadicAlgCl p) F) σ) (C σ * X) = z - (algebraMap (PadicAlgCl p) F) a := by
    rw [map_mul, aeval_C, aeval_X]; field_simp
  rw [← e, H.algebraicIndependentIdentity a σ h, support_C_mul_X h.2.1, Finset.sup_singleton]
  simp

theorem subNeLog {D' : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D' z c) {b σ : (PadicAlgCl p)}
    (h : IntegralIdentityLogCondition c b σ) (r : (PadicAlgCl p)) (hr : ‖r - b‖ < ‖σ‖ ∨ ‖σ‖ < ‖r - b‖) :
    H.v b σ (z - (algebraMap (PadicAlgCl p) F) r) ≠ 0 ∧
      logLeNatAbs (H.v b σ (z - (algebraMap (PadicAlgCl p) F) r)) = if ‖r - b‖ < ‖σ‖ then Real.log ‖σ‖ else Real.log ‖r - b‖ := by
  have e : z - (algebraMap (PadicAlgCl p) F) r = (z - (algebraMap (PadicAlgCl p) F) b) + (algebraMap (PadicAlgCl p) F) (b - r) := by rw [map_sub]; ring
  rcases hr with hr | hr
  · have hlt : H.v b σ ((algebraMap (PadicAlgCl p) F) (b - r)) < H.v b σ (z - (algebraMap (PadicAlgCl p) F) b) := by
      rw [subIdentity_306 H h]; apply normZeroAbsurdLt; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, subIdentity_306 H h, ite_eq_left hr, H.norm]
    exact ⟨(Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 h.2.1), rfl⟩
  · have hlt : H.v b σ (z - (algebraMap (PadicAlgCl p) F) b) < H.v b σ ((algebraMap (PadicAlgCl p) F) (b - r)) := by
      rw [subIdentity_306 H h]; apply normZeroAbsurdLt; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_right _ hlt, ite_eq_right (not_lt.2 hr.le), H.norm,
      norm_sub_rev]
    have hn : ‖r - b‖ ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hr).ne'
    refine ⟨(Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 ?_), rfl⟩
    rw [← norm_ne_zero_iff, norm_sub_rev]; exact hn

theorem prodDistinct_2 {D' : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D' z c) {b σ ρ : (PadicAlgCl p)}
    (h : IntegralIdentityLogCondition c b σ) (hNormBound_2 : ‖σ‖ < ‖ρ‖) (s : Multiset (PadicAlgCl p))
    (hs : ∀ r ∈ s, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    H.v b σ ((s.map fun r => z - (algebraMap (PadicAlgCl p) F) r).prod) ≠ 0 ∧
      logLeNatAbs (H.v b σ ((s.map fun r => z - (algebraMap (PadicAlgCl p) F) r).prod)) =
        (s.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
          ((s.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [valueEqZero_15]
  | cons r s ih =>
    have ih := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
    have hr := hs r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    by_cases hinImpl : ‖r - b‖ < ‖ρ‖
    · obtain ⟨h1, h2⟩ := subNeLog H h r (Or.inl (hr hinImpl))
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [mulBoundInProof_5 h1 ih.1, h2, ih.2, ite_eq_left (hr hinImpl), Multiset.map_cons, Multiset.sum_cons,
        ite_eq_left hinImpl, Multiset.filter_cons_of_pos (p := fun r => ‖r - b‖ < ‖ρ‖) _ hinImpl,
        Multiset.card_cons]
      push_cast; ring
    · have hout : ‖σ‖ < ‖r - b‖ := lt_of_lt_of_le hNormBound_2 (not_lt.1 hinImpl)
      obtain ⟨h1, h2⟩ := subNeLog H h r (Or.inr hout)
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [mulBoundInProof_5 h1 ih.1, h2, ih.2, ite_eq_right (not_lt.2 hout.le), Multiset.map_cons,
        Multiset.sum_cons, ite_eq_right hinImpl,
        Multiset.filter_cons_of_neg (p := fun r => ‖r - b‖ < ‖ρ‖) _ hinImpl]
      ring

theorem logIdentity_149 {D' : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D' z c) {g : F} {P Q : (PadicAlgCl p)[X]}
    {b σ ρ : (PadicAlgCl p)} (h : IntegralIdentityLogCondition c b σ) (hNormBound_2 : ‖σ‖ < ‖ρ‖) (g0Impl : g ≠ 0) (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0) (hvImpl : H.v b σ (g * aeval z Q / aeval z P - 1) < 1)
    (hs : ∀ r ∈ P.roots + Q.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    logLeNatAbs (H.v b σ g) = Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
  have he : H.v b σ (g * aeval z Q / aeval z P) = 1 := by
    rw [← map_one (H.v b σ)]; apply Valuation.map_eq_of_sub_lt; rw [map_one]; exact hvImpl
  have key : H.v b σ g * H.v b σ (aeval z Q) = H.v b σ (aeval z P) := by
    rw [← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have size : ∀ R : (PadicAlgCl p)[X], aeval z R ≠ 0 → (∀ r ∈ R.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) →
      logLeNatAbs (H.v b σ (aeval z R)) = Real.log ‖R.leadingCoeff‖ +
        (R.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
        ((R.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
    intro R hR hs'
    have hR0Impl : R ≠ 0 := by rintro rfl; exact hR (map_zero _)
    obtain ⟨h1, h2⟩ := prodDistinct_2 H h hNormBound_2 R.roots hs'
    have hl : H.v b σ ((algebraMap (PadicAlgCl p) F) R.leadingCoeff) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 (leadingCoeff_ne_zero.2 hR0Impl))
    rw [aevalEqLeadingCoeff_2, map_mul, mulBoundInProof_5 hl h1, H.norm, h2]; ring
  have hg0 : H.v b σ g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  have comapAlgebraMap_11 : H.v b σ (aeval z Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have e := congrArg logLeNatAbs key
  rw [mulBoundInProof_5 hg0 comapAlgebraMap_11, size P hP (fun r hr => hs r (Multiset.mem_add.2 (Or.inl hr))),
    size Q hQ (fun r hr => hs r (Multiset.mem_add.2 (Or.inr hr)))] at e
  linear_combination e

theorem bound (s : Multiset (PadicAlgCl p)) (b : (PadicAlgCl p)) {X : ℝ} (hX : 0 < X) :
    ∃ R : ℝ, 0 ≤ R ∧ R < X ∧ ∀ r ∈ s, ‖r - b‖ < X → ‖r - b‖ ≤ R := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hX, by simp⟩
  | cons r s ih =>
    obtain ⟨R, h0, h1, h2⟩ := ih
    by_cases hr : ‖r - b‖ < X
    · refine ⟨max R ‖r - b‖, le_max_of_le_left h0, max_lt h1 hr, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact le_max_right _ _
      · exact le_max_of_le_left (h2 r' hr' hx)
    · refine ⟨R, h0, h1, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact absurd hx hr
      · exact h2 r' hr' hx

theorem aevalIdentity_16 {ρ : (PadicAlgCl p)} {R : ℝ} (h0 : 0 ≤ R) (h : R < ‖ρ‖) : ∃ σ : (PadicAlgCl p), R < ‖σ‖ ∧ ‖σ‖ < ‖ρ‖ := by
  have hρ : 0 < ‖ρ‖ := lt_of_le_of_lt h0 h
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  have ht : R / ‖ρ‖ < 1 := (div_lt_one hρ).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 ht
  have hn0Impl : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0Impl
    · rw [pow_zero] at hn; linarith
    · exact hn0Impl
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x hn0Impl
  have hna : ‖a‖ ^ n = ‖x‖ := by rw [← norm_pow, ha]
  have ha1Impl : ‖a‖ < 1 := by
    by_contra hc; replace hc := not_lt.1 hc
    have := one_le_pow₀ (n := n) hc
    linarith
  have ha2Impl : R / ‖ρ‖ < ‖a‖ := by
    by_contra hc; replace hc := not_lt.1 hc
    have := pow_le_pow_left₀ (norm_nonneg a) hc n
    linarith
  refine ⟨ρ * a, ?_, ?_⟩
  · rw [norm_mul, mul_comm]; exact (div_lt_iff₀ hρ).1 ha2Impl
  · rw [norm_mul]
    calc ‖ρ‖ * ‖a‖ < ‖ρ‖ * 1 := by gcongr
      _ = ‖ρ‖ := mul_one _

end baseInProof_18


theorem baseInProof_18 {b ρ : (PadicAlgCl p)} {w : Valuation F Γ} (base : Set F) (h : SubmoduleMvPolynomialCondition (A.c j) b ρ false) (hw : NumberFieldCloseLogHeightSetupData A j b ρ false w)
    (hz : ∀ a, ‖a - b‖ < ‖ρ‖ → subalgebraInProof (A.c j) a ∧ ∀ g ∈ base, primrecSucc ((A.H j).u a g) = 0) : A.HyperbolicNumberFieldCondition base (j, b) w := by
  have kInProof : ρ ≠ 0 := h.2.1
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.2 kInProof
  have h3 : ‖ρ‖ ≤ 1 ∧ ‖A.c j‖ < max ‖b‖ ‖ρ‖ := by simpa using h.2.2
  refine ⟨{a | ‖a - b‖ < ‖ρ‖}, fun a ha => hz a ha, fun g hg => ?_⟩
  by_cases g0Impl : g = 0
  · rw [g0Impl, map_zero]; simp [primrecSucc]
  obtain ⟨P, Q, hvImpl, hu⟩ := (A.H j).split g g0Impl
  have hbbImpl : ‖b - b‖ < ‖ρ‖ := by rw [sub_self, norm_zero]; exact hDominantModulusEqLtOfLeOfNe
  obtain ⟨t, ht, htu⟩ := hu b (hz b hbbImpl).1
  obtain ⟨hP, hQ, -⟩ := baseInProof_18.rootsBound (A.H j).tosubmoduleInProof_22 (hz b hbbImpl).1 ht htu
  have hle : (Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖) ≤
      (P.roots.filter fun r => ‖r - b‖ < ‖ρ‖) := by
    rw [Multiset.le_iff_count]; intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · obtain ⟨t', ht', hUpdateIdentity⟩ := hu a (hz a ha).1
      exact (baseInProof_18.rootsBound (A.H j).tosubmoduleInProof_22 (hz a ha).1 ht' hUpdateIdentity).2.2 (hg a ha)
    · exact le_rfl
  obtain ⟨ε, hε, hCardBound_12⟩ := hw g g0Impl
  obtain ⟨R, hR0Impl, hMulEqLeTrans_3, hR⟩ := baseInProof_18.bound (P.roots + Q.roots) b hDominantModulusEqLtOfLeOfNe
  set R2Impl := max R (max (‖ρ‖ * Real.exp (-ε)) (if ‖A.c j‖ < ‖ρ‖ then ‖A.c j‖ else 0)) with maxExp_7
  have hNormEqBy_58 : R2Impl < ‖ρ‖ := by
    refine max_lt hMulEqLeTrans_3 (max_lt ?_ ?_)
    · exact mul_lt_of_lt_one_right hDominantModulusEqLtOfLeOfNe (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε))
    · split_ifs with hc
      · exact hc
      · exact hDominantModulusEqLtOfLeOfNe
  have hR2Impl : 0 ≤ R2Impl := le_max_of_le_left hR0Impl
  have key : ∀ σ : (PadicAlgCl p), R2Impl < ‖σ‖ → ‖σ‖ < ‖ρ‖ →
      logLeNatAbs (w g) - primrecSucc (w g) * (Real.log ‖ρ‖ - Real.log ‖σ‖) =
      Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
    intro σ hσ hNormBound_2
    have hSpaceMvPolynomial : 0 < ‖σ‖ := lt_of_le_of_lt hR2Impl hσ
    have algebraMapInProof_146 : σ ≠ 0 := norm_pos_iff.1 hSpaceMvPolynomial
    have hadm : IntegralIdentityLogCondition (A.c j) b σ := by
      refine ⟨h.1, algebraMapInProof_146, lt_of_lt_of_le hNormBound_2 h3.1, ?_⟩
      by_cases hc : ‖A.c j‖ < ‖ρ‖
      · have : ‖A.c j‖ ≤ R2Impl := le_max_of_le_right (le_max_of_le_right (by rw [ite_eq_left hc]))
        exact lt_max_of_lt_right (lt_of_le_of_lt this hσ)
      · rcases lt_max_iff.1 h3.2 with h4 | h4
        · exact lt_max_of_lt_left h4
        · exact absurd h4 hc
    have differentiableOnEqExp : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log hSpaceMvPolynomial hNormBound_2
    have hLogIdentity_3 : Real.log ‖ρ‖ - ε < Real.log ‖σ‖ := by
      have h5 : ‖ρ‖ * Real.exp (-ε) < ‖σ‖ :=
        lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hσ
      have h6Impl := Real.log_lt_log (by positivity) h5
      rw [Real.log_mul hDominantModulusEqLtOfLeOfNe.ne' (Real.exp_pos _).ne', Real.log_exp] at h6Impl
      linarith
    have hs := hCardBound_12 σ hadm (by simpa using hNormBound_2)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    rw [abs_of_neg (by linarith)] at hs
    have heightLeFinrank := baseInProof_18.logIdentity_149 (A.H j).tosubmoduleInProof_22 hadm hNormBound_2 g0Impl hP hQ (hvImpl b σ hadm)
      (fun r hr hinImpl => lt_of_le_of_lt (le_trans (hR r hr hinImpl) (le_max_left _ _)) hσ)
    linear_combination heightLeFinrank - hs
  obtain ⟨σ2, h2aImpl, h2b⟩ := baseInProof_18.aevalIdentity_16 hR2Impl hNormEqBy_58
  obtain ⟨σ1, h1a, h1b⟩ := baseInProof_18.aevalIdentity_16 hR2Impl h2aImpl
  have e1 := key σ1 h1a (h1b.trans h2b)
  have e2 := key σ2 h2aImpl h2b
  have hl : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log (lt_of_le_of_lt hR2Impl h1a) h1b
  have hmul : ((primrecSucc (w g) : ℝ) - (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
      ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ))) *
      (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 hmul with h7 | h7
  · have h8Impl : ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) ≤
        ((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) := by
      exact_mod_cast Multiset.card_le_card hle
    have h9Impl : (0 : ℝ) ≤ primrecSucc (w g) := by linarith
    exact_mod_cast h9Impl
  · linarith


namespace subalgebraDistinct_4

theorem valuationIffAsIdeal_3 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [← toLex_ofLex (Multiplicative.toAdd x), ← toLex_zero, Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨by simpa using hl, by simp; omega⟩

theorem valuationEqOne_11 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_one, ofLex_zero]
  exact Prod.ext hl (by simp; omega)


theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  unfold primrecSucc
  split <;> rfl

theorem algebraMapEqOne_2 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {s : (PadicAlgCl p)} (hs : s ≠ 0) : u ((algebraMap (PadicAlgCl p) F) s) = 1 :=
  valuationEqOne_11 ((Valuation.ne_zero_iff u).mpr
    ((map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hs)) (hu.1 _) (hu.2 s)

theorem aevalIdentity_173 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F} (hx : u x ≤ 1) (R : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval x R) ≤ 1 := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add u _ _).trans (max_le hP hQ)
  | monomial n s =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    by_cases hs : s = 0
    · simp [hs]
    · rw [algebraMapEqOne_2 hu hs, one_mul]; exact pow_le_one' hx n

theorem polynomialEqOne_7 {u : Valuation F Γ} (hu : PlaceImpl (PadicAlgCl p) u) {x : F} {a : (PadicAlgCl p)}
    (hx : 0 < primrecSucc (u (x - (algebraMap (PadicAlgCl p) F) a))) (P : Polynomial (PadicAlgCl p)) (hP : P.eval a ≠ 0) : u (Polynomial.aeval x P) = 1 := by
  have hlt : u (x - (algebraMap (PadicAlgCl p) F) a) < 1 := by
    refine valuationIffAsIdeal_3 ?_ (hu.1 _) hx
    intro h; rw [h] at hx; simp [primrecSucc] at hx
  have hca : u ((algebraMap (PadicAlgCl p) F) a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [algebraMapEqOne_2 hu ha]
  have hx1 : u x ≤ 1 := by
    have e : x = (x - (algebraMap (PadicAlgCl p) F) a) + (algebraMap (PadicAlgCl p) F) a := by ring
    rw [e]; exact (Valuation.map_add u _ _).trans (max_le hlt.le hca)
  have e := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at e
  rw [← e, map_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have finsuppSingle_53 : u ((x - (algebraMap (PadicAlgCl p) F) a) * Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) < u ((algebraMap (PadicAlgCl p) F) (P.eval a)) := by
    rw [algebraMapEqOne_2 hu hP, map_mul]
    calc u (x - (algebraMap (PadicAlgCl p) F) a) * u (Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) ≤ u (x - (algebraMap (PadicAlgCl p) F) a) * 1 :=
          by gcongr; exact aevalIdentity_173 hu hx1 _
      _ = u (x - (algebraMap (PadicAlgCl p) F) a) := mul_one _
      _ < 1 := hlt
  rw [u.map_add_eq_of_lt_left finsuppSingle_53, algebraMapEqOne_2 hu hP]

theorem subalgebraDistinct_6 {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D z c) (g : F) :
    {a | subalgebraInProof c a ∧ primrecSucc (H.u a g) ≠ 0}.Finite := by
  by_cases hg : g = 0
  · convert Set.finite_empty
    simp [hg, primrecSucc]
  obtain ⟨P, Q, -, hPQ⟩ := H.split g hg
  apply (P * Q).roots.toFinset.finite_toSet.subset
  rintro a ⟨ha, subgroupZMod_3⟩
  obtain ⟨t, ht, hut⟩ := hPQ a ha
  have hp := H.place a ha
  have ht1Impl : (1 + t : (PadicAlgCl p)) ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hq : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - (algebraMap (PadicAlgCl p) F) t) + (algebraMap (PadicAlgCl p) F) (1 + t) := by
      rw [map_add, map_one]; ring
    rw [e, (H.u a).map_add_eq_of_lt_right (by rwa [algebraMapEqOne_2 hp.1 ht1Impl]), algebraMapEqOne_2 hp.1 ht1Impl]
  have hP : Polynomial.aeval z P ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hq; exact zero_ne_one hq
  have hQ : Polynomial.aeval z Q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div, map_zero] at hq; exact zero_ne_one hq
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hAevalGtElim : Q ≠ 0 := by rintro rfl; simp at hQ
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hP0 hAevalGtElim),
    Polynomial.IsRoot.def, Polynomial.eval_mul]
  by_contra hNeInProof
  have hx : 0 < primrecSucc (H.u a (z - (algebraMap (PadicAlgCl p) F) a)) := by rw [hp.2]; norm_num
  have h1 := polynomialEqOne_7 hp.1 hx P (left_ne_zero_of_mul hNeInProof)
  have h2 := polynomialEqOne_7 hp.1 hx Q (right_ne_zero_of_mul hNeInProof)
  rw [map_div₀, map_mul, h1, h2, mul_one, div_one] at hq
  exact subgroupZMod_3 (by rw [hq]; exact normRightCongrRight)

end subalgebraDistinct_4

theorem subalgebraDistinct_4 (base : Set F) (hb : base.Finite) :
    {a | subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}.Finite := by
  refine (hb.biUnion fun g _ => subalgebraDistinct_4.subalgebraDistinct_6 (A.H j).tosubmoduleInProof_22 g).subset ?_
  rintro a ⟨ha, g, hg, subgroupZMod_3⟩
  exact Set.mem_biUnion hg ⟨ha, subgroupZMod_3⟩

theorem gNeNorm (c : (PadicAlgCl p)) (hc : ‖c‖ < 1) : ∃ g : (PadicAlgCl p), g ≠ 0 ∧ ‖c‖ < ‖g‖ ∧ ‖g‖ < 1 := by
  have hp : ‖(p : (PadicAlgCl p))‖ = 1 / (p : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn : 0 < ‖(p : (PadicAlgCl p))‖ := by rw [hp]; positivity
  have hplImpl : ‖(p : (PadicAlgCl p))‖ < 1 := by rw [hp, div_lt_one (by linarith)]; exact hp1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖c‖ ^ n < ‖(p : (PadicAlgCl p))‖ := exists_pow_lt_of_lt_one hpn hc
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (p : (PadicAlgCl p)) (Nat.pos_of_ne_zero hn0Impl)
  have hgn : ‖g‖ ^ n = ‖(p : (PadicAlgCl p))‖ := by rw [← norm_pow, hg]
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro rfl
    rw [norm_zero, zero_pow hn0Impl] at hgn
    linarith
  · by_contra h
    have := pow_le_pow_left₀ (norm_nonneg g) (not_lt.1 h) n
    linarith
  · by_contra h
    have := one_le_pow₀ (n := n) (not_lt.1 h)
    linarith

theorem normIdentity_44 (c : (PadicAlgCl p)) (hc : ‖c‖ < 1) (R : Set (PadicAlgCl p)) (hR : R.Finite) : ∃ G : Finset (PadicAlgCl p), (∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1) ∧
    (∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g') ∧ (∃ g ∈ G, ‖c‖ < ‖g‖) ∧
    ∀ r ∈ R, r ≠ 0 → ‖r‖ < 1 → ∃ g ∈ G, ‖g‖ = ‖r‖ := by
  obtain ⟨g0Impl, hg0, hcg, hg1⟩ := gNeNorm c hc
  let R' : Set (PadicAlgCl p) := {r | r ∈ R ∧ r ≠ 0 ∧ ‖r‖ < 1}
  have hR' : R'.Finite := hR.subset (fun r hr => hr.1)
  let N : Set ℝ := insert ‖g0Impl‖ ((fun r => ‖r‖) '' R')
  have hN : N.Finite := (hR'.image _).insert _
  let f : ℝ → (PadicAlgCl p) := fun t => if t = ‖g0Impl‖ then g0Impl else
    if h : ∃ r ∈ R', ‖r‖ = t then h.choose else 0
  have hf : ∀ t ∈ N, ‖f t‖ = t ∧ f t ≠ 0 ∧ ‖f t‖ < 1 := by
    intro t ht
    rcases ht with rfl | ⟨r, hr, rfl⟩
    · have e : f ‖g0Impl‖ = g0Impl := ite_eq_left rfl
      rw [e]
      exact ⟨rfl, hg0, hg1⟩
    · have hex : ∃ r' ∈ R', ‖r'‖ = ‖r‖ := ⟨r, hr, rfl⟩
      by_cases h : ‖r‖ = ‖g0Impl‖
      · have e : f ‖r‖ = g0Impl := ite_eq_left h
        rw [e]
        exact ⟨h.symm, hg0, hg1⟩
      · have e : f ‖r‖ = hex.choose := by simp only [f, ite_eq_right h, dite_eq_left hex]
        obtain ⟨hm, hn⟩ := hex.choose_spec
        rw [e]
        exact ⟨hn, hm.2.1, hm.2.2⟩
  refine ⟨hN.toFinset.image f, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    have ht' := hN.mem_toFinset.1 ht
    exact ⟨(hf t ht').2.1, (hf t ht').2.2⟩
  · intro g hg g' hg' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hg'
    rw [(hf t (hN.mem_toFinset.1 ht)).1, (hf t' (hN.mem_toFinset.1 ht')).1] at he
    rw [he]
  · have ht : ‖g0Impl‖ ∈ N := Set.mem_insert _ _
    refine ⟨f ‖g0Impl‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), ?_⟩
    rw [(hf _ ht).1]
    exact hcg
  · intro r hr hr0 hr1
    have ht : ‖r‖ ∈ N := Set.mem_insert_of_mem _ ⟨r, ⟨hr, hr0, hr1⟩, rfl⟩
    exact ⟨f ‖r‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), (hf _ ht).1⟩
end Cut

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end

/- Source module DirectionalValuations.ToAddOfLex -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section NumberFieldFinitePlaceCondition_24
variable {p : ℕ} [Fact p.Prime]
theorem triImpl (x y z : (PadicAlgCl p)) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem normLeMax_3 (x y : (PadicAlgCl p)) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using triImpl x y 0

def selImpl (S : Set (PadicAlgCl p)) : (PadicAlgCl p) := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def rangeLeStar (b r : (PadicAlgCl p)) : Set (PadicAlgCl p) := {x | ‖x - b‖ < ‖r‖}
def cbImpl (b r : (PadicAlgCl p)) : Set (PadicAlgCl p) := {x | ‖x - b‖ ≤ ‖r‖}
def comapEqValuation (Z : Set (PadicAlgCl p)) (r b : (PadicAlgCl p)) : (PadicAlgCl p) := if (Z ∩ rangeLeStar b r).Nonempty then selImpl (Z ∩ rangeLeStar b r) else selImpl (rangeLeStar b r)

theorem selMemS {S : Set (PadicAlgCl p)} (h : S.Nonempty) : selImpl S ∈ S := by
  unfold selImpl
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem selEqZero {S : Set (PadicAlgCl p)} (h : 0 ∈ S) : selImpl S = 0 := ite_eq_left h

theorem triTransLtEq {b b' r : (PadicAlgCl p)} (h : ‖b - b'‖ < ‖r‖) : rangeLeStar b r = rangeLeStar b' r := by
  ext x
  exact ⟨fun hx => (triImpl x b b').trans_lt (max_lt hx h),
    fun hx => (triImpl x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem triMaxLeEq {b b' r : (PadicAlgCl p)} (h : ‖b - b'‖ ≤ ‖r‖) : cbImpl b r = cbImpl b' r := by
  ext x
  exact ⟨fun hx => (triImpl x b b').trans (max_le hx h),
    fun hx => (triImpl x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem bMembership_7 {b r : (PadicAlgCl p)} (h : r ≠ 0) : b ∈ rangeLeStar b r := by simp [rangeLeStar, h]

theorem bMembership_9 (b r : (PadicAlgCl p)) : b ∈ cbImpl b r := by simp [cbImpl]

theorem reduceDIteMem (Z : Set (PadicAlgCl p)) {r : (PadicAlgCl p)} (h : r ≠ 0) (b : (PadicAlgCl p)) : comapEqValuation Z r b ∈ rangeLeStar b r := by
  unfold comapEqValuation
  split_ifs with h0
  · exact (selMemS h0).2
  · exact selMemS ⟨b, bMembership_7 h⟩

theorem valuationLtOne_8 {c a : (PadicAlgCl p)} (h : subalgebraInProof c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : (PadicAlgCl p)} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((normLeMax_3 a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem subalgebraInProof_157 {c a r b x : (PadicAlgCl p)} (h : IntegralIdentityLogCondition c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ rangeLeStar b r) (hx : x ∈ rangeLeStar b r) :
    subalgebraInProof c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (triImpl x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← triTransLtEq hx]
    simpa [rangeLeStar] using hlt
  refine ⟨(normLeMax_3 x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (valuationLtOne_8 h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure TendstoFinsetSumCondition (c : (PadicAlgCl p)) where
  Z : Set (PadicAlgCl p)
  G : Finset (PadicAlgCl p)
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, subalgebraInProof c z ∨ z = 0
  idealMembership : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  factorialBound : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : TendstoFinsetSumCondition c)
def TendstoFinsetSumCondition.V : Type := {q : (PadicAlgCl p) × (PadicAlgCl p) // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ IntegralIdentityLogCondition c q.1 q.2 ∧ selImpl (Q.Z ∩ cbImpl q.1 q.2) = q.1}
def TendstoFinsetSumCondition.IdealSpanCardCondition (r r' : (PadicAlgCl p)) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem TendstoFinsetSumCondition.adjoinIntegralClosure : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : (PadicAlgCl p) × (PadicAlgCl p) | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ IntegralIdentityLogCondition c q.1 q.2 ∧ selImpl (Q.Z ∩ cbImpl q.1 q.2) = q.1}.Finite).to_subtype

theorem TendstoFinsetSumCondition.normIdentity_37 {z r : (PadicAlgCl p)} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := selMemS (S := Q.Z ∩ cbImpl z r) ⟨z, hz, bMembership_9 z r⟩
  have hn : ‖z - selImpl (Q.Z ∩ cbImpl z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(selImpl (Q.Z ∩ cbImpl z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.idealMembership r hr).1, (Q.idealMembership r hr).2, move h hn⟩,
    by rw [← triMaxLeEq hn]⟩, rfl, hn⟩

theorem TendstoFinsetSumCondition.mvPolynomialEqZero_3 (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (selEqZero ⟨Q.zero, by simpa [cbImpl] using h⟩)

theorem TendstoFinsetSumCondition.idealInclusion {a r r' : (PadicAlgCl p)} (ha : a ∈ Q.Z) (h : Q.IdealSpanCardCondition r r') : Q.Z ∩ rangeLeStar a r' = Q.Z ∩ cbImpl a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem TendstoFinsetSumCondition.unfoldIdealInclusionEq (x : Q.V) {r' : (PadicAlgCl p)} (h : Q.IdealSpanCardCondition x.1.2 r') : comapEqValuation Q.Z r' x.1.1 = x.1.1 := by
  unfold comapEqValuation
  rw [Q.idealInclusion x.2.1 h, ite_eq_left ⟨_, x.2.1, bMembership_9 _ _⟩, x.2.2.2.2]

theorem TendstoFinsetSumCondition.normLtSubalgebra (x : Q.V) (b : (PadicAlgCl p)) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖comapEqValuation Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (subalgebraInProof c (comapEqValuation Q.Z x.1.2 b) ∨ comapEqValuation Q.Z x.1.2 b = 0) := by
  have hm := reduceDIteMem Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ rangeLeStar b x.1.2).Nonempty
  · rw [comapEqValuation, ite_eq_left h0]; exact Q.ok _ (selMemS h0).1
  · exact Or.inl (subalgebraInProof_157 x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem TendstoFinsetSumCondition.aevalEqZero_3 (t : (PadicAlgCl p)) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.IdealSpanCardCondition t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem TendstoFinsetSumCondition.finitePlaceEqFinrank (t : (PadicAlgCl p)) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.IdealSpanCardCondition g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem TendstoFinsetSumCondition.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.IdealSpanCardCondition x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨g0Impl, h0, hc⟩ := Q.factorialBound
  obtain ⟨g, hg, hn⟩ := Q.finitePlaceEqFinrank 1 ⟨g0Impl, h0, by simpa using (Q.idealMembership g0Impl h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.idealMembership g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra hNeInProof
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero hNeInProof
    exact hNeInProof (Q.mvPolynomialEqZero_3 y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.normIdentity_37 Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle g0Impl h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem TendstoFinsetSumCondition.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.IdealSpanCardCondition c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.IdealSpanCardCondition c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.aevalEqZero_3 c Q.factorialBound
  obtain ⟨x, e, hx⟩ := Q.normIdentity_37 Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.mvPolynomialEqZero_3 x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y y0Impl hy => Subtype.ext (Prod.ext (y0Impl.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end NumberFieldFinitePlaceCondition_24

theorem primrecSuccBound_3 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, logLeNatAbs (u g) = 0) (g h : F)
    (h0 : 0 < primrecSucc (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (primrecSucc (u g) ≠ 0 ∨ primrecSucc (u h) ≠ 0) := by
  have hNeInProof : u (g / h) ≠ 0 := fun e => by simp [e, primrecSucc] at h0
  have hg : u g ≠ 0 := fun e => hNeInProof (by simp [e])
  have hh : u h ≠ 0 := fun e => hNeInProof (by simp [e])
  have l1 := hu g
  have l2Impl := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at l2Impl h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 l2Impl h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, l2Impl] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end

/- Source module DirectionalValuations.PadicAlgClLogLtLog -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

theorem xEqMultiplicative (x : Γ) (hx : x ≠ 0) :
    x = ((Multiplicative.ofAdd (toLex (logLeNatAbs x, -primrecSucc x)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  unfold logLeNatAbs primrecSucc
  rw [dite_eq_right hx, dite_eq_right hx, neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero hx]
  rfl

theorem multiplicativeEqR_3 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero]
  rfl

theorem primrecSuccIdentity_64 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero]
  rfl

theorem mulEqPrimrecSucc {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [xEqMultiplicative x hx, xEqMultiplicative y hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR_3, primrecSuccIdentity_64]
  exact ⟨trivial, by ring⟩

theorem primrecSuccIff_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  rw [xEqMultiplicative x hx, xEqMultiplicative y hy, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  simp only [multiplicativeEqR_3, primrecSuccIdentity_64, neg_le_neg_iff]

theorem primrecSuccIdentity_8 : logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  have h : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, multiplicativeEqR_3, primrecSuccIdentity_64]
  simp

theorem primrecSuccIdentity_9 : logLeNatAbs 0 = 0 ∧ primrecSucc 0 = 0 := by
  unfold logLeNatAbs primrecSucc
  simp

theorem primrecSuccIff_3 {x : Γ} (hx : x ≠ 0) (h0 : logLeNatAbs x = 0) : x ≤ 1 ↔ 0 ≤ primrecSucc x := by
  rw [primrecSuccIff_4 hx one_ne_zero, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2, h0]
  simp

theorem xEqOne_3 {x : Γ} (hx : x ≠ 0) (h0 : logLeNatAbs x = 0) (h1 : primrecSucc x = 0) : x = 1 := by
  rw [xEqMultiplicative x hx, h0, h1, neg_zero]
  rfl

theorem oneIdentity_102 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (h : v (x - 1) < 1) :
    v x = 1 := by
  have e : x = (x - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right v (by rw [map_one]; exact h), map_one]


theorem polynomialEqAlgebraMap_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (z : F)
    (P : Polynomial K) : Polynomial.aeval z P =
      algebraMap K F P.leadingCoeff * (P.roots.map fun α => z - algebraMap K F α).prod := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ => ?_
  simp


theorem algebraMapDistinct_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {t : PadicAlgCl p} (ht : t ≠ 0) :
    H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 ∧
      logLeNatAbs (H.v a ρ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  refine ⟨?_, H.norm a ρ t⟩
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact ht

theorem algebraMapStrictBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact lt_of_le_of_ne zero_le (algebraMapDistinct_26 H a ρ ht).1.symm
  rw [← not_le]
  intro hle
  rw [primrecSuccIff_4 (algebraMapDistinct_26 H a ρ ht).1 (algebraMapDistinct_26 H a ρ hs).1,
    (algebraMapDistinct_26 H a ρ ht).2, (algebraMapDistinct_26 H a ρ hs).2] at hle
  have := Real.log_lt_log (norm_pos_iff.2 hs) h
  rcases hle with hle | ⟨hle, -⟩ <;> linarith

theorem padicAlgClIdentity_4 (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  simp

theorem denIffLog_2 (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    t ^ q.den < (p : ℝ) ^ q.num ↔ Real.log t < q * Real.log p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (pow_pos ht _) (zpow_pos hp _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem numIffLog (p : ℕ) [Fact p.Prime] (q : ℚ) (t : ℝ) (ht : 0 < t) :
    (p : ℝ) ^ q.num < t ^ q.den ↔ q * Real.log p < Real.log t := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← Real.log_lt_log_iff (zpow_pos hp _) (pow_pos ht _), Real.log_pow, Real.log_zpow,
    Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem xLtNorm (p : ℕ) [Fact p.Prime] (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlpImpl : 0 < Real.log p := Real.log_pos hp1
  have hy : 0 < y := hx.trans hxy
  obtain ⟨q, hq1Impl, hq2Impl⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right hlpImpl).2 (Real.log_lt_log hx hxy))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((p : PadicAlgCl p)⁻¹) ^ q.num) q.den_pos
  have hnorm : ‖ρ‖ ^ q.den = (p : ℝ) ^ q.num := by
    rw [← norm_pow, hρ, norm_zpow, norm_inv, padicAlgClIdentity_4, inv_inv]
  refine ⟨ρ, lt_of_pow_lt_pow_left₀ q.den (norm_nonneg _) ?_,
    lt_of_pow_lt_pow_left₀ q.den hy.le ?_⟩
  · rw [hnorm, denIffLog_2 p q x hx]
    exact (div_lt_iff₀ hlpImpl).1 hq1Impl
  · rw [hnorm, numIffLog p q y hy]
    exact (lt_div_iff₀ hlpImpl).1 hq2Impl


section Germ
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : EtaleCoordinates l D z c) {a ρ : PadicAlgCl p} (h : IntegralIdentityLogCondition c a ρ) (o : Bool)
theorem valueNeZero_175 (v : Valuation F Γ) {g : F} (hg : g ≠ 0) : v g ≠ 0 := by rwa [Ne, Valuation.zero_iff]

theorem eqOrNeMapZeroLt {g k : F} {σ : (PadicAlgCl p)} (hk : k ≠ 0) (hg : g ≠ 0) :
    H.v a σ k < H.v a σ g ↔ logLeNatAbs (H.v a σ k) < logLeNatAbs (H.v a σ g) := by
  rw [← not_le, primrecSuccIff_4 (valueNeZero_175 _ hg) (valueNeZero_175 _ hk), H.real, H.real]
  constructor
  · intro h; by_contra h'; exact h ((not_lt.1 h').lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)
  · rintro h (h' | h') <;> linarith [h']

include h in
theorem valuationLtOne_29 (α : (PadicAlgCl p)) : H.v a ρ (z - (algebraMap (PadicAlgCl p) F) α) = H.v a ρ ((algebraMap (PadicAlgCl p) F) (if ‖α - a‖ ≤ ‖ρ‖ then ρ else α - a)) := by
  have hρ : (algebraMap (PadicAlgCl p) F) ρ ≠ 0 := by simpa using h.2.1
  have lo : ∀ β : (PadicAlgCl p), H.v a ρ ((algebraMap (PadicAlgCl p) F) ρ) ≤ H.v a ρ (z - (algebraMap (PadicAlgCl p) F) β) := fun β => by
    have e := H.algebraicIndependentIdentity a ρ h (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β))
    have e' : Polynomial.aeval ((z - (algebraMap (PadicAlgCl p) F) a) / (algebraMap (PadicAlgCl p) F) ρ) (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)) =
        z - (algebraMap (PadicAlgCl p) F) β := by simp; field_simp; ring
    have c1 : (Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff 1 = ρ := by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
    rw [← e', e]
    refine le_trans (le_of_eq (by rw [c1])) (Finset.le_sup (f := fun n => H.v a ρ ((algebraMap (PadicAlgCl p) F)
      ((Polynomial.C ρ * Polynomial.X + Polynomial.C (a - β)).coeff n))) (b := 1) ?_)
    rw [Polynomial.mem_support_iff, c1]; exact h.2.1
  have s : H.v a ρ (z - (algebraMap (PadicAlgCl p) F) a) = H.v a ρ ((algebraMap (PadicAlgCl p) F) ρ) := by
    have e := H.algebraicIndependentIdentity a ρ h Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
      map_one, map_one, map_div₀] at e
    exact (div_eq_one_iff_eq (valueNeZero_175 _ hρ)).1 e
  have e : z - (algebraMap (PadicAlgCl p) F) α = (z - (algebraMap (PadicAlgCl p) F) a) - (algebraMap (PadicAlgCl p) F) (α - a) := by rw [map_sub]; ring
  split_ifs with hα
  · refine le_antisymm ?_ (lo α)
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le s.le (not_lt.1 fun hlt => ?_))
    have h0 : α - a ≠ 0 := fun h0 => by simp [h0] at hlt
    rw [eqOrNeMapZeroLt H hρ ((map_ne_zero _).2 h0), H.norm, H.norm] at hlt
    exact absurd (Real.log_le_log (norm_pos_iff.2 h0) hα) (not_le.2 hlt)
  · rw [e, Valuation.map_sub_eq_of_lt_right _ (s ▸ algebraMapStrictBound H.tosubmoduleInProof_22 a ρ (not_le.1 hα))]

include H h in
theorem algebraMapDistinct_4 (α : (PadicAlgCl p)) : z - (algebraMap (PadicAlgCl p) F) α ≠ 0 := fun e => by
  have := valuationLtOne_29 H h α
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at this
  split_ifs at this with hα
  · exact h.2.1 this
  · exact hα (by simp [this])

include h in
theorem adjoinEqTop (M : F → Prop) (m1 : ∀ t : (PadicAlgCl p), t ≠ 0 → M ((algebraMap (PadicAlgCl p) F) t)) (prodEqMul : ∀ α : (PadicAlgCl p), M (z - (algebraMap (PadicAlgCl p) F) α))
    (maxLeMaxRightMap : ∀ x, (∀ b σ, IntegralIdentityLogCondition c b σ → H.v b σ (x - 1) < 1) → M x)
    (modelInProof : ∀ x y, x ≠ 0 → y ≠ 0 → M x → M y → M (x * y)) (sizeInProof : ∀ x, x ≠ 0 → M x → M x⁻¹) (g : F) (hg : g ≠ 0) :
    M g := by
  have ms : ∀ s : Multiset (PadicAlgCl p), (s.map fun α => z - (algebraMap (PadicAlgCl p) F) α).prod ≠ 0 ∧ M (s.map fun α => z - (algebraMap (PadicAlgCl p) F) α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (algebraMapDistinct_4 H h α) ih.1, modelInProof _ _ (algebraMapDistinct_4 H h α) ih.1 (prodEqMul α) ih.2⟩
  have mp : ∀ P : Polynomial (PadicAlgCl p), Polynomial.aeval z P ≠ 0 → M (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [polynomialEqAlgebraMap_2]
    exact modelInProof _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have := modelInProof _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (modelInProof _ _ hx hP (maxLeMaxRightMap _ h1) (mp P hP)) (sizeInProof _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

def subringInProof_10 (c a ρ : (PadicAlgCl p)) (o : Bool) (P : (PadicAlgCl p) → Prop) : Prop := ∃ ε > (0 : ℝ), ∀ σ, IntegralIdentityLogCondition c a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε → P σ

variable {o} in
theorem subringInProof_10.depGt {P P' : (PadicAlgCl p) → Prop} (h1 : subringInProof_10 c a ρ o P) (h2 : subringInProof_10 c a ρ o P') : subringInProof_10 c a ρ o fun σ => P σ ∧ P' σ := by
  obtain ⟨ε, e, h1⟩ := h1
  obtain ⟨ε', e', h2⟩ := h2
  exact ⟨min ε ε', lt_min e e', fun σ x y t =>
    ⟨h1 σ x y (t.trans_le (min_le_left _ _)), h2 σ x y (t.trans_le (min_le_right _ _))⟩⟩

variable {o} in
include h in
theorem subringInProof_10.denumerableIdentity {P : (PadicAlgCl p) → Prop} (h1 : subringInProof_10 c a ρ o P) :
    ∃ σ, IntegralIdentityLogCondition c a σ ∧ 0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| ∧ P σ := by
  obtain ⟨ε, e, h1⟩ := h1
  have tendstoGtAtTop : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hc : (if ‖c‖ < ‖a‖ then 0 else ‖c‖) < ‖ρ‖ := by
      split_ifs with h'
      exacts [tendstoGtAtTop, (lt_max_iff.1 h.2.2.2).resolve_left h']
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    obtain ⟨σ, s1, s2⟩ := xLtNorm p _ _ (lt_max_of_lt_left q0) (max_lt (div_lt_self tendstoGtAtTop e1) hc)
    rw [max_lt_iff] at s1
    have s0 := q0.trans s1.1
    have l1 := Real.log_lt_log s0 s2
    have l2Impl := Real.log_lt_log q0 s1.1
    rw [Real.log_div tendstoGtAtTop.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
    have ad : IntegralIdentityLogCondition c a σ := ⟨h.1, norm_pos_iff.1 s0, s2.trans h.2.2.1, by
      have := s1.2
      split_ifs at this with h'
      exacts [lt_max_of_lt_left h', lt_max_of_lt_right this]⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s2) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨σ, s1, s2⟩ := xLtNorm p _ _ tendstoGtAtTop (lt_min h.2.2.1 (lt_mul_of_one_lt_right tendstoGtAtTop e1))
    rw [lt_min_iff] at s2
    have l1 := Real.log_lt_log tendstoGtAtTop s1
    have l2Impl := Real.log_lt_log (tendstoGtAtTop.trans s1) s2.2
    rw [Real.log_mul tendstoGtAtTop.ne' (Real.exp_ne_zero _), Real.log_exp] at l2Impl
    have ad : IntegralIdentityLogCondition c a σ := ⟨h.1, norm_pos_iff.1 (tendstoGtAtTop.trans s1), s2.1, h.2.2.2.trans_le (max_le_max le_rfl s1.le)⟩
    exact ⟨σ, ad, abs_pos.2 (by linarith), h1 σ ad (by simpa using s1) (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

variable (a ρ) in
def submoduleInProof_25 (g : F) (n : ℤ) : Prop := subringInProof_10 c a ρ o fun σ =>
  logLeNatAbs (H.v a σ g) = logLeNatAbs (H.v a ρ g) - n * |Real.log ‖σ‖ - Real.log ‖ρ‖|

theorem mulEqAdd_3 {x y : F} {m n : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : submoduleInProof_25 H a ρ o x m) (h2 : submoduleInProof_25 H a ρ o y n) :
    submoduleInProof_25 H a ρ o (x * y) (m + n) := by
  obtain ⟨ε, e, h3⟩ := h1.depGt h2
  refine ⟨ε, e, fun σ s1 s2 s3Impl => ?_⟩
  obtain ⟨e1, e2⟩ := h3 σ s1 s2 s3Impl
  rw [map_mul, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).1, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).1, e1, e2]
  push_cast; ring

theorem mulBoundInvNeZeroEq (v : Valuation F Γ) {x : F} (hx : x ≠ 0) : logLeNatAbs (v x⁻¹) = -logLeNatAbs (v x) ∧ primrecSucc (v x⁻¹) = -primrecSucc (v x) := by
  have := mulEqPrimrecSucc (valueNeZero_175 v hx) (valueNeZero_175 v (inv_ne_zero hx))
  rw [← map_mul, mul_inv_cancel₀ hx, map_one, primrecSuccIdentity_8.1, primrecSuccIdentity_8.2] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem submoduleInProof_136 (t : (PadicAlgCl p)) : submoduleInProof_25 H a ρ o ((algebraMap (PadicAlgCl p) F) t) 0 := ⟨1, one_pos, fun σ _ _ _ => by simp [H.norm]⟩

include h in
theorem idealEqZero_4 {x : F} (hx : ∀ b σ, IntegralIdentityLogCondition c b σ → H.v b σ (x - 1) < 1) : submoduleInProof_25 H a ρ o x 0 :=
  ⟨1, one_pos, fun σ s _ _ => by simp [oneIdentity_102 _ (hx a σ s), oneIdentity_102 _ (hx a ρ h)]⟩

include h in
theorem submoduleLtNorm (α : (PadicAlgCl p)) : submoduleInProof_25 H a ρ o (z - (algebraMap (PadicAlgCl p) F) α)
    (if o then (if ‖α - a‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - a‖ < ‖ρ‖ then 1 else 0) := by
  have tendstoGtAtTop : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  refine ⟨if α - a = 0 ∨ ‖α - a‖ = ‖ρ‖ then 1 else |Real.log ‖α - a‖ - Real.log ‖ρ‖|, ?_, fun σ s1 s2 s3Impl => ?_⟩
  · split_ifs with h'
    · exact one_pos
    · push Not at h'
      exact abs_pos.2 (sub_ne_zero.2 fun e => h'.2 (Real.log_injOn_pos (norm_pos_iff.2 h'.1) tendstoGtAtTop e))
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s1.2.1
  beta_reduce
  rw [valuationLtOne_29 H s1, valuationLtOne_29 H h, H.norm, H.norm]
  cases o
  · have s2 : ‖σ‖ < ‖ρ‖ := by simpa using s2
    have l1 := Real.log_lt_log s0 s2
    rw [abs_of_neg (by linarith)] at s3Impl ⊢
    rcases lt_trichotomy ‖α - a‖ ‖ρ‖ with t | t | t
    · have : ‖α - a‖ ≤ ‖σ‖ := not_lt.1 fun t' => by
        have l2Impl := Real.log_lt_log s0 t'
        have expLeNorm := Real.log_lt_log (s0.trans t') t
        rw [ite_eq_right (not_or.2 ⟨norm_pos_iff.1 (s0.trans t'), t.ne⟩), abs_of_neg (by linarith)] at s3Impl
        linarith
      simp [this, t, t.le]
    · simp [t, s2.not_ge]
    · simp [t.not_ge, (s2.trans t).not_ge, t.not_gt]
  · have s2 : ‖ρ‖ < ‖σ‖ := by simpa using s2
    have l1 := Real.log_lt_log tendstoGtAtTop s2
    rw [abs_of_pos (by linarith)] at s3Impl ⊢
    by_cases t : ‖α - a‖ ≤ ‖ρ‖
    · simp [t, t.trans s2.le]
    · have t' := not_le.1 t
      have : ¬ ‖α - a‖ ≤ ‖σ‖ := fun t'' => by
        have l2Impl := Real.log_le_log (tendstoGtAtTop.trans t') t''
        have expLeNorm := Real.log_lt_log tendstoGtAtTop t'
        rw [ite_eq_right (not_or.2 ⟨norm_pos_iff.1 (tendstoGtAtTop.trans t'), t'.ne'⟩), abs_of_pos (by linarith)] at s3Impl
        linarith
      simp [t, this]

include h in
theorem existsSubmodule_51 (g : F) (hg : g ≠ 0) : ∃ n, submoduleInProof_25 H a ρ o g n := by
  refine adjoinEqTop H h (fun g => ∃ n, submoduleInProof_25 H a ρ o g n) (fun t _ => ⟨_, submoduleInProof_136 H o t⟩) (fun α => ⟨_, submoduleLtNorm H h o α⟩)
    (fun x hx => ⟨_, idealEqZero_4 H h o hx⟩) (fun x y hx hy ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, mulEqAdd_3 H o hx hy h1 h2⟩) ?_ g hg
  rintro x hx ⟨n, ε, e, h1⟩
  refine ⟨-n, ε, e, fun σ s1 s2 s3Impl => ?_⟩
  beta_reduce
  rw [(mulBoundInvNeZeroEq _ hx).1, (mulBoundInvNeZeroEq _ hx).1, h1 σ s1 s2 s3Impl]
  push_cast; ring

def subInProof_11 (g : F) : Γ := if hg : g = 0 then 0 else
  ((Multiplicative.ofAdd (toLex (logLeNatAbs (H.v a ρ g), -(existsSubmodule_51 H h o g hg).choose)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccEqN {g : F} (hg : g ≠ 0) : subInProof_11 H h o g ≠ 0 ∧ logLeNatAbs (subInProof_11 H h o g) = logLeNatAbs (H.v a ρ g) ∧
    submoduleInProof_25 H a ρ o g (primrecSucc (subInProof_11 H h o g)) ∧ ∀ n, submoduleInProof_25 H a ρ o g n → primrecSucc (subInProof_11 H h o g) = n := by
  have s := (existsSubmodule_51 H h o g hg).choose_spec
  rw [subInProof_11, dite_eq_right hg, multiplicativeEqR_3, primrecSuccIdentity_64, neg_neg]
  refine ⟨WithZero.coe_ne_zero, rfl, s, fun n hn => ?_⟩
  obtain ⟨σ, -, t, e1, e2⟩ := (s.depGt hn).denumerableIdentity h
  exact_mod_cast mul_right_cancel₀ t.ne' (sub_right_injective (e1.symm.trans e2))

theorem subringLog {g k : F} (hlt : subInProof_11 H h o k < subInProof_11 H h o g) : subringInProof_10 c a ρ o fun σ =>
    0 < |Real.log ‖σ‖ - Real.log ‖ρ‖| → H.v a σ k < H.v a σ g := by
  have hg : g ≠ 0 := fun e => by simp [e, subInProof_11] at hlt
  by_cases hk : k = 0
  · exact ⟨1, one_pos, fun σ _ _ _ _ => by rw [hk, map_zero]; exact zero_lt_iff.2 (valueNeZero_175 _ hg)⟩
  obtain ⟨g0Impl, g1, g2, -⟩ := primrecSuccEqN H h o hg
  obtain ⟨mvPolynomialInProof, k1Impl, k2Impl, -⟩ := primrecSuccEqN H h o hk
  rw [← not_le, primrecSuccIff_4 g0Impl mvPolynomialInProof, g1, k1Impl, not_or, not_lt, not_and, not_le] at hlt
  obtain ⟨ε, e, h3⟩ := g2.depGt k2Impl
  set N : ℝ := (primrecSucc (subInProof_11 H h o g) : ℝ) - primrecSucc (subInProof_11 H h o k) with hN
  rcases hlt.1.lt_or_eq with t | t
  · refine ⟨min ε ((logLeNatAbs (H.v a ρ g) - logLeNatAbs (H.v a ρ k)) / (|N| + 1)), lt_min e (by
      have := sub_pos.2 t; positivity), fun σ s1 s2 s3Impl s4Impl => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 (s3Impl.trans_le (min_le_left _ _))
    have cardGt := (lt_div_iff₀ (by positivity)).1 (s3Impl.trans_le (min_le_right _ _))
    rw [eqOrNeMapZeroLt H hk hg, e1, e2]
    nlinarith [le_abs_self N]
  · refine ⟨ε, e, fun σ s1 s2 s3Impl s4Impl => ?_⟩
    obtain ⟨e1, e2⟩ := h3 σ s1 s2 s3Impl
    have : (primrecSucc (subInProof_11 H h o g) : ℝ) < primrecSucc (subInProof_11 H h o k) := by exact_mod_cast hlt.2 t.symm
    rw [eqOrNeMapZeroLt H hk hg, e1, e2, t]
    nlinarith

theorem maxBound_168 {x y k : F} (hvImpl : ∀ σ, IntegralIdentityLogCondition c a σ → H.v a σ k ≤ max (H.v a σ x) (H.v a σ y)) :
    subInProof_11 H h o k ≤ max (subInProof_11 H h o x) (subInProof_11 H h o y) := by
  by_contra hn
  rw [not_le, max_lt_iff] at hn
  obtain ⟨σ, s, t, e1, e2⟩ := ((subringLog H h o hn.1).depGt (subringLog H h o hn.2)).denumerableIdentity h
  exact absurd (hvImpl σ s) (not_le.2 (max_lt (e1 t) (e2 t)))

def subInProof_6 : Valuation F Γ where
  toFun := subInProof_11 H h o
  map_zero' := dite_eq_left rfl
  map_one' := xEqOne_3 (primrecSuccEqN H h o one_ne_zero).1 (by rw [(primrecSuccEqN H h o one_ne_zero).2.1, map_one, primrecSuccIdentity_8.1])
    ((primrecSuccEqN H h o one_ne_zero).2.2.2 0 (by simpa using submoduleInProof_136 (a := a) (ρ := ρ) H o 1))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, subInProof_11]
    by_cases hy : y = 0
    · simp [hy, subInProof_11]
    obtain ⟨x0, x1, x2Impl, -⟩ := primrecSuccEqN H h o hx
    obtain ⟨y0Impl, y1Impl, y2, -⟩ := primrecSuccEqN H h o hy
    obtain ⟨mvPolynomialInProof, k1Impl, -, k2Impl⟩ := primrecSuccEqN H h o (mul_ne_zero hx hy)
    rw [xEqMultiplicative _ mvPolynomialInProof, xEqMultiplicative _ (mul_ne_zero x0 y0Impl), (mulEqPrimrecSucc x0 y0Impl).1, (mulEqPrimrecSucc x0 y0Impl).2, k1Impl,
      k2Impl _ (mulEqAdd_3 H o hx hy x2Impl y2), x1, y1Impl, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).1]
  map_add_le_max' x y := maxBound_168 H h o fun σ _ => Valuation.map_add _ _ _

theorem mulMaxMapMul : IsHomogeneousSubalgebraCondition p (subInProof_6 H h o) (H.δ a) := by
  refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
  · rw [mul_max, ← map_mul, ← map_mul]
    exact maxBound_168 H h o fun σ s => by rw [map_mul, map_mul, ← mul_max]; exact (H.ap a σ s).add x y
  · rw [← map_mul, ← map_mul, ← max_self (subInProof_6 H h o (_ * _))]
    exact maxBound_168 H h o fun σ s => by rw [max_self, map_mul, map_mul]; exact (H.ap a σ s).mul x y
  · rw [← map_mul, ← max_self (subInProof_6 H h o (_ * _))]
    exact maxBound_168 H h o fun σ s => by rw [max_self, map_mul]; exact (H.ap a σ s).prime
end Germ

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end

/- Source module DirectionalValuations.IsNonePadicAlgCl -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers Classical
namespace baseSubalgebra

section Star
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
  (H : EtaleCoordinates l D z c) {a ρ : PadicAlgCl p} (h : IntegralIdentityLogCondition c a ρ) (o : Bool)
theorem mapZeroEq_4 (g : F) : logLeNatAbs (subInProof_6 H h o g) = logLeNatAbs (H.v a ρ g) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero]
  · exact (primrecSuccEqN H h o hg).2.1

theorem primrecSuccEqN_4 {g : F} (hg : g ≠ 0) {n : ℤ} (hn : submoduleInProof_25 H a ρ o g n) : primrecSucc (subInProof_6 H h o g) = n :=
  (primrecSuccEqN H h o hg).2.2.2 n hn

theorem primrecSuccEqZero_73 (t : (PadicAlgCl p)) : primrecSucc (subInProof_6 H h o ((algebraMap (PadicAlgCl p) F) t)) = 0 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero]; exact primrecSuccIdentity_9.2
  · exact primrecSuccEqN_4 H h o ((map_ne_zero _).2 ht) (submoduleInProof_136 H o t)

theorem oneStrictBound_62 {x : F} (hx : H.v a ρ x < 1) : subInProof_6 H h o x < 1 := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_lt_one
  rw [← map_one (H.v a ρ), eqOrNeMapZeroLt H h0 one_ne_zero, map_one, primrecSuccIdentity_8.1] at hx
  rw [← not_le, primrecSuccIff_4 one_ne_zero (valueNeZero_175 _ h0), mapZeroEq_4, primrecSuccIdentity_8.1]
  rintro (h' | h')
  exacts [absurd h' hx.not_gt, absurd h'.1 hx.ne']

theorem primrecSuccIdentity_10 (w : Valuation F Γ) {s : F} (hs : s ≠ 0) (n : ℤ) : primrecSucc (w (s ^ n)) = n * primrecSucc (w s) := by
  induction n using Int.induction_on with
  | zero => simp [primrecSuccIdentity_8.2]
  | succ n ih =>
    rw [zpow_add_one₀ hs, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ (zpow_ne_zero _ hs)) (valueNeZero_175 _ hs)).2, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hs, map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ (zpow_ne_zero _ hs)) (valueNeZero_175 _ (inv_ne_zero hs))).2, ih,
      (mulBoundInvNeZeroEq w hs).2]; ring

theorem subLtOne_17 (g : F) (hg : subInProof_6 H h o g ≤ 1) : ∃ t : (PadicAlgCl p), subInProof_6 H h o (g - (algebraMap (PadicAlgCl p) F) t) < 1 := by
  rcases hg.lt_or_eq with hg | hg
  · exact ⟨0, by simpa using hg⟩
  have g0Impl : g ≠ 0 := fun e => by simp [e] at hg
  have s0 := algebraMapDistinct_4 H h a
  have topIdentity_2 : primrecSucc (subInProof_6 H h o (z - (algebraMap (PadicAlgCl p) F) a)) ≠ 0 := by
    rw [primrecSuccEqN_4 H h o s0 (submoduleLtNorm H h o a)]
    have := norm_pos_iff.2 h.2.1
    cases o <;> simp [this]
  have key := adjoinEqTop H h (fun g => ∃ (t : (PadicAlgCl p)) (n : ℤ) (x : F), t ≠ 0 ∧ subInProof_6 H h o (x - 1) < 1 ∧
      g = (algebraMap (PadicAlgCl p) F) t * (z - (algebraMap (PadicAlgCl p) F) a) ^ n * x) (fun t ht => ⟨t, 0, 1, ht, by simp, by simp⟩) ?_
    (fun x hx => ⟨1, 0, x, one_ne_zero, oneStrictBound_62 H h o (hx a ρ h), by simp⟩) ?_ ?_ g g0Impl
  · obtain ⟨t, n, x, ht, hx, e⟩ := key
    have t0 : (algebraMap (PadicAlgCl p) F) t ≠ 0 := (map_ne_zero _).2 ht
    have e1 : subInProof_6 H h o ((algebraMap (PadicAlgCl p) F) t) * subInProof_6 H h o ((z - (algebraMap (PadicAlgCl p) F) a) ^ n) = 1 := by
      rw [← hg, e, map_mul, map_mul, oneIdentity_102 _ hx, mul_one]
    have e2 := (mulEqPrimrecSucc (valueNeZero_175 (subInProof_6 H h o) t0) (valueNeZero_175 (subInProof_6 H h o) (zpow_ne_zero n s0))).2
    rw [e1, primrecSuccIdentity_8.2, primrecSuccEqZero_73, primrecSuccIdentity_10 _ s0, zero_add, eq_comm, mul_eq_zero] at e2
    obtain rfl := e2.resolve_right topIdentity_2
    rw [zpow_zero, map_one, mul_one] at e1
    refine ⟨t, ?_⟩
    rw [e, zpow_zero, mul_one, ← mul_sub_one, map_mul, e1, one_mul]
    exact hx
  · intro α
    rcases lt_trichotomy (subInProof_6 H h o ((algebraMap (PadicAlgCl p) F) (a - α))) (subInProof_6 H h o (z - (algebraMap (PadicAlgCl p) F) a)) with t | t | t
    · refine ⟨1, 1, 1 + (algebraMap (PadicAlgCl p) F) (a - α) / (z - (algebraMap (PadicAlgCl p) F) a), one_ne_zero, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valueNeZero_175 _ s0))).2 t
      · rw [map_one, one_mul, zpow_one, mul_add, mul_one, mul_div_cancel₀ _ s0, map_sub]; ring
    · exact absurd (t ▸ primrecSuccEqZero_73 H h o _) topIdentity_2
    · have t0 : (algebraMap (PadicAlgCl p) F) (a - α) ≠ 0 := fun e => by rw [e, map_zero] at t; exact not_lt_zero t
      refine ⟨a - α, 0, 1 + (z - (algebraMap (PadicAlgCl p) F) a) / (algebraMap (PadicAlgCl p) F) (a - α), (map_ne_zero (algebraMap (PadicAlgCl p) F)).1 t0, ?_, ?_⟩
      · rw [add_sub_cancel_left, map_div₀]
        exact (div_lt_one₀ (zero_lt_iff.2 (valueNeZero_175 _ t0))).2 t
      · rw [zpow_zero, mul_one, mul_add, mul_one, mul_div_cancel₀ _ t0, map_sub]; ring
  · rintro _ _ - - ⟨t, n, x, ht, hx, rfl⟩ ⟨t', n', x', ht', hx', rfl⟩
    refine ⟨t * t', n + n', x * x', mul_ne_zero ht ht', ?_, by rw [map_mul, zpow_add₀ s0]; ring⟩
    have e : x * x' - 1 = x * (x' - 1) + (x - 1) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (by rw [map_mul, oneIdentity_102 _ hx, one_mul]; exact hx') hx
  · rintro _ - ⟨t, n, x, ht, hx, rfl⟩
    have x1 := oneIdentity_102 _ hx
    have x0 : x ≠ 0 := fun e => by simp [e] at x1
    refine ⟨t⁻¹, -n, x⁻¹, inv_ne_zero ht, ?_, by rw [map_inv₀, zpow_neg, mul_inv, mul_inv]⟩
    have e : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, x1, div_one]
    exact hx

include h in
theorem existsMapOne (g : F) : ∃ t : (PadicAlgCl p), H.v a ρ g = H.v a ρ ((algebraMap (PadicAlgCl p) F) t) := by
  by_cases g0Impl : g = 0
  · exact ⟨0, by simp [g0Impl]⟩
  refine adjoinEqTop H h (fun g => ∃ t : (PadicAlgCl p), H.v a ρ g = H.v a ρ ((algebraMap (PadicAlgCl p) F) t)) (fun t _ => ⟨t, rfl⟩) (fun α => ⟨_, valuationLtOne_29 H h α⟩)
    (fun x hx => ⟨1, by rw [oneIdentity_102 _ (hx a ρ h), map_one, map_one]⟩) ?_ ?_ g g0Impl
  · rintro x y - - ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s * t, by rw [map_mul, map_mul, map_mul, hs, ht]⟩
  · rintro x - ⟨s, hs⟩
    exact ⟨s⁻¹, by rw [map_inv₀, map_inv₀, map_inv₀, hs]⟩

variable (pick : PadicAlgCl p → PadicAlgCl p)
  (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (subalgebraInProof c (pick b) ∨ pick b = 0))
  (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b')

variable (a ρ) in
abbrev KillKillData : Type := Option {b : PadicAlgCl p // ‖b - a‖ ≤ ‖ρ‖ ∧ pick b = b}
def KillKillData.addBound_2 (d : KillKillData a ρ pick) : (PadicAlgCl p) := Option.elim d a (·.1)

include h h1 in
theorem KillKillData.subIff_2 (d : KillKillData a ρ pick) : IntegralIdentityLogCondition c (KillKillData.addBound_2 pick d) ρ ∧ ‖a - KillKillData.addBound_2 pick d‖ ≤ ‖ρ‖ := by
  rcases d with _ | ⟨b, hb, e⟩
  · exact ⟨h, by simp [KillKillData.addBound_2]⟩
  · have hb' : ‖a - b‖ ≤ ‖ρ‖ := by rwa [norm_sub_rev]
    have hi := (h1 b hb).2
    rw [e] at hi
    exact ⟨⟨hi, h.2.1, h.2.2.1, move h.2.2.2 hb'⟩, hb'⟩

def KillKillData.totalDegreeIffEval (b : (PadicAlgCl p)) : KillKillData a ρ pick := if hb : ‖b - a‖ ≤ ‖ρ‖ then
  some ⟨pick b, (triImpl _ b a).trans (max_le (h1 b hb).1.le hb), h2 _ _ (h1 b hb).1⟩ else none

def KillKillData.valuationInProof_2 (d : KillKillData a ρ pick) : Valuation F Γ := subInProof_6 H (KillKillData.subIff_2 h pick h1 d).1 (Option.isNone d)

include h2 in
theorem KillKillData.mprInProof (g : F) (hg : g ≠ 0) : (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0 := by
  have zero : ∀ g : F, (∀ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0) →
      (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g)).Finite ∧ ∑ᶠ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0 :=
    fun g e => by simp [e]
  refine adjoinEqTop H h (fun g => (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g)).Finite ∧
    ∑ᶠ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d g) = 0) (fun t _ => zero _ fun d => primrecSuccEqZero_73 H _ _ t) (fun α => ?_)
    (fun x hx => zero _ fun d => (congrArg primrecSucc (oneIdentity_102 (KillKillData.valuationInProof_2 H h pick h1 d)
      (oneStrictBound_62 H (KillKillData.subIff_2 h pick h1 d).1 _ (hx _ _ (KillKillData.subIff_2 h pick h1 d).1)))).trans primrecSuccIdentity_8.2) ?_ ?_ g hg
  · have e : ∀ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (z - (algebraMap (PadicAlgCl p) F) α)) = if Option.isNone d then
        (if ‖α - KillKillData.addBound_2 pick d‖ ≤ ‖ρ‖ then -1 else 0) else if ‖α - KillKillData.addBound_2 pick d‖ < ‖ρ‖ then 1 else 0 := fun d =>
      primrecSuccEqN_4 H (KillKillData.subIff_2 h pick h1 d).1 _ (algebraMapDistinct_4 H h α) (submoduleLtNorm H (KillKillData.subIff_2 h pick h1 d).1 _ α)
    by_cases hα : ‖α - a‖ ≤ ‖ρ‖
    · have sub : (Function.support fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (z - (algebraMap (PadicAlgCl p) F) α))) ⊆
          ({none, KillKillData.totalDegreeIffEval pick h1 h2 α} : Finset (KillKillData a ρ pick)) := by
        rintro (_ | ⟨b, hb, evalIdentity⟩) hd
        · simp
        · have : ‖α - b‖ < ‖ρ‖ := by_contra fun hn => hd ((e _).trans (ite_eq_right hn))
          simp [KillKillData.totalDegreeIffEval, hα, h2 _ _ this, evalIdentity]
      refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
      have hp : ‖α - pick α‖ < ‖ρ‖ := by rw [norm_sub_rev]; exact (h1 α hα).1
      rw [finsum_eq_sum_of_support_subset _ sub, Finset.sum_pair (by simp [KillKillData.totalDegreeIffEval, hα]), e, e]
      simp [KillKillData.totalDegreeIffEval, KillKillData.addBound_2, hα, hp]
    · refine zero _ ?_
      rintro (_ | ⟨b, hb, evalIdentity⟩)
      · simp [e, KillKillData.addBound_2, hα]
      · have : ¬ ‖α - b‖ < ‖ρ‖ := fun hn => hα ((triImpl α b a).trans (max_le hn.le hb))
        simp [e, KillKillData.addBound_2, this]
  · rintro x y hx hy ⟨f1, s1⟩ ⟨f2, s2⟩
    have e : (fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d (x * y))) =
        fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d x) + primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d y) :=
      funext fun d => by rw [map_mul, (mulEqPrimrecSucc (valueNeZero_175 _ hx) (valueNeZero_175 _ hy)).2]
    rw [e, finsum_add_distrib f1 f2, s1, s2]
    exact ⟨(f1.union f2).subset (Function.support_add _ _), rfl⟩
  · rintro x hx ⟨f1, s1⟩
    have e : (fun d => primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d x⁻¹)) = fun d => -primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d x) :=
      funext fun d => (mulBoundInvNeZeroEq _ hx).2
    rw [e, finsum_neg_distrib, s1]
    exact ⟨f1.subset fun d hd e => hd (by simp only [e, neg_zero]), rfl⟩

theorem KillKillData.size (d : KillKillData a ρ pick) (g : F) : logLeNatAbs (KillKillData.valuationInProof_2 H h pick h1 d g) = logLeNatAbs (H.v a ρ g) := by
  rw [H.statement_eq_proof_type a ρ _ ρ h (KillKillData.subIff_2 h pick h1 d).1 rfl (KillKillData.subIff_2 h pick h1 d).2]
  exact mapZeroEq_4 H _ _ g

include h2 in
theorem KillKillData.funcGtCardIdentity (g : F) (hg : ∀ d, KillKillData.valuationInProof_2 H h pick h1 d g ≤ 1) : ∃ t : (PadicAlgCl p), H.v a ρ (g - (algebraMap (PadicAlgCl p) F) t) < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : (PadicAlgCl p), KillKillData.valuationInProof_2 H h pick h1 none (g - (algebraMap (PadicAlgCl p) F) t) < 1 := subLtOne_17 H _ _ g (hg none)
  refine ⟨t, not_le.1 fun hn => ?_⟩
  have g0Impl : g - (algebraMap (PadicAlgCl p) F) t ≠ 0 := fun e => by simp [e] at hn
  have addBound_2 : ∀ d, KillKillData.valuationInProof_2 H h pick h1 d ((algebraMap (PadicAlgCl p) F) t) ≤ 1 := fun d => by
    have e : (algebraMap (PadicAlgCl p) F) t = g - (g - (algebraMap (PadicAlgCl p) F) t) := by ring
    have h0 : KillKillData.valuationInProof_2 H h pick h1 none ((algebraMap (PadicAlgCl p) F) t) ≤ 1 := by
      rw [e]; exact Valuation.map_sub_le _ (hg none) ht.le
    by_cases t0 : (algebraMap (PadicAlgCl p) F) t = 0
    · simp [t0]
    have o : ∀ d, primrecSucc (KillKillData.valuationInProof_2 H h pick h1 d ((algebraMap (PadicAlgCl p) F) t)) = 0 := fun d => primrecSuccEqZero_73 H _ _ t
    rw [primrecSuccIff_4 (valueNeZero_175 _ t0) one_ne_zero, KillKillData.size, o] at h0 ⊢
    exact h0
  rw [primrecSuccIff_4 one_ne_zero (valueNeZero_175 _ g0Impl), primrecSuccIdentity_8.1] at hn
  rw [← not_le, primrecSuccIff_4 one_ne_zero (valueNeZero_175 _ g0Impl), primrecSuccIdentity_8.1, primrecSuccIdentity_8.2, KillKillData.size, not_or, not_and, not_le] at ht
  have analyticAtInProof := (hn.resolve_left ht.1).1
  obtain ⟨f, s⟩ := KillKillData.mprInProof H h pick h1 h2 _ g0Impl
  have := single_le_finsum none f fun d => (primrecSuccIff_3 (valueNeZero_175 _ g0Impl) ((KillKillData.size H h pick h1 d _).trans analyticAtInProof.symm)).1
    (Valuation.map_sub_le _ (hg d) (addBound_2 d))
  exact absurd (ht.2 analyticAtInProof) (not_lt.2 (s ▸ this))

def KillKillData.star : DualNumberInProof p (PadicAlgCl p) F D where
  Dir := KillKillData a ρ pick
  finsuppStrictBound := H.v a ρ
  w := KillKillData.valuationInProof_2 H h pick h1
  δ0 := H.δ a
  δ d := H.δ (KillKillData.addBound_2 pick d)
  small := by
    have := algebraMapStrictBound H.tosubmoduleInProof_22 a ρ (s := (p : (PadicAlgCl p))) (t := 1) (by
      rw [padicAlgClIdentity_4, norm_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
    simpa using this
  hPrimrecSuccEqZero := H.real a ρ
  size := KillKillData.size H h pick h1
  const d t := primrecSuccEqZero_73 H _ _ t
  scale := existsMapOne H h
  value d g hg := subLtOne_17 H _ _ g hg
  fin g := by
    by_cases g0Impl : g = 0
    · simp [g0Impl, primrecSuccIdentity_9.2]
    · exact (KillKillData.mprInProof H h pick h1 h2 g g0Impl).1
  sum g := by
    by_cases g0Impl : g = 0
    · simp [g0Impl, primrecSuccIdentity_9.2]
    · exact (KillKillData.mprInProof H h pick h1 h2 g g0Impl).2
  regular := KillKillData.funcGtCardIdentity H h pick h1 h2
  subgroupEquivIdentity := H.ap a ρ h
  ap d := mulMaxMapMul H _ _
  compat d := H.compat a _ ρ h (KillKillData.subIff_2 h pick h1 d).1 (KillKillData.subIff_2 h pick h1 d).2
end Star

theorem starAddBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D) (j : A.I)
    {a ρ : PadicAlgCl p} (h : IntegralIdentityLogCondition (A.c j) a ρ) (pick : PadicAlgCl p → PadicAlgCl p)
    (h1 : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → ‖pick b - b‖ < ‖ρ‖ ∧ (subalgebraInProof (A.c j) (pick b) ∨ pick b = 0))
    (h2 : ∀ b b', ‖b - b'‖ < ‖ρ‖ → pick b = pick b') : Nonempty (DualNumberDirTopPortData A j a ρ pick) := by
  refine ⟨{
    S := KillKillData.star (A.H j) h pick h1 h2
    isMaximalIffAlgebraMap := KillKillData.addBound_2 pick
    top := none
    totalDegreeIffEval := KillKillData.totalDegreeIffEval pick h1 h2
    finsuppStrictBound := rfl
    side := fun d => ⟨?_, rfl⟩
    hTopEqA := rfl
    hTopDistinct := fun b hb => by rw [KillKillData.totalDegreeIffEval, dite_eq_left hb]; exact ⟨Option.some_ne_none _, rfl⟩
    all := ?_ }⟩
  · have key : NumberFieldCloseLogHeightSetupData A j (KillKillData.addBound_2 pick d) ρ (Option.isNone d) (KillKillData.valuationInProof_2 (A.H j) h pick h1 d) := fun g hg => by
      obtain ⟨-, e1, e2, -⟩ := primrecSuccEqN (A.H j) (KillKillData.subIff_2 h pick h1 d).1 (Option.isNone d) hg
      rw [submoduleInProof_25, ← e1] at e2
      exact e2
    convert key using 1
    · rcases d with _ | b
      · exact decide_eq_true rfl
      · exact decide_eq_false (Option.some_ne_none _)
    · rfl
  · rintro (_ | ⟨b, hb, e⟩) hd
    · exact absurd rfl hd
    · refine ⟨hb, ?_⟩
      show _ = KillKillData.totalDegreeIffEval pick h1 h2 b
      rw [KillKillData.totalDegreeIffEval, dite_eq_left hb]
      exact congrArg some (Subtype.ext e.symm)

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
end
end
