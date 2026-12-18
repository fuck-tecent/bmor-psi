import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.PadicAlgClMultiplicative -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Arithmetic.FourTermSeventhPowers
open Classical


namespace CyclicRatioAtlas

def basePoint : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' basePoint

theorem monotoneProj : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [basePoint, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def setoidPadicAlgCl (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def QuotientCarrier_2 (p : ℕ) [Fact p.Prime] : Type := Quotient (setoidPadicAlgCl p)

def rep {p : ℕ} [Fact p.Prime] (q : QuotientCarrier_2 p) : PadicAlgCl p := (Quotient.out q).1

theorem repEqOne_2 {p : ℕ} [Fact p.Prime] (q : QuotientCarrier_2 p) : ‖rep q‖ = 1 := (Quotient.out q).2

def ackMembership (p : ℕ) [Fact p.Prime] : QuotientCarrier_2 p := Quotient.mk _ ⟨1, norm_one⟩

structure ConstVarSaturationData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  detLaw : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def massOnePoint {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def mvPolynomialPadicAlgCl_4 (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def mvPolynomialPadicAlgCl_5 {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def GermPadicAlgClCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ IsHomogeneousSubalgebraCondition p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, logLeNatAbs (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure LiftCondition_17 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)) (etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3))
    (HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ) : Prop where
  normLeN : MaxCondition_5 p l
  flow : PairSpaceCondition D
  factorialBound : 1 < ‖α‖
  triImpl : ConstVarSaturationData D α X Y Z
  padicAlgCl_19 : ConstVarSaturationData D α Z X Y
  residueIdentityEqPow : zp = Z / X
  algebraMapPadicAlgCl_3 : etaleCoordinates_18.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_4 : SubElimCondition (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_6 : etaleCoordinates_19.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Y / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_2 : SubElimCondition zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_9 : ∀ q, (HdImpl q).tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α)
  hAlgebraMapEqPadicAlgCl : ∀ q, SubElimCondition (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  matrixIdentity_579 : GermPadicAlgClCondition etaleCoordinates_18 true (w none)
  padicAlgCl_15 : GermPadicAlgClCondition etaleCoordinates_19 false (w (some none))
  padicAlgCl_16 : ∀ q, GermPadicAlgClCondition (HdImpl q) true (w (some (some q)))

def finsuppStrictBound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (ackMembership p)))).map ⟨proj, monotoneProj⟩

def quotientCarrier_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)) (etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3))
    (HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (QuotientCarrier_2 p)) → F → F
  | none => etaleCoordinates_18.δ 0
  | some none => etaleCoordinates_19.δ 0
  | some (some q) => (HdImpl q).δ 0

def finSumFinEquivInProof {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (QuotientCarrier_2 p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def padicAlgCl_3 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (QuotientCarrier_2 p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def etaleCoordinates_17 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, EtaleCoordinates l D (finSumFinEquivInProof v i) (padicAlgCl_3 α i)
  | (j, none) => etaleCoordinates_18 j
  | (j, some q) => HdImpl j q

structure FamImpl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (etaleCoordinates_18 : ∀ j : Fin 3, EtaleCoordinates l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (HdImpl : ∀ (j : Fin 3) (q : QuotientCarrier_2 p), EtaleCoordinates l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  normLeN : MaxCondition_5 p l
  flow : PairSpaceCondition D
  factorialBound : 1 < ‖α‖
  triImpl : ∀ j, ConstVarSaturationData D α (v j) (v (j + 1)) (v (j + 2))
  algebraMapPadicAlgCl_3 : ∀ j, (etaleCoordinates_18 j).tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_4 : ∀ j, SubElimCondition (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  algebraMapPadicAlgCl_9 : ∀ j q, (HdImpl j q).tosubmoduleInProof_22.SignIdentityWittVectorCondition (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  hAlgebraMapEqPadicAlgCl : ∀ j q, SubElimCondition (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def quotientCarrier {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (QuotientCarrier_2 p)) → (Fin 3 × Option (QuotientCarrier_2 p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem powNeZero_38 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hPowDistinct_5 : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have hPowBound_80 : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul hPowDistinct_5 hPowBound_80, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem algebraMapNeZero_28 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, powNeZero_38 α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem powEqZero_28 {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (hprodImpl : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, hprodImpl, sub_self, zero_div]

open Polynomial in
theorem existsIntermediateFieldAdjoin {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hprodImpl : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := powEqZero_28 _ a b c hsum hprodImpl
    simpa [hg] using this
  · intro hs r hr
    apply algebraMapNeZero_28 α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem finrankIdentity_118 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hprodImpl : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, oneLeExpExp⟩ := existsIntermediateFieldAdjoin α a b c hsum hprodImpl
  have ha : a ≠ 0 := by rintro rfl; simp at hprodImpl
  have hb : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (oneLeExpExp hs)
  have hminImpl := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination hprodImpl)
    rw [hc']; field_simp
  have hAlgebraMapLeT : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact hAlgebraMapLeT
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← hminImpl, hd]

theorem isAlgebraicInProof_120 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hprodImpl : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := existsIntermediateFieldAdjoin α a b c hsum hprodImpl
  have ha0 : a ≠ 0 := by rintro rfl; simp at hprodImpl
  have hb0Impl : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ hb0Impl] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination hprodImpl)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem mulIdentity_1360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (hprodImpl : a * b * c = 1) (uniformPointsSucc : D a = a * (c - b)) (dbImpl : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hprodImpl
  have hb : b ≠ 0 := by rintro rfl; simp at hprodImpl
  have h := congrArg D hprodImpl
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, uniformPointsSucc, dbImpl] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem transcendentalPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (hprodImpl : a * b * c = 1)
    (uniformPointsSucc : D a = a * (c - b)) (dbImpl : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : ConstVarSaturationData D α a b c :=
  have transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := isAlgebraicInProof_120 α a b c hsum hprodImpl hs
    exact halg h1 h2 h3
  { sum := hsum, prod := hprodImpl, dX := uniformPointsSucc, detLaw := dbImpl, gen := hgen, free := transcendentalAlgebraMap_9,
    deg := finrankIdentity_118 α a b c hsum hprodImpl transcendentalAlgebraMap_9 hgen }

open Polynomial in
theorem xNeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : NumberFieldSmoothCurveCondition_2 D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have hdegImpl : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at hdegImpl
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem algebraMapPadicAlgCl {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : NumberFieldSmoothCurveCondition_2 D α x y) (_hα : 1 < ‖α‖) :
    ∀ j : Fin 3, ConstVarSaturationData D α (massOnePoint x y j) (massOnePoint x y (j + 1)) (massOnePoint x y (j + 2)) := by
  obtain ⟨hx, hy, hDy⟩ := xNeAlgebraMap hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have hprodImpl : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, hDy, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have detLaw : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have derivationInProof_3 := mulIdentity_1360 D _ _ _ hprodImpl dX detLaw
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have aevalEqZero_8 : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set subalgebraInProof_4 := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have isAlgebraicInProof_148 : y ∈ subalgebraInProof_4 := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hZImpl : x ^ 2 / y ∈ subalgebraInProof_4 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ subalgebraInProof_4 := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem isAlgebraicInProof_148 hZImpl
    have hNeInProof : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ subalgebraInProof_4 := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff hNeInProof]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem isAlgebraicInProof_148 2) isAlgebraicInProof_148)
        (sub_mem hx2 (mul_mem (subalgebraInProof_4.algebraMap_mem α) isAlgebraicInProof_148))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact isAlgebraicInProof_148
  have evalEqZero_30 : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set E1Impl := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ E1Impl := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hm2Impl : -y / x ∈ E1Impl := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ E1Impl := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem hm2Impl hm1
    have hNeInProof : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ E1Impl := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff hNeInProof, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 hm2Impl)
        (sub_mem (pow_mem hm2Impl 2) (mul_mem (E1Impl.algebraMap_mem α) hm2Impl))
    have isAlgebraicInProof_148 : y ∈ E1Impl := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem hm2Impl) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact isAlgebraicInProof_148
  have aevalIdentity_36 : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hm2Impl : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem hm2Impl)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have hNeInProof : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have isAlgebraicInProof_148 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff hNeInProof]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact isAlgebraicInProof_148
  have t0 : ConstVarSaturationData D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    transcendentalPadicAlgCl D α _ _ _ hsum hprodImpl dX detLaw aevalEqZero_8 fun _ h _ => hY h
  have t1 : ConstVarSaturationData D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    transcendentalPadicAlgCl D α _ _ _ (by linear_combination hsum) (by linear_combination hprodImpl)
      detLaw derivationInProof_3 evalEqZero_30 fun h _ _ => hY h
  have t2 : ConstVarSaturationData D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    transcendentalPadicAlgCl D α _ _ _ (by linear_combination hsum) (by linear_combination hprodImpl)
      derivationInProof_3 dX aevalIdentity_36 fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def subringPadicAlgCl_7 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) := {
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp, add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha }

theorem mvPolynomialLeOne_23 {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (subringPadicAlgCl_7 p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (subringPadicAlgCl_7 p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem coeffEqMvPolynomial_24 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem algebraMapNeZero_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) (hα : 1 < ‖α‖) :
    CharZeroMvPolynomialCondition_2 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (mvPolynomialPadicAlgCl_4 p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → CharZeroMvPolynomialCondition_2 (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have transcendentalAlgebraMap_9 := ht.free
  have hdegImpl := ht.deg
  rw [hsY] at hgen transcendentalAlgebraMap_9 hdegImpl
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have key2Impl : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, transcendentalAlgebraMap_9, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (subringPadicAlgCl_7 p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        mvPolynomialPadicAlgCl_4 p := by
      simp [mvPolynomialPadicAlgCl_4]
    rw [← h]
    exact mvPolynomialLeOne_23 _ m
  · show ‖MvPolynomial.constantCoeff (mvPolynomialPadicAlgCl_4 p)‖ < 1
    simp [mvPolynomialPadicAlgCl_4]
  · rw [coeffEqMvPolynomial_24]
    simp [mvPolynomialPadicAlgCl_4]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, key2Impl]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [hdegImpl]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have hAlgebraMapEqPowerSeries : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have h1a : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := transcendentalAlgebraMap_9.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (subringPadicAlgCl_7 p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, h1a⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a := by
        simp [mvPolynomialPadicAlgCl_5]
      rw [← h]
      exact mvPolynomialLeOne_23 _ m
    · have h : MvPolynomial.constantCoeff (mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [mvPolynomialPadicAlgCl_5]
      show ‖MvPolynomial.constantCoeff (mvPolynomialPadicAlgCl_5 (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1a)).trans_lt hca
    · rw [coeffEqMvPolynomial_24]
      simp [mvPolynomialPadicAlgCl_5]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ hAlgebraMapEqPowerSeries
      simp only [mvPolynomialPadicAlgCl_5, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * key2Impl -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, hdegImpl]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ hAlgebraMapEqPowerSeries, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero hAlgebraMapEqPowerSeries) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [mvPolynomialPadicAlgCl_5, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.detLaw, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have e3Impl : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have e4 : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -e3Impl + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at e4
      exact hA e4.symm
    have hZImpl : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination e4
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [hZImpl]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at hdegImpl
    norm_num at hdegImpl

theorem multiplicativeIdentity_29 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem oneStrictBound_74 {γ : Γ} (hl : logLeNatAbs γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [multiplicativeIdentity_29 γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (logLeNatAbs γ, -primrecSucc γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem oneBound_366 {γ : Γ} (ho : primrecSucc γ = 0) (hl : logLeNatAbs γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [multiplicativeIdentity_29 γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem algebraMapBound_38 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => oneStrictBound_74 ?_,
    fun ht => oneBound_366 (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem algebraMapIdentity_489 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.detLaw] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem etaleCoordinatesAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : ConstVarSaturationData D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3), H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α) → H.EtaleCoordinatesCondition_4) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.tosubmoduleInProof_22.SignIdentityWittVectorCondition (Z / algebraMap (PadicAlgCl p) F α) → H.EtaleCoordinatesCondition_4 := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have hAlgebraMapNeMapNeZero_14 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := algebraMapIdentity_489 ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((algebraMapBound_38 H.tosubmoduleInProof_22 a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have hAlgebraMapEqPowerSeries : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := algebraMapBound_38 H.tosubmoduleInProof_22 b ρ
    have hDistStrictBound : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [hDistStrictBound, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.algebraicIndependentIdentity b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem aLtNorm_2 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hAlgebraMapNeZero : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have hl1Impl : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hAlgebraMapNeZero (max_lt hA one_pos)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hn0Impl)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem primrecSuccEqAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have hAlgebraMapNeMapNeZero_3 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ hAlgebraMapNeMapNeZero_3
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) +
        primrecSucc (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ hAdjoinRootIdentity hMapZeroDistinct
    have hCardIdentity_9 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) hAdjoinRootIdentity
    have hNormEqLtOfLeOfLt_6 : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) hAdjoinRootIdentity
    have algebraMapInProof_146 : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hCardIdentity_9
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : IntegralIdentityLogCondition c 0 σ := ⟨Or.inr rfl, algebraMapInProof_146, hMapZeroDistinct, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact hCardIdentity_9⟩
      have h1 := hr σ hadm (by simpa using hNormEqLtOfLeOfLt_6)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hSpaceMvPolynomial : 0 < ‖σ‖ := norm_pos_iff.mpr algebraMapInProof_146
      have hdivImpl : c / (c / σ) = σ := by field_simp
      have hadm : IntegralIdentityLogCondition c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc algebraMapInProof_146, ?_, ?_⟩
        · rw [norm_div, div_lt_one hSpaceMvPolynomial]; exact hCardIdentity_9
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hSpaceMvPolynomial]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [hdivImpl] using hNormEqLtOfLeOfLt_6)
      rw [H.norm] at h1
      simpa [hdivImpl] using h1
  obtain ⟨σ1, h1a, h1b⟩ := aLtNorm_2 (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, h2aImpl, h2b⟩ := aLtNorm_2 (p := p) ‖σ1‖ h1b
  have k1Impl := key σ1 h1a h1b
  have k2Impl := key σ2 (lt_trans h1a h2aImpl) h2b
  have hNormEqLtOfLeOfLt_3 : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) h1a
  have differentiableOnEqExp : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log hNormEqLtOfLeOfLt_3 h2aImpl
  have ho : (primrecSucc (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (primrecSucc (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : primrecSucc (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at k1Impl
  linarith

theorem projEqMultiplicative (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, basePoint, logLeNatAbs, WithZero.unzero_coe]

theorem primrecSuccEqZero_44 (γ : Γ) : primrecSucc (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [primrecSucc]
  · rw [projEqMultiplicative γ h]
    simp [primrecSucc, WithZero.unzero_coe]

theorem quotientCarrierValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    finsuppStrictBound w (p : F) < 1 ∧ (∀ g, primrecSucc (finsuppStrictBound w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, finsuppStrictBound w g = finsuppStrictBound w (algebraMap (PadicAlgCl p) F c)) ∧
    IsHomogeneousSubalgebraCondition p (finsuppStrictBound w) ((HdImpl (ackMembership p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), primrecSucc (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have hG1Impl := h.padicAlgCl_16 (ackMembership p)
  have hw0 : ∀ g, finsuppStrictBound w g = proj (w (some (some (ackMembership p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → primrecSucc (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      logLeNatAbs (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact primrecSuccEqAlgebraMap _ _ _ h.matrixIdentity_579.1 t ht
    · exact primrecSuccEqAlgebraMap _ _ _ h.padicAlgCl_15.1 t ht
    · exact primrecSuccEqAlgebraMap _ _ _ (h.padicAlgCl_16 q).1 t ht
  have hValuationIff : ∀ g g', g ≠ 0 → g' ≠ 0 → logLeNatAbs (w (some (some (ackMembership p))) g) =
      logLeNatAbs (w (some (some (ackMembership p))) g') →
      finsuppStrictBound w g = finsuppStrictBound w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, projEqMultiplicative _ ((Valuation.ne_zero_iff _).mpr hg),
      projEqMultiplicative _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => primrecSuccEqZero_44 _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hpF : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (ackMembership p))) _ hp0).2
    have hNeInProof : w (some (some (ackMembership p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [hpF, hw0, projEqMultiplicative _ hNeInProof,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, ht1Impl, ht2Impl⟩ := hG1Impl.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have ht0Impl : t = 0 := ht2Impl.mpr hg
      simp [hg, ht0Impl]
    · have ht0Impl : t ≠ 0 := fun h0 => hg (ht2Impl.mp h0)
      apply hValuationIff _ _ hg ((map_ne_zero _).mpr ht0Impl)
      rw [ht1Impl, (hconst (some (some (ackMembership p))) t ht0Impl).2]
  · have hA := hG1Impl.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (ackMembership p))) _)
          ≤ proj (w (some (some (ackMembership p))) (p : F) *
            max (w (some (some (ackMembership p))) g) (w (some (some (ackMembership p))) g')) :=
            monotoneProj (hA.add g g')
        _ = _ := by rw [map_mul, monotoneProj.map_max]
    · simp only [hw0]
      calc proj (w (some (some (ackMembership p))) _)
          ≤ proj (w (some (some (ackMembership p))) (p : F) *
            (w (some (some (ackMembership p))) g * w (some (some (ackMembership p))) g')) :=
            monotoneProj (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (ackMembership p))) _)
          ≤ proj (w (some (some (ackMembership p))) (p : F) * w (some (some (ackMembership p))) (p : F)) :=
            monotoneProj hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, primrecSucc]
    · exact (hconst d t ht).1


theorem multiplicativeIdentity_19 (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem multiplicativeEqR_2 (r : ℝ) (k : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_26 (r : ℝ) (k : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [primrecSucc]

theorem mulEqAdd_132 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR_2]

theorem primrecSuccIdentity_93 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, primrecSuccIdentity_26]
  ring

theorem withZeroCoeInvEq (γ : Γ) : logLeNatAbs γ⁻¹ = -logLeNatAbs γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [logLeNatAbs]
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, multiplicativeEqR_2]

theorem powEqMul_80 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact multiplicativeEqR_2 0 0
  | succ n ih =>
    rw [pow_succ, mulEqAdd_132 _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem iffHkWithZero (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ < δ ↔ logLeNatAbs γ < logLeNatAbs δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [primrecSuccIdentity_26] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [multiplicativeEqR_2, multiplicativeEqR_2, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem hkEq (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0)
    (h : logLeNatAbs γ = logLeNatAbs δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  obtain ⟨r', k', rfl⟩ := multiplicativeIdentity_19 δ hδ
  rw [primrecSuccIdentity_26] at h1 h2
  rw [multiplicativeEqR_2, multiplicativeEqR_2] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem projIdentity_16 (γ : Γ) : logLeNatAbs (proj γ) = logLeNatAbs γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [logLeNatAbs]
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  simp [proj, basePoint, logLeNatAbs]

theorem primrecSuccEqZero_50 (γ : Γ) : primrecSucc (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [primrecSucc]
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  simp [proj, basePoint, primrecSucc]

theorem valueEqZero_1358 : logLeNatAbs (1 : Γ) = 0 := multiplicativeEqR_2 0 0

theorem primrecSuccEqZero_116 : primrecSucc (1 : Γ) = 0 := by
  exact primrecSuccIdentity_26 0 0

theorem oneStrictBound_131 (γ : Γ) (hγ : γ ≠ 0) (h : logLeNatAbs γ < 0 ∨ (logLeNatAbs γ = 0 ∧ 0 < primrecSucc γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := multiplicativeIdentity_19 γ hγ
  rw [multiplicativeEqR_2, primrecSuccIdentity_26] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem aIdentity_192 (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem primrecSuccIdentity_146 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : EtaleCoordinates l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, IntegralIdentityLogCondition c 0 (ρ n))
    (hend : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, logLeNatAbs (H.v 0 (ρ n) g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := hend n
    have hNeInProof : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNeInProof))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), hend n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, hend n]

theorem subEqMax_3 {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : logLeNatAbs (v y) ≠ logLeNatAbs (v u)) :
    logLeNatAbs (v (y - u)) = max (logLeNatAbs (v y)) (logLeNatAbs (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (iffHkWithZero _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (iffHkWithZero _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem algebraMapEqLog_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, primrecSucc (v n g) = 0)
    (hk : ∀ n t, logLeNatAbs (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (hk1Impl : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, logLeNatAbs (v n y) = k * (L / (n + 1)))
    (hNeInProof : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, logLeNatAbs (v n g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1))) :
    ∀ t, logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (hNeInProof t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using hNeInProof 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact aIdentity_192 _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      logLeNatAbs (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [subEqMax_3 (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have htposImpl : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff htposImpl).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hNLeAdd : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases hk1Impl with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt htposImpl)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases hk1Impl with rfl | rfl
    · refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff htposImpl.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine aIdentity_192 (logLeNatAbs (w (y - algebraMap (PadicAlgCl p) F t))) (primrecSucc (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hNLeAdd : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases hk1Impl with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem oneStrictBound_132 {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, primrecSucc (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, logLeNatAbs (v n g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (iffHkWithZero _ _ h0 one_ne_zero (hr n g) primrecSuccEqZero_116).mp (hlt n)
    rwa [valueEqZero_1358] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply oneStrictBound_131 _ hw
  rcases lt_trichotomy (logLeNatAbs (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < primrecSucc (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(primrecSucc (w g) : ℝ) * L| / logLeNatAbs (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have hMaxEqMaxLe : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(primrecSucc (w g) : ℝ) * L| < logLeNatAbs (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(primrecSucc (w g) : ℝ) * L| ≤ (primrecSucc (w g) : ℝ) * L := neg_abs_le _
    have h4 : (primrecSucc (w g) : ℝ) * (L / (n + 1)) = (primrecSucc (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (primrecSucc (w g) : ℝ) * L / (n + 1) * (n + 1) = (primrecSucc (w g) : ℝ) * L := by field_simp
    nlinarith

theorem linearCombinationLeTransEq {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (hValueNonneg_21 : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have hSubEqMapSubLe : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have hv0Impl : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hValueNonneg_21
  have hsmImpl : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl hSubEqMapSubLe
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr hv0Impl)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v hsmImpl]

theorem logIdentity_225 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    (ρ : PadicAlgCl p) (h : IntegralIdentityLogCondition c 0 ρ) : logLeNatAbs (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.algebraicIndependentIdentity 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem logIdentity_237 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hk : ∀ t, logLeNatAbs (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (hPowEqPolynomial_2 : logLeNatAbs (v zp) = Real.log ‖ρ‖) (algebraMapInProof_148 : ‖ρ‖ < 1)
    (kInProof : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (hValueNonneg_21 : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    logLeNatAbs (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
  have hLogEqLogNeg : Real.log ‖ρ‖ < 0 := Real.log_neg hDominantModulusEqLtOfLeOfNe algebraMapInProof_148
  have hZpDistinct : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hPowEqPolynomial_2
    have : logLeNatAbs (0 : Γ) = 0 := by simp [logLeNatAbs]
    linarith
  have hValuationEqOne_3 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr hZpDistinct
  have hOneNeZeroIdentity_4 : v zp < 1 := (iffHkWithZero _ _ hValuationEqOne_3 one_ne_zero (hr _)
      primrecSuccEqZero_116).mpr
    (by rw [hPowEqPolynomial_2, valueEqZero_1358]; exact hLogEqLogNeg)
  have hAddEqMapOneAddOfLt : v (1 + zp) = 1 := v.map_one_add_of_lt hOneNeZeroIdentity_4
  have hAckMembershipIdentity_3 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have oneLeExpExp := linearCombinationLeTransEq v η' _ hη hValueNonneg_21 heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have hLogIdentity_68 : logLeNatAbs (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [oneLeExpExp, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, hAddEqMapOneAddOfLt, one_pow, mul_one,
      div_eq_mul_inv, mulEqAdd_132 _ _ hvc (inv_ne_zero hValuationEqOne_3), withZeroCoeInvEq, hk,
          hPowEqPolynomial_2]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, hAddEqMapOneAddOfLt, hAckMembershipIdentity_3, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have hValuationDistinct_36 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr hValueNonneg_21
  have hsum := congrArg logLeNatAbs hs'
  rw [mulEqAdd_132 _ _ hvs hValuationDistinct_36, valueEqZero_1358, hLogIdentity_68] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, hAddEqMapOneAddOfLt, hAckMembershipIdentity_3, mul_one, mul_one] at this
  rw [this]; exact hOneNeZeroIdentity_4

theorem algebraMapEqLog_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, logLeNatAbs (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, logLeNatAbs (v n g) = logLeNatAbs (w g) + primrecSucc (w g) * (L / (n + 1))) :
    ∀ t, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [logLeNatAbs]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact aIdentity_192 (logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)))
    (primrecSucc (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem logIdentity_234 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, logLeNatAbs (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (hNeInProof : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (hValueNonneg_21 : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    logLeNatAbs (w η) = Real.log ‖c‖ := by
  have oneLeExpExp := linearCombinationLeTransEq w η _ hη hValueNonneg_21 heq
  have hs0 : s ≠ 0 := by simpa using hNeInProof 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have hAddDistinct_25 : 1 + s ≠ 0 := by rw [h1s]; exact hNeInProof _
  have hls : logLeNatAbs (w s) = 0 := by simpa using hS 0
  have hAddIdentity_198 : logLeNatAbs (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have hAddNeValuation : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr hAddDistinct_25
  rw [oneLeExpExp, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    mulEqAdd_132 _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ hAddNeValuation),
    mulEqAdd_132 _ _ hvc (inv_ne_zero hws), withZeroCoeInvEq,
    powEqMul_80 _ hAddNeValuation, hC, hls, hAddIdentity_198]
  ring

theorem maxIdentity_153 {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem algebraMapIdentity_441 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem algebraMapIdentity_398 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem valueEqZero_1252 : logLeNatAbs (1 : Γ) = 0 :=
  show logLeNatAbs ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    multiplicativeEqR_2 0 0

theorem primrecSuccEqZero_69 : primrecSucc (1 : Γ) = 0 := by
  have h := primrecSuccIdentity_26 0 0
  rw [neg_zero] at h
  exact h

theorem oneBound_421 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (x : F) (h : logLeNatAbs (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (iffHkWithZero 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    primrecSuccEqZero_69 (hr x)).mp hc
  rw [valueEqZero_1252] at h'
  linarith

theorem oneStrictBound_48 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (x : F) (h : logLeNatAbs (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (iffHkWithZero (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    primrecSuccEqZero_69).mpr (by rw [valueEqZero_1252]; exact h)

theorem valuationNeZeroIffEq_6 {F : Type} [Field F] (inlEqZero inrEqOne : Valuation F Γ)
    (hr1 : ∀ g, primrecSucc (inlEqZero g) = 0) (hr2Impl : ∀ g, primrecSucc (inrEqOne g) = 0) (x : F)
    (h : logLeNatAbs (inlEqZero x) = logLeNatAbs (inrEqOne x)) : inlEqZero x = inrEqOne x := by
  by_cases hx : x = 0
  · simp [hx]
  exact hkEq _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (hr2Impl x) h

theorem polynomialIdentity_126 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (inlEqZero inrEqOne : Valuation F Γ)
    (hk : ∀ t, inlEqZero (algebraMap (PadicAlgCl p) F t) = inrEqOne (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, inlEqZero (s - algebraMap (PadicAlgCl p) F t) = inrEqOne (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : inlEqZero (Polynomial.aeval s P) = inrEqOne (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem intermediateFieldMemAdjoinSimpleEq {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (inlEqZero inrEqOne : Valuation F Γ)
    (hk : ∀ t, inlEqZero (algebraMap (PadicAlgCl p) F t) = inrEqOne (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, inlEqZero (s - algebraMap (PadicAlgCl p) F t) = inrEqOne (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : inlEqZero g = inrEqOne g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, polynomialIdentity_126 s inlEqZero inrEqOne hk hs r,
    polynomialIdentity_126 s inlEqZero inrEqOne hk hs q]

def padicAlgCl_20 {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * padicAlgCl_20 a n ^ 2 - padicAlgCl_20 a n ^ 3

theorem sMembership_57 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : padicAlgCl_20 a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem powBoundInProof_971 (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem powBoundInProof_1000 {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem prodBound_45 {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (powBoundInProof_1000 ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem mvPolynomialBound_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (prodBound_45 ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem mvPolynomialMemS_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem powBoundInProof_1753 {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (oneLeExpExp : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (padicAlgCl_20 a n) ≤ ω η ∧ ω (η - padicAlgCl_20 a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact powBoundInProof_971 _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (powBoundInProof_971 _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -oneLeExpExp
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [padicAlgCl_20, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le, le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := padicAlgCl_20 a n with he
    have hitImpl : padicAlgCl_20 a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [hitImpl]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination oneLeExpExp
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have lamInProof_91 : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have hSqrtEqSqrtNonneg : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (powBoundInProof_971 _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (hSqrtEqSqrtNonneg η le_rfl) lamInProof_91) (hSqrtEqSqrtNonneg e ih1)

theorem powStrictBound_52 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (x z : F) (hx : logLeNatAbs (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have hzzImpl : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr hzzImpl
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (logLeNatAbs (ω z) / logLeNatAbs (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, iffHkWithZero _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    hzzImpl (hr _) (hr _), ω.map_pow, powEqMul_80 _ hxz]
  have hNBound_4 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : logLeNatAbs (ω z) / logLeNatAbs (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem algebraMapBound_37 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (hk : ∀ t, logLeNatAbs (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, logLeNatAbs (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : logLeNatAbs (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact transcendentalAlgebraMap_9 (isAlgebraic_zero)
  have heightLeFinrank : logLeNatAbs (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := hkEq _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) primrecSuccEqZero_69 (by rw [heightLeFinrank, valueEqZero_1252])
  have hk1Impl : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    oneBound_421 ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, hk1Impl, ?_, (oneStrictBound_48 ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact hk1Impl c hc.le

theorem mvPolynomialLePow_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) s)
    (oneLeExpExp : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, primrecSucc (ω g) = 0) (hk : ∀ t, logLeNatAbs (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, logLeNatAbs (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : logLeNatAbs (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        padicAlgCl_20 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, hk1Impl, hcs, hη⟩ := algebraMapBound_37 hc transcendentalAlgebraMap_9 ω hr hk hs he
  obtain ⟨hPowEqHmono, hPowBound_178⟩ := powBoundInProof_1753 ω _ η oneLeExpExp hη N
  apply mvPolynomialBound_33 ω hk1Impl M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hPowEqHmono.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using hPowBound_178

theorem algebraMapPadicAlgClEq_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (transcendentalAlgebraMap_9 : Transcendental (PadicAlgCl p) s)
    (oneLeExpExp : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (padicAlgCl_22 : SubElimCondition s c η) (inlEqZero inrEqOne : Valuation F Γ)
    (hr1 : ∀ g, primrecSucc (inlEqZero g) = 0) (hk1Impl : ∀ t, logLeNatAbs (inlEqZero (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, logLeNatAbs (inlEqZero (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : logLeNatAbs (inlEqZero η) < 0)
    (hr2Impl : ∀ g, primrecSucc (inrEqOne g) = 0) (hk2Impl : ∀ t, logLeNatAbs (inrEqOne (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs2Impl : ∀ t, logLeNatAbs (inrEqOne (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he2Impl : logLeNatAbs (inrEqOne η) < 0) :
    ∀ g, inlEqZero g = inrEqOne g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, inlEqZero (algebraMap (PadicAlgCl p) F t) = inrEqOne (algebraMap (PadicAlgCl p) F t) :=
    fun t => valuationNeZeroIffEq_6 inlEqZero inrEqOne hr1 hr2Impl _ (by rw [hk1Impl, hk2Impl])
  have hs : ∀ t, inlEqZero (s - algebraMap (PadicAlgCl p) F t) = inrEqOne (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => valuationNeZeroIffEq_6 inlEqZero inrEqOne hr1 hr2Impl _ (by rw [hs1, hs2Impl])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := padicAlgCl_22 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => transcendentalAlgebraMap_9 ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => transcendentalAlgebraMap_9 ⟨Q, hQ, h⟩
  have hNeInProof : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact hNeInProof hAB
  have hordle : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact hNeInProof hAB
  have hgeqImpl : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have hSMembership_2 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have hAlgebraMapIdentity_161 : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) hSMembership_2
  have hIsRatBound : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem hAlgebraMapIdentity_161 (pow_mem (add_mem (one_mem _) hSMembership_2) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → inlEqZero (MvPolynomial.aeval x M) = inrEqOne (MvPolynomial.aeval x M) := by
    intro M hM hAevalEqZero
    obtain ⟨submoduleMatrix, hN1⟩ := powStrictBound_52 inlEqZero hr1 η _ he1 hAevalEqZero
    obtain ⟨N2, hN2⟩ := powStrictBound_52 inrEqOne hr2Impl η _ he2Impl hAevalEqZero
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      padicAlgCl_20 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max submoduleMatrix N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply mvPolynomialMemS_3
      intro i
      fin_cases i
      · simpa [hy] using hSMembership_2
      · simpa [hy] using hAlgebraMapIdentity_161
      · simpa [hy] using sMembership_57 _ _ hIsRatBound (max submoduleMatrix N2)
    have c1 := mvPolynomialLePow_15 hc transcendentalAlgebraMap_9 oneLeExpExp inlEqZero hr1 hk1Impl hs1 he1 M hM (max submoduleMatrix N2)
    have c2 := mvPolynomialLePow_15 hc transcendentalAlgebraMap_9 oneLeExpExp inrEqOne hr2Impl hk2Impl hs2Impl he2Impl M hM (max submoduleMatrix N2)
    have e1 : inlEqZero (MvPolynomial.aeval y M) = inlEqZero (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact inlEqZero.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : inrEqOne (MvPolynomial.aeval y M) = inrEqOne (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact inrEqOne.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact intermediateFieldMemAdjoinSimpleEq s inlEqZero inrEqOne hk hs _ hyS
  rw [hgeqImpl, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB hordle, polynomialIdentity_126 s inlEqZero inrEqOne hk hs P,
    polynomialIdentity_126 s inlEqZero inrEqOne hk hs Q]

theorem quotientCarrierValuation_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {etaleCoordinates_18 : EtaleCoordinates l D (X / Y) (α⁻¹ ^ 3)} {etaleCoordinates_19 : EtaleCoordinates l D zp (α⁻¹ ^ 3)}
    {HdImpl : ∀ q : QuotientCarrier_2 p, EtaleCoordinates l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (QuotientCarrier_2 p)) → Valuation F Γ} (h : LiftCondition_17 α X Y Z zp etaleCoordinates_18 etaleCoordinates_19 HdImpl w) :
    ∀ d g, logLeNatAbs (w d g) = logLeNatAbs (finsuppStrictBound w g) := by
  intro d g
  have hB := algebraMapNeZero_34 h.triImpl h.factorialBound
  have hBLtP := algebraMapNeZero_34 h.padicAlgCl_19 h.factorialBound
  have hα0 : α ≠ 0 := by rintro rfl; have := h.factorialBound; rw [norm_zero] at this; linarith
  have hClosedBallMembership : X ≠ 0 := by intro h0; have := h.triImpl.prod; rw [h0] at this; simp at this
  have hY0Impl : Y ≠ 0 := by intro h0; have := h.triImpl.prod; rw [h0] at this; simp at this
  have hZ0 : Z ≠ 0 := by intro h0; have := h.triImpl.prod; rw [h0] at this; simp at this
  have hAlgebraMapNeMapNeZero_14 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.factorialBound
  have hEPos : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg hEPos he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have hRingHomIdentity_6 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have hValueNeZero : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have primrecSuccPolynomial : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [hRingHomIdentity_6 n]; exact he1)
  have hNormEqPadicAlgCl : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← hRingHomIdentity_6 n]; exact pow_le_of_le_one (norm_nonneg _) (primrecSuccPolynomial n).le (Nat.succ_ne_zero n)
  have hLogIdentity_322 : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (hRingHomIdentity_6 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hEPos he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have hPowIdentity_621 : ∀ n, IntegralIdentityLogCondition (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, hValueNeZero n, primrecSuccPolynomial n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (hNormEqPadicAlgCl n)⟩
  have hPadicAlgClIdentity_3 : ∀ n, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, hValueNeZero n, primrecSuccPolynomial n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (hValueNeZero n)⟩
  have hPowIdentity_410 : ∀ n, IntegralIdentityLogCondition (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (hValueNeZero n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hValueNeZero n))]; exact lt_of_lt_of_le hc3 (hNormEqPadicAlgCl n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (hValueNeZero n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [primrecSuccPolynomial n]
  have gAImpl := primrecSuccIdentity_146 etaleCoordinates_18 true (w none) h.matrixIdentity_579.1 π _ hL hPowIdentity_621
    (fun n => by simpa using hLogIdentity_322 n)
  have explicitBounds_11 := fun q => primrecSuccIdentity_146 (HdImpl q) true (w (some (some q))) (h.padicAlgCl_16 q).1 π _ hL
    hPadicAlgClIdentity_3 (fun n => by simpa using hLogIdentity_322 n)
  have constInProof_2 := primrecSuccIdentity_146 etaleCoordinates_19 false (w (some none)) h.padicAlgCl_15.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL hPowIdentity_410 (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact hLogIdentity_322 n)
  have transcendentalAlgebraMap_9 := hB.1.free
  have hNeInProof : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply transcendentalAlgebraMap_9; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have hValueNonneg_21 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hZ0 hAlgebraMapNeMapNeZero_14
  have oneLeExpExp : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, logLeNatAbs (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, logLeNatAbs (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨algebraMapEqLog_9 (fun n => etaleCoordinates_18.v 0 (π n)) _ _ hL (fun n t => etaleCoordinates_18.norm 0 (π n)
        t) gAImpl,
        algebraMapEqLog_6 (fun n => etaleCoordinates_18.v 0 (π n)) _ _ hL (fun n g => etaleCoordinates_18.real 0 (π n) g)
          (fun n t => etaleCoordinates_18.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (logIdentity_225 etaleCoordinates_18.tosubmoduleInProof_22 (π n) (hPowIdentity_621 n)).trans
                         (hLogIdentity_322 n))
          hNeInProof gAImpl, ?_⟩
      obtain ⟨N, hN⟩ := gAImpl _ hValueNonneg_21
      exact oneStrictBound_132 (fun n => etaleCoordinates_18.v 0 (π n)) _ _ hL (fun n g => etaleCoordinates_18.real 0 (π n) g) _
        hValueNonneg_21 N hN (fun n => h.algebraMapPadicAlgCl_3.small 0 (π n) (hPowIdentity_621 n))
    · have hbasisInr := hBLtP.1.root
      simp only [mvPolynomialPadicAlgCl_4, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hbasisInr
      rw [← h.residueIdentityEqPow, ← map_pow] at hbasisInr
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hY0Impl hAlgebraMapNeMapNeZero_14
      have hsum := h.triImpl.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.residueIdentityEqPow]; exact algebraMapIdentity_441 X Y Z α hClosedBallMembership hY0Impl hAlgebraMapNeMapNeZero_14 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.residueIdentityEqPow]; exact algebraMapIdentity_398 X Y Z α hClosedBallMembership hAlgebraMapNeMapNeZero_14 hsum
      have hinImpl := fun n : ℕ => logIdentity_237 (etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) (etaleCoordinates_19.real 0 _)
        (etaleCoordinates_19.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (logIdentity_225 etaleCoordinates_19.tosubmoduleInProof_22 _ (hPowIdentity_410 n)) (hPowIdentity_410 n).2.2.1 (hPowIdentity_410 n).2.1 hc0
        (h.algebraMapPadicAlgCl_6.small 0 _ (hPowIdentity_410 n)) hY' hbasisInr hs hζ
      have hy : ∀ n : ℕ, logLeNatAbs (etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(hinImpl n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (hValueNeZero
            n)),
          hLogIdentity_322]
        ring
      refine ⟨algebraMapEqLog_9 (fun n => etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => etaleCoordinates_19.norm 0 _ t) constInProof_2,
        algebraMapEqLog_6 (fun n => etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => etaleCoordinates_19.real 0 _
            g)
          (fun n t => etaleCoordinates_19.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy hNeInProof constInProof_2, ?_⟩
      obtain ⟨N, hN⟩ := constInProof_2 _ hValueNonneg_21
      exact oneStrictBound_132 (fun n => etaleCoordinates_19.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => etaleCoordinates_19.real
          0 _ g) _
        hValueNonneg_21 N hN (fun n => (hinImpl n).2)
    · have hy : ∀ n : ℕ, logLeNatAbs ((HdImpl q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (logIdentity_225 (HdImpl q).tosubmoduleInProof_22 (π n) (hPadicAlgClIdentity_3 n)).trans (hLogIdentity_322 n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact hNeInProof _
      have hS := algebraMapEqLog_6 (fun n => (HdImpl q).v 0 (π n)) _ _ hL
        (fun n g => (HdImpl q).real 0 (π n) g) (fun n t => (HdImpl q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (explicitBounds_11 q)
      refine ⟨algebraMapEqLog_9 (fun n => (HdImpl q).v 0 (π n)) _ _ hL (fun n t => (HdImpl q).norm 0 (π
          n) t)
        (explicitBounds_11 q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, maxIdentity_153 _ _ (repEqOne_2 q)]
      · obtain ⟨N, hN⟩ := explicitBounds_11 q _ hValueNonneg_21
        exact oneStrictBound_132 (fun n => (HdImpl q).v 0 (π n)) _ _ hL (fun n g => (HdImpl q).real 0 (π
            n) g) _
          hValueNonneg_21 N hN (fun n => (h.algebraMapPadicAlgCl_9 q).small 0 (π n) (hPadicAlgClIdentity_3 n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have log_proj (v : Valuation F Γ) (x : F) :
      logLeNatAbs (v.map ⟨proj, monotoneProj⟩ x) = logLeNatAbs (v x) :=
    projIdentity_16 (v x)
  have nice : ∀ d, (∀ g, primrecSucc ((w d).map ⟨proj, monotoneProj⟩ g) = 0) ∧
      (∀ t, logLeNatAbs ((w d).map ⟨proj, monotoneProj⟩ (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, logLeNatAbs ((w d).map ⟨proj, monotoneProj⟩ (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      logLeNatAbs ((w d).map ⟨proj, monotoneProj⟩ (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact primrecSuccEqZero_50 _,
      fun t => by rw [log_proj]; exact hC t,
      fun t => by rw [log_proj]; exact hS t, ?_⟩
    rw [log_proj,
      logIdentity_234 (w d) _ _ _ hc0 hC hS hNeInProof hE hValueNonneg_21 oneLeExpExp]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, a4Impl⟩ := nice d
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := nice (some (some (ackMembership p)))
  have e := congrArg logLeNatAbs (algebraMapPadicAlgClEq_2 hc transcendentalAlgebraMap_9 oneLeExpExp h.algebraMapPadicAlgCl_4 _ _ a1 a2 a3 a4Impl b1Impl b2Impl b3Impl b4Impl g)
  rw [log_proj, log_proj] at e
  rw [show finsuppStrictBound w g = proj (w (some (some (ackMembership p))) g) from rfl, projIdentity_16]
  exact e

def multiplicativeOfAdd_6 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem rIdentity_24 (r : ℝ) : logLeNatAbs (multiplicativeOfAdd_6 r) = r := by
  simp [logLeNatAbs, multiplicativeOfAdd_6]

theorem valueNeZero_671 (r : ℝ) : multiplicativeOfAdd_6 r ≠ 0 := WithZero.coe_ne_zero

theorem aIdentity_137 {a : Γ} (ha : a ≠ 0) (h : primrecSucc a = 0) :
    a = multiplicativeOfAdd_6 (logLeNatAbs a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [primrecSucc, logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold multiplicativeOfAdd_6
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem iffUnfoldWithZero_11 {r s : ℝ} : multiplicativeOfAdd_6 r ≤ multiplicativeOfAdd_6 s ↔ r ≤ s := by
  unfold multiplicativeOfAdd_6
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem iffLtIffNotGe_3 {r s : ℝ} : multiplicativeOfAdd_6 r < multiplicativeOfAdd_6 s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, iffUnfoldWithZero_11]

theorem oneIdentity_225 : multiplicativeOfAdd_6 0 = 1 := rfl

theorem projIdentity_20 {a : Γ} (ha : a ≠ 0) : proj a = multiplicativeOfAdd_6 (logLeNatAbs a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, basePoint, logLeNatAbs, multiplicativeOfAdd_6]

theorem projIdentity_28 (a : Γ) : logLeNatAbs (proj a) = logLeNatAbs a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [projIdentity_20 ha, rIdentity_24]

theorem primrecSuccEqZero_23 (a : Γ) : primrecSucc (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [primrecSucc]
  · rw [projIdentity_20 ha]; simp [primrecSucc, multiplicativeOfAdd_6]

theorem normDistinct_6 (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hn0Impl)]; exact_mod_cast hn0Impl)
  have hLeTransIdentity_4 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hLeTransIdentity_4]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow hn0Impl] at hLeTransIdentity_4
    exact hpn hLeTransIdentity_4.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem padicAlgCl_12 {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem algebraMapEqLog_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = multiplicativeOfAdd_6 (Real.log ‖t‖) := by
  rw [← hlg t]
  exact aIdentity_137 ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (subgroupZMod_3 _)

theorem algebraMapBound_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (subgroupZMod_3 : ∀ g, primrecSucc (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, logLeNatAbs (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [algebraMapEqLog_5 subgroupZMod_3 hlg hs, algebraMapEqLog_5 subgroupZMod_3 hlg ht, iffUnfoldWithZero_11]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem bBound_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : EtaleCoordinates l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ → logLeNatAbs (H.v 0 ρ g) ≤ B) : logLeNatAbs (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (primrecSucc (W g) : ℝ)
  set ε : ℝ := (logLeNatAbs (W g) - B) / (|k| + 1) with hPowIdentity_24
  have hk1Impl : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hk1Impl
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hρr⟩ := normDistinct_6 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : IntegralIdentityLogCondition (0 : PadicAlgCl p) 0 ρ := padicAlgCl_12 kInProof algebraMapInProof_148
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 kInProof) algebraMapInProof_148
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 kInProof)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < logLeNatAbs (W g) - B := by
    rw [hPowIdentity_24, mul_div_assoc', div_lt_iff₀ hk1Impl]
    nlinarith [abs_nonneg k]
  linarith
end CyclicRatioAtlas
end Arithmetic.PadicValuationGraphs
end
end
