import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

section Helpers

private lemma part1 (p : ℕ) [Fact (Nat.Prime p)] :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 1 + (p : ℤ)]]
    let P : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of ![![1, -((p : ℚ)⁻¹)], ![0, (p : ℚ)⁻¹]]
    let Pinv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, (p : ℚ)]]
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1 + (p : ℤ)]]
    Pinv * P = 1 ∧ P * Pinv = 1 ∧
    Pinv * (A.map (Int.castRingHom ℚ)) * P = B.map (Int.castRingHom ℚ) ∧
    A.map (Int.castRingHom (ZMod p)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧
    let Bmod : Matrix (Fin 2) (Fin 2) (ZMod p) := B.map (Int.castRingHom (ZMod p))
    Bmod = Matrix.of ![![1, 1], ![0, 1]] ∧
    Bmod ≠ 1 ∧ (Bmod - 1) ^ 2 = 0 := by
  dsimp only
  have hp : Nat.Prime p := Fact.out
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hBmod :
      (Matrix.of ![![1, 1], ![0, 1 + (p : ℤ)]]).map (Int.castRingHom (ZMod p)) =
        Matrix.of ![![1, 1], ![0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_, hBmod, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hpq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hpq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · field_simp [hpq]
      ring
    · field_simp [hpq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [hBmod]
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp at h01
  · rw [hBmod, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma trace_exists_ne_zero (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k] :
    ∃ t : k, Algebra.trace (ZMod p) k t ≠ 0 := by
  have hnd := (traceForm_nondegenerate (ZMod p) k).1 (1 : k)
  by_contra h
  push Not at h
  have h1 : (1 : k) = 0 := hnd fun y => by
    rw [Algebra.traceForm_apply, one_mul]
    exact h y
  exact one_ne_zero h1

private lemma trace_mul_eq_zero_imp (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k]
    {a : k} (ha : ∀ b : k, Algebra.trace (ZMod p) k (b * a) = 0) : a = 0 := by
  obtain ⟨t, ht⟩ := trace_exists_ne_zero p k
  by_contra hne
  have h0 := ha (t * a⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h0
  exact ht h0

private lemma symp_det_neg_one_lagrangian (p : ℕ) [Fact (Nat.Prime p)]
    (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k]
    (c : k) (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) k) (hdet : M.det = -1) :
    let V := Fin 2 → k
    let e : V → V → ZMod p := fun x y =>
      Algebra.trace (ZMod p) k (c * (x 0 * y 1 - x 1 * y 0))
    let E : (V × V) → (V × V) → ZMod p := fun a b => e a.1 b.1 + e a.2 b.2
    let Γ : Set (V × V) := {z : V × V | z.2 = M.mulVec z.1}
    ∀ z : V × V, (∀ w ∈ Γ, E w z = 0) ↔ z ∈ Γ := by
  intro V e E Γ z
  have hdet_mulVec : ∀ x y : V,
      M.mulVec x 0 * M.mulVec y 1 - M.mulVec x 1 * M.mulVec y 0 =
        -(x 0 * y 1 - x 1 * y 0) := by
    intro x y
    have hcalc : M.mulVec x 0 * M.mulVec y 1 - M.mulVec x 1 * M.mulVec y 0 =
        M.det * (x 0 * y 1 - x 1 * y 0) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    rw [hcalc, hdet]
    ring
  have he_M : ∀ x y : V, e (M.mulVec x) (M.mulVec y) = -e x y := by
    intro x y
    dsimp only [e]
    rw [hdet_mulVec, mul_neg, map_neg]
  have hunit : IsUnit M.det := by
    rw [hdet]
    exact isUnit_one.neg
  have hMM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hE_eq : ∀ x : V, E (x, M.mulVec x) z = e x (z.1 - M⁻¹.mulVec z.2) := by
    intro x
    have hMz : M.mulVec (M⁻¹.mulVec z.2) = z.2 := by
      rw [Matrix.mulVec_mulVec, hMM', Matrix.one_mulVec]
    dsimp only [E]
    conv_lhs => rw [← hMz]
    rw [he_M]
    dsimp only [e]
    rw [← sub_eq_add_neg, ← map_sub]
    congr 1
    change c * (x 0 * z.1 1 - x 1 * z.1 0) -
        c * (x 0 * M⁻¹.mulVec z.2 1 - x 1 * M⁻¹.mulVec z.2 0) =
      c * (x 0 * (z.1 1 - M⁻¹.mulVec z.2 1) - x 1 * (z.1 0 - M⁻¹.mulVec z.2 0))
    ring
  constructor
  · intro hz
    have hperp : ∀ x : V, e x (z.1 - M⁻¹.mulVec z.2) = 0 := by
      intro x
      rw [← hE_eq x]
      exact hz (x, M.mulVec x) rfl
    set d : V := z.1 - M⁻¹.mulVec z.2
    have hd0 : d 0 = 0 := by
      apply trace_mul_eq_zero_imp p k
      intro b
      have h := hperp ![0, -(b * c⁻¹)]
      dsimp only [e] at h
      have harg : c * ((![0, -(b * c⁻¹)] : V) 0 * d 1 - (![0, -(b * c⁻¹)] : V) 1 * d 0) =
          b * d 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hc]
        ring
      rwa [harg] at h
    have hd1 : d 1 = 0 := by
      apply trace_mul_eq_zero_imp p k
      intro b
      have h := hperp ![b * c⁻¹, 0]
      dsimp only [e] at h
      have harg : c * ((![b * c⁻¹, 0] : V) 0 * d 1 - (![b * c⁻¹, 0] : V) 1 * d 0) =
          b * d 1 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hc]
        ring
      rwa [harg] at h
    have hd : d = 0 := by
      ext i
      fin_cases i
      · exact hd0
      · exact hd1
    have hzeq : z.1 = M⁻¹.mulVec z.2 := sub_eq_zero.mp hd
    change z.2 = M.mulVec z.1
    rw [hzeq, Matrix.mulVec_mulVec, hMM', Matrix.one_mulVec]
  · intro hz w hw
    change w.2 = M.mulVec w.1 at hw
    change z.2 = M.mulVec z.1 at hz
    have hweq : w = (w.1, M.mulVec w.1) := Prod.ext rfl hw
    rw [hweq, hE_eq, hz, Matrix.mulVec_mulVec, hM'M, Matrix.one_mulVec, sub_self]
    change Algebra.trace (ZMod p) k (c * (w.1 0 * 0 - w.1 1 * 0)) = 0
    simp

private lemma nonsplit_card_norm_neg_one
    (k : Type) [Field k] [Fintype k]
    (k₂ : Type) [Field k₂] [Fintype k₂] [Algebra k k₂] [Fintype k₂ˣ]
    (hdim : Module.finrank k k₂ = 2)
    (dec : DecidablePred (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1)) :
    @Finset.card k₂ˣ (@Finset.filter k₂ˣ (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1) dec
      Finset.univ) = Fintype.card k + 1 := by
  let φ : k₂ˣ →* kˣ := Units.map (Algebra.norm k (S := k₂))
  have hsurj : Function.Surjective φ := FiniteField.unitsMap_norm_surjective k k₂
  obtain ⟨β₀, hβ₀⟩ := hsurj (-1)
  set S : Finset k₂ˣ :=
    @Finset.filter k₂ˣ (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1) dec Finset.univ
  have hmemS : ∀ β : k₂ˣ, β ∈ S ↔ φ β = -1 := by
    intro β
    simp [S, φ, Units.ext_iff]
  have heq_card : Nat.card S = Nat.card φ.ker := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun v => ⟨β₀⁻¹ * v.1, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hβ₀, (hmemS v.1).mp v.2]
          simp⟩
        invFun := fun u => ⟨β₀ * u.1, (hmemS _).mpr (by
          rw [map_mul, hβ₀, MonoidHom.mem_ker.mp u.2, mul_one])⟩
        left_inv := fun v => Subtype.ext (mul_inv_cancel_left β₀ v.1)
        right_inv := fun u => Subtype.ext (inv_mul_cancel_left β₀ u.1) }
  have hquot : Nat.card (k₂ˣ ⧸ φ.ker) = Nat.card kˣ :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hlag : Nat.card k₂ˣ = Nat.card kˣ * Nat.card φ.ker := by
    rw [← hquot, mul_comm]
    simpa [Subgroup.index_eq_card] using (Subgroup.card_mul_index φ.ker).symm
  have hcard_k2 : Nat.card k₂ = (Nat.card k) ^ 2 := by
    rw [← hdim]
    exact Module.natCard_eq_pow_finrank
  have hq_gt : 1 < Nat.card k := Finite.one_lt_card
  have hcard_S : S.card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hprod : (Nat.card k - 1) * S.card = (Nat.card k - 1) * (Nat.card k + 1) := by
    rw [hcard_S, heq_card]
    have h1 : (Nat.card k - 1) * Nat.card φ.ker = Nat.card k₂ˣ := by
      rw [hlag, Nat.card_units]
    rw [h1, Nat.card_units, hcard_k2]
    have hq1 : 1 ≤ Nat.card k := Nat.le_of_lt hq_gt
    zify [hq1, Nat.one_le_pow 2 (Nat.card k) (Nat.zero_lt_of_lt hq_gt)]
    ring
  have hpos : 0 < Nat.card k - 1 := Nat.sub_pos_of_lt hq_gt
  have hres := Nat.eq_of_mul_eq_mul_left hpos hprod
  rw [Fintype.card_eq_nat_card]
  exact hres

private lemma part2 (p : ℕ) [Fact (Nat.Prime p)] (_hp2 : p ≠ 2)
    (k : Type) [Field k] [Fintype k] [Fintype kˣ] [Algebra (ZMod p) k] (c : k) (hc : c ≠ 0) :
    let V := Fin 2 → k
    let e : V → V → ZMod p := fun x y =>
      Algebra.trace (ZMod p) k (c * (x 0 * y 1 - x 1 * y 0))
    let E : (V × V) → (V × V) → ZMod p := fun a b => e a.1 b.1 + e a.2 b.2
    (∀ x : V, e x x = 0) ∧
    (∀ x : V, (∀ y : V, e x y = 0) → x = 0) ∧
    (∀ v : V, v ≠ 0 →
      let L : Set V := {x : V | ∃ a : k, x = a • v}
      (∀ x ∈ L, ∀ y ∈ L, e x y = 0) ∧
      (∀ w : V, (∀ x ∈ L, e x w = 0) ↔ w ∈ L)) ∧
    (let splitMap : kˣ → Matrix (Fin 2) (Fin 2) k := fun u =>
      Matrix.of ![![(u : k), 0], ![0, -((u⁻¹ : kˣ) : k)]]
     let splitGraph : kˣ → Set (V × V) := fun u =>
      {z : V × V | z.2 = (splitMap u).mulVec z.1}
     Fintype.card kˣ = Fintype.card k - 1 ∧
     Function.Injective splitGraph ∧
     ∀ u : kˣ,
       Matrix.det (splitMap u) = -1 ∧
       (∀ a d : k,
         splitMap u * Matrix.of ![![a, 0], ![0, d]] =
         Matrix.of ![![a, 0], ![0, d]] * splitMap u) ∧
       (∀ z : V × V, (∀ w ∈ splitGraph u, E w z = 0) ↔ z ∈ splitGraph u)) ∧
    (∀ (k₂ : Type) [Field k₂] [Fintype k₂] [Algebra k k₂] [Fintype k₂ˣ]
      (dec : DecidablePred (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1)),
      Module.finrank k k₂ = 2 →
      let S : Finset k₂ˣ :=
        @Finset.filter k₂ˣ (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1) dec Finset.univ
      S.card = Fintype.card k + 1 ∧
      ∀ (e₂ : k₂ ≃ₗ[k] V),
        let mulLin : k₂ → (V →ₗ[k] V) := fun γ =>
          e₂.toLinearMap.comp ((Algebra.lmul k k₂ γ).comp e₂.symm.toLinearMap)
        let nsGraph : k₂ˣ → Set (V × V) := fun β =>
          {z : V × V | z.2 = mulLin (β : k₂) z.1}
        Function.Injective nsGraph ∧
        ∀ β ∈ S,
          LinearMap.det (mulLin (β : k₂)) = -1 ∧
          (∀ γ : k₂, (mulLin (β : k₂)).comp (mulLin γ) = (mulLin γ).comp (mulLin (β : k₂))) ∧
          (∀ z : V × V, (∀ w ∈ nsGraph β, E w z = 0) ↔ z ∈ nsGraph β)) := by
  dsimp only
  set V := Fin 2 → k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [mul_comm (x 1) (x 0), sub_self, mul_zero, map_zero]
  · intro x hx
    have hx0 : x 0 = 0 := by
      apply trace_mul_eq_zero_imp p k
      intro b
      have h := hx ![0, b * c⁻¹]
      have harg : c * (x 0 * (![0, b * c⁻¹] : V) 1 - x 1 * (![0, b * c⁻¹] : V) 0) =
          b * x 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hc]
        ring
      rwa [harg] at h
    have hx1 : x 1 = 0 := by
      apply trace_mul_eq_zero_imp p k
      intro b
      have h := hx ![-(b * c⁻¹), 0]
      have harg : c * (x 0 * (![-(b * c⁻¹), 0] : V) 1 - x 1 * (![-(b * c⁻¹), 0] : V) 0) =
          b * x 1 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hc]
        ring
      rwa [harg] at h
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · intro v hv
    constructor
    · rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
      have hzero : (a • v) 0 * (b • v) 1 - (a • v) 1 * (b • v) 0 = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hzero, mul_zero, map_zero]
    · intro w
      constructor
      · intro hw
        have hdet0 : v 0 * w 1 - v 1 * w 0 = 0 := by
          apply trace_mul_eq_zero_imp p k
          intro b
          have h := hw ((b * c⁻¹) • v) ⟨b * c⁻¹, rfl⟩
          have harg : c * (((b * c⁻¹) • v) 0 * w 1 - ((b * c⁻¹) • v) 1 * w 0) =
              b * (v 0 * w 1 - v 1 * w 0) := by
            simp only [Pi.smul_apply, smul_eq_mul]
            field_simp [hc]
          rwa [harg] at h
        by_cases hv0 : v 0 ≠ 0
        · refine ⟨w 0 * (v 0)⁻¹, ?_⟩
          ext i
          fin_cases i
          · change w 0 = (w 0 * (v 0)⁻¹) * v 0
            field_simp [hv0]
          · change w 1 = (w 0 * (v 0)⁻¹) * v 1
            have h1 : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hdet0
            field_simp [hv0]
            linear_combination h1
        · push Not at hv0
          have hv1 : v 1 ≠ 0 := by
            intro hv1
            apply hv
            ext i
            fin_cases i
            · exact hv0
            · exact hv1
          refine ⟨w 1 * (v 1)⁻¹, ?_⟩
          ext i
          fin_cases i
          · change w 0 = (w 1 * (v 1)⁻¹) * v 0
            rw [hv0, mul_zero]
            rw [hv0, zero_mul, zero_sub, neg_eq_zero] at hdet0
            exact (mul_eq_zero.mp hdet0).resolve_left hv1
          · change w 1 = (w 1 * (v 1)⁻¹) * v 1
            field_simp [hv1]
      · rintro ⟨b, rfl⟩ x ⟨a, rfl⟩
        have hzero : (a • v) 0 * (b • v) 1 - (a • v) 1 * (b • v) 0 = 0 := by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hzero, mul_zero, map_zero]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [Fintype.card_eq_nat_card, Nat.card_units]
    · intro u₁ u₂ hEq
      dsimp only at hEq
      have hmem : ((![1, 0] : V),
          (Matrix.of ![![(u₁ : k), 0], ![0, -((u₁⁻¹ : kˣ) : k)]]).mulVec ![1, 0]) ∈
          {z : V × V | z.2 = (Matrix.of ![![(u₂ : k), 0], ![0, -((u₂⁻¹ : kˣ) : k)]]).mulVec z.1} := by
        rw [← hEq]
        rfl
      have h0 := congr_fun hmem 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      exact Units.ext h0
    · intro u
      have hdet : Matrix.det (Matrix.of ![![(u : k), 0], ![0, -((u⁻¹ : kˣ) : k)]]) = -1 := by
        simp [Matrix.det_fin_two]
      refine ⟨hdet, ?_, ?_⟩
      · intro a d
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      · exact symp_det_neg_one_lagrangian p k c hc _ hdet
  · intro k₂ _ _ _ _ dec hdim
    refine ⟨nonsplit_card_norm_neg_one k k₂ hdim dec, ?_⟩
    intro e₂
    set mulLin : k₂ → (V →ₗ[k] V) := fun γ =>
      e₂.toLinearMap.comp ((Algebra.lmul k k₂ γ).comp e₂.symm.toLinearMap)
    refine ⟨?_, ?_⟩
    · intro β₁ β₂ hEq
      dsimp only at hEq
      have hmem : (e₂ 1, mulLin (β₁ : k₂) (e₂ 1)) ∈
          {z : V × V | z.2 = mulLin (β₂ : k₂) z.1} := by
        rw [← hEq]
        rfl
      change mulLin (β₁ : k₂) (e₂ 1) = mulLin (β₂ : k₂) (e₂ 1) at hmem
      have h1 : e₂ (β₁ : k₂) = e₂ (β₂ : k₂) := by
        change e₂ ((β₁ : k₂) * e₂.symm (e₂ 1)) = e₂ ((β₂ : k₂) * e₂.symm (e₂ 1)) at hmem
        simpa using hmem
      exact Units.ext (e₂.injective h1)
    · intro β hβ
      have hnorm : Algebra.norm k (β : k₂) = -1 := (Finset.mem_filter.mp hβ).2
      have hdetL : LinearMap.det (mulLin (β : k₂)) = -1 := by
        dsimp only [mulLin]
        rw [LinearMap.det_conj]
        simpa [Algebra.norm_apply] using hnorm
      refine ⟨hdetL, ?_, ?_⟩
      · intro γ
        apply LinearMap.ext
        intro x
        change e₂ ((β : k₂) * e₂.symm (e₂ (γ * e₂.symm x))) =
          e₂ (γ * e₂.symm (e₂ ((β : k₂) * e₂.symm x)))
        simp only [LinearEquiv.symm_apply_apply]
        congr 1
        ring
      · let M : Matrix (Fin 2) (Fin 2) k := LinearMap.toMatrix' (mulLin (β : k₂))
        have hM_det : M.det = -1 := by
          dsimp only [M]
          rw [LinearMap.det_toMatrix']
          exact hdetL
        have hM_mulVec : ∀ x : V, M.mulVec x = mulLin (β : k₂) x := by
          intro x
          dsimp only [M]
          exact LinearMap.toMatrix'_mulVec (mulLin (β : k₂)) x
        have hset : {z : V × V | z.2 = mulLin (β : k₂) z.1} =
            {z : V × V | z.2 = M.mulVec z.1} := by
          ext z
          simp [hM_mulVec]
        intro z
        rw [hset]
        exact symp_det_neg_one_lagrangian p k c hc M hM_det z

private lemma part3_col (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : Irreducible ϖ) (β : Matrix (Fin 2) (Fin 2) R)
    (hβ : ¬ ∃ c : R ⧸ Ideal.span ({ϖ} : Set R),
      β.map (Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))) =
        c • (1 : Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span ({ϖ} : Set R))))
    (a b : FractionRing R)
    (hab : ∀ j : Fin 2,
      ∃ x y : Fin 2 → R,
        (∀ i : Fin 2, algebraMap R (FractionRing R) ϖ *
            (Pi.single (M := fun _ : Fin 2 => FractionRing R) j a i) =
          algebraMap R (FractionRing R) (x i)) ∧
        (∀ i : Fin 2, algebraMap R (FractionRing R) ϖ *
            (Pi.single (M := fun _ : Fin 2 => FractionRing R) j b i) =
          algebraMap R (FractionRing R) (y i)) ∧
        (∀ i : Fin 2,
          Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R)) (y i) =
            ((β.map (Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R)))).mulVec
              (fun k => Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R)) (x k))) i)) :
    (∃ r : R, algebraMap R (FractionRing R) r = a) ∧
    (∃ r : R, algebraMap R (FractionRing R) r = b) := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  let I : Ideal R := Ideal.span ({ϖ} : Set R)
  let kRes := R ⧸ I
  let πRes : R →+* kRes := Ideal.Quotient.mk I
  have hImax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let _ : Field kRes := Ideal.Quotient.field I
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  choose x y hx hy hrel using hab
  have hx_diag : x 0 0 = x 1 1 := by
    apply hinj
    have h0 := hx 0 0
    have h1 := hx 1 1
    simp only [Pi.single_eq_same] at h0 h1
    exact h0.symm.trans h1
  have hy_diag : y 0 0 = y 1 1 := by
    apply hinj
    have h0 := hy 0 0
    have h1 := hy 1 1
    simp only [Pi.single_eq_same] at h0 h1
    exact h0.symm.trans h1
  have hx_eq : ∀ j i : Fin 2, x j i = if i = j then x 0 0 else 0 := by
    intro j i
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp
      · simp [hx_diag]
    · simp only [hij, ↓reduceIte]
      apply hinj
      have h := hx j i
      simp only [Pi.single_eq_of_ne hij, mul_zero] at h
      rw [← h, map_zero]
  have hy_eq : ∀ j i : Fin 2, y j i = if i = j then y 0 0 else 0 := by
    intro j i
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp
      · simp [hy_diag]
    · simp only [hij, ↓reduceIte]
      apply hinj
      have h := hy j i
      simp only [Pi.single_eq_of_ne hij, mul_zero] at h
      rw [← h, map_zero]
  set r₀ : R := x 0 0
  set r₁ : R := y 0 0
  have hentry : ∀ i j : Fin 2,
      πRes (β i j) * πRes r₀ =
        πRes r₁ * (1 : Matrix (Fin 2) (Fin 2) kRes) i j := by
    intro i j
    have h := hrel j i
    have hlhs : πRes (y j i) = πRes r₁ * (1 : Matrix (Fin 2) (Fin 2) kRes) i j := by
      rw [hy_eq j i]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hrhs : ((β.map πRes).mulVec (fun k => πRes (x j k))) i =
        πRes (β i j) * πRes r₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [Finset.sum_eq_single j]
      · simp [hx_eq j j, r₀]
      · intro k _ hkj
        simp [hx_eq j k, hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [← hrhs, ← hlhs]
    exact h.symm
  have hr0_zero : πRes r₀ = 0 := by
    by_contra hne
    apply hβ
    refine ⟨(πRes r₀)⁻¹ * πRes r₁, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    have h := hentry i j
    calc
      πRes (β i j) = (πRes (β i j) * πRes r₀) * (πRes r₀)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = (πRes r₁ * (1 : Matrix (Fin 2) (Fin 2) kRes) i j) * (πRes r₀)⁻¹ := by rw [h]
      _ = (πRes r₀)⁻¹ * πRes r₁ * (1 : Matrix (Fin 2) (Fin 2) kRes) i j := by ring
  have hr1_zero : πRes r₁ = 0 := by
    have h := hentry 0 0
    simp [hr0_zero] at h
    exact h.symm
  have hr0_dvd : ∃ q : R, r₀ = ϖ * q := by
    have hmem : r₀ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr0_zero
    exact Ideal.mem_span_singleton.mp hmem
  have hr1_dvd : ∃ q : R, r₁ = ϖ * q := by
    have hmem : r₁ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hr1_zero
    exact Ideal.mem_span_singleton.mp hmem
  have hϖ_ne : ι ϖ ≠ 0 := by
    intro h0
    exact hϖ.ne_zero (hinj (h0.trans (map_zero ι).symm))
  obtain ⟨q₀, hq₀⟩ := hr0_dvd
  obtain ⟨q₁, hq₁⟩ := hr1_dvd
  refine ⟨⟨q₀, ?_⟩, ⟨q₁, ?_⟩⟩
  · apply mul_left_cancel₀ hϖ_ne
    have h0 := hx 0 0
    simp only [Pi.single_eq_same] at h0
    rw [h0, ← map_mul, ← hq₀]
  · apply mul_left_cancel₀ hϖ_ne
    have h0 := hy 0 0
    simp only [Pi.single_eq_same] at h0
    rw [h0, ← map_mul, ← hq₁]

private lemma part3 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : Irreducible ϖ) (α β : Matrix (Fin 2) (Fin 2) R)
    (hβ : ¬ ∃ c : R ⧸ Ideal.span ({ϖ} : Set R),
      β.map (Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))) =
        c • (1 : Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span ({ϖ} : Set R)))) :
    let K := FractionRing R
    let ι : R →+* K := algebraMap R K
    let kRes := R ⧸ Ideal.span ({ϖ} : Set R)
    let πRes : R →+* kRes := Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))
    let L : Matrix (Fin 2) (Fin 2) R → Set ((Fin 2 → K) × (Fin 2 → K)) := fun M =>
      {z | ∃ x y : Fin 2 → R,
        (∀ i : Fin 2, ι ϖ * z.1 i = ι (x i)) ∧
        (∀ i : Fin 2, ι ϖ * z.2 i = ι (y i)) ∧
        (∀ i : Fin 2, πRes (y i) = ((M.map πRes).mulVec (fun j => πRes (x j))) i)}
    let actU : Matrix (Fin 2) (Fin 2) K → (Fin 2 → K) × (Fin 2 → K) →
        (Fin 2 → K) × (Fin 2 → K) := fun U z =>
      (fun i => U 0 0 * z.1 i + U 0 1 * z.2 i,
       fun i => U 1 0 * z.1 i + U 1 1 * z.2 i)
    ∀ U : Matrix (Fin 2) (Fin 2) K,
      (∀ z ∈ L α, actU U z ∈ L β) →
      ∀ i j : Fin 2, ∃ r : R, ι r = U i j := by
  dsimp only
  intro U hU
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let kRes := R ⧸ Ideal.span ({ϖ} : Set R)
  let πRes : R →+* kRes := Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))
  have hπϖ : πRes ϖ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hcol0 : (∃ r : R, ι r = U 0 0) ∧ (∃ r : R, ι r = U 1 0) := by
    apply part3_col R ϖ hϖ β hβ (U 0 0) (U 1 0)
    intro j
    have hmem : (Pi.single (M := fun _ : Fin 2 => K) j (1 : K), (0 : Fin 2 → K)) ∈
        {z : (Fin 2 → K) × (Fin 2 → K) | ∃ x y : Fin 2 → R,
          (∀ i : Fin 2, ι ϖ * z.1 i = ι (x i)) ∧
          (∀ i : Fin 2, ι ϖ * z.2 i = ι (y i)) ∧
          (∀ i : Fin 2, πRes (y i) = ((α.map πRes).mulVec (fun k => πRes (x k))) i)} := by
      refine ⟨Pi.single (M := fun _ : Fin 2 => R) j ϖ, 0, ?_, ?_, ?_⟩
      · intro i
        by_cases hij : i = j <;> simp [hij]
      · intro i
        simp
      · intro i
        have hzero : (fun k => πRes (Pi.single (M := fun _ : Fin 2 => R) j ϖ k)) = 0 := by
          ext k
          by_cases hkj : k = j <;> simp [hkj, hπϖ]
        simp [hzero]
    have hact := hU _ hmem
    obtain ⟨x, y, hx, hy, hrel⟩ := hact
    refine ⟨x, y, ?_, ?_, hrel⟩
    · intro i
      have h := hx i
      by_cases hij : i = j <;> simp [hij] at h ⊢ <;> exact h
    · intro i
      have h := hy i
      by_cases hij : i = j <;> simp [hij] at h ⊢ <;> exact h
  have hcol1 : (∃ r : R, ι r = U 0 1) ∧ (∃ r : R, ι r = U 1 1) := by
    apply part3_col R ϖ hϖ β hβ (U 0 1) (U 1 1)
    intro j
    have hmem : ((0 : Fin 2 → K), Pi.single (M := fun _ : Fin 2 => K) j (1 : K)) ∈
        {z : (Fin 2 → K) × (Fin 2 → K) | ∃ x y : Fin 2 → R,
          (∀ i : Fin 2, ι ϖ * z.1 i = ι (x i)) ∧
          (∀ i : Fin 2, ι ϖ * z.2 i = ι (y i)) ∧
          (∀ i : Fin 2, πRes (y i) = ((α.map πRes).mulVec (fun k => πRes (x k))) i)} := by
      refine ⟨0, Pi.single (M := fun _ : Fin 2 => R) j ϖ, ?_, ?_, ?_⟩
      · intro i
        simp
      · intro i
        by_cases hij : i = j <;> simp [hij]
      · intro i
        have hzero : πRes (Pi.single (M := fun _ : Fin 2 => R) j ϖ i) = 0 := by
          by_cases hij : i = j <;> simp [hij, hπϖ]
        have hx0 : (fun k : Fin 2 => πRes ((0 : Fin 2 → R) k)) = (0 : Fin 2 → kRes) := by
          ext _
          simp
        rw [hzero, hx0, Matrix.mulVec_zero]
        rfl
    have hact := hU _ hmem
    obtain ⟨x, y, hx, hy, hrel⟩ := hact
    refine ⟨x, y, ?_, ?_, hrel⟩
    · intro i
      have h := hx i
      by_cases hij : i = j <;> simp [hij] at h ⊢ <;> exact h
    · intro i
      have h := hy i
      by_cases hij : i = j <;> simp [hij] at h ⊢ <;> exact h
  intro i j
  fin_cases i <;> fin_cases j
  · exact hcol0.1
  · exact hcol1.1
  · exact hcol0.2
  · exact hcol1.2

end Helpers

theorem Conjectures.Erdos.Beal16DarmonCartanLagrangiansAndLocalDenominatorExclusion : (
letI := Classical.propDecidable;
(∀ (p : ℕ) [Fact (Nat.Prime p)],
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, 1 + (p : ℤ)]]
  let P : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of ![![1, -((p : ℚ)⁻¹)], ![0, (p : ℚ)⁻¹]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, (p : ℚ)]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1 + (p : ℤ)]]
  Pinv * P = 1 ∧ P * Pinv = 1 ∧
  Pinv * (A.map (Int.castRingHom ℚ)) * P = B.map (Int.castRingHom ℚ) ∧
  A.map (Int.castRingHom (ZMod p)) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∧
  let Bmod : Matrix (Fin 2) (Fin 2) (ZMod p) := B.map (Int.castRingHom (ZMod p))
  Bmod = Matrix.of ![![1, 1], ![0, 1]] ∧
  Bmod ≠ 1 ∧ (Bmod - 1) ^ 2 = 0) ∧
(∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 2 →
  ∀ (k : Type) [Field k] [Fintype k] [Algebra (ZMod p) k] (c : k), c ≠ 0 →
    let V := Fin 2 → k
    let e : V → V → ZMod p := fun x y =>
      Algebra.trace (ZMod p) k (c * (x 0 * y 1 - x 1 * y 0))
    let E : (V × V) → (V × V) → ZMod p := fun a b => e a.1 b.1 + e a.2 b.2
    (∀ x : V, e x x = 0) ∧
    (∀ x : V, (∀ y : V, e x y = 0) → x = 0) ∧
    (∀ v : V, v ≠ 0 →
      let L : Set V := {x : V | ∃ a : k, x = a • v}
      (∀ x ∈ L, ∀ y ∈ L, e x y = 0) ∧
      (∀ w : V, (∀ x ∈ L, e x w = 0) ↔ w ∈ L)) ∧
    (let splitMap : kˣ → Matrix (Fin 2) (Fin 2) k := fun u =>
      Matrix.of ![![(u : k), 0], ![0, -((u⁻¹ : kˣ) : k)]]
     let splitGraph : kˣ → Set (V × V) := fun u =>
      {z : V × V | z.2 = (splitMap u).mulVec z.1}
     Fintype.card kˣ = Fintype.card k - 1 ∧
     Function.Injective splitGraph ∧
     ∀ u : kˣ,
       Matrix.det (splitMap u) = -1 ∧
       (∀ a d : k,
         splitMap u * Matrix.of ![![a, 0], ![0, d]] =
         Matrix.of ![![a, 0], ![0, d]] * splitMap u) ∧
       (∀ z : V × V, (∀ w ∈ splitGraph u, E w z = 0) ↔ z ∈ splitGraph u)) ∧
    (∀ (k₂ : Type) [Field k₂] [Fintype k₂] [Algebra k k₂],
      Module.finrank k k₂ = 2 →
      let S : Finset k₂ˣ := Finset.univ.filter (fun β : k₂ˣ => Algebra.norm k (β : k₂) = -1)
      S.card = Fintype.card k + 1 ∧
      ∀ (e₂ : k₂ ≃ₗ[k] V),
        let mulLin : k₂ → (V →ₗ[k] V) := fun γ =>
          e₂.toLinearMap.comp ((Algebra.lmul k k₂ γ).comp e₂.symm.toLinearMap)
        let nsGraph : k₂ˣ → Set (V × V) := fun β =>
          {z : V × V | z.2 = mulLin (β : k₂) z.1}
        Function.Injective nsGraph ∧
        ∀ β ∈ S,
          LinearMap.det (mulLin (β : k₂)) = -1 ∧
          (∀ γ : k₂, (mulLin (β : k₂)).comp (mulLin γ) = (mulLin γ).comp (mulLin (β : k₂))) ∧
          (∀ z : V × V, (∀ w ∈ nsGraph β, E w z = 0) ↔ z ∈ nsGraph β))) ∧
(∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (ϖ : R) (_ : Irreducible ϖ) (α β : Matrix (Fin 2) (Fin 2) R),
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let kRes := R ⧸ Ideal.span ({ϖ} : Set R)
  let πRes : R →+* kRes := Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))
  (¬ ∃ c : kRes, β.map πRes = c • (1 : Matrix (Fin 2) (Fin 2) kRes)) →
  let L : Matrix (Fin 2) (Fin 2) R → Set ((Fin 2 → K) × (Fin 2 → K)) := fun M =>
    {z | ∃ x y : Fin 2 → R,
      (∀ i : Fin 2, ι ϖ * z.1 i = ι (x i)) ∧
      (∀ i : Fin 2, ι ϖ * z.2 i = ι (y i)) ∧
      (∀ i : Fin 2, πRes (y i) = ((M.map πRes).mulVec (fun j => πRes (x j))) i)}
  let actU : Matrix (Fin 2) (Fin 2) K → (Fin 2 → K) × (Fin 2 → K) →
      (Fin 2 → K) × (Fin 2 → K) := fun U z =>
    (fun i => U 0 0 * z.1 i + U 0 1 * z.2 i,
     fun i => U 1 0 * z.1 i + U 1 1 * z.2 i)
  ∀ U : Matrix (Fin 2) (Fin 2) K,
    (∀ z ∈ L α, actU U z ∈ L β) →
    ∀ i j : Fin 2, ∃ r : R, ι r = U i j)) := by
  dsimp only
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    convert part1 p
  · intro p _ hp2 k _ _ _ c hc
    have h2 := @part2 p _ hp2 k _ _ _ _ c hc
    refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_, ?_⟩
    · refine ⟨?_, h2.2.2.2.1.2.1, fun u => ?_⟩
      · convert h2.2.2.2.1.1
      · have hu := h2.2.2.2.1.2.2 u
        refine ⟨?_, hu.2.1, hu.2.2⟩
        convert hu.1
    · intro k₂ _ _ _ hdim
      convert h2.2.2.2.2 k₂ _ hdim
  · intro R _ _ _ ϖ hϖ α β hβ
    have hβ' : ¬ ∃ c : R ⧸ Ideal.span ({ϖ} : Set R),
        β.map (Ideal.Quotient.mk (Ideal.span ({ϖ} : Set R))) =
          c • (1 : Matrix (Fin 2) (Fin 2) (R ⧸ Ideal.span ({ϖ} : Set R))) := by
      convert hβ
    exact part3 R ϖ hϖ α β hβ'
