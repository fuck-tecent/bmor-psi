import Conjectures.PlanarJacobian.GaloisCase
import Mathlib.Algebra.Polynomial.SpecificDegree

namespace RedSheetIdentity

open Polynomial

theorem sheetIdentity {K E : Type*} [Field K] [Field E] [Algebra K E]
    (m : Polynomial K) (x : E) (hm : m.Monic) (hd : m.natDegree = 3)
    (hx : aeval x m = 0) :
    let q := (m.map (algebraMap K E)).divByMonic (X - C x)
    let u := m.coeff 2
    let v := m.coeff 1
    let w := m.coeff 0
    let disc := u^2*v^2 - 4*v^3 - 4*u^3*w - 27*w^2 + 18*u*v*w
    q.natDegree = 2 ∧ q = X^2 + C (q.coeff 1) * X + C (q.coeff 0) ∧
      algebraMap K E disc =
        (aeval x m.derivative)^2 * ((q.coeff 1)^2 - 4*q.coeff 0) := by
  intro q u v w disc
  have hm3 : m.coeff 3 = 1 := hd ▸ hm.coeff_natDegree
  have hm' : m = X^3 + C u * X^2 + C v * X + C w := by
    have e := m.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
    simp [Finset.sum_range_succ, hm3] at e
    dsimp [u,v,w]
    calc
      m = _ := e
      _ = _ := by ring
  have hq : q.natDegree = 2 := by
    dsimp [q]
    rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C,
      (hm.natDegree_map _), hd]
  have h3 : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have coeffNext (n : ℕ) : q.coeff n = algebraMap K E (m.coeff (n+1)) + x * q.coeff (n+1) := by
    simpa only [q, coeff_map] using coeff_divByMonic_X_sub_C_rec (m.map (algebraMap K E)) x n
  have h2 : q.coeff 2 = 1 := by simpa [h3,hm3] using coeffNext 2
  have h1 : q.coeff 1 = algebraMap K E u + x := by simpa [u,h2] using coeffNext 1
  have h0 : q.coeff 0 = algebraMap K E v + x * (algebraMap K E u + x) := by
    simpa [v,h1] using coeffNext 0
  refine ⟨hq, ?_, ?_⟩
  · have e := q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    simp [Finset.sum_range_succ,h2] at e
    calc
      q = _ := e
      _ = _ := by ring
  · have root : x^3 + algebraMap K E u*x^2 + algebraMap K E v*x + algebraMap K E w = 0 := by
      rw [hm'] at hx
      simpa using hx
    have der : aeval x m.derivative = 3*x^2 + 2*algebraMap K E u*x + algebraMap K E v := by
      rw [hm']
      norm_num [derivative_pow, map_ofNat]
      ring
    obtain hw := eq_neg_of_add_eq_zero_right root
    dsimp only [disc]
    rw [h1,h0,der]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hw]
    ring

end RedSheetIdentity

namespace RedSheetSlice

theorem coords_of_slices {k E : Type*} [Field k] [Field E] [Algebra k E]
    (B : IntermediateField k E) (D : Derivation k E E) (a b : k)
    (hab : a ≠ 0 ∨ b ≠ 0) (x : Fin 2 → E)
    (h0 : D (x 0) = algebraMap k E b) (h1 : D (x 1) = -algebraMap k E a)
    (he : algebraMap k E a * x 0 + algebraMap k E b * x 1 ∈ B)
    (takeSlice : ∀ (t : E), D t ∈ B → D t ≠ 0 → ∀ (c v : Fin 2 → E),
      (∀ i, x i = c i + v i*t) → (∀ i, c i ∈ B ∧ D (c i) = 0) →
      (∀ i, v i ∈ B ∧ D (v i) = 0) → t ∈ B) : ∀ i, x i ∈ B := by
  let z := algebraMap k E a * x 0 + algebraMap k E b * x 1
  have dz : D z = 0 := by
    dsimp only [z]
    rw [map_add, D.leibniz, D.leibniz, h0, h1, D.map_algebraMap, D.map_algebraMap]
    simp [smul_eq_mul, mul_comm]
  by_cases ha : a = 0
  · have hb := hab.resolve_left (not_not_intro ha)
    have hb' : algebraMap k E b ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).2 hb
    have hx1 : x 1 ∈ B := by
      have mem := B.div_mem he (B.algebraMap_mem b)
      simpa [ha, hb'] using mem
    have d1 : D (x 1) = 0 := by simp [h1,ha]
    have tmem := takeSlice (x 0) (h0 ▸ B.algebraMap_mem b) (h0 ▸ hb')
      ![0, x 1] ![1, 0]
      (by intro i; fin_cases i <;> simp)
      (by intro i; fin_cases i <;> simp [hx1, d1])
      (by intro i; fin_cases i <;> simp)
    intro i
    fin_cases i
    · exact tmem
    · exact hx1
  · have ha' : algebraMap k E a ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).2 ha
    let r := z * algebraMap k E a⁻¹
    let s := algebraMap k E (-(b/a))
    have hr : r ∈ B := B.mul_mem he (B.algebraMap_mem _)
    have dr : D r = 0 := by
      dsimp only [r]
      rw [D.leibniz, D.map_algebraMap, dz]
      simp
    have hs : s ∈ B := B.algebraMap_mem _
    have ds : D s = 0 := D.map_algebraMap _
    have form : x 0 = r + s * x 1 := by
      dsimp [r,s,z]
      rw [map_inv₀, map_neg, map_div₀]
      field_simp
      ring
    have dx1 : D (x 1) ∈ B := h1 ▸ B.neg_mem (B.algebraMap_mem _)
    have nx1 : D (x 1) ≠ 0 := h1 ▸ neg_ne_zero.mpr ha'
    have tmem := takeSlice (x 1) dx1 nx1 ![r,0] ![s,1]
      (by intro i; fin_cases i <;> simp [form])
      (by intro i; fin_cases i <;> simp [hr, dr])
      (by intro i; fin_cases i <;> simp [hs, ds])
    intro i
    fin_cases i
    · change x 0 ∈ B
      rw [form]
      exact B.add_mem hr (B.mul_mem hs tmem)
    · exact tmem

end RedSheetSlice

namespace RedSheetCubic

open Polynomial

private theorem noRoot {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    [FiniteDimensional K E] (x : E) (hgen : IntermediateField.adjoin K {x} = ⊤)
    (hng : ¬ IsGalois K E) (q : E[X]) (hq : q.natDegree = 2)
    (hprod : (X - C x) * q = (minpoly K x).map (algebraMap K E)) :
    ∀ r : E, ¬ q.IsRoot r := by
  intro r hr
  apply hng
  let m := minpoly K x
  have hi := IsIntegral.of_finite K x
  have hx : x ∈ m.rootSet E := mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval K x⟩
  have hroots : IntermediateField.adjoin K (m.rootSet E) = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr hx)
  let : m.IsSplittingField K E := isSplittingField_iff_intermediateField.mpr ⟨by
    change ((minpoly K x).map (algebraMap K E)).Splits
    rw [← hprod]
    exact (Splits.X_sub_C x).mul (Splits.of_natDegree_eq_two hq hr), hroots⟩
  exact IsGalois.of_separable_splitting_field (p := m) (minpoly.irreducible hi).separable

private theorem nonSquare {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    (q : E[X]) (D : K) (d : E) (hd : d ≠ 0)
    (hform : q = X^2 + C (q.coeff 1) * X + C (q.coeff 0))
    (hn : ∀ r : E, ¬ q.IsRoot r)
    (hid : algebraMap K E D = d^2 * ((q.coeff 1)^2 - 4 * q.coeff 0)) : ¬ IsSquare D := by
  let : CharZero E := Algebra.charZero_of_charZero K E
  rintro ⟨s, hs⟩
  have heq : (algebraMap K E s)^2 = d^2 * ((q.coeff 1)^2 - 4 * q.coeff 0) := by
    simpa only [hs, map_mul, sq] using hid
  let z := algebraMap K E s / d
  have hz : z^2 = (q.coeff 1)^2 - 4 * q.coeff 0 := by
    dsimp only [z]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)]
    rw [heq, mul_comm]
  let r := (z - q.coeff 1) / 2
  apply hn r
  change q.eval r = 0
  rw [congrArg (eval r) hform]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  dsimp only [r]
  linear_combination hz / 4

theorem cubic {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    [FiniteDimensional K E] (x : E) (hgen : IntermediateField.adjoin K {x} = ⊤)
    (hd : (minpoly K x).natDegree = 3) (hng : ¬ IsGalois K E) :
    let m := minpoly K x
    let q := (m.map (algebraMap K E)).divByMonic (X - C x)
    let u := m.coeff 2
    let v := m.coeff 1
    let w := m.coeff 0
    let disc := u^2*v^2 - 4*v^3 - 4*u^3*w - 27*w^2 + 18*u*v*w
    m.natDegree = 3 ∧ q.natDegree = 2 ∧ Irreducible q ∧ ¬ IsSquare disc ∧
      algebraMap K E disc = (aeval x m.derivative)^2 * ((q.coeff 1)^2 - 4*q.coeff 0) := by
  intro m q u v w disc
  have hi := IsIntegral.of_finite K x
  have hx : aeval x m = 0 := minpoly.aeval K x
  obtain ⟨hq, hform, hid⟩ := RedSheetIdentity.sheetIdentity m x (minpoly.monic hi) hd hx
  change q.natDegree = 2 at hq
  have hr : (m.map (algebraMap K E)).IsRoot x := by
    rwa [IsRoot, eval_map_algebraMap]
  have hprod : (X - C x) * q = m.map (algebraMap K E) := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hn := noRoot x hgen hng q hq hprod
  have hir := irreducible_of_degree_le_three_of_not_isRoot (p := q) (by simp [hq]) hn
  have hsep : m.Separable := (minpoly.irreducible hi).separable
  exact ⟨hd, hq, hir, nonSquare q disc _ (hsep.aeval_derivative_ne_zero hx) hform hn hid, hid⟩

end RedSheetCubic

namespace RedSheetSlice

open Polynomial

theorem mem_of_direction {k E : Type*} [Field k] [Field E] [Algebra k E] [CharZero E]
    (B : IntermediateField k E) (D : Derivation k E E) (stable : ∀ z ∈ B, D z ∈ B)
    (t : E) (hdt : D t ∈ B) (hnt : D t ≠ 0) (x c v : Fin 2 → E)
    (hx : ∀ i, x i = c i + v i * t)
    (hc : ∀ i, c i ∈ B ∧ D (c i) = 0) (hv : ∀ i, v i ∈ B ∧ D (v i) = 0)
    (P : MvPolynomial (Fin 2) k) (hp : MvPolynomial.aeval x P ∈ B)
    (hn : D (MvPolynomial.aeval x P) ≠ 0) : t ∈ B := by
  classical
  let constants := B.toSubalgebra.toSubmodule ⊓ LinearMap.ker D.toLinearMap
  let S : Subalgebra k E := constants.toSubalgebra ⟨B.one_mem, D.map_one_eq_zero⟩ (by
    intro x y hx hy
    change x ∈ B ∧ D x = 0 at hx
    change y ∈ B ∧ D y = 0 at hy
    refine ⟨B.mul_mem hx.1 hy.1, ?_⟩
    change D (x * y) = 0
    rw [D.leibniz, hx.2, hy.2]
    simp)
  let d : Derivation S E E :=
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro a z
        change D (a.val * z) = a.val * D z
        rw [D.leibniz, show D a.val = 0 from a.property.2]
        simp [smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have rep (f : MvPolynomial (Fin 2) k) :
      ∃ p : S[X], aeval t p = MvPolynomial.aeval x f := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨C (algebraMap k S a), ?_⟩
      rw [aeval_C, MvPolynomial.aeval_C]
      rfl
    | add f g ihf ihg =>
      obtain ⟨p, hp⟩ := ihf
      obtain ⟨q, hq⟩ := ihg
      exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
    | mul_X f i ih =>
      obtain ⟨p, hp⟩ := ih
      let a : S := ⟨c i, hc i⟩
      let b : S := ⟨v i, hv i⟩
      refine ⟨p * (C a + C b * X), ?_⟩
      simp only [map_mul, map_add, aeval_C, aeval_X, MvPolynomial.aeval_X, hp]
      rw [hx]
      rfl
  -- Differentiate to recover successively lower degrees over the constants of D.
  have descend (n : ℕ) : ∀ p : S[X], p.natDegree = n → 0 < p.natDegree →
      aeval t p ∈ B → t ∈ B := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hdegree hpos hval
      by_cases h1 : n = 1
      · have hdeg : p.natDegree = 1 := hdegree.trans h1
        have hcoeff : p.coeff 1 ≠ 0 := by
          rw [← hdeg]
          exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at hpos)
        let a := p.coeff 1
        let b := p.coeff 0
        have hal : (a : E) ≠ 0 := fun e => hcoeff (Subtype.ext e)
        have hlin : (a : E) * t + (b : E) ∈ B := by
          rw [eq_X_add_C_of_natDegree_le_one hdeg.le] at hval
          simp only [map_add, map_mul, aeval_X, aeval_C] at hval
          exact hval
        have hm := B.div_mem (B.sub_mem hlin b.property.1) a.property.1
        simpa [hal] using hm
      · have hder := d.map_aeval p t
        change D (aeval t p) = aeval t p.derivative * D t at hder
        have heval := B.div_mem (stable _ hval) hdt
        rw [hder, mul_div_cancel_right₀ _ hnt] at heval
        have hd := natDegree_derivative p
        exact ih p.derivative.natDegree (by omega) p.derivative rfl (by omega) heval
  obtain ⟨p, he⟩ := rep P
  apply descend _ p rfl _ (he ▸ hp)
  by_contra! h
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [← he, e, aeval_C] at hn
  exact hn (p.coeff 0).property.2

end RedSheetSlice

namespace RedSheetPlane

private theorem stable_adjoin {k E : Type*} [Field k] [Field E] [Algebra k E]
    (s : Set E) (D : Derivation k E E)
    (h : ∀ z ∈ s, D z ∈ IntermediateField.adjoin k s) :
    ∀ z ∈ IntermediateField.adjoin k s, D z ∈ IntermediateField.adjoin k s := by
  let B := IntermediateField.adjoin k s
  intro z hz
  apply IntermediateField.adjoin_induction k (motive := fun y _ => D y ∈ B) _ _ _ _ _ hz
  · exact h
  · intro c
    rw [D.map_algebraMap]
    exact B.zero_mem
  · intro x y _ _ hx hy
    simpa using B.add_mem hx hy
  · intro x hx hd
    rw [D.leibniz_inv, smul_eq_mul]
    exact B.mul_mem (B.neg_mem (pow_mem (B.inv_mem hx) 2)) hd
  · intro x y hx hy hdx hdy
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem hx hdy) (B.mul_mem hy hdx)

open MvPolynomial

private abbrev A := MvPolynomial (Fin 2) ℂ
private abbrev L := FractionRing A
private noncomputable abbrev j := algebraMap A L
private noncomputable abbrev κ := algebraMap ℂ L
private noncomputable abbrev coord (i : Fin 2) := j (X i)
private noncomputable abbrev base (F : Fin 2 → A) :=
  IntermediateField.adjoin ℂ (Set.range fun i => j (F i))

private theorem j_const (c : ℂ) : j (C c) = κ c :=
  (IsScalarTower.algebraMap_apply ℂ A L c).symm

private theorem eval_coord (p : A) : aeval coord p = j p :=
  DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom ℂ A L)).symm p

private theorem coord_top (B : IntermediateField ℂ L) (h : ∀ i, coord i ∈ B) : B = ⊤ := by
  have hp (p : A) : j p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [j_const]; exact B.algebraMap_mem c
    | add p q hp hq => simpa only [map_add] using B.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using B.mul_mem hp (h i)
  apply top_unique
  intro x _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective A x
  exact B.div_mem (hp p) (hp q)

private theorem deriv_image (F : Fin 2 → A) (d : Derivation ℂ A A)
    (h : ∀ i, j (d (F i)) ∈ base F) {p : A} (hp : j p ∈ base F) :
    j (d p) ∈ base F := by
  obtain ⟨D,hD⟩ := GalJacDer.extendFrac d
  rw [← hD]
  apply stable_adjoin _ D _ _ hp
  rintro _ ⟨i,rfl⟩
  rw [hD]
  exact h i

-- Applying the inverse Jacobian derivations to the linear form recovers the
-- directional derivatives of the two generators, up to the constant Jacobian.
private theorem direction_inputs (F : Fin 2 → A) (hJ : IsUnit (GalJacDer.jac (F 0) (F 1)))
    (a b : ℂ) (p : A) (hp : p = C a * X 0 + C b * X 1) (he : j p ∈ base F) :
    let d : Derivation ℂ A A := (C b : A) • pderiv 0 - (C a : A) • pderiv 1
    ∀ i, j (d (F i)) ∈ base F := by
  intro d
  let B := base F
  obtain ⟨c,_,hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hJ
  have hj : j (GalJacDer.jac (F 0) (F 1)) ∈ B := by
    rw [hc,j_const]
    exact B.algebraMap_mem c
  obtain ⟨h00,h01,h10,h11⟩ := GalJacDer.d_values (F 0) (F 1) hJ
  have keep0 : j (GalJacDer.d₀ (F 0) (F 1) hJ p) ∈ B := by
    apply deriv_image F _ _ he
    rw [Fin.forall_fin_two]
    constructor
    · rw [h00,map_one]; exact B.one_mem
    · rw [h01,map_zero]; exact B.zero_mem
  have keep1 : j (GalJacDer.d₁ (F 0) (F 1) hJ p) ∈ B := by
    apply deriv_image F _ _ he
    rw [Fin.forall_fin_two]
    constructor
    · rw [h10,map_zero]; exact B.zero_mem
    · rw [h11,map_one]; exact B.one_mem
  have hmul : GalJacDer.jac (F 0) (F 1) * (↑hJ.unit⁻¹ : A) = 1 := by
    conv_lhs => lhs; rw [← hJ.unit_spec]
    exact hJ.unit.mul_inv
  have p0 : pderiv 0 p = C a := by simp [hp,pderiv_X]
  have p1 : pderiv 1 p = C b := by simp [hp,pderiv_X]
  rw [Fin.forall_fin_two]
  constructor
  · have e : d (F 0) = GalJacDer.jac (F 0) (F 1) * GalJacDer.d₁ (F 0) (F 1) hJ p := by
      rw [GalJacDer.d₁_apply,p0,p1,← mul_assoc,hmul,one_mul]
      change C b * pderiv 0 (F 0) - C a * pderiv 1 (F 0) = _
      ring
    rw [e,map_mul]
    exact B.mul_mem hj keep1
  · have e : d (F 1) = -(GalJacDer.jac (F 0) (F 1) * GalJacDer.d₀ (F 0) (F 1) hJ p) := by
      rw [GalJacDer.d₀_apply,p0,p1,← mul_assoc,hmul,one_mul]
      change C b * pderiv 0 (F 1) - C a * pderiv 1 (F 1) = _
      ring
    rw [e,map_neg,map_mul]
    exact B.neg_mem (B.mul_mem hj keep0)

private theorem linear_top (F : Fin 2 → A) (hJ : IsUnit (GalJacDer.jac (F 0) (F 1)))
    (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (he : j (C a * X 0 + C b * X 1) ∈ base F) : base F = ⊤ := by
  let d : Derivation ℂ A A := (C b : A) • pderiv 0 - (C a : A) • pderiv 1
  have d0 : d (X 0) = C b := by
    change C b * pderiv 0 (X 0 : A) - C a * pderiv 1 (X 0 : A) = C b
    simp [pderiv_X]
  have d1 : d (X 1) = -C a := by
    change C b * pderiv 0 (X 1 : A) - C a * pderiv 1 (X 1 : A) = -C a
    simp [pderiv_X]
  have moves : ∃ i, d (F i) ≠ 0 := by
    by_contra! hz
    have hd := GalJacDer.eq_zero_of_kills (F 0) (F 1) hJ d (hz 0) (hz 1)
    rw [hd] at d0 d1
    change 0 = C b at d0
    change 0 = -C a at d1
    have ha : a = 0 := (MvPolynomial.C_injective (Fin 2) ℂ) (by simpa using (neg_eq_zero.mp d1.symm))
    have hb : b = 0 := (MvPolynomial.C_injective (Fin 2) ℂ) (by simpa using d0.symm)
    exact hab.elim (· ha) (· hb)
  obtain ⟨i,hi⟩ := moves
  obtain ⟨D,hD⟩ := GalJacDer.extendFrac d
  have stable : ∀ z ∈ base F, D z ∈ base F := by
    apply stable_adjoin
    rintro _ ⟨l,rfl⟩
    rw [hD]
    exact direction_inputs F hJ a b _ rfl he l
  apply coord_top
  apply RedSheetSlice.coords_of_slices (base F) D a b hab coord
  · exact (hD _).trans (by rw [d0,j_const])
  · exact (hD _).trans (by rw [d1,map_neg,j_const])
  · simpa only [map_add, map_mul, j_const, coord] using he
  · intro t dt nt c v hc cc vc
    apply RedSheetSlice.mem_of_direction (base F) D stable t dt nt coord c v hc cc vc (F i)
    · rw [eval_coord]
      exact IntermediateField.subset_adjoin ℂ _ ⟨i,rfl⟩
    · rw [eval_coord,hD]
      exact fun hz => hi ((IsFractionRing.injective A L) (hz.trans (map_zero j).symm))

end RedSheetPlane

theorem Conjectures.PlanarJacobian.RedCubicSheetDiscriminant : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let L := FractionRing A
    let fieldOf := fun F : Fin 2 → A => IntermediateField.adjoin k
      (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    let B := fieldOf F
    Module.finrank B L = 3 →
    ∀ a b : k, (a ≠ 0 ∨ b ≠ 0) →
      let ell := algebraMap A L (MvPolynomial.C a * X 0 + MvPolynomial.C b * X 1)
      let m := minpoly B ell
      let q := (m.map (algebraMap B L)).divByMonic (Polynomial.X - Polynomial.C ell)
      let u := m.coeff 2
      let v := m.coeff 1
      let w := m.coeff 0
      let disc := u^2*v^2 - 4*v^3 - 4*u^3*w - 27*w^2 + 18*u*v*w
      m.natDegree = 3 ∧ q.natDegree = 2 ∧ Irreducible q ∧ ¬ IsSquare disc ∧
        algebraMap B L disc =
          (Polynomial.aeval ell m.derivative)^2 * ((q.coeff 1)^2 - 4*q.coeff 0)) := by
  classical
  intro k A X J Inv L fields F hJ hbad B h3 a b hab ell m q u v w disc
  let : FiniteDimensional B L := Module.finite_of_finrank_pos (by omega)
  have nongal : ¬ IsGalois B L := fun hg =>
    hbad (Conjectures.PlanarJacobian.GaloisCase F hJ hg)
  have hout : ell ∉ B := by
    intro he
    have ht := RedSheetPlane.linear_top F hJ a b hab he
    have ho : Module.finrank B L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
    omega
  have hpr : Nat.Prime (Module.finrank B L) := by rw [h3]; decide
  have hgen : IntermediateField.adjoin B {ell} = ⊤ := by
    apply ((IntermediateField.isSimpleOrder_of_finrank_prime B L hpr).eq_bot_or_eq_top _).resolve_left
    intro hbot
    obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp hbot)
    exact hout (hz ▸ z.property)
  have hd := IntermediateField.adjoin.finrank (IsIntegral.of_finite B ell)
  rw [hgen,IntermediateField.finrank_top',h3] at hd
  exact RedSheetCubic.cubic ell hgen hd.symm nongal
