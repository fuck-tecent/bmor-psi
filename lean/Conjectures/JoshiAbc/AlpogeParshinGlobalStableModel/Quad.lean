import Mathlib

/-!
# 二次曲线环 S[x,y]/(y² + h(x) y − g(x)) 的代数性质（B2 代数部分）

S 是整环，h² + 4g ≠ 0。用两个到代数闭包的赋值 y ↦ r, y ↦ −h − r 证明：
既约、对 S 无挠。
-/

namespace GS.Quad

noncomputable section

open MvPolynomial

variable {S : Type} [CommRing S] [IsDomain S] (h g : Polynomial S)

def Fp : MvPolynomial (Fin 2) S :=
  X 1 ^ 2 + Polynomial.aeval (X 0) h * X 1 - Polynomial.aeval (X 0) g

abbrev Q : Type := MvPolynomial (Fin 2) S ⧸ Ideal.span {Fp h g}

abbrev L (S : Type) [CommRing S] [IsDomain S] : Type :=
  AlgebraicClosure (FractionRing (Polynomial S))

def ι : Polynomial S →+* L S :=
  (algebraMap (FractionRing (Polynomial S)) (L S)).comp (algebraMap (Polynomial S) _)

omit [IsDomain S] in
theorem ι_injective [IsDomain S] : Function.Injective (ι (S := S)) :=
  (algebraMap (FractionRing (Polynomial S)) (L S)).injective.comp
    (IsFractionRing.injective (Polynomial S) _)

def ξ : L S := ι Polynomial.X

theorem ι_eq_eval₂ (p : Polynomial S) : ι p = Polynomial.eval₂ (ι.comp Polynomial.C) ξ p := by
  conv_lhs => rw [← Polynomial.eval₂_C_X (p := p)]
  rw [Polynomial.hom_eval₂]
  rfl

theorem exists_root : ∃ r : L S, r ^ 2 + ι h * r - ι g = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C (ι h) * Polynomial.X - Polynomial.C (ι g) : Polynomial (L S))
    (by
      have : (Polynomial.X ^ 2 + Polynomial.C (ι h) * Polynomial.X - Polynomial.C (ι g) :
          Polynomial (L S)).degree = 2 := by compute_degree!
      rw [this]; decide)
  exact ⟨r, by simpa [Polynomial.IsRoot] using hr⟩

/-- 赋值 x ↦ ξ，y ↦ r。 -/
def ev (r : L S) : MvPolynomial (Fin 2) S →+* L S :=
  eval₂Hom (ι.comp Polynomial.C) ![ξ, r]

theorem ev_aeval (r : L S) (p : Polynomial S) : ev r (Polynomial.aeval (X 0) p) = ι p := by
  rw [ι_eq_eval₂]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => simp [ev]

theorem ev_Fp (r : L S) (hr : r ^ 2 + ι h * r - ι g = 0) : ev r (Fp h g) = 0 := by
  simp only [Fp, map_add, map_sub, map_mul, map_pow, ev_aeval]
  simp only [ev, coe_eval₂Hom, eval₂_X]
  simpa using hr

def φ (r : L S) (hr : r ^ 2 + ι h * r - ι g = 0) : Q h g →+* L S :=
  Ideal.Quotient.lift _ (ev r) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, ev_Fp h g r hr, zero_mul])

theorem φ_mk (r : L S) (hr) (p) : φ h g r hr (Ideal.Quotient.mk _ p) = ev r p := rfl

omit [IsDomain S] in
/-- 每个元素都是 a(x) + b(x) y。 -/
theorem rep (z : Q h g) : ∃ a b : Polynomial S,
    z = Ideal.Quotient.mk _ (Polynomial.aeval (X 0) a + Polynomial.aeval (X 0) b * X 1) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C s => exact ⟨Polynomial.C s, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, d, hcd⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, hab, hcd, ← map_add]; congr 1; simp only [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hab⟩ := hp
    rw [map_mul, hab, ← map_mul]
    fin_cases i
    · exact ⟨a * Polynomial.X, b * Polynomial.X, by congr 1; simp only [map_mul, Polynomial.aeval_X]; simp; ring⟩
    · refine ⟨b * g, a - b * h, ?_⟩
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      refine ⟨Polynomial.aeval (X 0) b, ?_⟩
      simp only [Fp, map_mul, map_sub]
      simp
      ring

variable {h g}

/-- 核心：两个赋值同时为零则为零。 -/
theorem eq_zero_of_φ (hd : h ^ 2 + 4 * g ≠ 0) (r : L S) (hr : r ^ 2 + ι h * r - ι g = 0)
    (z : Q h g) (h1 : φ h g r hr z = 0)
    (h2 : φ h g (-ι h - r) (by linear_combination hr) z = 0) : z = 0 := by
  obtain ⟨a, b, rfl⟩ := rep h g z
  rw [φ_mk] at h1 h2
  simp only [map_add, map_mul, ev_aeval] at h1 h2
  simp only [ev, coe_eval₂Hom, eval₂_X] at h1 h2
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
  have hsq : (2 * r + ι h) ^ 2 = ι (h ^ 2 + 4 * g) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]; linear_combination 4 * hr
  have hne : 2 * r + ι h ≠ 0 := by
    intro h0
    apply hd
    apply ι_injective
    rw [map_zero, ← hsq, h0]; ring
  have hb : ι b = 0 := by
    have : ι b * (2 * r + ι h) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_right hne
  have ha : ι a = 0 := by linear_combination h1 - r * hb
  rw [ι_injective (hb.trans (map_zero _).symm), ι_injective (ha.trans (map_zero _).symm)]
  simp

theorem root₂ {r : L S} (hr : r ^ 2 + ι h * r - ι g = 0) :
    (-ι h - r) ^ 2 + ι h * (-ι h - r) - ι g = 0 := by linear_combination hr

theorem isReduced (hd : h ^ 2 + 4 * g ≠ 0) : IsReduced (Q h g) := by
  obtain ⟨r, hr⟩ := exists_root h g
  refine ⟨fun z ⟨n, hn⟩ => ?_⟩
  have e1 := congrArg (φ h g r hr) hn
  have e2 := congrArg (φ h g _ (root₂ hr)) hn
  rw [map_pow, map_zero] at e1 e2
  exact eq_zero_of_φ hd r hr z (pow_eq_zero_iff'.mp e1).1 (pow_eq_zero_iff'.mp e2).1

/-- 对 S 无挠：s ≠ 0 且 s • z = 0 推出 z = 0。 -/
theorem smul_eq_zero (hd : h ^ 2 + 4 * g ≠ 0) {s : S} (hs : s ≠ 0) {z : Q h g}
    (hz : algebraMap S (Q h g) s * z = 0) : z = 0 := by
  obtain ⟨r, hr⟩ := exists_root h g
  have hsL : φ h g r hr (algebraMap S (Q h g) s) = ι (Polynomial.C s) := by
    rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin 2) S) (Q h g), Ideal.Quotient.algebraMap_eq,
      φ_mk]
    simp [ev]
  have hsL' : φ h g _ (root₂ hr) (algebraMap S (Q h g) s) = ι (Polynomial.C s) := by
    rw [IsScalarTower.algebraMap_apply S (MvPolynomial (Fin 2) S) (Q h g), Ideal.Quotient.algebraMap_eq,
      φ_mk]
    simp [ev]
  have hne : ι (Polynomial.C s) ≠ 0 := by
    rw [Ne, ← map_zero ι]; intro h0
    exact hs (Polynomial.C_injective ((ι_injective h0).trans Polynomial.C_0.symm))
  have e1 := congrArg (φ h g r hr) hz
  have e2 := congrArg (φ h g _ (root₂ hr)) hz
  rw [map_mul, map_zero, hsL] at e1
  rw [map_mul, map_zero, hsL'] at e2
  exact eq_zero_of_φ hd r hr z ((mul_eq_zero.mp e1).resolve_left hne)
    ((mul_eq_zero.mp e2).resolve_left hne)

theorem isTorsionFree (hd : h ^ 2 + 4 * g ≠ 0) : Module.IsTorsionFree S (Q h g) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro s z hz
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · exact Or.inr (smul_eq_zero hd hs0 ((Algebra.smul_def s z).symm.trans hz))

end

end GS.Quad

namespace GS.Quad

noncomputable section

/-! ### G6：整性（判别式非平方 ⇒ Q 是整环） -/

section G6Dom

open MvPolynomial

variable {S : Type} [CommRing S] [IsDomain S] {h g : Polynomial S}

theorem isDomain (hns : ∀ a b : Polynomial S, b ≠ 0 → (h ^ 2 + 4 * g) * b ^ 2 ≠ a ^ 2) :
    IsDomain (Q h g) := by
  obtain ⟨r, hr⟩ := exists_root h g
  have hinj : Function.Injective (φ h g r hr) := by
    refine (injective_iff_map_eq_zero (φ h g r hr)).mpr fun z hz => ?_
    obtain ⟨a, b, rfl⟩ := rep h g z
    rw [φ_mk] at hz
    simp only [map_add, map_mul, ev_aeval] at hz
    simp only [ev, coe_eval₂Hom, eval₂_X] at hz
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hz
    by_cases hb : b = 0
    · subst hb
      have ha : ι a = 0 := by simpa using hz
      rw [ι_injective (ha.trans (map_zero _).symm)]
      simp
    · exfalso
      apply hns (2 * a - b * h) b hb
      apply ι_injective
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat]
      linear_combination (-4 * ι a + 4 * ι b * r + 4 * ι b * ι h) * hz + (-4 * ι b ^ 2) * hr
  exact hinj.isDomain _

end G6Dom

end

end GS.Quad

namespace G6

open Polynomial

theorem coeffs7 {K : Type} [Field K] (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : K)
    (heq : C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 + C a6 * X ^ 6 =
      C b0 + C b1 * X + C b2 * X ^ 2 + C b3 * X ^ 3 + C b4 * X ^ 4 + C b5 * X ^ 5 + C b6 * X ^ 6) :
    a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  have e : ∀ n, (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 +
      C a6 * X ^ 6 : K[X]).coeff n = (C b0 + C b1 * X + C b2 * X ^ 2 + C b3 * X ^ 3 + C b4 * X ^ 4 +
      C b5 * X ^ 5 + C b6 * X ^ 6 : K[X]).coeff n := fun n => by rw [heq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeff_X, coeff_C] using e 2
  · simpa [coeff_X, coeff_C] using e 3
  · simpa [coeff_X, coeff_C] using e 4
  · simpa [coeff_X, coeff_C] using e 5
  · simpa [coeff_X, coeff_C] using e 6

theorem cubic_of_sq {K : Type} [Field K] (p c : K[X]) (hp : p.natDegree = 6) (hc : p = c ^ 2) :
    ∃ c0 c1 c2 c3 : K, c ^ 2 = C (c0 ^ 2) + C (2 * c0 * c1) * X + C (c1 ^ 2 + 2 * c0 * c2) * X ^ 2 +
      C (2 * c0 * c3 + 2 * c1 * c2) * X ^ 3 + C (c2 ^ 2 + 2 * c1 * c3) * X ^ 4 +
      C (2 * c2 * c3) * X ^ 5 + C (c3 ^ 2) * X ^ 6 := by
  have hd : c.natDegree = 3 := by
    have := congrArg natDegree hc
    rw [natDegree_pow, hp] at this
    omega
  refine ⟨c.coeff 0, c.coeff 1, c.coeff 2, c.coeff 3, ?_⟩
  conv_lhs => rw [c.as_sum_range_C_mul_X_pow, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem notSq_F {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : K[X]) :
    ((X ^ 3 + 1) ^ 2 + 4 * (X ^ 2 + X) : K[X]) ≠ c ^ 2 := by
  intro hc
  have hp : ((X ^ 3 + 1) ^ 2 + 4 * (X ^ 2 + X) : K[X]).natDegree = 6 := by compute_degree!
  obtain ⟨c0, c1, c2, c3, hcc⟩ := cubic_of_sq _ c hp hc
  have hn : ((X ^ 3 + 1) ^ 2 + 4 * (X ^ 2 + X) : K[X]) = C 1 + C 4 * X + C 4 * X ^ 2 + C 2 * X ^ 3 +
      C 0 * X ^ 4 + C 0 * X ^ 5 + C 1 * X ^ 6 := by
    simp only [map_one, map_zero, map_ofNat]; ring
  rw [hc, hcc] at hn
  obtain ⟨e2, -, e4, e5, e6⟩ := coeffs7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
  have h3 : c3 ≠ 0 := by rintro rfl; simp at e6
  have hc2 : c2 = 0 := by
    have : 2 * c3 * c2 = 0 := by linear_combination e5
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h3)
  have hc1 : c1 = 0 := by
    have : 2 * c3 * c1 = 0 := by rw [hc2] at e4; linear_combination e4
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h3)
  rw [hc1, hc2] at e2
  exact mul_ne_zero h2 h2 (by linear_combination -e2)

theorem notSq_G {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (c : K[X]) :
    ((1 + X ^ 3) ^ 2 + 4 * (X ^ 4 + X ^ 5) : K[X]) ≠ c ^ 2 := by
  intro hc
  have hp : ((1 + X ^ 3) ^ 2 + 4 * (X ^ 4 + X ^ 5) : K[X]).natDegree = 6 := by compute_degree!
  obtain ⟨c0, c1, c2, c3, hcc⟩ := cubic_of_sq _ c hp hc
  have hn : ((1 + X ^ 3) ^ 2 + 4 * (X ^ 4 + X ^ 5) : K[X]) = C 1 + C 0 * X + C 0 * X ^ 2 + C 2 * X ^ 3 +
      C 4 * X ^ 4 + C 4 * X ^ 5 + C 1 * X ^ 6 := by
    simp only [map_one, map_zero, map_ofNat]; ring
  rw [hc, hcc] at hn
  obtain ⟨e2, e3, e4, e5, e6⟩ := coeffs7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
  have h3 : c3 ≠ 0 := by rintro rfl; simp at e6
  have hc2 : c2 = 2 * c3 := by
    have : 2 * (c2 - 2 * c3) = 0 := by linear_combination c3 * e5 - 2 * c2 * e6
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  have hc1 : c1 = 0 := by
    have : 2 * c3 * c1 = 0 := by rw [hc2] at e4; linear_combination e4 - 4 * e6
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 h3)
  rw [hc1, hc2] at e2 e3
  have : c0 * c3 = 1 := by
    have : 2 * (c0 * c3 - 1) = 0 := by linear_combination e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
  exact mul_ne_zero h2 h2 (by linear_combination e2 - 4 * this)

theorem hns_of_notSq {K : Type} [Field K] (p : K[X]) (hp : ∀ c, p ≠ c ^ 2) :
    ∀ a b : K[X], b ≠ 0 → p * b ^ 2 ≠ a ^ 2 := by
  classical
  intro a b hb he
  have hdvd : b ^ 2 ∣ a ^ 2 := ⟨p, by rw [← he]; ring⟩
  obtain ⟨c, rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp hdvd
  apply hp c
  apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  rw [he]; ring

end G6


namespace G6

open CategoryTheory AlgebraicGeometry Limits TensorProduct

/-- 底环 ≅ ℤ、B ≅ T 时，B ⊗[A] K 单射地嵌入 K ⊗[ℤ] T。 -/
theorem tensor_inj_of_int {A B K T : Type} [CommRing A] [CommRing B] [CommRing K] [CommRing T]
    [Algebra A B] [Algebra A K] (eA : A ≃+* ℤ) (eB : B ≃+* T) :
    ∃ Φ : B ⊗[A] K →+* K ⊗[ℤ] T, Function.Injective Φ := by
  have huniq : ∀ {C : Type} [CommRing C] (φ ψ : A →+* C), φ = ψ := by
    intro C _ φ ψ
    have : φ.comp eA.symm.toRingHom = ψ.comp eA.symm.toRingHom := RingHom.ext_int _ _
    ext a
    have h := congrArg (fun χ : ℤ →+* C => χ (eA a)) this
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply] using h
  let fB : B →ₐ[A] K ⊗[ℤ] T :=
    { (Algebra.TensorProduct.includeRight (R := ℤ) (A := K) (B := T)).toRingHom.comp eB.toRingHom with
      commutes' := fun a => congrArg (fun χ : A →+* K ⊗[ℤ] T => χ a)
        (huniq (((Algebra.TensorProduct.includeRight (R := ℤ) (A := K) (B := T)).toRingHom.comp
          eB.toRingHom).comp (algebraMap A B)) (algebraMap A _)) }
  let fK : K →ₐ[A] K ⊗[ℤ] T := Algebra.TensorProduct.includeLeft
  let Φ := Algebra.TensorProduct.lift fB fK (fun _ _ => Commute.all _ _)
  let Ψ : K ⊗[ℤ] T →+ B ⊗[A] K :=
    TensorProduct.liftAddHom
      { toFun := fun k =>
          { toFun := fun t => eB.symm t ⊗ₜ[A] k
            map_zero' := by simp
            map_add' := fun _ _ => by simp [TensorProduct.add_tmul] }
        map_zero' := by ext; simp
        map_add' := fun _ _ => by ext; simp [TensorProduct.tmul_add] }
      (fun r k t => by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul, AddMonoidHom.smul_apply])
  have hΨΦ : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b k =>
      simp [Φ, Ψ, fB, fK, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact ⟨Φ.toRingHom, Function.LeftInverse.injective hΨΦ⟩

/-- 仿射卡在纤维上的片：pullback fst hU.fromSpec ≅ Spec(Γ(U) ⊗[R] K)，是整概形。 -/
theorem piece_integral {R : CommRingCat.{0}} (eR : R ≃+* ℤ) {X : Scheme.{0}} (f : X ⟶ Spec R)
    (U : X.Opens) (hU : IsAffineOpen U) {T : Type} [CommRing T] (eT : Γ(X, U) ≃+* T)
    {K : Type} [Field K] (φ : R ⟶ CommRingCat.of K) [IsDomain (K ⊗[ℤ] T)]
    {Z : Scheme.{0}} (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of K))
    (h : IsPullback fst snd f (Spec.map φ)) :
    IrreducibleSpace ↥(pullback fst hU.fromSpec) ∧ IsReduced (pullback fst hU.fromSpec) := by
  have sq1 : IsPullback (pullback.snd fst hU.fromSpec) (pullback.fst fst hU.fromSpec ≫ snd)
      (hU.fromSpec ≫ f) (Spec.map φ) :=
    (IsPullback.of_hasPullback fst hU.fromSpec).flip.paste_vert h
  obtain ⟨α, hα⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  rw [← hα] at sq1
  let _ : Algebra R Γ(X, U) := α.hom.toAlgebra
  let _ : Algebra R K := φ.hom.toAlgebra
  have po := CommRingCat.isPushout_tensorProduct R Γ(X, U) K
  have sq2 := isPullback_SpecMap_of_isPushout _ _ _ _ po
  have hD : IsDomain (Γ(X, U) ⊗[R] K) := by
    obtain ⟨Φ, hΦ⟩ := tensor_inj_of_int eR eT (K := K)
    exact hΦ.isDomain Φ
  let e := sq1.isoIsPullback _ _ sq2
  constructor
  · exact ObjectProperty.prop_of_iso (fun Y : Scheme.{0} => IrreducibleSpace Y) e.symm inferInstance
  · exact ObjectProperty.prop_of_iso (fun Y : Scheme.{0} => IsReduced Y) e.symm inferInstance

/-- 两个开的不可约子集覆盖且相交 ⇒ 不可约空间。 -/
theorem irreducibleSpace_of_two {Y : Type*} [TopologicalSpace Y] (W₁ W₂ : Set Y)
    (o₁ : IsOpen W₁) (o₂ : IsOpen W₂) (i₁ : IsPreirreducible W₁) (i₂ : IsPreirreducible W₂)
    (hcov : W₁ ∪ W₂ = Set.univ) (hne : (W₁ ∩ W₂).Nonempty) : IrreducibleSpace Y := by
  have meet : ∀ u : Set Y, IsOpen u → u.Nonempty → (W₁ ∩ u).Nonempty := by
    intro u hu ⟨y, hy⟩
    by_contra hc
    have hy2 : y ∈ W₂ := by
      rcases (hcov ▸ Set.mem_univ y : y ∈ W₁ ∪ W₂) with h1 | h2
      · exact absurd ⟨y, h1, hy⟩ hc
      · exact h2
    obtain ⟨w, hw2, hw1, hwu⟩ := i₂ W₁ u o₁ hu ⟨hne.some, hne.some_mem.2, hne.some_mem.1⟩ ⟨y, hy2, hy⟩
    exact hc ⟨w, hw1, hwu⟩
  have hpre : PreirreducibleSpace Y := by
    refine ⟨?_⟩
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨w, hw1, hwu, hwv⟩ := i₁ u v hu hv (meet u hu ⟨x, hx⟩) (meet v hv ⟨y, hy⟩)
    exact ⟨w, trivial, hwu, hwv⟩
  exact { hpre with toNonempty := ⟨hne.some⟩ }

theorem ringHom_eq_of_int {S T : Type*} [Ring S] [Ring T] (e : S ≃+* ℤ) (φ ψ : S →+* T) :
    φ = ψ := by
  have h : φ.comp e.symm.toRingHom = ψ.comp e.symm.toRingHom := RingHom.ext_int _ _
  ext s
  have := DFunLike.congr_fun h (e s)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
  exact this

/-- 纤维上存在一点落在 U ⊓ V 中（由 Γ(U) → K 的一个赋值给出）。 -/
theorem exists_point {R : CommRingCat.{0}} (eR : R ≃+* ℤ) {X : Scheme.{0}} (f : X ⟶ Spec R)
    (U V : X.Opens) (hU : IsAffineOpen U)
    {K : Type} [Field K] (φ : R ⟶ CommRingCat.of K)
    (s : Γ(X, U)) (hs : X.basicOpen s = U ⊓ V) (g : Γ(X, U) →+* K) (hg : g s ≠ 0)
    {Z : Scheme.{0}} (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of K))
    (h : IsPullback fst snd f (Spec.map φ)) : ∃ z : Z, fst z ∈ U ⊓ V := by
  let p₀ : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec
  obtain ⟨α, hα⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  have hp : p₀ ≫ f = 𝟙 _ ≫ Spec.map φ := by
    simp only [p₀, Category.assoc, ← hα, ← Spec.map_comp, Category.id_comp]
    congr 1
    ext1
    exact ringHom_eq_of_int eR _ _
  let σ := h.lift p₀ (𝟙 _) hp
  obtain ⟨pt⟩ := (inferInstance : Nonempty (Spec (.of K)))
  refine ⟨σ pt, ?_⟩
  rw [← Scheme.Hom.comp_apply, h.lift_fst, ← hs]
  show (Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec) pt ∈ X.basicOpen s
  rw [Scheme.Hom.comp_apply]
  show (Spec.map (CommRingCat.ofHom g)) pt ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s
  rw [hU.fromSpec_preimage_basicOpen]
  let q : PrimeSpectrum K := pt
  change s ∉ Ideal.comap g q.asIdeal
  rw [Ideal.mem_comap]
  intro hmem
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.mk0 _ hg))

/-- 两张仿射卡、各自在纤维上整、相交非空 ⇒ 纤维整。 -/
theorem integral_of_two_charts {R : CommRingCat.{0}} (eR : R ≃+* ℤ) {X : Scheme.{0}}
    (f : X ⟶ Spec R) (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂] (e₁ : Γ(X, U) ≃+* T₁) (e₂ : Γ(X, V) ≃+* T₂)
    {K : Type} [Field K] (φ : R ⟶ CommRingCat.of K) [IsDomain (K ⊗[ℤ] T₁)] [IsDomain (K ⊗[ℤ] T₂)]
    (s : Γ(X, U)) (hs : X.basicOpen s = U ⊓ V) (g : Γ(X, U) →+* K) (hg : g s ≠ 0)
    {Z : Scheme.{0}} (fst : Z ⟶ X) (snd : Z ⟶ Spec (.of K))
    (h : IsPullback fst snd f (Spec.map φ)) : IsIntegral Z := by
  obtain ⟨irr₁, red₁⟩ := piece_integral eR f U hU e₁ φ fst snd h
  obtain ⟨irr₂, red₂⟩ := piece_integral eR f V hV e₂ φ fst snd h
  let ι₁ := pullback.fst fst hU.fromSpec
  let ι₂ := pullback.fst fst hV.fromSpec
  have r₁ : Set.range ι₁ = (fst ⁻¹ᵁ U : Set Z) := by
    rw [IsOpenImmersion.range_pullbackFst, hU.opensRange_fromSpec]
  have r₂ : Set.range ι₂ = (fst ⁻¹ᵁ V : Set Z) := by
    rw [IsOpenImmersion.range_pullbackFst, hV.opensRange_fromSpec]
  have hcov : ∀ z : Z, z ∈ Set.range ι₁ ∨ z ∈ Set.range ι₂ := by
    intro z
    rw [r₁, r₂]
    have : fst z ∈ U ⊔ V := hUV ▸ trivial
    exact this
  have hred : ∀ z : Z, IsReduced (Z.presheaf.stalk z) := by
    intro z
    rcases hcov z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact isReduced_of_injective _ (asIso <| ι₁.stalkMap p).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective _ (asIso <| ι₂.stalkMap p).commRingCatIsoToRingEquiv.injective
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  obtain ⟨z, hz⟩ := exists_point eR f U V hU φ s hs g hg fst snd h
  have : IrreducibleSpace Z := by
    refine irreducibleSpace_of_two (Set.range ι₁) (Set.range ι₂) ι₁.isOpenEmbedding.isOpen_range
      ι₂.isOpenEmbedding.isOpen_range ?_ ?_ ?_ ⟨z, ?_, ?_⟩
    · rw [← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ _).image ι₁ ι₁.continuous.continuousOn).isPreirreducible
    · rw [← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ _).image ι₂ ι₂.continuous.continuousOn).isPreirreducible
    · exact Set.eq_univ_of_forall fun z => hcov z
    · rw [r₁]; exact hz.1
    · rw [r₂]; exact hz.2
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end G6
