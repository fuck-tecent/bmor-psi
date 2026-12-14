import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T40
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M09

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Exists.InseparableRoot.Degree
section
section
namespace RamanujanPetersson
open TauCeti.Isogeny
variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]
theorem degree_eq_of_quadratic (t q : ℤ) (ht : t ^ 2 < 4 * q) (f : Hom W W)
    (hf : f * f - t • f + q • (1 : Hom W W) = 0) : ((f.degree : ℕ) : ℤ) = q := by
  have h1 := Hom.mul_self_eq_polar_smul_sub_degree f
  set a := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1
  set d : ℤ := (f.degree : ℤ)
  have h2 : f * f = t • f - q • (1 : Hom W W) := by
    rw [← sub_eq_zero, ← hf]; abel
  have e := h1.symm.trans h2
  have key : (a - t) • f = (d - q) • (1 : Hom W W) := by
    rw [sub_smul, sub_smul]
    calc _ = (a • f - d • (1 : Hom W W)) - (t • f - q • (1 : Hom W W)) +
          (d • (1 : Hom W W) - q • (1 : Hom W W)) := by abel
      _ = _ := by rw [e, sub_self, zero_add]
  by_cases hm : a - t = 0
  · rw [hm, zero_smul] at key
    have := (smul_eq_zero.1 key.symm).resolve_right one_ne_zero
    change d = q
    omega
  · exfalso
    have h3 : ((d - q) * (d - q)) • (1 : Hom W W) =
        ((a - t) * (a - t) * t) • f - ((a - t) * (a - t) * q) • (1 : Hom W W) := by
      calc ((d - q) * (d - q)) • (1 : Hom W W)
          = ((d - q) • (1 : Hom W W)) * ((d - q) • (1 : Hom W W)) := by
            rw [smul_mul_smul_comm, mul_one]
        _ = ((a - t) • f) * ((a - t) • f) := by rw [key]
        _ = ((a - t) * (a - t)) • (f * f) := by rw [smul_mul_smul_comm]
        _ = _ := by rw [h2, smul_sub, smul_smul, smul_smul]
    have h4 : ((a - t) * (a - t) * t) • f = ((a - t) * t * (d - q)) • (1 : Hom W W) := by
      rw [show (a - t) * (a - t) * t = ((a - t) * t) * (a - t) by ring, mul_smul, key, smul_smul]
    rw [h4, ← sub_smul] at h3
    have h5 : ((d - q) * (d - q) - ((a - t) * t * (d - q) - (a - t) * (a - t) * q)) •
        (1 : Hom W W) = 0 := by
      rw [sub_smul, h3, sub_self]
    have h6 := (smul_eq_zero.1 h5).resolve_right one_ne_zero
    have hm2 : 0 < (a - t) ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * (d - q) - t * (a - t))]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.InseparableRoot.Main
section
section
namespace RamanujanPetersson
open TauCeti.Isogeny
theorem exists_sepDeg_one_aux (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (π₁ : Hom W.toAffine W.toAffine)
    (hπ₁ : π₁ * π₁ - t • π₁ + ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  classical
  have : ExpChar κ p := ExpChar.prime (Fact.out)
  set q : ℤ := (p : ℤ) ^ n with hq
  set π₂ : Hom W.toAffine W.toAffine := t • (1 : Hom W.toAffine W.toAffine) - π₁ with hπ₂
  have hπ₂rel : π₂ * π₂ - t • π₂ + q • (1 : Hom W.toAffine W.toAffine) = 0 := by
    rw [← hπ₁, hπ₂]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul]
    module
  have hqpos : 0 < q := by nlinarith [sq_nonneg t]
  have hq0 : q ≠ 0 := hqpos.ne'
  have hd₁ := degree_eq_of_quadratic t q ht π₁ hπ₁
  have hd₂ := degree_eq_of_quadratic t q ht π₂ hπ₂rel
  have hne₁ : π₁ ≠ 0 := fun h => by
    rw [h, Hom.degree_zero] at hd₁; simp at hd₁; omega
  have hne₂ : π₂ ≠ 0 := fun h => by
    rw [h, Hom.degree_zero] at hd₂; simp at hd₂; omega
  set φ₁ := Hom.toIsogeny hne₁ with hφ₁
  set φ₂ := Hom.toIsogeny hne₂ with hφ₂
  have ho₁ : Hom.ofIsogeny φ₁ = π₁ := Hom.ofIsogeny_toIsogeny hne₁
  have ho₂ : Hom.ofIsogeny φ₂ = π₂ := Hom.ofIsogeny_toIsogeny hne₂
  have hqn : q = (((p ^ n : ℕ)) : ℤ) := by rw [hq]; push_cast; rfl
  have hdeg₁ : φ₁.degree = p ^ n := by
    have := Hom.degree_ofIsogeny φ₁
    rw [ho₁] at this; omega
  have hdeg₂ : φ₂.degree = p ^ n := by
    have := Hom.degree_ofIsogeny φ₂
    rw [ho₂] at this; omega
  have hprod : π₂ * π₁ = q • (1 : Hom W.toAffine W.toAffine) := by
    rw [hπ₂]
    have : π₁ * π₁ = t • π₁ - q • (1 : Hom W.toAffine W.toAffine) := by
      rw [← sub_eq_zero, ← hπ₁]; abel
    rw [sub_mul, smul_mul_assoc, one_mul, this]; abel
  have hn0 : (p : ℤ) ^ n ≠ 0 := hq0
  have hcomp : φ₂.comp φ₁ = mulByIntIsogenyOfNeZero W.toAffine hn0 := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ho₁, ho₂, ← Hom.mul_def, ofIsogeny_mulByIntIsogeny,
      hprod, Hom.one_def]
  have hsep : φ₂.separableDegree * φ₁.separableDegree =
      (mulByIntIsogenyOfNeZero W.toAffine hn0).separableDegree := by
    rw [← hcomp, separableDegree_comp]
  have hqnpos : 0 < p ^ n := Nat.pow_pos (Fact.out : p.Prime).pos
  have hs : (mulByIntIsogenyOfNeZero W.toAffine hn0).separableDegree = 1 ∨
      (mulByIntIsogenyOfNeZero W.toAffine hn0).separableDegree = p ^ n := by
    by_cases hord : W.IsOrdinary p
    · exact Or.inr ((WeierstrassCurve.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq
        p W (Fact.out) (by omega : n ≠ 0)).1 hord)
    · exact Or.inl
        ((WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one
          p W (by omega : n ≠ 0)).1 (WeierstrassCurve.not_isOrdinary.1 hord))
  have hexsep : Algebra.IsSeparable φ₁.fieldPullback.fieldRange W.toAffine.FunctionField ∨
      Algebra.IsSeparable φ₂.fieldPullback.fieldRange W.toAffine.FunctionField := by
    by_contra hcon
    rw [not_or] at hcon
    have d1 : φ₁.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential
        W.toAffine) = 0 :=
      by_contra fun h => hcon.1 ((isSeparable_iff_pullbackDifferential_ne_zero φ₁).2 h)
    have d2 : φ₂.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential
        W.toAffine) = 0 :=
      by_contra fun h => hcon.2 ((isSeparable_iff_pullbackDifferential_ne_zero φ₂).2 h)
    have h0 := Hom.pullbackDifferential_add_invariantDifferential (Hom.ofIsogeny φ₁)
      (Hom.ofIsogeny φ₂)
    rw [Hom.pullbackDifferential_ofIsogeny, Hom.pullbackDifferential_ofIsogeny, d1, d2, add_zero] at h0
    have e : Hom.ofIsogeny φ₁ + Hom.ofIsogeny φ₂ = t • Hom.id W.toAffine := by
      rw [ho₁, ho₂, hπ₂, Hom.one_def]; abel
    rw [e, Hom.pullbackDifferential_zsmul_id_invariantDifferential,
      WeierstrassCurve.Affine.zsmul_invariantDifferential_eq_zero_iff] at h0
    exact hpt ((CharP.intCast_eq_zero_iff κ p t).1 h0)
  rcases hs with hs | hs
  · refine ⟨φ₁, ?_, by rw [ho₁]; exact hπ₁⟩
    rw [hs] at hsep
    exact Nat.eq_one_of_mul_eq_one_left hsep
  · rcases hexsep with h | h
    · have h1 : φ₁.separableDegree = p ^ n := by
        rw [(separableDegree_eq_degree_iff_isSeparable φ₁).2 h, hdeg₁]
      refine ⟨φ₂, ?_, by rw [ho₂]; exact hπ₂rel⟩
      rw [hs, h1] at hsep
      exact Nat.eq_of_mul_eq_mul_right hqnpos (by simpa using hsep)
    · have h2 : φ₂.separableDegree = p ^ n := by
        rw [(separableDegree_eq_degree_iff_isSeparable φ₂).2 h, hdeg₂]
      refine ⟨φ₁, ?_, by rw [ho₁]; exact hπ₁⟩
      rw [hs, h2] at hsep
      exact Nat.eq_of_mul_eq_mul_left hqnpos (by simpa using hsep)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Natural
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
  WeierstrassCurve.Affine.CoordinateRing
variable {F K : Type*} [Field F] [Field K] {W₁ W₂ : WeierstrassCurve.Affine F}
theorem map_variableChangeIsogeny (f : F →+* K) (C : VariableChange F) (h : C • W₁ = W₂)
    (h' : C.map f • W₁.map f = W₂.map f) :
    (variableChangeIsogeny C h).map f = variableChangeIsogeny (C.map f) h' := by
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, VariableChange.inv_def]
  · simp [variableChangeEquiv_symm_root, VariableChange.inv_def]
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Descent
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
variable {κ : Type*} [Field κ] [IsAlgClosed κ] (p : ℕ) [ExpChar κ p]
theorem exists_descent (n : ℕ) (hn : 1 ≤ n) (hp : 1 < p)
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : Isogeny W W)
    (hsep : φ.separableDegree = 1) (hdeg : φ.degree = p ^ n) :
    ∃ (C : VariableChange κ) (V : WeierstrassCurve κ) (hC : C • W = V) (hC' : C⁻¹ • V = W)
      (h1 : (1 : VariableChange κ) • V.map (iterateFrobenius κ p n) = V),
      (variableChangeIsogeny C hC).comp (φ.comp (variableChangeIsogeny C⁻¹ hC')) =
        (variableChangeIsogeny 1 h1).comp (iterateRelativeFrobeniusIsogeny p V n) := by
  set σ := iterateFrobenius κ p n with hσdef
  have hins : φ.inseparableDegree = p ^ n := by
    have := separableDegree_mul_inseparableDegree φ
    rw [hsep, one_mul, hdeg] at this
    exact this
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins hχ
  have hχdeg : χ.degree = 1 := by
    rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hsep]
  have : (W.map σ).IsElliptic := inferInstance
  obtain ⟨Cl, hl, hχe⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  obtain ⟨β, hβ⟩ := exists_map_eq_mul σ (p ^ n) (Nat.one_lt_pow (by omega) hp)
    (fun x => iterateFrobenius_def p n x) Cl
  have hV : (β • W).map σ = β • W := by
    rw [← map_variableChange, hβ, mul_smul, hl]
  have hC' : β⁻¹ • (β • W) = W := inv_smul_smul β W
  have h1 : (1 : VariableChange κ) • (β • W).map σ = β • W := by rw [one_smul]; exact hV
  refine ⟨β, β • W, rfl, hC', h1, ?_⟩
  have hsub : φ = (variableChangeIsogeny Cl hl).comp (iterateRelativeFrobeniusIsogeny p W n) := by
    rw [hχe]; exact hχ.symm
  have hnat := iterateRelativeFrobeniusIsogeny_comp p (variableChangeIsogeny β⁻¹ hC') n
  have hmap : (β⁻¹).map σ • (β • W).map σ = W.map σ := by
    rw [map_variableChange, hC']
  rw [map_variableChangeIsogeny σ β⁻¹ hC' hmap] at hnat
  rw [hsub, Isogeny.comp_assoc, hnat, ← Isogeny.comp_assoc,
    ← Isogeny.comp_assoc, variableChangeIsogeny_comp, variableChangeIsogeny_comp]
  have hg : β * Cl * (β⁻¹).map σ = 1 := by
    have : (β⁻¹).map σ = (β.map σ)⁻¹ := map_inv (VariableChange.mapHom σ) β
    rw [this, hβ]; group
  apply congrArg (fun f => Isogeny.comp f (iterateRelativeFrobeniusIsogeny p (β • W) n))
  exact (variableChangeIsogeny_inj _ _ _ h1).2 hg
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Match
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
  WeierstrassCurve.Affine.CoordinateRing
variable {F κ : Type*} [Field F] [Finite F] [Field κ] [Algebra F κ] (p : ℕ) [ExpChar κ p]
theorem match_frobenius (n : ℕ) (hq : Nat.card F = p ^ n) (W₁ : WeierstrassCurve F)
    (h1 : (1 : VariableChange κ) • (W₁.map (algebraMap F κ)).map (iterateFrobenius κ p n) =
      W₁.map (algebraMap F κ)) :
    (variableChangeIsogeny 1 h1).comp
        (iterateRelativeFrobeniusIsogeny p (W₁.map (algebraMap F κ)) n) =
      baseChangeFrobenius κ W₁ := by
  have hu : (((1 : VariableChange κ).u : κˣ) : κ) = 1 := rfl
  have hr : (1 : VariableChange κ).r = 0 := rfl
  have hs : (1 : VariableChange κ).s = 0 := rfl
  have ht : (1 : VariableChange κ).t = 0 := rfl
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, hq, hu, hr]
  · simp [variableChangeEquiv_symm_root, hq, hu, hs, ht]
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Degree
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
variable {κ : Type*} [Field κ]
theorem degree_eq_of_rel (W : WeierstrassCurve κ) [W.IsElliptic] (φ : Isogeny W W) (t : ℤ)
    (q : ℕ) (ht : t ^ 2 < 4 * (q : ℤ))
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ + (q : ℤ) • (1 : Hom W W) = 0) :
    φ.degree = q := by
  set f := Hom.ofIsogeny φ with hf
  obtain ⟨T, hT⟩ : ∃ T : ℤ, f * f = T • f - (f.degree : ℤ) • (1 : Hom W W) :=
    ⟨_, Hom.mul_self_eq_polar_smul_sub_degree f⟩
  have hD : f.degree = φ.degree := Hom.degree_ofIsogeny φ
  rw [hD] at hT
  set D : ℤ := (φ.degree : ℤ)
  have hff : f * f = t • f - (q : ℤ) • (1 : Hom W W) := by
    rw [← sub_eq_zero, ← hrel]; abel
  set e : ℤ := T - t with he
  set d : ℤ := D - q with hd
  have h1 : e • f = d • (1 : Hom W W) := by
    have : T • f - D • (1 : Hom W W) = t • f - (q : ℤ) • (1 : Hom W W) := by rw [← hT, hff]
    rw [he, hd, sub_smul, sub_smul]
    rw [sub_eq_sub_iff_sub_eq_sub] at this
    exact this
  have key : (d * d - e * t * d + e * e * q) • (1 : Hom W W) = 0 := by
    have h2 : (e • f) * (e • f) = (d • (1 : Hom W W)) * (d • (1 : Hom W W)) := by rw [h1]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hff, mul_one, smul_sub, smul_smul, smul_smul]
      at h2
    have h3 : (e * e * t) • f = (e * t * d) • (1 : Hom W W) := by
      rw [show e * e * t = (e * t) * e by ring, mul_smul, h1, smul_smul]
    rw [h3] at h2
    rw [add_smul, sub_smul, ← h2]; abel
  have hz : d * d - e * t * d + e * e * q = 0 := by
    rwa [zsmul_one, Int.cast_eq_zero] at key
  have he0 : e = 0 := by
    by_contra hne
    have hpos : 0 < e * e := mul_self_pos.2 hne
    nlinarith [sq_nonneg (2 * d - e * t)]
  have hd0 : d = 0 := by
    rw [he0] at h1 hz
    simpa using hz
  have : D = q := by omega
  have h' : (φ.degree : ℤ) = q := this
  exact_mod_cast h'
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Conj
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
variable {κ : Type*} [Field κ] {W V : WeierstrassCurve κ} [W.IsElliptic] [V.IsElliptic]
noncomputable def conjHom (a : Hom W V) (b : Hom V W) (hba : b.comp a = Hom.id W)
    (hab : a.comp b = Hom.id V) : Hom W W →+* Hom V V where
  toFun x := a.comp (x.comp b)
  map_one' := by rw [Hom.one_def, Hom.id_comp, hab, Hom.one_def]
  map_mul' x y := by
    change a.comp ((x.comp y).comp b) = (a.comp (x.comp b)).comp (a.comp (y.comp b))
    rw [Hom.comp_assoc x y b, Hom.comp_assoc a (x.comp b) (a.comp (y.comp b)),
      Hom.comp_assoc x b (a.comp (y.comp b)), ← Hom.comp_assoc b a (y.comp b), hba, Hom.id_comp]
  map_zero' := by simp [Hom.zero_comp, Hom.comp_zero]
  map_add' x y := by simp [Hom.add_comp, Hom.comp_add]
theorem conj_rel (θ : Isogeny W V) (θ' : Isogeny V W) (h1 : θ'.comp θ = Isogeny.id W)
    (h2 : θ.comp θ' = Isogeny.id V) (φ : Isogeny W W) (t : ℤ) (q : ℤ)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ + q • (1 : Hom W W) = 0) :
    Hom.ofIsogeny (θ.comp (φ.comp θ')) * Hom.ofIsogeny (θ.comp (φ.comp θ')) -
      t • Hom.ofIsogeny (θ.comp (φ.comp θ')) + q • (1 : Hom V V) = 0 := by
  have hba : (Hom.ofIsogeny θ').comp (Hom.ofIsogeny θ) = Hom.id W := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, h1, Hom.id_def]
  have hab : (Hom.ofIsogeny θ).comp (Hom.ofIsogeny θ') = Hom.id V := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, h2, Hom.id_def]
  have := congrArg (conjHom _ _ hba hab) hrel
  rw [map_add, map_sub, map_mul, map_zsmul, map_zsmul, map_one, map_zero] at this
  have e : conjHom _ _ hba hab (Hom.ofIsogeny φ) = Hom.ofIsogeny (θ.comp (φ.comp θ')) := by
    change (Hom.ofIsogeny θ).comp ((Hom.ofIsogeny φ).comp (Hom.ofIsogeny θ')) = _
    rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny]
  rw [e] at this
  exact this
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Trace
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
variable {F κ : Type*} [Field F] [Finite F] [Field κ] [Algebra F κ]
theorem frobeniusTrace_eq_of_rel (W₁ : WeierstrassCurve F) [W₁.IsElliptic] (t : ℤ)
    (Φ : Isogeny (W₁.map (algebraMap F κ)) (W₁.map (algebraMap F κ)))
    (hΦ : Φ = (frobeniusIsogeny W₁).map (algebraMap F κ))
    (hrel : Hom.ofIsogeny Φ * Hom.ofIsogeny Φ - t • Hom.ofIsogeny Φ +
      (Nat.card F : ℤ) • (1 : Hom (W₁.map (algebraMap F κ)) (W₁.map (algebraMap F κ))) = 0) :
    W₁.frobeniusTrace = t := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W₁
  have h2 : Hom.ofIsogeny (frobeniusIsogeny W₁) * Hom.ofIsogeny (frobeniusIsogeny W₁) =
      W₁.frobeniusTrace • Hom.ofIsogeny (frobeniusIsogeny W₁) -
        (Nat.card F : ℤ) • (1 : Hom W₁ W₁) := by
    rw [Hom.mul_def, h, Hom.one_def, natCast_zsmul]
  have h' := congrArg (Hom.mapRingHom (algebraMap F κ)) h2
  rw [map_mul, map_sub, map_zsmul, map_zsmul, map_one] at h'
  simp only [Hom.mapRingHom_apply, Hom.ofIsogeny_map] at h'
  rw [← hΦ] at h'
  have h3 : (W₁.frobeniusTrace - t) • Hom.ofIsogeny Φ = 0 := by
    rw [sub_smul]
    rw [h'] at hrel
    have key : W₁.frobeniusTrace • Hom.ofIsogeny Φ - t • Hom.ofIsogeny Φ =
        W₁.frobeniusTrace • Hom.ofIsogeny Φ - (Nat.card F : ℤ) • (1 : Hom _ _) -
          t • Hom.ofIsogeny Φ + (Nat.card F : ℤ) • (1 : Hom _ _) := by abel
    rw [key]; exact hrel
  rw [zsmul_eq_mul] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have : (W₁.frobeniusTrace - t : ℤ) = 0 := by exact_mod_cast h4
    omega
  · exact absurd h4 (Hom.ofIsogeny_ne_zero _)
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Bridge.Basic
section
noncomputable section
namespace RamanujanPetersson
theorem traceFrob_eq_frobeniusTrace {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] : traceFrob W = W.frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_eq_card_point, traceFrob, Nat.card_eq_fintype_card (α := F)]
theorem shortW_isElliptic {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (hx : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  refine ⟨?_⟩
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, shortW]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  rw [hΔ]
  exact (isUnit_iff_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 h16) hx))
theorem autCard_eq_card_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    autCard x =
      Nat.card (TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)ˣ := by
  obtain ⟨a, b⟩ := x
  simp only at hx ⊢
  have := shortW_isElliptic h2 a b hx
  have hmem : ∀ u : Fˣ, scaleAB u (a, b) = (a, b) →
      (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) ∈ (shortW a b).autGroup := by
    intro u hu
    rw [MulAction.mem_stabilizer_iff]
    simp only [scaleAB, Prod.mk.injEq] at hu
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
      simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, shortW, hu.1, hu.2]
  have hback : ∀ C : WeierstrassCurve.VariableChange F, C ∈ (shortW a b).autGroup →
      C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ scaleAB C.u⁻¹ (a, b) = (a, b) := by
    intro C hC
    rw [MulAction.mem_stabilizer_iff] at hC
    have h1 := congrArg WeierstrassCurve.a₁ hC
    have h2' := congrArg WeierstrassCurve.a₂ hC
    have h3' := congrArg WeierstrassCurve.a₃ hC
    have h4 := congrArg WeierstrassCurve.a₄ hC
    have h6 := congrArg WeierstrassCurve.a₆ hC
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW] at h1 h2' h3' h4 h6
    have hu : ∀ n : ℕ, ((C.u⁻¹ : Fˣ) : F) ^ n ≠ 0 := fun n => pow_ne_zero _ (Units.ne_zero _)
    have hs : C.s = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (0 + 2 * C.s) = 0 := h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (Units.ne_zero _)
      · simpa [h2] using h
    have hr : C.r = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (0 - C.s * 0 + 3 * C.r - C.s ^ 2) = 0 := h2'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hu 2)
      · simpa [hs, h3] using h
    have ht : C.t = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (0 + C.r * 0 + 2 * C.t) = 0 := h3'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hu 3)
      · simpa [h2] using h
    refine ⟨hr, hs, ht, ?_⟩
    simp only [hr, hs, ht] at h4 h6
    simp only [scaleAB, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · simpa using h4
    · simpa using h6
  let f : {u : Fˣ // scaleAB u (a, b) = (a, b)} → (shortW a b).autGroup :=
    fun u => ⟨⟨u.1⁻¹, 0, 0, 0⟩, hmem u.1 u.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      have := congrArg (fun C : (shortW a b).autGroup => C.1.u) huv
      simp only [f] at this
      exact Subtype.ext (inv_injective this)
    · rintro ⟨C, hC⟩
      obtain ⟨hr, hs, ht, hab⟩ := hback C hC
      refine ⟨⟨C.u⁻¹, hab⟩, ?_⟩
      apply Subtype.ext
      cases C
      simp only at hr hs ht
      subst hr hs ht
      simp [f]
  calc autCard (a, b) = Nat.card {u : Fˣ // scaleAB u (a, b) = (a, b)} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    _ = Nat.card (shortW a b).autGroup := Nat.card_congr (Equiv.ofBijective f hf)
    _ = _ := Nat.card_congr (TauCeti.Isogeny.Hom.autGroupEquivUnits (shortW a b).toAffine).toEquiv
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Main
section
section
namespace RamanujanPetersson.PB
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine
theorem exists_short_of_trace {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (W₁ : WeierstrassCurve F) [W₁.IsElliptic] :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = traceFrob W₁ := by
  let : Invertible (2 : F) := invertibleOfNonzero h2
  let : Invertible (3 : F) := invertibleOfNonzero h3
  set D := W₁.toShortNF
  have hS : (D • W₁).IsShortNF := W₁.toShortNF_spec
  have hV : shortW (D • W₁).a₄ (D • W₁).a₆ = D • W₁ := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ rfl rfl
    · exact (a₁_of_isShortNF _).symm
    · exact (a₂_of_isShortNF _).symm
    · exact (a₃_of_isShortNF _).symm
  refine ⟨((D • W₁).a₄, (D • W₁).a₆), ?_, ?_⟩
  · have h := (D • W₁).isUnit_Δ.ne_zero
    rw [Δ_of_isShortNF] at h
    intro h0; apply h; simp only at h0; rw [h0]; ring
  · have : (shortW (D • W₁).a₄ (D • W₁).a₆).IsElliptic := by rw [hV]; infer_instance
    simp only
    rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace, hV]
    exact variableChange_frobeniusTrace W₁ D
theorem exists_traceFrob_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W W)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W W) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  have hp : p.Prime := Fact.out
  have : ExpChar κ p := ExpChar.prime hp
  have hq : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hdeg : φ.degree = p ^ n :=
    degree_eq_of_rel W φ t (p ^ n) (by rw [← hq]; exact ht) (by rw [← hq]; exact hrel)
  obtain ⟨C, V, hC, hC', h1, hEq⟩ := exists_descent p n hn hp.one_lt W φ hφ hdeg
  have hV : V.map (iterateFrobenius κ p n) = V := by rw [one_smul] at h1; exact h1
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  let ι0 : GaloisField p n →ₐ[ZMod p] κ := IsAlgClosed.lift
  let ι : GaloisField p n →+* κ := ι0.toRingHom
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  obtain ⟨W₁, hW₁⟩ := exists_model ι (iterateFrobenius κ p n)
    (fun x => by rw [iterateFrobenius_def, hcard]) V hV
  let : Algebra (GaloisField p n) κ := ι.toAlgebra
  have hW₁' : W₁.map (algebraMap (GaloisField p n) κ) = V := hW₁
  have hell : (C • W).IsElliptic := inferInstance
  subst hW₁'
  have hell1 : (W₁.map (algebraMap (GaloisField p n) κ)).IsElliptic := hC ▸ hell
  have : W₁.IsElliptic := by
    rw [isElliptic_iff] at hell1 ⊢
    rw [map_Δ] at hell1
    rw [isUnit_iff_ne_zero] at hell1 ⊢
    intro h0; apply hell1; rw [h0, map_zero]
  have hq' : Nat.card (GaloisField p n) = p ^ n := by rw [Nat.card_eq_fintype_card]; exact hcard
  rw [match_frobenius p n hq' W₁ h1] at hEq
  have hinv2 : (C⁻¹)⁻¹ • W = W₁.map (algebraMap (GaloisField p n) κ) := by rw [inv_inv]; exact hC
  have e1 := variableChangeIsogeny_inv_comp C hC hC'
  have e2 := variableChangeIsogeny_inv_comp C⁻¹ hC' hinv2
  have e3 : variableChangeIsogeny (C⁻¹)⁻¹ hinv2 = variableChangeIsogeny C hC :=
    (variableChangeIsogeny_inj _ _ _ _).2 (inv_inv C)
  rw [e3] at e2
  have rel := conj_rel (variableChangeIsogeny C hC) (variableChangeIsogeny C⁻¹ hC') e1 e2 φ t
    ((p : ℤ) ^ n) hrel
  rw [hEq] at rel
  have htr : W₁.frobeniusTrace = t := by
    refine frobeniusTrace_eq_of_rel (κ := κ) W₁ t (baseChangeFrobenius κ W₁)
      (baseChangeFrobenius_def W₁) ?_
    have : (Nat.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by rw [hq']; push_cast; rfl
    rw [this]; exact rel
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    have : ((2 : ℕ) : GaloisField p n) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (GaloisField p n) p]
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    exact_mod_cast this
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    have : ((3 : ℕ) : GaloisField p n) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (GaloisField p n) p]
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega
    exact_mod_cast this
  obtain ⟨x, hx, hxt⟩ := exists_short_of_trace h2 h3 W₁
  refine ⟨x, hx, ?_⟩
  rw [hxt, traceFrob_eq_frobeniusTrace, htr]
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CharP
section
section
namespace RamanujanPetersson
open TauCeti.Isogeny in
theorem exists_separableDegree_eq_one_root (p : ℕ) [Fact p.Prime] (_hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (c : ℤ)
    (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hγ : γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom
      W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  have : Fact (p.Prime) := inferInstance
  refine exists_sepDeg_one_aux p n hn t hpt ht W (γ - c • (1 : Hom W.toAffine W.toAffine)) ?_
  rw [← hγ]
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, add_smul]
  module
open TauCeti.Isogeny in
theorem exists_traceFrob_eq_of_separableDegree_eq_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  exact PB.exists_traceFrob_eq p hp5 n hn t ht W φ hφ hrel
theorem exists_traceFrob_eq_of_endomorphism (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (c : ℤ)
    (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hγ : γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom
      W.toAffine W.toAffine) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  obtain ⟨φ, hφ, hrel⟩ := exists_separableDegree_eq_one_root p hp5 n hn t hpt ht W c γ hγ
  exact exists_traceFrob_eq_of_separableDegree_eq_one p hp5 n hn t ht W φ hφ hrel
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Lattice
section
noncomputable section
namespace RamanujanPetersson.CM
def cmPi (t : ℤ) (q : ℕ) : ℂ :=
  ((t : ℂ) + Complex.I * ((Real.sqrt (4 * q - t ^ 2) : ℝ) : ℂ)) / 2
theorem cmPi_im_pos {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) : 0 < (cmPi t q).im := by
  have h : (0 : ℝ) < 4 * q - t ^ 2 := by
    have : ((t ^ 2 : ℤ) : ℝ) < ((4 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at this; linarith
  simp [cmPi, Real.sqrt_pos.mpr h]
theorem cmPi_sq {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    cmPi t q ^ 2 = (t : ℂ) * cmPi t q - q := by
  have h : (0 : ℝ) ≤ 4 * q - t ^ 2 := by
    have : ((t ^ 2 : ℤ) : ℝ) < ((4 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at this; linarith
  have hs : (((Real.sqrt (4 * q - t ^ 2) : ℝ) : ℂ)) ^ 2 = 4 * q - (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h]; push_cast; ring
  unfold cmPi
  linear_combination (-1 / 4 : ℂ) * hs +
    (1/4 : ℂ) * ((Real.sqrt (4 * q - t ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
theorem cmPi_indep {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    LinearIndependent ℝ ![cmPi t q, 1] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have him := congrArg Complex.im hab
  have hre := congrArg Complex.re hab
  have hp := cmPi_im_pos ht
  have him' : a = 0 ∨ (cmPi t q).im = 0 := by simpa using him
  rcases him' with h | h
  · subst h
    exact ⟨rfl, by simpa using hre⟩
  · exact absurd h hp.ne'
def cmLattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) : PeriodPair where
  ω₁ := cmPi t q
  ω₂ := 1
  indep := cmPi_indep ht
theorem cmLattice_lattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    (cmLattice ht).lattice = Submodule.span ℤ {cmPi t q, 1} := (rfl)
theorem mul_mem_cmLattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) (a b : ℤ) :
    ∀ l ∈ (cmLattice ht).lattice, ((a : ℂ) + b * cmPi t q) * l ∈ (cmLattice ht).lattice := by
  intro l hl
  rw [cmLattice_lattice] at hl ⊢
  induction hl using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have : ((a : ℂ) + b * cmPi t q) * cmPi t q =
          ((a + b * t : ℤ) : ℂ) * cmPi t q + ((-(b * q) : ℤ) : ℂ) * 1 := by
        push_cast; linear_combination (b : ℂ) * cmPi_sq ht
      rw [this]
      refine Submodule.add_mem _ ?_ ?_ <;> rw [← zsmul_eq_mul]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have : ((a : ℂ) + b * cmPi t q) * 1 = (b : ℤ) • cmPi t q + (a : ℤ) • (1 : ℂ) := by
        simp [zsmul_eq_mul]; ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
theorem cmLattice_eq_periodPair {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    cmLattice ht = (⟨cmPi t q, cmPi_im_pos ht⟩ : UpperHalfPlane).periodPair :=
  PeriodPair.ext (by rw [UpperHalfPlane.periodPair_ω₁]; rfl)
    (by rw [UpperHalfPlane.periodPair_ω₂]; rfl)
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.JIntegral
section
noncomputable section
namespace RamanujanPetersson.CM
theorem isIntegral_j_cmLattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    IsIntegral ℤ (cmLattice ht).weierstrassCurve.j := by
  obtain ⟨c, N, hN, hN2, hNsq⟩ := exists_nonsquare_norm ht
  have : NeZero N := ⟨by omega⟩
  set τ : UpperHalfPlane := ⟨cmPi t q, cmPi_im_pos ht⟩
  rw [cmLattice_eq_periodPair, UpperHalfPlane.weierstrassCurve_j_periodPair]
  refine Kronecker.isIntegral_jFun_of_fixed hNsq !![t + c, -(q : ℤ); 1, c] ?_ ?_ τ ?_
  · rw [Matrix.det_fin_two_of]; push_cast [hN]; ring
  · intro k hk
    have := hk 1 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one] at this
    exact isUnit_of_dvd_one this
  · have hsq := cmPi_sq ht
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    change ((t + c : ℤ) : ℂ) * cmPi t q + ((-(q : ℤ) : ℤ) : ℂ) =
      cmPi t q * (((1 : ℤ) : ℂ) * cmPi t q + (c : ℂ))
    push_cast
    linear_combination -hsq
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.EllipticCurve.Complex.CosetSum
section
noncomputable section
open scoped PeriodPair
namespace PeriodPair
variable {L L' : PeriodPair}
def repsEquiv (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice) :
    S × L.lattice ≃ L'.lattice :=
  Equiv.ofBijective (fun p => ⟨p.1.1 + p.2.1, add_mem (hS _ p.1.2) (hle p.2.2)⟩) (by
    constructor
    · rintro ⟨⟨s, hs⟩, l, hl⟩ ⟨⟨s', hs'⟩, l', hl'⟩ h
      simp only [Subtype.mk.injEq] at h
      have h1 := (hrep (s + l) (add_mem (hS _ hs) (hle hl))).unique
        ⟨hs, by simpa using hl⟩ ⟨hs', by rw [h]; simpa using hl'⟩
      subst h1
      have : l = l' := by simpa using h
      subst this
      rfl
    · rintro ⟨w, hw⟩
      obtain ⟨s, ⟨hs, hws⟩, -⟩ := hrep w hw
      exact ⟨⟨⟨s, hs⟩, ⟨w - s, hws⟩⟩, by simp⟩)
lemma eq_sum_of_hasSum_reps (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {f : ℂ → ℂ} {a : ℂ} {g : ℂ → ℂ} (hf : HasSum (fun w : L'.lattice => f w) a)
    (hg : ∀ s ∈ S, HasSum (fun l : L.lattice => f (s + l)) (g s)) :
    a = ∑ s ∈ S, g s := by
  have h1 := ((repsEquiv hle S hS hrep).hasSum_iff.mpr hf)
  have h2 := h1.prod_fiberwise (g := fun s : S => g s) (fun s => hg s.1 s.2)
  rw [← Finset.sum_coe_sort]
  exact (hasSum_fintype _).unique h2 |>.symm
theorem weierstrassP_eq_sum_of_le (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {z : ℂ} (_hz : z ∉ L'.lattice) :
    ℘[L'] z = ∑ s ∈ S, (℘[L] (z + s) - ℘[L] s) := by
  refine eq_sum_of_hasSum_reps hle S hS hrep (f := fun w => 1 / (z + w) ^ 2 - 1 / w ^ 2) ?_ ?_
  · have := (Equiv.neg L'.lattice).hasSum_iff.mpr (L'.hasSum_weierstrassP z)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  · intro s _
    have h1 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP (z + s))
    have h2 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP s)
    convert h1.sub h2 using 1
    funext l
    simp only [Function.comp_def, Equiv.neg_apply, NegMemClass.coe_neg, sub_neg_eq_add]
    rw [sub_sub_sub_cancel_right]
    congr 2
    ring
theorem derivWeierstrassP_eq_sum_of_le (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {z : ℂ} (_hz : z ∉ L'.lattice) :
    ℘'[L'] z = ∑ s ∈ S, ℘'[L] (z + s) := by
  refine eq_sum_of_hasSum_reps hle S hS hrep (f := fun w => -2 / (z + w) ^ 3) ?_ ?_
  · have := (Equiv.neg L'.lattice).hasSum_iff.mpr (L'.hasSum_derivWeierstrassP z)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  · intro s _
    have h1 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_derivWeierstrassP (z + s))
    simpa [Function.comp_def, sub_eq_add_neg, add_assoc] using h1
theorem exists_finset_reps_of_le (hle : L.lattice ≤ L'.lattice) :
    ∃ S : Finset ℂ, (∀ s ∈ S, s ∈ L'.lattice) ∧
      ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice := by
  classical
  set b := L.latticeBasis.ofZLatticeBasis ℝ L.lattice with hb
  have hspan : Submodule.span ℤ (Set.range b) = L.lattice := L.latticeBasis.ofZLatticeBasis_span ℝ
  have hdisc : IsDiscrete (L'.lattice : Set ℂ) := by
    exact isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L'.lattice)
  have hfin : (ZSpan.fundamentalDomain b ∩ (L'.lattice : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed hdisc (ZSpan.fundamentalDomain_isBounded b)
      L'.isClosed_lattice
  refine ⟨hfin.toFinset, fun s hs => (Set.Finite.mem_toFinset hfin).mp hs |>.2, fun w hw => ?_⟩
  have hfl : ∀ x : ℂ, (ZSpan.floor b x : ℂ) ∈ L.lattice := fun x => by
    rw [← hspan]; exact (ZSpan.floor b x).2
  refine ⟨ZSpan.fract b w, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨ZSpan.fract_mem_fundamentalDomain b w, by
      rw [ZSpan.fract_apply]; exact sub_mem hw (hle (hfl w))⟩
  · rw [ZSpan.fract_apply, sub_sub_cancel]; exact hfl w
  · rintro s ⟨hs, hws⟩
    rw [Set.Finite.mem_toFinset] at hs
    have hs' := (ZSpan.fract_eq_self.mpr hs.1).symm
    have : ZSpan.fract b s = ZSpan.fract b w := by
      rw [ZSpan.fract_eq_fract, hspan]
      have : -s + w = w - s := by ring
      rw [this]; exact hws
    exact hs'.trans this
end PeriodPair
end
end

-- RamanujanPetersson.EllipticCurve.RationalHom
section
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine
variable {k : Type*} [Field k]
def RatFunOn (W : WeierstrassCurve.Affine k) (B : Set k) (f : k → k → k) : Prop :=
  ∃ n d : k[X][Y], ∀ x y, W.Nonsingular x y → x ∉ B →
    d.evalEval x y ≠ 0 ∧ f x y = n.evalEval x y / d.evalEval x y
namespace RatFunOn
variable {W : WeierstrassCurve.Affine k} {B B' : Set k} {f g : k → k → k}
theorem mono (h : RatFunOn W B f) (hB : B ⊆ B') : RatFunOn W B' f := by
  obtain ⟨n, d, h⟩ := h
  exact ⟨n, d, fun x y hxy hx ↦ h x y hxy (fun hx' ↦ hx (hB hx'))⟩
theorem const (c : k) : RatFunOn W B (fun _ _ ↦ c) :=
  ⟨CC c, 1, fun x y _ _ ↦ by simp⟩
theorem coordX : RatFunOn W B (fun x _ ↦ x) :=
  ⟨C X, 1, fun x y _ _ ↦ by simp [evalEval_C]⟩
theorem coordY : RatFunOn W B (fun _ y ↦ y) :=
  ⟨X, 1, fun x y _ _ ↦ by simp⟩
theorem add (hf : RatFunOn W B f) (hg : RatFunOn W B g) :
    RatFunOn W B (fun x y ↦ f x y + g x y) := by
  obtain ⟨n₁, d₁, h₁⟩ := hf
  obtain ⟨n₂, d₂, h₂⟩ := hg
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd₁, e₁⟩ := h₁ x y hxy hx
  obtain ⟨hd₂, e₂⟩ := h₂ x y hxy hx
  simp only [evalEval_add, evalEval_mul]
  refine ⟨mul_ne_zero hd₁ hd₂, ?_⟩
  rw [e₁, e₂]
  field_simp
theorem neg (hf : RatFunOn W B f) : RatFunOn W B (fun x y ↦ -f x y) := by
  obtain ⟨n, d, h⟩ := hf
  refine ⟨-n, d, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd, e⟩ := h x y hxy hx
  simp only [evalEval_neg]
  exact ⟨hd, by rw [e, neg_div]⟩
theorem sub (hf : RatFunOn W B f) (hg : RatFunOn W B g) :
    RatFunOn W B (fun x y ↦ f x y - g x y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem mul (hf : RatFunOn W B f) (hg : RatFunOn W B g) :
    RatFunOn W B (fun x y ↦ f x y * g x y) := by
  obtain ⟨n₁, d₁, h₁⟩ := hf
  obtain ⟨n₂, d₂, h₂⟩ := hg
  refine ⟨n₁ * n₂, d₁ * d₂, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd₁, e₁⟩ := h₁ x y hxy hx
  obtain ⟨hd₂, e₂⟩ := h₂ x y hxy hx
  simp only [evalEval_mul]
  exact ⟨mul_ne_zero hd₁ hd₂, by rw [e₁, e₂, div_mul_div_comm]⟩
theorem div (hf : RatFunOn W B f) (hg : RatFunOn W B g)
    (hg0 : ∀ x y, W.Nonsingular x y → x ∉ B → g x y ≠ 0) :
    RatFunOn W B (fun x y ↦ f x y / g x y) := by
  obtain ⟨n₁, d₁, h₁⟩ := hf
  obtain ⟨n₂, d₂, h₂⟩ := hg
  refine ⟨n₁ * d₂, d₁ * n₂, fun x y hxy hx ↦ ?_⟩
  obtain ⟨hd₁, e₁⟩ := h₁ x y hxy hx
  obtain ⟨hd₂, e₂⟩ := h₂ x y hxy hx
  have hn₂ : n₂.evalEval x y ≠ 0 := by
    intro h0
    apply hg0 x y hxy hx
    rw [e₂, h0, zero_div]
  simp only [evalEval_mul]
  refine ⟨mul_ne_zero hd₁ hn₂, ?_⟩
  rw [e₁, e₂]
  field_simp
theorem pow (hf : RatFunOn W B f) (n : ℕ) : RatFunOn W B (fun x y ↦ f x y ^ n) := by
  induction n with
  | zero => simpa using const (W := W) (B := B) (1 : k)
  | succ n ih => simpa only [pow_succ] using ih.mul hf
theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → k → k → k}
    (h : ∀ i ∈ s, RatFunOn W B (f i)) : RatFunOn W B (fun x y ↦ ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (W := W) (B := B) (0 : k)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
theorem evalEval (p : k[X][Y]) (hf : RatFunOn W B f) (hg : RatFunOn W B g) :
    RatFunOn W B (fun x y ↦ p.evalEval (f x y) (g x y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalEval_add] using hp.add hq
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add, evalEval_add] using ha.add hb
    | monomial m c =>
      convert ((const c).mul (hf.pow m)).mul (hg.pow n) using 1
      funext x y
      simp only [Polynomial.evalEval, eval_monomial, eval_mul, eval_pow, eval_C]
end RatFunOn
variable [DecidableEq k] {W₁ W₂ W₃ : WeierstrassCurve.Affine k}
def IsRationalHom (φ : W₁.Point →+ W₂.Point) : Prop :=
  φ = 0 ∨ ∃ (nX dX nY dY : k[X][Y]) (B : Set k), B.Finite ∧
    ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧
        ∃ h' : W₂.Nonsingular (nX.evalEval x y / dX.evalEval x y)
            (nY.evalEval x y / dY.evalEval x y), φ (.some x y h) = .some _ _ h'
theorem isRationalHom_zero : IsRationalHom (0 : W₁.Point →+ W₂.Point) :=
  Or.inl rfl
theorem IsRationalHom.of_ratFunOn {φ : W₁.Point →+ W₂.Point} {B : Set k} (hB : B.Finite)
    {fX fY : k → k → k} (hX : RatFunOn W₁ B fX) (hY : RatFunOn W₁ B fY)
    (hφ : ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      ∃ h' : W₂.Nonsingular (fX x y) (fY x y), φ (.some x y h) = .some _ _ h') :
    IsRationalHom φ := by
  obtain ⟨nX, dX, hX⟩ := hX
  obtain ⟨nY, dY, hY⟩ := hY
  refine Or.inr ⟨nX, dX, nY, dY, B, hB, fun x y h hx ↦ ?_⟩
  obtain ⟨hdX, eX⟩ := hX x y h hx
  obtain ⟨hdY, eY⟩ := hY x y h hx
  refine ⟨hdX, hdY, ?_⟩
  have key : ∀ a b : k, fX x y = a → fY x y = b →
      ∃ h' : W₂.Nonsingular a b, φ (.some x y h) = .some _ _ h' := by
    rintro _ _ rfl rfl
    exact hφ x y h hx
  exact key _ _ eX eY
theorem isRationalHom_id : IsRationalHom (AddMonoidHom.id W₁.Point) :=
  IsRationalHom.of_ratFunOn (B := ∅) Set.finite_empty RatFunOn.coordX RatFunOn.coordY
    (fun _x _y h _ ↦ ⟨h, rfl⟩)
theorem finite_preimage_of_finite_ker {G H : Type*} [AddGroup G] [AddGroup H] (φ : G →+ H)
    (hK : (φ ⁻¹' {0}).Finite) {T : Set H} (hT : T.Finite) : (φ ⁻¹' T).Finite := by
  classical
  refine (hT.biUnion fun Q _ ↦ (show Set.Finite (if h : ∃ P, φ P = Q
      then (fun K ↦ h.choose + K) '' (φ ⁻¹' {0}) else ∅) from ?_)).subset ?_
  · split_ifs
    · exact hK.image _
    · exact Set.finite_empty
  · intro P hP
    simp only [Set.mem_iUnion]
    refine ⟨φ P, hP, ?_⟩
    have h : ∃ P', φ P' = φ P := ⟨P, rfl⟩
    rw [dite_eq_left h]
    refine ⟨-h.choose + P, ?_, by simp⟩
    simp [h.choose_spec]
omit [DecidableEq k] in
theorem finite_points_xCoord (W : WeierstrassCurve.Affine k) (a : k) :
    {P : W.Point | P ≠ 0 ∧ Point.xCoord P = a}.Finite := by
  by_cases hne : {P : W.Point | P ≠ 0 ∧ Point.xCoord P = a}.Nonempty
  · obtain ⟨Q, hQ0, hQ⟩ := hne
    refine (Set.toFinite {Q, -Q}).subset ?_
    rintro P ⟨hP0, hP⟩
    have eP := Point.some_coords hP0
    have eQ := Point.some_coords hQ0
    rcases (Point.X_eq_iff (h₁ := Point.nonsingular_coords hP0)
      (h₂ := Point.nonsingular_coords hQ0)).1 (hP.trans hQ.symm) with h | h
    · exact Or.inl (eP.symm.trans (h.trans eQ))
    · exact Or.inr (eP.symm.trans (h.trans (congrArg Neg.neg eQ)))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty
omit [DecidableEq k] in
theorem finite_points_xCoord_mem (W : WeierstrassCurve.Affine k) {B : Set k} (hB : B.Finite) :
    {P : W.Point | P ≠ 0 ∧ Point.xCoord P ∈ B}.Finite := by
  refine (hB.biUnion fun a _ ↦ finite_points_xCoord W a).subset ?_
  rintro P ⟨h0, hP⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, hP, h0, rfl⟩
theorem IsRationalHom.comp {φ : W₁.Point →+ W₂.Point} {ψ : W₂.Point →+ W₃.Point}
    (hφ : IsRationalHom φ) (hψ : IsRationalHom ψ) : IsRationalHom (ψ.comp φ) := by
  rcases hφ with rfl | ⟨nX, dX, nY, dY, B₁, hB₁, h₁⟩
  · rw [AddMonoidHom.comp_zero]; exact isRationalHom_zero
  rcases hψ with rfl | ⟨nX', dX', nY', dY', B₂, hB₂, h₂⟩
  · rw [AddMonoidHom.zero_comp]; exact isRationalHom_zero
  set fX : k → k → k := fun x y ↦ nX.evalEval x y / dX.evalEval x y with hfX
  set fY : k → k → k := fun x y ↦ nY.evalEval x y / dY.evalEval x y with hfY
  have hker : (φ ⁻¹' {0}).Finite := by
    refine ((finite_points_xCoord_mem W₁ hB₁).insert 0).subset ?_
    intro P hP
    by_cases h0 : P = 0
    · exact Or.inl h0
    · right
      refine ⟨h0, by_contra fun hx ↦ ?_⟩
      rcases P with _ | ⟨x, y, h⟩
      · exact h0 rfl
      · obtain ⟨_, _, h', e⟩ := h₁ x y h (by rwa [Point.xCoord_some] at hx)
        have : φ (.some x y h) = 0 := hP
        rw [e] at this
        exact absurd this (by simp [])
  set T : Set W₂.Point := {Q | Q ≠ 0 ∧ Point.xCoord Q ∈ B₂} with hT
  have hTfin : T.Finite := finite_points_xCoord_mem W₂ hB₂
  have hfin : (φ ⁻¹' T).Finite := finite_preimage_of_finite_ker φ hker hTfin
  set B : Set k := B₁ ∪ Point.xCoord '' (φ ⁻¹' T) with hB
  have hBfin : B.Finite := hB₁.union (hfin.image _)
  have key : ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      dX.evalEval x y ≠ 0 ∧ dY.evalEval x y ≠ 0 ∧ ∃ h' : W₂.Nonsingular (fX x y) (fY x y),
        φ (.some x y h) = .some _ _ h' ∧ fX x y ∉ B₂ := by
    intro x y h hx
    have hx1 : x ∉ B₁ := fun m ↦ hx (Or.inl m)
    obtain ⟨hdX, hdY, h', e⟩ := h₁ x y h hx1
    refine ⟨hdX, hdY, h', e, fun hm ↦ hx (Or.inr ⟨.some x y h, ?_, Point.xCoord_some h⟩)⟩
    change φ (.some x y h) ∈ T
    rw [e]
    exact ⟨by simp [], by rwa [Point.xCoord_some]⟩
  have rX : RatFunOn W₁ B fX := ⟨nX, dX, fun x y h hx ↦ ⟨(key x y h hx).1, rfl⟩⟩
  have rY : RatFunOn W₁ B fY := ⟨nY, dY, fun x y h hx ↦ ⟨(key x y h hx).2.1, rfl⟩⟩
  have hnz : ∀ (x y : k) (h : W₁.Nonsingular x y), x ∉ B →
      dX'.evalEval (fX x y) (fY x y) ≠ 0 ∧ dY'.evalEval (fX x y) (fY x y) ≠ 0 := by
    intro x y h hx
    obtain ⟨_, _, h', _, hm⟩ := key x y h hx
    obtain ⟨a, b, _⟩ := h₂ _ _ h' hm
    exact ⟨a, b⟩
  refine IsRationalHom.of_ratFunOn hBfin
    (fX := fun x y ↦ nX'.evalEval (fX x y) (fY x y) / dX'.evalEval (fX x y) (fY x y))
    (fY := fun x y ↦ nY'.evalEval (fX x y) (fY x y) / dY'.evalEval (fX x y) (fY x y))
    ((RatFunOn.evalEval nX' rX rY).div (RatFunOn.evalEval dX' rX rY)
      (fun x y h hx ↦ (hnz x y h hx).1))
    ((RatFunOn.evalEval nY' rX rY).div (RatFunOn.evalEval dY' rX rY)
      (fun x y h hx ↦ (hnz x y h hx).2)) ?_
  intro x y h hx
  obtain ⟨_, _, h', e, hm⟩ := key x y h hx
  obtain ⟨_, _, h'', e'⟩ := h₂ _ _ h' hm
  refine ⟨h'', ?_⟩
  rw [AddMonoidHom.comp_apply, e, e']
theorem isRationalHom_addEquivVariableChange (W : WeierstrassCurve k) (C : VariableChange k) :
    IsRationalHom (W₁ := (C • W).toAffine) (W₂ := W.toAffine)
      (Point.addEquivVariableChange W C).toAddMonoidHom := by
  refine IsRationalHom.of_ratFunOn (B := ∅) Set.finite_empty
    (fX := fun x _ ↦ (C.u : k) ^ 2 * x + C.r)
    (fY := fun x y ↦ (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t)
    (((RatFunOn.const _).mul RatFunOn.coordX).add (RatFunOn.const _))
    ((((RatFunOn.const _).mul RatFunOn.coordY).add
      ((RatFunOn.const _).mul RatFunOn.coordX)).add (RatFunOn.const _)) ?_
  intro x y h _
  exact ⟨(variableChange_nonsingular W C x y).mpr h, by simp⟩
theorem isRationalHom_addEquivVariableChange_symm (W : WeierstrassCurve k) (C : VariableChange k) :
    IsRationalHom (W₁ := W.toAffine) (W₂ := (C • W).toAffine)
      (Point.addEquivVariableChange W C).symm.toAddMonoidHom := by
  refine IsRationalHom.of_ratFunOn (B := ∅) Set.finite_empty
    (fX := fun x _ ↦ ((C⁻¹).u : k) ^ 2 * x + (C⁻¹).r)
    (fY := fun x y ↦ ((C⁻¹).u : k) ^ 3 * y + ((C⁻¹).u : k) ^ 2 * (C⁻¹).s * x + (C⁻¹).t)
    (((RatFunOn.const _).mul RatFunOn.coordX).add (RatFunOn.const _))
    ((((RatFunOn.const _).mul RatFunOn.coordY).add
      ((RatFunOn.const _).mul RatFunOn.coordX)).add (RatFunOn.const _)) ?_
  intro x y h _
  exact ⟨(variableChange_nonsingular (C • W) C⁻¹ x y).mpr ((inv_smul_smul C W).symm ▸ h),
    by simp⟩
end WeierstrassCurve.Affine
end
end

-- RamanujanPetersson.EllipticCurve.Complex.Multiplication
section
noncomputable section
open scoped PeriodPair
section
namespace PeriodPair
end PeriodPair
open PeriodPair
open WeierstrassCurve.Affine
theorem WeierstrassCurve.Affine.RatFunOn.congr {k : Type*} [Field k]
    {W : WeierstrassCurve.Affine k} {B : Set k} {f g : k → k → k} (hf : RatFunOn W B f)
    (h : ∀ x y, W.Nonsingular x y → x ∉ B → f x y = g x y) : RatFunOn W B g := by
  obtain ⟨n, d, hnd⟩ := hf
  exact ⟨n, d, fun x y hn hx => ⟨(hnd x y hn hx).1, (h x y hn hx).symm.trans (hnd x y hn hx).2⟩⟩
section translation
variable {k : Type*} [Field k] [DecidableEq k] (W : WeierstrassCurve.Affine k)
theorem PeriodPair.ratFunOn_slope_const (xQ yQ : k) :
    RatFunOn W {xQ} (fun x y ↦ W.slope x xQ y yQ) := by
  refine ((RatFunOn.coordY.sub (RatFunOn.const yQ)).div (RatFunOn.coordX.sub (RatFunOn.const xQ))
    ?_).congr ?_
  · intro x y _ hx
    exact sub_ne_zero.mpr hx
  · intro x y _ hx
    exact (W.slope_of_X_ne hx).symm
theorem PeriodPair.ratFunOn_addX_const (xQ yQ : k) :
    RatFunOn W {xQ} (fun x y ↦ W.addX x xQ (W.slope x xQ y yQ)) := by
  have hl := ratFunOn_slope_const W xQ yQ
  exact ((((hl.pow 2).add ((RatFunOn.const W.a₁).mul hl)).sub (RatFunOn.const W.a₂)).sub
    RatFunOn.coordX).sub (RatFunOn.const xQ)
theorem PeriodPair.ratFunOn_addY_const (xQ yQ : k) :
    RatFunOn W {xQ} (fun x y ↦ W.addY x xQ y (W.slope x xQ y yQ)) := by
  have hl := ratFunOn_slope_const W xQ yQ
  have hX := ratFunOn_addX_const W xQ yQ
  have hn : RatFunOn W {xQ} (fun x y ↦ W.negAddY x xQ y (W.slope x xQ y yQ)) :=
    (hl.mul (hX.sub RatFunOn.coordX)).add RatFunOn.coordY
  exact (((RatFunOn.const 0).sub hn).sub ((RatFunOn.const W.a₁).mul hX)).sub (RatFunOn.const W.a₃)
    |>.congr fun x y _ _ ↦ by simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
end translation
variable (L : PeriodPair)
theorem PeriodPair.exists_hom_mul {α : ℂ} (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    ∃ φ : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      ∀ z, φ (L.weierstrassPoint z) = L.weierstrassPoint (α * z) := by
  let m : ℂ →+ ℂ := AddMonoidHom.mulLeft α
  have hm : L.lattice.toAddSubgroup ≤ L.lattice.toAddSubgroup.comap m := fun l hl ↦ hα l hl
  refine ⟨L.weierstrassPointEquiv.toAddMonoidHom.comp
    ((QuotientAddGroup.map _ _ m hm).comp L.weierstrassPointEquiv.symm.toAddMonoidHom), fun z ↦ ?_⟩
  simp [m]
theorem PeriodPair.weierstrassP_add_eq_addX {z s : ℂ} (hz : z ∉ L.lattice) (hs : s ∉ L.lattice)
    (hzs : z + s ∉ L.lattice) (hne : ℘[L] z ≠ ℘[L] s) :
    ℘[L] (z + s) = L.weierstrassCurve.toAffine.addX (℘[L] z) (℘[L] s)
        (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] s) (℘'[L] z / 2) (℘'[L] s / 2)) ∧
    ℘'[L] (z + s) / 2 = L.weierstrassCurve.toAffine.addY (℘[L] z) (℘[L] s) (℘'[L] z / 2)
        (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] s) (℘'[L] z / 2) (℘'[L] s / 2)) := by
  have h := L.weierstrassPoint_add z s
  rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hs,
    L.weierstrassPoint_of_notMem hzs, Point.add_of_X_ne hne, Point.some.injEq] at h
  exact h
theorem PeriodPair.exists_isRationalHom_mul_of_ne_zero {α : ℂ} (h0 : α ≠ 0)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    ∃ f : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom f ∧
        ∀ z, f (L.weierstrassPoint z) = L.weierstrassPoint (α * z) := by
  let c : ℂˣ := (Units.mk0 α h0)⁻¹
  have hcα' : (c : ℂ) = α⁻¹ := by simp [c]
  have hcα : (c : ℂ) * α = 1 := by rw [hcα']; exact inv_mul_cancel₀ h0
  have hmem : ∀ z, z ∈ (c • L).lattice ↔ α * z ∈ L.lattice := by
    intro z
    have := mul_mem_lattice_smul_iff (L := L) (c := c) (x := α * z)
    rwa [← mul_assoc, hcα, one_mul] at this
  have hle : L.lattice ≤ (c • L).lattice := fun l hl ↦ (hmem l).2 (hα l hl)
  have hP : ∀ z, ℘[c • L] z = α ^ 2 * ℘[L] (α * z) := by
    intro z
    have := weierstrassP_smul (c := c) L (α * z)
    rw [← mul_assoc, hcα, one_mul, hcα'] at this
    rw [this]; field_simp
  have hP' : ∀ z, ℘'[c • L] z = α ^ 3 * ℘'[L] (α * z) := by
    intro z
    have := derivWeierstrassP_smul (c := c) L (α * z)
    rw [← mul_assoc, hcα, one_mul, hcα'] at this
    rw [this]; field_simp
  have : DecidablePred (· ∈ L.lattice) := Classical.decPred _
  obtain ⟨S, hS, hrep⟩ := exists_finset_reps_of_le hle
  obtain ⟨f, hf⟩ := exists_hom_mul L hα
  let B : Set ℂ := (fun s ↦ ℘[L] s) '' (S : Set ℂ)
  let X : ℂ → ℂ → ℂ → ℂ := fun s x y ↦
    if s ∈ L.lattice then x else L.weierstrassCurve.toAffine.addX x (℘[L] s)
      (L.weierstrassCurve.toAffine.slope x (℘[L] s) y (℘'[L] s / 2))
  let Y : ℂ → ℂ → ℂ → ℂ := fun s x y ↦
    if s ∈ L.lattice then y else L.weierstrassCurve.toAffine.addY x (℘[L] s) y
      (L.weierstrassCurve.toAffine.slope x (℘[L] s) y (℘'[L] s / 2))
  have hXs : ∀ s ∈ S, RatFunOn L.weierstrassCurve.toAffine B (X s) := by
    intro s hs
    by_cases hsL : s ∈ L.lattice
    · simpa [X, hsL] using (RatFunOn.coordX (W := L.weierstrassCurve.toAffine) (B := B))
    · have hsub : ({℘[L] s} : Set ℂ) ⊆ B := by
        simpa using ⟨s, hs, rfl⟩
      exact ((ratFunOn_addX_const L.weierstrassCurve.toAffine (℘[L] s) (℘'[L] s / 2)).mono
        hsub).congr fun x y _ _ ↦ by simp [X, hsL]
  have hYs : ∀ s ∈ S, RatFunOn L.weierstrassCurve.toAffine B (Y s) := by
    intro s hs
    by_cases hsL : s ∈ L.lattice
    · simpa [Y, hsL] using (RatFunOn.coordY (W := L.weierstrassCurve.toAffine) (B := B))
    · have hsub : ({℘[L] s} : Set ℂ) ⊆ B := by
        simpa using ⟨s, hs, rfl⟩
      exact ((ratFunOn_addY_const L.weierstrassCurve.toAffine (℘[L] s) (℘'[L] s / 2)).mono
        hsub).congr fun x y _ _ ↦ by simp [Y, hsL]
  have hX : RatFunOn L.weierstrassCurve.toAffine B
      (fun x y ↦ (α ^ 2)⁻¹ * ∑ s ∈ S, (X s x y - ℘[L] s)) :=
    (RatFunOn.const _).mul (RatFunOn.finset_sum S fun s hs ↦ (hXs s hs).sub (RatFunOn.const _))
  have hY : RatFunOn L.weierstrassCurve.toAffine B (fun x y ↦ (α ^ 3)⁻¹ * ∑ s ∈ S, Y s x y) :=
    (RatFunOn.const _).mul (RatFunOn.finset_sum S fun s hs ↦ hYs s hs)
  refine ⟨f, IsRationalHom.of_ratFunOn (S.finite_toSet.image _) hX hY ?_, hf⟩
  intro x y h hx
  obtain ⟨z, hz⟩ := L.weierstrassPoint_surjective (.some x y h)
  have hzL : z ∉ L.lattice := by
    intro hzl
    rw [L.weierstrassPoint_of_mem hzl] at hz
    exact Point.some_ne_zero _ hz.symm
  have hz' := hz
  rw [L.weierstrassPoint_of_notMem hzL, Point.some.injEq] at hz'
  obtain ⟨hxz, hyz⟩ := hz'
  have hzL' : z ∉ (c • L).lattice := by
    intro hz'
    obtain ⟨s, ⟨hsS, hsl⟩, -⟩ := hrep z hz'
    have hsL : s ∉ L.lattice := fun hsL ↦ hzL (by simpa using add_mem hsl hsL)
    apply hx
    have := L.weierstrassP_add_coe s ⟨z - s, hsl⟩
    simp only [add_sub_cancel] at this
    rw [← hxz, this]
    exact ⟨s, hsS, rfl⟩
  have hαz : α * z ∉ L.lattice := fun h' ↦ hzL' ((hmem z).2 h')
  have hterm : ∀ s ∈ S, X s x y = ℘[L] (z + s) ∧ Y s x y = ℘'[L] (z + s) / 2 := by
    intro s hs
    by_cases hsL : s ∈ L.lattice
    · have h1 := L.weierstrassP_add_coe z ⟨s, hsL⟩
      have h2 := L.derivWeierstrassP_add_coe z ⟨s, hsL⟩
      simp only [X, Y, hsL, ite_true]
      simp only at h1 h2
      rw [h1, h2, hxz, hyz]; exact ⟨rfl, rfl⟩
    · have hzs : z + s ∉ (L.lattice) := fun hzs ↦ hzL' (by
        have := add_mem (hle hzs) (neg_mem (hS s hs))
        simpa using this)
      have hne : ℘[L] z ≠ ℘[L] s := by
        rw [hxz]; intro e; exact hx ⟨s, hs, e.symm⟩
      obtain ⟨e1, e2⟩ := weierstrassP_add_eq_addX L hzL hsL hzs hne
      simp only [X, Y, hsL, ite_false]
      rw [e1, e2, hxz, hyz]; exact ⟨rfl, rfl⟩
  have hfX : (α ^ 2)⁻¹ * ∑ s ∈ S, (X s x y - ℘[L] s) = ℘[L] (α * z) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(hterm s hs).1],
      ← weierstrassP_eq_sum_of_le hle S hS hrep hzL', hP]
    field_simp
  have hfY : (α ^ 3)⁻¹ * ∑ s ∈ S, Y s x y = ℘'[L] (α * z) / 2 := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(hterm s hs).2], ← Finset.sum_div,
      ← derivWeierstrassP_eq_sum_of_le hle S hS hrep hzL', hP']
    field_simp
  have hn := L.nonsingular_weierstrassP hαz
  rw [← hfX, ← hfY] at hn
  refine ⟨hn, ?_⟩
  rw [← hz, hf, L.weierstrassPoint_of_notMem hαz, Point.some.injEq]
  exact ⟨hfX.symm, hfY.symm⟩
theorem PeriodPair.exists_isRationalHom_mul {α : ℂ}
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    ∃ f : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom f ∧
        ∀ z, f (L.weierstrassPoint z) = L.weierstrassPoint (α * z) := by
  by_cases h0 : α = 0
  · subst h0
    exact ⟨0, WeierstrassCurve.Affine.isRationalHom_zero, fun z ↦ by simp⟩
  · exact exists_isRationalHom_mul_of_ne_zero L h0 hα
end
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.ComplexEnd
section
noncomputable section
namespace RamanujanPetersson.CM
theorem exists_rationalHom_cm {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) (c : ℤ) :
    ∃ β : (cmLattice ht).weierstrassCurve.toAffine.Point →+
        (cmLattice ht).weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom β ∧
        ∀ P, β (β P) - (t + 2 * c) • β P + (c ^ 2 + t * c + (q : ℤ)) • P = 0 := by
  set L := cmLattice ht
  obtain ⟨β, hβ, hβz⟩ := L.exists_isRationalHom_mul (α := cmPi t q + c) (by
    intro l hl
    have := mul_mem_cmLattice ht c 1 l hl
    simpa [add_comm] using this)
  refine ⟨β, hβ, fun P => ?_⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hsq := cmPi_sq ht
  have key : (cmPi t q + c) * ((cmPi t q + c) * z) - ((t + 2 * c : ℤ) : ℂ) * ((cmPi t q + c) * z) +
      ((c ^ 2 + t * c + (q : ℤ) : ℤ) : ℂ) * z = 0 := by
    push_cast; linear_combination z * hsq
  have hz : ∀ (n : ℤ) (w : ℂ), n • L.weierstrassPoint w = L.weierstrassPoint ((n : ℂ) * w) := by
    intro n w
    rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply, ← map_zsmul, zsmul_eq_mul]
  rw [hβz, hβz, hz, hz, ← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply,
    ← L.weierstrassPointHom_apply, ← map_sub, ← map_add, key, map_zero]
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Good
section
noncomputable section
namespace RamanujanPetersson.CM
open WeierstrassCurve WeierstrassCurve.Affine
variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
  (E : WeierstrassCurve.Affine k) [E.IsElliptic]
def Good (B : Set k) : Set E.Point := {P | ∃ x y h, P = .some x y h ∧ x ∉ B}
omit [DecidableEq k] in
theorem exists_point_x (x : k) : ∃ y, E.Nonsingular x y := by
  open Polynomial in
  have hdeg : (X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]).degree = 2 := by
    have h1 : (C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]).degree
        < (X ^ 2 : k[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    have : (X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]) =
      X ^ 2 + (C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) := by ring
    rw [this, degree_add_eq_left_of_degree_lt, degree_X_pow]; · rfl
    rw [degree_X_pow]; exact_mod_cast (by simpa [degree_X_pow] using h1)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]) (by rw [hdeg]; norm_num)
  refine ⟨y, (equation_iff_nonsingular).mp ?_⟩
  rw [equation_iff]
  simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hy
  linear_combination hy
omit [DecidableEq k] in
theorem infinite_point : Infinite E.Point := by
  choose y hy using exists_point_x E
  have : Infinite k := IsAlgClosed.instInfinite
  refine Infinite.of_injective (fun x : k => (Point.some x (y x) (hy x) : E.Point)) ?_
  intro a b hab
  simp only [Point.some.injEq] at hab
  exact hab.1
omit [IsAlgClosed k] [DecidableEq k] [E.IsElliptic] in
theorem finite_points_over (x : k) : {P : E.Point | ∃ y h, P = .some x y h}.Finite := by
  by_cases hne : {P : E.Point | ∃ y h, P = .some x y h}.Nonempty
  · obtain ⟨P₀, y₀, h₀, rfl⟩ := hne
    refine (Set.toFinite {(Point.some x y₀ h₀ : E.Point), -Point.some x y₀ h₀}).subset ?_
    rintro _ ⟨y, h, rfl⟩
    rcases Y_eq_of_X_eq h.1 h₀.1 rfl with rfl | hy
    · exact Or.inl rfl
    · right
      rw [Point.neg_some]
      simp only [hy]
      rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact Set.finite_empty
omit [IsAlgClosed k] [DecidableEq k] [E.IsElliptic] in
theorem finite_compl_good {B : Set k} (hB : B.Finite) : (Good E B)ᶜ.Finite := by
  have : (Good E B)ᶜ ⊆ insert 0 (⋃ x ∈ B, {P : E.Point | ∃ y h, P = .some x y h}) := by
    intro P hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right
      simp only [Set.mem_iUnion]
      refine ⟨x, ?_, y, h, rfl⟩
      by_contra hx
      exact hP ⟨x, y, h, rfl, hx⟩
  refine Set.Finite.subset ?_ this
  exact (hB.biUnion fun x _ => finite_points_over E x).insert 0
theorem exists_good_add {B : Set k} (hB : B.Finite) (P : E.Point) :
    ∃ Q ∈ Good E B, P + Q ∈ Good E B := by
  have := infinite_point E
  have h1 := finite_compl_good E hB
  have h2 : ((fun Q => P + Q) ⁻¹' (Good E B)ᶜ).Finite :=
    h1.preimage (fun a _ b _ h => add_left_cancel h)
  obtain ⟨Q, hQ⟩ := (h1.union h2).infinite_compl.nonempty
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, not_or, not_not] at hQ
  exact ⟨Q, hQ.1, hQ.2⟩
theorem addMonoidHom_ext_of_good {B : Set k} (hB : B.Finite) (g h : E.Point →+ E.Point)
    (H : ∀ P ∈ Good E B, g P = h P) : g = h := by
  ext P
  obtain ⟨Q, hQ, hPQ⟩ := exists_good_add E hB (-P)
  have h1 := H _ hQ
  have h2 := H _ hPQ
  rw [map_add, map_add, map_neg, map_neg] at h2
  have : g P = h P := by
    have := congrArg (fun z => z - 0) h2
    rw [h1] at h2
    simpa using h2
  exact this
theorem const_eq_zero_of_good {B : Set k} (hB : B.Finite) (g : E.Point →+ E.Point) (c : E.Point)
    (H : ∀ P ∈ Good E B, g P = c) : c = 0 := by
  have := infinite_point E
  obtain ⟨P, hP⟩ := (finite_compl_good E hB).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, not_not] at hP
  obtain ⟨Q, hQ, hPQ⟩ := exists_good_add E hB P
  have h1 := H _ hP
  have h2 := H _ hQ
  have h3 := H _ hPQ
  rw [map_add, h1, h2] at h3
  have : c + c = c := h3
  simpa using this
end RamanujanPetersson.CM
end
end
