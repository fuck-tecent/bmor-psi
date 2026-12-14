import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D03
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T44

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.EndRing
section
noncomputable section
namespace RamanujanPetersson
open TauCeti Waterhouse
open TauCeti.Isogeny (Hom)
variable {F : Type*} [Field F] [DecidableEq (AlgebraicClosure F)] {p : ℕ} [Fact p.Prime]
  [ExpChar F p]
omit [DecidableEq (AlgebraicClosure F)] in
theorem zsmul_cancel {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    {n : ℤ} (hn : n ≠ 0) {u v : Hom W₁ W₂} (h : n • u = n • v) : u = v := by
  have h1 : n • (u - v) = 0 := by rw [smul_sub, h, sub_self]
  have h2 := QuadraticMap.map_smul (Hom.degreeForm W₁ W₂) n (u - v)
  rw [h1] at h2
  simp only [map_zero, Hom.degreeForm_apply, smul_eq_mul] at h2
  have h3 : ((u - v).degree : ℤ) = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd (mul_self_eq_zero.1 h) hn
    · exact h
  have h4 : (u - v).degree = 0 := by exact_mod_cast h3
  exact sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).1 h4)
section Intertwine
variable [Finite F] (x y : F × F) [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
  (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
  (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine)
  (hker : geomKer φ = torsionIdeal x hW 𝔞) (hcop : Nat.Coprime φ.degree p)
include hker hcop
theorem exists_intertwiner_sep (α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    (hα : Nat.Coprime α.degree p) :
    ∃ β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  have := charP_of_expChar (F := F) (p := p)
  have hz : α ≠ 0 := by
    rintro rfl
    rw [Hom.degree_zero, Nat.coprime_zero_left] at hα
    exact (Fact.out : p.Prime).one_lt.ne' hα
  set α' := Hom.toIsogeny hz with hα'
  have hαα : Hom.ofIsogeny α' = α := Hom.ofIsogeny_toIsogeny hz
  have hdeg : Nat.Coprime (φ.comp α').degree p := by
    rw [Isogeny.degree_comp]
    refine Nat.Coprime.mul_left hcop ?_
    rw [← Hom.degree_ofIsogeny, hαα]; exact hα
  have hle : geomKer φ ≤ geomKer (φ.comp α') := by
    intro P hP
    have hP' : act α P ∈ geomKer φ := by
      rw [hker] at hP ⊢; exact act_mem_torsionIdeal x hW 𝔞 α hP
    change act (Hom.ofIsogeny (φ.comp α')) P = 0
    rw [act_ofIsogeny_comp, hαα]
    exact hP'
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ (φ.comp α') hcop hdeg hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, ← Hom.ofIsogeny_comp_ofIsogeny, hαα]
theorem exists_intertwiner (hp5 : 5 ≤ p)
    (α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) :
    ∃ β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  obtain ⟨k, -, hk⟩ := exists_degree_translate (p := p) hp5 α 1 (by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega)
  set f := α + (((k : ℤ) * 1)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    with hf
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  obtain ⟨βf, hβf⟩ := exists_intertwiner_sep x y hW 𝔞 φ hker hcop f hcf
  refine ⟨βf - (((k : ℤ) * 1)) • (1 : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine), ?_⟩
  have hα : α =
      f - (((k : ℤ) * 1)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := by
    rw [hf, add_sub_cancel_right]
  rw [Hom.sub_comp, Hom.zsmul_comp, hβf, hα, Hom.comp_sub, Hom.comp_zsmul, Hom.one_def,
    Hom.one_def, Hom.id_comp, Hom.comp_id]
omit hker hcop in
theorem exists_comp_of_kills (_hker : geomKer φ = torsionIdeal x hW 𝔞)
    (hcop : Nat.Coprime φ.degree p) (hp5 : 5 ≤ p)
    (a : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    (ha : ∀ P ∈ geomKer φ, act a P = 0) :
    ∃ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine,
      a = χ.comp (Hom.ofIsogeny φ) := by
  classical
  have := Fintype.ofFinite F
  have := charP_of_expChar (F := F) (p := p)
  set N : ℤ := (φ.degree : ℤ) with hN
  have hpN : ¬ (p : ℤ) ∣ N := by
    intro h
    have h' : p ∣ φ.degree := Int.natCast_dvd_natCast.mp (by simpa [hN] using h)
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  obtain ⟨k, -, hk⟩ := exists_degree_translate (p := p) hp5 a N hpN
  set f := a + (((k : ℤ) * N)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    with hf
  have hN1 : (N • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) =
      (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) := by
    rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hN, natCast_zsmul, Hom.one_def]
  have hkN : (((k : ℤ) * N)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
      ((k : ℤ) • (Hom.ofIsogeny φ).dual).comp (Hom.ofIsogeny φ) := by
    rw [Hom.zsmul_comp, ← hN1, mul_smul]
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  have hz : f ≠ 0 := by
    rintro h0
    rw [h0, Hom.degree_zero, Nat.coprime_zero_left] at hcf
    exact (Fact.out : p.Prime).one_lt.ne' hcf
  set f' := Hom.toIsogeny hz
  have hff : Hom.ofIsogeny f' = f := Hom.ofIsogeny_toIsogeny hz
  have hle : geomKer φ ≤ geomKer f' := by
    intro P hP
    change act (Hom.ofIsogeny f') P = 0
    rw [hff, hf, act_add, ha P hP, zero_add, hkN, act_comp]
    have h0 : act (Hom.ofIsogeny φ) P = 0 := hP
    rw [h0, map_zero]
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ f' hcop (by
    rw [← Hom.degree_ofIsogeny, hff]; exact hcf) hle
  refine ⟨Hom.ofIsogeny θ - (k : ℤ) • (Hom.ofIsogeny φ).dual, ?_⟩
  rw [Hom.sub_comp, Hom.ofIsogeny_comp_ofIsogeny, hθ, hff, ← hkN, hf, add_sub_cancel_right]
theorem exists_intertwiner_of_end (hp5 : 5 ≤ p)
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
      (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  have := Fintype.ofFinite F
  set e := OrdinaryEnd.ringEquiv hW with he
  set φ' := Hom.ofIsogeny φ with hφ'
  set N : ℕ := φ.degree with hN
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  set D : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    φ'.dual.comp (β.comp φ') with hD
  have hφφd : φ'.comp φ'.dual = (N : ℤ) • Hom.id (shortW y.1 y.2).toAffine := by
    rw [Hom.comp_dual_self, hφ', Hom.degree_ofIsogeny, hN, natCast_zsmul]
  have hann : ∀ s : OrdinaryEnd hW, s ∈ 𝔞 →
      ∃ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine, e s = χ.comp φ' := by
    intro s hs
    have h1 : s ∈ annOf x hW (torsionIdeal x hW 𝔞) := by
      rw [annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞]; exact hs
    rw [← hker] at h1
    exact exists_comp_of_kills x y hW 𝔞 φ hker hcop hp5 (e s) (fun P hP => h1 P hP)
  have hmem : ∀ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine,
      e.symm (χ.comp φ') ∈ 𝔞 := by
    intro χ
    rw [← annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞, ← hker]
    intro P hP
    change act (e (e.symm (χ.comp φ'))) P = 0
    rw [RingEquiv.apply_symm_apply, act_comp]
    have h0 : act φ' P = 0 := hP
    rw [h0, map_zero]
  have hle : Ideal.span {e.symm D} * 𝔞 ≤ Ideal.span {(N : OrdinaryEnd hW)} * 𝔞 := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro s hs
    obtain ⟨χ, hχ⟩ := hann s hs
    have key : s * e.symm D = (N : OrdinaryEnd hW) * e.symm ((χ.comp β).comp φ') := by
      apply e.injective
      rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hχ,
        map_natCast, Hom.mul_def, hD, Hom.comp_assoc, ← Hom.comp_assoc φ', hφφd, Hom.zsmul_comp,
        Hom.id_comp, Hom.comp_zsmul, ← Hom.comp_assoc χ, ← nsmul_eq_mul, natCast_zsmul]
    rw [mul_comm (e.symm D) s, key]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmem _)
  obtain ⟨α₀, hα₀⟩ := dvd_of_span_mul_le 𝔞 h𝔞 _ _ hle
  refine ⟨e α₀, ?_⟩
  refine zsmul_cancel hN0 ?_
  have hD2 : D = (N : ℤ) • e α₀ := by
    have := congrArg e hα₀
    rw [RingEquiv.apply_symm_apply, map_mul, map_natCast] at this
    rw [this, ← nsmul_eq_mul, natCast_zsmul]
  have hφD : φ'.comp D = (N : ℤ) • β.comp φ' := by
    rw [hD, ← Hom.comp_assoc, hφφd, Hom.zsmul_comp, Hom.id_comp]
  calc (N : ℤ) • β.comp φ' = φ'.comp D := hφD.symm
    _ = φ'.comp ((N : ℤ) • e α₀) := by rw [hD2]
    _ = (N : ℤ) • φ'.comp (e α₀) := Hom.comp_zsmul _ _ _
end Intertwine
theorem endIndex_quotient [Finite F] (hp5 : 5 ≤ p) (x y : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine)
    (hker : geomKer φ = torsionIdeal x hW 𝔞) (hcop : Nat.Coprime φ.degree p) :
    endIndex y = endIndex x := by
  classical
  set φ' := Hom.ofIsogeny φ with hφ'
  have huniq : ∀ β₁ β₂ : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β₁.comp φ' = β₂.comp φ' → β₁ = β₂ := by
    intro β₁ β₂ hh
    have : (β₁ - β₂).comp φ' = 0 := by rw [Hom.sub_comp, hh, sub_self]
    rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (Hom.ofIsogeny_ne_zero φ)
  choose c hc using exists_intertwiner x y hW 𝔞 φ hker hcop hp5
  let cH : EndF x →+* EndF y :=
    { toFun := c
      map_one' := huniq _ _ (by rw [hc, Hom.one_def, Hom.one_def, Hom.id_comp, Hom.comp_id])
      map_mul' := fun a b => huniq _ _ (by
        rw [hc, Hom.mul_def, Hom.mul_def, Hom.comp_assoc (c a) (c b) φ', hc b,
          ← Hom.comp_assoc (c a) φ' b, hc a, Hom.comp_assoc φ' a b])
      map_zero' := huniq _ _ (by rw [hc, Hom.comp_zero, Hom.zero_comp])
      map_add' := fun a b => huniq _ _ (by
        rw [hc, Hom.add_comp, hc, hc, Hom.comp_add]) }
  have hcH : ∀ a, cH a = c a := fun a => rfl
  have hbij : Function.Bijective cH := by
    constructor
    · intro a b hab
      have : (c a).comp φ' = (c b).comp φ' := by rw [show c a = c b from hab]
      rw [hc, hc] at this
      have h0 : φ'.comp (a - b) = 0 := by rw [Hom.comp_sub, this, sub_self]
      rcases Hom.comp_eq_zero_iff.1 h0 with h1 | h1
      · exact absurd h1 (Hom.ofIsogeny_ne_zero φ)
      · exact sub_eq_zero.mp h1
    · intro β
      obtain ⟨a, ha⟩ := exists_intertwiner_of_end x y hW 𝔞 φ hker hcop hp5 h hc𝔞 β
      exact ⟨a, huniq _ _ (by rw [hcH, hc, ha])⟩
  have hfrob : cH (frobEnd x) = frobEnd y := by
    refine huniq _ _ ?_
    change (c (frobEnd x)).comp φ' = _
    rw [hc]
    unfold frobEnd
    rw [hφ', Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny,
      Isogeny.frobeniusIsogeny_comp]
  have hx : endIndex x = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  have hy' : endIndex y = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd y} : Set (EndF y)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW y.1 y.2).IsElliptic)]
  rw [hx, hy']
  let eqv : EndF x ≃+* EndF y := RingEquiv.ofBijective cH hbij
  have hfrob' : eqv (frobEnd x) = frobEnd y := hfrob
  have := index_adjoin_ringEquiv eqv (frobEnd x)
  rw [hfrob'] at this
  exact this
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.IsoRing
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]
def conjEquivOf (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) : Hom W₁ W₁ ≃+* Hom W₂ W₂ :=
  { toFun := fun f => t.comp (f.comp c)
    invFun := fun g => c.comp (g.comp t)
    left_inv := fun f => by
      simp only [Hom.comp_assoc, hct, Hom.comp_id]
      rw [← Hom.comp_assoc, hct, Hom.id_comp]
    right_inv := fun g => by
      simp only [Hom.comp_assoc, htc, Hom.comp_id]
      rw [← Hom.comp_assoc, htc, Hom.id_comp]
    map_mul' := fun f g => by
      simp only [Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc c t, hct, Hom.id_comp]
    map_add' := fun f g => by
      simp only [Hom.add_comp, Hom.comp_add] }
omit [Finite F] in
theorem conjEquivOf_apply (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) (f : Hom W₁ W₁) :
    conjEquivOf t c hct htc f = t.comp (f.comp c) := rfl
omit [Finite F] [W₁.IsElliptic] [W₂.IsElliptic] in
theorem exists_inverse_hom (θ : Isogeny W₁ W₂) (hθ : θ.degree = 1) :
    ∃ c : Hom W₂ W₁, c.comp (Hom.ofIsogeny θ) = Hom.id W₁ ∧
      (Hom.ofIsogeny θ).comp c = Hom.id W₂ := by
  obtain ⟨χ, h1, h2⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one θ hθ
  refine ⟨Hom.ofIsogeny χ, ?_, ?_⟩
  · rw [Hom.ofIsogeny_comp_ofIsogeny, h1, Hom.id_def]
  · rw [Hom.ofIsogeny_comp_ofIsogeny, h2, Hom.id_def]
theorem conjEquivOf_frobenius (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) :
    conjEquivOf t c hct htc (Hom.ofIsogeny (frobeniusIsogeny W₁)) =
      Hom.ofIsogeny (frobeniusIsogeny W₂) := by
  rw [conjEquivOf_apply, ← Hom.comp_assoc, ← Hom.frobenius_comp t, Hom.comp_assoc, htc,
    Hom.comp_id]
theorem index_adjoin_frobenius_eq (t : Hom W₁ W₂) (c : Hom W₂ W₁) (hct : c.comp t = Hom.id W₁)
    (htc : t.comp c = Hom.id W₂) :
    (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₁)})).toAddSubgroup.index =
      (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₂)})).toAddSubgroup.index := by
  set ε := conjEquivOf t c hct htc
  set φ : Hom W₁ W₁ →ₐ[ℤ] Hom W₂ W₂ := ε.toRingHom.toIntAlgHom
  have hadj : Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₂)} =
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W₁)}).map φ := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    congr 2
    exact (conjEquivOf_frobenius t c hct htc).symm
  have hsub : (Subalgebra.toSubmodule (Algebra.adjoin ℤ
      {Hom.ofIsogeny (frobeniusIsogeny W₂)})).toAddSubgroup =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ
        {Hom.ofIsogeny (frobeniusIsogeny W₁)})).toAddSubgroup.map ε.toAddEquiv.toAddMonoidHom := by
    rw [hadj]
    ext y
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, Subalgebra.mem_map,
      AddSubgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [hsub]
  exact (AddSubgroup.index_map_equiv _ ε.toAddEquiv).symm
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.IsoFactor
section
noncomputable section
namespace RamanujanPetersson.Waterhouse
open TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]
theorem exists_comp_of_geomKer_le_sep {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (ψ₁ : Isogeny A.toAffine B.toAffine) (ψ₂ : Isogeny A.toAffine C.toAffine)
    (h₁ : Nat.Coprime ψ₁.degree p)
    (s₂ : Algebra.IsSeparable ψ₂.fieldPullback.fieldRange A.toAffine.FunctionField)
    (h : geomKer ψ₁ ≤ geomKer ψ₂) :
    ∃ θ : Isogeny B.toAffine C.toAffine, θ.comp ψ₁ = ψ₂ := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap ι.injective p
  have s₁ : Algebra.IsSeparable ψ₁.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₁).1 (inseparableDegree_eq_one_of_coprime ψ₁ h₁)
  have := isSeparable_map ψ₁ ι
  have := isSeparable_map ψ₂ ι
  have hcard : Nat.card (ψ₁.map ι).ker = (ψ₁.map ι).degree :=
    Isogeny.card_ker_eq_degree (ψ₁.map ι)
  have hk : (ψ₁.map ι).ker ≤ (ψ₂.map ι).ker := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).surjective Q
    rw [← mem_geomKer_iff ψ₁ P] at hQ
    rw [← mem_geomKer_iff ψ₂ P]
    exact h hQ
  obtain ⟨χ, hχ, huniq⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard (ψ₂.map ι)).2 hk
  let χ' : Isogeny (B⁄(AlgebraicClosure F)).toAffine (C⁄(AlgebraicClosure F)).toAffine := χ
  let ψ₁m : Isogeny (A⁄(AlgebraicClosure F)).toAffine (B⁄(AlgebraicClosure F)).toAffine :=
    ψ₁.map ι
  let ψ₂m : Isogeny (A⁄(AlgebraicClosure F)).toAffine (C⁄(AlgebraicClosure F)).toAffine :=
    ψ₂.map ι
  have hχ' : χ'.comp ψ₁m = ψ₂m := hχ
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, χ'.galoisConj B C σ = χ' := by
    intro σ
    refine huniq _ ?_
    have h3 : (χ'.comp ψ₁m).galoisConj A C σ = ψ₂m.galoisConj A C σ := by rw [hχ']
    rw [Isogeny.galoisConj_comp, Isogeny.galoisConj_map_algebraMap A B ψ₁ σ,
      Isogeny.galoisConj_map_algebraMap A C ψ₂ σ] at h3
    exact h3
  obtain ⟨θ, hθ, -⟩ := (existsUnique_map_eq_iff_galoisFixed B C χ').2 hfix
  refine ⟨θ, ?_⟩
  obtain ⟨u, -, huu⟩ := (existsUnique_map_eq_iff_galoisFixed A C (ψ₂.map ι)).2
    (fun σ => Isogeny.galoisConj_map_algebraMap A C ψ₂ σ)
  have e1 : (θ.comp ψ₁).map ι = ψ₂.map ι := by rw [Isogeny.comp_map, hθ]; exact hχ'
  exact (huu _ e1).trans (huu _ rfl).symm
theorem factor_of_sep {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (hφ : Nat.Coprime φ.degree p)
    (β : Hom A.toAffine C.toAffine) (hβ0 : β ≠ 0)
    (hs : Algebra.IsSeparable (Hom.toIsogeny hβ0).fieldPullback.fieldRange
      A.toAffine.FunctionField)
    (hk : ∀ P ∈ geomKer φ, act β P = 0) :
    ∃ g : Hom B.toAffine C.toAffine, β = g.comp (Hom.ofIsogeny φ) := by
  have hle : geomKer φ ≤ geomKer (Hom.toIsogeny hβ0) := by
    intro P hP
    change act (Hom.ofIsogeny (Hom.toIsogeny hβ0)) P = 0
    rw [Hom.ofIsogeny_toIsogeny hβ0]
    exact hk P hP
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le_sep φ (Hom.toIsogeny hβ0) hφ hs hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, Hom.ofIsogeny_toIsogeny]
omit [Finite F] in
theorem act_sub {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (f g : Hom A.toAffine B.toAffine) (P : GeomPt A) : act (f - g) P = act f P - act g P := by
  change (Hom.pointMapHom ((f - g).map _)) P =
    (Hom.pointMapHom (f.map _)) P - (Hom.pointMapHom (g.map _)) P
  rw [Hom.map_sub, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.sub_pointMap]
omit [Finite F] in
theorem act_id (A : WeierstrassCurve F) [A.IsElliptic] (P : GeomPt A) :
    act (Hom.id A.toAffine) P = P := by
  change (Hom.pointMapHom ((Hom.id A.toAffine).map _)) P = P
  rw [Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]
theorem factor_end {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (hφ : Nat.Coprime φ.degree p)
    (N : ℕ) (hN : (N : F) ≠ 0) (hNk : ∀ P ∈ geomKer φ, N • P = 0)
    (β : Hom A.toAffine A.toAffine) (hk : ∀ P ∈ geomKer φ, act β P = 0) :
    ∃ g : Hom B.toAffine A.toAffine, β = g.comp (Hom.ofIsogeny φ) := by
  classical
  have := Fintype.ofFinite F
  by_cases hβ : β.pullbackDifferential
      (WeierstrassCurve.Affine.invariantDifferential A.toAffine) = 0
  · have hs : (((-(N : ℤ) : ℤ)) : F) ≠ 0 := by simpa using hN
    have key : ∀ r : ℤ, ∃ g : Hom B.toAffine A.toAffine,
        r • β - (-(N : ℤ)) • Hom.id A.toAffine = g.comp (Hom.ofIsogeny φ) := fun r => by
      have hg0 := Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero hβ r (-(N : ℤ)) hs
      have := (Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero
        hβ r (-(N : ℤ)) hg0).2 hs
      refine factor_of_sep (p := p) φ hφ _ hg0 inferInstance (fun P hP => ?_)
      rw [act_sub, act_zsmul, act_zsmul, act_id, hk P hP]
      have := hNk P hP
      simp [natCast_zsmul, this, zsmul_zero]
    obtain ⟨g₁, h₁⟩ := key 1
    obtain ⟨g₂, h₂⟩ := key 0
    refine ⟨g₁ - g₂, ?_⟩
    rw [Hom.sub_comp, ← h₁, ← h₂]
    simp
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hβ (by simp)
    have : Algebra.IsSeparable (Hom.toIsogeny hβ0).fieldPullback.fieldRange
        A.toAffine.FunctionField := by
      rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
        Hom.ofIsogeny_toIsogeny]
      exact hβ
    exact factor_of_sep (p := p) φ hφ β hβ0 inferInstance hk
end RamanujanPetersson.Waterhouse
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Iso
section
noncomputable section
namespace RamanujanPetersson
open TauCeti Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem traceFrob_eq_of_isogeny (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) := by
  rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace]
  exact (φ.frobeniusTrace_eq).symm
omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem exists_degree_one_of_scaleAB (z y : F × F) [(shortW z.1 z.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (u : Fˣ) (h : scaleAB u z = y) :
    ∃ θ : Isogeny (shortW z.1 z.2).toAffine (shortW y.1 y.2).toAffine, θ.degree = 1 := by
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW z.1 z.2 =
      shortW y.1 y.2 := by
    subst h
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  exact ⟨Isogeny.variableChangeIsogeny (C := ⟨u⁻¹, 0, 0, 0⟩) e,
    Isogeny.degree_variableChangeIsogeny _ e⟩
omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem exists_scaleAB_of_degree_one (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (z y : F × F)
    [(shortW z.1 z.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (θ : Isogeny (shortW z.1 z.2).toAffine (shortW y.1 y.2).toAffine) (hθ : θ.degree = 1) :
    ∃ u : Fˣ, scaleAB u z = y := by
  obtain ⟨C, hC, -⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one θ hθ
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
  refine ⟨C.u⁻¹, ?_⟩
  simp only [hr, hs, ht] at h4 h6
  simp only [scaleAB]
  refine Prod.ext ?_ ?_
  · simpa using h4
  · simpa using h6
omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem endIndex_eq_of_scaleAB [Finite F] (z y : F × F) (u : Fˣ) (h : scaleAB u z = y)
    (_hz : 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0) : endIndex z = endIndex y := by
  classical
  subst h
  set y := scaleAB u z with hy
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW z.1 z.2 =
      shortW y.1 y.2 := by
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, hy, scaleAB]
  unfold endIndex
  by_cases hEz : (shortW z.1 z.2).IsElliptic
  · have hEy : (shortW y.1 y.2).IsElliptic := by
      have := hEz
      rw [← e]; infer_instance
    rw [dite_eq_left hEz, dite_eq_left hEy]
    have := hEz
    have := hEy
    have hθ := Isogeny.degree_variableChangeIsogeny (C := (⟨u⁻¹, 0, 0, 0⟩ :
      WeierstrassCurve.VariableChange F)) e
    obtain ⟨c, h1, h2⟩ := exists_inverse_hom
      (Isogeny.variableChangeIsogeny
        (C := (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F)) e) hθ
    exact index_adjoin_frobenius_eq _ c h1 h2
  · have hEy : ¬ (shortW y.1 y.2).IsElliptic := by
      intro hEy
      apply hEz
      have : ((⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F)⁻¹ • shortW y.1 y.2).IsElliptic :=
        inferInstance
      rwa [← e, inv_smul_smul] at this
    rw [dite_eq_right hEz, dite_eq_right hEy]
omit [Fintype F] [DecidableEq F] in
theorem mem_iff_exists_comp [Finite F] (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    {V : WeierstrassCurve F} [V.IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine V.toAffine)
    (hk : geomKer φ = torsionIdeal x hW 𝔞) (hd : φ.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (α : OrdinaryEnd hW) :
    α ∈ 𝔞 ↔ ∃ g : Isogeny.Hom V.toAffine (shortW x.1 x.2).toAffine,
      OrdinaryEnd.ringEquiv hW α = g.comp (Isogeny.Hom.ofIsogeny φ) := by
  classical
  have := Fintype.ofFinite F
  have : CharP F p := charP_of_expChar
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hc𝔞
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔞)
  have : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  have hNF : (N : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hc𝔞.symm.eq_one_of_dvd h0)
  have hφp : Nat.Coprime φ.degree p := by rw [hd]; exact hc𝔞
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  constructor
  · intro hα
    refine factor_end (p := p) φ hφp N hNF (fun P hP => ?_) _ (fun P hP => ?_)
    · rw [hk] at hP
      rw [← hnat]
      exact hP _ hN𝔞
    · rw [hk] at hP
      exact hP α hα
  · rintro ⟨g, hg⟩
    have h2 := annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞
    rw [← h2]
    intro P hP
    rw [← hk] at hP
    have hP0 : act (Isogeny.Hom.ofIsogeny φ) P = 0 := hP
    change actO x hW α P = 0
    have : actO x hW α P = act (OrdinaryEnd.ringEquiv hW α) P := rfl
    rw [this, hg, act_comp, hP0]
    exact (act g).map_zero
omit [Fintype F] [DecidableEq F] in
theorem invClass_eq_of_iso [Finite F] (hp5 : 5 ≤ p) (_h2 : (2 : F) ≠ 0) (x y₁ y₂ : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y₁.1 y₁.2).IsElliptic] [(shortW y₂.1 y₂.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 𝔟 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (h𝔟 : IsUnit (𝔟 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (hc𝔟 : (Nat.card (OrdinaryEnd hW ⧸ 𝔟)).Coprime p)
    (φ₁ : Isogeny (shortW x.1 x.2).toAffine (shortW y₁.1 y₁.2).toAffine)
    (φ₂ : Isogeny (shortW x.1 x.2).toAffine (shortW y₂.1 y₂.2).toAffine)
    (hk₁ : geomKer φ₁ = torsionIdeal x hW 𝔞) (hk₂ : geomKer φ₂ = torsionIdeal x hW 𝔟)
    (hd₁ : φ₁.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (hd₂ : φ₂.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔟))
    (θ : Isogeny (shortW y₁.1 y₁.2).toAffine (shortW y₂.1 y₂.2).toAffine) (hθ : θ.degree = 1) :
    invClass 𝔞 h𝔞 = invClass 𝔟 h𝔟 := by
  classical
  set O := OrdinaryEnd hW
  set e := OrdinaryEnd.ringEquiv hW with he
  set N₂ := Nat.card (O ⧸ 𝔟) with hN₂
  have hA := mem_iff_exists_comp hp5 x hW 𝔞 h𝔞 hc𝔞 φ₁ hk₁ hd₁
  have hB := mem_iff_exists_comp hp5 x hW 𝔟 h𝔟 hc𝔟 φ₂ hk₂ hd₂
  obtain ⟨c, hct, htc⟩ := exists_inverse_hom θ hθ
  set t := Isogeny.Hom.ofIsogeny θ with ht
  set f₁ := Isogeny.Hom.ofIsogeny φ₁
  set f₂ := Isogeny.Hom.ofIsogeny φ₂
  set ψ' : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    f₂.dual.comp (t.comp f₁) with hψ'
  have key : ∀ g' : Isogeny.Hom (shortW y₂.1 y₂.2).toAffine (shortW x.1 x.2).toAffine,
      (g'.comp f₂).comp ψ' = (N₂ : ℕ) • ((g'.comp t).comp f₁) := by
    intro g'
    rw [hψ', Isogeny.Hom.comp_assoc g' f₂, ← Isogeny.Hom.comp_assoc f₂ f₂.dual,
      Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hd₂, ← natCast_zsmul,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul, natCast_zsmul,
      Isogeny.Hom.comp_assoc]
  have hE : ∀ (n : ℕ) (a : O), e ((n : O) * a) = n • e a := fun n a => by
    rw [map_mul, map_natCast, nsmul_eq_mul]
  set ψO : O := e.symm ψ' with hψO
  have heψ : e ψO = ψ' := e.apply_symm_apply _
  have hmain : Ideal.span {ψO} * 𝔟 = Ideal.span {(N₂ : O)} * 𝔞 := by
    apply le_antisymm
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g', hg'⟩ := (hB b).1 hb
      have ha : e.symm ((g'.comp t).comp f₁) ∈ 𝔞 :=
        (hA _).2 ⟨g'.comp t, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, ha, e.injective ?_⟩
      rw [hE, e.apply_symm_apply, mul_comm, map_mul, heψ, hg', ← key g']
      rfl
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g, hg⟩ := (hA a).1 ha
      have hb : e.symm ((g.comp c).comp f₂) ∈ 𝔟 :=
        (hB _).2 ⟨g.comp c, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, hb, e.injective ?_⟩
      rw [hE, hg, mul_comm, map_mul, heψ, e.apply_symm_apply]
      have := key (g.comp c)
      rw [Isogeny.Hom.comp_assoc g c t, hct, Isogeny.Hom.comp_id] at this
      exact this
  have hψ0 : ψO ≠ 0 := by
    intro h0
    have : ψ' = 0 := by rw [← heψ, h0, map_zero]
    rw [hψ'] at this
    rcases Isogeny.Hom.comp_eq_zero_iff.1 this with h | h
    · exact Isogeny.Hom.ofIsogeny_ne_zero _ ((Isogeny.Hom.dual_eq_zero_iff).1 h)
    · rcases Isogeny.Hom.comp_eq_zero_iff.1 h with h' | h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
  have hN0 : (N₂ : O) ≠ 0 := by
    have : N₂ ≠ 0 := by
      intro h0
      rw [h0] at hc𝔟
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔟)
    exact_mod_cast this
  unfold invClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal (I' := 𝔞) (J' := 𝔟) h𝔞.unit_spec h𝔟.unit_spec]
  exact ⟨N₂, ψO, hN0, hψ0, hmain.symm⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.Transport
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
def EndStable (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) : Prop :=
  ∀ α : EndF x, ∀ P ∈ G, act α P ∈ G
omit [Fintype F] [DecidableEq F] in
theorem frob_mem_of_endStable [Finite F] (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) (hG : EndStable x G) :
    ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G :=
  fun P hP => hG _ P hP
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.Compare
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
section
variable {F : Type*} [Field F] [DecidableEq (AlgebraicClosure F)]
theorem act_comp {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (g : Hom W₂.toAffine W₃.toAffine) (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (g.comp f) P = act g (act f P) := by
  change (Hom.pointMapHom ((g.comp f).map _)) P =
    (Hom.pointMapHom (g.map _)) ((Hom.pointMapHom (f.map _)) P)
  rw [Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.comp_pointMap]
theorem act_add {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (f g : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (f + g) P = act f P + act g P := by
  change (Hom.pointMapHom ((f + g).map _)) P =
    (Hom.pointMapHom (f.map _)) P + (Hom.pointMapHom (g.map _)) P
  rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.add_pointMap]
omit [DecidableEq (AlgebraicClosure F)] in
theorem eq_zero_of_nsmul_eq_zero {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    {X : Hom W₁.toAffine W₂.toAffine} {ℓ : ℕ} (hℓ : ℓ ≠ 0) (h : ℓ • X = 0) : X = 0 := by
  have h1 := congrArg Hom.degree h
  rw [Hom.degree_nsmul, Hom.degree_zero] at h1
  have : X.degree = 0 := by
    rcases Nat.mul_eq_zero.1 h1 with h0 | h0
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h0) hℓ
    · exact h0
  exact (Hom.degree_eq_zero_iff X).1 this
end
section Geo
variable {F : Type*} [Field F] [DecidableEq (AlgebraicClosure F)]
theorem act_zero_hom {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (P : GeomPt W₁) : act (0 : Hom W₁.toAffine W₂.toAffine) P = 0 := by
  change (Hom.pointMapHom ((0 : Hom W₁.toAffine W₂.toAffine).map _)) P = 0
  rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]
theorem act_nsmul {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (n : ℕ) (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (n • f) P = n • act f P := by
  induction n with
  | zero => simp [act_zero_hom]
  | succ n ih => rw [succ_nsmul, act_add, ih, succ_nsmul]
theorem act_neg {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) : act (-f) P = -act f P := by
  have h := act_add f (-f) P
  rw [add_neg_cancel, act_zero_hom] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem act_zsmul {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (n : ℤ) (f : Hom W₁.toAffine W₂.toAffine) (P : GeomPt W₁) :
    act (n • f) P = n • act f P := by
  cases n with
  | ofNat k => simpa using act_nsmul k f P
  | negSucc k =>
    rw [negSucc_zsmul, negSucc_zsmul, act_neg, act_nsmul]
theorem act_id (W : WeierstrassCurve F) [W.IsElliptic] (P : GeomPt W) :
    act (Hom.id W.toAffine) P = P := by
  change (Hom.pointMapHom ((Hom.id W.toAffine).map _)) P = P
  rw [Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]
theorem exists_intertwiner_of_stable [Finite F] {p : ℕ} [Fact p.Prime] [ExpChar F p] (x y : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ)
    (α : EndF x) (hα : ∀ P ∈ geomKer φ, act α P ∈ geomKer φ) :
    ∃ β : EndF y, β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  set Φ : Hom (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id (shortW x.1 x.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id (shortW y.1 y.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hΩ : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := by
    intro h
    have : CharP F p := (TauCeti.CompatE.expChar_prime_iff F (Fact.out : p.Prime)).1 ‹_›
    have : CharP (AlgebraicClosure F) p :=
      charP_of_injective_algebraMap (algebraMap F _).injective p
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm
  have hker : ∀ P : EPts (shortW y.1 y.2), ℓ • P = 0 →
      endAct (shortW y.1 y.2) (Φ.comp (α.comp Ψ)) P = 0 := by
    intro P hP
    rw [endAct_apply, ← Hom.pointMapHom_apply]
    change act (Φ.comp (α.comp Ψ)) P = 0
    rw [act_comp, act_comp]
    have h1 : act Ψ P ∈ geomKer φ := by
      change act (Hom.ofIsogeny φ) (act Ψ P) = 0
      rw [← hΦ, ← act_comp, hΦΨ, act_nsmul, act_id, hP]
    have h2 := hα _ h1
    exact h2
  obtain ⟨β, hβ⟩ := exists_eq_nsmul_of_torsion_pointMap_eq_zero (shortW y.1 y.2) ℓ hΩ
    (Φ.comp (α.comp Ψ)) hker
  refine ⟨β, ?_⟩
  have h1 : ℓ • (β.comp Φ) = ℓ • (Φ.comp α) := by
    rw [← Hom.nsmul_comp, ← hβ, Hom.comp_assoc, Hom.comp_assoc α Ψ Φ, hΨΦ, Hom.comp_nsmul,
      Hom.comp_id, Hom.comp_nsmul]
  have h2 : ℓ • (β.comp Φ - Φ.comp α) = 0 := by rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero hℓ.ne_zero h2)
end Geo
section GF
variable (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
  [DecidableEq (AlgebraicClosure (GaloisField p n))] [ExpChar (GaloisField p n) p]
include hp5 hn in
theorem compare_data (x y : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (hWy : (shortW y.1 y.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) :
    ∃ (ω ω' : FractionRing (OrdinaryEnd hW)) (a c a' c' u1 v1 u2 v2 : ℤ),
      c.natAbs = endIndex x ∧ c'.natAbs = endIndex y ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω = 0 → A = 0 ∧ B = 0) ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω' = 0 → A = 0 ∧ B = 0) ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω' ∧
      (a : FractionRing (OrdinaryEnd hW)) + c * ω = a' + c' * ω' ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω' = u1 + v1 * ω ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω = u2 + v2 * ω' ∧
      (EndStable x (geomKer φ) ↔ ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') := by
  classical
  obtain ⟨ι, hιinj, hιf, hιfrob⟩ := exists_endEmbedding x y hW φ
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endData p hp5 n hn x hx hW
  obtain ⟨a', c', s', m', ω0', hb', hω0', hπ0', hc'⟩ := exists_endData p hp5 n hn y hy hWy
  set K := FractionRing (OrdinaryEnd hW) with hK
  set e : OrdinaryEnd hW →+* K := algebraMap (OrdinaryEnd hW) K with he
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set εy := OrdinaryEnd.ringEquiv hWy with hεy
  have heinj : Function.Injective e := IsFractionRing.injective (OrdinaryEnd hW) K
  set J : OrdinaryEnd hWy →+* K := ι.comp εy.toRingHom with hJ
  have hJinj : Function.Injective J := hιinj.comp εy.injective
  have hcX : ∀ u v : ℤ, e (coordMap ω0 (u, v)) = (u : K) + v * e ω0 := by
    intro u v; simp [coordMap]
  have hcY : ∀ u v : ℤ, J (coordMap ω0' (u, v)) = (u : K) + v * J ω0' := by
    intro u v; simp [coordMap]
  have hindX : ∀ A B : ℤ, (A : K) + B * e ω0 = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0 (A, B) = coordMap ω0 (0, 0) := by
      apply heinj
      rw [hcX, hcX]; simpa using h
    have := hb.1 this
    simpa using this
  have hindY : ∀ A B : ℤ, (A : K) + B * J ω0' = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0' (A, B) = coordMap ω0' (0, 0) := by
      apply hJinj
      rw [hcY, hcY]; simpa using h
    have := hb'.1 this
    simpa using this
  have hπ : (a : K) + c * e ω0 = a' + c' * J ω0' := by
    have h1 : e (εx.symm (frobEnd x)) = (a : K) + c * e ω0 := by
      rw [hπ0]; simp only [map_add, map_mul, map_intCast]
    have h2 : ι (frobEnd y) = (a' : K) + c' * J ω0' := by
      have : ι (frobEnd y) = J (εy.symm (frobEnd y)) := by
        change ι (frobEnd y) = ι (εy (εy.symm (frobEnd y)))
        rw [εy.apply_symm_apply]
      rw [this, hπ0']; simp only [map_add, map_mul, map_intCast]
    have hfr : ι (frobEnd y) = e (εx.symm (frobEnd x)) := hιfrob
    rw [← h1, ← hfr, h2]
  set Φ : Hom (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id (shortW x.1 x.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id (shortW y.1 y.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hℓ0 : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hιf' : ∀ β, e (εx.symm (Ψ.comp (β.comp Φ))) = (ℓ : K) * ι β := by
    intro β; rw [hιf β, hφ]
  have hcoY : ∀ β : EndF y, ∃ u v : ℤ, ι β = (u : K) + v * J ω0' := by
    intro β
    obtain ⟨⟨u, v⟩, hz⟩ := hb'.2 (εy.symm β)
    refine ⟨u, v, ?_⟩
    have : ι β = J (εy.symm β) := by
      change ι β = ι (εy (εy.symm β))
      rw [εy.apply_symm_apply]
    rw [this, ← hz, hcY]
  have hcoX : ∀ z : OrdinaryEnd hW, ∃ u v : ℤ, e z = (u : K) + v * e ω0 := by
    intro z
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 z
    exact ⟨u, v, by rw [← hz, hcX]⟩
  obtain ⟨u1, v1, h1⟩ : ∃ u1 v1 : ℤ, (ℓ : K) * J ω0' = u1 + v1 * e ω0 := by
    obtain ⟨u, v, h⟩ := hcoX (εx.symm (Ψ.comp ((εy ω0').comp Φ)))
    refine ⟨u, v, ?_⟩
    rw [← h, hιf']
    rfl
  have hα0 : εx.symm (εx ω0) = ω0 := by simp
  obtain ⟨u2, v2, h2⟩ : ∃ u2 v2 : ℤ, (ℓ : K) * e ω0 = u2 + v2 * J ω0' := by
    set β1 : EndF y := Φ.comp ((εx ω0).comp Ψ) with hβ1
    have hT : Ψ.comp (β1.comp Φ) = (ℓ * ℓ) • (εx ω0) := by
      simp only [hβ1, Hom.comp_assoc]
      rw [← Hom.comp_assoc Ψ Φ, hΨΦ, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id,
        smul_smul]
    have h3 : (ℓ : K) * ι β1 = (ℓ : K) * ((ℓ : K) * e ω0) := by
      rw [← hιf' β1, hT]
      rw [map_nsmul, map_nsmul, hα0, nsmul_eq_mul]
      push_cast; ring
    obtain ⟨u, v, h⟩ := hcoY β1
    refine ⟨u, v, ?_⟩
    rw [← h]
    exact (mul_left_cancel₀ hℓ0 h3).symm
  have hintX : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (e ω0) := by
    let : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hW)).isIntegral ω0).map e.toIntAlgHom
  have hintY : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (J ω0') := by
    let : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hWy)).isIntegral ω0').map J.toIntAlgHom
  refine ⟨e ω0, J ω0', a, c, a', c', u1, v1, u2, v2, hc, hc', hindX, hindY, hintX, hintY, hπ,
    h1, h2, ?_, ?_⟩
  · intro hst
    obtain ⟨β2, hβ2⟩ := exists_intertwiner_of_stable (p := p) x y φ ℓ hℓ hℓp hφ (εx ω0)
      (fun P hP => hst _ P hP)
    have hT : Ψ.comp (β2.comp Φ) = ℓ • (εx ω0) := by
      rw [hβ2, ← Hom.comp_assoc, hΨΦ, Hom.nsmul_comp, Hom.id_comp]
    have h3 : (ℓ : K) * ι β2 = (ℓ : K) * e ω0 := by
      rw [← hιf' β2, hT, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    obtain ⟨u, v, h⟩ := hcoY β2
    exact ⟨u, v, by rw [← h]; exact (mul_left_cancel₀ hℓ0 h3).symm⟩
  · rintro ⟨u3, v3, h3⟩ α P hP
    set β3 : EndF y := εy (coordMap ω0' (u3, v3)) with hβ3
    have hιβ3 : ι β3 = e ω0 := by
      have : ι β3 = J (coordMap ω0' (u3, v3)) := rfl
      rw [this, hcY, h3]
    have hT : Ψ.comp (β3.comp Φ) = ℓ • (εx ω0) := by
      apply εx.symm.injective
      apply heinj
      rw [hιf' β3, hιβ3, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    have hX : β3.comp Φ = Φ.comp (εx ω0) := by
      have h4 : Φ.comp (Ψ.comp (β3.comp Φ)) = Φ.comp (ℓ • (εx ω0)) := by rw [hT]
      rw [← Hom.comp_assoc, hΦΨ, Hom.nsmul_comp, Hom.id_comp, Hom.comp_nsmul] at h4
      have h5 : ℓ • (β3.comp Φ - Φ.comp (εx ω0)) = 0 := by
        rw [smul_sub, h4, sub_self]
      exact sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero hℓ.ne_zero h5)
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    have hid : εx.symm (Hom.id (shortW x.1 x.2).toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    have hα : α = u • Hom.id (shortW x.1 x.2).toAffine + v • εx ω0 := by
      apply εx.symm.injective
      rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
      simp [coordMap]
    have hcomm : Φ.comp α = (u • Hom.id (shortW y.1 y.2).toAffine + v • β3).comp Φ := by
      rw [hα, Hom.comp_add, Hom.comp_zsmul, Hom.comp_zsmul, Hom.comp_id, Hom.add_comp,
        Hom.zsmul_comp, Hom.zsmul_comp, Hom.id_comp, hX]
    have hPker : act Φ P = 0 := by
      have := hP
      simpa [geomKer, hΦ] using this
    change act α P ∈ geomKer φ
    have : act Φ (act α P) = 0 := by
      rw [← act_comp, hcomm, act_comp, hPker, map_zero]
    simpa [geomKer, hΦ] using this
omit [DecidableEq (AlgebraicClosure (GaloisField p n))] in
theorem isOrdinary_of_isogeny (x y : GaloisField p n × GaloisField p n)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    (shortW y.1 y.2).IsOrdinary p := by
  classical
  rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace] at hW ⊢
  rw [← traceFrob_eq_frobeniusTrace] at hW ⊢
  rwa [traceFrob_eq_of_isogeny x y φ]
include hp5 hn in
theorem endIndex_dvd_of_stable (x y : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hstab : EndStable x (geomKer φ)) :
    endIndex x ∣ endIndex y ∧ endIndex y ∣ ℓ * endIndex x := by
  have hWy := isOrdinary_of_isogeny p n x y hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2,
      hiff⟩ := compare_data p hp5 n hn x y hx hy hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_mem hℓ hind hind' hπ h1 h2 (hiff.1 hstab)
include hp5 hn in
theorem endIndex_eq_of_unstable (x y : GaloisField p n × GaloisField p n)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hns : ¬ EndStable x (geomKer φ)) :
    ℓ * endIndex y = endIndex x := by
  have hWy := isOrdinary_of_isogeny p n x y hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2,
      hiff⟩ := compare_data p hp5 n hn x y hx hy hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_not_mem hℓ hint hint' hind hind' hπ h1 h2 (fun h => hns (hiff.2 h))
end GF
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpGeom
section
noncomputable section
namespace RamanujanPetersson.Up
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
def tors (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) : AddSubgroup (GeomPt W) :=
  { carrier := {z | (N : ℤ) • z = 0}, add_mem' := fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq] at *; rw [zsmul_add, ha, hb, add_zero]
    zero_mem' := by simp
    neg_mem' := fun {a} ha => by
      simp only [Set.mem_ofPred_eq] at *; rw [zsmul_neg, ha, neg_zero]
  }
omit [Fintype F] [DecidableEq F] in
theorem mem_tors {W : WeierstrassCurve F} [W.IsElliptic] {N : ℕ} {z : GeomPt W} :
    z ∈ tors W N ↔ (N : ℤ) • z = 0 := Iff.rfl
omit [Fintype F] [DecidableEq F] in
theorem card_tors (W : WeierstrassCurve F) [W.IsElliptic] {p : ℕ} [Fact p.Prime] [CharP F p]
    (N : ℕ) (hN : ¬ p ∣ N) : Nat.card (tors W N) = N ^ 2 := by
  classical
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have hchar : (((N : ℤ)) : AlgebraicClosure F) ≠ 0 := by
    intro h
    apply hN
    have : ((N : ℕ) : AlgebraicClosure F) = 0 := by exact_mod_cast h
    exact (CharP.cast_eq_zero_iff (AlgebraicClosure F) p N).1 this
  have := WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero
    (W := W.toAffine.map (algebraMap F (AlgebraicClosure F))) hchar
  rw [Int.natAbs_natCast] at this
  exact this
theorem end_comb_apply {G : Type*} [AddCommGroup G] (A : AddMonoid.End G) (u v : ℤ) (P : G) :
    ((u : AddMonoid.End G) + (v : AddMonoid.End G) * A) P = u • P + v • A P := by
  change ((u : AddMonoid.End G) P) + ((v : AddMonoid.End G) (A P)) = _
  rw [AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply]
theorem end_sub_apply {G : Type*} [AddCommGroup G] (A : AddMonoid.End G) (r : ℤ) (P : G) :
    (A - (r : AddMonoid.End G)) P = A P - r • P := by
  change A P - (r : AddMonoid.End G) P = _
  rw [AddMonoid.End.intCast_apply]
omit [DecidableEq F] in
theorem torsion_gen {p : ℕ} [Fact p.Prime] [ExpChar F p] (hp5 : 5 ≤ p) (x : F × F)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) (N : ℕ) (hN0 : 0 < N)
    (hNp : N.Coprime p) (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (r : ℤ) :
    ∃ P : GeomPt (shortW x.1 x.2), (N : ℤ) • P = 0 ∧
      ∀ z : GeomPt (shortW x.1 x.2), (N : ℤ) • z = 0 →
        ∃ a b : ℤ, z = a • P +
          b • (actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) P := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion hp5 (shortW x.1 x.2) hW N hN0 hNp
  refine ⟨P, by simpa using hP, fun z hz => ?_⟩
  obtain ⟨α, hα⟩ := hgen z (by simpa using hz)
  obtain ⟨⟨u, v⟩, huv⟩ := hb.2 ((OrdinaryEnd.ringEquiv hW).symm α)
  set ε := OrdinaryEnd.ringEquiv hW with hε
  have hαe : α = (u : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) +
      (v : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) * ε ω := by
    have : α = ε (ε.symm α) := (ε.apply_symm_apply α).symm
    rw [this, ← huv]
    simp [coordMap]
  have hz : z = actEnd (shortW x.1 x.2) α P := by
    rw [← hα]; exact (Hom.pointMapHom_apply _ _).symm
  refine ⟨u + v * r, v, ?_⟩
  rw [hz, hαe, map_add, map_mul, map_intCast, map_intCast, map_sub, map_intCast]
  rw [end_comb_apply, end_sub_apply]
  simp [add_zsmul, zsmul_sub, mul_zsmul]
set_option maxHeartbeats 570000 in
omit [Fintype F] [DecidableEq F] in
theorem gamma_sq {p : ℕ} [Fact p.Prime] [ExpChar F p] (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ω : OrdinaryEnd hW) (s m r : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW)) (z : GeomPt (shortW x.1 x.2)) :
    (actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _)))
        ((actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) z) =
      (s - 2 * r) • (actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) z -
        (r ^ 2 - s * r + m) • z := by
  set ε := OrdinaryEnd.ringEquiv hW with hε
  have hrel0 : (ω - (r : OrdinaryEnd hW)) * (ω - (r : OrdinaryEnd hW)) =
      ((s - 2 * r : ℤ) : OrdinaryEnd hW) * (ω - (r : OrdinaryEnd hW)) -
        ((r ^ 2 - s * r + m : ℤ) : OrdinaryEnd hW) := by
    push_cast
    linear_combination hω
  have hrel := congrArg ε hrel0
  simp only [map_mul, map_sub, map_intCast] at hrel
  have hact := congrArg (fun T => actEnd (shortW x.1 x.2) T z) hrel
  simp only [map_mul, map_sub, map_intCast] at hact
  rw [map_sub, map_intCast]
  set G := actEnd (shortW x.1 x.2) (ε ω) - (r : AddMonoid.End (GeomPt (shortW x.1 x.2))) with hG
  have h1 : (G * G) z = G (G z) := rfl
  have h2 : (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) * G) z =
      (s - 2 * r) • G z := by
    change ((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) (G z) = _
    rw [AddMonoid.End.intCast_apply]
  have h3 : (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) * G -
      ((r ^ 2 - s * r + m : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2)))) z =
      (s - 2 * r) • G z - (r ^ 2 - s * r + m) • z := by
    change (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) * G) z -
      ((r ^ 2 - s * r + m : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) z = _
    rw [h2, AddMonoid.End.intCast_apply]
  rw [← h1, hact, h3]
omit [DecidableEq F] in
theorem exists_stable_line_core {p : ℕ} [Fact p.Prime] [CharP F p] [ExpChar F p] (hp5 : 5 ≤ p)
    (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω))
    (s m r c d : ℤ) (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    ∃ G : AddSubgroup (GeomPt (shortW x.1 x.2)), Nat.card G = ℓ ∧ EndStable x G := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨P, hP, hgen⟩ := torsion_gen hp5 x hW ℓ hℓ.pos hcop ω hb r
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = γ P := ⟨_, rfl⟩
  have hℓQ : (ℓ : ℤ) • Q = 0 := by
    rw [hQ, ← map_zsmul, hP, map_zero]
  have hγQ : γ Q = 0 := by
    have h := gamma_sq x hW ω s m r hω P
    rw [← hγ, ← hQ, hc, hd] at h
    rw [h, mul_comm (ℓ : ℤ) c, mul_smul, hℓQ]
    have : ((ℓ : ℤ) ^ 2 * d) • P = 0 := by
      rw [show ((ℓ : ℤ) ^ 2 * d) = ((ℓ : ℤ) * d) * ℓ by ring, mul_smul, hP, zsmul_zero]
    rw [this]; simp [zsmul_zero]
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hsub : tors (shortW x.1 x.2) ℓ ≤ AddSubgroup.zmultiples P := by
      intro z hz
      obtain ⟨a, b, rfl⟩ := hgen z (mem_tors.1 hz)
      rw [← hγ, ← hQ, hQ0, zsmul_zero, add_zero]
      exact AddSubgroup.zsmul_mem_zmultiples P a
    have h4 : Nat.card (tors (shortW x.1 x.2) ℓ) = ℓ ^ 2 :=
      card_tors (shortW x.1 x.2) ℓ (fun h => hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm)
    have : Finite (tors (shortW x.1 x.2) ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [h4]; exact pow_ne_zero 2 hℓ.ne_zero)
    have hfin : IsOfFinAddOrder P := by
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      exact ⟨ℓ, hℓ.pos, by simpa using hP⟩
    have : Finite (AddSubgroup.zmultiples P) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples]; exact (hfin.addOrderOf_pos).ne')
    have h1 : Nat.card (tors (shortW x.1 x.2) ℓ) ≤ Nat.card (AddSubgroup.zmultiples P) :=
      Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub) (AddSubgroup.inclusion_injective hsub)
    have h2 : Nat.card (AddSubgroup.zmultiples P) = addOrderOf P := Nat.card_zmultiples P
    have h3 : addOrderOf P ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using hP)
    have := Nat.le_of_dvd hℓ.pos h3
    rw [h4, h2] at h1
    nlinarith [hℓ.two_le]
  refine ⟨AddSubgroup.zmultiples Q, ?_, ?_⟩
  · rw [Nat.card_zmultiples]
    exact addOrderOf_eq_prime (by simpa using hℓQ) hQne
  · intro α P' hP'
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hP'
    obtain ⟨⟨u, v⟩, huv⟩ := hb.2 ((OrdinaryEnd.ringEquiv hW).symm α)
    have hαe : α = (u : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) +
        (v : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) *
          OrdinaryEnd.ringEquiv hW ω := by
      have : α = OrdinaryEnd.ringEquiv hW ((OrdinaryEnd.ringEquiv hW).symm α) :=
        ((OrdinaryEnd.ringEquiv hW).apply_symm_apply α).symm
      rw [this, ← huv]
      simp [coordMap]
    have hωQ : actEnd (shortW x.1 x.2) (OrdinaryEnd.ringEquiv hW ω) Q = r • Q := by
      have : actEnd (shortW x.1 x.2) (OrdinaryEnd.ringEquiv hW ω) =
          γ + (r : AddMonoid.End (GeomPt (shortW x.1 x.2))) := by
        rw [hγ, map_sub, map_intCast]; abel
      rw [this]
      change γ Q + (r : AddMonoid.End (GeomPt (shortW x.1 x.2))) Q = _
      rw [hγQ, zero_add, AddMonoid.End.intCast_apply]
    change act α (k • Q) ∈ AddSubgroup.zmultiples Q
    have hactQ : act α Q = actEnd (shortW x.1 x.2) α Q := rfl
    rw [map_zsmul (act α) k Q, hactQ, hαe, map_add, map_mul, map_intCast, map_intCast]
    rw [end_comb_apply, hωQ, smul_smul]
    rw [← add_zsmul, smul_smul]
    exact AddSubgroup.zsmul_mem_zmultiples Q _
end RamanujanPetersson.Up
namespace RamanujanPetersson.Up
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
def restrictTors {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic] (f : GeomPt W →+ GeomPt W')
    (N : ℕ) : tors W N →+ tors W' N where
  toFun z := ⟨f z.1, by
    rw [mem_tors, ← map_zsmul, mem_tors.1 z.2, map_zero]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
omit [Fintype F] [DecidableEq F] in
@[simp]
theorem restrictTors_coe {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (f : GeomPt W →+ GeomPt W') (N : ℕ) (z : tors W N) : (restrictTors f N z).1 = f z.1 := rfl
omit [Fintype F] [DecidableEq F] in
theorem tors_smul_zero {W : WeierstrassCurve F} [W.IsElliptic] (N : ℕ) (z : tors W N) :
    (N : ℤ) • z = 0 := by
  ext; simpa using mem_tors.1 z.2
end RamanujanPetersson.Up
namespace RamanujanPetersson
theorem nonsing_of_isElliptic {K : Type*} [Field K] (x : K × K) [(shortW x.1 x.2).IsElliptic] :
    4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := by
  have hΔ : (shortW x.1 x.2).Δ = -16 * (4 * x.1 ^ 3 + 27 * x.2 ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hne : (shortW x.1 x.2).Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := shortW x.1 x.2)).ne_zero
  intro h
  apply hne
  rw [hΔ, h, mul_zero]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpMain
section
noncomputable section
namespace RamanujanPetersson.Up
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem hom_relations {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (ℓ : ℕ)
    (hℓ : ℓ ≠ 0) (Φ : Hom W₁.toAffine W₂.toAffine) (Ψ : Hom W₂.toAffine W₁.toAffine)
    (hΨΦ : Ψ.comp Φ = ℓ • Hom.id W₁.toAffine) (hΦΨ : Φ.comp Ψ = ℓ • Hom.id W₂.toAffine)
    (ω0 : Hom W₁.toAffine W₁.toAffine) (β0 : Hom W₂.toAffine W₂.toAffine)
    (hβ : β0.comp Φ = Φ.comp ω0) (s m : ℤ)
    (hω0 : ω0.comp ω0 = s • ω0 - m • Hom.id W₁.toAffine) :
    Ψ.comp β0 = ω0.comp Ψ ∧
      β0.comp β0 = s • β0 - m • Hom.id W₂.toAffine := by
  have key : ∀ {V : WeierstrassCurve F} [V.IsElliptic] (Z : Hom W₂.toAffine V.toAffine),
      Z.comp Φ = 0 → Z = 0 := by
    intro V _ Z hZ
    have h1 : ℓ • Z = 0 := by
      have := congrArg (fun T => T.comp Ψ) hZ
      simp only [Hom.comp_assoc, hΦΨ, Hom.comp_nsmul, Hom.comp_id, Hom.zero_comp] at this
      exact this
    exact eq_zero_of_nsmul_eq_zero hℓ h1
  refine ⟨?_, ?_⟩
  · apply sub_eq_zero.1
    apply key
    rw [Hom.sub_comp, Hom.comp_assoc, hβ, ← Hom.comp_assoc, hΨΦ, Hom.comp_assoc, hΨΦ,
      Hom.comp_nsmul, Hom.comp_id, Hom.nsmul_comp, Hom.id_comp, sub_self]
  · apply sub_eq_zero.1
    apply key
    have e1 : (β0.comp β0).comp Φ = Φ.comp (ω0.comp ω0) := by
      rw [Hom.comp_assoc, hβ, ← Hom.comp_assoc, hβ, Hom.comp_assoc]
    rw [Hom.sub_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.id_comp, e1, hω0, hβ,
      Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, Hom.comp_id]
    abel
end RamanujanPetersson.Up
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]
private theorem natOnIdentity {A : Type*} [AddCommGroup A] (n : ℕ) (z : A) :
    (n • (1 : AddMonoid.End A)) z = (n : ℤ) • z := by
  rw [natCast_zsmul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact congrArg (· + z) ih
private theorem witnessOutside {A : Type*} [AddCommGroup A]
    (T G : AddSubgroup A) [Finite G] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (ht : Nat.card T = ℓ ^ 2) (hg : Nat.card G = ℓ) : ∃ z ∈ T, z ∉ G := by
  by_contra hcon
  push Not at hcon
  have hsub : T ≤ G := fun z hz => hcon z hz
  have h := Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub)
    (AddSubgroup.inclusion_injective hsub)
  rw [ht, hg] at h
  nlinarith [hℓ.two_le]
set_option maxHeartbeats 780000 in
theorem endIndex_eq_mul_core (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x y : GaloisField p n × GaloisField p n)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStable x (geomKer φ))
    (hdiv : endIndex x ∣ endIndex y ∧ endIndex y ∣ ℓ * endIndex x)
    (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (s m r c d : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hdisc : (endIndex x : ℤ) ^ 2 * (4 * m - s ^ 2) =
      4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2)
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    endIndex y = ℓ * endIndex x := by
  classical
  by_contra hne
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := nonsing_of_isElliptic x
  have hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 := nonsing_of_isElliptic y
  have hWy := isOrdinary_of_isogeny p n x y hW φ
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  have heq : endIndex y = endIndex x := by
    obtain ⟨j, hj⟩ := hdiv.1
    obtain ⟨k, hk⟩ := hdiv.2
    have hj' : j ∣ ℓ := by
      have : endIndex x * j ∣ endIndex x * ℓ := by rw [← hj, mul_comm]; exact hdiv.2
      exact (Nat.mul_dvd_mul_iff_left hpos).1 this
    rcases (Nat.dvd_prime hℓ).1 hj' with h1 | h1
    · rw [hj, h1, mul_one]
    · exfalso; apply hne; rw [hj, h1, mul_comm]
  obtain ⟨ω', s', m', huniq', hω', hdisc'⟩ := exists_basis_endF p hp5 n hn y hy hWy
  have htr : traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) :=
    traceFrob_eq_of_isogeny x y φ
  have hΔ : 4 * m - s ^ 2 = 4 * m' - s' ^ 2 := by
    have h1 : (endIndex x : ℤ) ^ 2 * (4 * m' - s' ^ 2) =
        4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2 := by
      rw [← heq, ← htr]; exact hdisc'
    have hne : (endIndex x : ℤ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (hdisc.trans h1.symm)
  set Φ : Hom (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id (shortW x.1 x.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id (shortW y.1 y.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  obtain ⟨β0, hβ0⟩ := exists_intertwiner_of_stable (p := p) x y φ ℓ hℓ hℓp hφ
    (OrdinaryEnd.ringEquiv hW ω) (fun P hP => hstab _ P hP)
  have hωrel : (OrdinaryEnd.ringEquiv hW ω).comp (OrdinaryEnd.ringEquiv hW ω) =
      s • OrdinaryEnd.ringEquiv hW ω - m • Hom.id (shortW x.1 x.2).toAffine := by
    have h1 := congrArg (OrdinaryEnd.ringEquiv hW) hω
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    rw [pow_two, Hom.mul_def, ← zsmul_eq_mul] at h1
    have e2 : ((m : ℤ) : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
        m • Hom.id (shortW x.1 x.2).toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2] at h1
    exact h1
  obtain ⟨hΨβ, hββ⟩ := Up.hom_relations ℓ hℓ.ne_zero Φ Ψ hΨΦ hΦΨ _ β0 hβ0 s m hωrel
  obtain ⟨B0, hB0def⟩ : ∃ B0, B0 = (OrdinaryEnd.ringEquiv hWy).symm β0 := ⟨_, rfl⟩
  have hεB0 : OrdinaryEnd.ringEquiv hWy B0 = β0 := by rw [hB0def]; simp
  have hB0sq : B0 ^ 2 = (s : OrdinaryEnd hWy) * B0 - (m : OrdinaryEnd hWy) := by
    apply (OrdinaryEnd.ringEquiv hWy).injective
    simp only [map_pow, map_sub, map_mul, map_intCast, hεB0]
    rw [pow_two, Hom.mul_def, hββ, ← zsmul_eq_mul]
    have e2 : ((m : ℤ) : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine) =
        m • Hom.id (shortW y.1 y.2).toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2]
  obtain ⟨⟨u3, v3⟩, hB0u⟩ := (huniq' B0).exists
  have hbB0 : Function.Bijective (coordMap B0) :=
    Up.coordMap_bijective_of_disc ω' B0 s' m' s m hω' hB0sq hΔ huniq' u3 v3 hB0u
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  have hcop2 : (ℓ ^ 2).Coprime p := Nat.Coprime.pow_left 2 hcop
  obtain ⟨P, hP, hgenP⟩ := Up.torsion_gen hp5 x hW (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 ω hb r
  obtain ⟨Q, hQ, hgenQ⟩ := Up.torsion_gen hp5 y hWy (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 B0 hbB0 r
  have hnp : ¬ p ∣ ℓ ^ 2 := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop2.symm
  have hcardX : Nat.card (Up.tors (shortW x.1 x.2) (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  have hcardY : Nat.card (Up.tors (shortW y.1 y.2) (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  have hfinX : Finite (Up.tors (shortW x.1 x.2) (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardX]; exact pow_ne_zero 4 hℓ.ne_zero)
  have hfinY : Finite (Up.tors (shortW y.1 y.2) (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardY]; exact pow_ne_zero 4 hℓ.ne_zero)
  have hkX : ∀ z : Up.tors (shortW x.1 x.2) (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  have hkY : ∀ z : Up.tors (shortW y.1 y.2) (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  obtain ⟨gx, hgx⟩ : ∃ g, g = actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) := ⟨_, rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ g, g = actEnd (shortW y.1 y.2) ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) := ⟨_, rfl⟩
  have hγx : ∀ z : Up.tors (shortW x.1 x.2) (ℓ ^ 2),
      Up.restrictTors gx (ℓ ^ 2) (Up.restrictTors gx (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gx (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sq x hW ω s m r hω z.1
    rw [← hgx, hc, hd] at this
    exact this
  have hγy : ∀ z : Up.tors (shortW y.1 y.2) (ℓ ^ 2),
      Up.restrictTors gy (ℓ ^ 2) (Up.restrictTors gy (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gy (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sq y hWy B0 s m r hB0sq z.1
    rw [← hgy, hc, hd] at this
    exact this
  have hPmem : P ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hP)
  have hQmem : Q ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hQ)
  have hPc : ∀ z : Up.tors (shortW x.1 x.2) (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨P, hPmem⟩ : Up.tors (shortW x.1 x.2) (ℓ ^ 2)) +
        b • Up.restrictTors gx (ℓ ^ 2) ⟨P, hPmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenP z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • P + b • gx P
    rw [hgx]; exact hab
  have hQc : ∀ z : Up.tors (shortW y.1 y.2) (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨Q, hQmem⟩ : Up.tors (shortW y.1 y.2) (ℓ ^ 2)) +
        b • Up.restrictTors gy (ℓ ^ 2) ⟨Q, hQmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenQ z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • Q + b • gy Q
    rw [hgy]; exact hab
  have hcastd : ∀ {W : WeierstrassCurve (GaloisField p n)} [W.IsElliptic] (k : ℤ),
      (k : Hom W.toAffine W.toAffine) = k • Hom.id W.toAffine := fun k => by
    rw [← Hom.one_def, zsmul_one]
  have hcommΦ : Φ.comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) =
      ((OrdinaryEnd.ringEquiv hWy B0) -
        (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)).comp Φ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hβ0, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hcommΨ : Ψ.comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) =
      ((OrdinaryEnd.ringEquiv hW ω) -
        (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)).comp Ψ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hΨβ, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hΦpt : ∀ z : GeomPt (shortW x.1 x.2), act Φ (gx z) = gy (act Φ z) := by
    intro z
    have h1 := act_comp Φ (OrdinaryEnd.ringEquiv hW ω -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) z
    have h2 := act_comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) Φ z
    rw [hcommΦ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨpt : ∀ z : GeomPt (shortW y.1 y.2), act Ψ (gy z) = gx (act Ψ z) := by
    intro z
    have h1 := act_comp Ψ (OrdinaryEnd.ringEquiv hWy B0 -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) z
    have h2 := act_comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) Ψ z
    rw [hcommΨ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨΦpt : ∀ z : GeomPt (shortW x.1 x.2), act Ψ (act Φ z) = (ℓ : ℤ) • z := by
    intro z
    rw [← act_comp, hΨΦ]
    show (actEnd (shortW x.1 x.2) (ℓ • Hom.id (shortW x.1 x.2).toAffine)) z = _
    rw [← Hom.one_def, map_nsmul, map_one]
    exact natOnIdentity ℓ z
  have hΦtors : ∀ z ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2), act Φ z ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hΨtors : ∀ z ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2), act Ψ z ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hGfin : Finite (geomKer φ) := Nat.finite_of_card_ne_zero (by rw [hker]; exact hℓ.ne_zero)
  have hGmem : ∀ g, g ∈ geomKer φ ↔ act Φ g = 0 := fun g => by
    simp [geomKer, hΦ]
  have hGtors : ∀ g ∈ geomKer φ, (ℓ : ℤ) • g = 0 := by
    intro g hg
    rw [← hΨΦpt, (hGmem g).1 hg, map_zero]
  have hGtors2 : ∀ g ∈ geomKer φ, g ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2) := by
    intro g hg
    rw [Up.mem_tors]
    push_cast
    rw [pow_two, mul_smul, hGtors g hg, zsmul_zero]
  have hg : ∃ g : Up.tors (shortW x.1 x.2) (ℓ ^ 2), g ≠ 0 ∧
      Up.restrictTors (act Φ) (ℓ ^ 2) g = 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : geomKer φ = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      by_contra hne
      have h0 : Up.restrictTors (act Φ) (ℓ ^ 2) ⟨g, hGtors2 g hg⟩ = 0 :=
        Subtype.ext ((hGmem g).1 hg)
      have hne' : (⟨g, hGtors2 g hg⟩ : Up.tors (shortW x.1 x.2) (ℓ ^ 2)) ≠ 0 := by
        intro h; apply hne; have := congrArg Subtype.val h; simpa using this
      exact hcon _ hne' h0
    rw [hbot] at hker
    simp at hker
    exact hℓ.one_lt.ne' hker.symm
  have hh : ∃ h : Up.tors (shortW y.1 y.2) (ℓ ^ 2), h ≠ 0 ∧
      Up.restrictTors (act Ψ) (ℓ ^ 2) h = 0 := by
    have hcardℓ : Nat.card (Up.tors (shortW x.1 x.2) ℓ) = ℓ ^ 2 :=
      Up.card_tors _ _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop.symm)
    obtain ⟨e, he, heG⟩ := witnessOutside (Up.tors (shortW x.1 x.2) ℓ) (geomKer φ)
      hℓ hcardℓ hker
    have heℓ : (ℓ : ℤ) • e = 0 := Up.mem_tors.1 he
    have hΦe : act Φ e ≠ 0 := fun h => heG ((hGmem e).2 h)
    have hmem : act Φ e ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2) := by
      rw [Up.mem_tors, ← map_zsmul]
      push_cast
      rw [pow_two, mul_smul, heℓ, zsmul_zero, map_zero]
    refine ⟨⟨act Φ e, hmem⟩, fun h => hΦe (by simpa using congrArg Subtype.val h), ?_⟩
    apply Subtype.ext
    show act Ψ (act Φ e) = 0
    rw [hΨΦpt, heℓ]
  exact Up.up_contradiction ℓ hℓ c d hcardX hcardY hkX hkY
    (Up.restrictTors gx (ℓ ^ 2)) (Up.restrictTors gy (ℓ ^ 2)) hγx hγy
    ⟨P, hPmem⟩ ⟨Q, hQmem⟩ hPc hQc (Up.restrictTors (act Φ) (ℓ ^ 2))
    (Up.restrictTors (act Ψ) (ℓ ^ 2))
    (fun z => Subtype.ext (hΦpt z.1)) (fun z => Subtype.ext (hΨpt z.1))
    (fun z => Subtype.ext (hΨΦpt z.1)) hg hh
end RamanujanPetersson
end
end
