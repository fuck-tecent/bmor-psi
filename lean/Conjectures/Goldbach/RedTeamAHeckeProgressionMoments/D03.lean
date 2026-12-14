import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.OrderOfElement
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D02
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M11

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.EndData
section
noncomputable section
namespace RamanujanPetersson
theorem exists_endData (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) :
    ∃ (a c s m : ℤ) (ω : TauCeti.OrdinaryEnd hW),
      Function.Bijective (coordMap ω) ∧ ω ^ 2 = s * ω - m ∧
      (TauCeti.OrdinaryEnd.ringEquiv hW).symm (frobEnd x) = (a : TauCeti.OrdinaryEnd hW) + c * ω ∧
      c.natAbs = endIndex x := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have htr : traceFrob (shortW x.1 x.2) = (shortW x.1 x.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [htr]; exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  have hend : endIndex x =
      (Subalgebra.toSubmodule
        (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  rw [hend]
  set t := traceFrob (shortW x.1 x.2) with ht
  have hdisc : t ^ 2 < 4 * (p : ℤ) ^ n := by
    have hle : t ^ 2 ≤ 4 * (p : ℤ) ^ n := by
      have := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card (W := shortW x.1 x.2)
      rw [hcard] at this; rw [htr]; exact_mod_cast this
    refine lt_of_le_of_ne hle fun h => hpt ?_
    have : (p : ℤ) ∣ t ^ 2 := by
      rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact Int.Prime.dvd_pow' (p := p) Fact.out this
  have h' : frobEnd x * frobEnd x = (t : EndF x) * frobEnd x - ((p ^ n : ℕ) : EndF x) := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x.1 x.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, ← htr, zsmul_eq_mul, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  let ε := TauCeti.OrdinaryEnd.ringEquiv hW
  have hπ : (ε.symm (frobEnd x)) ^ 2 =
      (t : TauCeti.OrdinaryEnd hW) * ε.symm (frobEnd x) -
        (((p ^ n : ℕ) : ℤ) : TauCeti.OrdinaryEnd hW) := by
    apply ε.injective
    simp only [map_pow, map_sub, map_mul, map_intCast, RingEquiv.apply_symm_apply]
    rw [sq]; push_cast at h' ⊢; exact h'
  have hrank := TauCeti.OrdinaryEnd.finrank_eq_two hW
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := TauCeti.OrdinaryEnd hW) hrank (ε.symm (frobEnd x)) t ((p ^ n : ℕ) : ℤ)
      hπ (by push_cast; exact hdisc)
  have hind : (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index = c.natAbs := by
    have := index_adjoin_ringEquiv ε (ε.symm (frobEnd x))
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]; exact hidx
  refine ⟨a, c, s, m, ω, hb, hω, hπ', ?_⟩
  rw [← hind]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.Defs
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny
def IsDiscMod (M : ℤ) : Prop := M % 4 = 0 ∨ M % 4 = 3
theorem isDiscMod_mul_sq {M : ℤ} (s : ℤ) (h : IsDiscMod M) : IsDiscMod (M * s ^ 2) := by
  unfold IsDiscMod at *
  rcases Int.emod_two_eq_zero_or_one s with h0 | h1
  · obtain ⟨k, hk⟩ : (2 : ℤ) ∣ s := Int.dvd_of_emod_eq_zero h0
    subst hk; left; ring_nf; omega
  · obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    subst hk
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [this]
    have h2 : M * (4 * (k * k + k) + 1) = 4 * (M * (k * k + k)) + M := by ring
    rw [h2]
    generalize M * (k * k + k) = m
    omega
theorem isDiscMod_endIndex (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) [(shortW x.1 x.2).IsElliptic]
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2)) :
    IsDiscMod ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (endIndex x : ℤ) ^ 2) := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hW : (shortW x.1 x.2).IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hpt
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  obtain ⟨ω, s, m, -, -, h⟩ := exists_basis_endF p hp5 n hn x hx hW
  have hf : ((endIndex x : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hpos.ne')
  rw [← h, Int.mul_ediv_cancel_left _ hf]
  unfold IsDiscMod
  have hs : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one s with h0 | h1
    · left
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ s := Int.dvd_of_emod_eq_zero h0
      subst hk; ring_nf; omega
    · right
      obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
      subst hk; ring_nf; omega
  omega
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Waterhouse.Geom
section
noncomputable section
namespace RamanujanPetersson.Waterhouse
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
abbrev GeomPt (W : WeierstrassCurve F) : Type _ :=
  (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point
variable [DecidableEq (AlgebraicClosure F)]
def act {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (α : Hom W.toAffine W'.toAffine) : GeomPt W →+ GeomPt W' :=
  (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom
def geomKer {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) : AddSubgroup (GeomPt W) :=
  (act (Hom.ofIsogeny φ)).ker
end RamanujanPetersson.Waterhouse
end
end

-- RamanujanPetersson.Modular.Deuring.Waterhouse.Module
section
noncomputable section
namespace RamanujanPetersson.Waterhouse
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
def actEnd (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom W.toAffine W.toAffine →+* AddMonoid.End (GeomPt W) where
  toFun α := act α
  map_one' := by
    ext P
    change (Hom.pointMapHom ((1 : Hom W.toAffine W.toAffine).map _)) P = P
    rw [Hom.map_one, Hom.pointMapHom_apply, Hom.one_def, Hom.id_pointMap]
  map_mul' α β := by
    ext P
    change (Hom.pointMapHom ((α * β).map _)) P =
      (Hom.pointMapHom (α.map _)) ((Hom.pointMapHom (β.map _)) P)
    rw [Hom.mul_def, Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.pointMapHom_apply, Hom.comp_pointMap]
  map_zero' := by
    ext P
    change (Hom.pointMapHom ((0 : Hom W.toAffine W.toAffine).map _)) P = 0
    rw [Hom.zero_map, Hom.pointMapHom_apply, Hom.zero_pointMap]
  map_add' α β := by
    ext P
    change (Hom.pointMapHom ((α + β).map _)) P =
      (Hom.pointMapHom (α.map _)) P + (Hom.pointMapHom (β.map _)) P
    rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
      Hom.add_pointMap]
omit [Fintype F] [DecidableEq F] in
theorem act_add {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (α β : Hom W.toAffine W'.toAffine) (P : GeomPt W) :
    act (α + β) P = act α P + act β P := by
  change (Hom.pointMapHom ((α + β).map _)) P = (Hom.pointMapHom (α.map _)) P +
    (Hom.pointMapHom (β.map _)) P
  rw [Hom.map_add, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.add_pointMap]
omit [Fintype F] [DecidableEq F] in
theorem act_zsmul {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (n : ℤ) (α : Hom W.toAffine W'.toAffine) (P : GeomPt W) :
    act (n • α) P = n • act α P := by
  change (Hom.pointMapHom ((n • α).map _)) P = n • (Hom.pointMapHom (α.map _)) P
  rw [Hom.map_zsmul, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.zsmul_pointMap]
omit [Fintype F] [DecidableEq F] in
theorem act_comp {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (g : Hom B.toAffine C.toAffine) (f : Hom A.toAffine B.toAffine) (P : GeomPt A) :
    act (g.comp f) P = act g (act f P) := by
  change (Hom.pointMapHom ((g.comp f).map _)) P = (Hom.pointMapHom (g.map _))
    ((Hom.pointMapHom (f.map _)) P)
  rw [Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.comp_pointMap]
end RamanujanPetersson.Waterhouse
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
def actO (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p)
    (α : OrdinaryEnd hW) : AddMonoid.End (GeomPt (shortW x.1 x.2)) :=
  actEnd (shortW x.1 x.2) (OrdinaryEnd.ringEquiv hW α)
def torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW)) :
    AddSubgroup (GeomPt (shortW x.1 x.2)) :=
  { carrier := {P | ∀ α ∈ 𝔞, actO x hW α P = 0}, add_mem' := fun {P Q} hP hQ α hα => by rw [map_add, hP α hα, hQ α hα, add_zero]
    zero_mem' := fun α _ => map_zero _
    neg_mem' := fun {P} hP α hα => by rw [map_neg, hP α hα, neg_zero]
  }
def annOf (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (G : AddSubgroup (GeomPt (shortW x.1 x.2))) :
    Ideal (OrdinaryEnd hW) :=
  { carrier := {α | ∀ P ∈ G, actO x hW α P = 0}, add_mem' := fun {α β} hα hβ P hP => by
      have h1 := hα P hP
      have h2 := hβ P hP
      have e : actO x hW (α + β) P = actO x hW α P + actO x hW β P := by
        simp only [actO, map_add]; rfl
      change actO x hW (α + β) P = 0
      rw [e, h1, h2, add_zero]
    zero_mem' := fun P _ => by simp [actO]
    smul_mem' := fun c {α} hα P hP => by
      have h1 := hα P hP
      have e : actO x hW (c • α) P = actO x hW c (actO x hW α P) := by
        simp only [actO, smul_eq_mul, map_mul]; rfl
      change actO x hW (c • α) P = 0
      rw [e, h1, map_zero]
  }
def invClass {R : Type*} [CommRing R] [IsDomain R] (𝔞 : Ideal R)
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) : ClassGroup R :=
  ClassGroup.mk (K := FractionRing R) h.unit
private theorem zeroAfterCommute {R A : Type*} [CommRing R] [AddCommGroup A]
    (u : R → AddMonoid.End A) (hm : ∀ x y, u (x*y) = u x * u y)
    (a b : R) (P : A) (h : u a P = 0) : u a (u b P) = 0 := by
  change (u a * u b) P = 0
  rw [← hm, mul_comm, hm]
  change u b (u a P) = 0
  rw [h, map_zero]
omit [Fintype F] [DecidableEq F] [Fact p.Prime] in
theorem act_mem_torsionIdeal (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (α : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    {P : GeomPt (shortW x.1 x.2)} (hP : P ∈ torsionIdeal x hW 𝔞) :
    act α P ∈ torsionIdeal x hW 𝔞 := by
  intro γ hγ
  set α' : OrdinaryEnd hW := (OrdinaryEnd.ringEquiv hW).symm α with hα'
  have e1 : act α = actO x hW α' := by
    simp only [actO, hα', RingEquiv.apply_symm_apply]; rfl
  have hm : ∀ a b : OrdinaryEnd hW, actO x hW (a * b) = actO x hW a * actO x hW b :=
    fun a b => by simp only [actO, map_mul]
  change actO x hW γ (act α P) = 0
  rw [e1]
  exact zeroAfterCommute (actO x hW) hm γ α' P (hP γ hγ)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.VeluDescent
section
noncomputable section
open TauCeti WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve
namespace RamanujanPetersson
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) [W.IsElliptic]
def veluSub (Φ : AddSubgroup (W⁄K).toAffine.Point) :
    AddSubgroup (((W⁄K).toAffine⁄K).toAffine.Point) :=
  Φ.map (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).toAddMonoidHom
instance veluSub_finite (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] :
    Finite (veluSub W Φ) := by
  unfold veluSub
  exact Finite.of_equiv Φ (Φ.equivMapOfInjective _
    (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).injective).toEquiv
noncomputable local instance instOffiniteAt1045L14 (X0 : Type*) [Finite X0] : Fintype X0 := Fintype.ofFinite X0
theorem galois_sum_translation (σ : K ≃ₐ[F] K) (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ)
    (gen : (W⁄K).toAffine.FunctionField) (hgen : functionFieldGaloisAction W σ gen = gen)
    (c : (W⁄K).toAffine.Point → K)
    (hc : ∀ P, c (Multiplicative.toAdd (W.pointGaloisAction σ) P) = σ (c P)) :
    functionFieldGaloisAction W σ
        (∑ Q : veluSub W Φ, (Affine.translation (W⁄K).toAffine Q.1 gen -
          algebraMap K (W⁄K).toAffine.FunctionField
            (c ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1)))) =
      ∑ Q : veluSub W Φ, (Affine.translation (W⁄K).toAffine Q.1 gen -
          algebraMap K (W⁄K).toAffine.FunctionField
            (c ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1))) := by
  classical
  let ε : Φ ≃ veluSub W Φ :=
    (Φ.equivMapOfInjective ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).toAddMonoidHom)
      (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).injective).toEquiv
  let σp : (W⁄K).toAffine.Point ≃+ (W⁄K).toAffine.Point :=
    Multiplicative.toAdd (W.pointGaloisAction σ)
  have hinj : Function.Injective (fun P : Φ => (⟨σp P, hΦ P P.2⟩ : Φ)) := fun P Q h =>
    Subtype.ext (σp.injective (congrArg Subtype.val h))
  let s : Φ ≃ Φ := Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  rw [← Equiv.sum_comp ε]
  have hε : ∀ P : Φ, (ε P).1 = (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine) P := fun P => rfl
  simp only [hε, AddEquiv.symm_apply_apply]
  rw [map_sum]
  simp only [map_sub, functionFieldGaloisAction_translation, hgen,
    functionFieldGaloisAction_algebraMap, ← hc]
  exact Equiv.sum_comp s (fun P : Φ =>
    Affine.translation (W⁄K).toAffine ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine) P) gen -
      algebraMap K (W⁄K).toAffine.FunctionField (c P))
theorem galois_veluX (σ : K ≃ₐ[F] K) (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    functionFieldGaloisAction W σ (Affine.veluX (W⁄K).toAffine (veluSub W Φ)) =
      Affine.veluX (W⁄K).toAffine (veluSub W Φ) := by
  have h := galois_sum_translation W σ Φ hΦ (W⁄K).toAffine.genericX
    (functionFieldGaloisAction_genericX W σ) Affine.Point.xCoord (fun P => by
      rw [pointGaloisAction_apply, Affine.Point.xCoord_map]; rfl)
  have hx : ∀ Q : veluSub W Φ, Affine.Point.xCoord
      ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1) =
      Affine.Point.xCoord Q.1 := fun Q => by
    simp
  simp only [hx, Finset.sum_sub_distrib, ← map_sum] at h
  rw [Affine.veluX_def]
  exact h
theorem galois_veluY (σ : K ≃ₐ[F] K) (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    functionFieldGaloisAction W σ (Affine.veluY (W⁄K).toAffine (veluSub W Φ)) =
      Affine.veluY (W⁄K).toAffine (veluSub W Φ) := by
  have h := galois_sum_translation W σ Φ hΦ (W⁄K).toAffine.genericY
    (functionFieldGaloisAction_genericY W σ) Affine.Point.yCoord (fun P => by
      rw [pointGaloisAction_apply, Affine.Point.yCoord_map]; rfl)
  have hx : ∀ Q : veluSub W Φ, Affine.Point.yCoord
      ((Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).symm Q.1) =
      Affine.Point.yCoord Q.1 := fun Q => by
    simp
  simp only [hx, Finset.sum_sub_distrib, ← map_sum] at h
  rw [Affine.veluY_def]
  exact h
theorem exists_veluCurve_baseChange [IsGalois F K] (Φ : AddSubgroup (W⁄K).toAffine.Point)
    [Finite Φ]
    (hΦ : ∀ σ : K ≃ₐ[F] K, ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    ∃ V₀ : WeierstrassCurve F,
      Affine.veluCurve (W⁄K).toAffine (veluSub W Φ) = V₀⁄K := by
  set V := Affine.veluCurve (W⁄K).toAffine (veluSub W Φ) with hV
  have hfix : ∀ σ : K ≃ₐ[F] K, V.map (σ : K →+* K) = V := by
    intro σ
    have h1 := (Affine.equation_baseChange_iff V _ _).mp
      (Affine.equation_veluX_veluY (W⁄K).toAffine (veluSub W Φ))
    have h2 := congrArg (functionFieldGaloisAction W σ) h1
    simp only [map_add, map_mul, map_pow, galois_veluX W σ Φ (hΦ σ),
      galois_veluY W σ Φ (hΦ σ), functionFieldGaloisAction_algebraMap] at h2
    have h3 : (((V.map (σ : K →+* K)).baseChange (W⁄K).toAffine.FunctionField).toAffine).Equation
        (Affine.veluX (W⁄K).toAffine (veluSub W Φ))
        (Affine.veluY (W⁄K).toAffine (veluSub W Φ)) := by
      rw [Affine.equation_baseChange_iff]
      simpa using h2
    exact (Affine.eq_veluCurve_of_equation (W⁄K).toAffine (veluSub W Φ) h3)
  have hmem : ∀ a : K, (∀ σ : K ≃ₐ[F] K, σ a = a) → a ∈ Set.range (algebraMap F K) := fun a ha => by
    exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) a).2 ha
  have c1 := hmem V.a₁ fun σ => by simpa using congrArg WeierstrassCurve.a₁ (hfix σ)
  have c2 := hmem V.a₂ fun σ => by simpa using congrArg WeierstrassCurve.a₂ (hfix σ)
  have c3 := hmem V.a₃ fun σ => by simpa using congrArg WeierstrassCurve.a₃ (hfix σ)
  have c4 := hmem V.a₄ fun σ => by simpa using congrArg WeierstrassCurve.a₄ (hfix σ)
  have c6 := hmem V.a₆ fun σ => by simpa using congrArg WeierstrassCurve.a₆ (hfix σ)
  obtain ⟨b1, hb1⟩ := c1
  obtain ⟨b2, hb2⟩ := c2
  obtain ⟨b3, hb3⟩ := c3
  obtain ⟨b4, hb4⟩ := c4
  obtain ⟨b6, hb6⟩ := c6
  refine ⟨⟨b1, b2, b3, b4, b6⟩, ?_⟩
  ext <;> simp [WeierstrassCurve.baseChange, *]
omit [DecidableEq K] [W.IsElliptic] in
theorem exists_map_eq_of_fixed_generic [IsGalois F K] (V₀ : WeierstrassCurve F)
    (χ : Isogeny (W⁄K).toAffine (V₀⁄K).toAffine)
    (hX : ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ
      (χ.fieldPullback (V₀⁄K).toAffine.genericX) = χ.fieldPullback (V₀⁄K).toAffine.genericX)
    (hY : ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ
      (χ.fieldPullback (V₀⁄K).toAffine.genericY) = χ.fieldPullback (V₀⁄K).toAffine.genericY) :
    ∃ ψ : Isogeny W.toAffine V₀.toAffine, ψ.map (algebraMap F K) = χ := by
  have h := (Isogeny.existsUnique_map_eq_iff_galoisEquivariant (K := K) W V₀ χ).2 (by
    intro σ z
    have key : ((functionFieldGaloisAction W σ).toRingHom.comp
        (χ.fieldPullback : _ →+* _)) =
        ((χ.fieldPullback : _ →+* _).comp (functionFieldGaloisAction V₀ σ).toRingHom) := by
      refine Affine.FunctionField.ringHom_ext (fun a => ?_) ?_ ?_
      · simp [AlgHom.commutes]
      · simp [hX σ]
      · simp [hY σ]
    exact RingHom.congr_fun key z)
  obtain ⟨ψ, hψ, -⟩ := h
  exact ⟨ψ, hψ⟩
theorem exists_velu_descent [IsGalois F K] (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    (hΦ : ∀ σ : K ≃ₐ[F] K, ∀ P ∈ Φ, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ Φ) :
    ∃ (V₀ : WeierstrassCurve F) (_ : V₀.IsElliptic) (ψ : Isogeny W.toAffine V₀.toAffine),
      ψ.degree = Nat.card Φ ∧ ψ.inseparableDegree = 1 ∧
        (ψ.map (algebraMap F K)).ker = veluSub W Φ := by
  obtain ⟨V₀, hV⟩ := exists_veluCurve_baseChange W Φ hΦ
  have hS : ∀ Vc : WeierstrassCurve K,
      Affine.veluCurve (W⁄K).toAffine (veluSub W Φ) = Vc →
      ∃ χ : Isogeny (W⁄K).toAffine Vc.toAffine,
        χ.fieldPullback Vc.toAffine.genericX = Affine.veluX (W⁄K).toAffine (veluSub W Φ) ∧
        χ.fieldPullback Vc.toAffine.genericY = Affine.veluY (W⁄K).toAffine (veluSub W Φ) ∧
        χ.ker = veluSub W Φ ∧ χ.degree = Nat.card Φ ∧ Vc.IsElliptic ∧
        Algebra.IsSeparable χ.fieldPullback.fieldRange (W⁄K).toAffine.FunctionField := by
    intro Vc h
    subst h
    refine ⟨Affine.veluIsogeny _ _, Affine.fieldPullback_veluIsogeny_genericX _ _,
      Affine.fieldPullback_veluIsogeny_genericY _ _, Affine.ker_veluIsogeny _ _, ?_,
      inferInstance, inferInstance⟩
    rw [Affine.degree_veluIsogeny]
    exact Nat.card_congr (Φ.equivMapOfInjective _
      (Affine.Point.equivBaseChangeSelf (W⁄K).toAffine).injective).toEquiv.symm
  obtain ⟨χ, hX, hY, hker, hdeg, hell, hsep⟩ := hS (V₀⁄K) hV
  obtain ⟨ψ, hψ⟩ := exists_map_eq_of_fixed_generic W V₀ χ
    (fun σ => by rw [hX]; exact galois_veluX W σ Φ (hΦ σ))
    (fun σ => by rw [hY]; exact galois_veluY W σ Φ (hΦ σ))
  have hE : V₀.IsElliptic := by
    have h1 : IsUnit (V₀⁄K).Δ := hell.isUnit
    have h2 : (V₀⁄K).Δ = algebraMap F K V₀.Δ := WeierstrassCurve.map_Δ _ _
    rw [h2] at h1
    refine ⟨isUnit_iff_ne_zero.2 fun h0 => ?_⟩
    rw [h0, map_zero] at h1
    exact not_isUnit_zero h1
  refine ⟨V₀, hE, ψ, ?_, ?_, ?_⟩
  · exact (Isogeny.degree_map ψ (algebraMap F K)).symm.trans
      ((congrArg Isogeny.degree hψ).trans hdeg)
  · rw [Isogeny.inseparableDegree_eq_one_iff_isSeparable]
    have : Algebra.IsSeparable (ψ.map (algebraMap F K)).fieldPullback.fieldRange
        (W.toAffine.map (algebraMap F K)).FunctionField := by
      rw [hψ]; exact hsep
    exact Isogeny.isSeparable_of_map ψ (algebraMap F K)
  · exact (congrArg Isogeny.ker hψ).trans hker
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.GalStable
section
noncomputable section
namespace RamanujanPetersson.Waterhouse
open TauCeti TauCeti.Isogeny WeierstrassCurve
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
theorem exists_pow_eq_of_galois {p : ℕ} [Fact p.Prime] [CharP F p]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x y : AlgebraicClosure F) :
    ∃ i : ℕ, σ x = x ^ (Fintype.card F ^ i) ∧ σ y = y ^ (Fintype.card F ^ i) := by
  classical
  let S := IntermediateField.adjoin F ({x, y} : Set (AlgebraicClosure F))
  have : FiniteDimensional F S := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral z)
  have : Finite S := Module.finite_of_finite F
  have : Normal F S := inferInstance
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow F p S
    (σ.restrictNormal S)
  have hx : x ∈ S := IntermediateField.subset_adjoin F _ (by simp)
  have hy : y ∈ S := IntermediateField.subset_adjoin F _ (by simp)
  refine ⟨i, ?_, ?_⟩
  · have := σ.restrictNormal_commutes S ⟨x, hx⟩
    rw [hi] at this
    simpa [Nat.card_eq_fintype_card] using this.symm
  · have := σ.restrictNormal_commutes S ⟨y, hy⟩
    rw [hi] at this
    simpa [Nat.card_eq_fintype_card] using this.symm
omit [DecidableEq F] in
theorem act_frobeniusIsogeny (W : WeierstrassCurve F) [W.IsElliptic] (P : GeomPt W) :
    act (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) P =
      WeierstrassCurve.Affine.Point.map (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)) P := by
  have := Hom.pointMap_ofIsogeny_baseChangeFrobenius (K := AlgebraicClosure F) W.toAffine P
  rw [← this, baseChangeFrobenius_def]
  change (Hom.pointMapHom ((Hom.ofIsogeny _).map _)) P = _
  rw [Hom.ofIsogeny_map, Hom.pointMapHom_apply]
  rfl
omit [Fintype F] [DecidableEq F] in
theorem galois_stable_of_frob_stable [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic] (G : AddSubgroup (GeomPt W))
    (hG : ∀ P ∈ G, act (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) P ∈ G)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∀ P ∈ G, Multiplicative.toAdd (W.pointGaloisAction σ) P ∈ G := by
  have := Fintype.ofFinite F
  intro P hP
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def]
    erw [pointGaloisAction_apply, WeierstrassCurve.Affine.Point.map_zero]
    exact G.zero_mem
  obtain ⟨i, hx, hy⟩ := exists_pow_eq_of_galois (p := p) σ x y
  have key : ∀ Q ∈ G, (WeierstrassCurve.Affine.Point.map
      (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)) Q) ∈ G := fun Q hQ => by
    rw [← act_frobeniusIsogeny]; exact hG Q hQ
  have hiter : ∀ n : ℕ, ∀ Q ∈ G, ((WeierstrassCurve.Affine.Point.map
      (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)))^[n] Q) ∈ G := by
    intro n
    induction n with
    | zero => exact fun Q hQ => hQ
    | succ n ih =>
      intro Q hQ
      erw [Function.iterate_succ_apply]
      exact ih _ (key Q hQ)
  have hcoord : ∀ n : ℕ, ∃ (a b : AlgebraicClosure F)
      (h'' : (W⁄(AlgebraicClosure F)).toAffine.Nonsingular a b),
      ((WeierstrassCurve.Affine.Point.map
        (FiniteField.frobeniusAlgHom F (AlgebraicClosure F)))^[n]
          (WeierstrassCurve.Affine.Point.some x y h)) =
        WeierstrassCurve.Affine.Point.some a b h'' ∧
      a = x ^ (Fintype.card F ^ n) ∧ b = y ^ (Fintype.card F ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨x, y, h, rfl, (by simp), (by simp)⟩
    | succ n ih =>
      obtain ⟨a, b, h'', hit, ha, hb⟩ := ih
      erw [Function.iterate_succ_apply', hit, WeierstrassCurve.Affine.Point.map_some]
      refine ⟨_, _, _, rfl, ?_, ?_⟩
      · simp [ha, pow_succ, pow_mul]
      · simp [hb, pow_succ, pow_mul]
  obtain ⟨a, b, h'', hit, ha, hb⟩ := hcoord i
  have hmem := hiter i _ hP
  erw [hit] at hmem
  have hxa : σ x = a := by rw [ha]; simpa using hx
  have hyb : σ y = b := by rw [hb]; simpa using hy
  have hEq : WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (WeierstrassCurve.Affine.Point.some x y h) = WeierstrassCurve.Affine.Point.some a b h'' := by
    erw [WeierstrassCurve.Affine.Point.map_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hxa, hyb⟩
  erw [pointGaloisAction_apply, hEq]
  exact hmem
end RamanujanPetersson.Waterhouse
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.GeomKer
section
noncomputable section
namespace RamanujanPetersson.Waterhouse
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [DecidableEq (AlgebraicClosure F)]
theorem mem_geomKer_iff {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine)
    [Algebra.IsSeparable (φ.map (algebraMap F (AlgebraicClosure F))).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))).FunctionField]
    (P : GeomPt W) :
    P ∈ geomKer φ ↔
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.toAffine.map (algebraMap F (AlgebraicClosure F))) P ∈
        (φ.map (algebraMap F (AlgebraicClosure F))).ker := by
  rw [mem_ker_iff_toPointHom_eq_zero]
  change (act (Hom.ofIsogeny φ)) P = 0 ↔ _
  simp only [act, Hom.ofIsogeny_map, Hom.pointMapHom_apply]
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
theorem act_ofIsogeny_comp {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    [C.IsElliptic] (u : Isogeny B.toAffine C.toAffine) (v : Isogeny A.toAffine B.toAffine)
    (P : GeomPt A) :
    act (Hom.ofIsogeny (u.comp v)) P = act (Hom.ofIsogeny u) (act (Hom.ofIsogeny v) P) := by
  have e : Hom.ofIsogeny (u.comp v) = (Hom.ofIsogeny u).comp (Hom.ofIsogeny v) :=
    (Hom.ofIsogeny_comp_ofIsogeny u v).symm
  change (Hom.pointMapHom ((Hom.ofIsogeny (u.comp v)).map _)) P = _
  rw [e, Hom.comp_map, Hom.pointMapHom_apply, Hom.comp_pointMap]
  change _ = (Hom.pointMapHom _) ((Hom.pointMapHom _) P)
  rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply]
theorem act_ofIsogeny_id (A : WeierstrassCurve F) [A.IsElliptic] (P : GeomPt A) :
    act (Hom.ofIsogeny (Isogeny.id A.toAffine)) P = P := by
  change (Hom.pointMapHom ((Hom.ofIsogeny (Isogeny.id A.toAffine)).map _)) P = _
  rw [← Hom.id_def, Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]
theorem geomKer_comp_of_degree_one {W W' W'' : WeierstrassCurve F} [W.IsElliptic]
    [W'.IsElliptic] [W''.IsElliptic] (ψ : Isogeny W.toAffine W'.toAffine)
    (θ : Isogeny W'.toAffine W''.toAffine) (hθ : θ.degree = 1) :
    geomKer (θ.comp ψ) = geomKer ψ := by
  obtain ⟨χ, hχ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one θ hθ
  have hid : ∀ Q : GeomPt W', act (Hom.ofIsogeny χ) (act (Hom.ofIsogeny θ) Q) = Q := fun Q => by
    rw [← act_ofIsogeny_comp, hχ, act_ofIsogeny_id]
  ext P
  simp only [geomKer, AddMonoidHom.mem_ker]
  rw [act_ofIsogeny_comp]
  constructor
  · intro h
    have := congrArg (act (Hom.ofIsogeny χ)) h
    rw [map_zero, hid] at this
    exact this
  · intro h; rw [h, map_zero]
end RamanujanPetersson.Waterhouse
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Quotient
section
noncomputable section
namespace RamanujanPetersson
open TauCeti Waterhouse
open scoped WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem exists_quotient (hp5 : 5 ≤ p) (h2 : (2 : F) ≠ 0) (x : F × F)
    (_hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) (hGfin : Finite G)
    (hGp : (Nat.card G).Coprime p)
    (hG : ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G) :
    ∃ (y : F × F) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
      (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine),
      letI := shortW_isElliptic (F := F) h2 y.1 y.2 hy
      geomKer φ = G ∧ φ.degree = Nat.card G := by
  classical
  have : CharP F p := by
    rcases ‹ExpChar F p› with _ | ⟨_, hc⟩
    · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
    · assumption
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : F) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 3).1 h')
    omega
  let Φ : AddSubgroup ((shortW x.1 x.2)⁄(AlgebraicClosure F)).toAffine.Point := G
  have : Finite Φ := hGfin
  have hΦ : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ P ∈ Φ,
      Multiplicative.toAdd ((shortW x.1 x.2).pointGaloisAction σ) P ∈ Φ := fun σ =>
    galois_stable_of_frob_stable (p := p) (shortW x.1 x.2) G hG σ
  obtain ⟨V₀, hV₀, ψ, hdeg, hinsep, hker⟩ :=
    exists_velu_descent (K := AlgebraicClosure F) (shortW x.1 x.2) Φ hΦ
  have : Invertible (2 : F) := invertibleOfNonzero h2
  have : Invertible (3 : F) := invertibleOfNonzero h3
  have hS : (V₀.toShortNF • V₀).IsShortNF := V₀.toShortNF_spec
  have := hV₀
  set C := V₀.toShortNF with hC
  set a := (C • V₀).a₄ with ha
  set b := (C • V₀).a₆ with hb
  have hCV : C • V₀ = shortW a b := by
    ext <;> simp [shortW, ha, hb]
  have hE : (C • V₀).IsElliptic := inferInstance
  have hy : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, shortW]
      ring
    have hunit : IsUnit (shortW a b).Δ := by rw [← hCV]; exact hE.isUnit
    rw [hΔ] at hunit
    intro h0
    rw [h0, mul_zero] at hunit
    exact not_isUnit_zero hunit
  have hEy : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hy
  let θ : Isogeny V₀.toAffine (shortW a b).toAffine :=
    Isogeny.variableChangeIsogeny (C := C) hCV
  have hθ : θ.degree = 1 := Isogeny.degree_variableChangeIsogeny C hCV
  have : Algebra.IsSeparable ψ.fieldPullback.fieldRange
      (shortW x.1 x.2).toAffine.FunctionField :=
    (Isogeny.inseparableDegree_eq_one_iff_isSeparable ψ).1 hinsep
  have : Algebra.IsSeparable (ψ.map (algebraMap F (AlgebraicClosure F))).fieldPullback.fieldRange
      ((shortW x.1 x.2).toAffine.map (algebraMap F (AlgebraicClosure F))).FunctionField :=
    Isogeny.isSeparable_map ψ _
  have hgk : geomKer ψ = G := by
    ext P
    rw [mem_geomKer_iff ψ P, hker]
    exact AddSubgroup.mem_map_iff_mem
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        ((shortW x.1 x.2)⁄(AlgebraicClosure F)).toAffine).injective
  refine ⟨(a, b), hy, θ.comp ψ, ?_⟩
  change geomKer (θ.comp ψ) = G ∧ (θ.comp ψ).degree = Nat.card G
  refine ⟨?_, ?_⟩
  · rw [geomKer_comp_of_degree_one ψ θ hθ, hgk]
  · rw [Isogeny.degree_comp, hθ, one_mul, hdeg]
    rfl
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.EndEmb
section
noncomputable section
namespace RamanujanPetersson
open TauCeti
open TauCeti.Isogeny (Hom)
variable {F : Type*} [Field F] {p : ℕ} [ExpChar F p]
section Aux
variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (φ : Isogeny W W')
def sandwich (β : Hom W' W') : Hom W W :=
  (Hom.ofIsogeny φ).dual.comp (β.comp (Hom.ofIsogeny φ))
theorem sandwich_add (β β' : Hom W' W') : sandwich φ (β + β') = sandwich φ β + sandwich φ β' := by
  unfold sandwich
  rw [Hom.add_comp, Hom.comp_add]
theorem sandwich_one : sandwich φ 1 = (φ.degree : ℤ) • (1 : Hom W W) := by
  unfold sandwich
  rw [Hom.one_def, Hom.id_comp, Hom.dual_comp_self, Hom.degree_ofIsogeny, Hom.one_def,
    natCast_zsmul]
theorem sandwich_mul (β β' : Hom W' W') :
    sandwich φ β * sandwich φ β' = (φ.degree : ℤ) • sandwich φ (β * β') := by
  unfold sandwich
  have hc : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = (φ.degree : ℤ) • Hom.id W' := by
    rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, natCast_zsmul]
  rw [Hom.mul_def, Hom.mul_def, Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (Hom.ofIsogeny φ),
    hc, Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.comp_zsmul, ← Hom.comp_assoc β]
theorem sandwich_eq_zero (β : Hom W' W') : sandwich φ β = 0 ↔ β = 0 := by
  unfold sandwich
  rw [Hom.comp_eq_zero_iff, Hom.comp_eq_zero_iff]
  have h1 : (Hom.ofIsogeny φ).dual ≠ 0 := by
    rw [Ne, Hom.dual_eq_zero_iff]; exact Hom.ofIsogeny_ne_zero φ
  simp [Hom.ofIsogeny_ne_zero φ]
end Aux
theorem exists_endEmbedding [Finite F] (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ ι : Isogeny.Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+*
        FractionRing (OrdinaryEnd hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (OrdinaryEnd hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm (frobEnd x)) := by
  classical
  set e := OrdinaryEnd.ringEquiv hW with he
  set K := FractionRing (OrdinaryEnd hW) with hK
  let T : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+ K :=
    { toFun := fun β => algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ β))
      map_zero' := by
        have : sandwich φ 0 = 0 := (sandwich_eq_zero φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_add] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    change algebraMap _ K (e.symm (sandwich φ β)) * algebraMap _ K (e.symm (sandwich φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwich φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mul, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    change algebraMap _ K (e.symm (sandwich φ 1)) = _
    rw [sandwich_one, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        change T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
        rw [div_mul_div_comm, hTmul]
        exact (mul_div_mul_left _ _ hN).symm
      map_zero' := by simp
      map_add' := fun β β' => by simp [add_div] }
  refine ⟨ι, ?_, ?_, ?_⟩
  · intro β β' h
    have h1 : T β = T β' := by
      have := congrArg (fun z => z * (φ.degree : K)) h
      simpa [ι, hN] using this
    have h2 : T (β - β') = 0 := by rw [map_sub, h1, sub_self]
    have h3 : sandwich φ (β - β') = 0 := by
      have : algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zero φ _).1 h3)
  · intro β
    change algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    change T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwich φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        (φ.degree : ℤ) • frobEnd x := by
      unfold sandwich frobEnd
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    change T _ / (φ.degree : K) = _
    change algebraMap _ K (e.symm (sandwich φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Sep
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny
theorem charP_of_expChar {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [ExpChar F p] :
    CharP F p := by
  rcases ‹ExpChar F p› with _ | ⟨_, _⟩
  · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
  · assumption
theorem inseparableDegree_eq_one_of_coprime {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {W₁ W₂ : WeierstrassCurve.Affine K} (φ : Isogeny W₁ W₂)
    (h : Nat.Coprime φ.degree p) : φ.inseparableDegree = 1 := by
  have : CharP W₁.FunctionField p := charP_of_injective_algebraMap
    (algebraMap K W₁.FunctionField).injective p
  set S := φ.fieldPullback.fieldRange
  have : CharP S p := (RingHom.charP_iff (algebraMap S W₁.FunctionField)
    (algebraMap S W₁.FunctionField).injective p).2 inferInstance
  have : ExpChar S p := ExpChar.prime Fact.out
  have hd : φ.separableDegree * φ.inseparableDegree = φ.degree :=
    φ.separableDegree_mul_inseparableDegree
  have hdvd : φ.inseparableDegree ∣ φ.degree := Dvd.intro_left _ hd
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow (separableClosure S W₁.FunctionField)
    W₁.FunctionField p
  have : φ.inseparableDegree = p ^ n := by
    rw [inseparableDegree_def]
    exact hn
  rw [this] at hdvd ⊢
  have hc : Nat.Coprime (p ^ n) φ.degree := (Nat.Coprime.pow_left n h.symm)
  have := Nat.Coprime.eq_one_of_dvd hc hdvd
  rw [this]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Fact
section
noncomputable section
namespace RamanujanPetersson.Waterhouse
open TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve
variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]
theorem exists_comp_of_geomKer_le {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (ψ₁ : Isogeny A.toAffine B.toAffine) (ψ₂ : Isogeny A.toAffine C.toAffine)
    (h₁ : Nat.Coprime ψ₁.degree p) (h₂ : Nat.Coprime ψ₂.degree p)
    (h : geomKer ψ₁ ≤ geomKer ψ₂) :
    ∃ θ : Isogeny B.toAffine C.toAffine, θ.comp ψ₁ = ψ₂ := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap ι.injective p
  have s₁ : Algebra.IsSeparable ψ₁.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₁).1 (inseparableDegree_eq_one_of_coprime ψ₁ h₁)
  have s₂ : Algebra.IsSeparable ψ₂.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₂).1 (inseparableDegree_eq_one_of_coprime ψ₂ h₂)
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
end RamanujanPetersson.Waterhouse
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.DegPoly
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F]
theorem exists_degree_translate {W : WeierstrassCurve.Affine F} [W.IsElliptic] {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (f : Hom W W) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ∃ k : ℕ, k ≤ 2 ∧
      ¬ (p : ℤ) ∣ ((f + ((k : ℤ) * c) • (1 : Hom W W)).degree : ℤ) := by
  have key : ∀ m : ℤ, ((f + m • (1 : Hom W W)).degree : ℤ) =
      (f.degree : ℤ) + m * QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 + m * m := by
    intro m
    have h1 := QuadraticMap.map_add (Hom.degreeForm W W) f (m • (1 : Hom W W))
    have h2 := QuadraticMap.map_smul (Hom.degreeForm W W) m (1 : Hom W W)
    have h3 : QuadraticMap.polar (Hom.degreeForm W W) f (m • (1 : Hom W W)) =
        m * QuadraticMap.polar (Hom.degreeForm W W) f 1 := by
      rw [QuadraticMap.polar_smul_right]; rfl
    simp only [Hom.degreeForm_apply] at h1 h2 h3
    have h1deg : ((1 : Hom W W).degree : ℤ) = 1 := by rw [Hom.one_def, Hom.degree_id]; rfl
    have hfun : ⇑(Hom.degreeForm W W) = fun h : Hom W W ↦ (h.degree : ℤ) :=
      funext fun h => Hom.degreeForm_apply h
    rw [hfun] at h1 h3
    rw [h1, h3, h2, h1deg]
    simp only [smul_eq_mul]
    ring
  by_contra hcon
  push Not at hcon
  have a0 := hcon 0 (by norm_num)
  have a1 := hcon 1 (by norm_num)
  have a2 := hcon 2 (by norm_num)
  simp only [key] at a0 a1 a2
  generalize (f.degree : ℤ) = d at a0 a1 a2
  generalize QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 = t at a0 a1 a2
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have e : (p : ℤ) ∣ 2 * (c * c) := by
    have : 2 * (c * c) = (d + ((2:ℕ):ℤ) * c * t + (((2:ℕ):ℤ) * c) * (((2:ℕ):ℤ) * c)) -
        2 * (d + ((1:ℕ):ℤ) * c * t + (((1:ℕ):ℤ) * c) * (((1:ℕ):ℤ) * c)) +
        (d + ((0:ℕ):ℤ) * c * t + (((0:ℕ):ℤ) * c) * (((0:ℕ):ℤ) * c)) := by
      push_cast; ring
    rw [this]
    exact dvd_add (dvd_sub a2 (dvd_mul_of_dvd_right a1 2)) a0
  rcases hp.dvd_or_dvd e with h2 | h2
  · have := Int.le_of_dvd (by norm_num) h2
    omega
  · rcases hp.dvd_or_dvd h2 with h | h <;> exact hc h
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.EndFree
section
noncomputable section
namespace RamanujanPetersson
open TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F]
theorem exists_basis_hom_of_sq_lt (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)) :
    ∃ e₁ e₂ : Hom W.toAffine W.toAffine,
      ∀ f : Hom W.toAffine W.toAffine, ∃! c : ℤ × ℤ, f = c.1 • e₁ + c.2 • e₂ := by
  classical
  have hfin := SS.module_finite_hom W (SS.frobenius_notMem_range_of_sq_lt W ht)
  have : Module.Free ℤ (Hom W.toAffine W.toAffine) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ (Hom W.toAffine W.toAffine)
    (SS.finrank_hom W (SS.frobenius_notMem_range_of_sq_lt W ht))
  have key : ∀ c0 c1 : ℤ,
      b.repr (c0 • b 0 + c1 • b 1) = Finsupp.single 0 c0 + Finsupp.single 1 c1 := by
    intro c0 c1
    rw [map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  refine ⟨b 0, b 1, fun f => ⟨(b.repr f 0, b.repr f 1), ?_, ?_⟩⟩
  · have := b.sum_repr f
    rw [Fin.sum_univ_two] at this
    exact this.symm
  · rintro ⟨c0, c1⟩ hc
    simp only at hc
    have h := congrArg b.repr hc
    rw [key] at h
    have h0 := congrArg (fun g => g 0) h
    have h1 := congrArg (fun g => g 1) h
    simp at h0 h1
    exact Prod.ext h0.symm h1.symm
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.EndQBasis
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny
variable {F : Type*} [Field F] [Finite F]
theorem exists_basis_one_omega (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)) :
    ∃ ω : Hom W.toAffine W.toAffine,
      ∀ f : Hom W.toAffine W.toAffine, ∃! uv : ℤ × ℤ,
        f = (uv.1 : Hom W.toAffine W.toAffine) + (uv.2 : Hom W.toAffine W.toAffine) * ω := by
  classical
  obtain ⟨e₁, e₂, he⟩ := exists_basis_hom_of_sq_lt W ht
  obtain ⟨⟨a, b⟩, h1, -⟩ := he 1
  simp only at h1
  have hg : Int.gcd a b = 1 := by
    have hne : Int.gcd a b ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      obtain ⟨rfl, rfl⟩ := h0
      simp only [Hom.one_def, zero_smul, add_zero] at h1
      exact one_ne_zero h1
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    set g : ℤ := (Int.gcd a b : ℤ) with hgdef
    have hg0 : g ≠ 0 := by simpa [hgdef] using hne
    have hu : g • (a' • e₁ + b' • e₂) = (1 : Hom W.toAffine W.toAffine) := by
      rw [h1, ha', hb', smul_add, smul_smul, smul_smul]
    obtain ⟨n, hn⟩ := Hom.mem_range_of_zsmul_mem_range (W := W.toAffine)
      (R := ℤ) (ι := Int.castRingHom _) (Int.cast_injective) (f := a' • e₁ + b' • e₂) (N := g)
      hg0 ⟨1, by rw [map_one]; exact hu.symm⟩
    have h2 : ((g * n : ℤ) : Hom W.toAffine W.toAffine) = 1 := by
      rw [← hu, ← hn]
      simp [zsmul_eq_mul]
    have h3 : g * n = 1 :=
      Int.cast_injective (α := Hom W.toAffine W.toAffine) (by rw [h2]; simp)
    have h4 : g = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h3
    omega
  have hbez := Int.gcd_eq_gcd_ab a b
  rw [hg] at hbez
  set d' := Int.gcdA a b with hd'
  set c : ℤ := -Int.gcdB a b with hc
  have hdet : a * d' - b * c = 1 := by
    rw [hc]; push_cast at hbez; linarith
  have key : ∀ u v : ℤ, (u : Hom W.toAffine W.toAffine) +
      (v : Hom W.toAffine W.toAffine) * (c • e₁ + d' • e₂) =
      (u * a + v * c) • e₁ + (u * b + v * d') • e₂ := by
    intro u v
    have hu : (u : Hom W.toAffine W.toAffine) = u • (1 : Hom W.toAffine W.toAffine) :=
      (zsmul_one u).symm
    have hv : (v : Hom W.toAffine W.toAffine) * (c • e₁ + d' • e₂) = v • (c • e₁ + d' • e₂) :=
      (zsmul_eq_mul (c • e₁ + d' • e₂) v).symm
    rw [hu, hv, h1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul, add_smul]
    abel
  refine ⟨c • e₁ + d' • e₂, fun f => ?_⟩
  obtain ⟨⟨c1, c2⟩, hf, huniq⟩ := he f
  simp only at hf huniq
  refine ⟨(c1 * d' - c2 * c, c2 * a - c1 * b), ?_, ?_⟩
  · simp only
    rw [key, hf]
    have e1 : (c1 * d' - c2 * c) * a + (c2 * a - c1 * b) * c = c1 := by
      linear_combination c1 * hdet
    have e2 : (c1 * d' - c2 * c) * b + (c2 * a - c1 * b) * d' = c2 := by
      linear_combination c2 * hdet
    rw [e1, e2]
  · rintro ⟨u, v⟩ huv
    simp only at huv
    rw [key] at huv
    have := huniq (u * a + v * c, u * b + v * d') huv
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1', h2'⟩ := this
    simp only [Prod.mk.injEq]
    constructor
    · linear_combination d' * h1' - c * h2' - u * hdet
    · linear_combination a * h2' - b * h1' - v * hdet
variable {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem nonempty_qBasis_ordinaryEnd (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) : Nonempty (QBasis (OrdinaryEnd hW)) := by
  have := Fintype.ofFinite F
  have ht := sq_lt_four_card_of_isOrdinary W hW
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := ht
  obtain ⟨ω, hω⟩ := exists_basis_one_omega W ht'
  set φ := OrdinaryEnd.ringEquiv hW with hφ
  refine ⟨⟨φ.symm ω,
    QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) ω 1,
    (ω.degree : ℤ), ?_, ?_⟩⟩
  · intro z
    obtain ⟨uv, h, huniq⟩ := hω (φ z)
    refine ⟨uv, φ.injective ?_, fun uv' h' => huniq uv' ?_⟩
    · simpa [map_add, map_mul, map_intCast] using h
    · simpa [map_add, map_mul, map_intCast] using congrArg φ h'
  · apply φ.injective
    have h := Hom.mul_self_eq_polar_smul_sub_degree ω
    have e1 :
        (QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) ω 1 : ℤ) • ω =
          ((QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) ω 1 : ℤ) :
            Hom W.toAffine W.toAffine) * ω := zsmul_eq_mul _ _
    have e2 : ((ω.degree : ℤ)) • (1 : Hom W.toAffine W.toAffine) =
        ((ω.degree : ℤ) : Hom W.toAffine W.toAffine) := zsmul_one _
    rw [e1, e2] at h
    simpa [map_sub, map_mul, map_pow, map_intCast, pow_two] using h
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.TorsionGeom
section
noncomputable section
namespace RamanujanPetersson
open TauCeti TauCeti.Isogeny Waterhouse
variable {F : Type*} [Field F] [DecidableEq (AlgebraicClosure F)] {p : ℕ} [Fact p.Prime]
  [ExpChar F p]
theorem exists_torsion_equiv [Finite F] (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (Q : QBasis (OrdinaryEnd hW)) (N : ℕ) [NeZero N]
    (hN : N.Coprime p) :
    ∃ e : QuotN N (O := OrdinaryEnd hW) ≃ {R : GeomPt (shortW x.1 x.2) // N • R = 0},
      ∀ (a : OrdinaryEnd hW) (z : QuotN N (O := OrdinaryEnd hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z) :
            GeomPt (shortW x.1 x.2)) =
          actO x hW a (e z) := by
  classical
  have := Fintype.ofFinite F
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨P, hPN, hPgen⟩ := exists_generator_torsion hp5 (shortW x.1 x.2) hW N hN0 hN
  have hadd : ∀ (a b : OrdinaryEnd hW) (R : GeomPt (shortW x.1 x.2)),
      actO x hW (a + b) R = actO x hW a R + actO x hW b R := fun a b R => by
    simp only [actO, map_add]; rfl
  have hmul : ∀ (a b : OrdinaryEnd hW) (R : GeomPt (shortW x.1 x.2)),
      actO x hW (a * b) R = actO x hW a (actO x hW b R) := fun a b R => by
    simp only [actO, map_mul]; rfl
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  have hzero : ∀ R : GeomPt (shortW x.1 x.2), actO x hW (0 : OrdinaryEnd hW) R = 0 := fun R => by
    simp only [actO, map_zero]; rfl
  let f : OrdinaryEnd hW → GeomPt (shortW x.1 x.2) := fun α => actO x hW α P
  have hfJ : ∀ r : OrdinaryEnd hW, f (r * (N : OrdinaryEnd hW)) = 0 := fun r => by
    change actO x hW (r * (N : OrdinaryEnd hW)) P = 0
    rw [hmul, hnat, hPN]
    exact (actO x hW r).map_zero
  let ev : QuotN N (O := OrdinaryEnd hW) → GeomPt (shortW x.1 x.2) :=
    fun a => f (Ideal.Quotient.mk_surjective a).choose
  have ev_mk : ∀ z : OrdinaryEnd hW,
      ev (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z) = f z := by
    intro z
    change f (Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z)).choose = f z
    set w := (Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z)).choose
    have hw : Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) w =
        Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z :=
      (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) z)).choose_spec
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hw
    obtain ⟨r, hr⟩ := hw
    have : w = z + r * (N : OrdinaryEnd hW) := by rw [hr]; ring
    change f w = f z
    rw [this]
    change actO x hW (z + r * (N : OrdinaryEnd hW)) P = actO x hW z P
    rw [hadd]
    have := hfJ r
    change actO x hW (r * (N : OrdinaryEnd hW)) P = 0 at this
    rw [this, add_zero]
  have hev_mem : ∀ z, N • ev z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [ev_mk]
    change N • actO x hW w P = 0
    rw [← hnat, ← hmul, mul_comm, hmul, hnat, hPN]
    exact (actO x hW w).map_zero
  have hev_act : ∀ (a : OrdinaryEnd hW) (z : QuotN N (O := OrdinaryEnd hW)),
      ev (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z) = actO x hW a (ev z) := by
    intro a z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ev_mk, ev_mk]
    exact hmul a w P
  have : Finite (QuotN N (O := OrdinaryEnd hW)) := finite_quotN Q N
  let g : QuotN N (O := OrdinaryEnd hW) → {R : GeomPt (shortW x.1 x.2) // N • R = 0} :=
    fun z => ⟨ev z, hev_mem z⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨R, hR⟩
    obtain ⟨α, hα⟩ := hPgen R hR
    refine ⟨Ideal.Quotient.mk _ ((OrdinaryEnd.ringEquiv hW).symm α), Subtype.ext ?_⟩
    change ev _ = R
    rw [ev_mk]
    change actO x hW ((OrdinaryEnd.ringEquiv hW).symm α) P = R
    simp only [actO, RingEquiv.apply_symm_apply]
    exact (Hom.pointMapHom_apply (α.map (algebraMap F (AlgebraicClosure F))) P).trans hα
  have hK : (N : AlgebraicClosure F) ≠ 0 := by
    have : ExpChar (AlgebraicClosure F) p :=
      expChar_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    have : CharP (AlgebraicClosure F) p :=
      (TauCeti.CompatE.expChar_prime_iff (R := AlgebraicClosure F) Fact.out).1 ‹_›
    intro h0
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hN.symm.eq_one_of_dvd h0)
  have hcardE : Nat.card {R : GeomPt (shortW x.1 x.2) // N • R = 0} = N ^ 2 := by
    have := (shortW x.1 x.2).toAffine.map (algebraMap F (AlgebraicClosure F))
      |>.natCard_setOf_zsmul_eq_zero (n := (N : ℤ)) (by simpa using hK)
    simp only [Int.natAbs_natCast] at this
    rw [← this]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun R => ?_)
    rw [Set.mem_ofPred_eq, natCast_zsmul]
  have hbij : Function.Bijective g :=
    hsurj.bijective_of_nat_card_le (by
      rw [hcardE, card_quotN Q N])
  exact ⟨Equiv.ofBijective g hbij, hev_act⟩
omit [Fact p.Prime] in
theorem mem_torsionIdeal_iff (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (N : ℕ)
    (e : QuotN N (O := OrdinaryEnd hW) ≃ {R : GeomPt (shortW x.1 x.2) // N • R = 0})
    (he : ∀ (a : OrdinaryEnd hW) (z : QuotN N (O := OrdinaryEnd hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z) :
            GeomPt (shortW x.1 x.2)) =
          actO x hW a (e z))
    (𝔞 : Ideal (OrdinaryEnd hW)) (hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞) (R : GeomPt (shortW x.1 x.2)) :
    R ∈ torsionIdeal x hW 𝔞 ↔ ∃ z : QuotN N (O := OrdinaryEnd hW),
      (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0) ∧
        (e z : GeomPt (shortW x.1 x.2)) = R := by
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  have e0 : (e 0 : GeomPt (shortW x.1 x.2)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actO, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (shortW x.1 x.2)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  constructor
  · intro hR
    have hRN : N • R = 0 := by
      rw [← hnat]; exact hR _ hN𝔞
    refine ⟨e.symm ⟨R, hRN⟩, fun a ha => einj _ ?_, by simp⟩
    rw [he]
    simpa using hR a ha
  · rintro ⟨z, hz, rfl⟩ a ha
    rw [← he, hz a ha]
    exact e0
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Torsion
section
noncomputable section
namespace RamanujanPetersson
open TauCeti Waterhouse
variable {F : Type*} [Field F] [Finite F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]
theorem natCard_cast_quot_eq_zero {R : Type*} [CommRing R] (I : Ideal R) [Finite (R ⧸ I)] :
    (Nat.card (R ⧸ I) : R ⧸ I) = 0 := by
  have := Fintype.ofFinite (R ⧸ I)
  have h := card_nsmul_eq_zero (G := R ⧸ I) (x := 1)
  rw [← Nat.card_eq_fintype_card, nsmul_one] at h
  exact h
theorem card_torsionIdeal (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (_h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hcop : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p) :
    Nat.card (torsionIdeal x hW 𝔞) = Nat.card (OrdinaryEnd hW ⧸ 𝔞) := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ordinaryEnd (shortW x.1 x.2) hW
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  have : NeZero (Nat.card (OrdinaryEnd hW ⧸ 𝔞)) := ⟨hN0⟩
  have : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equiv hp5 x hW Q N hcop
  have hmem := mem_torsionIdeal_iff x hW N e he 𝔞 hN𝔞
  refine Eq.trans ?_ (card_ann Q N 𝔞 hN𝔞)
  let g : {z : QuotN N (O := OrdinaryEnd hW) //
      ∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0} →
      torsionIdeal x hW 𝔞 := fun z => ⟨(e z.1).1, (hmem _).2 ⟨z.1, z.2, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z z' hzz => ?_, fun R => ?_⟩
    · have h1 : (e z.1).1 = (e z'.1).1 := congrArg (fun r : torsionIdeal x hW 𝔞 => r.1) hzz
      exact Subtype.ext (e.injective (Subtype.ext h1))
    · obtain ⟨z, hz, hzR⟩ := (hmem R.1).1 R.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzR⟩
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm
theorem annOf_torsionIdeal (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (_h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hcop : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p) :
    annOf x hW (torsionIdeal x hW 𝔞) = 𝔞 := by
  classical
  obtain ⟨Q⟩ := nonempty_qBasis_ordinaryEnd (shortW x.1 x.2) hW
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hcop
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hcop)
  have : NeZero (Nat.card (OrdinaryEnd hW ⧸ 𝔞)) := ⟨hN0⟩
  have : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  obtain ⟨e, he⟩ := exists_torsion_equiv hp5 x hW Q N hcop
  have hmem := mem_torsionIdeal_iff x hW N e he 𝔞 hN𝔞
  have e0 : (e 0 : GeomPt (shortW x.1 x.2)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actO, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (shortW x.1 x.2)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  ext α
  have key : α ∈ annOf x hW (torsionIdeal x hW 𝔞) ↔
      ∀ z : QuotN N (O := OrdinaryEnd hW),
        (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) a * z = 0) →
          Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) α * z = 0 := by
    constructor
    · intro hα z hz
      apply einj
      rw [he]
      exact hα _ ((hmem _).2 ⟨z, hz, rfl⟩)
    · intro hα R hR
      obtain ⟨z, hz, rfl⟩ := (hmem R).1 hR
      rw [← he, hα z hz]
      exact e0
  rw [key, ann_ann Q N 𝔞 (Ideal.Quotient.mk (nIdeal N : Ideal (OrdinaryEnd hW)) α)]
  have hle : (nIdeal N : Ideal (OrdinaryEnd hW)) ≤ 𝔞 := by
    rw [Ideal.span_le]; simpa using hN𝔞
  constructor
  · intro h
    obtain ⟨a, ha, haα⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h
    rw [Ideal.Quotient.eq] at haα
    have := hle (Ideal.neg_mem_iff _ |>.2 haα)
    have h2 : α = a - (a - α) := by ring
    rw [h2]
    exact 𝔞.sub_mem ha (hle haα)
  · intro h
    exact Ideal.mem_map_of_mem _ h
end RamanujanPetersson
end
end
