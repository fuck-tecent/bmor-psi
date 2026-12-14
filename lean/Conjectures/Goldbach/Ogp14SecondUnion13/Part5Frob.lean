import Conjectures.Goldbach.Ogp14SecondUnion13.Part7Shifts

-- Adapted for the second curve from Ogp14FirstUnion13.Part5Frob at 25b08373e.

open OAI.NumberTheory.Transcendence Arith Local Artin Artin.DivisionAux
open WeierstrassCurve TauCeti.Isogeny ArtinLines
open TauCeti.Isogeny.Hom hiding map_sub map_neg map_one
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry

-- Trace via the determinant at one, as in RedTeamAHeckeProgressionMoments.T40.
set_option maxHeartbeats 1200000 in
lemma frob_det_trace {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    {L : Type} [Field L] [Algebra (ZMod p) L] [IsSepClosed L] [DecidableEq L]
    (C : WeierstrassCurve (ZMod p)) [C.IsElliptic] (hl : (l : L) ≠ 0) :
    let F := (ofIsogeny (baseChangeFrobenius L C.toAffine)).torsionLinearMap l
    LinearMap.det F = (p : ZMod l) ∧
    LinearMap.trace (ZMod l) _ F = (p : ZMod l) + 1 - Nat.card C.toAffine.Point := by
  dsimp only
  have hd := det_torsionLinearMap_ofIsogeny_baseChangeFrobenius C.toAffine hl
  rw [Nat.card_zmod] at hd
  refine ⟨hd,?_⟩
  obtain ⟨b⟩ := (C.baseChange L).nonempty_basis_torsionBy l hl
  let π := ofIsogeny (baseChangeFrobenius L C.toAffine)
  let M := LinearMap.toMatrix b b (π.torsionLinearMap l)
  have hdet : M.det = (p : ZMod l) := by rw [LinearMap.det_toMatrix]; exact hd
  have h1 : (1 - M).det = (C.pointCount : ZMod l) := by
    rw [← degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount (K := L) C.toAffine,
      ← det_torsionLinearMap hl, ← LinearMap.det_toMatrix b, torsionLinearMap_sub,
      torsionLinearMap_id, map_sub, LinearMap.toMatrix_id]
  rw [C.pointCount_eq_card_point] at h1
  have h := Matrix.det_one_sub_fin_two M
  rw [h1,hdet] at h
  rw [LinearMap.trace_eq_matrix_trace (ZMod l) b]
  change M.trace = _
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma frob_transport {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    {L : Type} [Field L] [Algebra (ZMod p) L] [IsSepClosed L] [DecidableEq L]
    (C : WeierstrassCurve (ZMod p)) [C.IsElliptic] (hl : (l : L) ≠ 0)
    (A : WeierstrassCurve L) (hA : A = C.baseChange L)
    (g : V l ≃+ V l) (e : V l ≃+ Tor A.toAffine.Point l)
    (h : ∀ z x y, ∀ hx : A.toAffine.Nonsingular x y,
      (e z).val = .some x y hx →
      ∃ hy : A.toAffine.Nonsingular (x^p) (y^p), (e (g z)).val = .some _ _ hy) :
    let M := g.toAddMonoidHom.toZModLinearMap l
    LinearMap.det M = (p : ZMod l) ∧
    LinearMap.trace (ZMod l) _ M = (p : ZMod l) + 1 - Nat.card C.toAffine.Point := by
  subst A
  let T := AddSubgroup.torsionBy (C.baseChange L).toAffine.Point (l:ℤ)
  let u : Tor (C.baseChange L).toAffine.Point l ≃+ T :=
    { toFun := fun x => ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mpr x.property⟩
      invFun := fun x => ⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let E := LinearEquiv.ofBijective ((e.trans u).toAddMonoidHom.toZModLinearMap l)
    (e.trans u).bijective
  let M := g.toAddMonoidHom.toZModLinearMap l
  let F := (ofIsogeny (baseChangeFrobenius L C.toAffine)).torsionLinearMap l
  have hc : E.conj M = F := by
    apply LinearMap.ext
    intro v
    obtain ⟨z,rfl⟩ := E.surjective v
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, E.symm_apply_apply]
    apply Subtype.ext
    rw [torsionLinearMap_apply,pointMap_ofIsogeny_baseChangeFrobenius]
    change (e (g z)).val =
      Affine.Point.map (W' := C.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L) (e z).val
    cases hz : (e z).val with
    | zero =>
      have ez : e z = 0 := Subtype.ext hz
      have zz : z = 0 := e.injective (ez.trans (map_zero e).symm)
      rw [zz,map_zero,map_zero]
      rfl
    | some x y hx =>
      obtain ⟨hy,he⟩ := h z x y hx hz
      rw [he,Affine.Point.map_some,Affine.Point.some.injEq]
      simp only [FiniteField.frobeniusAlgHom_apply,ZMod.card,and_self]
  have hf := frob_det_trace C hl
  change LinearMap.det F = _ ∧ LinearMap.trace (ZMod l) _ F = _ at hf
  rw [← hc,LinearMap.trace_conj'] at hf
  exact ⟨(LinearMap.det_conj M E).symm.trans hf.1,hf.2⟩

set_option maxHeartbeats 1600000 in
lemma arith_Frob {r : ℕ} (P : Fin r → E.Point) {l : Nat.Primes} [Fact l.val.Prime]
    (D : Artin.Division (W := W) P l) {p : ℕ} [hp : Fact p.Prime]
    (hd : (red p).Δ ≠ 0) (hl : ¬ p ∣ l.val) :
    ∃ σ : GQ, let M := (D.g σ).toAddMonoidHom.toZModLinearMap l.val
              LinearMap.det M = (p : ZMod l.val) ∧
              LinearMap.trace (ZMod l.val) _ M = (p : ZMod l.val) + 1 - Nat.card (Pt p) := by
  let : (Artin.Rational W).IsElliptic := SecondUnion.elliptic
  let : Algebra (ZMod p) (k p) := ZMod.algebra (k p) p
  let C := W.map (Int.castRingHom (ZMod p))
  have : C.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  obtain ⟨R⟩ := red_exists (W := W) (p := p) hd
  let ι : qbar →+* K p := Prime.PIT.Cyclic.emb ⟨p,hp.out⟩
  obtain ⟨s,hs⟩ := exists_geoFrob p
  let σ := resQ ι s⁻¹
  obtain ⟨e,he⟩ := specialized_basis (W := W) P D R ι hd hl
  have hk : (l.val : k p) ≠ 0 :=
    fun h => hl ((CharP.cast_eq_zero_iff (k p) p l.val).mp h)
  have hA : W.baseChange (k p) = C.baseChange (k p) := by
    unfold C WeierstrassCurve.baseChange
    rw [WeierstrassCurve.map_map]
    exact congrArg W.map (Subsingleton.elim _ _)
  refine ⟨σ,frob_transport C hk _ hA (D.g σ) e ?_⟩
  intro z x y hx hz
  have eq : (e (D.g σ z)).val = residueAct W s⁻¹ (e z).val := by
    rw [he,he,← D.onTorsion]
    exact equivariant R ι s⁻¹ (D.t z)
  rw [eq,hz]
  rw [← hs.inv_res x,← hs.inv_res y]
  exact ⟨_,rfl⟩

lemma point_count {p : ℕ} [Fact p.Prime] (hd : (red p).Δ ≠ 0) :
    Nat.card (Pt p) =
      (Finset.univ.filter (fun a : ZMod p × ZMod p =>
        a.2^2 + a.2 = a.1^3 + (-1387)*a.1 + 68046)).card + 1 := by
  let C := W.map (Int.castRingHom (ZMod p))
  have : C.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  change Nat.card C.toAffine.Point = _
  rw [← C.pointCount_eq_card_point,C.pointCount_def]
  simp only [C,W,WeierstrassCurve.map,WeierstrassCurve.toAffine,Affine.equation_iff,
    map_zero,map_one,map_neg,map_ofNat,zero_mul,add_zero,one_mul,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

set_option maxHeartbeats 1200000 in
lemma arith_5 {r : ℕ} (P : Fin r → E.Point) {l : Nat.Primes} [Fact l.val.Prime]
    (D : Artin.Division (W := W) P l) (hl : 11 < l.val) :
    ∃ σ : GQ, let M := (D.g σ).toAddMonoidHom.toZModLinearMap l.val
              LinearMap.det M = 5 ∧ LinearMap.trace (ZMod l.val) _ M = -4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : (red 5).Δ ≠ 0 := by
    norm_num [red,WeierstrassCurve.toAffine,WeierstrassCurve.map_Δ, W, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  have hc : Nat.card (Pt 5) = 10 := by
    rw [point_count hd]
    decide +kernel
  have hn : ¬ 5 ∣ l.val := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) l.property).mp he
    omega
  obtain ⟨σ,hs,ht⟩ := arith_Frob P D hd hn
  refine ⟨σ, by simpa using hs,?_⟩
  rw [ht,hc]
  push_cast
  ring

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1200000 in
lemma arith_31 {r : ℕ} (P : Fin r → E.Point) {l : Nat.Primes} [Fact l.val.Prime]
    (D : Artin.Division (W := W) P l) (hl : 31 < l.val) :
    ∃ σ : GQ, let M := (D.g σ).toAddMonoidHom.toZModLinearMap l.val
              LinearMap.det M = 31 ∧ LinearMap.trace (ZMod l.val) _ M = -10 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hd : (red 31).Δ ≠ 0 := by
    norm_num [red,WeierstrassCurve.toAffine,WeierstrassCurve.map_Δ, W, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    decide
  have hc : Nat.card (Pt 31) = 42 := by
    rw [point_count hd]
    decide +kernel
  have hn : ¬ 31 ∣ l.val := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 31) l.property).mp he
    omega
  obtain ⟨σ,hs,ht⟩ := arith_Frob P D hd hn
  refine ⟨σ, by simpa using hs,?_⟩
  rw [ht,hc]
  push_cast
  ring


end SecondUnion.Geometry
end
