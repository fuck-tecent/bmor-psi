import Conjectures.Goldbach.Anon12Artin.RayExtension

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open Filter NumberField Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {A : Type} [CommGroup A] [Finite A] {m : ℕ}

omit [NumberField K] in
lemma change_generator {v : FinPlace K} {z : 𝓞 K} (hz : Ideal.span {z} = v.asIdeal)
    (e : K ≃+* K) : Ideal.span {(RingOfIntegers.mapRingEquiv e).symm z} =
      (v.comap e.toRingHom).asIdeal := by
  ext x
  rw [Ideal.mem_span_singleton,FinPlace.mem_comap_asIdeal,← hz,Ideal.mem_span_singleton]
  exact (map_dvd_iff (RingOfIntegers.mapRingEquiv e)).symm.trans (by rw [RingEquiv.apply_symm_apply]; rfl)

set_option maxHeartbeats 1200000 in
lemma frobenius_pull {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) {σ : GQ} {e : K ≃+* K}
    (hi : GalLift σ e.toRingHom) {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    IsGeoFrobK K (ι.comp σ.toRingHom) (hi.pull g)⁻¹ := by
  obtain ⟨s,hs,he⟩ := (isGeoFrobK_iff ..).mp hg
  have hc : resCard K ι = resCard K (ι.comp σ.toRingHom) := by
    rw [resCard_eq_absNorm,resCard_eq_absNorm,FinPlace.absNorm_relF (hi.comap_finPlace ι),
      FinPlace.relF_equiv,pow_one]
  rw [← map_inv,← he,hi.pull_resK,isGeoFrobK_iff]
  rw [hc] at hs
  exact ⟨Subgroup.inclusion (hi.localGal_le ι) s,hs,rfl⟩

namespace Data

variable [IsPrincipalIdealRing (𝓞 K)] (D : Data K A m)

def Stable := ∀ e : (𝓞 K) ≃+* (𝓞 K), ∃ T : A →* A, ∀ (z : 𝓞 K)
    (hu : IsUnit (D.red z)) (hv : IsUnit (D.red (e z))), D.send hv.unit = T (D.send hu.unit)

def RecordsNorm (q : ℕ) (N : A →* (ZMod q)ˣ) := ∀ (z : 𝓞 K) (hu : IsUnit (D.red z)),
    (N (D.send hu.unit)).val = (Ideal.span {z}).absNorm

lemma artin_normal (h : D.Stable) {σ : GQ} {e : K ≃+* K} (hi : GalLift σ e.toRingHom)
    (g : GK K) (hg : g ∈ D.artin.ker) : hi.pull g ∈ D.artin.ker := by
  obtain ⟨T,hT⟩ := h (RingOfIntegers.mapRingEquiv e).symm
  have hc := CFT.Char.locallyConstant_aux _ D.open_ker
  have he : D.artin.comp hi.pull.toMonoidHom = T.comp D.artin := by
    refine by_frobenius ?_ ?_ ?_
    · exact hc.comp_continuous (f := hi.pull) hi.pull.continuous
    · exact hc.comp T
    filter_upwards [eventually_away D.pos] with p hp ι τ hτ
    have hz := Ideal.span_singleton_generator (finPlace K ι).asIdeal
    have hz' := change_generator hz e
    rw [hi.comap_finPlace] at hz'
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      D.at_frob hz (D.valid hz (by rwa [resPrime_finPlace])) hτ]
    change D.artin (hi.pull τ) = _
    rw [D.at_frob hz' (D.valid hz' (by rwa [resPrime_finPlace])) (frobenius_pull ι hi hτ)]
    exact hT _ _ _
  have h1 := DFunLike.congr_fun he g
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one] at h1
  exact h1

lemma artin_norm {q : ℕ} [NeZero q] {N : A →* (ZMod q)ˣ} (h : D.RecordsNorm q N) :
    (modCyc q).comp (GK K).subtype = N.comp D.artin := by
  apply by_frobenius ((isLocallyConstant_modCyc q).comp_continuous continuous_subtype_val)
    ((CFT.Char.locallyConstant_aux _ D.open_ker).comp N)
  filter_upwards [eventually_away D.pos,eventually_away (NeZero.ne q)] with p hp hq ι g hg
  have hz := Ideal.span_singleton_generator (finPlace K ι).asIdeal
  have he := hg.modCyc_inv hq
  rw [Subgroup.coe_inv,inv_inv,resCard_eq_absNorm] at he
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply, D.at_frob hz
    (D.valid hz (by rwa [resPrime_finPlace])) hg, Units.ext_iff, h, hz]
  exact he

variable (hle : K ≤ L) (hker : GKrel K L = D.artin.ker)

include hle hker

lemma galois [IsGalois ℚ K] (h : D.Stable) : IsGalois ℚ L := by
  rw [← normal_GK_iff]
  constructor
  intro τ ht σ
  have hi : GalLift σ⁻¹ (restrictK K σ⁻¹).toRingEquiv.toRingHom := inclQbar_restrictK K σ⁻¹
  let g : GK K := ⟨τ,GK_antitone hle ht⟩
  have hg : g ∈ D.artin.ker := by rw [← hker]; exact ht
  have he := D.artin_normal h hi g hg
  rw [← hker,mem_GKrel,GalLift.coe_pull,inv_inv] at he
  exact he

omit [NumberField L] in
lemma roots {q : ℕ} [NeZero q] {N : A →* (ZMod q)ˣ} (h : D.RecordsNorm q N)
    (z : ℂ) (hz : IsPrimitiveRoot z q) : z ∈ L := by
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (↥qbar) q
  have hwL : (w : ℂ) ∈ L := by
    apply (forall_GK_apply_eq_iff L).mp
    intro σ hs
    let g : GK K := ⟨σ,GK_antitone hle hs⟩
    have hg : g ∈ D.artin.ker := by rw [← hker]; exact hs
    have he : modCyc q σ = 1 := by
      change ((modCyc q).comp (GK K).subtype) g = 1
      rw [D.artin_norm h,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hg,map_one]
    rw [modCyc_spec σ hw.pow_eq_one,he]
    change w ^ (1 : ZMod q).val = w
    rw [ZMod.val_one_eq_one_mod,hw.eq_orderOf,pow_mod_orderOf,pow_one]
  obtain ⟨i,_,he⟩ := (hw.map_of_injective qbar.val.injective).eq_pow_of_pow_eq_one hz.pow_eq_one
  rw [← he]
  exact L.pow_mem hwL i

end Data

end Conjectures.Goldbach.Anon12Artin_aux.Ray
