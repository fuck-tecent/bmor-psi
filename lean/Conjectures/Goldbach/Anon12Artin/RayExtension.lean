import Conjectures.Goldbach.Anon12Artin.ResidueMap
import Conjectures.Goldbach.Anon12Artin.RadicalJoin

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open Filter NumberField Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {A : Type} [CommGroup A] [Finite A] {m : ℕ}

local instance : CFT.Full := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory

lemma by_frobenius {f g : GK K →* A} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (he : ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (σ : GK K),
      IsGeoFrobK K ι σ⁻¹ → f σ = g σ) : f = g := by
  apply MonoidHom.ext
  intro σ
  rw [← CommGroup.forall_apply_eq_apply_iff A (M := ↥qbar)]
  intro χ
  let left : CFT.GalChar K := ⟨(Units.coeHom ↥qbar).comp (χ.comp f),
    hf {a | (χ a : qbar) = 1}⟩
  let right : CFT.GalChar K := ⟨(Units.coeHom ↥qbar).comp (χ.comp g),
    hg {a | (χ a : qbar) = 1}⟩
  have hm : CFT.Match left right.hecke := by
    filter_upwards [he,right.match_hecke] with p hp hr ι τ ht x hx
    rw [← hr ι τ ht x hx]
    change (χ (f τ) : qbar) = (χ (g τ) : qbar)
    rw [hp ι τ ht]
  exact Units.ext (congrArg (fun η : CFT.GalChar K => η σ) (hm.unique_left right.match_hecke))

namespace Data

variable [IsPrincipalIdealRing (𝓞 K)] (D : Data K A m)

lemma range_element (z : 𝓞 K) (hu : IsUnit (D.red z)) : D.send hu.unit ∈ D.artin.range := by
  have : Nontrivial (𝓞 K ⧸ D.modulus) := Ideal.Quotient.nontrivial_iff.mpr D.proper
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hu.ne_zero (map_zero D.red)).elim
  | h₂ z hz =>
    obtain ⟨u,rfl⟩ := hz
    have h1 : hu.unit = Units.map D.red.toMonoidHom u := Units.ext rfl
    rw [h1,D.trivial]
    exact D.artin.range.one_mem
  | h₃ z r _ hr ih =>
    have hm := hu
    rw [map_mul] at hm
    have hr' := isUnit_of_mul_isUnit_left hm
    have hz := isUnit_of_mul_isUnit_right hm
    have he : hu.unit = hr'.unit * hz.unit := Units.ext (map_mul D.red _ _)
    rw [he,map_mul]
    refine D.artin.range.mul_mem ?_ (ih hz)
    let v : FinPlace K := ⟨Ideal.span {r},Ideal.isPrime_span_singleton_of_prime hr,
      by simpa using hr.ne_zero⟩
    obtain ⟨ι,hι⟩ := exists_finPlace K v
    exact ⟨arithFrobAt K ι,D.at_frob (by rw [hι]) hr' (arithFrobAt_spec K ι)⟩

lemma surj : Function.Surjective D.artin := by
  intro a
  obtain ⟨u,rfl⟩ := D.onto a
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ D.modulus)
  have hu : IsUnit (D.red z) := ⟨u,hz.symm⟩
  have h := D.range_element z hu
  rw [show hu.unit = u from Units.ext hz] at h
  exact h

lemma exists_field : ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = D.artin.ker :=
  exists_GKrel_eq _ D.open_ker

variable (hle : K ≤ L) (hker : GKrel K L = D.artin.ker)

include hle hker

lemma degree : finrank ℚ L = Nat.card A * finrank ℚ K := by
  rw [← index_GK,← index_GK,← Subgroup.relIndex_mul_index (GK_antitone hle)]
  change (GKrel K L).index * _ = _
  rw [hker,Subgroup.index_ker,MonoidHom.range_eq_top.mpr D.surj,Subgroup.card_top]

omit hle [NumberField L] in
lemma abelian (hdegree : finrank ℚ K = 2) : quadraticAbelian L := by
  refine ⟨GK K,(index_GK K).trans hdegree,fun σ hs τ ht x hx => ?_⟩
  let first : GK K := ⟨σ,hs⟩
  let second : GK K := ⟨τ,ht⟩
  have hc : (second * first)⁻¹ * (first * second) ∈ GKrel K L := by
    rw [hker,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm (D.artin first),inv_mul_cancel]
  have he := (mem_GK L).mp (mem_GKrel.mp hc) x hx
  change ((τ * σ)⁻¹ * (σ * τ)) x = x at he
  apply_fun (τ * σ) at he
  simpa [AlgEquiv.mul_apply] using he

omit hle in
lemma unramified_over {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ m) (hk : ¬ (p : ℤ) ∣ discr K) :
    ¬ (p : ℤ) ∣ discr L := by
  rw [not_dvd_discr_iff] at hk ⊢
  intro ι g hg
  have he : resK K ι ⟨g,hk ι hg⟩ ∈ GKrel K L := by
    rw [hker]
    exact D.at_inertia hp _ hg
  exact he

lemma split {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ m) :
    SplitsCompletely L p ↔ SplitsCompletely K p ∧
    ∀ (ι : qbar →+* Qpbar p) (z : 𝓞 K), Ideal.span {z} = (finPlace K ι).asIdeal →
      ∀ h : IsUnit (D.red z), D.send h.unit = 1 := by
  constructor
  · intro hs
    refine ⟨hs.of_hom (inc hle),fun ι z hz hu => ?_⟩
    rw [← D.at_frob hz hu (arithFrobAt_spec K ι),← MonoidHom.mem_ker,← hker]
    obtain ⟨g,hg⟩ := arithFrobAt_mem_decompAt K ι
    rw [← hg]
    exact hs.resQ_mem ι g
  · rintro ⟨hs,ht⟩
    rw [splitsCompletely_iff_localField]
    intro ι
    have he := Ideal.span_singleton_generator (finPlace K ι).asIdeal
    have hu := D.valid he (by rwa [resPrime_finPlace])
    have hi : inertiaAt K ι ≤ GKrel K L := by
      rintro _ ⟨g,hg,rfl⟩
      rw [hker]
      exact D.at_inertia hp g hg
    have hf : (arithFrobAt K ι)⁻¹ ∈ GKrel K L := by
      apply inv_mem
      rw [hker,MonoidHom.mem_ker,D.at_frob he hu (arithFrobAt_spec K ι)]
      exact ht ι _ he hu
    have hd := (arithFrobAt_spec K ι).decompAt_le isClosed_GKrel hi hf
    rw [Local.localField_eq_bot,eq_top_iff]
    exact fun g _ => hd ⟨⟨g,by rw [hs.localGal_eq_top]; trivial⟩,rfl⟩

end Data

end Conjectures.Goldbach.Anon12Artin_aux.Ray
