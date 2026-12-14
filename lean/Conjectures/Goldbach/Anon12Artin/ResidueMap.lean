import Conjectures.EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open Filter NumberField OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

noncomputable section

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {A : Type} [CommGroup A] {m : ℕ}

structure Data (K : IntermediateField ℚ ℂ) [NumberField K] (A : Type) [CommGroup A] (m : ℕ) where
  modulus : Ideal (𝓞 K)
  proper : modulus ≠ ⊤
  pos : m ≠ 0
  divides : (m : 𝓞 K) ∈ modulus
  send : (𝓞 K ⧸ modulus)ˣ →* A
  onto : Function.Surjective send
  trivial : ∀ u : (𝓞 K)ˣ, send (Units.map (Ideal.Quotient.mk modulus).toMonoidHom u) = 1

lemma eventually_away {m : ℕ} (hm : m ≠ 0) : ∀ᶠ p : Nat.Primes in cofinite, ¬ p.val ∣ m := by
  apply eventually_cofinite.mpr
  exact ((m.primeFactors.finite_toSet).preimage Subtype.val_injective.injOn).subset
    fun p hp => Nat.mem_primeFactors.mpr ⟨p.prop,not_not.mp hp,hm⟩

namespace Data

variable (D : Data K A m)

abbrev red := Ideal.Quotient.mk D.modulus

lemma valid {v : FinPlace K} {z : 𝓞 K} (hz : Ideal.span {z} = v.asIdeal)
    (hv : ¬ v.resPrime.val ∣ m) : IsUnit (D.red z) := by
  have hc := (v.resPrime.prop.coprime_iff_not_dvd.mpr hv).cast (R := 𝓞 K)
  have hd : z ∣ (v.resPrime.val : 𝓞 K) := Ideal.mem_span_singleton.mp (hz.symm ▸ v.resPrime_mem)
  have ht := (hc.of_isCoprime_of_dvd_left hd).map D.red
  rw [show D.red m = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr D.divides, isCoprime_zero_right] at ht
  exact ht

def character (χ : A →* (↥qbar)ˣ) : MulChar (𝓞 K ⧸ D.modulus) ℂ :=
  MulChar.ofUnitHom ((Units.map qbar.val.toMonoidHom).comp (χ.comp D.send))

lemma character_apply (χ : A →* (↥qbar)ˣ) (u : (𝓞 K ⧸ D.modulus)ˣ) :
    D.character χ u = ((χ (D.send u) : qbar) : ℂ) := MulChar.ofUnitHom_coe _ _

variable [IsPrincipalIdealRing (𝓞 K)]

lemma hecke_exists (χ : A →* (↥qbar)ˣ) : ∃ ψ : CFT.Hecke K,
    ∀ (v : FinPlace K) (z : 𝓞 K), Ideal.span {z} = v.asIdeal →
    ∀ h : IsUnit (D.red z), ψ.euler v = (χ (D.send h.unit) : qbar) := by
  have hn : D.modulus ≠ ⊥ := by
    intro he
    have h := D.divides
    rw [he,Ideal.mem_bot,Nat.cast_eq_zero] at h
    exact D.pos h
  have hu (u : (𝓞 K)ˣ) : D.character χ (D.red u) = 1 := by
    rw [show D.red u = (Units.map D.red.toMonoidHom u).val by rfl, D.character_apply,
      D.trivial, map_one]
    rfl
  obtain ⟨coef,ψ,S,hcoef,_,hs,he⟩ := EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler
    K D.modulus hn (D.character χ) hu
  refine ⟨ψ,fun v z hz h => ?_⟩
  have hz0 : z ≠ 0 := fun e => v.ne_bot (by simpa [e] using hz.symm)
  have hv : coef v.asIdeal = ((χ (D.send h.unit) : qbar) : ℂ) := by
    rw [← hz,hcoef z hz0]
    exact D.character_apply χ h.unit
  have hv' : v ∉ S := by
    intro hm
    have h0 := hs v hm
    rw [hv] at h0
    exact (χ (D.send h.unit)).ne_zero (Subtype.ext h0)
  exact Subtype.ext ((he v hv').trans hv)

def hecke (χ : A →* (↥qbar)ˣ) : CFT.Hecke K := (D.hecke_exists χ).choose

lemma euler (χ : A →* (↥qbar)ˣ) {v : FinPlace K} {z : 𝓞 K} (hz : Ideal.span {z} = v.asIdeal)
    (h : IsUnit (D.red z)) : (D.hecke χ).euler v = (χ (D.send h.unit) : qbar) :=
  (D.hecke_exists χ).choose_spec v z hz h

lemma unramified (χ : A →* (↥qbar)ˣ) {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ m) :
    (D.hecke χ).Unramified v := by
  have he := Ideal.span_singleton_generator v.asIdeal
  rw [← CFT.Hecke.euler_ne_zero, D.euler χ he (D.valid he hv)]
  exact Units.ne_zero _

def heckeHom : (A →* (↥qbar)ˣ) →* CFT.Hecke K where
  toFun := D.hecke
  map_one' := by
    apply CFT.Hecke.ext_euler
    rw [CFT.eventually_finPlace]
    filter_upwards [eventually_away D.pos] with p hp ι
    have he := Ideal.span_singleton_generator (finPlace K ι).asIdeal
    rw [D.euler _ he (D.valid he (by rwa [resPrime_finPlace])), CFT.Hecke.euler_one]
    rfl
  map_mul' χ η := by
    apply CFT.Hecke.ext_euler
    rw [CFT.eventually_finPlace]
    filter_upwards [eventually_away D.pos] with p hp ι
    have he := Ideal.span_singleton_generator (finPlace K ι).asIdeal
    have hn : ¬ (finPlace K ι).resPrime.val ∣ m := by rwa [resPrime_finPlace]
    have hu := D.valid he hn
    rw [(D.unramified χ hn).euler_mul, D.euler _ he hu,D.euler _ he hu,D.euler _ he hu]
    rfl

local instance : CFT.Full := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory

def galHom : (A →* (↥qbar)ˣ) →* CFT.GalChar K :=
  CFT.heckeEquiv.symm.toMonoidHom.comp D.heckeHom

lemma matched (χ : A →* (↥qbar)ˣ) : CFT.Match (D.galHom χ) (D.hecke χ) :=
  (D.hecke χ).match_galois

def pairing : GK K →* ((A →* (↥qbar)ˣ) →* (↥qbar)ˣ) where
  toFun g := (CFT.Char.eval g |>.comp D.galHom).toHomUnits
  map_one' := MonoidHom.ext fun χ => Units.ext (map_one (D.galHom χ))
  map_mul' g h := MonoidHom.ext fun χ => Units.ext (map_mul (D.galHom χ) g h)

variable [Finite A]

def artin : GK K →* A :=
  (CommGroup.monoidHomMonoidHomEquiv A qbar).toMonoidHom.comp D.pairing

lemma eval (χ : A →* (↥qbar)ˣ) (g : GK K) : (χ (D.artin g) : qbar) = D.galHom χ g := by
  change (χ (CommGroup.monoidHomMonoidHomEquiv A qbar (D.pairing g)) : qbar) = _
  rw [CommGroup.apply_monoidHomMonoidHomEquiv]
  rfl

lemma open_ker : IsOpen (D.artin.ker : Set (GK K)) := by
  have : Finite (A →* (↥qbar)ˣ) := by
    apply (Nat.card_pos_iff.mp _).2
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_pos
  have he : (D.artin.ker : Set (GK K)) = ⋂ χ, ((D.galHom χ).ker : Set (GK K)) := by
    ext g
    change D.artin g = 1 ↔ _
    rw [← CommGroup.forall_apply_eq_apply_iff A (M := ↥qbar),Set.mem_iInter]
    exact forall_congr' fun χ => by rw [map_one,Units.ext_iff,D.eval]; rfl
  rw [he]
  exact isOpen_iInter_of_finite (fun χ => (D.galHom χ).isOpen_ker)

variable {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}

lemma at_frob {z : 𝓞 K} (hz : Ideal.span {z} = (finPlace K ι).asIdeal)
    (hu : IsUnit (D.red z)) {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    D.artin g = D.send hu.unit := by
  rw [← CommGroup.forall_apply_eq_apply_iff A (M := ↥qbar)]
  intro χ
  have he := D.euler χ hz hu
  have hn : (D.hecke χ).Unramified (finPlace K ι) := CFT.Hecke.euler_ne_zero.mp
    (he.symm ▸ (χ (D.send hu.unit)).ne_zero)
  rw [Units.ext_iff, D.eval, ← (D.matched χ).euler ι hn hg, he]

lemma at_inertia (hn : ¬ p ∣ m) (g : localGal K ι) (hg : (g : GQp p) ∈ inertia p) :
    D.artin (resK K ι g) = 1 := by
  rw [← CommGroup.forall_apply_eq_apply_iff A (M := ↥qbar)]
  intro χ
  rw [map_one, Units.ext_iff, D.eval]
  exact ((D.matched χ).unramified_iff ι).mp
    (D.unramified χ (by rwa [resPrime_finPlace])) g hg

end Data

end

end Conjectures.Goldbach.Anon12Artin_aux.Ray
