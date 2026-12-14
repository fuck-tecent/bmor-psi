import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Arith/CFT/Twisting.lean -/
section

/- # Auxiliary cyclotomic characters -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Descent

open Filter NumberField Place Local

section

variable (K : IntermediateField ℚ ℂ)
variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)

/- A cyclotomic character. -/
def cycChar : GalChar K where
  toMonoidHom := φ.comp ((modCyc m).comp (GK K).subtype)
  isOpen_ker := ((isLocallyConstant_modCyc m) {x | φ x = 1}).preimage continuous_subtype_val

@[simp] lemma cycChar_apply (g : GK K) : cycChar K φ g = φ (modCyc m g) := rfl

variable [NumberField K] [NeZero m]

lemma exists_cycChar [CycloAux] : ∃ ψ : Hecke K, Match (cycChar K φ) ψ ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ m → ∀ ι : qbar →+* Qpbar p,
      FrobMatch (cycChar K φ) ψ ι) ∧
    ∀ g (h : archConj g ∈ GK K), ψ.parity (.mk (archEmb K g)) = cycChar K φ ⟨_,h⟩ := by
  obtain ⟨ψ,hf,ha⟩ := CycloAux.exists_cyclo K m φ
  have hs (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
      FrobMatch (cycChar K φ) ψ ι := by
    intro g hg x hx
    rw [cycChar_apply]
    exact (hf _ (by rwa [resPrime_finPlace]) x hx _ (by
      simpa [resCard_eq_absNorm] using hg.modCyc_inv hp)).symm
  refine ⟨ψ, ?_, hs, fun g h => ?_⟩
  · have hp : ∀ᶠ p : Nat.Primes in cofinite, m < p.val := by
      apply (Set.finite_Iic m).preimage Subtype.val_injective.injOn |>.subset
      exact fun p (h : ¬ m < p.val) => not_lt.mp h
    filter_upwards [hp] with p hp using hs p.val (fun hd => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) hd))
  · rw [cycChar_apply, ha]
    · simp only [modCyc_archConj]
    · exact (InfinitePlace.isReal_mk_iff ..).mpr ((archConj_mem_GK_iff ..).mp h)

end

private lemma order_test {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (a : (ZMod (q^d - 1))ˣ) (ha : a.val = q) :
    orderOf a = d := by
  have he (m : ℕ) : a ^ m = 1 ↔ q^d - 1 ∣ q^m - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ha, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [orderOf_eq_iff hd]
  refine ⟨(he _).mpr dvd_rfl, fun m hm hm' h => ?_⟩
  have h1 : 1 < q^m := one_lt_pow₀ hq hm'.ne'
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((he _).mp h)
  have h3 : q^m < q^d := pow_lt_pow_right₀ hq hm
  omega

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)

lemma test_frob {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ (m : ℕ) (_ : NeZero m) (φ : (ZMod m)ˣ →* qbar), ¬ p ∣ m ∧ cycChar K φ g = χ g := by
  let q := resCard K ι
  have he : q = p ^ resDeg K ι := resCard_eq_pow ..
  have hp := (Fact.out : p.Prime)
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt (resDeg_pos K ι).ne'
  let m := q^orderOf χ - 1
  have hqd := one_lt_pow₀ hq χ.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ p ∣ m := by
    have ha : p ∣ q := he.symm ▸ dvd_pow_self _ (resDeg_pos K ι).ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha χ.orderOf_pos.ne'))
  have ho : orderOf (modCyc m g) = orderOf χ :=
    order_test hq χ.orderOf_pos _ (by simpa using hg.modCyc_inv hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m g) (z := χ g)
    (by rw [ho, ← Char.pow_apply, pow_orderOf_eq_one, Char.one_apply])
  exact ⟨m, inferInstance, φ, hm, hφ⟩

omit [NumberField K] in
lemma test_arch (g : GQ) (h : archConj g ∈ GK K) :
    ∃ φ : (ZMod 3)ˣ →* qbar, cycChar K φ ⟨_,h⟩ = χ ⟨_,h⟩ := by
  simp only [cycChar_apply, modCyc_archConj]
  apply exists_char_eq
  have he : orderOf (-1 : (ZMod 3)ˣ) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [he, sq, ← map_mul, show (⟨_,h⟩ : GK K) * ⟨_,h⟩ = 1 from Subtype.ext (archConj_mul_self g),
    map_one]

private lemma rich_root (p : ℕ) [Fact p.Prime] :
    ∃ φ : (ZMod p)ˣ →* qbar, ∀ z : qbar, z ^ (p-1) = 1 → ∃ u, φ u = z := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at ha
  have : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  have hr := isPrimitiveRoot_tateRoot (p-1)
  obtain ⟨φ,hφ⟩ := exists_char_eq a (z := tateRoot (p-1)) (by rw [ha,hr.pow_eq_one])
  refine ⟨φ, fun z hz => ?_⟩
  obtain ⟨i,_,hi⟩ := hr.eq_pow_of_pow_eq_one hz
  exact ⟨a ^ i, by rw [map_pow,hφ,hi]⟩

variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)

def test : IntermediateField ℚ ℂ := (χ / cycChar K φ).H

instance : NumberField (test χ φ) := inferInstanceAs (NumberField (χ / cycChar K φ).H)

lemma le_test : K ≤ test χ φ := Char.le_H _

lemma mem_test (g : GK K) : (g : GQ) ∈ GK (test χ φ) ↔ cycChar K φ g = χ g := by
  rw [← mem_GKrel, test, Char.GKrel_H, Char.mem_ker, Char.div_apply,
    div_eq_one_iff_eq ((cycChar K φ).ne_zero _), eq_comm]

lemma base_test :
    χ.baseChange (le_test χ φ) = cycChar _ φ :=
  Char.ext fun g =>
    ((mem_test χ φ (Subgroup.inclusion (GK_antitone (le_test χ φ)) g)).mp g.prop).symm

lemma match_test [NeZero m] [CycloAux] : ∃ η, Match (χ.baseChange (le_test χ φ)) η :=
  base_test χ φ ▸ (exists_cycChar _ φ).imp fun _ h => h.1

lemma fresh [CycloAux] (M : IntermediateField ℚ ℂ) [NumberField M] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      (∃ η, Match (χ.baseChange h) η) ∧
      ∀ g : GK K, ∃ δ ∈ GKrel K M, g * δ ∈ GKrel K L ∧ χ (g * δ) = χ g := by
  have hi := (eventually_inertia_le χ.H).and (eventually_inertia_le M)
  obtain ⟨n,hn⟩ := ((eventually_cofinite.mp hi).image Subtype.val).bddAbove
  obtain ⟨p,hp,hpn,hd⟩ := Nat.exists_prime_gt_modEq_one n χ.orderOf_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ,hφ⟩ := rich_root p
  refine ⟨_, inferInstance, le_test χ φ, match_test χ φ, fun g => ?_⟩
  have hil := of_not_not (fun h => hpn.not_ge (hn ⟨⟨p,hp⟩,h,rfl⟩))
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  obtain ⟨u,hu⟩ := hφ (χ g) (by
    rw [← Char.pow_apply, orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hd.symm), Char.one_apply])
  obtain ⟨s,hs,he⟩ := modCyc_inertia_prime_surjective ι ((modCyc p g)⁻¹ * u)
  have hr := (mem_localGal χ.H ι).mp (hil.1 ι hs)
  let δ : GK K := ⟨_,GK_antitone χ.le_H hr⟩
  have hd' : χ δ = 1 := χ.GKrel_H.le (show δ ∈ GKrel K χ.H from hr)
  have hdg : χ (g * δ) = χ g := by rw [map_mul,hd',mul_one]
  refine ⟨δ,(mem_localGal M ι).mp (hil.2 ι hs),(mem_test χ φ (g * δ)).mpr ?_,hdg⟩
  rw [hdg,cycChar_apply,Subgroup.coe_mul,map_mul,show modCyc p δ = _ from he,
    mul_inv_cancel_left,hu]

end OAI.NumberTheory.Transcendence.Arith.CFT.Descent

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Descent.lean -/
section

/- # Descent to obtain global matching

Let `ψ` be trivial on norms for the field cut by `χ`. Over any base change
where `χ` admits a match (in particular when `χ` becomes cyclotomic),
`ψ` matches a power of `χ`. We unify the exponent across base changes
using auxiliary twists, then descend matching on Frobenius values
using other auxiliary twists. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter NumberField Place Local

variable {K L M : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField M]
  {χ : GalChar K} {ψ : Hecke K}

lemma FrobMatch.pow {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    (h : FrobMatch χ ψ ι) (k : ℕ) : FrobMatch (χ ^ k) (ψ ^ k) ι := by
  intro g hg x hx; simp [h g hg x hx]

namespace Descent

def Over (χ : GalChar K) (ψ : Hecke K) (k : ℕ) (h : K ≤ L) : Prop :=
  Match (χ.baseChange h ^ k) (ψ.baseChange (inc h))

lemma Over.mono {k : ℕ} {h : K ≤ L} (ho : Over χ ψ k h) (h' : L ≤ M) :
    Over χ ψ k (h.trans h') := by
  unfold Over at *
  have hs := ho.baseChange h'
  rw [← Hecke.baseChange_comp] at hs
  convert! hs using 1
  apply Char.ext
  intro g
  simp only [GalChar.baseChange_apply, Char.pow_apply]
  rfl

def All (χ : GalChar K) (ψ : Hecke K) (k : ℕ) : Prop :=
  ∀ {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L),
    (∃ η, Match (χ.baseChange h) η) → Over χ ψ k h

section
variable [Counts]

lemma exists_over (ha : ψ ∈ ann χ) (h : K ≤ L) (hm : ∃ η, Match (χ.baseChange h) η) :
    ∃ k, Over χ ψ k h := by
  obtain ⟨η,he⟩ := hm
  exact exists_match_pow (ann_baseChange ha h) he

lemma Over.consistent {k m : ℕ} {h : K ≤ L} {h' : K ≤ M}
    (ho : Over χ ψ k h) (ho' : Over χ ψ m h')
    (g : GK K) (hl : g ∈ GKrel K L) (hm : g ∈ GKrel K M) :
    χ g ^ k = χ g ^ m := by
  have hg : g ∈ GKrel K (L ⊔ M) := by rw [GKrel_sup]; exact ⟨hl,hm⟩
  have he := Match.eq_left (ho.mono (le_sup_left (b := M))) (ho'.mono le_sup_right) Counts.lo
  have he' := DFunLike.congr_fun he ⟨g,hg⟩
  rw [Char.pow_apply,Char.pow_apply] at he'
  exact he'

variable [CycloAux]

lemma exists_all (ha : ψ ∈ ann χ) : ∃ k, All χ ψ k := by
  obtain ⟨L,hNL,hL,hmatch,hfresh⟩ := fresh χ K
  obtain ⟨k,hk⟩ := exists_over ha hL hmatch
  refine ⟨k, fun {M} _ hM hm => ?_⟩
  obtain ⟨m,hm⟩ := exists_over ha hM hm
  obtain ⟨N,hNN,hN,hmatch',hfresh'⟩ := fresh χ (L ⊔ M)
  simp_rw [GKrel_sup] at hfresh'
  obtain ⟨n,hn⟩ := exists_over ha hN hmatch'
  have he (g : GK K) : χ g ^ k = χ g ^ n := by
    obtain ⟨δ,_,hL,hδ⟩ := hfresh g
    obtain ⟨δ',h,hN,hδ'⟩ := hfresh' (g * δ)
    rw [← hδ, ← hδ']
    exact hk.consistent hn _ (mul_mem hL h.1) hN
  unfold Over at hm ⊢
  convert hm using 1
  apply Char.ext
  intro s
  let g := Subgroup.inclusion (GK_antitone hM) s
  have hg : g ∈ GKrel K M := s.prop
  obtain ⟨δ,h,hN,hδ⟩ := hfresh' g
  rw [Char.pow_apply,Char.pow_apply]
  change χ g ^ k = χ g ^ m
  rw [he,← hδ]
  exact hn.consistent hm _ hN (mul_mem hg h.2)

end

lemma all_one (h : Match χ ψ) : All χ ψ 1 := by
  intro L _ hL _
  simpa [Over] using h.baseChange hL

namespace All

variable [CycloAux] {k : ℕ} (h : All χ ψ k) {m p : ℕ} [NeZero m] [Fact p.Prime]
include h

lemma frob_test (φ : (ZMod m)ˣ →* qbar) (hm : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
    FrobMatch (χ.baseChange (le_test χ φ) ^ k) (ψ.baseChange (inc (le_test χ φ))) ι := by
  obtain ⟨η,he,hf,_⟩ := exists_cycChar (test χ φ) φ
  have ho := h (le_test χ φ) (match_test χ φ)
  unfold Over at ho
  rw [base_test] at ho ⊢
  rw [ho.eq_right (he.pow k)]
  exact (hf _ hm _).pow _

lemma exists_uniformizer {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧
      (χ ^ k) g = ψ.component (fin (finPlace K ι)) x := by
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hg' := (mem_test χ φ g).mpr hφ
  let s : GK (test χ φ) := ⟨_,hg'⟩
  have hs : IsGeoFrobK (test χ φ) ι s⁻¹ :=
    hg.baseChange (le_test χ φ) (inv_mem hg')
  have he := h.frob_test φ hm ι s hs _ (finPlace _ ι).ord_uniformizer
  rw [Char.pow_apply, GalChar.baseChange_apply,
    Hecke.component_baseChange ψ (inc_over (le_test χ φ) ι)] at he
  rw [Char.pow_apply]
  refine ⟨_,?_,he⟩
  rw [FinPlace.ord_normMap, relF_of_frob (le_test χ φ) hg hg']
  simp

lemma matched : Match (χ ^ k) ψ := by
  filter_upwards [eventually_finPlace.mp ψ.eventually_unramified] with p hp ι g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he, (hp ι).component_eq x, (hp ι).component_eq y, hx, hy]

end All

variable [Counts] [CycloAux]

lemma matches_power (ha : ψ ∈ ann χ) : ∃ k : ℕ, Match (χ ^ k) ψ :=
  (exists_all ha).imp fun _ h => h.matched

lemma exists_match (χ : GalChar K) : ∃ ψ, Match χ ψ := by
  have hm (ψ : ann χ) : ∃ ρ : χ.powers, Match ρ.val ψ.val := by
    obtain ⟨k,hk⟩ := matches_power ψ.prop
    exact ⟨⟨_, Char.mem_powers.mpr (χ.ker_le_pow _)⟩,hk⟩
  choose f hf using hm
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext ((hf a).eq_right (he.symm ▸ hf b))
  have := finite_ann χ
  have hs : Function.Surjective f := by
    refine (Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp ?_).some).mp hi
    rw [ann_card, Nat.card_eq_finsetCard, Char.card_powers]
  obtain ⟨ψ,hψ⟩ := hs ⟨χ, Char.mem_powers.mpr le_rfl⟩
  have := hf ψ
  rw [hψ] at this
  exact ⟨_,this⟩

end Descent

open Descent

lemma WeakExistence.assemblyStep [Counts] [CycloAux] : WeakExistence := by
  intro K _ χ ψ h
  obtain ⟨_,he⟩ := matches_power (χ := χ) (mem_ann.mpr ((ψ.baseChange_eq_one _).mpr h))
  exact ⟨_,he⟩

lemma Match.exists_uniformizer [CycloAux] (h : Match χ ψ)
    {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p} {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ x, (finPlace K ι).ord x = 1 ∧ χ g = ψ.component (fin (finPlace K ι)) x := by
  simpa only [pow_one] using All.exists_uniformizer (all_one h) hg

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Reciprocity.lean -/
section

/- # Local compatibility and reciprocity -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Descent Filter NumberField Place Local

namespace Match

variable [CycloAux] {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

include h

private lemma unram (hi : inertiaAt K ι ≤ χ.ker) :
    ψ.Unramified (finPlace K ι) := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  obtain ⟨m,hn,φ,hm,hφ⟩ := test_frob χ hg
  have hdec : decompAt K ι ≤ GKrel K (test χ φ) := by
    refine hg.range_le _ ?_ ?_ (inv_mem ((mem_test χ φ g).mpr hφ))
    · exact Subgroup.isClosed_of_isOpen _ isOpen_GKrel
    · intro i hi'
      rw [mem_GKrel,mem_test]
      have hs : χ (resK K ι i) = 1 := hi ⟨i,hi',rfl⟩
      rw [hs,cycChar_apply]
      change φ (modCyc m (resQ ι i)) = 1
      rw [modCyc_inertia ι hi' hm,map_one]
  have hd := (decompAt_le_GKrel_iff (le_test χ φ) ι).mp hdec
  have hu := (All.frob_test (all_one h) φ hm ι).unramified
  apply Hecke.unramified_iff.mpr
  intro x hx
  have hv := inc_over (le_test χ φ) ι
  have hz := Hecke.unramified_iff.mp hu (mapUnits hv x) (by rw [FinPlace.ord_mapUnits,hx,mul_zero])
  rwa [Hecke.component_baseChange ψ hv,normMap_mapUnits,hd,pow_one] at hz

private lemma frob_of_unram (hu : ψ.Unramified (finPlace K ι)) : FrobMatch χ ψ ι := by
  intro g hg x hx
  obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
  rw [he,hu.component_eq,hu.component_eq x,hx,hy]

private lemma inertia_iff :
    inertiaAt K ι ≤ χ.ker ↔
      (fin (finPlace K ι)).subgroup ≤ (ψ.component (fin (finPlace K ι))).ker := by
  refine ⟨fun hi _ hx => h.unram ι hi _ hx, ?_⟩
  rintro hu _ ⟨i,hi,rfl⟩
  exact (h.frob_of_unram ι (fun _ hx => hu hx)).inertia_trivial hi

private lemma decomp_iff :
    decompAt K ι ≤ χ.ker ↔ ⊤ ≤ (ψ.component (fin (finPlace K ι))).ker := by
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hv := (finPlace K ι).ord_uniformizer
  constructor
  · intro hd x _
    have hu := h.unram ι ((inertiaAt_le_decompAt K ι).trans hd)
    have he : χ g = 1 := hd (by simpa using inv_mem hg.mem_decompAt)
    have : ψ.euler (finPlace K ι) = 1 := by
      rw [hu.euler_eq, ← h.frob_of_unram ι hu _ hg _ hv, he]
    rw [Char.mem_ker, hu.component_eq, this, one_zpow]
  · intro he
    have hf := h.frob_of_unram ι (fun _ _ => he trivial)
    apply hg.range_le _ (Subgroup.isClosed_of_isOpen _ χ.isOpen_ker) (fun i hi => hf.inertia_trivial hi)
    apply inv_mem
    rw [Char.mem_ker,hf g hg _ hv]
    exact he trivial

end Match

private lemma finiteIndex_comap {G H : Type*} [Group G] [Group H] {S : Subgroup H} [S.Normal]
    (h : S.FiniteIndex) (f : G →* H) : (S.comap f).FiniteIndex := by
  constructor
  rw [Subgroup.index_comap]
  exact ne_zero_of_dvd_ne_zero h.index_ne_zero (S.relIndex_dvd_index_of_normal _)

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma mem_range_iff (χ : Char G) (hf : χ.ker.FiniteIndex) (z : qbar) :
    z ∈ Set.range χ ↔ ∀ n : ℕ, (∀ g, χ g ^ n = 1) → z ^ n = 1 := by
  refine ⟨by rintro ⟨g,rfl⟩ n h; exact h g, fun hz => ?_⟩
  let φ := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact fun h => (QuotientGroup.eq_one_iff _).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ χ.ker)
  have hp := IsPrimitiveRoot.orderOf (φ a)
  rw [orderOf_injective φ hi,ha] at hp
  obtain ⟨i,_,hi⟩ := hp.eq_pow_of_pow_eq_one (hz _ (fun g => by
    rw [← map_pow]; exact χ.ker.pow_index_mem g))
  rw [← map_pow] at hi
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (a ^ i)
  rw [← hg] at hi
  exact ⟨g,hi⟩

lemma mem_image_iff [IsTopologicalGroup G] (χ : Char G) (hf : χ.ker.FiniteIndex)
    (S : Subgroup G) (z : qbar) :
    z ∈ χ '' (S : Set G) ↔ ∀ n : ℕ, S ≤ (χ ^ n).ker → z ^ n = 1 := by
  have he : Set.range (χ.restrict S) = χ '' (S : Set G) := Set.range_domRestrict ..
  have : (χ.restrict S).ker.FiniteIndex := finiteIndex_comap hf S.subtype
  rw [← he, mem_range_iff _ this]
  simp only [restrict_apply, SetLike.le_def,mem_ker,pow_apply,Subtype.forall]

end Char

namespace Match

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private lemma finiteIndex_component (ψ : Hecke K) (v : Place K) :
    (ψ.component v).ker.FiniteIndex :=
  finiteIndex_comap ψ.finiteIndex_ker (Idele.single v)

variable [CycloAux] {χ : GalChar K} {ψ : Hecke K}
  (h : Match χ ψ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
include h

lemma image_inertia :
    χ '' (inertiaAt K ι : Set (GK K)) =
    ψ.component (fin (finPlace K ι)) '' ((fin (finPlace K ι)).subgroup : Set _) := by
  ext z
  rw [Char.mem_image_iff _ χ.finiteIndex_ker,
    Char.mem_image_iff _ (finiteIndex_component ψ _)]
  simp_rw [← Hecke.component_pow, (h.pow _).inertia_iff]

lemma toLocalInfo : LocalInfo χ ψ ι where
  frobenius := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g,hg,rfl⟩
      obtain ⟨x,hx,he⟩ := h.exists_uniformizer hg
      exact ⟨x,hx,he.symm⟩
    · rintro _ ⟨x,(hx : (finPlace K ι).ord x = 1),rfl⟩
      obtain ⟨g,hg⟩ := exists_inverse_frob K ι
      obtain ⟨y,hy,he⟩ := h.exists_uniformizer hg
      have hu : x / y ∈ (fin (finPlace K ι)).subgroup := by
        simpa [FinPlace.ord_eq_iff] using
          (show (finPlace K ι).ord (x / y) = 0 by rw [FinPlace.ord_div,hx,hy,sub_self])
      obtain ⟨t,ht,het⟩ := (h.image_inertia ι).ge ⟨_,hu,rfl⟩
      refine ⟨t * g, ?_, ?_⟩
      · change IsGeoFrobK _ _ _
        rw [mul_inv_rev]
        exact (hg.inertiaAt_iff _).mp ((inertiaAt K ι).inv_mem ht)
      · rw [map_mul, he, het, ← map_mul, div_mul_cancel]
  ramification := by
    rw [← h.image_inertia ι,inertiaAt,Subgroup.coe_map,Set.image_image]
    rfl
  decomposition := by
    change Set.range (χ ∘ resK K ι) = _
    rw [← Set.image_univ (f := ψ.component _), Set.range_comp, ← Subgroup.coe_top]
    change χ '' (decompAt K ι : Set (GK K)) = _
    ext z
    rw [Char.mem_image_iff _ χ.finiteIndex_ker, Char.mem_image_iff _ (finiteIndex_component ψ _)]
    simp_rw [← Hecke.component_pow, (h.pow _).decomp_iff]

lemma arch (g : GQ) (hg : archConj g ∈ GK K) :
    ψ.parity (.mk (archEmb K g)) = χ ⟨_, hg⟩ := by
  obtain ⟨φ,hφ⟩ := test_arch χ g hg
  have hg' := (mem_test χ φ _).mpr hφ
  obtain ⟨η,he,_,ha⟩ := exists_cycChar (test χ φ) φ
  have hm := h.baseChange (le_test χ φ)
  rw [base_test] at hm
  have hv : Place.comap (inc (le_test χ φ))
      (Place.inf (.mk (archEmb (test χ φ) g))) = Place.inf (.mk (archEmb K g)) := by
    rw [Place.comap_inf,InfinitePlace.comap_mk]
    rfl
  have hr := InfinitePlace.isReal_mk_iff.mpr ((archConj_mem_GK_iff _ g).mp hg')
  rw [← ψ.parity_baseChange hv hr, hm.eq_right he, ha g hg']
  exact hφ

end Match

lemma Reciprocity.assemblyStep [Counts] [CycloAux] : Reciprocity where
  atField _ := {
    unique_left := fun h h' => h.eq_left h' Counts.lo
    unique_right := fun h h' => h.eq_right h'
    exists_match := exists_match
    fin_loc := fun h _ _ ι => h.toLocalInfo ι
    arch_loc := fun h g hg => h.arch g hg }

end OAI.NumberTheory.Transcendence.Arith.CFT

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Kummer.lean -/
section

/- # Kummer tests

The characters of GK furnished by nth roots, assuming μ_n is already
in K. We give the elementary unramifiedness test (also stated for
individual roots, not assuming that containment). From reciprocity,
nth powers are detected by their images at finite places, since the
associated Kummer character otherwise matches the trivial Hecke character.

Then we prove an enlargement lemma: finite sets of primes S can be
chosen so the S-units mod n embed in the S-local multiplicative groups
mod n. Here S denotes rational primes and we use all places above. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

open Local Place Filter Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p n : ℕ}
  [Fact p.Prime] (ι : qbar →+* Qpbar p)

/- ## Local inertia -/

def localMap (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    (fin (finPlace K ι)).Completion →+* Qpbar p :=
  (localField K ι).val.toRingHom.comp (Local.completionEquiv K ι).toAlgHom.toRingHom

lemma fix_localMap (x : (fin (finPlace K ι)).Completion) {g : GQp p}
    (hg : g ∈ localGal K ι) : g (localMap K ι x) = localMap K ι x :=
  (mem_localField K ι).mp (Local.completionEquiv K ι x).property g hg

lemma norm_localMap (x : (fin (finPlace K ι)).Completion) :
    ‖localMap K ι x‖ = ‖x‖ :=
  norm_completionEquiv K ι x

lemma localMap_algebra (x : K) :
    localMap K ι (algebraMap K _ x) = ι (inclQbar K x) :=
  congrArg Subtype.val (Local.completionEquiv_apply K ι x)

lemma inertia_fix_of_unit (hn : ¬p ∣ n) {g : GQp p} (hg : g ∈ inertia p)
    {x : Qpbar p} (hx : ‖x ^ n‖ = 1) (he : g (x^n) = x^n) : g x = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hx' : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn0).mp
    (by rwa [← norm_pow])
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx']; exact zero_lt_one)
  apply (div_eq_one_iff_eq hx0).mp
  apply eq_of_pow_eq_one hn _ (one_pow n)
  · rw [div_sub_one hx0, norm_div, hx', div_one]
    exact mem_inertia_iff_norm.mp hg x hx'.le
  · rw [div_pow, ← map_pow, he, div_self (pow_ne_zero n hx0)]

lemma inertia_fix (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    {x : qbar} (hx : x^n = inclQbar K t) {g : GQp p} (hg : g ∈ localInertia K ι) :
    resQ ι g x = x := by
  let v := finPlace K ι
  obtain ⟨m,hm⟩ := ht
  obtain ⟨y,hy⟩ := v.ord_surjective m
  let z := (fin v).algebraUnits t / y^n
  have hz : ‖z.val‖ = 1 := by
    rw [← v.ord_eq_zero_iff]
    unfold z
    rw [v.ord_div, v.ord_pow, hy]
    exact sub_eq_zero.mpr hm
  have he : (ι x / localMap K ι y)^n = localMap K ι z := by
    unfold z
    rw [div_pow, ← map_pow, hx, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      coe_algebraUnits, map_div₀, map_pow, localMap_algebra]
  have h : g (ι x / localMap K ι y) = ι x / localMap K ι y := by
    apply inertia_fix_of_unit hn hg.1
    · rw [he, norm_localMap]; exact hz
    · rw [he]
      exact fix_localMap ι _ hg.2
  rw [map_div₀, fix_localMap ι _ hg.2] at h
  apply ι.injective
  rw [resQ_apply]
  exact (div_left_inj' ((map_ne_zero (localMap K ι)).mpr y.ne_zero)).mp h

/- ## Kummer symbol -/

variable [NeZero n]

lemma fixed_pow_one {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {y : A} (hy : y^n = 1) : g y = y := by
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  rw [map_pow, hg]

lemma ratio_eq {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {x y : A} (hy : y ≠ 0) (he : x^n = y^n) :
    g x / x = g y / y := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hy (he.symm.trans (zero_pow (NeZero.ne n)))
  have h : g (x / y) = x / y :=
    fixed_pow_one hζ g hg (by rw [div_pow, he, div_self (pow_ne_zero n hy)])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero g).mpr hy) hy] at h
  rw [div_eq_div_iff hx hy, h, mul_comm]

def root (n : ℕ) [NeZero n] (t : Kˣ) : qbar :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose

lemma root_pow (t : Kˣ) : root n t ^ n = inclQbar K t :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose_spec

variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)

lemma root_ne (t : Kˣ) : root n t ≠ 0 := by
  intro h
  exact ((map_ne_zero (inclQbar K)).mpr t.ne_zero) (by rw [← root_pow (n := n), h, zero_pow (NeZero.ne n)])

def value (n : ℕ) [NeZero n] (t : Kˣ) (g : GK K) : qbar :=
  g.val (root n t) / root n t

include hζ in
lemma value_eq {t : Kˣ} (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    value n t g = g.val x / x :=
  (ratio_eq (hζ.map_of_injective (inclQbar K).injective)
    g.val.toRingEquiv.toRingHom (apply_inclQbar K g ζ)
    (root_ne t) (hx.trans (root_pow t).symm)).symm

def homValue (hζ : IsPrimitiveRoot ζ n) (t : Kˣ) : GK K →* qbar where
  toFun := value n t
  map_one' := div_self (root_ne t)
  map_mul' g h := by
    have : (h.val (root n t))^n = inclQbar K t := by
      rw [← map_pow, root_pow, apply_inclQbar]
    rw [value_eq hζ g this]
    unfold value
    rw [← mul_div_assoc, div_mul_cancel₀ _ ((map_ne_zero h.val).mpr (root_ne t))]
    rfl

def symbol (hζ : IsPrimitiveRoot ζ n) : Kˣ →* GalChar K where
  toFun t :=
    { toMonoidHom := homValue hζ t
      isOpen_ker := by
        apply (homValue hζ t).ker.isOpen_of_mem_nhds (g := 1)
        have h := (continuous_subtype_val.tendsto (1 : GK K)).eventually
          (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (root n t)) _)
        exact mem_of_superset h (fun _ he => (div_eq_one_iff_eq (root_ne t)).mpr he) }
  map_one' := Char.ext fun g => by
    change value n 1 g = 1
    rw [value_eq hζ g (x := 1) (by simp), map_one, div_one]
  map_mul' a b := Char.ext fun g => by
    change value n (a*b) g = value n a g * value n b g
    rw [value_eq hζ g (x := root n a * root n b) (by simp [mul_pow, root_pow]),
      map_mul, mul_div_mul_comm]
    rfl

lemma symbol_apply (t : Kˣ) (g : GK K) :
    symbol hζ t g = g.val (root n t) / root n t := rfl

lemma symbol_apply_of_pow (t : Kˣ) (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    symbol hζ t g = g.val x / x :=
  value_eq hζ g hx

lemma symbol_pow (t : Kˣ) : symbol hζ t ^ n = 1 := by
  apply Char.ext
  intro g
  rw [Char.pow_apply, Char.one_apply, symbol_apply, div_pow, ← map_pow, root_pow,
    apply_inclQbar, div_self ((map_ne_zero _).mpr t.ne_zero)]

lemma symbol_eq_one (t : Kˣ) :
    symbol hζ t = 1 ↔ ∃ y, y^n = t := by
  constructor
  · intro h
    have hx : (root n t : ℂ) ∈ K := by
      rw [← forall_GK_apply_eq_iff]
      intro g hg
      apply (div_eq_one_iff_eq (root_ne t)).mp
      change symbol hζ t ⟨g,hg⟩ = 1
      rw [h, Char.one_apply]
    let y : K := ⟨_,hx⟩
    have hy : y ≠ 0 := by
      intro he
      exact root_ne t (show inclQbar K y = 0 from by rw [he, map_zero])
    refine ⟨Units.mk0 y hy, Units.ext ((inclQbar K).injective ?_)⟩
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact root_pow t
  · rintro ⟨y,rfl⟩
    rw [map_pow, symbol_pow]

lemma symbol_inertia (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    (g : localGal K ι) (hg : g.val ∈ inertia p) :
    symbol hζ t (resK K ι g) = 1 := by
  rw [symbol_apply]
  exact (div_eq_one_iff_eq (root_ne t)).mpr
    (inertia_fix ι hn t ht (root_pow t) ⟨hg,g.property⟩)

lemma symbol_local (t : Kˣ) (g : localGal K ι)
    (ht : ∃ y, y ^ n = (fin (finPlace K ι)).algebraUnits t) :
    symbol hζ t (resK K ι g) = 1 := by
  obtain ⟨y,hy⟩ := ht
  let v := fin (finPlace K ι)
  have hζ' := (hζ.map_of_injective (algebraMap K v.Completion).injective).map_of_injective
    (localMap K ι).injective
  have he : (ι (root n t)) ^ n = (localMap K ι y)^n := by
    rw [← map_pow, root_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hy,
      coe_algebraUnits, localMap_algebra]
  have hne := (map_ne_zero (localMap K ι)).mpr y.ne_zero
  rw [symbol_apply]
  apply ι.injective
  rw [map_div₀, coe_resK, resQ_apply, map_one]
  have h := ratio_eq hζ' g.val.toRingEquiv.toRingHom
    (fix_localMap ι _ g.property) hne he
  calc
    _ = g.val (localMap K ι y) / localMap K ι y := h
    _ = 1 := by rw [fix_localMap ι _ g.property, div_self hne]

variable [Reciprocity]

lemma symbol_unramified (t : Kˣ) (v : FinPlace K)
    (hn : ¬v.resPrime.val ∣ n)
    (ht : (n : ℤ) ∣ v.ord ((fin v).algebraUnits t)) :
    (GalChar.hecke (symbol hζ t)).Unramified v := by
  obtain ⟨ι,hι⟩ := exists_finPlace K v
  rw [← hι, Match.unramified_iff ι (GalChar.match_hecke (symbol hζ t))]
  exact symbol_inertia ι hζ hn t (by rw [hι]; exact ht)

include hζ in
lemma pow_of_local (t : Kˣ)
    (ht : ∀ v : FinPlace K, ∃ y, y ^ n = (fin v).algebraUnits t) : ∃ y, y^n = t := by
  have h : Match (symbol hζ t) 1 := by
    apply Eventually.of_forall
    intro p ι g hg x hx
    obtain ⟨a,_,ha⟩ := (isGeoFrobK_iff K ι).mp hg
    have he : resK K ι a⁻¹ = g := by rw [map_inv, ha, inv_inv]
    rw [← he, symbol_local ι hζ _ _ (ht _)]
    rfl
  exact (symbol_eq_one hζ t).mp (h.unique_left Match.one)

/- ## S-unit detection -/

variable {s : Set Nat.Primes}

omit [Reciprocity] in
lemma unit_pow {a : SUnits K s} :
    (∃ y, y^n = a) ↔ ∃ y, y^n = (a : Kˣ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩
    refine ⟨⟨y, mem_SUnits.mpr (fun v hv => ?_)⟩,Subtype.ext hy⟩
    apply (pow_left_strictMonoOn₀ (NeZero.ne n)).injOn (v.abv.nonneg _) zero_le_one
    have h := mem_SUnits.mp a.property v hv
    rw [← hy] at h
    simpa using h

include hζ in
lemma finite_detect (hs : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧
      ∀ a : SUnits K s,
        (∀ v : FinPlace K, v.resPrime ∈ t → ∃ y, y^n = (fin v).algebraUnits a) →
        ∃ y, y^n = a := by
  have : Finite (places K s) := places_finite hs
  have : Group.FG (SUnits K s) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let U := (powMonoidHom (α := SUnits K s) n).range
  have : U.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (NeZero.ne n)
  let Q := {x : (SUnits K s) ⧸ U // x ≠ 1}
  have h (x : Q) : ∃ v : FinPlace K, ∀ a : SUnits K s, (a : _ ⧸ U) = x.val →
      ¬ ∃ y, y^n = (fin v).algebraUnits a := by
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective U x.val
    have : ¬ ∀ v : FinPlace K, ∃ y, y^n = (fin v).algebraUnits b := by
      intro he
      exact x.property (hb.symm.trans ((QuotientGroup.eq_one_iff _).mpr
        (unit_pow.mpr (pow_of_local hζ b he))))
    obtain ⟨v,hv⟩ := not_forall.mp this
    refine ⟨v, ?_⟩
    rintro a ha ⟨y,hy⟩
    obtain ⟨z,hz⟩ : b / a ∈ U := QuotientGroup.eq_iff_div_mem.mp (hb.trans ha.symm)
    have he : (b : Kˣ) = (z : Kˣ)^n * a := congrArg Subtype.val (div_eq_iff_eq_mul.mp hz.symm)
    exact hv ⟨(fin v).algebraUnits z * y, by rw [he, map_mul, map_pow, mul_pow, hy]⟩
  choose v hv using h
  refine ⟨_, Set.finite_range (fun x => (v x).resPrime), fun a ha => ?_⟩
  by_contra he
  let x : Q := ⟨a, (QuotientGroup.eq_one_iff _).not.mpr he⟩
  exact hv x a rfl (ha _ ⟨x,rfl⟩)

open Idele

/- Injectivity of S-localization on classes modulo nth powers. -/
def Detects (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ)
    (s : Set Nat.Primes) : Prop :=
  ∀ a : SUnits K s, (∃ y, y^n = block (places K s) (diag a)) → ∃ y, y^n = a

include hζ in
theorem exists_detects (hs : s.Finite) (hc : Clears K s) :
    ∃ t, t.Finite ∧ s ⊆ t ∧ Detects K n t := by
  obtain ⟨u,hu,h⟩ := finite_detect hζ hs
  let t := s ∪ u
  have ht : (places K t).Finite := places_finite (hs.union hu)
  refine ⟨t, hs.union hu, Set.subset_union_left, ?_⟩
  rintro a ⟨x,hx⟩
  -- Use a packed nth root. Modulo old level it is diagonal.
  let z := packs (places K t) ht x
  obtain ⟨y,hy,b,hb⟩ := hc.factor z
  have ha := (diag_mem_restricted t _).mpr a.property
  have htail : diag a / z^n ∈ tail (places K t) := by
    unfold z
    rw [← map_pow, hx]
    exact div_packs_block_mem_tail ht ha
  have hd : a.val / b^n ∈ SUnits K s := by
    rw [← diag_mem_restricted, map_div, map_pow]
    have he : diag a / z^n ∈ restricted K s := tail_le_level _ _ htail
    have := (restricted K s).mul_mem he ((restricted K s).pow_mem hy n)
    rw [hb, mul_pow, mul_comm, ← mul_div_assoc] at this
    simpa using this
  obtain ⟨c,hc'⟩ : ∃ c, c^n = (⟨_,hd⟩ : SUnits K s) := by
    apply h
    intro v hv
    let w : places K t := ⟨fin v,(fin_mem_places v).mpr (.inr hv)⟩
    have hw : (x w)^n = (fin v).algebraUnits a := congrFun hx w
    refine ⟨x w / (fin v).algebraUnits b, ?_⟩
    change _ = (fin v).algebraUnits (a / b^n)
    rw [div_pow, hw, map_div, map_pow]
  refine unit_pow.mpr ⟨c * b, ?_⟩
  rw [mul_pow]
  exact (div_eq_iff_eq_mul.mp (congrArg Subtype.val hc').symm).symm

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Herbrand.lean -/
section

/- # An elementary Herbrand quotient calculation

For abelian groups with a finite cyclic action we study the index of the
norm image in the invariants. For the applications here, H¹ vanishes,
and we show directly the invariance of this index when enlarging by
finite index. We also calculate the index on permutation modules. -/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Function Subgroup

variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G]

/- Action on a multiplicative abelian group. -/
abbrev MAction (G A : Type*) [Group G] [CommGroup A] :=
  G →* Monoid.End A

namespace MAction

variable (ρ : MAction G A)

/- The invariant subgroup. -/
def fixed : Subgroup A where
  carrier := {x | ∀ g, ρ g x = x}
  one_mem' _ := map_one _
  mul_mem' hx hy g := by rw [map_mul, hx, hy]
  inv_mem' hx g := by rw [map_inv, hx]

lemma mem_fixed (x : A) : x ∈ ρ.fixed ↔ ∀ g, ρ g x = x := Iff.rfl

/- Difference operator. -/
def D (g : G) : A →* A :=
  MonoidHom.id A / (show A →* A from ρ g)

lemma D_apply (g : G) (x : A) : ρ.D g x = x / ρ g x := rfl

variable [Fintype G]

/- Norm endomorphism. -/
def N : A →* A where
  toFun x := ∏ g, ρ g x
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib]

lemma N_apply (x : A) : ρ.N x = ∏ g, ρ g x := rfl

/- Index of norms in invariants (zero for infinite index). -/
def h0 : ℕ := ρ.N.range.relIndex ρ.fixed

/- Vanishing of H¹ (generator g). -/
def H90 (g : G) : Prop := ρ.N.ker ≤ (ρ.D g).range

lemma range_N : ρ.N.range ≤ ρ.fixed := by
  rintro _ ⟨x, rfl⟩ g
  rw [N_apply, map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h ↦ by simp)

lemma range_D (g : G) : (ρ.D g).range ≤ ρ.N.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, D_apply, map_div, div_eq_one, N_apply, N_apply]
  exact (Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun h ↦ by simp)).symm

lemma ker_N_eq {g : G} (h90 : ρ.H90 g) : ρ.N.ker = (ρ.D g).range :=
  le_antisymm h90 (range_D ρ g)
lemma ker_D {g : G} (hg : ∀ a, a ∈ zpowers g) : (ρ.D g).ker = ρ.fixed := by
  ext x
  rw [mem_fixed, MonoidHom.mem_ker, D_apply, div_eq_one]
  refine ⟨fun e a ↦ ?_, fun h ↦ (h g).symm⟩
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change ρ (g ^ n) x = x
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, ← e] using ih

lemma h0_eq (i : B →* A) (hi : Injective i) (hf : i.range = ρ.fixed)
    (f : A →* B) (he : ∀ x, ρ.N x = i (f x)) :
    ρ.h0 = f.range.index := by
  rw [h0, ← hf, ← index_comap]
  congr 1
  ext x
  simp [he, hi.eq_iff]

private lemma cat (i : A →* B) (hi : Injective i)
    (D : A →* A) (E : B →* B) (h : ∀ x, E (i x) = i (D x)) :
    (D.ker.map i).relIndex E.ker * (D.range.map i).relIndex E.range = i.range.index := by
  have h₁ : D.ker.map i = i.range ⊓ E.ker := by
    ext x
    simp only [mem_map, mem_inf, MonoidHom.mem_range, MonoidHom.mem_ker]
    rw [← exists_and_right]
    exact exists_congr (fun a ↦ by
      by_cases e : i a = x
      · simp [← e, h, map_eq_one_iff i hi]
      · simp [e])
  have h₂ : D.range.map i = i.range.map E := by
    ext
    simp [h]
  rw [h₁, inf_relIndex_right, h₂, ← index_comap, comap_map_eq,
    ← relIndex_sup_left]
  exact relIndex_mul_index le_sup_left

variable (σ : MAction G B)

/- Finite-index invariance of the Herbrand quotient in the H¹-acyclic case. -/
lemma transfer {g : G} (hg : ∀ a, a ∈ zpowers g)
    (ha : ρ.H90 g) (hb : σ.H90 g)
    (i : A →* B) (hi : Injective i) (hf : i.range.index ≠ 0)
    (he : ∀ a x, σ a (i x) = i (ρ a x)) :
    ρ.h0 = σ.h0 := by
  have e (x) : σ.N (i x) = i (ρ.N x) := by simp [N_apply, he]
  have h₁ := cat i hi (ρ.D g) (σ.D g) (by simp [D_apply, he])
  rw [ker_D ρ hg, ker_D σ hg, mul_comm] at h₁
  have h₂ := cat i hi _ _ e
  rw [ker_N_eq ρ ha, ker_N_eq σ hb] at h₂
  rw [← h₁, mul_ne_zero_iff] at hf
  have k := mul_left_cancel₀ hf.1 (h₁.trans h₂.symm)
  have hf' : ρ.fixed.map i ≤ σ.fixed := by
    rintro _ ⟨x,hx,rfl⟩ a
    rw [he, hx]
  have hn : ρ.N.range.map i ≤ σ.N.range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_, e x⟩
  apply mul_right_cancel₀ hf.2
  rw [h0, h0, ← relIndex_map_map_of_injective _ _ hi,
    relIndex_mul_relIndex _ _ _ (map_mono ρ.range_N) hf', k, mul_comm,
    relIndex_mul_relIndex _ _ _ hn σ.range_N]

/- Product action. -/
def prod : MAction G (A × B) where
  toFun g := MonoidHom.prodMap (ρ g) (σ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' _ _ := by rw [map_mul, map_mul]; rfl

lemma N_prod (x : A × B) :
    (prod ρ σ).N x = (ρ.N x.1, σ.N x.2) := by
  rw [N_apply]
  apply Prod.ext
  · exact map_prod (MonoidHom.fst A B) _ _
  · exact map_prod (MonoidHom.snd A B) _ _

lemma H90_prod {g : G} (h : ρ.H90 g) (k : σ.H90 g) :
    (prod ρ σ).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_prod, Prod.ext_iff] at hx
  obtain ⟨a,ha⟩ := h hx.1
  obtain ⟨b,hb⟩ := k hx.2
  exact ⟨(a,b),Prod.ext ha hb⟩

lemma h0_prod : (prod ρ σ).h0 = ρ.h0 * σ.h0 := by
  let i := ρ.fixed.subtype.prodMap σ.fixed.subtype
  have hf : (prod ρ σ).fixed = i.range := by
    ext ⟨a,b⟩
    simp [prod, mem_fixed, i, mem_prod]
    rw [← forall_and]
    exact forall_congr' (fun _ ↦ Prod.ext_iff)
  rw [h0, hf, ← index_comap, h0, h0, relIndex, relIndex, ← index_prod]
  congr 1
  ext ⟨a,b⟩
  simp [i, N_prod]
  rfl

lemma index_pow_Z (n : ℕ) :
    (powMonoidHom (α := Multiplicative ℤ) n).range.index = n := by
  have e : (powMonoidHom (α := Multiplicative ℤ) n).range =
      (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change (∃ y : ℤ, n • y = x.toAdd) ↔ (∃ y : ℤ, y • (n : ℤ) = x.toAdd)
    simp [mul_comm]
  rw [e, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]

/- The trivial ℤ module. -/
def Z (G : Type*) [Group G] : MAction G (Multiplicative ℤ) :=
  1

lemma N_Z (x) : (Z G).N x = x ^ Fintype.card G := by
  rw [N_apply]
  change ∏ _g : G, x = _
  simp

lemma H90_Z (g : G) : (Z G).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, N_Z] at hx
  have : x = 1 := pow_left_injective (Fintype.card_pos (α := G)).ne'
    (hx.trans (one_pow _).symm)
  rw [this]
  exact one_mem _

lemma h0_Z : (Z G).h0 = Fintype.card G := by
  have hf : (Z G).fixed = ⊤ := top_unique (fun _ _ _ ↦ rfl)
  have e : (Z G).N = powMonoidHom (Fintype.card G) := MonoidHom.ext N_Z
  rw [h0, hf, relIndex_top_right, e, index_pow_Z]

/- ### Permutation modules -/

open scoped Classical

/- Action by permuting factors. -/
def perm (G I A : Type*) [Group G] [MulAction G I] [CommGroup A] :
    MAction G (I → A) where
  toFun g :=
    { toFun := fun x i ↦ x (g⁻¹ • i)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext; simp; rfl
  map_mul' := by intros; ext; simp [mul_smul]; rfl

variable {I J : Type*} [MulAction G I]

omit [Fintype G] in
lemma perm_apply (g : G) (x : I → A) (i : I) :
    perm G I A g x i = x (g⁻¹ • i) := rfl

lemma div_mem_D {g : G} (hg : ∀ a, a ∈ zpowers g) (x : A) (a : G) :
    x / ρ a x ∈ (ρ.D g).range := by
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
  change x / ρ (g ^ n) x ∈ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ← div_mul_div_cancel x (ρ (g ^ n) x)]
    exact mul_mem ih ⟨_,rfl⟩

private lemma sparse [Fintype I] {g : G} (hg : ∀ a, a ∈ zpowers g)
    (rep : I → Prop) (hr : ∀ i, ∃ a : G, rep (a • i)) (x : I → A) :
    ∃ y : I → A, (∀ i, ¬ rep i → y i = 1) ∧ x / y ∈ ((perm G I A).D g).range := by
  choose a ha using hr
  refine ⟨∏ i, perm G I A (a i) (Pi.mulSingle i (x i)), ?_, ?_⟩
  · intro j hj
    rw [Finset.prod_apply]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [perm_apply, Pi.mulSingle_eq_of_ne]
    intro e
    exact hj (by rw [inv_smul_eq_iff.mp e]; exact ha i)
  · have e : x = ∏ i : I, (Pi.mulSingle i (x i) : I → A) := by
      ext j
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    nth_rw 1 [e]
    rw [← Finset.prod_div_distrib]
    exact prod_mem (fun i _ ↦ div_mem_D _ hg _ _)

/- For a permutation module on I, h0 is a product over orbits J. -/
lemma herbrand_perm (A : Type*) [CommGroup A] [Fintype I] [Fintype J]
    {g : G} (hg : ∀ a, a ∈ zpowers g)
    (b : I → J) (r : J → I) (hb : ∀ a : G, ∀ i, b (a • i) = b i)
    (hr : ∀ j, b (r j) = j)
    (ho : ∀ i, ∃ a : G, a • i = r (b i))
    (d : J → ℕ) (hd : ∀ j, d j = Nat.card (MulAction.stabilizer G (r j)))
    (hi : ∀ j, Injective (fun x : A ↦ x ^ d j)) :
    (perm G I A).H90 g ∧
    (perm G I A).h0 = ∏ j, (powMonoidHom (α := A) (d j)).range.index := by
  let t := perm G I A
  let f : (J → A) →* (I → A) := ⟨⟨fun x i ↦ x (b i), rfl⟩, fun _ _ ↦ rfl⟩
  have hfix {y} (hy : y ∈ t.fixed) (i) : y (r (b i)) = y i := by
    obtain ⟨a,ha⟩ := ho i
    simpa [t, perm_apply, ha] using congrFun (hy a⁻¹) i
  have hf : t.fixed = f.range := by
    apply le_antisymm
    · exact fun y hy ↦ ⟨fun j ↦ y (r j), funext (hfix hy)⟩
    · rintro _ ⟨x,rfl⟩ a
      ext i
      exact congrArg x (hb a⁻¹ i)
  have comp (y : I → A) (hy : ∀ i, r (b i) ≠ i → y i = 1) (j) :
      t.N y (r j) = y (r j) ^ d j := by
    let S := MulAction.stabilizer G (r j)
    rw [N_apply, Finset.prod_apply, hd]
    simp only [t, perm_apply]
    have e (a : G) : y (a⁻¹ • r j) = if a ∈ S then y (r j) else 1 := by
      split_ifs with h
      · rw [show a⁻¹ • r j = _ from S.inv_mem h]
      · apply hy
        rw [hb, hr]
        intro e
        exact h (inv_smul_eq_iff.mp e.symm).symm
    simp_rw [e]
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    exact (Fintype.card_subtype _).symm.trans (Nat.card_eq_fintype_card (α := S)).symm
  have rep (x : I → A) : ∃ y, x / y ∈ (t.D g).range ∧
      (∀ i, r (b i) ≠ i → y i = 1) ∧ ∀ j, t.N x (r j) = y (r j) ^ d j := by
    obtain ⟨y,hy,h⟩ := sparse hg (fun i ↦ r (b i) = i) (by
      intro i; obtain ⟨a,ha⟩ := ho i; exact ⟨a, by rw [hb, ha]⟩) x
    have e := range_D t g h
    rw [MonoidHom.mem_ker, map_div, div_eq_one] at e
    exact ⟨y,h,hy, e.symm ▸ comp y hy⟩
  constructor
  · intro x (hx : t.N x = 1)
    obtain ⟨y,h,hy,k⟩ := rep x
    have : y = 1 := by
      ext i
      by_cases e : r (b i) = i
      · specialize k (b i)
        rw [hx, e] at k
        exact hi (b i) (k.symm.trans (one_pow _).symm)
      exact hy i e
    rwa [this, div_one] at h
  · rw [h0, hf, ← index_comap, ← index_pi]
    congr 1
    ext x
    rw [mem_comap, mem_pi]
    constructor
    · rintro ⟨y,e⟩ j -
      obtain ⟨z,-,-,k⟩ := rep y
      specialize k j
      rw [e] at k
      change x (b (r j)) = _ at k
      rw [hr] at k
      exact ⟨_,k.symm⟩
    intro h
    choose z hz using fun j ↦ (show ∃ w, w ^ d j = x j from h j trivial)
    let y (i) := if r (b i) = i then z (b i) else 1
    refine ⟨y, funext (fun i ↦ ?_)⟩
    change t.N y i = x (b i)
    rw [← hfix (range_N t ⟨y,rfl⟩), comp y (fun i h ↦ ite_eq_right h)]
    simp [y, hr, hz]

lemma regular (G A : Type*) [Group G] [Fintype G] [CommGroup A]
    {g : G} (hg : ∀ a, a ∈ zpowers g) :
    (perm G G A).H90 g ∧ (perm G G A).h0 = 1 := by
  have hd : 1 = Nat.card (MulAction.stabilizer G (1 : G)) := by
    simp
  have hi : (powMonoidHom (α := A) 1).range = ⊤ :=
    top_unique (fun x _ ↦ ⟨x,pow_one x⟩)
  simpa [hi] using herbrand_perm A hg (fun _ : G ↦ ()) (fun _ ↦ 1)
    (by intros; rfl) (by intros; rfl) (fun i ↦ ⟨i⁻¹, inv_mul_cancel i⟩)
    (fun _ ↦ 1) (fun _ ↦ hd) (by simp [Injective])

end MAction

namespace MAction

/- ### Field action -/

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/- Galois action on the multiplicative group. -/
def field : MAction Gal(L/K) Lˣ where
  toFun g := Units.map g.toAlgHom.toMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

variable [FiniteDimensional K L] [IsGalois K L]

lemma field_fixed :
    (field K L).fixed = (Units.map (algebraMap K L).toMonoidHom).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (IsGalois.mem_bot_iff_fixed (F := K) x.val).mpr
      (fun g ↦ congrArg Units.val (hx g))
    have ne : a ≠ 0 := fun e ↦ x.ne_zero (by rw [← ha, e, map_zero])
    exact ⟨Units.mk0 _ ne, Units.ext ha⟩
  · rintro _ ⟨a,rfl⟩ g
    exact Units.ext (g.commutes _)

lemma field_N (x : Lˣ) :
    (field K L).N x = Units.map (algebraMap K L).toMonoidHom
      (Units.map (Algebra.norm K) x) := by
  apply Units.ext
  rw [N_apply]
  refine (map_prod (Units.coeHom L) _ _).trans ?_
  exact (Algebra.norm_eq_prod_automorphisms K x.val).symm

lemma field_h0 :
    (field K L).h0 = (Units.map (Algebra.norm K (S := L))).range.index :=
  h0_eq _ _ (Units.map_injective (algebraMap K L).injective)
    (field_fixed K L).symm _ (field_N K L)

lemma field_H90 [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ zpowers g) :
    (field K L).H90 g := by
  intro x hx
  rw [MonoidHom.mem_ker, field_N,
    (map_eq_one_iff _ (Units.map_injective (algebraMap K L).injective))] at hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg
    (x := x.val) (congrArg Units.val hx)
  refine ⟨y,Units.ext ?_⟩
  rw [D_apply, Units.val_div_eq_div_val]
  exact hy

end MAction
end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/LocalIndex.lean -/
section

/- # Non-archimedean local norm index by Herbrand

For completions of a Galois extension of number fields at a finite place, if
the decomposition group is cyclic then the norm subgroup has index equal
to the local degree.

Using exp and a normal basis, we obtain a finite-index lattice which is the
direct product of a regular module and a copy of ℤ. So the result follows
from the cyclic-module calculation in Herbrand. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Function Filter Topology Set
open scoped Classical

section

lemma field_index_ne_zero {L : Type*} [NormedField L] [ProperSpace L]
    (U : Subgroup Lˣ) (ho : IsOpen (U : Set Lˣ))
    (u : Lˣ) (hu : u ∈ U) (hn : 1 < ‖(u : L)‖) :
    U.index ≠ 0 := by
  let V : Set Lˣ := {x | ‖(x : L)‖ ∈ Icc 1 ‖(u : L)‖}
  have hc : IsCompact V := by
    have e : Units.val '' V = {x : L | ‖x‖ ∈ Icc 1 ‖(u : L)‖} := by
      ext x
      constructor
      · rintro ⟨_,h,rfl⟩; exact h
      · exact fun h ↦ ⟨Units.mk0 x (norm_pos_iff.mp (zero_lt_one.trans_le h.1)), h, rfl⟩
    rw [Units.isEmbedding_val₀.isCompact_iff, e]
    exact (isCompact_closedBall (0 : L) ‖(u : L)‖).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
  let f := QuotientGroup.mk' U
  have := QuotientGroup.discreteTopology_iff.mpr ho
  have : Finite (Lˣ ⧸ U) := by
    have hf : Continuous f := QuotientGroup.continuous_mk
    refine finite_univ_iff.mp ((hc.image hf).finite_of_discrete.subset (fun x _ ↦ ?_))
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hn
    have hp := zero_lt_one.trans hn
    refine ⟨x / u^n, ?_, ?_⟩
    · simp only [V, mem_ofPred_eq, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        norm_div, norm_zpow]
      rw [zpow_add₀ hp.ne', zpow_one, mul_comm] at h₂
      exact ⟨(one_le_div (zpow_pos hp _)).mpr h₁, (div_le_iff₀ (zpow_pos hp _)).mpr h₂.le⟩
    · have : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
      rw [map_div, map_zpow, this, one_zpow, div_one]
  exact (show Nat.card (Lˣ ⧸ U) ≠ 0 from Nat.card_pos.ne')

open MAction

section

variable (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic Gal(L/K)] [ProperSpace L]

private lemma of_regular (A : Type) [CommGroup A]
    (j : (Gal(L/K) → A) →* Lˣ)
    (hi : Injective j) (ho : (j.range : Set Lˣ) ∈ 𝓝 1)
    (hn : ∀ x, ‖(j x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, field K L g (j x) = j (perm _ _ A g x)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  obtain ⟨t,ht⟩ := NormedField.exists_one_lt_norm K
  let u : Lˣ := Units.mk0 (algebraMap K L t)
    ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans ht)))
  have hu : 1 < ‖(u : L)‖ := by simpa [u] using ht
  let f : ((Gal(L/K) → A) × Multiplicative ℤ) →* Lˣ :=
    MonoidHom.mk' (fun x ↦ j x.1 * u ^ x.2.toAdd) (by
      intros; simp [zpow_add, mul_mul_mul_comm])
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨ha,hb⟩ := regular Gal(L/K) A hg
  rw [← field_h0,
    ← transfer _ _ hg (H90_prod _ _ ha (H90_Z g)) (field_H90 K L hg) f,
    h0_prod, hb, one_mul, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
  · refine (injective_iff_map_eq_one f).mpr ?_
    rintro ⟨x,n⟩ (e : j x * u ^ n.toAdd = 1)
    have hz : n = 1 := by
      apply Multiplicative.toAdd.injective
      apply (zpow_right_strictMono₀ hu).injective
      simpa [norm_mul, hn] using congrArg (fun y : Lˣ ↦ ‖(y : L)‖) e
    refine Prod.ext (hi ?_) hz
    simpa [hz] using e
  · refine field_index_ne_zero _ (f.range.isOpen_of_mem_nhds (g := 1) ?_) u
      ⟨(1, Multiplicative.ofAdd 1), by simp [f]⟩ hu
    refine mem_of_superset ho ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1), by simp [f]⟩
  · rintro g ⟨x,n⟩
    have hfix : field K L g u = u := Units.ext (g.commutes t)
    change field K L g (j x * u ^ n.toAdd) = _
    rw [map_mul, map_zpow, hfix, he]
    rfl

lemma nonarch_index [CompleteSpace K]
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f : L → Lˣ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y)
    (hi : InjOn f (Metric.ball 0 r))
    (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ 𝓝 1)
    (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let b := IsGalois.normalBasis K L
  let e := b.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt (x := 0)
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  let A : AddSubgroup K :=
    { carrier := {x | ‖x‖ < δ}, add_mem' hx hy := (hu _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp [hδ]
      neg_mem' := by simp }
  let val (x : Gal(L/K) → Multiplicative A) : Gal(L/K) → K :=
    fun g ↦ (x g).toAdd
  have hv (x) : ‖e (val x)‖ < r := by
    rw [← mem_ball_zero_iff]
    apply h
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    exact fun g ↦ (x g).toAdd.property
  let j := MonoidHom.mk' (fun x ↦ f (e (val x))) (by
    intro x y
    rw [← hf _ _ (hv x) (hv y), ← map_add]; rfl)
  refine of_regular K L _ j ?_ ?_ (fun x ↦ hn _ (hv x)) ?_
  · intro x y hxy
    have w := e.injective
      (hi (mem_ball_zero_iff.mpr (hv x)) (mem_ball_zero_iff.mpr (hv y)) hxy)
    exact funext (fun g ↦ Multiplicative.toAdd.injective (Subtype.ext (congrFun w g)))
  · obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
      (e.symm.continuous.continuousAt (x := 0) (by rw [map_zero]; exact Metric.ball_mem_nhds _ hδ))
    refine mem_of_superset (ho t ht) ?_
    rintro _ ⟨y,hy,rfl⟩
    have hy' := hsub hy
    rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff hδ] at hy'
    exact ⟨fun g ↦ Multiplicative.ofAdd ⟨_,hy' g⟩, congrArg f (e.apply_symm_apply y)⟩
  · intro g x
    have m (a) : g (b a) = b (g*a) := by
      unfold b
      rw [IsGalois.normalBasis_apply a, IsGalois.normalBasis_apply (g*a)]
      rfl
    have w : g (e (val x)) = e (val (perm _ _ _ g x)) := by
      change g (b.equivFun.symm _) = b.equivFun.symm _
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a ↦ by simp [val, m, perm_apply])
    apply Units.ext
    change g (f (e (val x))) = _
    rw [he g _ (hv x), w]
    rfl

end

open Place

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {v : FinPlace K} {w : FinPlace L}

/- Local norms at finite places form an open subgroup. -/
lemma open_fin_norm {i : K →+* L} (h : (fin w).comap i = fin v) :
    IsOpen ((normMap h).range : Set (fin v).Completionˣ) := by
  have ho : IsOpen ((powMonoidHom (α := (fin v).Completionˣ) ((fin w).relDeg i)).range :
      Set (fin v).Completionˣ) :=
    v.isOpen_pow_range ((fin w).relDeg_pos i).ne'
  refine Subgroup.isOpen_mono ?_ ho
  rintro _ ⟨x,rfl⟩
  exact ⟨mapUnits h x, normMap_mapUnits h x⟩

variable [Algebra K L] [IsGalois K L]

lemma index_fin_norm
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))] :
    (normMap h).range.index = (fin w).relDeg (algebraMap K L) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  obtain ⟨f,r,hr,hf,hi,ho,he⟩ := w.exists_small_equivariant_exp
  have : IsCyclic Gal((fin w).Completion/(fin v).Completion) :=
    isCyclic_of_surjective _ (stabilizerEquiv h).surjective
  rw [← finrank_eq h]
  refine nonarch_index _ _ IsUltrametricDist.norm_add_le_max f r hr hf hi ho
    (fun x hx ↦ (he x hx (RingHom.id _) isometry_id).2) ?_
  intro g x hx
  obtain ⟨a,rfl⟩ := (stabilizerEquiv h).surjective g
  exact (he x hx _ (map_isometry _ (stabilizer_comap a))).1

open Subgroup

lemma norm_iff_unram_of_isCyclic
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))]
    (he : w.relE (algebraMap K L) = 1) (x : (fin v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.relF (algebraMap K L) : ℤ) ∣ v.ord x := by
  let f := w.relF (algebraMap K L)
  let H := (powMonoidHom f).range.comap v.ordHom
  have mem (y) : y ∈ H ↔ (f : ℤ) ∣ v.ord y := by
    change (∃ z : ℤ, f • z = v.ord y) ↔ _
    simp [dvd_def, @eq_comm _ _ (v.ord y)]
  have hle : (normMap h).range ≤ H := by
    rintro _ ⟨y,rfl⟩
    rw [mem, FinPlace.ord_normMap]
    exact dvd_mul_right _ _
  have hs : Surjective v.ordHom := fun x ↦ v.ord_surjective x.toAdd
  have hr := relIndex_mul_index hle
  rw [index_fin_norm, FinPlace.relDeg_fin, he, one_mul,
    index_comap_of_surjective _ hs, index_pow_Z] at hr
  have hge : H ≤ (normMap h).range := by
    rw [← relIndex_eq_one]
    exact mul_right_cancel₀ (w.relF_pos (algebraMap K L)).ne'
      (hr.trans (one_mul _).symm)
  rw [le_antisymm hle hge]
  exact mem _

end
end OAI.NumberTheory.Transcendence.Arith.CFT

end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Lower.lean -/
section

/- Parts adapted from Mathlib.GroupTheory.Index.
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
This file was modified. -/

/- # Lower bound on cyclic norm index

For cyclic L/K and a sufficiently large finite set of primes S, the S-units
satisfy Hilbert 90. Thus the S-unit norm index is determined by the underlying
rational representation, and we evaluate it using Dirichlet's theorem. The
idele norm index inequality then reduces to the local index calculation. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open MAction Place Filter Function
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {s : Set Nat.Primes}

private lemma abv_descend (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (x : Lˣ)
    (hx : ∀ (g : Gal(L/K)) (w : FinPlace L), w.resPrime ∉ s →
      w.abv x = w.abv (g x)) :
    ∃ a : Kˣ, ∀ w : FinPlace L, w.resPrime ∉ s →
      w.abv x = w.abv (algebraMap K L a) := by
  have lift (v : FinPlace K) :
      ∃ u : (fin v).Completionˣ, v.resPrime ∉ s →
        ∀ w : FinPlace L, w.comap (algebraMap K L) = v → w.abv x = ‖u.val‖ := by
    obtain ⟨w,rfl⟩ := FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨a,ha⟩ := (w.comap (algebraMap K L)).exists_norm_eq_step_zpow
      ((w.valuation L x).log)
    refine ⟨Units.mk0 a (norm_pos_iff.mp (by rw [ha]; exact zpow_pos (FinPlace.step_pos _) _)),
      ?_⟩
    intro hw z hz
    rw [FinPlace.resPrime_comap] at hw
    obtain ⟨g,rfl⟩ := FinPlace.exists_smul hz.symm
    change _ = ‖a‖
    rw [FinPlace.abv_smul, ← hx g.symm w hw, ha, ← FinPlace.step_pow_relE rfl, he w hw, pow_one]
    exact w.abv_eq_step x.ne_zero
  choose u hu using lift
  let U (v : Place K) : v.Completionˣ := match v with
    | .inf _ => 1
    | .fin v => u v
  have hU : ∀ᶠ v in cofinite, U v ∈ v.subgroup := by
    have hf : ∀ᶠ w : Place L in cofinite, w.abv x = 1 := hasFiniteMulSupport x.ne_zero
    rw [eventually_iff_fin] at hf ⊢
    filter_upwards [eventually_iff_fin.mp (places_finite (K := K) hs).eventually_cofinite_notMem,
      FinPlace.eventually_above (algebraMap K L) hf] with v hv h
    obtain ⟨w⟩ := (inferInstance : Nonempty (FinPlace.Above (algebraMap K L) v))
    exact (mem_subgroup _ _).mpr fun _ ↦ (hu v hv _ w.property).symm.trans (h w)
  obtain ⟨y,hy,a,h⟩ := hc.factor ⟨U,hU⟩
  refine ⟨a, fun w hw ↦ ?_⟩
  let v := w.comap (algebraMap K L)
  have hv : v.resPrime ∉ s := by simpa [v] using hw
  have e₁ := (mem_subgroup (fin v) _).mp (Idele.mem_level.mp hy _ hv) (by simp)
  have e₂ : u v = y (fin v) * Idele.diag a (fin v) :=
    congrArg (fun x : Idele K ↦ x (fin v)) h
  rw [hu v hv w rfl, e₂, Units.val_mul, norm_mul, e₁, one_mul, Idele.diag_apply_val,
    Place.norm_algebraMap]
  exact FinPlace.abv_comap _ _ _

private def sun (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MAction Gal(L/K) (SUnits L s) where
  toFun g := SUnits.map g.toAlgHom.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsGalois K L] in
private lemma N_sun_val (x : SUnits L s) :
    ((sun K L s).N x).val = (field K L).N x.val := by
  rw [N_apply, N_apply]
  exact map_prod (SUnits L s).subtype _ _

private lemma h0_sun :
    (sun K L s).h0 = (SUnits.norm (S := s) (L := L) K).range.index := by
  let i := SUnits.map (S := s) (algebraMap K L)
  refine h0_eq _ i ?_ ?_ _ ?_
  · intro a b h
    exact Subtype.ext (Units.map_injective (algebraMap K L).injective
      (congrArg Subtype.val h))
  · apply le_antisymm
    · rintro _ ⟨a,rfl⟩ g
      exact Subtype.ext (Units.ext (g.commutes _))
    intro x hx
    have : x.val ∈ (field K L).fixed := fun g ↦ congrArg Subtype.val (hx g)
    rw [field_fixed] at this
    obtain ⟨a,ha⟩ := this
    exact ⟨⟨a,(map_mem_SUnits _ _).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  · intro x
    apply Subtype.ext
    rw [N_sun_val, field_N]
    rfl

private lemma H90_sun (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ Subgroup.zpowers g) :
    (sun K L s).H90 g := by
  intro y (hy : (sun K L s).N y = 1)
  have : y.val ∈ (field K L).N.ker := by
    rw [MonoidHom.mem_ker, ← N_sun_val, hy]; rfl
  obtain ⟨x,hx⟩ := field_H90 K L hg this
  have e (w : FinPlace L) (hw : w.resPrime ∉ s) : w.abv x = w.abv (g x) := by
    have h := y.property w hw
    rw [← hx, D_apply, Units.val_div_eq_div_val, map_div₀,
      div_eq_one_iff_eq (w.abv.pos (Units.ne_zero _)).ne'] at h
    exact h
  have ex (a : Gal(L/K)) (w : FinPlace L) (hw : w.resPrime ∉ s) :
      w.abv x = w.abv (a x) := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    change _ = w.abv ((g ^ n) x)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      have := e (w.comap (g ^ n : Gal(L/K)).toAlgHom.toRingHom) (by simp [hw])
      rw [FinPlace.abv_comap, FinPlace.abv_comap] at this
      exact this
  obtain ⟨a,ha⟩ := abv_descend hs hc he x ex
  let b := Units.map (algebraMap K L).toMonoidHom a
  have hb : field K L g b = b := Units.ext (g.commutes _)
  have hm : x / b ∈ SUnits L s := by
    intro w hw
    rw [Units.val_div_eq_div_val, map_div₀, div_eq_one_iff_eq (w.abv.pos b.ne_zero).ne']
    exact ha w hw
  refine ⟨⟨x / b, hm⟩, Subtype.ext ?_⟩
  change (field K L).D g (x / b) = _
  rw [map_div, hx, D_apply, hb, div_self', div_one]

private abbrev placeAction (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MulAction Gal(L/K) (places L s) where
  smul g w := ⟨g • w.val, (comap_mem_places _ _).mpr w.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

local instance instPlaceAction :
    (K L : Type) → [inst : Field K] → [inst_1 : Field L] → [inst_2 : NumberField L] → [inst_3 : Algebra K L] → (s : Set Nat.Primes) → MulAction Gal(L/K) ↑(places L s) :=
  @placeAction

section

variable [Fintype (places L s)]

private def embed : (places L s → Multiplicative ℤ) →* SUnits L s × Multiplicative ℤ :=
  MonoidHom.mk' (fun x ↦
    let (a,n) := SUnits.augmented (fun w ↦ (x w).toAdd)
    (a.toMul, Multiplicative.ofAdd n)) (by
      intro x y
      simp only
      -- additive
      rw [show (fun w ↦ ((x*y) w).toAdd) =
        (fun w ↦ (x w).toAdd) + (fun w ↦ (y w).toAdd) from rfl, map_add]
      rfl)

private lemma embed_injective : Injective (embed (L := L) (s := s)) :=
  SUnits.augmented_injective (K := L) (S := s)

private lemma embed_index : (embed (L := L) (s := s)).range.index ≠ 0 := by
  have : Finite (_ ⧸ (embed (L := L) (s := s)).range) :=
    SUnits.augmented_cokernel_finite (K := L) (S := s)
  exact (Nat.card_pos (α := _ ⧸ (embed (L := L) (s := s)).range)).ne'

private lemma embed_apply (x : places L s → Multiplicative ℤ) :
    embed x = (∏ w, SUnits.family w ^ (x w).toAdd, ∏ w, x w) := by
  simp [embed, SUnits.augmented_apply]

omit [IsGalois K L] [NumberField K] in
private lemma embed_equiv (g : Gal(L/K)) (x : places L s → Multiplicative ℤ) :
    MAction.prod (sun K L s) (Z Gal(L/K)) g (embed x) =
      embed (perm _ _ _ g x) := by
  rw [embed_apply, embed_apply]
  apply Prod.ext
  · change sun K L s g (∏ w, _) = ∏ w, _
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ ?_)
    rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul, map_zpow]
    congr 1
    exact SUnits.family_equivariant g.toRingEquiv (comap_smul_self g w.val)
  · exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ by
      rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul])

end

/- The S-unit norm index formula, assuming S contains all ramification
and clears the base class group. -/
lemma index_sunits (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] [Fintype (places K s)]
    (z : ∀ v : places K s, Above (algebraMap K L) v.val) :
    (SUnits.norm (S := s) (L := L) K).range.index * Module.finrank K L =
      ∏ v, (z v).val.relDeg (algebraMap K L) := by
  let := (places_finite (K := L) hs).fintype
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let b (w : places L s) : places K s :=
    ⟨_, (comap_mem_places (algebraMap K L) _).mpr w.property⟩
  let r (v : places K s) : places L s :=
    ⟨(z v).val, (comap_mem_places (algebraMap K L) _).mp (by
      rw [(z v).property]; exact v.property)⟩
  have ho (w) : ∃ a : Gal(L/K), a • w = r (b w) := by
    obtain ⟨a,ha⟩ := Place.exists_smul (z (b w)).property.symm
    exact ⟨a,Subtype.ext ha⟩
  have hd (v) : (z v).val.relDeg (algebraMap K L) =
      Nat.card (MulAction.stabilizer Gal(L/K) (r v)) := by
    have e : MulAction.stabilizer Gal(L/K) (r v) = MulAction.stabilizer Gal(L/K) (z v).val :=
      Subgroup.ext (fun _ ↦ Subtype.ext_iff)
    rw [e, Place.card_stabilizer]
  obtain ⟨ha,hb⟩ := herbrand_perm (Multiplicative ℤ) hg b r
    (fun a w ↦ Subtype.ext (comap_smul a w.val)) (fun v ↦ Subtype.ext (z v).property)
    ho _ hd (fun _ ↦ pow_left_injective (relDeg_pos _ _).ne')
  have transfer_eq := transfer _ _ hg ha
    (H90_prod _ _ (H90_sun hs hc he hg) (H90_Z g)) embed embed_injective embed_index embed_equiv
  rw [hb, h0_prod, h0_sun, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at transfer_eq
  simpa [index_pow_Z] using transfer_eq.symm

lemma mem_norm_id (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range := by
  constructor
  · rintro ⟨y,rfl⟩ v w h
    rw [Idele.normMap_apply]
    refine prod_mem (fun z _ ↦ ?_)
    rw [Place.range_normMap_eq h z.property]
    exact ⟨_, rfl⟩
  intro hx
  have hv (v : Place K) : ∃ y : Idele L,
      Idele.normMap (algebraMap K L) y v = x v ∧
      (x v ∈ v.subgroup → ∀ w, y w ∈ w.subgroup) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Above (algebraMap K L) v))
    obtain ⟨a,ha⟩ := hx _ _ z.property
    refine ⟨Idele.single z.val a, ?_, fun h w ↦ ?_⟩
    · rw [Idele.normMap_single z.property, Idele.single_same, ha]
    · obtain rfl | hw := eq_or_ne w z.val
      · rwa [Idele.single_same, ← Place.normMap_mem z.property, ha]
      rw [Idele.single_ne hw]; exact one_mem _
  choose y hy hmem using hv
  refine ⟨⟨fun w ↦ y (w.comap (algebraMap K L)) w, ?_⟩, Idele.ext (fun v ↦ ?_)⟩
  · filter_upwards [(Place.tendsto_comap (algebraMap K L)).eventually x.2] with w hw
    exact hmem _ hw _
  erw [← hy v, Idele.normMap_apply, Idele.normMap_apply]
  exact Finset.prod_congr rfl (fun z _ ↦
    congrArg (fun t ↦ normMap z.property (y t z.val)) z.property)

open Subgroup

-- As in Mathlib Subgroup.index_pi, with dependent fibers.
lemma index_pi_dep {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp only [index, ← Nat.card_pi]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Setoid.piQuotientEquiv _).symm
  apply Quotient.congrRight
  intro x y
  rw [QuotientGroup.leftRel_pi]

omit [IsGalois K L] in
private lemma diag_norm (x : Lˣ) :
    Idele.normMap (algebraMap K L) (Idele.diag x) =
      Idele.diag (Units.map (Algebra.norm K) x) :=
  Idele.ext (fun v ↦ prod_normMap v x)

private lemma global_index [IsCyclic Gal(L/K)] (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (z : ∀ v, Above (algebraMap K L) v)
    (U : ∀ v : Place K, Subgroup v.Completionˣ)
    (hu : (Idele.normMap (algebraMap K L)).range = Idele.box U)
    (hi : ∀ v, (U v).index = (z v).val.relDeg (algebraMap K L))
    (ho : ∀ v ∉ places K s, v.subgroup ≤ U v) :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k := by
  let H := (Idele.normMap (algebraMap K L)).range ⊓ Idele.restricted K s
  have hrepl : Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range =
      H ⊔ Idele.diag.range := by
    rw [sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup inf_le_left le_rfl)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,a,rfl⟩ := hc'.factor x
    rw [map_mul, diag_norm]
    exact mul_mem (mem_sup_left ⟨⟨_,rfl⟩, Idele.normMap_mem_restricted _ hy⟩)
      (mem_sup_right ⟨_,rfl⟩)
  have ht : Idele.tail (places K s) ≤ H := by
    intro x hx
    refine ⟨?_, (Idele.mem_tail.mp hx).1⟩
    rw [hu]
    apply Idele.mem_box.mpr
    obtain ⟨h₁,h₂⟩ := Idele.mem_tail_iff.mp hx
    intro v
    by_cases hv : v ∈ places K s
    · rw [h₂ v hv]; exact one_mem _
    exact ho v hv (h₁ v)
  have hf := places_finite (K := K) hs
  let V := Subgroup.pi Set.univ (fun v : places K s ↦ U v.val)
  have hp : H.comap (Idele.packs _ hf) = V := by
    ext x
    rw [Subgroup.mem_comap, show H = Idele.box U ⊓ Idele.restricted K s from by rw [← hu],
      Subgroup.mem_inf, and_iff_left (Idele.packs_mem_level _ x), Idele.mem_box]
    constructor
    · intro h v _
      specialize h v.val
      rwa [Idele.packs_of_mem _ _ v.property] at h
    · intro h v
      by_cases hv : v ∈ places K s
      · rw [Idele.packs_of_mem _ _ hv]
        exact h ⟨_,hv⟩ trivial
      · rw [Idele.packs_of_notMem _ _ hv]
        exact one_mem _
  rw [hrepl, hc.ray_index hs ht inf_le_right, hp]
  let D := (Idele.block (places K s)).comp Idele.diag
  let W := (SUnits K s).map D
  let j := D.comp (SUnits K s).subtype
  have hW : j.range = W := by
    simp [j, W, MonoidHom.range_comp]
  have hd : V.relIndex W ∣ (SUnits.norm (S := s) (L := L) K).range.index := by
    rw [← hW, ← index_comap]
    apply index_dvd_of_le
    rintro _ ⟨a,rfl⟩ v _
    have : Idele.diag (SUnits.norm K a).val ∈ Idele.box U := by
      rw [← hu]
      exact ⟨_, diag_norm a.val⟩
    exact (Idele.mem_box.mp this) v.val
  let := hf.fintype
  have hv : V.index = ∏ v : places K s, (z v.val).val.relDeg (algebraMap K L) := by
    simp [V, index_pi_dep, hi]
  have e := relIndex_mul_index (show V ≤ V ⊔ W from le_sup_left)
  rw [relIndex_sup_left, hv] at e
  have nz : V.relIndex W ≠ 0 ∧ (V ⊔ W).index ≠ 0 :=
    mul_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (relDeg_pos _ _).ne'))
  refine ⟨nz.2, ?_⟩
  change _ ∣ (V ⊔ W).index
  apply (mul_dvd_mul_iff_left nz.1).mp
  rw [e, ← index_sunits hs hc he (fun v ↦ z v.val)]
  exact mul_dvd_mul_right hd _

/- Assembly from local inputs. -/
lemma lower_of_local
    (open_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      IsOpen ((normMap h).range : Set v.Completionˣ))
    (index_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)],
      (normMap h).range.index = w.relDeg (algebraMap K L))
    (units_unram : ∀ (v : FinPlace K) (w : FinPlace L)
      (h : (fin w).comap (algebraMap K L) = fin v),
      w.relE (algebraMap K L) = 1 →
      (fin v).subgroup ≤ (normMap h).range)
    (ck : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears K s)
    (cl : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears L s) :
    NormBoundAt K L := by
  obtain ⟨k,hfk,hck⟩ := ck
  obtain ⟨l,hfl,hcl⟩ := cl
  let r := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
  have hr : r.Finite := FinPlace.eventually_relE _
  let s := k ∪ l ∪ FinPlace.resPrime '' r
  have hs := (hfk.union hfl).union (hr.image FinPlace.resPrime)
  have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE (algebraMap K L) = 1 :=
    by_contra fun h ↦ hw (.inr ⟨w,h,rfl⟩)
  let z (v) : Above (algebraMap K L) v := Classical.ofNonempty
  let U v := (normMap (z v).property).range
  have hu : (Idele.normMap (algebraMap K L)).range = Idele.box U := by
    ext x
    rw [mem_norm_id, Idele.mem_box]
    refine ⟨fun h v ↦ h _ _ (z v).property, fun h v w hv ↦ ?_⟩
    rw [range_normMap_eq hv (z v).property]
    exact h v
  have ho (v) (hv : v ∉ places K s) : v.subgroup ≤ U v := by
    obtain (_|v) := v
    · exact (hv trivial).elim
    unfold U
    obtain ⟨w,hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    rw [range_normMap_eq (z (fin v)).property (FinPlace.over hw)]
    refine units_unram _ _ _ (he w ?_)
    rw [← FinPlace.resPrime_comap (algebraMap K L), hw]
    exact hv
  refine ⟨?_, mem_norm_id, ?_, index_local⟩
  · rw [hu]
    exact Idele.isOpen_box (fun v ↦ open_local _ _ _)
      ((places_finite hs).eventually_cofinite_notMem.mono ho)
  intro _
  exact global_index hs (hck.mono (fun _ h ↦ .inl (.inl h)))
    (hcl.mono (fun _ h ↦ .inl (.inr h))) he z U hu (fun v ↦ index_local _ _ _) ho

theorem NormBound.assemblyStep : NormBound := by
  intro K L _ _ _ _ _ _
  refine lower_of_local ?_ ?_ ?_ (Idele.exists_clears K) (Idele.exists_clears L)
  · rintro v (w|w) h <;> subst v
    · exact Infinity.isOpen_range_normMap rfl
    · exact open_fin_norm rfl
  · rintro v (w|w) h inst <;> subst v
    · exact Infinity.index_range_normMap rfl
    · exact index_fin_norm rfl
  · intro v w h he x hx
    have := FinPlace.isCyclic_stabilizer he
    rw [norm_iff_unram_of_isCyclic h he x, Idele.mem_subgroup_ord.mpr hx]
    exact dvd_zero _

end OAI.NumberTheory.Transcendence.Arith.CFT

end

end

/- OAI/NumberTheory/Transcendence/Arith/CFT/Existence.lean -/
section

/- # Existence theorem via the Kummer case

Assume K contains a primitive n'th root of unity. For sufficiently large
finite S the S-unit group mod n injects into the product of local groups
mod n (`Kummer.exists_detects`), and the cokernel computes the idèle ray
group mod n (unramified outside S). The product has order the square
of the mod-n S-unit group, so the ray group and the S-unit group have
the same order. The latter already yields ray characters via reciprocity
on Kummer characters; hence this is exhaustive.

Then we descend the existence property through a cyclic step. Galois
characters matching a base change are invariant and therefore extend.
Matching the extension leaves a Hecke twist trivial after base change,
handled by the weaker norm-subgroup result. Applying this along a tower
cutting out further characters of the cyclotomic image concludes. -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
open Place Idele Function NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : Set Nat.Primes}
  {n : ℕ} [NeZero n] {ζ : K}

/- ### Local counts -/

abbrev powers (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n).range

lemma powers_open (v : Place K) :
    IsOpen (powers v.Completionˣ n : Set v.Completionˣ) := by
  rcases v with v | v
  · exact Subgroup.isOpen_mono
      (fun x hx => Infinity.exists_pow v x hx (NeZero.ne n)) (Infinity.isOpen_ker_sign v)
  · exact v.isOpen_pow_range (NeZero.ne n)

lemma arch_count_real {v : InfinitePlace K} (hv : v.IsReal)
    (hζ : IsPrimitiveRoot ζ n) :
    (powers (Place.inf v).Completionˣ n).index = n := by
  have he : ∃ a : ℝ, IsPrimitiveRoot a n :=
    ⟨_, (hζ.map_of_injective (algebraMap K _).injective).map_of_injective
      (Infinity.equivReal hv).injective⟩
  obtain ⟨a,ha⟩ := he
  have ha2 : a^2 = 1 := by
    apply (pow_eq_one_iff_of_nonneg (sq_nonneg a) (NeZero.ne n)).mp
    rw [pow_right_comm, ha.pow_eq_one, one_pow]
  rcases (Nat.dvd_prime Nat.prime_two).mp (ha.dvd_of_pow_eq_one _ ha2) with rfl | rfl
  · have : powers (Place.inf v).Completionˣ 1 = ⊤ :=
      top_unique (fun x _ => ⟨x, pow_one x⟩)
    rw [this, Subgroup.index_top]
  · have : powers (Place.inf v).Completionˣ 2 = (Infinity.sign v).ker :=
      Subgroup.ext fun x => (Infinity.sign_square_iff v x).symm
    rw [this, Infinity.index_ker_sign, ite_eq_left hv]

lemma fin_abv (v : FinPlace K) :
    (fin v).abv n = ((v.resPrime.val : ℝ) ^ multiplicity v.resPrime.val n)⁻¹ := by
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have he := (show PPlace K v.resPrime.val from ⟨v,rfl⟩).abv_ratCast (n : ℚ)
  rw [Rat.cast_natCast, Rat.cast_natCast, Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (NeZero.ne n)), Padic.valuation_natCast,
    zpow_neg, zpow_natCast] at he
  exact he

lemma count (v : Place K) (hζ : IsPrimitiveRoot ζ n) :
    ((powers v.Completionˣ n).index : ℝ) * v.abv n ^ v.deg = (n : ℝ)^2 := by
  rcases v with v | v
  · rw [deg_inf, show (Place.inf v).abv n = (n : ℝ) from v.map_natCast n]
    rcases v.isReal_or_isComplex with hv | hv
    · rw [arch_count_real hv hζ, show v.mult = 1 from InfinitePlace.mult_isReal ⟨v,hv⟩,
        pow_one, sq]
    · have : powers (Place.inf v).Completionˣ n = ⊤ :=
        top_unique (fun x _ => Infinity.exists_pow v x (Infinity.sign_complex hv x) (NeZero.ne n))
      rw [this, Subgroup.index_top, Nat.cast_one, one_mul,
        show v.mult = 2 from InfinitePlace.mult_isComplex ⟨v,hv⟩]
  · rw [fin_abv, deg_fin, powers, v.index_pow_range (NeZero.ne n),
      (hζ.map_of_injective (algebraMap K _).injective).card_rootsOfUnity]
    push_cast
    have := v.resPrime.property.pos
    rw [inv_pow, Nat.padicValNat_def]
    field_simp

def atN (n : ℕ) : Set Nat.Primes := {p | p.val ∣ n}

lemma formula [Fintype (places K s)] (hn : atN n ⊆ s) :
    (∏ v : places K s, v.val.abv n ^ v.val.deg) = 1 := by
  rw [← finprod_eq_prod_of_fintype, finprod_set_coe_eq_finprod_mem
      (f := fun v : Place K => v.abv n ^ v.deg),
    finprod_mem_def, ← finprod_abv_pow_deg (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ places K s
  · rw [Set.mulIndicator_of_mem hv]
  rw [Set.mulIndicator_of_notMem hv]
  rcases v with v | v
  · exact (hv (inf_mem_places _)).elim
  have : ¬ v.resPrime.val ∣ n := fun h => hv ((fin_mem_places v).mpr (hn h))
  rw [fin_abv, padicValNat.eq_zero_of_not_dvd this, pow_zero, inv_one, one_pow]

variable (K s) in
abbrev Locals := (v : places K s) → v.val.Completionˣ

omit [NeZero n] in
lemma powers_locals :
    powers (Locals K s) n = Subgroup.pi Set.univ fun v => powers v.val.Completionˣ n := by
  ext
  simp [Subgroup.mem_pi, powers, MonoidHom.mem_range, funext_iff, Classical.skolem]

lemma open_locals (hs : s.Finite) :
    IsOpen (powers (Locals K s) n : Set (Locals K s)) := by
  have : Finite (places K s) := places_finite hs
  rw [powers_locals]
  exact isOpen_set_pi Set.finite_univ (fun v _ => powers_open v.val)

lemma index_locals (hs : s.Finite) (hn : atN n ⊆ s) (hζ : IsPrimitiveRoot ζ n) :
    (powers (Locals K s) n).index = (n ^ Nat.card (places K s))^2 := by
  let := (places_finite (K := K) hs).fintype
  rw [powers_locals, index_pi_dep]
  apply (Nat.cast_injective (R := ℝ))
  rw [Nat.cast_prod, ← mul_one (∏ _, _), ← formula (K := K) hn,
    ← Finset.prod_mul_distrib]
  simp_rw [fun v => count v hζ]
  rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_pow,
    Nat.card_eq_fintype_card, pow_right_comm]

/- ### Global unit count -/

abbrev augmentedGroup (K : IntermediateField ℚ ℂ) [NumberField K] (s : Set Nat.Primes) :=
  Additive (SUnits K s) × ℤ

lemma roots_mem (x : rootsOfUnity n K) : x.val ∈ SUnits K s := by
  refine mem_SUnits.mpr fun v _ =>
    (pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne n)).mp ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, show x.val^n = 1 from x.property]
  exact map_one _

lemma card_ker (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (nsmulAddMonoidHom (α := augmentedGroup K s) n).ker = n := by
  refine Eq.trans (Nat.card_congr ?_) hζ.card_rootsOfUnity
  refine { toFun := fun x => ⟨x.val.1.toMul.val, ?_⟩
           invFun := fun y => ⟨(Additive.ofMul ⟨y.val, roots_mem y⟩, 0), ?_⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  · exact congrArg (fun x : augmentedGroup K s => x.1.toMul.val) x.property
  · exact Prod.ext (Additive.toMul.injective (Subtype.ext y.property)) (smul_zero n)
  · intro x
    refine Subtype.ext (Prod.ext rfl ?_)
    change 0 = x.val.2
    exact nsmul_right_injective (NeZero.ne n)
      ((smul_zero n).trans (congrArg Prod.snd x.property).symm)

lemma index_units (hs : s.Finite) (hζ : IsPrimitiveRoot ζ n) :
    (powers (SUnits K s) n).index = n ^ Nat.card (places K s) := by
  let := (places_finite (K := K) hs).fintype
  let i := (SUnits.augmented (K := K) (S := s)).toAddMonoidHom
  have : Finite (_ ⧸ i.range) := SUnits.augmented_cokernel_finite
  have h := nsmul_index_of_finite_coker n (nsmul_right_injective (NeZero.ne n))
    i SUnits.augmented_injective ⟨Nat.card_pos.ne'⟩
  rw [nsmul_index_prod, nsmul_index_pi_const, nsmul_index_int, card_ker hζ] at h
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ (NeZero.ne n) h

/- ### Ray count -/

variable (K n s) in
def condition : Subgroup (Idele K) :=
  restricted K s ⊓ (powers (Locals K s) n).comap (block (places K s))

abbrev ray (K : IntermediateField ℚ ℂ) [NumberField K] (s : Set Nat.Primes) (n : ℕ) :=
  condition K s n ⊔ diag.range

omit [NeZero n] in
lemma tail_le_condition : tail (places K s) ≤ condition K s n := by
  intro x hx
  obtain ⟨hr,hb⟩ := mem_tail.mp hx
  refine ⟨hr, ?_⟩
  change block (places K s) x ∈ powers _ _
  rw [hb]
  exact Subgroup.one_mem _

lemma open_ray (hs : s.Finite) : IsOpen (ray K s n : Set (Idele K)) :=
  Subgroup.isOpen_mono le_sup_left
    ((isOpen_level _).inter ((open_locals hs).preimage (continuous_block _)))

omit [NeZero n] in
lemma comap_condition (hs : s.Finite) :
    (condition K s n).comap (packs (places K s) (places_finite hs)) =
      powers (Locals K s) n := by
  refine Subgroup.ext fun x => ?_
  simp [condition, restricted, packs_mem_level]

open Subgroup

lemma index_ray (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n) :
    (ray K s n).index = n ^ Nat.card (places K s) := by
  let T := powers (Locals K s) n
  let f := ((block (places K s)).comp diag).comp (SUnits K s).subtype
  have hpre : T.comap f = powers (SUnits K s) n := by
    refine le_antisymm (fun a ha => hd a ha) ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨f a, (map_pow f a n).symm⟩
  have he := relIndex_mul_index (show T ≤ T ⊔ f.range from le_sup_left)
  rw [relIndex_sup_left, ← index_comap, hpre, index_units hs hζ] at he
  unfold T f at he
  rw [index_locals hs hn hζ, sq, MonoidHom.range_comp, range_subtype] at he
  rw [ray, hc.ray_index hs tail_le_condition inf_le_left, comap_condition hs]
  exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne n)) he

/- ### Saturation -/

omit [NeZero n] in
lemma mem_ann_ray (hs : s.Finite) {ψ : Hecke K}
    (ht : tail (places K s) ≤ ψ.ker) (hp : ψ^n = 1) :
    ψ ∈ Hecke.ann (ray K s n) := by
  apply Hecke.mem_ann.mpr
  refine sup_le ?_ ?_
  · intro x hx
    refine (packs_block_mem (places_finite hs) ht hx.1).mp ?_
    obtain ⟨a,ha⟩ : block (places K s) x ∈ powers (Locals K s) n := hx.2
    change ψ _ = 1
    rw [← show a^n = _ from ha, map_pow, map_pow, ← ψ.pow_apply, hp]
    rfl
  · rintro _ ⟨a,rfl⟩
    exact ψ.apply_diag a

variable [Reciprocity]

lemma mem_ann_symbol (hs : s.Finite) (hn : atN n ⊆ s)
    (hζ : IsPrimitiveRoot ζ n) (a : SUnits K s) :
    heckeHom (symbol hζ a) ∈ Hecke.ann (ray K s n) := by
  refine mem_ann_ray hs ?_ (by rw [← map_pow, symbol_pow, map_one])
  apply (Hecke.tail_le_ker_iff _ _ inf_mem_places).mpr
  intro v hv
  have hmem := mem_level.mp ((diag_mem_restricted ..).mpr a.property) _ hv
  refine symbol_unramified hζ _ _ (fun h => hv ((fin_mem_places v).mpr (hn h))) ?_
  rw [show v.ord ((fin v).algebraUnits a) = 0 from mem_subgroup_ord.mpr hmem]
  exact dvd_zero _

lemma saturation (hs : s.Finite) (hc : Clears K s) (hn : atN n ⊆ s)
    (hd : Detects K n s) (hζ : IsPrimitiveRoot ζ n)
    (ψ : Hecke K) (hp : ψ^n = 1) (ht : tail (places K s) ≤ ψ.ker) :
    ∃ χ, Match χ ψ := by
  have hi := index_ray hs hc hn hd hζ
  have : (ray K s n).FiniteIndex := ⟨by rw [hi]; exact pow_ne_zero _ (NeZero.ne n)⟩
  have ha := (Hecke.card_ann (open_ray hs) le_sup_right).trans hi
  have : Finite (Hecke.ann (ray K s n)) :=
    Nat.finite_of_card_ne_zero (by rw [ha]; exact pow_ne_zero _ (NeZero.ne n))
  let f := (heckeHom.comp (symbol hζ)).comp (SUnits K s).subtype
  have he : f.range = Hecke.ann (ray K s n) := by
    apply eq_of_le_of_card_ge
    · rintro _ ⟨a,rfl⟩; exact mem_ann_symbol hs hn hζ _
    have hk : f.ker = powers (SUnits K s) n := by
      refine Subgroup.ext fun a => ?_
      change heckeHom (symbol hζ a) = 1 ↔ ∃ b, b^n = a
      rw [map_eq_one_iff _ GalChar.injective_hecke, symbol_eq_one, unit_pow]
    rw [ha, ← index_ker, hk, index_units hs hζ]
  obtain ⟨a,ha⟩ : ψ ∈ f.range := he.symm ▸ mem_ann_ray hs ht hp
  exact ⟨symbol hζ a, (match_iff ..).mpr ha⟩

theorem existence_kummer (hζ : IsPrimitiveRoot ζ n) (ψ : Hecke K) (hp : ψ^n = 1) :
    ∃ χ, Match χ ψ := by
  obtain ⟨r,hr,hk⟩ := exists_tail_le ψ.isOpen_ker
  obtain ⟨t,ht,hc⟩ := exists_clears K
  have hn : (atN n).Finite :=
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset
      (fun _ h => Nat.le_of_dvd (Nat.pos_of_neZero n) h)
  obtain ⟨s,hs,hsub,hd⟩ := exists_detects hζ (ht.union (hr.union hn)) (hc.mono Set.subset_union_left)
  refine saturation hs (hc.mono (fun _ h => hsub (.inl h))) (fun _ h => hsub (.inr (.inr h)))
    hd hζ ψ hp ((tail_anti (places_mono (show r ⊆ s from fun _ h => hsub (.inr (.inl h))))).trans hk)

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Function Subgroup
open scoped Classical

/- ### Extending through a cyclic quotient -/

section

variable {H G Q : Type*} [Group H] [Group G] [Group Q] [IsCyclic Q]
  [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

-- Transport in the Group instance rather than costly defeq.
def ExtChars (A B : Type*) [Group A] [Group B] : Prop :=
  ∀ (f : B →* A) (g : B →* qbar), f.ker ≤ g.ker →
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x

lemma extends_comm {A B : Type*} [CommGroup A] [Finite A] [Group B] : ExtChars A B :=
  extends_char

lemma extends_char' {A B : Type*} [g : Group A] [hc : IsMulCommutative A] [Finite A] [Group B] :
    ExtChars A B := by
  let c : CommGroup A := { g with mul_comm := hc.is_comm.comm }
  exact (show c.toGroup = g from rfl) ▸ (show @ExtChars A B c.toGroup _ from extends_comm)

lemma Char.extend_cyclic (i : H →* G) (q : G →* Q)
    (hi : Injective i) (ho : IsOpenMap i) (he : i.range = q.ker)
    (χ : Char H) (hv : ∀ g : G, ∀ x : H, ∃ y : H, i y = g * i x * g⁻¹ ∧ χ y = χ x) :
    ∃ η : Char G, ∀ x, η (i x) = χ x := by
  -- Modulo ker χ, H is central; therefore the quotient of G is abelian.
  let N := χ.ker.map i
  have : N.Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    obtain ⟨y,hy,h⟩ := hv g x
    exact ⟨y,h.trans hx,hy⟩
  let r := QuotientGroup.mk' N
  let f := QuotientGroup.lift N q (he ▸ map_le_range _ _)
  have : IsMulCommutative (G ⧸ N) := by
    apply f.isMulCommutative_of_isCyclic_of_ker_le_center
    intro x hx

    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨x,rfl⟩ : z ∈ i.range := he.symm ▸ (show z ∈ q.ker from hx)
    rw [mem_center_iff]
    intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N a
    obtain ⟨y,hy,h⟩ := hv g x
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq_iff_div_mem.mpr ⟨y / x, ?_, ?_⟩
    · change χ (y / x) = 1
      rw [map_div, h, div_self (χ.ne_zero x)]
    · rw [map_div, hy]; simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  have hN : IsOpen (N : Set G) := ho _ χ.isOpen_ker
  have : Finite (G ⧸ N) := by
    have := QuotientGroup.discreteTopology_iff.mpr hN
    exact finite_of_compact_of_discrete
  have hker : (r.comp i).ker ≤ χ.ker := by
    intro x hx
    obtain ⟨y,hy,h⟩ := (QuotientGroup.eq_one_iff (i x)).mp hx
    exact hi h ▸ hy
  obtain ⟨η,hη⟩ := extends_char' (r.comp i) χ.toMonoidHom hker
  have : N ≤ (η.comp r).ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      show r x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  refine ⟨⟨η.comp r, Subgroup.isOpen_mono this hN⟩, fun x => ?_⟩
  change (η.comp r) (i x) = _
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (f := i)]
  exact hη x

end

/- ### Descending the existence property -/

namespace Kummer

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  [Reciprocity]

lemma invariant (h : K ≤ L) [(GKrel K L).Normal] {χ : GalChar L} {ψ : Hecke K}
    (hm : Match χ (ψ.baseChange (inc h))) (g : GK K) (x : GK L) :
    ∃ y : GK L,
      inclusion (GK_antitone h) y = g * inclusion (GK_antitone h) x * g⁻¹ ∧ χ y = χ x := by
  let := incAlg h
  let e : L →+* L := restrictRel h g⁻¹
  have he : GalLift (g⁻¹ : GK K) e := GalLift.restrictRel h g⁻¹
  refine ⟨he.pull x, Subtype.ext ?_, ?_⟩
  · simp
  · have heq : e.comp (inc h) = inc h :=
      RingHom.ext fun _ => (restrictRel h g⁻¹).commutes _
    have hp := hm.pull he
    rw [← Hecke.baseChange_comp, heq] at hp
    exact DFunLike.congr_fun (hp.unique_left hm) x

lemma descend (hw : WeakExistence) (τ : GalChar K) (ψ : Hecke K)
    (hm : ∃ χ, Match χ (ψ.baseChange (inc τ.le_H))) : ∃ η, Match η ψ := by
  obtain ⟨χ,hm⟩ := hm
  let i := inclusion (GK_antitone τ.le_H)
  have ho : IsOpenMap i := (isOpen_GK τ.H).isOpenMap_inclusion (GK_antitone τ.le_H)
  have he : i.range = (restrictRel τ.le_H).ker := by
    rw [ker_restrictRel]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · exact fun g hg => ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨η,hη⟩ := χ.extend_cyclic i (restrictRel τ.le_H)
    (inclusion_injective _) ho he (invariant _ hm)
  change GalChar K at η
  have hη' : η.baseChange τ.le_H = χ := Char.ext hη
  have hd : (ψ / η.hecke).baseChange (inc τ.le_H) = 1 := by
    change Hecke.baseChangeHom (inc τ.le_H) (ψ / η.hecke) = 1
    rw [map_div, div_eq_one]
    change ψ.baseChange (inc τ.le_H) = η.hecke.baseChange (inc τ.le_H)
    rw [← η.hecke_baseChange, hη']
    exact hm.unique_right χ.match_hecke
  obtain ⟨δ,hδ⟩ := hw K τ (ψ / η.hecke) ((Hecke.baseChange_eq_one (inc τ.le_H) _).mp hd)
  exact ⟨δ*η, by simpa only [div_mul_cancel] using hδ.mul η.match_hecke⟩

variable {n : ℕ} [NeZero n]

omit [Reciprocity] in
lemma has_root (h : ∀ g ∈ GK K, modCyc n g = 1) :
    ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have hz := isPrimitiveRoot_tateRoot n
  have hm : (tateRoot n : ℂ) ∈ K := by
    rw [← forall_GK_apply_eq_iff]
    intro g hg
    rw [modCyc_spec g hz.pow_eq_one, h g hg, ← map_one (modCyc n), ← modCyc_spec _ hz.pow_eq_one]
    rfl
  exact ⟨⟨_,hm⟩, IsPrimitiveRoot.of_map_of_injective hz (inclQbar K).injective⟩

lemma induction_aux (hw : WeakExistence) (ψ : Hecke K) (hp : ψ^n = 1) (s : Finset (ZMod n)ˣ)
    (hs : ∀ g ∈ GK K, modCyc n g ≠ 1 → modCyc n g ∈ s) :
    ∃ χ, Match χ ψ := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨ζ,hζ⟩ := has_root (K := K) (n := n)
      (fun g hg => by_contra fun h => Finset.notMem_empty _ (hs g hg h))
    exact existence_kummer hζ ψ hp
  | insert a s _ ih =>
    by_cases ha : a = 1
    · exact ih ψ hp fun g hg h => (Finset.mem_insert.mp (hs g hg h)).resolve_left (ha ▸ h)
    obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar ha
    let τ := Descent.cycChar K ((Units.coeHom _).comp φ)
    apply descend hw τ ψ
    apply ih
    · change (Hecke.baseChangeHom _ ψ)^n = 1
      rw [← map_pow, hp, map_one]
    intro g hg h
    have hg' := GK_antitone τ.le_H hg
    refine (Finset.mem_insert.mp (hs g hg' h)).resolve_left fun he => hφ (Units.ext ?_)
    rw [← he]
    change (⟨g,hg'⟩ : GK K) ∈ τ.ker
    rw [← τ.GKrel_H]
    exact hg

end Kummer

lemma Existence.assemblyStep [Reciprocity] (hw : WeakExistence) : Existence where
  exists_match ψ :=
    have : NeZero (orderOf ψ) := ⟨ψ.orderOf_pos.ne'⟩
    Kummer.induction_aux hw ψ (pow_orderOf_eq_one _) Finset.univ (fun _ _ _ => Finset.mem_univ _)

end OAI.NumberTheory.Transcendence.Arith.CFT

end

end
