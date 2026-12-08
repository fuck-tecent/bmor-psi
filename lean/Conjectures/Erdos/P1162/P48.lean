import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P15
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P23
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P37
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P44
import Conjectures.Erdos.P1162.P45
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M757
open Equiv MulAction

namespace Erdos1162

def fixedSingletonSupport {b : ℕ} (a : Fin (b+1)) : Fin 1 ↪ Fin (b+1) :=
  ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

noncomputable def fixedSingletonComplement {b : ℕ} (a : Fin (b+1)) : Fin b ↪ Fin (b+1) :=
  ⟨fun i => supportChart (fixedSingletonSupport a) (.inr i),
    fun _ _ h => Sum.inr.inj ((supportChart (fixedSingletonSupport a)).injective h)⟩

theorem fixedSingletonComplement_ne {b : ℕ} (a : Fin (b+1)) (j : Fin b) :
    fixedSingletonComplement a j ≠ a := by
  intro h
  have e : supportChart (fixedSingletonSupport a) (.inr j) =
      supportChart (fixedSingletonSupport a) (.inl 0) :=
    h.trans (supportChart_inl (fixedSingletonSupport a) 0).symm
  exact nomatch ((supportChart (fixedSingletonSupport a)).injective e)

theorem exists_fixedSingletonComplement {b : ℕ} (a x : Fin (b+1)) (hx : x ≠ a) :
    ∃ j, fixedSingletonComplement a j = x := by
  obtain ⟨i,hi⟩ := (supportChart (fixedSingletonSupport a)).surjective x
  rcases i with i | j
  · exact (hx (hi.symm.trans (supportChart_inl (fixedSingletonSupport a) i))).elim
  · exact ⟨j,hi⟩

noncomputable def insertFixedSingleton {b : ℕ} (a : Fin (b+1)) : Perm (Fin b) →* Perm (Fin (b+1)) :=
  (supportAction (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1)))).comp
    ((MonoidHom.id (Perm (Fin b))).prod 1)

theorem insertFixedSingleton_injective {b : ℕ} (a : Fin (b+1)) :
    Function.Injective (insertFixedSingleton a) := by
  intro g h e
  have hip := supportAction_injective (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1)))
  exact congrArg Prod.fst (hip e)

theorem insertFixedSingleton_apply_complement {b : ℕ} (a : Fin (b+1)) (g : Perm (Fin b)) (i : Fin b) :
    insertFixedSingleton a g (fixedSingletonComplement a i) = fixedSingletonComplement a (g i) :=
  supportAction_apply_exterior (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1))) (g,1) i

theorem map_comap_insertFixedSingleton_eq {b : ℕ} (a : Fin (b+1))
    (H : Subgroup (Perm (Fin (b+1)))) (ha : ∀ g : H, g.val a = a) :
    (H.comap (insertFixedSingleton a)).map (insertFixedSingleton a) = H := by
  apply Subgroup.map_comap_eq_self
  intro g hg
  obtain ⟨k,hk⟩ := exists_supportAction (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1)))
    g 1 (by intro i; exact ha ⟨g,hg⟩)
  exact ⟨k,hk⟩

theorem inducesLocalAction_insertFixedSingleton_iff {b w : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (u : Fin w ↪ Fin b) (L : Subgroup (Perm (Fin w))) :
    InducesLocalAction (J.map (insertFixedSingleton a)) (u.trans (fixedSingletonComplement a)) L ↔
      InducesLocalAction J u L := by
  let f := insertFixedSingleton a
  let e := fixedSingletonComplement a
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨l,hl⟩ := h.1 (f g) (Subgroup.mem_map_of_mem f hg)
      refine ⟨l,fun i => e.injective ?_⟩
      change ∀ i, f g (e (u i)) = e (u (l.val i)) at hl
      exact (insertFixedSingleton_apply_complement a g (u i)).symm.trans (hl i)
    · intro l
      obtain ⟨g,⟨j,hj,rfl⟩,hg⟩ := h.2 l
      refine ⟨j,hj,fun i => e.injective ?_⟩
      change ∀ i, f j (e (u i)) = e (u (l.val i)) at hg
      exact (insertFixedSingleton_apply_complement a j (u i)).symm.trans (hg i)
  · intro h
    constructor
    · rintro g ⟨j,hj,rfl⟩
      obtain ⟨l,hl⟩ := h.1 j hj
      refine ⟨l,fun i => ?_⟩
      exact (insertFixedSingleton_apply_complement a j (u i)).trans (congrArg e (hl i))
    · intro l
      obtain ⟨j,hj,hl⟩ := h.2 l
      exact ⟨f j, Subgroup.mem_map_of_mem f hj, fun i =>
        (insertFixedSingleton_apply_complement a j (u i)).trans (congrArg e (hl i))⟩

noncomputable def fixedSingletonOrbitEquiv {b : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (x : Fin b) :
    orbit J x ≃ orbit (J.map (insertFixedSingleton a)) (fixedSingletonComplement a x) := by
  let f := insertFixedSingleton a
  let e := fixedSingletonComplement a
  let lift (y : orbit J x) : orbit (J.map f) (e x) := ⟨e y.val, by
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
    refine mem_orbit_iff.mpr ⟨f.subgroupMap J g, ?_⟩
    change f g.val (e x) = e y.val
    exact (insertFixedSingleton_apply_complement a g.val x).trans (congrArg e hg)⟩
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro y z h
    exact Subtype.ext (e.injective (congrArg (fun p : orbit (J.map f) (e x) => p.val) h))
  · intro y
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
    obtain ⟨j,rfl⟩ := f.subgroupMap_surjective J g
    refine ⟨⟨j.val x, mem_orbit_iff.mpr ⟨j,rfl⟩⟩, Subtype.ext ?_⟩
    change e (j.val x) = y.val
    exact (insertFixedSingleton_apply_complement a j.val x).symm.trans hg

theorem map_fixedSingletonOrbitFactor {b : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (x : Fin b) :
    (transitiveConstituent J (Quotient.mk'' x)).map
        (fixedSingletonOrbitEquiv a J x).permCongrHom.toMonoidHom =
      transitiveConstituent (J.map (insertFixedSingleton a))
        (Quotient.mk'' (fixedSingletonComplement a x)) := by
  let f := insertFixedSingleton a
  let e := fixedSingletonOrbitEquiv a J x
  let K := J.map f
  let p := MulAction.toPermHom J (orbit J x)
  let q := MulAction.toPermHom K (orbit K (fixedSingletonComplement a x))
  have he (j : J) : e.permCongrHom (p j) = q (f.subgroupMap J j) := by
    apply Equiv.ext
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e ((p j) (e.symm (e z))) = (q (f.subgroupMap J j)) (e z)
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    change fixedSingletonComplement a (j.val z.val) = f j.val (fixedSingletonComplement a z.val)
    exact (insertFixedSingleton_apply_complement a j.val z.val).symm
  change p.range.map e.permCongrHom.toMonoidHom = q.range
  ext g
  constructor
  · rintro ⟨p₀,⟨j,rfl⟩,rfl⟩
    exact ⟨f.subgroupMap J j,(he j).symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ := f.subgroupMap_surjective J k
    exact ⟨p j,⟨j,rfl⟩,he j⟩

theorem orbitCutoff_delete_fixedSingleton {b T : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (h : HasOrbitCutoff T (J.map (insertFixedSingleton a))) :
    HasOrbitCutoff T J := by
  intro x
  rw [Nat.card_congr (fixedSingletonOrbitEquiv a J x)]
  exact h (fixedSingletonComplement a x)

def HasNoncriticalMovingOrbitOutside {b : ℕ} (a : Fin (b+1)) (H : Subgroup (Perm (Fin (b+1)))) : Prop :=
  ∃ x : Fin (b+1), x ≠ a ∧ ¬ ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin (b+1)),
    i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

theorem delete_fixedSingleton_noncritical {b : ℕ} (H : Subgroup (Perm (Fin (b+1))))
    (a : Fin (b+1)) (hbinary : IsPGroup 2 H) (ha : ∀ g : H, g.val a = a)
    (hunique : ∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x)
    (hbad : HasNoncriticalMovingOrbitOutside a H) :
    ∃ J : Subgroup (Perm (Fin b)), IsDirectNoncriticalBinary J ∧ J.map (insertFixedSingleton a) = H := by
  let J := H.comap (insertFixedSingleton a)
  have hJ : J.map (insertFixedSingleton a) = H := map_comap_insertFixedSingleton_eq a H ha
  refine ⟨J, ?_, hJ⟩
  rw [← hJ] at hbinary hunique hbad
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hbinary.of_injective ((insertFixedSingleton a).subgroupMap J)
      ((insertFixedSingleton a).subgroupMap_injective J (insertFixedSingleton_injective a))
  · intro j
    obtain ⟨g,hg⟩ := hunique (fixedSingletonComplement a j) (fixedSingletonComplement_ne a j)
    obtain ⟨k,rfl⟩ := (insertFixedSingleton a).subgroupMap_surjective J g
    exact ⟨k, fun he => hg ((insertFixedSingleton_apply_complement a k.val j).trans
      (congrArg (fixedSingletonComplement a) he))⟩
  · intro hcover
    obtain ⟨x,hx,hnot⟩ := hbad
    obtain ⟨j,rfl⟩ := exists_fixedSingletonComplement a x hx
    obtain ⟨i,u,hi,⟨z,hz⟩,hu⟩ := hcover j
    exact hnot ⟨i,u.trans (fixedSingletonComplement a),hi,
      ⟨z,congrArg (fixedSingletonComplement a) hz⟩,
      (inducesLocalAction_insertFixedSingleton_iff a J u _).mpr hu⟩

def HasFixedSingletonPredecessor {b : ℕ} (P : Subgroup (Perm (Fin b)) → Prop)
    (H : Subgroup (Perm (Fin (b+1)))) : Prop :=
  ∃ a : Fin (b+1), ∃ J : Subgroup (Perm (Fin b)), P J ∧ J.map (insertFixedSingleton a) = H

theorem card_hasFixedSingletonPredecessor_le (b : ℕ) (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H // HasFixedSingletonPredecessor P H} ≤ (b+1) * Nat.card {J // P J} := by
  classical
  let A := {H // HasFixedSingletonPredecessor P H}
  let Code := Fin (b+1) × {J // P J}
  let decode (z : Code) := z.2.val.map (insertFixedSingleton z.1)
  have cover (H : A) : ∃ z : Code, decode z = H.val := by
    obtain ⟨a,J,hJ,he⟩ := H.property
    exact ⟨(a,⟨J,hJ⟩),he⟩
  have hinj : Function.Injective (fun H : A => (cover H).choose) := by
    intro H K h
    exact Subtype.ext ((cover H).choose_spec.symm.trans ((congrArg decode h).trans (cover K).choose_spec))
  simpa only [A,Code,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

theorem card_singleton_noncriticalBinary_le (b T : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin (b+1))) // HasOrbitCutoff T H ∧ IsPGroup 2 H ∧
      ∃ a : Fin (b+1), (∀ g : H, g.val a = a) ∧
        (∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x) ∧ HasNoncriticalMovingOrbitOutside a H} ≤
      (b+1) * Nat.card {J : Subgroup (Perm (Fin b)) // IsDirectNoncriticalBinary J ∧ HasOrbitCutoff T J} := by
  let P (J : Subgroup (Perm (Fin b))) := IsDirectNoncriticalBinary J ∧ HasOrbitCutoff T J
  let A := {H : Subgroup (Perm (Fin (b+1))) // HasOrbitCutoff T H ∧ IsPGroup 2 H ∧
      ∃ a : Fin (b+1), (∀ g : H, g.val a = a) ∧
        (∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x) ∧ HasNoncriticalMovingOrbitOutside a H}
  let f (H : A) : {H // HasFixedSingletonPredecessor P H} := ⟨H.val, by
    obtain ⟨hcut,hbin,a,ha,hu,hbad⟩ := H.property
    obtain ⟨J,hJ,he⟩ := delete_fixedSingleton_noncritical H.val a hbin ha hu hbad
    exact ⟨a,J,⟨hJ,orbitCutoff_delete_fixedSingleton a J (he.symm ▸ hcut)⟩,he⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg
    (fun H : {H // HasFixedSingletonPredecessor P H} => H.val) h)
  exact (Nat.card_le_card_of_injective f hf).trans (card_hasFixedSingletonPredecessor_le b P)

theorem exists_uniqueFixedPoint_of_actualOrbitCount_one {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hcount : actualOrbitCount H 1 = 1) :
    ∃ a : Fin n, (∀ g : H, g.val a = a) ∧ (∀ x : Fin n, x ≠ a → ∃ g : H, g.val x ≠ x) := by
  classical
  let A := {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1}
  have hone : Nat.card A = 1 := hcount
  have hA := Nat.card_eq_one_iff_unique.mp hone
  let : Subsingleton A := hA.1
  obtain ⟨o⟩ := hA.2
  let a := o.val.out
  have horbit : o.val.orbit = orbit H a := orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq'
  have hord : Fintype.card (orbit H a) = 1 := by
    rw [← Nat.card_eq_fintype_card, ← horbit]
    exact o.property
  have ha : ∀ g : H, g.val a = a := mem_fixedPoints.mp (mem_fixedPoints_iff_card_orbit_eq_one.mpr hord)
  refine ⟨a,ha,?_⟩
  intro x hx
  by_contra! hfix
  have hcard : Nat.card (orbit H x) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp (mem_fixedPoints.mpr hfix)
  let o' : A := ⟨Quotient.mk'' x,hcard⟩
  have he : (Quotient.mk'' x : orbitRel.Quotient H (Fin n)) = o.val :=
    congrArg Subtype.val (Subsingleton.elim o' o)
  have hxorb : x ∈ orbit H a := by
    rw [← horbit]
    exact orbitRel.Quotient.mem_orbit.mpr he
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp hxorb
  exact hx (hg.symm.trans (ha g))

theorem FitsDirectMarkerProfile.binary_uniqueFixedPoint_of_odd_zero_defect {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hfit : FitsDirectMarkerProfile H) (hodd : Odd n)
    (hzero : ¬ HasDirectPositiveMarkerDefect H) (hsingleton : 0 < actualOrbitCount H 1) :
    IsPGroup 2 H ∧ ∃ a : Fin n, (∀ g : H, g.val a = a) ∧
      (∀ x : Fin n, x ≠ a → ∃ g : H, g.val x ≠ x) := by
  have hsmall : ¬ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2 :=
    fun hp => hzero ⟨hfit,hp⟩
  have hparity := hfit.orbitCount_modEq
  change n % 2 = (actualOrbitCount H 3 + actualOrbitCount H 1) % 2 at hparity
  have hn : n % 2 = 1 := by obtain ⟨r,hr⟩ := hodd; omega
  have h1 : actualOrbitCount H 1 = 1 := by omega
  have h3 : actualOrbitCount H 3 = 0 := by omega
  refine ⟨(hasBinaryOrbitFactors_iff_isPGroup H).mp ?_,exists_uniqueFixedPoint_of_actualOrbitCount_one H h1⟩
  intro o
  rcases hfit o with hb | hm
  · exact hb
  · let : Nonempty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 3} := ⟨⟨o,hm.1⟩⟩
    have hp : 0 < actualOrbitCount H 3 := Nat.card_pos
    omega

end Erdos1162
end M757

section M871
open Equiv Filter
namespace Erdos1162
private theorem contracted_gap_eq_loss {R : ℕ} (p : ↥(profileFiber R false)) :
    (R:ℝ)/2-((p.val.1.1.1.1+p.val.1.2 : ℕ):ℝ) = evenCriticalCentralLoss p.val := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp p.property
  have hmark : p.val.2 = false := by
    cases h : p.val.2 with
    | false => rfl
    | true => cases (hm h)
  simp only [profileRank,lightDegree,hmark,Bool.toNat_false,Nat.add_zero] at hr
  have hreal : (p.val.1.1.2:ℝ) + 2*(p.val.1.1.1.1:ℝ) + 2*(p.val.1.1.1.2:ℝ) +
      4*(p.val.1.2:ℝ) = R := by exact_mod_cast (show
      p.val.1.1.2 + 2*p.val.1.1.1.1 + 2*p.val.1.1.1.2 + 4*p.val.1.2 = R by omega)
  unfold evenCriticalCentralLoss
  push_cast
  linarith only [hreal]

theorem odd_noncanonical_realized_profile_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℕ in atTop,
      subgroupFamilyRatio (2*R+1) (fun H => HasRealizedCriticalProfile (2*R+1) H ∧
        H ∉ Set.range (configurationEmbedding (2*R+1))) ≤ K*(2:ℝ)^(-(1/64:ℝ)*R) := by
  classical
  let A : ℝ := 4
  have hA : 0 ≤ A := by norm_num [A]
  let C : ℝ := A*16*2^97
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨16*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 768,
    eventually_shifted_pow_le_mul_two_rpow 1 2 (by norm_num : (0:ℝ)<1/32)] with R hR hdec
  replace hdec : ((R+1:ℕ):ℝ)^2*(2:ℝ)^(-(1/32:ℝ)*R) ≤ ((1+1:ℕ):ℝ)^2*(2:ℝ)^(-((1/32:ℝ)/2)*R) := by
    have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/32:ℝ)*R))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/32:ℝ)*R/2+-(1/32)*R = -((1/32)/2)*R by ring] at h
  let n := 2*R+1
  let G : ℝ := Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))
  let W := ∑ p ∈ profileFiber R true, profileWeight p
  let loss (p : ↥(profileFiber R true)) := evenCriticalCentralLoss (oddProfileToEven p).val
  let W' := ∑ p : ↥(profileFiber R true), profileWeight p.val * (2:ℝ)^(-loss p)
  have heven := evenProfileWeight_loss_sum_le hR
  have hweight : W' ≤ (2*((R:ℝ)+1))*(2*(2:ℝ)^(-(R:ℝ)/32))*W := by
    have h := odd_profile_weighted_transfer R
      (fun q => (2:ℝ)^(-evenCriticalCentralLoss q.val)) (fun _ => by positivity)
    have heven' : (∑ q : ↥(profileFiber R false), profileWeight q.val *
        (2:ℝ)^(-evenCriticalCentralLoss q.val)) ≤
        2*(2:ℝ)^(-(R:ℝ)/32)*∑ q ∈ profileFiber R false, profileWeight q := by
      rw [← Finset.sum_coe_sort (profileFiber R false) (fun q => profileWeight q * (2:ℝ)^(-evenCriticalCentralLoss q))] at heven
      exact heven
    exact h.trans ((mul_le_mul_of_nonneg_left (heven'.trans
      (mul_le_mul_of_nonneg_left (even_weight_sum_le_odd R) (by positivity))) (by positivity)).trans_eq
        (mul_assoc ..).symm)
  have hR' : n/2 = R := by dsimp [n]; omega
  have hnMod : n %2=1 := by dsimp [n]; omega
  have hε : decide (n %2=1) = true := by simp [hnMod]
  have hbenchmark : subgroupCountBenchmark n = (n.factorial:ℝ)*G*W := by
    rw [← card_configuration_eq_benchmark, hR',hε]
    change (Nat.card (Σ p : ↥(profileFiber R true),
      ProfileLayout true p.val × Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) = _
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := true) (hp := Subtype.property _)]
    change (∑ p : ↥(profileFiber R true), (n.factorial:ℝ)*profileWeight p.val*G) = _
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_coe_sort]
    change (n.factorial:ℝ)*(W*G) = _
    ring
  have hprof (p : ↥(profileFiber R true)) :
      (Nat.card (NoncanonicalProfileProduct p):ℝ) ≤
        (C*((R:ℝ)+1)*G)*(2:ℝ)^(-loss p) := by
    let q := oddProfileToEven p
    have hg : 0 ≤ (R:ℝ)/2-((q.val.1.1.1.1+q.val.1.2 : ℕ):ℝ) := by
      rw [contracted_gap_eq_loss q]
      unfold evenCriticalCentralLoss
      positivity
    have hb := criticalExceptionalRankSum_le R (q.val.1.1.1.1+q.val.1.2) hg
    rw [contracted_gap_eq_loss q] at hb
    have hph : (Nat.card (NoncanonicalProfileProduct p) : ℝ) ≤ Nat.card (NoncanonicalProfileProduct q) := by
      exact_mod_cast card_odd_noncanonical_profile_product_le_even p
    apply (hph.trans ((card_even_noncanonical_profile_product_le q).trans (mul_le_mul_of_nonneg_left hb hA))).trans_eq
    dsimp only [C,G]
    ring
  let P (H : Subgroup (Perm (Fin n))) := HasRealizedCriticalProfile n H ∧
    H ∉ Set.range (configurationEmbedding n)
  have hraw := card_realized_critical_outside_le n
  have hcastRight : Nat.card (Σ p : ↥(profileFiber (n/2) (decide (n %2=1))),
      ProfileLayout (decide (n %2=1)) p.val × NoncanonicalProfileProduct p) =
      Nat.card (Σ p : ↥(profileFiber R true), ProfileLayout true p.val × NoncanonicalProfileProduct p) := by
    rw [hR',hε]
  rw [hcastRight] at hraw
  have hcount : (Nat.card {H // P H}:ℝ) ≤
      (n.factorial:ℝ)*(C*((R:ℝ)+1)*G)*W' := by
    have hcast : (Nat.card {H // P H}:ℝ) ≤
        (Nat.card (Σ p : ↥(profileFiber R true), ProfileLayout true p.val × NoncanonicalProfileProduct p):ℝ) :=
      by exact_mod_cast hraw
    apply hcast.trans
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_prod,Nat.cast_mul]
    simp_rw [card_profileLayout (R := R) (ε := true) (hp := Subtype.property _)]
    calc
      _ ≤ ∑ p : ↥(profileFiber R true), (n.factorial:ℝ)*profileWeight p.val*
          ((C*((R:ℝ)+1)*G)*(2:ℝ)^(-loss p)) := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_left (hprof p)
          (mul_nonneg (by positivity) (profileWeight_pos p.val).le)
      _ = _ := by
        rw [show W' = ∑ p : ↥(profileFiber R true), profileWeight p.val*(2:ℝ)^(-loss p) from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [n]
        ring
  have hratio : subgroupFamilyRatio n P ≤
      (4*C)*((R:ℝ)+1)^2*(2:ℝ)^(-(R:ℝ)/32) := by
    rw [subgroupFamilyRatio]
    apply (div_le_iff₀ (subgroupCountBenchmark_pos n)).mpr
    apply (hcount.trans (mul_le_mul_of_nonneg_left hweight (by positivity))).trans_eq
    rw [hbenchmark]
    ring
  have hdec' : ((R:ℝ)+1)^2*(2:ℝ)^(-(R:ℝ)/32) ≤ 4*(2:ℝ)^(-(1/64:ℝ)*R) := by
    norm_num only [Nat.cast_add,Nat.cast_one,Nat.reduceAdd,Nat.cast_ofNat,one_add_one_eq_two,Nat.reducePow] at hdec
    convert hdec using 1
    congr 2
    ring
  exact hratio.trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdec' (by positivity)).trans_eq (by ring))

end Erdos1162
end M871

section M899
open Equiv MulAction

namespace Erdos1162

private theorem literal_degree_dvd_card {w : ℕ} (U : Subgroup (Perm (Fin w)))
    [IsPretransitive U (Fin w)] (x : Fin w) : w ∣ Nat.card U := by
  have hd := (stabilizer U x).index_dvd_card
  rwa [index_stabilizer_of_transitive, Nat.card_fin] at hd

theorem binary_of_degree_le_two {w : ℕ} (U : Subgroup (Perm (Fin w))) (hw : w ≤ 2) :
    IsPGroup 2 U := by
  have h := U.card_subgroup_dvd_card
  rw [Nat.card_perm, Nat.card_fin] at h
  have hle : Nat.card U ≤ 2 :=
    (Nat.le_of_dvd (Nat.factorial_pos w) h).trans (Nat.factorial_le hw)
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hcases : Nat.card U = 1 ∨ Nat.card U = 2 := by omega
  rcases hcases with hU | hU
  · exact IsPGroup.of_card (n := 0) hU
  · exact IsPGroup.of_card (n := 1) hU

theorem threePoint_eq_alternating_or_top (U : Subgroup (Perm (Fin 3)))
    [IsPretransitive U (Fin 3)] : U = alternatingGroup (Fin 3) ∨ U = ⊤ := by
  by_cases htop : U = ⊤
  · exact Or.inr htop
  left
  have hperm : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm,Nat.card_fin]
    decide
  have hdiv : Nat.card U ∣ 6 := hperm ▸ U.card_subgroup_dvd_card
  have hle : Nat.card U ≤ 6 := Nat.le_of_dvd (by decide) hdiv
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hne6 : Nat.card U ≠ 6 := fun h =>
    htop (Subgroup.eq_top_of_card_eq U (h.trans hperm.symm))
  obtain ⟨k,hk⟩ := literal_degree_dvd_card U (0 : Fin 3)
  have hcard : Nat.card U = 3 := by omega
  apply Perm.eq_alternatingGroup_of_index_eq_two
  have h := U.card_mul_index
  rw [hcard,hperm] at h
  omega

theorem eq_alternatingGroup_or_top_of_not_isPGroup_two (U : Subgroup (Perm (Fin 4)))
    [IsPretransitive U (Fin 4)] (hU : ¬ IsPGroup 2 U) :
    U = alternatingGroup (Fin 4) ∨ U = ⊤ := by
  by_cases htop : U = ⊤
  · exact Or.inr htop
  left
  have hindex := U.card_mul_index
  rw [Nat.card_perm, Nat.card_fin] at hindex
  change Nat.card U * U.index = 24 at hindex
  have hlow := U.one_lt_index_of_ne_top htop
  apply Perm.eq_alternatingGroup_of_index_eq_two
  by_contra! h
  have hlarge : 3 ≤ U.index := by omega
  have hbound := Nat.mul_le_mul_left (Nat.card U) hlarge
  rw [hindex] at hbound
  obtain ⟨k, hk⟩ := literal_degree_dvd_card U (0 : Fin 4)
  have hpos : 0 < Nat.card U := Nat.card_pos
  have hcases : k = 1 ∨ k = 2 := by omega
  apply hU
  apply IsPGroup.of_card_dvd_pow (n := 3)
  rcases hcases with rfl | rfl
  · rw [hk]
    decide +kernel
  · rw [hk]
    decide +kernel

def InducesLocalActionOnOrbit {n w : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ u : Fin w ↪ Fin n, Set.range u = orbit H x ∧ InducesLocalAction H u U

theorem induced_labelled_action_on_orbit {n w : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (e : orbit H x ≃ Fin w) : InducesLocalActionOnOrbit H x (numberedGroup H e) := by
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  refine ⟨u,?_,induced_labelled_actual_orbit H x e⟩
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact (e.symm j).property
  · intro hy
    refine ⟨e ⟨y,hy⟩,?_⟩
    change (e.symm (e ⟨y,hy⟩)).val = y
    rw [Equiv.symm_apply_apply]

theorem small_orbit_marked_classification {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hw : Nat.card (orbit H x) ≤ 4) :
    (∃ w ≤ 4, ∃ U : Subgroup (Perm (Fin w)), IsPGroup 2 U ∧ InducesLocalActionOnOrbit H x U) ∨
    InducesLocalActionOnOrbit H x (alternatingGroup (Fin 3)) ∨
    InducesLocalActionOnOrbit H x (⊤ : Subgroup (Perm (Fin 3))) ∨
    InducesLocalActionOnOrbit H x (alternatingGroup (Fin 4)) ∨
    InducesLocalActionOnOrbit H x (⊤ : Subgroup (Perm (Fin 4))) := by
  rcases (show Nat.card (orbit H x) ≤ 2 ∨ Nat.card (orbit H x) = 3 ∨
    Nat.card (orbit H x) = 4 by omega) with h | h | h
  · let e := Finite.equivFin (orbit H x)
    let U := numberedGroup H e
    exact Or.inl ⟨_,hw,U,binary_of_degree_le_two U h,induced_labelled_action_on_orbit H x e⟩
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 3) := inferInstance
    have hu : InducesLocalActionOnOrbit H x U := induced_labelled_action_on_orbit H x e
    rcases threePoint_eq_alternating_or_top U with hA | hS
    · exact Or.inr (Or.inl (hA ▸ hu))
    · exact Or.inr (Or.inr (Or.inl (hS ▸ hu)))
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 4) := inferInstance
    have hu : InducesLocalActionOnOrbit H x U := induced_labelled_action_on_orbit H x e
    by_cases hb : IsPGroup 2 U
    · exact Or.inl ⟨4,le_rfl,U,hb,hu⟩
    rcases eq_alternatingGroup_or_top_of_not_isPGroup_two U hb with hA | hS
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hA ▸ hu))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hS ▸ hu))))

def HasNaturalSymmetricFourAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ u : Fin 4 ↪ Fin n, InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 4)))

private theorem induced_labelled_index_orbit {n w : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) (e : o.orbit ≃ Fin w) :
    ∃ u : Fin w ↪ Fin n, Set.range u = o.orbit ∧
      InducesLocalAction H u (numberedGroup H e) := by
  revert e
  refine Quotient.ind' (fun x e => ?_) o
  exact induced_labelled_action_on_orbit H x e

private theorem cyclic_three_labelled_image_eq_alternating
    (e : Multiplicative (ZMod 3) ≃ Fin 3) :
    numberedGroup (Multiplicative (ZMod 3)) e = alternatingGroup (Fin 3) := by
  let T := Multiplicative (ZMod 3)
  let U := numberedGroup T e
  let : IsPretransitive U (Fin 3) := inferInstance
  rcases threePoint_eq_alternating_or_top U with hA | hS
  · exact hA
  · exfalso
    have hcard : Nat.card U = 3 :=
      (card_numberedGroup (G := T) (e := e)).trans
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
    rw [hS, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hcard
    contradiction

theorem small_orbit_factor_classification {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) (hw : Nat.card o.orbit ≤ 4) :
    IsPGroup 2 (transitiveConstituent H o) ∨
    IsFullThreePointOrbit o ∨
    (∃ e : Multiplicative (ZMod 3) ≃ o.orbit,
      (MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range.map
        e.permCongrHom.toMonoidHom = transitiveConstituent H o) ∨
    (∃ e : Fin 4 ≃ o.orbit,
      (alternatingGroup (Fin 4)).map e.permCongrHom.toMonoidHom = transitiveConstituent H o) ∨
    (∃ u : Fin 4 ↪ Fin n, Set.range u = o.orbit ∧
      InducesLocalAction H u (⊤ : Subgroup (Perm (Fin 4)))) := by
  rcases (show Nat.card o.orbit ≤ 2 ∨ Nat.card o.orbit = 3 ∨ Nat.card o.orbit = 4
    by omega) with h | h | h
  · let e := Finite.equivFin o.orbit
    let U := numberedGroup H e
    have hU : IsPGroup 2 U := binary_of_degree_le_two U h
    have hback : U.map e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o :=
      map_numberedGroup
    exact Or.inl (hback ▸ hU.map e.symm.permCongrHom.toMonoidHom)
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 3) := inferInstance
    have hback : U.map e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o :=
      map_numberedGroup
    rcases threePoint_eq_alternating_or_top U with hA | hS
    · let c : Multiplicative (ZMod 3) ≃ Fin 3 := Finite.equivFinOfCardEq
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
      refine Or.inr (Or.inr (Or.inl ⟨c.trans e.symm,?_⟩))
      change (MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range.map
        (e.symm.permCongrHom.toMonoidHom.comp c.permCongrHom.toMonoidHom) =
        transitiveConstituent H o
      rw [← Subgroup.map_map, ← MonoidHom.range_comp]
      change (numberedGroup (Multiplicative (ZMod 3)) c).map
        e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o
      rw [cyclic_three_labelled_image_eq_alternating, ← hA, hback]
    · rw [hS, Subgroup.map_top_of_surjective _ e.symm.permCongrHom.surjective] at hback
      exact Or.inr (Or.inl ⟨h,hback.symm⟩)
  · let e := Finite.equivFinOfCardEq h
    let U := numberedGroup H e
    let : IsPretransitive U (Fin 4) := inferInstance
    have hback : U.map e.symm.permCongrHom.toMonoidHom = transitiveConstituent H o :=
      map_numberedGroup
    by_cases hb : IsPGroup 2 U
    · exact Or.inl (hback ▸ hb.map e.symm.permCongrHom.toMonoidHom)
    rcases eq_alternatingGroup_or_top_of_not_isPGroup_two U hb with hA | hS
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm,hA ▸ hback⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hS ▸ induced_labelled_index_orbit H o e))))

end Erdos1162
end M899

section M928
open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

structure QuartetResidualLocalExclusions {w : ℕ} (U : Subgroup (Perm (Fin w)))
    [IsPretransitive U (Fin w)] : Prop where
  noPrimitiveAffine : IsPreprimitive U (Fin w) →
    ∀ M : Subgroup U, M.Normal → M ≠ ⊥ →
      (∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M) → ¬ IsMulCommutative M
  noPairOrTriple : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B), 4 ≤ Nat.card B
  affineFibreQuartet : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B) (M : Subgroup (inducedGroup (stabilizer U B) B)),
    M.Normal → M ≠ ⊥ →
      (∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ M → K = ⊥ ∨ K = M) → IsMulCommutative M →
      ∀ p d : ℕ, p.Prime → Nat.card B = p^d → 4 ≤ Nat.card B → Nat.card B = 4
  noLargeOddPower : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B),
    Nat.card B = 4 → ∀ p d : ℕ, p.Prime → p ≠ 2 → 5 ≤ p^d → ¬ p^d ∣ Nat.card (blockSystem U B)
  noLargeBinaryPower : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B),
    Nat.card B = 4 → ∀ d : ℕ, 3 ≤ d → Nat.card (blockSystem U B) ≠ 2^d
  noTwelveDivisor : ∀ (x : Fin w) (B : Set (Fin w)) (_hB : IsMinimalBlock U x B),
    Nat.card B = 4 → ¬ 12 ∣ Nat.card (blockSystem U B)

private theorem group_nontrivial_of_pretransitive {G X : Type} [Group G] [MulAction G X]
    [IsPretransitive G X] [Nontrivial X] : Nontrivial G := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨g,hg⟩ := exists_smul_eq G x y
  refine ⟨⟨g,1,fun h => hxy ?_⟩⟩
  simpa only [h,one_smul] using hg

theorem has_residual_quartet_orbit_of_marked_action
    {n w c : ℕ} {H : Subgroup (Perm (Fin n))} {U : Subgroup (Perm (Fin w))}
    [ht : IsPretransitive U (Fin w)] (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U)
    (hC : HasOrbitCutoff c H) (hw : 12 ≤ w)
    (hstrict : ¬ HasBoundedSemisimpleCoverAction c H)
    (hprim : ¬ HasBoundedNonabelianPrimitiveAction c H)
    (hblock : ¬ HasBoundedNonabelianMinimalBlockAction c H)
    (hex : QuartetResidualLocalExclusions U) :
    HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H := by
  classical
  let x : Fin w := ⟨0,by omega⟩
  let : Nontrivial (Fin w) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have hwc : w < c := induced_transitive_width_lt_cutoff u x hu ht hC
  have hnp : ¬ IsPreprimitive U (Fin w) := by
    intro hP
    by_cases h12 : w = 12
    · subst w
      exact hstrict ⟨12,hwc,U,primitive_twelve_hasStrictSemisimpleCover U hP,u,hu⟩
    · let : Nontrivial U := group_nontrivial_of_pretransitive (X := Fin w)
      obtain ⟨M,hM,hMne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
      exact hprim ⟨w,by omega,hwc,U,⟨hP,M,hM,hmin,hex.noPrimitiveAffine hP M hM hMne hmin⟩,u,hu⟩
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hnp x
  let hP := hB.isPreprimitive_inducedGroup
  let := hP
  let : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by decide : 1 < 2) hB.two_le_card)
  let : Nontrivial (inducedGroup (stabilizer U B) B) := group_nontrivial_of_pretransitive (X := B)
  obtain ⟨M,hM,hMne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup (inducedGroup (stabilizer U B) B)
  let := hM
  have hcomm : IsMulCommutative M := by
    by_contra hnc
    exact hblock ⟨w,hwc,U,⟨ht,x,B,hB,M,hM,hmin,hnc⟩,u,hu⟩
  let := hcomm
  let y : B := ⟨x,hB.mem⟩
  obtain ⟨p,d,hp,hpd⟩ := primitive_commutative_minimal_normal_degree_prime_power hP y M hMne hmin
  have hr : Nat.card B = 4 := hex.affineFibreQuartet x B hB M hM hMne hmin hcomm p d hp hpd
    (hex.noPairOrTriple x B hB)
  have hprod := hB.card_mul_card_blockSystem
  rw [hr,Nat.card_fin] at hprod
  have hs : 3 ≤ Nat.card (blockSystem U B) := by omega
  have hcounts := quartet_residual_counts_of_not_dvd_twelve hs
    (hex.noLargeOddPower x B hB hr) (hex.noLargeBinaryPower x B hB hr) (hex.noTwelveDivisor x B hB hr)
  exact has_quartet_orbit_of_induced_minimal_block u hu hB hr hcounts

def BoundedQuartetResidualFamily (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff c H ∧ ¬ HasBoundedSemisimpleCoverAction c H ∧
    ¬ HasBoundedNonabelianPrimitiveAction c H ∧ ¬ HasBoundedNonabelianMinimalBlockAction c H ∧
    ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))) (u : Fin w ↪ Fin n) (h : IsPretransitive U (Fin w)),
      letI := h
      12 ≤ w ∧ InducesLocalAction H u U ∧ QuartetResidualLocalExclusions U

theorem bounded_quartet_residual_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (BoundedQuartetResidualFamily c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨K,hK,hrow⟩ := residual_quartet_recurrence hcoarse
  refine ⟨K,hK,hrow.mono fun n hn => (familyRatio_mono n ?_).trans hn⟩
  intro H hH
  obtain ⟨hC,hstrict,hprim,hblock,w,U,u,ht,hw,hu,hex⟩ := hH
  let := ht
  exact has_residual_quartet_orbit_of_marked_action u hu hC hw hstrict hprim hblock hex

end Erdos1162
end M928

noncomputable section M940
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.DirectPacketRecognition

private abbrev TernaryCyclic := Multiplicative (ZMod 3)

private abbrev ternaryRegularAction := (MulAction.toPermHom TernaryCyclic TernaryCyclic).range

private def ternaryRegularEquiv : TernaryCyclic ≃* ternaryRegularAction :=
  MonoidHom.ofInjective (MulAction.toPerm_injective (α := TernaryCyclic) (β := TernaryCyclic))

private abbrev relabelSubgroup {X Y : Type} (e : X ≃ Y) (G : Subgroup (Perm X)) :=
  G.map e.permCongrHom.toMonoidHom

private noncomputable def packetLabels (c t : ℕ) : PacketPoints c t ≃ Fin (3*c+4*t) := by
  classical
  exact Fintype.equivFinOfCardEq (by
    change Fintype.card ((Fin c × ZMod 3) ⊕ (Fin t × Fin 4)) = _
    simp [Nat.mul_comm])

private def p940_packetAction {c t : ℕ} (p : MixedTernaryPacket c t) : PacketPoints c t → PacketPoints c t :=
  fun a => match a with
    | .inl (i,x) => .inl (i,p.1 i*x)
    | .inr (i,x) => .inr (i,(p.2 i).val x)

private theorem packetPerm_on_labels {c t : ℕ} (p : MixedTernaryPacket c t) (a : PacketPoints c t) :
    packetPerm c t p (packetLabels c t a) = packetLabels c t (p940_packetAction p a) := by
  change packetLabels c t ((Equiv.sumCongr
    (Equiv.prodCongrRight fun i => MulAction.toPerm (p.1 i))
    (Equiv.prodCongrRight fun i => (p.2 i).val))
      ((packetLabels c t).symm (packetLabels c t a))) = _
  rw [Equiv.symm_apply_apply]
  rcases a with ⟨i,x⟩ | ⟨i,x⟩ <;> rfl

private theorem exterior_point_not_mem {b v : ℕ} (u : Fin v ↪ Fin (b+v)) (j : Fin b) :
    supportChart u (.inr j) ∉ Set.range u := by
  rintro ⟨i,hi⟩
  rw [← supportChart_inl u i] at hi
  have h : (Sum.inl i : Fin v ⊕ Fin b) = Sum.inr j := (supportChart u).injective hi
  cases h

private theorem mixed_packet_of_restrictions {n b c t : ℕ} (H : Subgroup (Perm (Fin n)))
    (hn : b+(3*c+4*t)=n) (hw : 0 < 3*c+4*t) (u : Fin (3*c+4*t) ↪ Fin n)
    (p : H →* MixedTernaryPacket c t)
    (hact : ∀ (h : H) i, h.val (u i) = u (packetPerm c t (p h) i))
    (hc : ∀ i : Fin c, Function.Surjective (fun h => (p h).1 i))
    (ht : ∀ i : Fin t, Function.Surjective (fun h => (p h).2 i))
    {F : Type} [Group F] (hF : IsPGroup 2 F) {g : ℕ}
    (r : H →* F × (Fin g → Perm (Fin 3)))
    (hr : ∀ i : Fin g, Function.Surjective (fun h => (r h).2 i))
    (hfix : ∀ h : H, r h = 1 ↔ ∀ x ∉ Set.range u, h.val x = x) :
    HasDirectMixedPacketOrbits H := by
  classical
  subst n
  let L := (packetPerm c t).range
  let lp (h : H) : L := (packetPerm c t).rangeRestrict (p h)
  have lift (h : H) : ∃ k : Perm (Fin b), supportAction u L (k,lp h) = h.val :=
    exists_supportAction u L h.val (lp h) (hact h)
  let ext (h : H) := (lift h).choose
  let s := supportChart u
  have hext (h : H) (j : Fin b) : h.val (s (.inr j)) = s (.inr (ext h j)) := by
    rw [← (lift h).choose_spec]
    exact supportAction_apply_exterior u L (ext h,lp h) j
  let φ : H →* Perm (Fin b) := {
    toFun := ext
    map_one' := by
      apply Equiv.ext
      intro j
      apply Sum.inr.inj (α := Fin (3*c+4*t))
      apply s.injective
      exact (hext 1 j).symm
    map_mul' x y := by
      apply Equiv.ext
      intro j
      apply Sum.inr.inj (α := Fin (3*c+4*t))
      apply s.injective
      change s (.inr (ext (x*y) j)) = s (.inr (ext x (ext y j)))
      calc
        _ = (x*y).val (s (.inr j)) := (hext (x*y) j).symm
        _ = x.val (y.val (s (.inr j))) := rfl
        _ = x.val (s (.inr (ext y j))) := congrArg x.val (hext y j)
        _ = _ := hext x (ext y j) }
  have exterior_fixed (h : H) : φ h = 1 ↔ ∀ x ∉ Set.range u, h.val x = x := by
    constructor
    · intro hh x hx
      obtain ⟨i|j,rfl⟩ := s.surjective x
      · exact (hx ⟨i,rfl⟩).elim
      · change ext h = 1 at hh
        rw [hext,hh,Perm.one_apply]
    · intro hh
      apply Equiv.ext
      intro j
      change ext h j = j
      apply Sum.inr.inj (α := Fin (3*c+4*t))
      apply s.injective
      exact (hext h j).symm.trans (hh _ (exterior_point_not_mem u j))
  let J := φ.range
  let π : H →* J := φ.rangeRestrict
  have hs : Function.Surjective π := φ.rangeRestrict_surjective
  have hker : π.ker = r.ker := by
    ext h
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    have hπ : π h = 1 ↔ φ h = 1 :=
      ⟨congrArg Subtype.val,fun he => Subtype.ext he⟩
    rw [hπ,exterior_fixed,hfix]
  let q : J →* F × (Fin g → Perm (Fin 3)) := π.liftOfSurjective hs ⟨r,hker.le⟩
  have hq (h : H) : q (π h) = r h := by
    simp only [q,MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply]
  have hq_inj : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    apply bot_unique
    intro x hx
    obtain ⟨h,rfl⟩ := hs x
    apply Subgroup.mem_bot.mpr
    have hh : h ∈ r.ker := MonoidHom.mem_ker.mpr ((hq h).symm.trans (MonoidHom.mem_ker.mp hx))
    rw [← hker] at hh
    exact MonoidHom.mem_ker.mp hh
  have hJ : BinaryTripleExterior J := ⟨F,inferInstance,hF,g,q,hq_inj,fun i σ => by
    obtain ⟨h,hh⟩ := hr i σ
    exact ⟨π h,by simpa only [hq] using hh⟩⟩
  let m := π.prod p
  have hm : (placePacket u J).comp m = H.subtype := by
    apply MonoidHom.ext
    intro h
    exact (lift h).choose_spec
  refine ⟨b,c,t,rfl,hw,u,J,hJ,m.range,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨h,rfl⟩ := hs j
    exact ⟨m.rangeRestrict h,rfl⟩
  · intro i x
    obtain ⟨h,rfl⟩ := hc i x
    exact ⟨m.rangeRestrict h,rfl⟩
  · intro i x
    obtain ⟨h,rfl⟩ := ht i x
    exact ⟨m.rangeRestrict h,rfl⟩
  · rw [← MonoidHom.range_comp,hm,Subgroup.range_subtype]

def CyclicOrbit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) : Prop :=
  ∃ e : Multiplicative (ZMod 3) ≃ o.orbit,
    ((MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range.map
      e.permCongrHom.toMonoidHom) = transitiveConstituent H o

def AlternatingOrbit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) : Prop :=
  ∃ e : Fin 4 ≃ o.orbit,
    (alternatingGroup (Fin 4)).map e.permCongrHom.toMonoidHom = transitiveConstituent H o

private theorem cyclic_alternating_disjoint {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) (hc : CyclicOrbit H o) (ha : AlternatingOrbit H o) :
    False := by
  obtain ⟨c,_⟩ := hc
  obtain ⟨a,_⟩ := ha
  have h := (Nat.card_congr c).trans (Nat.card_congr a).symm
  rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,Nat.card_fin] at h
  exact (by decide : ¬ (3 : ℕ) = 4) h

private def localChartEquiv {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) :
    P ≃* transitiveConstituent H o :=
  (P.equivMapOfInjective e.permCongrHom.toMonoidHom e.permCongrHom.injective).trans
    (MulEquiv.subgroupCongr he)

private def chartedProjection {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) : H →* P :=
  (localChartEquiv H o e P he).symm.toMonoidHom.comp (toTransitiveConstituent H o)

private theorem chartedProjection_apply {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) (h : H) (x : Y) :
    h.val (e x).val = (e ((chartedProjection H o e P he h).val x)).val := by
  let E := localChartEquiv H o e P he
  have hp : e.permCongr (chartedProjection H o e P he h).val =
      (toTransitiveConstituent H o h).val := congrArg Subtype.val (E.apply_symm_apply (toTransitiveConstituent H o h))
  have hx := congrArg (fun g : Perm o.orbit => (g (e x)).val) hp
  change (e.permCongr (chartedProjection H o e P he h).val (e x)).val = h.val (e x).val at hx
  simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using hx.symm

private theorem chartedProjection_surjective {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) :
    Function.Surjective (chartedProjection H o e P he) :=
  (localChartEquiv H o e P he).symm.surjective.comp (toTransitiveConstituent_surjective o)

def Covered {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : orbitRel.Quotient H (Fin n),
    IsPGroup 2 (transitiveConstituent H o) ∨
      IsFullThreePointOrbit o ∨
      CyclicOrbit H o ∨ AlternatingOrbit H o

theorem fits_or_hasMixedPacketOrbits {n : ℕ} (H : Subgroup (Perm (Fin n))) (hcover : Covered H) :
    FitsDirectMarkerProfile H ∨ HasDirectMixedPacketOrbits H := by
  classical
  by_cases hnone : ∀ o, ¬ CyclicOrbit H o ∧ ¬ AlternatingOrbit H o
  · left
    intro o
    rcases hcover o with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((hnone o).1 h).elim
    · exact ((hnone o).2 h).elim
  right
  let O := orbitRel.Quotient H (Fin n)
  let image (o : O) := transitiveConstituent H o
  let C := {o : O // CyclicOrbit H o}
  let A := {o : O // AlternatingOrbit H o}
  let B := {o : O // ¬ CyclicOrbit H o ∧ ¬ AlternatingOrbit H o ∧ IsPGroup 2 (image o)}
  let M := {o : O // ¬ CyclicOrbit H o ∧ ¬ AlternatingOrbit H o ∧ ¬ IsPGroup 2 (image o)}
  let c := Nat.card C
  let t := Nat.card A
  let g := Nat.card M
  let ci : Fin c ≃ C := (Finite.equivFin C).symm
  let ai : Fin t ≃ A := (Finite.equivFin A).symm
  let mi : Fin g ≃ M := (Finite.equivFin M).symm
  have hw : 0 < 3*c+4*t := by
    by_contra! hz
    apply hnone
    intro o
    constructor
    · intro ho
      let : Nonempty C := ⟨⟨o,ho⟩⟩
      have hp : 0 < c := Nat.card_pos
      omega
    · intro ho
      let : Nonempty A := ⟨⟨o,ho⟩⟩
      have hp : 0 < t := Nat.card_pos
      omega
  have hmarker (o : M) :
      ∃ e : Fin 3 ≃ o.val.orbit, relabelSubgroup e (symmetricBlock 3) = image o.val := by
    rcases hcover o.val with h | h | h | h
    · exact (o.property.2.2 h).elim
    · exact (isFullThreePointOrbit_iff_relabel o.val).mp h
    · exact (o.property.1 h).elim
    · exact (o.property.2.1 h).elim
  choose ce hce using fun i : Fin c => (ci i).property
  choose ae hae using fun i : Fin t => (ai i).property
  choose me hme using fun i : Fin g => hmarker (mi i)
  let label (x : Fin n) : O := Quotient.mk'' x
  let points : PacketPoints c t → Fin n
    | .inl (i,x) => (ce i x).val
    | .inr (i,x) => (ae i x).val
  have pointC (i : Fin c) (x : TernaryCyclic) : label (points (.inl (i,x))) = (ci i).val :=
    MulAction.orbitRel.Quotient.mem_orbit.mp (ce i x).property
  have pointA (i : Fin t) (x : Fin 4) : label (points (.inr (i,x))) = (ai i).val :=
    MulAction.orbitRel.Quotient.mem_orbit.mp (ae i x).property
  have hpoints : Function.Injective points := by
    rintro (⟨i,x⟩ | ⟨i,x⟩) (⟨j,y⟩ | ⟨j,y⟩) he
    · have hij := (pointC i x).symm.trans ((congrArg label he).trans (pointC j y))
      obtain rfl : i = j := ci.injective (Subtype.ext hij)
      have hxy : x = y := (ce i).injective (Subtype.ext he)
      exact congrArg (fun z => Sum.inl (i,z)) hxy
    · have hij := (pointC i x).symm.trans ((congrArg label he).trans (pointA j y))
      have ha : AlternatingOrbit H (ci i).val := by rw [hij]; exact (ai j).property
      exact (cyclic_alternating_disjoint H _ (ci i).property ha).elim
    · have hij := (pointC j y).symm.trans ((congrArg label he.symm).trans (pointA i x))
      have ha : AlternatingOrbit H (ci j).val := by rw [hij]; exact (ai i).property
      exact (cyclic_alternating_disjoint H _ (ci j).property ha).elim
    · have hij := (pointA i x).symm.trans ((congrArg label he).trans (pointA j y))
      obtain rfl : i = j := ai.injective (Subtype.ext hij)
      have hxy : x = y := (ae i).injective (Subtype.ext he)
      exact congrArg (fun z => Sum.inr (i,z)) hxy
  let E := packetLabels c t
  let u : Fin (3*c+4*t) ↪ Fin n := E.symm.toEmbedding.trans ⟨points,hpoints⟩
  have hRange (x : Fin n) : x ∈ Set.range u ↔ CyclicOrbit H (label x) ∨ AlternatingOrbit H (label x) := by
    constructor
    · rintro ⟨j,rfl⟩
      change CyclicOrbit H (label (points (E.symm j))) ∨ AlternatingOrbit H (label (points (E.symm j)))
      rcases hj : E.symm j with ⟨i,y⟩ | ⟨i,y⟩
      · exact Or.inl (by rw [pointC]; exact (ci i).property)
      · exact Or.inr (by rw [pointA]; exact (ai i).property)
    · rintro (hx | hx)
      · let i := ci.symm ⟨label x,hx⟩
        have hi : (ci i).val = label x := congrArg Subtype.val (ci.apply_symm_apply ⟨label x,hx⟩)
        let y : (ci i).val.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr hi.symm⟩
        obtain ⟨z,hz⟩ := (ce i).surjective y
        refine ⟨E (.inl (i,z)),?_⟩
        change points (E.symm (E (.inl (i,z)))) = x
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val hz
      · let i := ai.symm ⟨label x,hx⟩
        have hi : (ai i).val = label x := congrArg Subtype.val (ai.apply_symm_apply ⟨label x,hx⟩)
        let y : (ai i).val.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr hi.symm⟩
        obtain ⟨z,hz⟩ := (ae i).surjective y
        refine ⟨E (.inr (i,z)),?_⟩
        change points (E.symm (E (.inr (i,z)))) = x
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val hz
  have outside (o : O) (hc : ¬ CyclicOrbit H o) (ha : ¬ AlternatingOrbit H o) (x : o.orbit) :
      x.val ∉ Set.range u := by
    intro hx
    have h := (hRange x.val).mp hx
    have he : label x.val = o := MulAction.orbitRel.Quotient.mem_orbit.mp x.property
    rw [he] at h
    exact h.elim hc ha
  let pC (i : Fin c) : H →* TernaryCyclic :=
    ternaryRegularEquiv.symm.toMonoidHom.comp
      (chartedProjection H (ci i).val (ce i) ternaryRegularAction (hce i))
  let pA (i : Fin t) : H →* alternatingGroup (Fin 4) :=
    chartedProjection H (ai i).val (ae i) (alternatingGroup (Fin 4)) (hae i)
  let p : H →* MixedTernaryPacket c t := (MonoidHom.pi pC).prod (MonoidHom.pi pA)
  have hc (i : Fin c) : Function.Surjective (fun h => (p h).1 i) :=
    ternaryRegularEquiv.symm.surjective.comp
      (chartedProjection_surjective H (ci i).val (ce i) _ (hce i))
  have ha (i : Fin t) : Function.Surjective (fun h => (p h).2 i) :=
    chartedProjection_surjective H (ai i).val (ae i) _ (hae i)
  have hact (h : H) (j : Fin (3*c+4*t)) :
      h.val (u j) = u (packetPerm c t (p h) j) := by
    obtain ⟨z,rfl⟩ := E.surjective j
    rw [packetPerm_on_labels]
    change h.val (points (E.symm (E z))) = points (E.symm (E (p940_packetAction (p h) z)))
    simp only [Equiv.symm_apply_apply]
    rcases z with ⟨i,x⟩ | ⟨i,x⟩
    · have he : MulAction.toPerm (pC i h) =
          (chartedProjection H (ci i).val (ce i) ternaryRegularAction (hce i) h).val :=
        congrArg Subtype.val (ternaryRegularEquiv.apply_symm_apply _)
      have hlocal := chartedProjection_apply H (ci i).val (ce i) ternaryRegularAction (hce i) h x
      change h.val (ce i x).val = (ce i (pC i h*x)).val
      rw [← he] at hlocal
      exact hlocal
    · exact chartedProjection_apply H (ai i).val (ae i) (alternatingGroup (Fin 4)) (hae i) h x
  let : Fintype B := Fintype.ofFinite B
  let F := (i : B) → image i.val
  have hF : IsPGroup 2 F := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    choose d hd using fun i : B => (i.property.2.2).exists_card_eq
    apply IsPGroup.iff_card.mpr
    refine ⟨∑ i, d i,?_⟩
    rw [Nat.card_pi]
    simp_rw [hd]
    rw [Finset.prod_pow_eq_pow_sum]
  let rB : H →* F := MonoidHom.pi fun i : B => toTransitiveConstituent H i.val
  let rM (i : Fin g) : H →* Perm (Fin 3) := (symmetricBlock 3).subtype.comp
    (chartedProjection H (mi i).val (me i) (symmetricBlock 3) (hme i))
  let r : H →* F × (Fin g → Perm (Fin 3)) := rB.prod (MonoidHom.pi rM)
  have hr (i : Fin g) : Function.Surjective (fun h => (r h).2 i) := by
    intro σ
    obtain ⟨h,hh⟩ := chartedProjection_surjective H (mi i).val (me i) (symmetricBlock 3) (hme i)
      ⟨σ,Subgroup.mem_top σ⟩
    exact ⟨h,congrArg Subtype.val hh⟩
  have hfix (h : H) : r h = 1 ↔ ∀ x ∉ Set.range u, h.val x = x := by
    constructor
    · intro he x hx
      let o := label x
      have hnC : ¬ CyclicOrbit H o := fun hh => hx ((hRange x).mpr (Or.inl hh))
      have hnA : ¬ AlternatingOrbit H o := fun hh => hx ((hRange x).mpr (Or.inr hh))
      by_cases hb : IsPGroup 2 (image o)
      · let i : B := ⟨o,hnC,hnA,hb⟩
        let y : o.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
        exact congrArg (fun f : F × (Fin g → Perm (Fin 3)) => ((f.1 i).val y).val) he
      · let j : M := ⟨o,hnC,hnA,hb⟩
        obtain ⟨i,hi⟩ := mi.surjective j
        have hlabel : (mi i).val = label x := congrArg Subtype.val hi
        let y : (mi i).val.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr hlabel.symm⟩
        obtain ⟨z,hz⟩ := (me i).surjective y
        have hp : rM i h = 1 := congrArg (fun f : F × (Fin g → Perm (Fin 3)) => f.2 i) he
        have hlocal := chartedProjection_apply H (mi i).val (me i) (symmetricBlock 3) (hme i) h z
        change h.val (me i z).val = (me i ((rM i h) z)).val at hlocal
        rw [hp,Perm.one_apply,hz] at hlocal
        exact hlocal
    · intro he
      apply Prod.ext <;> funext i
      · apply Subtype.ext
        apply Equiv.ext
        intro y
        apply Subtype.ext
        exact he y.val (outside i.val i.property.1 i.property.2.1 y)
      · apply Equiv.ext
        intro z
        apply (me i).injective
        apply Subtype.ext
        have hlocal := chartedProjection_apply H (mi i).val (me i) (symmetricBlock 3) (hme i) h z
        exact hlocal.symm.trans (he _ (outside (mi i).val (mi i).property.1 (mi i).property.2.1 (me i z)))
  have huv : 3*c+4*t ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u u.injective
  exact mixed_packet_of_restrictions H (show (n-(3*c+4*t))+(3*c+4*t)=n by omega)
    hw u p hact hc ha hF r hr hfix

end Erdos1162.DirectPacketRecognition
end M940

section M129
namespace Erdos1162

open Equiv MulAction WreathProduct
open scoped Pointwise

theorem original_block_weighted_top_comparison {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) :
    ∃ (L : Subgroup (Perm (Fin (Nat.card (blockSystem U B))))) (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ b (J : Subgroup (Perm (Fin b))), (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        C*((b+1:ℕ):ℝ)^k*(2:ℝ)^(((Nat.card (blockSystem U B):ℝ)/2)*affineWreathOrderBudget (Nat.card (inducedGroup (stabilizer U B) B))*b)*
        Nat.card (OrbitQuotientMap J L) := by
  classical
  let : Fintype (blockSystem U B) := Fintype.ofFinite _
  let Q := inducedGroup U (blockSystem U B)
  let t := Classical.arbitrary (Transversal U hB.canonicalLabelling.baseLabel)
  let ρ : U →* WreathProduct (inducedGroup (stabilizer U B) B) Q (blockSystem U B) :=
    hB.canonicalLabelling.imprimitiveEmbedding t
  have hρ : Function.Injective ρ := hB.canonicalLabelling.imprimitiveEmbedding_injective t
  have htop : Function.Surjective (rightHom.comp ρ) := toInducedGroup_surjective
  let : IsPretransitive Q (blockSystem U B) := inferInstance
  have hfull := hB.canonicalLabelling.surjectiveOnBlockStabilizers_imprimitiveEmbedding t
  obtain ⟨q,r,hr,seeds,hseed⟩ := exists_cycle_cover_of_pretransitive (Q := Q) hB.two_le_card_blockSystem
  obtain ⟨g,hg⟩ := htop q
  change (ρ g).right = q at hg
  have hcover (i : (blockSystem U B)) : ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i := by
    rw [hg]
    exact hseed i
  obtain ⟨C,k,hC,hcount⟩ := weighted_wreath_top_comparison_of_cycle_cover ρ hρ htop hfull g seeds hcover
  let label := Finite.equivFin (blockSystem U B)
  let f : Q →* Perm (Fin (Nat.card (blockSystem U B))) := label.permCongrHom.toMonoidHom.comp Q.subtype
  have hf : Function.Injective f := label.permCongrHom.injective.comp Q.subtype_injective
  refine ⟨f.range,C,k,hC,fun b J => ?_⟩
  have h := hcount b J
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hr' : (r:ℝ) ≤ (Nat.card (blockSystem U B):ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr (by
    exact_mod_cast (show r*2 ≤ Nat.card (blockSystem U B) by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr'
    (affineWreathOrderBudget_nonneg _)) (Nat.cast_nonneg _)

end Erdos1162
end M129

section M202
namespace Erdos1162.ExtraspecialBinaryModule

def unitDerivedBits (k a : Fin 15) : ℕ := (axisCodeCount k).log2 - (axisCodeCount a).log2

def unitCenterBits (d : ℕ) : ℕ := min 4 (8 - d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem unitAxisCheck (k a : Fin 15) :
    moduleMask a ||| moduleMask k = moduleMask k →
    let d := unitDerivedBits k a
    let z := unitCenterBits d
    let dt := d - 1
    let zt := unitCenterBits dt
    ((k = 14 ∧ (a = 0 ∨ a = 1)) ∨
      (axisCodeCount k ≤ axisCodeCount a * 2^d ∧
      (carryFixedCodes k a).length * (axisTrivialCentralWords k a).length ≤ axisCodeCount a * 2^z ∧
      d + z ≤ 8 ∧ z ≤ 4)) ∧
    (axisCodeCount k ≤ 2 * axisCodeCount a * 2^dt ∧
      ((carryFixedCodes k a).length * (axisTrivialWords k a).length ≤ 2 * axisCodeCount a * 2^zt ∨
        4 * axisCodeCount k ≤ axisCodeCount a * 2^zt) ∧
      dt + zt ≤ 8 ∧ zt ≤ 4) := by
  revert k a
  decide +kernel

theorem fullMask_fourteen : ∀ v : BitVec 8, inMask (moduleMask 14) v = true := by
  have h : ∀ v : Fin 256, inMask (moduleMask 14) (BitVec.ofFin v) = true := by
    decide +kernel
  intro v
  simpa using h v.toFin

end Erdos1162.ExtraspecialBinaryModule
end M202

section M243
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock TreeSylowEight BinaryPermutationGeneration

def properF_centralTop : finBlock :=
  ⟨action (word 120), (mem_actionWords 120).mp (by decide +kernel)⟩

private theorem centralWord_commutes (w : Fin 128) :
    blockWordMask.testBit w.val = true → product w 120 = product 120 w := by
  revert w
  decide +kernel

theorem properF_centralTop_mem_center : properF_centralTop ∈ Subgroup.center finBlock := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨w, hw, he⟩ := mem_finBlock_iff_exists_masked_word.mp g.property
  apply Subtype.ext
  change g.val * action (word 120) = action (word 120) * g.val
  rw [he, ←map_mul, ←map_mul, ←word_product, ←word_product, centralWord_commutes w hw]

private def properFBodyRow (a : Fin 15) : Fin 15 := if a = 0 then 9 else 13

private def properFCostRow (a : Fin 15) : Fin 15 := if a = 0 then 8 else 9

private def properFFixedCodes (a : Fin 15) : List (Fin 256) :=
  (List.finRange 256).filter fun x =>
    inMask (moduleMask a) (actWord 120 (BitVec.ofFin x) ^^^ BitVec.ofFin x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem properF_data_check (a : Fin 15) (ha : a = 0 ∨ a = 1) :
    let b := properFBodyRow a
    let c := properFCostRow a
    moduleMask a ||| moduleMask c = moduleMask c ∧
    (actionWords.all fun w => (moduleBasis c).all fun x =>
      inMask (moduleMask c) (actWord w x)) = true ∧
    ((List.finRange 256).all fun x => inMask (moduleMask c)
      (actWord 120 (BitVec.ofFin x) ^^^ BitVec.ofFin x)) = true ∧
    (actionWords.all fun w => (moduleBasis b).all fun x =>
      inMask (moduleMask c) (actWord w x ^^^ x)) = true ∧
    axisCodeCount c ≤ axisCodeCount a * 16 ∧
    (properFFixedCodes a).length * (axisTrivialWords b a).length ≤ axisCodeCount a * 16 := by
  revert a
  decide +kernel

private theorem vector_word_shift {g : finBlock} {w : Fin 128}
    (hg : g.val = action (word w)) (x : BitVec 8) :
    vector (actWord w x) = shift g⁻¹ (vector x) := by
  funext i
  rw [vector_actWord, shift_apply, inv_inv]
  change vector x (action (word w) i) = vector x (g.val i)
  rw [hg]

private theorem p243_row_mem_iff (i : Fin 15) (x : BitVec 8) :
    vector x ∈ submoduleOfCodes (moduleBasis i) ↔ inMask (moduleMask i) x = true :=
  (mem_submoduleOfCodes _ x).trans (inMask_span x _).symm

private theorem p243_card_of_row {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 15}
    (ha : ∀ x, vector x ∈ M ↔ inMask (moduleMask a) x = true) :
    Nat.card M = axisCodeCount a :=
  card_of_codedSpan M (moduleBasis a) (axis_codedSpan_nodup a).1
    (fun x => (ha x).trans (inMask_span x _))

private theorem card_fixed_z_le (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (a : Fin 15)
    (ha : ∀ x, vector x ∈ A ↔ inMask (moduleMask a) x = true) :
    Nat.card {v : Fin 8 → ZMod 2 // shift properF_centralTop⁻¹ v + v ∈ A} ≤
      (properFFixedCodes a).length := by
  classical
  let e := Equiv.ofBijective vector ⟨vector_injective, vector_surjective⟩
  let f (v : {v : Fin 8 → ZMod 2 // shift properF_centralTop⁻¹ v + v ∈ A}) :
      {x : Fin 256 // x ∈ properFFixedCodes a} := by
    let x := e.symm v.val
    refine ⟨x.toFin, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩⟩
    change inMask (moduleMask a) (actWord 120 (BitVec.ofFin x.toFin) ^^^ BitVec.ofFin x.toFin) =
      true
    rw [BitVec.ofFin_toFin]
    apply (ha _).mp
    rw [vector_word_difference (g := properF_centralTop) rfl]
    have hv : vector x = v.val := e.apply_symm_apply v.val
    rw [hv]
    exact v.property
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply e.symm.injective
    have he : (e.symm v.val).toFin = (e.symm w.val).toFin := congrArg (fun y => y.val) h
    exact congrArg BitVec.ofFin he
  exact card_code_list _ f hf

theorem exists_fullProperF_axis_data (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (a : Fin 15)
    (ha : a = 0 ∨ a = 1) (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    ∃ B C : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Stable finBlock C ∧ A ≤ C ∧
      (∀ v, shift properF_centralTop⁻¹ v + v ∈ C) ∧
      (∀ g : finBlock, ∀ v ∈ B, shift g⁻¹ v + v ∈ C) ∧
      Nat.card C ≤ Nat.card A * 16 ∧
      Nat.card {v : Fin 8 → ZMod 2 // shift properF_centralTop⁻¹ v + v ∈ A} *
        Nat.card {g : finBlock // topAxis B A g} ≤ Nat.card A * 16 := by
  let b := properFBodyRow a
  let c := properFCostRow a
  let B := submoduleOfCodes (moduleBasis b)
  let C := submoduleOfCodes (moduleBasis c)
  obtain ⟨hac, hstable, hcentral, hbody, hcost, hfixed⟩ := properF_data_check a ha
  have hc (x : BitVec 8) : vector x ∈ C ↔ inMask (moduleMask c) x = true := p243_row_mem_iff c x
  have hb (x : BitVec 8) : vector x ∈ B ↔ inMask (moduleMask b) x = true := p243_row_mem_iff b x
  refine ⟨B, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g v hv
    obtain ⟨w, hw, hg⟩ := mem_finBlock_iff_exists_masked_word.mp (g⁻¹ : finBlock).property
    have hw' : w ∈ actionWords := List.mem_filter.mpr ⟨List.mem_finRange _, hw⟩
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    apply linearMap_codedSpan_mem C (shift g) (moduleBasis c) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hstable w hw') y hy
    have he := vector_word_shift hg y
    rw [inv_inv] at he
    rw [← he]
    exact (hc _).mpr hs
  · intro v hv
    obtain ⟨x, rfl⟩ := vector_surjective v
    exact (hc _).mpr (mask_transfer hac ((hA x).mp hv))
  · intro v
    obtain ⟨x, rfl⟩ := vector_surjective v
    rw [← vector_word_difference (g := properF_centralTop) rfl]
    apply (hc _).mpr
    simpa only [BitVec.ofFin_toFin] using
      List.all_eq_true.mp hcentral x.toFin (List.mem_finRange _)
  · intro g v hv
    obtain ⟨w, hw, hg⟩ := mem_finBlock_iff_exists_masked_word.mp g.property
    have hw' : w ∈ actionWords := List.mem_filter.mpr ⟨List.mem_finRange _, hw⟩
    obtain ⟨x, hx⟩ := vector_surjective v
    rw [← hx] at hv ⊢
    let D : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := shift g⁻¹ + LinearMap.id
    change D (vector x) ∈ C
    apply linearMap_codedSpan_mem C D (moduleBasis b) _ x ((mem_submoduleOfCodes _ _).mp hv)
    intro y hy
    have h := List.all_eq_true.mp (List.all_eq_true.mp hbody w hw') y hy
    change shift g⁻¹ (vector y) + vector y ∈ C
    rw [← vector_word_difference hg]
    exact (hc _).mpr h
  · rw [p243_card_of_row hc, p243_card_of_row hA]
    exact hcost
  · rw [p243_card_of_row hA]
    exact (Nat.mul_le_mul (card_fixed_z_le A a hA) (top_axis_le hb hA)).trans hfixed

end Erdos1162.ExtraspecialBinaryModule
end M243

section M245
namespace Erdos1162.BinaryHighTop

open Equiv TreeSylowEight ExtraspecialBinaryModule

def RankFivePair (m : Mask) (k : Fin 15) : Prop :=
  (m = 260215927645423530883757052741940396995 ∧ (k = 5 ∨ k = 13)) ∨
    (m = 338953159128644469015403805423079260415 ∧ k = 9)

instance (m : Mask) (k : Fin 15) : Decidable (RankFivePair m k) := by
  unfold RankFivePair
  infer_instance

def derivedMask (m : Mask) : Mask :=
  if m == 260215927645423530883757052741940396995 then
    1329228075014292035354524727149330433 else 86399824875850095165929402499669688385

def topWords (m : Mask) : List (Fin 128) :=
  (List.finRange 128).filter fun w => m.getLsbD w.val

theorem mem_topWords (m : Mask) (w : Fin 128) :
    w ∈ topWords m ↔ m.getLsbD w.val = true := by simp [topWords]

def kernelRowTest (m : Mask) (k : Fin 15) : Bool :=
  (topWords m).all fun w => (moduleBasis k).all fun a =>
    inMask (moduleMask k) (actWord w a) &&
      inMask (augmentationMask k) (actWord w a ^^^ a)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem rankFivePairCheck (m : Mask)
    (hm : m ∈ [259512229402444357352478392854987422915,
      260215927645423530883757052741940396995,338953159128644469015403805423079260415,
      340282366920938463463374607431768211455]) (k : Fin 15)
    (hsize : axisCodeCount k = 4 * axisAugmentationCount k) (htest : kernelRowTest m k = true) :
    RankFivePair m k := by
  let data : List Mask := [259512229402444357352478392854987422915,
    260215927645423530883757052741940396995,338953159128644469015403805423079260415,
    340282366920938463463374607431768211455]
  have hc : (data.all fun m => decide (∀ k : Fin 15, axisCodeCount k = 4 * axisAugmentationCount k →
      kernelRowTest m k = true → RankFivePair m k)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hc m hm)) k hsize htest

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem extraspecial_head_le_two_check (k : Fin 15) : axisCodeCount k ≤ 4 * axisAugmentationCount k := by
  revert k
  decide +kernel

end Erdos1162.BinaryHighTop
end M245

section M256
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialBinaryModule TreeSylowEight BinaryPermutationGeneration

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

theorem abelianization_pow_two_of_extraspecial_top_of_proper_rank_five
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    ∀ a : Group.Abelianization U, a^2 = 1 := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDker : D ≤ K := relativeBurnsideDenominator_le K
  let M := F.normalSpace K le_rfl
  let A := binaryAugmentation ExtraspecialBlock.finBlock M
  have hD : D = K ⊓ commutator U :=
    F.extraspecial_relativeDenominator_ker_eq_inf_commutator hU htop hrank N hN hfive
  have hA : F.normalSpace D hDker = A := by
    change F.normalSpace D hDker = binaryAugmentation ExtraspecialBlock.finBlock M
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hstable : Stable ExtraspecialBlock.finBlock M := by
    rw [← htop]
    exact F.normalSpace_stable K le_rfl
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have hKrank := (F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive).2.1
  rw [inf_eq_right.mpr hK] at hKrank
  have hcard : Nat.card M = 4 * Nat.card A := by
    change Nat.card (F.normalSpace K le_rfl) = _
    rw [← hA,F.card_normalSpace_eq,F.card_normalSpace_eq]
    have hc := D.relIndex_mul_card (K := K)
    rw [inf_eq_left.mpr hDker] at hc
    change (relativeBurnsideDenominator K).relIndex K * Nat.card D = Nat.card K at hc
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hKrank] at hc
    exact hc.symm
  obtain ⟨row,hrow,hM,hAug⟩ := exists_headTwoMasks M hstable hcard
  have hgen_mem (i : Fin 4) : action (word (carryGenerator i)) ∈ F.blockPerm.range := by
    rw [htop,← closure_carryGenerator_actions_eq_finBlock]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  choose u hu using hgen_mem
  have hgen : Subgroup.closure (Set.range fun i : Fin 4 => F.blockPerm (u i)) = F.blockPerm.range := by
    rw [show (fun i => F.blockPerm (u i)) = (fun i => action (word (carryGenerator i))) from funext hu,
      closure_carryGenerator_actions_eq_finBlock,htop]
  let x : Fin 4 → Fin 8 → ZMod 2 := fun i => F.displacement (u i)
  have hs (i : Fin 4) : carryMaskMem row.1 (carryOffsets (squareLetters i) x) := by
    apply (carryMaskMem_iff hM).mpr
    rw [← F.bits_carrySquare u hu]
    exact ⟨⟨(u i)^2,F.top_square_mem_ker u hu i⟩,rfl⟩
  have hr (r : Fin 11) : carryMaskMem row.2 (carryOffsets (carryRelator r) x) := by
    apply (carryMaskMem_iff hAug).mpr
    change carryOffsets (carryRelator r) x ∈ A
    rw [← hA,← F.bits_carryRelator u hu]
    let a := evalCarryLetters u (carryRelator r)
    have ha : a ∈ D := by
      rw [hD]
      exact ⟨F.carryRelator_mem_ker u hu r,evalCarryLetters_derived_mem_commutator u (extraspecialRelator r)⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  apply abelianization_sq_eq_one_of_lifts F.blockPerm u hgen F.bits_square_eq_one
  intro i
  have hsq := (carryMaskMem_iff hAug).mp (carry_squares_mem_augmentation_of_constraints row hrow x hs hr i)
  change carryOffsets (squareLetters i) x ∈ A at hsq
  rw [← F.bits_carrySquare u hu,← hA] at hsq
  obtain ⟨d,hd⟩ := hsq
  have he : (⟨d.val,hDker d.property⟩ : F.blockKernel) =
      ⟨(u i)^2,F.top_square_mem_ker u hu i⟩ :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hd)
  have hle : D ≤ commutator U := hD.symm ▸ inf_le_right
  have he' : (d.val : U) = (u i)^2 := congrArg (fun k : F.blockKernel => k.val) he
  rw [← he']
  exact hle d.property

theorem six_le_rank_of_extraspecial_top_of_proper_rank_five
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N) :
    6 ≤ Group.rank U := by
  by_contra h
  have hrank : Group.rank U ≤ 5 := by omega
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  have hexp := F.abelianization_pow_two_of_extraspecial_top_of_proper_rank_five hU htop hrank N hN hfive
  exact h (F.six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two
    hU (MulEquiv.subgroupCongr htop) N hN hfive hK hexp)

end Erdos1162.CyclicBlockCoordinates
end M256

section M304
open Equiv Subgroup
open Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162.CyclicBlockCoordinates

private theorem normalSpace_inf {X I : Type} {U : Subgroup (Perm X)}
    (C : CyclicBlockCoordinates U 2 I) {A B : Subgroup U}
    (hA : A ≤ C.blockKernel) (hB : B ≤ C.blockKernel) :
    C.normalSpace (A ⊓ B) (inf_le_left.trans hA) = C.normalSpace A hA ⊓ C.normalSpace B hB := by
  refine le_antisymm (le_inf (C.normalSpace_mono _ _ inf_le_left)
      (C.normalSpace_mono _ _ inf_le_right)) ?_
  rintro _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hbits : C.displacementVector ⟨a.val, hA a.property⟩ =
      C.displacementVector ⟨b.val, hB b.property⟩ :=
    congrArg Multiplicative.ofAdd (ha.trans hb.symm)
  have he := congrArg Subtype.val (C.displacementVector_injective hbits)
  exact ⟨⟨a.val, a.property, he.symm ▸ b.property⟩, ha⟩

private theorem log_bound_of_orders {Q : Type} [Group Q] [Finite Q] {d z : ℕ}
    (hd : Nat.card (commutator Q) ≤ 2 ^ d) (hz : Nat.card (center Q) ≤ 2 ^ z)
    (hcost : 4 * d + 5 * z ≤ 32) (hzle : z ≤ 4) {e : ℝ} (he : e ≤ 5 / 4) :
    commutatorLog (⊤ : Subgroup Q) + e * centralizerLog (⊤ : Subgroup Q) ≤ 8 ∧
      centralizerLog (⊤ : Subgroup Q) ≤ 4 := by
  have hg := (commutatorLog_le_iff (⊤ : Subgroup Q) d).mpr
    (by simpa only [← commutator_def] using hd)
  have hc := (centralizerLog_le_iff (⊤ : Subgroup Q) z).mpr
    (by simpa only [coe_top, centralizer_univ] using hz)
  have hh : (4 : ℝ) * d + 5 * z ≤ 32 := by exact_mod_cast hcost
  have hz' : (z : ℝ) ≤ 4 := by exact_mod_cast hzle
  have he' := mul_le_mul_of_nonneg_right he (centralizerLog_nonneg (⊤ : Subgroup Q))
  exact ⟨by linarith, hc.trans hz'⟩

private theorem quotientLogBound_of_extraspecial_block_group_small {X : Type} [Finite X]
    {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 (Fin 8)) (hU : IsPGroup 2 U)
    (hE : C.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank U)
    (N : Subgroup U) [N.Normal] (hQ : ¬ IsMulCommutative (U ⧸ N)) {e : ℝ} (he : e ≤ 5 / 4) :
    HasQuotientLogBound (U ⧸ N) e 8 4 := by
  let K := C.blockKernel
  let B := N ⊓ K
  let D := relativeBurnsideDenominator K
  let W := C.normalSpace K le_rfl
  let A := C.normalSpace B inf_le_right
  let R := binaryAugmentation ExtraspecialBlock.finBlock W
  let q := QuotientGroup.mk' N
  let Z := center (U ⧸ N)
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hD' : D ≤ commutator U := C.relativeBurnsideDenominator_ker_le_commutator
  obtain ⟨hgen, hsource, hderived⟩ := C.extraspecial_rank_six_card_profile hU hE hrank
  have hW : Nat.card W = 4 * Nat.card R := by
    have h := C.card_normalSpace_eq_pow_normalGen_mul_augmentation hU K le_rfl
    rwa [hgen, hE] at h
  have hWstable : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock W :=
    hE ▸ C.normalSpace_stable K le_rfl
  have hAstable : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock A :=
    hE ▸ C.normalSpace_stable B inf_le_right
  have hAW : A ≤ W := C.normalSpace_mono _ _ inf_le_right
  have hR : C.normalSpace D hDK = R := by
    change _ = binaryAugmentation ExtraspecialBlock.finBlock W
    rw [← hE]
    exact C.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hInter : Nat.card (A ⊓ R : Submodule (ZMod 2) (Fin 8 → ZMod 2)) =
      Nat.card (N ⊓ D : Subgroup U) := by
    rw [← hR, ← C.normalSpace_inf inf_le_right hDK, C.card_normalSpace_eq]
    rw [inf_assoc, inf_eq_right.mpr hDK]
  have hDfact : Nat.card (commutator (U ⧸ N)) * Nat.card (N ⊓ commutator U : Subgroup U) =
      2 * Nat.card R := by
    have h := q.ker.relIndex_mul_card (commutator U)
    rw [Subgroup.relIndex_ker, map_commutator_of_surjective (QuotientGroup.mk'_surjective N),
      QuotientGroup.ker_mk', hderived] at h
    exact h
  have hprod : Nat.card (commutator (U ⧸ N)) * Nat.card (N ⊓ D : Subgroup U) ≤
      2 * Nat.card R := by
    rw [← hDfact]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le (inf_le_inf_left N hD'))
  have hAcard : Nat.card A = Nat.card B := C.card_normalSpace_eq _ _
  have hNcard : K.relIndex N * Nat.card A = Nat.card N := by
    rw [hAcard, show B = N ⊓ K from rfl, inf_comm]
    exact K.relIndex_mul_card N
  obtain ⟨d, z, hd, hz, hcost, hzle, hother⟩ := normalF_axis_envelope hWstable hAstable hAW hW
  have hd' : Nat.card (commutator (U ⧸ N)) ≤ 2 ^ d := by
    rw [hInter] at hd
    exact Nat.le_of_mul_le_mul_right (hprod.trans (hd.trans_eq (Nat.mul_comm _ _))) Nat.card_pos
  obtain ⟨hcenter, hcentral⟩ := C.normalF_center_axis_capacities hE N
  refine ⟨⊤, inferInstance, ?_⟩
  by_cases hN : N ≤ K
  · have hNA : Nat.card N = Nat.card A := by
      rw [hAcard, show B = N ⊓ K from rfl, inf_eq_left.mpr hN]
    have hz' : Nat.card Z ≤ 2 ^ z := by
      rw [hNA] at hcentral
      exact Nat.le_of_mul_le_mul_right ((hcentral hN).trans (hz.trans_eq (Nat.mul_comm _ _)))
        Nat.card_pos
    exact log_bound_of_orders hd' hz' hcost hzle he
  · have hidx : 2 ≤ K.relIndex N := by
      have hpos : K.relIndex N ≠ 0 := by
        intro hzero
        rw [hzero, zero_mul] at hNcard
        exact Nat.card_pos.ne' hNcard.symm
      have hne : K.relIndex N ≠ 1 := fun h => hN (Subgroup.relIndex_eq_one.mp h)
      omega
    have hlarge : 2 * Nat.card A ≤ Nat.card N := by
      rw [← hNcard]
      exact Nat.mul_le_mul_right _ hidx
    rcases hother with hRA | ⟨z', hz', hcost', hzle'⟩
    · have hDA : D ≤ B := C.le_of_normalSpace_le hDK inf_le_right (hR.symm ▸ hRA)
      have hDN : D ≤ N := hDA.trans inf_le_left
      have hRcard : Nat.card R = Nat.card D := by rw [← hR, C.card_normalSpace_eq]
      have hder : Nat.card (commutator (U ⧸ N)) ≤ 2 := by
        rw [inf_eq_right.mpr hDN, hRcard] at hprod
        exact Nat.le_of_mul_le_mul_right hprod Nat.card_pos
      have hcenterIndex : 4 * Nat.card Z ≤ Nat.card (U ⧸ N) := by
        rw [← Z.index_mul_card]
        exact Nat.mul_le_mul_right _ (four_le_index_center_of_not_isMulCommutative hQ)
      have htotal : Nat.card (U ⧸ N) * Nat.card N = 128 * Nat.card R := by
        rw [← hsource]
        exact N.index_mul_card
      have hRAcard : Nat.card R ≤ Nat.card A := Nat.card_le_card_of_injective (Submodule.inclusion hRA)
        (Submodule.inclusion_injective hRA)
      have hgroup : Nat.card (U ⧸ N) ≤ 64 := by
        apply Nat.le_of_mul_le_mul_right (c := 2 * Nat.card R) _ (Nat.mul_pos (by decide) Nat.card_pos)
        calc
          _ ≤ Nat.card (U ⧸ N) * Nat.card N :=
            Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hRAcard).trans hlarge)
          _ = _ := by rw [htotal]; ring
      have hZ : Nat.card Z ≤ 16 := by omega
      exact log_bound_of_orders (d := 1) (z := 4) hder hZ (by decide) (by decide) he
    · have hZ : Nat.card Z ≤ 2 ^ z' := by
        have h := (Nat.mul_le_mul_left (Nat.card Z) hlarge).trans (hcenter.trans hz')
        rw [Nat.mul_comm (Nat.card Z)] at h
        exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by decide) Nat.card_pos)
      exact log_bound_of_orders hd' hZ hcost' hzle' he

theorem quotientLogBound_of_extraspecial_block_group {X : Type*} [Finite X]
    {U : Subgroup (Perm X)} (C : CyclicBlockCoordinates U 2 (Fin 8)) (hU : IsPGroup 2 U)
    (hE : C.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank U)
    (N : Subgroup U) [hN : N.Normal] (hQ : ¬ IsMulCommutative (U ⧸ N)) {e : ℝ} (he : e ≤ 5 / 4) :
    HasQuotientLogBound (U ⧸ N) e 8 4 := by
  let labels := C.coordinateEquiv.symm
  let P := U.map labels.permCongrHom.toMonoidHom
  let φ : U ≃* P := labels.permCongrHom.subgroupMap U
  have hact (u : U) (i : Fin 8) (a : ZMod 2) :
      (φ u).val (i, a) = (C.blockPerm u i, a + C.displacement u i) := by
    change labels (u.val (C.coordinateEquiv (i, a))) = _
    rw [C.apply_coordinateEquiv]
    exact C.coordinateEquiv.symm_apply_apply _
  let D : CyclicBlockCoordinates P 2 (Fin 8) :=
    { coordinateEquiv := Equiv.refl _
      exists_apply_coordinateEquiv := fun p hp => by
        obtain ⟨u, hu⟩ := φ.surjective ⟨p, hp⟩
        have hv : (φ u).val = p := congrArg Subtype.val hu
        exact ⟨C.blockPerm u, C.displacement u, fun i a => hv ▸ hact u i a⟩ }
  have hπ (u : U) : D.blockPerm (φ u) = C.blockPerm u := by
    apply Equiv.ext
    intro i
    exact (D.apply_coordinateEquiv_eq_iff.mp (hact u i 0)).1
  have hE' : D.blockPerm.range = ExtraspecialBlock.finBlock := by
    rw [← hE]
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := φ.surjective v
      exact ⟨u, (hπ u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨φ u, hπ u⟩
  let M := N.map (φ : U →* P)
  let : M.Normal := hN.map _ φ.surjective
  let q := QuotientGroup.congr N M φ rfl
  have hQ' : ¬ IsMulCommutative (P ⧸ M) := by
    intro h
    exact hQ ⟨⟨fun a b => q.injective (by
      simpa only [map_mul] using h.is_comm.comm (q a) (q b))⟩⟩
  have hrank' := hrank.trans_eq (Group.rank_congr φ)
  exact HasQuotientLogBound.of_mulEquiv q.symm
    (D.quotientLogBound_of_extraspecial_block_group_small (hU.of_equiv φ) hE' hrank' M hQ' he)

end Erdos1162.CyclicBlockCoordinates
end M304

section M311
namespace Erdos1162.BinaryNormalF

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in

theorem quotient_derived_card_mul_of_le_commutator (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) :
    Nat.card (commutator (G ⧸ N)) * Nat.card N = Nat.card (commutator G) := by
  have h := N.relIndex_mul_card (K := commutator G)
  have hi : N.relIndex (commutator G) = Nat.card (commutator (G ⧸ N)) := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N), ← Subgroup.relIndex_ker]
    rw [QuotientGroup.ker_mk']
  rwa [hi, inf_eq_left.mpr hN] at h

theorem degreeThirtyTwo_unit_packet_of_coarse_card_bounds
    (hG : IsPGroup 2 G) (hD : Nat.card (commutator G) ≤ 1024)
    (hZG : Nat.card (Subgroup.center G) ≤ 32)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hZQ : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256)
    (hsmall : Nat.card N = 2 → 512 < Nat.card (commutator G) →
      Nat.card (Subgroup.center (G ⧸ N)) ≤ 128) : HasUnitWitness N := by
  have hprod := quotient_derived_card_mul_of_le_commutator N hN
  have hpacket (d z : ℕ) (hd : Nat.card (commutator (G ⧸ N)) ≤ 2^d)
      (hz : Nat.card (Subgroup.center (G ⧸ N)) ≤ 2^z)
      (hbudget : d + z ≤ 16) (hz8 : z ≤ 8) : HasUnitWitness N := by
    obtain ⟨hda,hza⟩ := top_logs_le_of_card_bounds hd hz
    refine ⟨⊤,inferInstance,(add_le_add hda hza).trans ?_,hza.trans ?_⟩
    · exact_mod_cast hbudget
    · exact_mod_cast hz8
  by_cases hbot : N = ⊥
  · have hcenter : Nat.card (Subgroup.center (G ⧸ N)) ≤ 32 := by
      let e := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
      rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
      exact hZG
    have hqD : Nat.card (commutator (G ⧸ N)) ≤ 1024 := by
      have hcard := (congrArg (fun H : Subgroup G => Nat.card H) hbot).trans Subgroup.card_bot
      rw [hcard,Nat.mul_one] at hprod
      exact hprod.le.trans hD
    exact hpacket 10 5 hqD hcenter (by decide) (by decide)
  have hN2 : 2 ≤ Nat.card N := N.one_lt_card_iff_ne_bot.mpr hbot
  by_cases hD512 : Nat.card (commutator G) ≤ 512
  · have hd := Nat.mul_le_mul_left (Nat.card (commutator (G ⧸ N))) hN2
    rw [hprod] at hd
    have hqD : Nat.card (commutator (G ⧸ N)) ≤ 256 := by omega
    exact hpacket 8 8 hqD hZQ (by decide) (by decide)
  by_cases hNexact : Nat.card N = 2
  · have hqD : Nat.card (commutator (G ⧸ N)) ≤ 512 := by
      rw [hNexact] at hprod
      omega
    exact hpacket 9 7 hqD (hsmall hNexact (by omega)) (by decide) (by decide)
  obtain ⟨k,hk⟩ := (hG.to_subgroup N).exists_card_eq
  have hK : 2 ≤ k := by
    by_contra! hlo
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact (by omega : Nat.card N ≠ 1) (hk.trans (by decide))
    · exact hNexact (hk.trans (by decide))
  have hN4 : 4 ≤ Nat.card N := by
    rw [hk]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hK
  have hd := Nat.mul_le_mul_left (Nat.card (commutator (G ⧸ N))) hN4
  rw [hprod] at hd
  have hqD : Nat.card (commutator (G ⧸ N)) ≤ 256 := by omega
  exact hpacket 8 8 hqD hZQ (by decide) (by decide)

end Erdos1162.BinaryNormalF
end M311

section M324
open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

theorem joint_order_of_extraspecial_inner_subgroup
    (hU : IsPGroup 2 U) (hT : ExtraspecialBlock.finBlock ≤ E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hsize : Nat.card E.blockPerm.range ≤ 32 ∨
      (Nat.card E.blockPerm.range ≤ 64 ∧ 2 ≤ normalGenerationNumber E.blockKernel)) :
    Nat.card F.blockPerm.range ≤ 512 ∧ Nat.card U ≤ 524288 := by
  let j := Module.finrank (ZMod 2) (E.normalSpace E.blockKernel le_rfl)
  let w := Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl)
  obtain ⟨hj,hjoint,hsmall⟩ := F.joint_kernel_dimension_of_extraspecial_inner_subgroup E hU hT hwide
  have hjcard : Nat.card E.blockKernel = 2^j := by
    rw [← E.card_normalSpace_eq E.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have hwcard : Nat.card F.blockKernel = 2^w := by
    rw [← F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have htop : Nat.card F.blockPerm.range = 2^j * Nat.card E.blockPerm.range := by
    rw [← hjcard]
    exact (Subgroup.card_ker_mul_card_range E.blockPerm).symm
  have hsource : Nat.card U = 2^(j+w) * Nat.card E.blockPerm.range := by
    rw [← Subgroup.card_ker_mul_card_range F.blockPerm,hwcard,htop,pow_add]
    ac_rfl
  rcases hsize with hs | ⟨hs,hhead⟩
  · rw [htop,hsource]
    exact ⟨(Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) hs).trans (by decide),
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hjoint) hs).trans (by decide)⟩
  · have h := hsmall hhead
    change j = 3 ∧ w ≤ 10 at h
    rw [htop,hsource,h.1]
    exact ⟨(Nat.mul_le_mul_left _ hs).trans (by decide),
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show 3+w ≤ 13 by omega)) hs).trans (by decide)⟩

theorem derived_order_of_extraspecial_inner_subgroup
    (hU : IsPGroup 2 U) (hT : ExtraspecialBlock.finBlock ≤ E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hsize : Nat.card E.blockPerm.range ≤ 32 ∨
      (Nat.card E.blockPerm.range ≤ 64 ∧ 2 ≤ normalGenerationNumber E.blockKernel))
    (hAb : 512 ≤ Nat.card (Group.Abelianization U)) :
    Nat.card (commutator U) ≤ 1024 := by
  have hsource := (F.joint_order_of_extraspecial_inner_subgroup E hU hT hwide hsize).2
  have hcard := (commutator U).card_mul_index
  change Nat.card (commutator U) * Nat.card (Group.Abelianization U) = Nat.card U at hcard
  have h := Nat.mul_le_mul_left (Nat.card (commutator U)) hAb
  rw [hcard] at h
  omega

end Erdos1162.CyclicBlockCoordinates
end M324

section M327
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
  [IsPretransitive E.blockPerm.range (Fin 8)]

theorem rank_nine_small_inner_order_budget (hU : IsPGroup 2 U)
    (hrank : Group.rank U = 9) (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hsmall : Nat.card E.blockPerm.range ≤ 16) :
    Nat.card F.blockPerm.range ≤ 1024 ∧ Nat.card (commutator U) ≤ 1024 := by
  obtain ⟨htop,hsource⟩ := F.small_inner_wide_orders E hU hwide hsmall
  let : Finite (Group.Abelianization U) := Finite.of_surjective Group.Abelianization.of
    (QuotientGroup.mk'_surjective (commutator U))
  have hAb := (powMonoidHom (α := Group.Abelianization U) 2).ker.card_le_card_group
  rw [BinaryNormalF.card_abelianization_sq_ker hU,hrank] at hAb
  have hcard := (commutator U).card_mul_index
  change Nat.card (commutator U) * Nat.card (Group.Abelianization U) = Nat.card U at hcard
  have hbound : Nat.card (commutator U) * 2^9 ≤ 1024 * 2^9 := calc
    _ ≤ Nat.card (commutator U) * Nat.card (Group.Abelianization U) :=
      Nat.mul_le_mul_left _ hAb
    _ = Nat.card U := hcard
    _ ≤ _ := hsource
  exact ⟨htop,Nat.le_of_mul_le_mul_right hbound (by decide +kernel)⟩

end Erdos1162.CyclicBlockCoordinates
end M327
