import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M710
open Equiv MulAction

namespace Erdos1162

abbrev MixedTernaryPacket (c t : ℕ) :=
  (Fin c → Multiplicative (ZMod 3)) × (Fin t → alternatingGroup (Fin 4))

private abbrev p710_V := alternatingGroup.kleinFour (Fin 4)
private abbrev p710_A := alternatingGroup (Fin 4)
private instance : p710_V.Normal := alternatingGroup.normal_kleinFour (by simp)
private theorem cardV : Nat.card p710_V = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
private theorem cardA : Nat.card p710_A = 12 := alternatingGroup.card_of_card_eq_four (by simp)
private theorem cardTop : Nat.card (p710_A ⧸ p710_V) = 3 := by
  have h : Nat.card p710_A = Nat.card (p710_A ⧸ p710_V) * Nat.card p710_V := p710_V.card_eq_card_quotient_mul_card_subgroup
  rw [cardV,cardA] at h
  omega

private theorem sylow_hits {G T : Type*} [Group G] [Finite G] [Group T] {p : ℕ} [Fact p.Prime]
    (Q : Sylow p G) (f : G →* T) (ht : IsPGroup p T) (g : G) :
    ∃ q : Q, f q.val = f g := by
  let S := Q.mapSurjective f.rangeRestrict_surjective
  have htop : (S : Subgroup f.range) = ⊤ := S.maximal_isPGroup.eq_of_le ((ht.to_subgroup f.range).to_subgroup ⊤) le_top
  have hm : f.rangeRestrict g ∈ (Q : Subgroup G).map f.rangeRestrict := by
    change f.rangeRestrict g ∈ (S : Subgroup f.range)
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨q,hq,he⟩ := hm
  exact ⟨⟨q,hq⟩,congrArg Subtype.val he⟩

private theorem sylow_rotates_klein (P : Sylow 3 p710_A) (x y : p710_V) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ q : P, (MulAut.conjNormal (H := p710_V) q.val) x = y := by
  classical
  let f := (MulAut.conjNormal (H := p710_V)).comp (P : Subgroup p710_A).subtype
  let : MulAction P p710_V := MulAction.compHom p710_V f
  let O := orbit P x
  have hs : O ⊆ ({1}ᶜ : Set p710_V) := by
    rintro _ ⟨q,rfl⟩ h
    exact hx ((f q).injective (show f q x = f q 1 from h.trans (map_one _).symm))
  have hsize : ({1}ᶜ : Set p710_V).ncard = 3 := by rw [Set.ncard_compl, Set.ncard_singleton,cardV]
  obtain ⟨k,hk⟩ := P.isPGroup'.card_orbit x
  have hne : k ≠ 0 := by
    rintro rfl
    have hfix : x ∈ fixedPoints P p710_V := mem_fixedPoints_iff_card_orbit_eq_one.mpr (by
      rw [← Nat.card_eq_fintype_card, hk,pow_zero])
    have hc : x.val ∈ Subgroup.center p710_A := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨q,hq⟩ := sylow_hits P (QuotientGroup.mk' p710_V) (IsPGroup.of_card (n := 1) (by simpa using cardTop)) g
      have hm : q.val⁻¹ * g ∈ p710_V := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' p710_V (q.val⁻¹ * g) = 1
        rw [map_mul,map_inv,hq,inv_mul_cancel])
      let v : p710_V := ⟨_,hm⟩
      let : IsKleinFour p710_V := alternatingGroup.kleinFour_isKleinFour (by simp)
      have hcomm : v.val*x.val = x.val*v.val :=
        congrArg Subtype.val (isMulCommutative_iff.mp IsKleinFour.isMulCommutative v x)
      have hqfix : q.val*x.val*q.val⁻¹ = x.val := congrArg Subtype.val (hfix q)
      have hqx : q.val*x.val = x.val*q.val := by simpa [mul_assoc] using congrArg (· * q.val) hqfix
      have hg : g = q.val * v.val := by change _ = _ * (_⁻¹ * _); group
      calc
        g*x.val = q.val*(v.val*x.val) := by conv_lhs => rw [hg]; rw [mul_assoc]
        _ = x.val*(q.val*v.val) := by rw [hcomm,← mul_assoc,hqx,mul_assoc]
        _ = x.val*g := by rw [← hg]
    rw [alternatingGroup.center_eq_bot (by simp)] at hc
    exact hx (Subtype.ext (Subgroup.mem_bot.mp hc))
  have hge : 3 ≤ O.ncard := by
    change 3 ≤ Nat.card (orbit P x)
    rw [hk]
    exact (show 3^1 ≤ 3^k from Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hne))
  have he : O = {1}ᶜ := Set.eq_of_subset_of_ncard_le hs (hsize ▸ hge)
  exact (show y ∈ O from he ▸ hy)

private def packetBinary (c t : ℕ) : (Fin t → p710_V) →* MixedTernaryPacket c t where
  toFun x := (1,fun i => (x i).val)
  map_one' := rfl
  map_mul' _ _ := rfl

private def packetTop (c t : ℕ) : MixedTernaryPacket c t →*
    ((Fin c → Multiplicative (ZMod 3)) × (Fin t → p710_A ⧸ p710_V)) where
  toFun x := (x.1,fun i => QuotientGroup.mk' p710_V (x.2 i))
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem packet_ker {c t : ℕ} (g : MixedTernaryPacket c t) (hg : packetTop c t g = 1) :
    ∃ v, packetBinary c t v = g := by
  have h (i : Fin t) : g.2 i ∈ p710_V := (QuotientGroup.eq_one_iff _).mp (congrFun (congrArg Prod.snd hg) i)
  exact ⟨fun i => ⟨_,h i⟩, Prod.ext (congrArg Prod.fst hg).symm rfl⟩

private def p710_packetAction {c t : ℕ} (Q : Subgroup (MixedTernaryPacket c t)) (q : Q) (i : Fin t) : MulAut p710_V :=
  MulAut.conjNormal (q.val.2 i)

private theorem packet_data {c t : ℕ} (H : Subgroup (MixedTernaryPacket c t))
    (hH : ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2 i)) :
    ∃ Q : Subgroup (MixedTernaryPacket c t), IsPGroup 3 Q ∧
      (∀ i (x y : p710_V), x ≠ 1 → y ≠ 1 → ∃ q, p710_packetAction Q q i x = y) ∧
      PacketInvariant (p710_packetAction Q) (H.comap (packetBinary c t)) ∧
      H = (H.comap (packetBinary c t)).map (packetBinary c t) ⊔ Q := by
  classical
  let P : Sylow 3 H := Classical.choice inferInstance
  let Q := (P : Subgroup H).map H.subtype
  have hQ : Q ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨Q,P.isPGroup'.map H.subtype,?_,?_,le_antisymm ?_ (sup_le (Subgroup.map_comap_le _ _) hQ)⟩
  · intro i x y hx hy
    let e : H →* p710_A := { toFun := fun h => h.val.2 i, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let S := P.mapSurjective (f := e) (hH i)
    obtain ⟨q,hq⟩ := sylow_rotates_klein S x y hx hy
    obtain ⟨p,hp,he⟩ := q.property
    refine ⟨⟨p.val,⟨p,hp,rfl⟩⟩,?_⟩
    change MulAut.conjNormal (H := p710_V) (e p) x = y
    rwa [he]
  · intro q v hv
    have he : packetBinary c t (fun i => p710_packetAction Q q i (v i)) =
        q.val * packetBinary c t v * q.val⁻¹ := by
      apply Prod.ext
      · change 1 = q.val.1 * 1 * q.val.1⁻¹
        simp
      · rfl
    change packetBinary c t _ ∈ H
    rw [he]
    exact H.mul_mem (H.mul_mem (hQ q.property) hv) (H.inv_mem (hQ q.property))
  · intro g hg
    have hcard : Nat.card ((Fin c → Multiplicative (ZMod 3)) × (Fin t → p710_A ⧸ p710_V)) = 3^(c+t) := by
      rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,cardTop,pow_add]
      change Nat.card (ZMod 3)^c * 3^t = _
      simp
    obtain ⟨q,hq⟩ := sylow_hits P ((packetTop c t).comp H.subtype) (IsPGroup.of_card hcard) ⟨g,hg⟩
    change packetTop c t q.val.val = packetTop c t g at hq
    obtain ⟨v,hv⟩ := packet_ker (g*q.val.val⁻¹) (by simp [hq])
    have hvm : v ∈ H.comap (packetBinary c t) := by
      change packetBinary c t v ∈ H
      rw [hv]
      exact H.mul_mem hg (H.inv_mem q.val.property)
    have hm := Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem (packetBinary c t) hvm)
      (show q.val.val ∈ Q from ⟨q.val,q.property,rfl⟩)
    simpa [hv] using hm

def mixedPacketBound (c t : ℕ) : ℕ :=
  (3^c * 12^t) * ((c+t+1) * 3^((c+t+1)^2/4)) * (2^t * 4^(t^2/4))

theorem card_mixed_ternary_packet_le (c t : ℕ) :
    Nat.card {H : Subgroup (MixedTernaryPacket c t) //
      ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2 i)} ≤
      mixedPacketBound c t := by
  classical
  unfold mixedPacketBound
  let G := MixedTernaryPacket c t
  let X := {H : Subgroup G // ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2 i)}
  let T := {Q : Subgroup G // IsPGroup 3 Q}
  let Kernels (Q : T) := {W : Subgroup (Fin t → p710_V) // PacketInvariant (p710_packetAction Q.val) W ∧
    ∀ i (x y : p710_V), x ≠ 1 → y ≠ 1 → ∃ q, p710_packetAction Q.val q i x = y}
  let enc (H : X) : Σ Q : T, Kernels Q :=
    let h := packet_data H.val H.property
    ⟨⟨h.choose,h.choose_spec.1⟩,H.val.comap (packetBinary c t),h.choose_spec.2.2.1,h.choose_spec.2.1⟩
  let recover (z : Σ Q : T, Kernels Q) := z.2.val.map (packetBinary c t) ⊔ z.1.val
  have left (H : X) : H.val = recover (enc H) := (packet_data H.val H.property).choose_spec.2.2.2
  have hi : Function.Injective enc := fun H U e => Subtype.ext ((left H).trans ((congrArg recover e).trans (left U).symm))
  have hK (Q : T) : Nat.card (Kernels Q) ≤ 2^t * 4^(t^2/4) := by
    by_cases h : Nonempty (Kernels Q)
    · let F (W : Kernels Q) : {W : Subgroup (Fin t → p710_V) // PacketInvariant (p710_packetAction Q.val) W} :=
        ⟨W.val,W.property.1⟩
      have hinj : Function.Injective F := fun _ _ e => Subtype.ext (congrArg (fun z : {W // PacketInvariant (p710_packetAction Q.val) W} => z.val) e)
      have : Nontrivial p710_V := Finite.one_lt_card_iff_nontrivial.mp (by rw [cardV]; decide)
      apply (Nat.card_le_card_of_injective F hinj).trans
      simpa only [cardV] using card_packet_invariant_le (p710_packetAction Q.val) h.some.property.2
    · have : IsEmpty (Kernels Q) := not_nonempty_iff.mp h
      simp
  have hsize : Nat.card G = 3^c * 12^t := by
    rw [show Nat.card G = _ from Nat.card_prod _ _, Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,cardA]
    change Nat.card (ZMod 3)^c * 12^t = _
    simp
  have hthree := primeSubgroupCount_quadratic_le (G := G) 3 (c+t) (fun P => by
    rw [P.card_eq_multiplicity,hsize,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow,Nat.factorization_pow]
    simp [show (12:ℕ).factorization 3 = 1 by
      rw [show (12:ℕ) = 4*3 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 4), Nat.Prime.factorization_self Nat.prime_three], Nat.Prime.factorization_self Nat.prime_three])
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [Nat.card_sigma]
  apply (Finset.sum_le_sum (fun Q _ => hK Q)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (hsize ▸ hthree)

private theorem abelian_image_primary {J F L D : Type*} [Group J] [Group F] [Group L] [CommGroup D]
    {p t : ℕ} (base : J →* F) (localMap : Fin t → J →* L)
    (faith : ∀ x, base x = 1 → (∀ i, localMap i x = 1) → x = 1)
    (hs : ∀ i, Function.Surjective (localMap i)) (hp : IsPGroup p F)
    (hL : ∀ x : L, ∃ (l : List L) (k : ℕ), l.length = p^k ∧ (l.map (fun q => q*x*q⁻¹)).prod = 1)
    (f : J →* D) (x : J) : ∃ k, (f x)^(p^k) = 1 := by
  classical
  have step (S : Finset (Fin t)) : ∃ (y : J) (k : ℕ), (∀ i ∈ S, localMap i y = 1) ∧ f y = (f x)^(p^k) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x,0,by simp,by simp⟩
    | insert i S _ ih =>
      obtain ⟨y,k,hy,hf⟩ := ih
      obtain ⟨l,m,hlen,hl⟩ := hL (localMap i y)
      let lift (q : L) := (hs i q).choose
      have hh (q : L) : localMap i (lift q) = q := (hs i q).choose_spec
      let z := (l.map (fun q => lift q*y*(lift q)⁻¹)).prod
      refine ⟨z,k+m,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [z,map_list_prod,List.map_map,Function.comp_def,hh] using hl
        · simp [z,map_list_prod,List.map_map,Function.comp_def,hy j hj]
      · simp [z,map_list_prod,List.map_map,Function.comp_def,mul_comm, mul_left_comm, mul_assoc, hf,hlen,pow_add,pow_mul]
  obtain ⟨y,k,hy,hf⟩ := step Finset.univ
  obtain ⟨m,hm⟩ := hp (base y)
  have he : y^(p^m) = 1 := faith _ (by rwa [map_pow]) (fun i => by rw [map_pow,hy i (Finset.mem_univ _),one_pow])
  exact ⟨k+m,by rw [pow_add,pow_mul,← hf,← map_pow,he,map_one]⟩

private theorem alternating_conjugate_product (x : p710_A) :
    ∃ (l : List p710_A) (k : ℕ), l.length = 3^k ∧ (l.map (fun q => q*x*q⁻¹)).prod = 1 := by
  classical
  have hcube : x^3 ∈ p710_V := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' p710_V (x^3) = 1
    rw [map_pow,← cardTop]
    exact pow_card_eq_one')
  let v : p710_V := ⟨x^3,hcube⟩
  by_cases hv : v = 1
  · refine ⟨[1,1,1],1,rfl,?_⟩
    simpa [v,pow_succ,mul_assoc] using congrArg Subtype.val hv
  let T : Finset p710_V := {1,v}
  have hlt : T.card < (Finset.univ : Finset p710_V).card := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,cardV]
    exact (Finset.card_insert_le ..).trans_lt (by simp)
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy1 : y ≠ 1 := fun h => hy (h ▸ Finset.mem_insert_self _ _)
  have hyv : y ≠ v := fun h => hy (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let z := (v*y)⁻¹
  have hz : z ≠ 1 := by
    intro he
    have hvy : v*y = 1 := inv_eq_one.mp he
    exact hyv ((eq_inv_of_mul_eq_one_right hvy).trans (inv_eq_self_of_exponent_two
      (alternatingGroup.exponent_kleinFour_of_card_eq_four (by simp)) v))
  let P : Sylow 3 p710_A := Classical.choice inferInstance
  obtain ⟨a,ha⟩ := sylow_rotates_klein P v y hv hy1
  obtain ⟨b,hb⟩ := sylow_rotates_klein P v z hv hz
  have ha' : a.val*x^3*a.val⁻¹ = y.val := congrArg Subtype.val ha
  have hb' : b.val*x^3*b.val⁻¹ = z.val := congrArg Subtype.val hb
  refine ⟨[1,1,1,a.val,a.val,a.val,b.val,b.val,b.val],2,rfl,?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,inv_one,mul_one]
  calc
    _ = x^3 * (a.val*x^3*a.val⁻¹) * (b.val*x^3*b.val⁻¹) := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by rw [ha',hb']; exact mul_inv_cancel (v.val*y.val)

private theorem packet_abelian_image {c t : ℕ} (K : Subgroup (MixedTernaryPacket c t))
    (hK : ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i))
    {D : Type*} [CommGroup D] (f : K →* D) (x : K) : ∃ k, (f x)^(3^k) = 1 := by
  let base := (MonoidHom.fst ..).comp K.subtype
  let coord (i : Fin t) : K →* p710_A := { toFun h := h.val.2 i, map_one' := rfl, map_mul' _ _ := rfl }
  apply abelian_image_primary base coord _ hK _ alternating_conjugate_product f x
  · intro g hg h
    exact Subtype.ext (Prod.ext hg (funext h))
  · apply IsPGroup.of_card (n := c)
    change Nat.card (Fin c → ZMod 3) = _
    simp

def BinaryTripleExterior (J : Type*) [Group J] : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : IsPGroup 2 F) (g : ℕ) (e : J →* F × (Fin g → Perm (Fin 3))),
    Function.Injective e ∧ ∀ i, Function.Surjective (fun h => (e h).2 i)

private theorem exterior_abelian_image {J : Type*} [Group J] (hj : BinaryTripleExterior J)
    {D : Type*} [CommGroup D] (f : J →* D) (x : J) : ∃ k, (f x)^(2^k) = 1 := by
  obtain ⟨F,_,hF,g,e,hi,hJ⟩ := hj
  let base := (MonoidHom.fst ..).comp e
  let coord (i : Fin g) : J →* Perm (Fin 3) := ((Pi.evalMonoidHom _ i).comp (MonoidHom.snd ..)).comp e
  apply abelian_image_primary base coord _ hJ hF _ f x
  · intro y hy h
    exact hi ((Prod.ext hy (funext h)).trans e.map_one.symm)
  · intro y
    obtain ⟨q,hq⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv y).symm)
    exact ⟨[1,q],1,rfl,by simp [hq]⟩

private theorem packet_metabelian {c t : ℕ} (K : Subgroup (MixedTernaryPacket c t)) :
    Subgroup.derivedSeries K 2 = ⊥ := by
  let : IsKleinFour p710_V := alternatingGroup.kleinFour_isKleinFour (by simp)
  have hcomm := (isCyclic_of_prime_card (p := 3) cardTop).isMulCommutative
  let : CommGroup (p710_A ⧸ p710_V) := { (inferInstance : Group (p710_A ⧸ p710_V)) with mul_comm := isMulCommutative_iff.mp hcomm }
  have hker := Group.Abelianization.commutator_le_ker ((packetTop c t).comp K.subtype)
  rw [Subgroup.derivedSeries_succ,Subgroup.derivedSeries_one]
  apply bot_unique (Subgroup.commutator_le.mpr ?_)
  intro x hx y hy
  obtain ⟨v,hv⟩ := packet_ker x.val (hker hx)
  obtain ⟨w,hw⟩ := packet_ker y.val (hker hy)
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply Subtype.ext
  change x.val*y.val = y.val*x.val
  rw [← hv,← hw,← map_mul,← map_mul]
  exact congrArg (packetBinary c t) (funext fun i => isMulCommutative_iff.mp IsKleinFour.isMulCommutative (v i) (w i))

private theorem common_quotient_trivial {J : Type*} [Group J] (hJ : BinaryTripleExterior J)
    {c t : ℕ} (K : Subgroup (MixedTernaryPacket c t))
    (hK : ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i))
    (N : Subgroup K) [N.Normal] (f : J →* K ⧸ N) (hf : Function.Surjective f) : N = ⊤ := by
  have trivial (z : K ⧸ N) : Group.Abelianization.of z = 1 := by
    obtain ⟨j,hj⟩ := hf z
    obtain ⟨k,hk⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨a,ha⟩ := exterior_abelian_image hJ (Group.Abelianization.of.comp f) j
    obtain ⟨b,hb⟩ := packet_abelian_image K hK (Group.Abelianization.of.comp (QuotientGroup.mk' N)) k
    simp only [MonoidHom.comp_apply,hj,hk] at ha hb
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow a b)
      (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  have he : commutator (K ⧸ N) = ⊤ := by
    rw [← Group.Abelianization.ker_of]
    exact top_unique (fun z _ => trivial z)
  have hbot := map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2
  rw [packet_metabelian,Subgroup.map_bot,Subgroup.derivedSeries_succ,Subgroup.derivedSeries_one,he] at hbot
  change (⊥ : Subgroup (K ⧸ N)) = commutator (K ⧸ N) at hbot
  rw [he] at hbot
  exact top_unique (fun k _ => (QuotientGroup.eq_one_iff k).mp
    (Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top (QuotientGroup.mk' N k))))

theorem mixed_packet_splits {J : Type*} [Group J] (hJ : BinaryTripleExterior J) {c t : ℕ}
    (H : Subgroup (J × MixedTernaryPacket c t))
    (hfirst : Function.Surjective (fun h : H => h.val.1))
    (hloc : ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2.2 i)) :
    H = (⊤ : Subgroup J).prod (H.map (MonoidHom.snd ..)) := by
  let K := H.map (MonoidHom.snd ..)
  let f := (MonoidHom.fst ..).comp H.subtype
  let k := (MonoidHom.snd ..).subgroupMap H
  let I := (f.prod k).range
  have hfst : Function.Surjective (Prod.fst ∘ I.subtype) := by
    intro j
    obtain ⟨h,rfl⟩ := hfirst j
    exact ⟨⟨_,⟨h,rfl⟩⟩,rfl⟩
  have hsnd : Function.Surjective (Prod.snd ∘ I.subtype) := by
    intro u
    obtain ⟨h,rfl⟩ := (MonoidHom.snd ..).subgroupMap_surjective H u
    exact ⟨⟨_,⟨h,rfl⟩⟩,rfl⟩
  have hn := Subgroup.normal_goursatSnd hsnd
  have hm := Subgroup.normal_goursatFst hfst
  obtain ⟨e,_⟩ := Subgroup.goursat_surjective hfst hsnd
  have hK (i : Fin t) : Function.Surjective (fun h : K => h.val.2 i) := by
    intro x
    obtain ⟨h,hx⟩ := hloc i x
    exact ⟨k h,hx⟩
  have hall := common_quotient_trivial hJ K hK I.goursatSnd
    (e.toMonoidHom.comp (QuotientGroup.mk' I.goursatFst)) (e.surjective.comp (QuotientGroup.mk'_surjective _))
  have hide (v : K) : ((1 : J),v.val) ∈ H := by
    have hv : v ∈ I.goursatSnd := hall ▸ Subgroup.mem_top v
    obtain ⟨h,he⟩ := Subgroup.mem_goursatSnd.mp hv
    have heq : h.val = (1,v.val) := Prod.ext (congrArg (fun z : J × K => z.1) he) (congrArg (fun z : J × K => z.2.val) he)
    exact heq ▸ h.property
  apply le_antisymm (fun x hx => ⟨Subgroup.mem_top _,Subgroup.mem_map_of_mem _ hx⟩)
  rintro ⟨j,v⟩ ⟨_,hv⟩
  obtain ⟨h,hh⟩ := hfirst j
  have hmem : h.val.2 ∈ K := Subgroup.mem_map_of_mem (MonoidHom.snd ..) h.property
  have hmul := H.mul_mem h.property (hide ⟨_,K.mul_mem (K.inv_mem hmem) hv⟩)
  have he : h.val * (1,h.val.2⁻¹*v) = (j,v) := Prod.ext (by simpa using hh) (by simp)
  exact he ▸ hmul

theorem card_mixed_packet_extensions_le {J : Type*} [Group J] [Finite J]
    (hJ : BinaryTripleExterior J) (c t : ℕ) :
    Nat.card {H : Subgroup (J × MixedTernaryPacket c t) //
      Function.Surjective (fun h : H => h.val.1) ∧ ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2.2 i)} ≤
      mixedPacketBound c t := by
  let X := {H : Subgroup (J × MixedTernaryPacket c t) //
    Function.Surjective (fun h : H => h.val.1) ∧ ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2.2 i)}
  let Y := {K : Subgroup (MixedTernaryPacket c t) // ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i)}
  let proj (H : X) : Y := ⟨H.val.map (MonoidHom.snd ..),fun i v => by
    obtain ⟨h,he⟩ := H.property.2 i v
    exact ⟨(MonoidHom.snd ..).subgroupMap H.val h,he⟩⟩
  have hi : Function.Injective proj := by
    intro H U he
    apply Subtype.ext
    rw [mixed_packet_splits hJ H.val H.property.1 H.property.2,
      mixed_packet_splits hJ U.val U.property.1 U.property.2]
    exact congrArg (fun z : Y => (⊤ : Subgroup J).prod z.val) he
  exact (Nat.card_le_card_of_injective proj hi).trans (card_mixed_ternary_packet_le c t)

end Erdos1162
end M710

section M716
open Equiv MulAction

namespace Erdos1162

noncomputable def pointStabilizerComplementEquiv {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) :
    SubMulAction.ofStabilizer U x ≃ Fin (w-1) :=
  Finite.equivFinOfCardEq (by rw [SubMulAction.nat_card_ofStabilizer_eq,Nat.card_fin])

noncomputable def pointStabilizerLabel {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) : Fin (w-1) ↪ Fin w :=
  (pointStabilizerComplementEquiv U x).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

theorem pointStabilizerLabel_ne {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) (i : Fin (w-1)) :
    pointStabilizerLabel U x i ≠ x :=
  ((pointStabilizerComplementEquiv U x).symm i).property

private theorem pointStabilizerLabel_equiv_apply {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) (y : SubMulAction.ofStabilizer U x) :
    pointStabilizerLabel U x (pointStabilizerComplementEquiv U x y) = y.val :=
  congrArg Subtype.val ((pointStabilizerComplementEquiv U x).symm_apply_apply y)

noncomputable def pointStabilizerAction {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) :
    stabilizer U x →* Perm (Fin (w-1)) :=
  (pointStabilizerComplementEquiv U x).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (stabilizer U x) (SubMulAction.ofStabilizer U x))

theorem pointStabilizerAction_apply {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w)
    (g : stabilizer U x) (i : Fin (w-1)) :
    g.val • pointStabilizerLabel U x i =
      pointStabilizerLabel U x (pointStabilizerAction U x g i) := by
  let e := pointStabilizerComplementEquiv U x
  change (g • e.symm i : SubMulAction.ofStabilizer U x).val =
    (e.symm (e (g • e.symm i))).val
  rw [e.symm_apply_apply]

theorem pointStabilizerAction_injective {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) :
    Function.Injective (pointStabilizerAction U x) := by
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro y
  by_cases hy : y = x
  · subst y
    exact g.property.trans h.property.symm
  · let a : SubMulAction.ofStabilizer U x := ⟨y,hy⟩
    let i := pointStabilizerComplementEquiv U x a
    have hi : pointStabilizerLabel U x i = y := pointStabilizerLabel_equiv_apply U x a
    change g.val • y = h.val • y
    rw [← hi,pointStabilizerAction_apply,pointStabilizerAction_apply,he]

noncomputable def pointStabilizerComparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) : Subgroup (Perm (Fin (w-1))) :=
  (pointStabilizerAction U x).range

theorem quotient_has_point_stabilizer_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) (M : Subgroup U) [M.Normal]
    [IsPretransitive M (Fin w)] :
    ∃ p : pointStabilizerComparator U x →* U ⧸ M, Function.Surjective p := by
  let q := QuotientGroup.mk' M
  let K := stabilizer U x
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m,hm⟩ := MulAction.exists_smul_eq M x (g • x)
    change (m.val : U) • x = g • x at hm
    have hmem : m.val⁻¹ * g ∈ K := by
      change (m.val⁻¹ * g) • x = x
      rw [mul_smul,← hm,inv_smul_smul]
    refine ⟨⟨m.val⁻¹ * g,hmem⟩,?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).mpr m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul,map_inv,hmq,inv_one,one_mul]
  let e := MonoidHom.ofInjective (pointStabilizerAction_injective U x)
  exact ⟨(q.comp K.subtype).comp e.symm.toMonoidHom,hq.comp e.symm.surjective⟩

theorem primitive_two_transitive_of_fixing_complement {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (B : Set (Fin w)) (h₂ : 2 ≤ B.ncard) (hproper : B.ncard < w)
    (htrans : IsPretransitive (fixingSubgroup U Bᶜ) (SubMulAction.ofFixingSubgroup U Bᶜ)) :
    IsMultiplyPretransitive U (Fin w) 2 := by
  have hcard : B.ncard + Bᶜ.ncard = w := by
    simpa only [Nat.card_fin] using Set.ncard_add_ncard_compl B
  exact hU.is_two_pretransitive (s := Bᶜ) (n := Bᶜ.ncard-1)
    (by omega) (by rw [Nat.card_fin]; omega) htrans

theorem primitive_no_independently_transitive_proper_suborbit {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (x : Fin w) (B : Set (Fin w)) (hx : x ∉ B) (h₂ : 2 ≤ B.ncard)
    (hproper : B.ncard < w-1)
    (hstable : ∀ (g : stabilizer U x) {y : Fin w}, y ∈ B → g.val • y ∈ B)
    (htrans : IsPretransitive (fixingSubgroup U Bᶜ) (SubMulAction.ofFixingSubgroup U Bᶜ)) :
    False := by
  have htwo := primitive_two_transitive_of_fixing_complement U hU B h₂ (by omega) htrans
  obtain ⟨y,hy⟩ := (Set.ncard_pos (s := B)).mp (show 0 < B.ncard by omega)
  have hz : ∃ z : Fin w, z ≠ x ∧ z ∉ B := by
    by_contra! hn
    have hsub : ({x} : Set (Fin w))ᶜ ⊆ B := fun z hz =>
      hn z (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hz)
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_compl,Set.ncard_singleton,Nat.card_fin] at hcard
    exact (not_le_of_gt hproper) hcard
  obtain ⟨z,hzx,hzB⟩ := hz
  have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
  obtain ⟨g,hgx,hgy⟩ := is_two_pretransitive_iff.mp htwo hxy hzx.symm
  exact hzB (hgy ▸ hstable ⟨g,hgx⟩ hy)

theorem pointStabilizerComparator_no_transitive_proper_localKernel
    {w v : ℕ} (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (x : Fin w) (u : Fin v ↪ Fin (w-1)) (V : Subgroup (Perm (Fin v)))
    (hlocal : InducesLocalAction (pointStabilizerComparator U x) u V)
    (h₂ : 2 ≤ v) (hproper : v < w-1)
    (hkernel : IsPretransitive (localKernel (pointStabilizerComparator U x) u V) (Fin v)) :
    False := by
  let label := pointStabilizerLabel U x
  let B : Set (Fin w) := Set.range (u.trans label)
  have hcard : B.ncard = v := by
    rw [Set.ncard_range_of_injective (u.trans label).injective,Nat.card_fin]
  have hx : x ∉ B := by
    rintro ⟨i,hi⟩
    exact pointStabilizerLabel_ne U x (u i) hi
  have hstable (g : stabilizer U x) {y : Fin w} (hy : y ∈ B) : g.val • y ∈ B := by
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨l,hl⟩ := hlocal.1 (pointStabilizerAction U x g) ⟨g,rfl⟩
    refine ⟨l.val i,?_⟩
    change label (u (l.val i)) = g.val • label (u i)
    rw [pointStabilizerAction_apply,hl]
  have ht : IsPretransitive (fixingSubgroup U Bᶜ) (SubMulAction.ofFixingSubgroup U Bᶜ) := by
    classical
    constructor
    intro a b
    have ha : a.val ∈ B := by
      simpa only [SubMulAction.mem_ofFixingSubgroup_iff,Set.mem_compl_iff,not_not]
        using a.property
    have hb : b.val ∈ B := by
      simpa only [SubMulAction.mem_ofFixingSubgroup_iff,Set.mem_compl_iff,not_not]
        using b.property
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨m,hm⟩ := hkernel.exists_smul_eq i j
    let p : Perm (Fin (w-1)) := Perm.viaEmbeddingHom u m.val.val
    have hp : p ∈ pointStabilizerComparator U x := m.property
    obtain ⟨g,hg⟩ := hp
    have hgfix : g.val ∈ fixingSubgroup U Bᶜ := by
      apply (mem_fixingSubgroup_iff U).mpr
      intro y hy
      by_cases hyx : y = x
      · subst y
        exact g.property
      · let a : SubMulAction.ofStabilizer U x := ⟨y,hyx⟩
        let k := pointStabilizerComplementEquiv U x a
        have hky : label k = y := pointStabilizerLabel_equiv_apply U x a
        have hku : k ∉ Set.range u := by
          rintro ⟨l,hl⟩
          exact hy ⟨l,(congrArg label hl).trans hky⟩
        rw [← hky,pointStabilizerAction_apply,hg]
        change label (Perm.viaEmbeddingHom u m.val.val k) = label k
        rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply_of_notMem _ _ _ hku]
    refine ⟨⟨g.val,hgfix⟩,Subtype.ext ?_⟩
    change g.val • a.val = b.val
    change label (u i) = a.val at hi
    change label (u j) = b.val at hj
    rw [← hi,← hj,pointStabilizerAction_apply,hg]
    change label (Perm.viaEmbeddingHom u m.val.val (u i)) = label (u j)
    rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]
    exact congrArg (label ∘ u) hm
  exact primitive_no_independently_transitive_proper_suborbit U hU x B hx
    (hcard.symm ▸ h₂) (hcard.symm ▸ hproper) hstable ht

end Erdos1162
end M716

section M729
namespace Erdos1162

private theorem parity_evenLift (b : ZMod 2) : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) b) = 0 := by
  revert b
  decide

private theorem evenLift_add (b c : ZMod 2) : ((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) (b + c) = ((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) b + ((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) c := by
  revert b c
  decide

private theorem evenLift_div_two (z : ZMod 4) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) z = 0 → ((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) ((z.val / 2 : ℕ) : ZMod 2) = z := by
  revert z
  decide

private theorem div_two_evenLift (b : ZMod 2) : (((((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) b).val / 2 : ℕ) : ZMod 2) = b := by
  revert b
  decide

private theorem evenLift_parity (z : ZMod 4) : ((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) z) = z + z := by
  revert z
  decide

def cyclicFourPacketParity (a : ℕ) : CyclicFourPower a →* Multiplicative (Fin a → ZMod 2) where
  toFun x := Multiplicative.ofAdd (fun i => (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (x.toAdd i))
  map_one' := funext fun _ => ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).map_zero
  map_mul' x y := funext fun i => ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).map_add (x.toAdd i) (y.toAdd i)

@[simp] theorem cyclicFourPacketParity_apply {a : ℕ} (x : CyclicFourPower a) (i : Fin a) :
    (cyclicFourPacketParity a x).toAdd i = ZMod.cast (x.toAdd i) := rfl

theorem cyclicFourPacketParity_surjective (a : ℕ) : Function.Surjective (cyclicFourPacketParity a) := by
  intro b
  choose x hx using fun i => ZMod.castHom_surjective (by decide : 2 ∣ 4) (b.toAdd i)
  exact ⟨Multiplicative.ofAdd x, funext hx⟩

def cyclicFourPacketParityKernel (a : ℕ) :
    Multiplicative (Fin a → ZMod 2) ≃* (cyclicFourPacketParity a).ker where
  toFun b :=
    ⟨Multiplicative.ofAdd (fun i => ((fun b : ZMod 2 => 2 * (ZMod.val b : ZMod 4))) (b.toAdd i)),
      by exact funext fun i => parity_evenLift (b.toAdd i)⟩
  invFun x := Multiplicative.ofAdd (fun i => ((x.val.toAdd i).val / 2 : ℕ))
  left_inv b := by exact funext fun i => div_two_evenLift (b.toAdd i)
  right_inv x := by
    apply Subtype.ext
    funext i
    exact evenLift_div_two (x.val.toAdd i) (congrFun x.property i)
  map_mul' b c := by
    exact Subtype.ext (funext fun i => evenLift_add (b.toAdd i) (c.toAdd i))

theorem cyclicFourPacketParityKernel_parity (a : ℕ) (x : CyclicFourPower a) :
    (cyclicFourPacketParityKernel a (cyclicFourPacketParity a x)).val = x ^ 2 := by
  rw [pow_two]
  funext i
  exact evenLift_parity (x.toAdd i)

end Erdos1162
end M729

section M759
open Equiv

namespace Erdos1162

def InducesLocalActionOverAxis {n w : ℕ} (H : Subgroup (Perm (Fin n)))
    (u : Fin w ↪ Fin n) (U : Subgroup (Perm (Fin w))) (N : Subgroup U) : Prop :=
  InducesLocalAction H u U ∧ N ≤ localKernel H u U

private theorem card_fixed_support_over_axis_le {b w v : ℕ}
    (u : Fin w ↪ Fin (b+w)) (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (p : U →* Perm (Fin v)) (hp : p.ker ≤ N) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // InducesLocalActionOverAxis H u U N} ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let G := Perm (Fin b)
  let E := inducedLocalActionEquiv u U
  let Src := {H : Subgroup (Perm (Fin (b+w))) // InducesLocalActionOverAxis H u U N}
  let pull (H : Src) := E.symm ⟨H.val, H.property.1⟩
  let proj : G × U →* G × Perm (Fin v) := (MonoidHom.id G).prodMap p
  let e : Fin b ⊕ Fin v ≃ Fin (b+v) := Fintype.equivFinOfCardEq (by simp)
  let coord : G × Perm (Fin v) →* Perm (Fin (b+v)) :=
    e.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin b) (Fin v))
  have hcoord : Function.Injective coord :=
    e.permCongrHom.injective.comp Perm.sumCongrHom_injective
  have hker (H : Src) : proj.ker ≤ (pull H).2.val := by
    have hAxis := inducedLocalActionEquiv_localKernel u U (pull H)
    have he : E (pull H) = ⟨H.val, H.property.1⟩ := E.apply_symm_apply _
    rw [he] at hAxis
    rintro ⟨g, a⟩ hga
    have h : (g, p a) = (1, 1) := hga
    have hg : g = 1 := congrArg Prod.fst h
    have ha : a ∈ p.ker := congrArg Prod.snd h
    have hl : a ∈ (pull H).2.val.goursatSnd :=
      hAxis ▸ H.property.2 (hp ha)
    rw [hg]
    exact Subgroup.mem_goursatSnd.mp hl
  let encode (H : Src) : Subgroup (Perm (Fin (b+v))) :=
    ((pull H).2.val.map proj).map coord
  have he : Function.Injective encode := by
    intro H H' hh
    have hm := Subgroup.map_injective hcoord hh
    have hs := congrArg (Subgroup.comap proj) hm
    rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq,
      sup_eq_left.mpr (hker H), sup_eq_left.mpr (hker H')] at hs
    have horig (H : Src) : (pull H).2.val.map (supportAction u U) = H.val := by
      rw [← inducedLocalActionEquiv_apply_subgroup]
      exact congrArg Subtype.val (E.apply_symm_apply _)
    apply Subtype.ext
    rw [← horig H, ← horig H', hs]
  exact Nat.card_le_card_of_injective encode he

theorem card_local_actions_over_axis_le (b w v : ℕ)
    (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (p : U →* Perm (Fin v)) (hp : p.ker ≤ N) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalActionOverAxis H u U N} ≤
      (b+w).descFactorial w * Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalActionOverAxis H u U N}
  let Rows (u : Fin w ↪ Fin (b+w)) :=
    {H : Subgroup (Perm (Fin (b+w))) // InducesLocalActionOverAxis H u U N}
  let mark (H : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨H.property.choose, H.val, H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h => Subtype.ext
    (congrArg (fun x : Σ u : Fin w ↪ Fin (b+w), Rows u => x.2.val) h)
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), Nat.card (Subgroup (Perm (Fin (b+v)))) :=
      Finset.sum_le_sum fun u _ => card_fixed_support_over_axis_le u U N p hp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin]
      rfl

end Erdos1162
end M759

section M774
open Equiv
open scoped BigOperators

namespace Erdos1162

theorem card_conjClasses_le_sum_kernel_weights {G T : Type*} [Group G] [Group T]
    [Finite G] [Finite T] (p : G →* T) (hp : Function.Surjective p) (W : T → ℕ)
    (hW : ∀ x : G, Nat.card {k : p.ker // Commute x (k : G)} ≤ W (p x)) :
    Nat.card (ConjClasses G) ≤ ∑ t ∈ @Finset.univ T (Fintype.ofFinite T), W t := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  have hc (x : G) : Nat.card {y : G // Commute x y} ≤ Nat.card T * W (p x) := by
    let C := Subgroup.centralizer ({x} : Set G)
    let q := p.comp C.subtype
    let e : {y : G // Commute x y} ≃ C := Equiv.subtypeEquivRight fun y =>
      ⟨fun hy => Subgroup.mem_centralizer_singleton_iff.mpr hy.symm,
        fun hy => (Subgroup.mem_centralizer_singleton_iff.mp hy).symm⟩
    let f (a : q.ker) : {k : p.ker // Commute x (k : G)} :=
      ⟨⟨a.val.val,a.property⟩,(Subgroup.mem_centralizer_singleton_iff.mp a.val.property).symm⟩
    have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun k : {k : p.ker // Commute x (k : G)} => (k.val : G)) h))
    have hk := (Nat.card_le_card_of_injective f hf).trans (hW x)
    rw [Nat.card_congr e,← Subgroup.card_ker_mul_card_range q,mul_comm (Nat.card T)]
    exact Nat.mul_le_mul hk q.range.card_le_card_group
  have hs : (∑ x : G, W (p x)) = Nat.card p.ker * ∑ t : T, W t := by
    let (t : T) : Fintype {x : G // p x = t} := Fintype.ofFinite _
    let a := Equiv.sigmaFiberEquiv (fun x : G => p x)
    have he : (∑ z : Σ t : T, {x : G // p x = t}, W z.1) = ∑ x : G, W (p x) :=
      Fintype.sum_equiv a _ _ (fun z => congrArg W z.2.property.symm)
    rw [← he,Fintype.sum_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (∑ _ : {x : G // p x = t}, W t) = Nat.card p.ker * W t
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    exact congrArg (fun z : ℕ => z * W t) (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hp t))
  have hcp := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : G => Commute a b))
  rw [card_comm_eq_card_conjClasses_mul_card,Nat.card_sigma] at hcp
  have hG := Subgroup.card_ker_mul_card_of_surjective hp
  have hbound : Nat.card (ConjClasses G) * Nat.card G ≤ (∑ t : T, W t) * Nat.card G := by
    calc
      _ ≤ ∑ x : G, Nat.card T * W (p x) :=
        hcp.le.trans (Finset.sum_le_sum (fun x _ => hc x))
      _ = _ := by rw [← Finset.mul_sum,hs,← hG]; ring
  exact Nat.le_of_mul_le_mul_right hbound (Nat.card_pos (α := G))

namespace CyclicBlockCoordinates

theorem card_conjClasses_le_pair_colouring_mass {X I : Type*} [Finite X] [Finite I]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) :
    Nat.card (ConjClasses U) ≤ BinaryColouringWeight.mass (fun t : F.blockPerm.range => t.val) := by
  classical
  let p := F.blockPerm.rangeRestrict
  let W (t : F.blockPerm.range) := Nat.card (BinaryColouringWeight.Fixed t.val)
  let c : ZMod 2 ≃ Bool := Fintype.equivOfCardEq (by simp [ZMod.card])
  have hW (x : U) : Nat.card {k : p.ker // Commute x (k : U)} ≤ W (p x) := by
    have hker : p.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
    let base (a : {k : p.ker // Commute x (k : U)}) : F.blockKernel := ⟨a.val.val,hker ▸ a.val.property⟩
    let encode (a : {k : p.ker // Commute x (k : U)}) : BinaryColouringWeight.Fixed (p x).val :=
      ⟨fun i => c (F.displacement (base a) i),fun i => by
        have hc : MulAut.conjNormal x (base a) = base a := by
          apply Subtype.ext
          change x * a.val.val * x⁻¹ = a.val.val
          rw [a.property.eq,mul_assoc,mul_inv_cancel,mul_one]
        have hb : F.displacement (MulAut.conjNormal x (base a) : U) (F.blockPerm x i) =
            F.displacement (base a) ((F.blockPerm x)⁻¹ (F.blockPerm x i)) := by
          rw [MulAut.conjNormal_apply]; exact F.displacement_conj x (base a).2 _
        rw [hc,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at hb
        exact congrArg c hb⟩
    apply Nat.card_le_card_of_injective encode
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have he : base a = base b := F.displacementVector_injective (congrArg Multiplicative.ofAdd (funext
      (fun i => c.injective (congrArg (fun z : BinaryColouringWeight.Fixed (p x).val => z.val i) h))))
    exact congrArg (fun k : F.blockKernel => (k : U)) he
  let : Fintype F.blockPerm.range := Fintype.ofFinite _
  rw [BinaryColouringWeight.mass_eq_sum]
  exact card_conjClasses_le_sum_kernel_weights p F.blockPerm.rangeRestrict_surjective W hW

end CyclicBlockCoordinates
end Erdos1162
end M774

section M791
namespace Erdos1162

def dihedralPairExchange : dihedralBlock →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd ((dihedralBlockQuotient g).toAdd 0)
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

theorem dihedralPairExchange_surjective : Function.Surjective dihedralPairExchange := by
  intro b
  obtain ⟨g, hg⟩ := dihedralBlockQuotient_surjective (Multiplicative.ofAdd fun _ => b.toAdd)
  exact ⟨g, congrArg (fun z : Multiplicative (Fin 2 → ZMod 2) =>
    Multiplicative.ofAdd (z.toAdd 0)) hg⟩

def matchedDihedral : Subgroup (dihedralBlock × dihedralBlock) where
  carrier := {g | dihedralPairExchange g.1 = dihedralPairExchange g.2}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change dihedralPairExchange (a.1 * b.1) = dihedralPairExchange (a.2 * b.2)
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change dihedralPairExchange a.1⁻¹ = dihedralPairExchange a.2⁻¹
    rw [map_inv, map_inv]
    exact congrArg Inv.inv ha

@[simp] theorem mem_matchedDihedral (g : dihedralBlock × dihedralBlock) :
    g ∈ matchedDihedral ↔ dihedralPairExchange g.1 = dihedralPairExchange g.2 := Iff.rfl

theorem matchedDihedral_fst_surjective :
    Function.Surjective (fun g : matchedDihedral => g.val.1) :=
  fun g => ⟨⟨(g, g), rfl⟩, rfl⟩

theorem matchedDihedral_snd_surjective :
    Function.Surjective (fun g : matchedDihedral => g.val.2) :=
  fun g => ⟨⟨(g, g), rfl⟩, rfl⟩

end Erdos1162
end M791

section M813
open Equiv

namespace Erdos1162

abbrev SymmetricTripleProduct (b t : ℕ) := Perm (Fin b) × (Fin t → symmetricBlock 3)
abbrev TripleSignProduct (b t : ℕ) := Perm (Fin b) × (Fin t → Multiplicative (Fin 1 → ZMod 2))

def tripleSignMap (b t : ℕ) : SymmetricTripleProduct b t →* TripleSignProduct b t :=
  (MonoidHom.id _).prodMap (blockMap fun _ => symmetricBlockSign 3)

theorem tripleSignMap_surjective (b t : ℕ) : Function.Surjective (tripleSignMap b t) := by
  rintro ⟨g,v⟩
  have h (i : Fin t) := symmetricBlockSign_surjective 3 (v i)
  choose x hx using h
  exact ⟨(g,x),Prod.ext rfl (funext hx)⟩

private def tripleSignKernelEquiv (b t : ℕ) :
    (tripleSignMap b t).ker ≃ (Fin t → (symmetricBlockSign 3).ker) where
  toFun g i := ⟨g.val.2 i, congrFun (congrArg Prod.snd (MonoidHom.mem_ker.mp g.property)) i⟩
  invFun x := ⟨(1,fun i => (x i).val), Prod.ext rfl (funext fun i => (x i).property)⟩
  left_inv g := Subtype.ext (Prod.ext
    (congrArg Prod.fst (MonoidHom.mem_ker.mp g.property)).symm rfl)
  right_inv _ := rfl

theorem card_tripleSignMap_ker (b t : ℕ) : Nat.card (tripleSignMap b t).ker = 3^t := by
  rw [Nat.card_congr (tripleSignKernelEquiv b t), Nat.card_fun, Nat.card_fin, threeBlockSign_card_ker]

def equalBlockLabel (d t : ℕ) : (Σ _ : Fin t, Fin d) ≃ Fin (d*t) :=
  (Equiv.sigmaEquivProd _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm t d)))

noncomputable def symmetricPacket (d t : ℕ) : (Fin t → symmetricBlock d) →* Perm (Fin (d*t)) :=
  (labelledPermHom (equalBlockLabel d t)).comp (blockMap fun _ => (symmetricBlock d).subtype)

private theorem symmetricPacket_injective (d t : ℕ) : Function.Injective (symmetricPacket d t) := by
  apply (labelledPermHom_injective (equalBlockLabel d t)).comp
  intro x y h
  exact funext fun i => Subtype.ext (congrFun h i)

noncomputable def placeSymmetricTriples {b t : ℕ} (u : Fin (3*t) ↪ Fin (b+3*t)) :
    SymmetricTripleProduct b t →* Perm (Fin (b+3*t)) :=
  (supportChart u).permCongrHom.toMonoidHom.comp <| (Perm.sumCongrHom _ _).comp <|
    ((symmetricPacket 3 t).prodMap (MonoidHom.id _)).comp MulEquiv.prodComm.toMonoidHom

noncomputable def signPairEquiv :
    symmetricBlock 2 ≃* Multiplicative (Fin 1 → ZMod 2) :=
  MulEquiv.ofBijective (symmetricBlockSign 2) ⟨(MonoidHom.ker_eq_bot_iff _).mp
    (Subgroup.card_eq_one.mp cyclicBlockSign_card_ker), symmetricBlockSign_surjective 2⟩

noncomputable def realizeTripleSigns (b t : ℕ) : TripleSignProduct b t →* Perm (Fin (b+2*t)) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_comm (2*t) b))).permCongrHom.toMonoidHom.comp <|
    (Perm.sumCongrHom _ _).comp <|
    (((symmetricPacket 2 t).comp (blockMap fun _ => signPairEquiv.symm.toMonoidHom)).prodMap
      (MonoidHom.id _)).comp MulEquiv.prodComm.toMonoidHom

theorem realizeTripleSigns_injective (b t : ℕ) : Function.Injective (realizeTripleSigns b t) := by
  let h₁ : (Fin t → Multiplicative (Fin 1 → ZMod 2)) →* Perm (Fin (2*t)) :=
    (symmetricPacket 2 t).comp (blockMap fun _ => signPairEquiv.symm.toMonoidHom)
  have h₁i : Function.Injective h₁ := by
    apply (symmetricPacket_injective 2 t).comp
    exact fun _ _ h => funext fun i => signPairEquiv.symm.injective (congrFun h i)
  have h₂i : Function.Injective (h₁.prodMap (MonoidHom.id (Perm (Fin b)))) :=
    Function.Injective.prodMap h₁i (fun _ _ h => h)
  exact (finSumFinEquiv.trans (finCongr (Nat.add_comm (2*t) b))).permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp (h₂i.comp MulEquiv.prodComm.injective))

def HasBinarySignTriplePacket (b t : ℕ) (H : Subgroup (Perm (Fin (b+3*t)))) : Prop :=
  ∃ (u : Fin (3*t) ↪ Fin (b+3*t)) (S : Subgroup (SymmetricTripleProduct b t)),
    IsPGroup 2 (S.map (tripleSignMap b t)) ∧ S.map (placeSymmetricTriples u) = H

def repeatedTripleLiftBound (t : ℕ) : ℕ := ((t+1)*3^((t+1)^2/4))*3^t

theorem card_hasBinarySignTriplePacket_le (b t : ℕ) :
    Nat.card {H // HasBinarySignTriplePacket b t H} ≤
      (b+3*t).descFactorial (3*t) *
        (Nat.card (Subgroup (Perm (Fin (b+2*t)))) * repeatedTripleLiftBound t) := by
  classical
  let A := {H : Subgroup (Perm (Fin (b+3*t))) // HasBinarySignTriplePacket b t H}
  let B := {S : Subgroup (SymmetricTripleProduct b t) // IsPGroup 2 (S.map (tripleSignMap b t))}
  let Code := (Fin (3*t) ↪ Fin (b+3*t)) × B
  let build (z : Code) := z.2.val.map (placeSymmetricTriples z.1)
  have hw (H : A) : ∃ z : Code, build z = H.val := by
    obtain ⟨u,S,hS,hH⟩ := H.property
    exact ⟨(u,⟨S,hS⟩),hH⟩
  have hinj : Function.Injective (fun H : A => (hw H).choose) := fun H J e =>
    Subtype.ext ((hw H).choose_spec.symm.trans ((congrArg build e).trans (hw J).choose_spec))
  have hodd : Odd (Nat.card (tripleSignMap b t).ker) := by
    rw [card_tripleSignMap_ker]
    exact (by decide : Odd (3:ℕ)).pow
  have hcard := card_binary_image_subgroups_le_of_odd_ker (tripleSignMap b t)
    (tripleSignMap_surjective b t) hodd
  have hQ : Nat.card (Subgroup (TripleSignProduct b t)) ≤ Nat.card (Subgroup (Perm (Fin (b+2*t)))) :=
    Nat.card_le_card_of_injective _ (Subgroup.map_injective (realizeTripleSigns_injective b t))
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hker := card_subgroups_pGroup_le 3 t (card_tripleSignMap_ker b t)
  apply (Nat.card_le_card_of_injective _ hinj).trans
  change Nat.card Code ≤ _
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (3*t) ↪ Fin (b+3*t)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul hQ
    (Nat.mul_le_mul hker (card_tripleSignMap_ker b t).le)))

end Erdos1162
end M813

section M817
open scoped BigOperators MonoidAlgebra Polynomial

namespace Erdos1162

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem mem_of_symm_mem_of_span_singleton_eq_top (ρ : Representation k G V) (g : G)
    (v : Module.AEval' (ρ g)) (hv : Submodule.span k[X] {v} = ⊤) (W : Subrepresentation ρ)
    (hW : (Module.AEval'.of (ρ g)).symm v ∈ W) (x : V) : x ∈ W := by
  let Q := Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, W.apply_mem_toSubmodule g⟩
  have hvQ : v ∈ Q := (Module.AEval.mem_mapSubmodule_apply k V (ρ g)).mpr hW
  have hQ : ⊤ ≤ Q := hv ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvQ)
  have hx : Module.AEval'.of (ρ g) x ∈ Q := hQ Submodule.mem_top
  have hxW := (Module.AEval.mem_mapSubmodule_apply k V (ρ g)).mp hx
  rw [LinearEquiv.symm_apply_apply] at hxW
  exact hxW

theorem uniform_of_polynomial_cyclic
    (ρ : Representation k G V) (g : G) (v : Module.AEval' (ρ g))
    (hv : Submodule.span k[X] {v} = ⊤) :
    SubrepresentationsGeneratedByAtMost ρ 1 := by
  intro M
  let Q := Module.AEval.mapSubmodule k V (ρ g) ⟨M.toSubmodule, M.apply_mem_toSubmodule g⟩
  let f := LinearMap.toSpanSingleton k[X] (Module.AEval' (ρ g)) v
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_toSpanSingleton]
    exact hv
  let : Q.IsPrincipal := Submodule.IsPrincipal.of_comap f hf Q
  let w := Submodule.IsPrincipal.generator Q
  let e : Module.AEval' (M.toRepresentation g) ≃ₗ[k[X]] Q :=
    Module.AEval.restrict_equiv_mapSubmodule (ρ g) M.toSubmodule (M.apply_mem_toSubmodule g)
  let u : Q := ⟨w,Submodule.IsPrincipal.generator_mem Q⟩
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr
    ⟨fun _ => (Module.AEval'.of (M.toRepresentation g)).symm (e.symm u), fun W hW =>
      mem_of_symm_mem_of_span_singleton_eq_top M.toRepresentation g (e.symm u) ?_ W (hW 0)⟩
  apply top_unique
  intro x _
  have hx := (Submodule.IsPrincipal.mem_iff_eq_smul_generator Q).mp (e x).property
  obtain ⟨a,ha⟩ := hx
  have h : e x = a • u := Subtype.ext ha
  have h' : x = a • e.symm u := by
    simpa only [map_smul,LinearEquiv.symm_apply_apply] using congrArg e.symm h
  rw [h']
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private theorem uniform_of_power_span
    (ρ : Representation k G V) (g : G) (v : V)
    (hv : Submodule.span k (Set.range fun n : ℕ => ρ (g^n) v) = ⊤) :
    SubrepresentationsGeneratedByAtMost ρ 1 := by
  let e := Module.AEval'.of (ρ g)
  let S : Submodule k[X] (Module.AEval' (ρ g)) := Submodule.span k[X] {e v}
  let T : Submodule k V := (S.restrictScalars k).comap e.toLinearMap
  have hspan : Submodule.span k (Set.range fun n : ℕ => ρ (g^n) v) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change e (ρ (g^n) v) ∈ S
    have h := S.smul_mem (Polynomial.X^n : k[X]) (Submodule.subset_span (Set.mem_singleton (e v)))
    rw [Module.AEval'.X_pow_smul_of,← map_pow] at h
    exact h
  rw [hv] at hspan
  apply uniform_of_polynomial_cyclic ρ g (e v)
  apply top_unique
  intro x _
  have hx : e.symm x ∈ T := hspan (Submodule.mem_top)
  change e (e.symm x) ∈ S at hx
  simpa only [LinearEquiv.apply_symm_apply] using hx

theorem uniform_of_cyclic_family {I : Type*}
    (ρ : Representation k G V) (g : G) (b : I → V)
    (hspan : Submodule.span k (Set.range b) = ⊤)
    (σ : Equiv.Perm I) (a : I → kˣ) (i₀ : I)
    (hmove : ∀ i, ρ g (b i) = (a i : k) • b (σ i))
    (hcycle : ∀ i, ∃ n : ℕ, (σ^n) i₀ = i) :
    SubrepresentationsGeneratedByAtMost ρ 1 := by
  have hpower (n : ℕ) : ∃ c : kˣ, ρ (g^n) (b i₀) = (c : k) • b ((σ^n) i₀) := by
    induction n with
    | zero => exact ⟨1,by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*a ((σ^n) i₀),?_⟩
      rw [pow_succ' g,map_mul,Module.End.mul_apply,hc,map_smul,hmove,pow_succ' σ]
      simp only [Equiv.Perm.mul_apply,Units.val_mul,mul_smul]
  apply uniform_of_power_span ρ g (b i₀)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨n,hn⟩ := hcycle i
  obtain ⟨c,hc⟩ := hpower n
  have hm : ρ (g^n) (b i₀) ∈ Submodule.span k (Set.range fun n : ℕ => ρ (g^n) (b i₀)) :=
    Submodule.subset_span ⟨n,rfl⟩
  rw [hc,hn] at hm
  have h := Submodule.smul_mem _ (↑c⁻¹ : k) hm
  change b i ∈ Submodule.span k (Set.range fun n : ℕ => ρ (g^n) (b i₀))
  simpa only [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] using h

private theorem coordinate_sum {I : Type*} [Fintype I] [DecidableEq I] (v : I → k) :
    (∑ i, v i • (Pi.single i 1 : I → k)) = v := by
  simpa only [Pi.basisFun_equivFun,LinearEquiv.refl_apply,Pi.basisFun_apply] using
    (Pi.basisFun k I).sum_equivFun v

theorem cyclic_monomial_uniform {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Representation k G (I → k)) (g : G) (σ : Equiv.Perm I) (a : I → kˣ) (i₀ : I)
    (hact : ∀ (v : I → k) (i : I), ρ g v i = (a i : k) * v (σ.symm i))
    (hcycle : ∀ i, ∃ n : ℕ, (σ^n) i₀ = i) :
    SubrepresentationsGeneratedByAtMost ρ 1 ∧
      SubrepresentationsGeneratedByAtMost ρ.dual 1 := by
  classical
  have hcoord (i : I) (v : I → k) :
      (ρ g⁻¹ v) i = (↑((a (σ i))⁻¹) : k) * v (σ i) := by
    have h : ρ g (ρ g⁻¹ v) = v := by
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    have h' := congrFun h (σ i)
    rw [hact,Equiv.symm_apply_apply] at h'
    have h'' := congrArg ((↑((a (σ i))⁻¹) : k) * ·) h'
    simpa only [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] using h''
  let b (i : I) : I → k := Pi.single i 1
  let d (i : I) : Module.Dual k (I → k) := LinearMap.proj i
  have hb : Submodule.span k (Set.range b) = ⊤ := by
    apply top_unique
    intro v _
    rw [← coordinate_sum v]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  have hd : Submodule.span k (Set.range d) = ⊤ := by
    apply top_unique
    intro f _
    have he : (∑ i, f (b i) • d i) = f := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,d,LinearMap.proj_apply,smul_eq_mul]
      calc
        _ = ∑ i, v i * f (b i) := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        _ = _ := by
          conv_rhs => rw [← coordinate_sum v]
          simp only [map_sum,map_smul,smul_eq_mul,b]
    rw [← he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  constructor
  · apply uniform_of_cyclic_family ρ g b hb σ (fun i => a (σ i)) i₀ _ hcycle
    intro i
    funext j
    rw [hact]
    change (a j : k) * (Pi.single i (1 : k) : I → k) (σ.symm j) =
      (a (σ i) : k) * (Pi.single (σ i) (1 : k) : I → k) j
    by_cases h : j = σ i
    · subst j
      rw [Equiv.symm_apply_apply,Pi.single_eq_same,Pi.single_eq_same]
    · have h' : σ.symm j ≠ i := fun he => h (σ.symm_apply_eq.mp he)
      rw [Pi.single_eq_of_ne h',Pi.single_eq_of_ne h,mul_zero,mul_zero]
  · apply uniform_of_cyclic_family ρ.dual g d hd σ (fun i => (a (σ i))⁻¹) i₀ _ hcycle
    intro i
    apply LinearMap.ext
    intro v
    change (ρ g⁻¹ v) i = _
    exact hcoord i v

theorem cyclic_wreath_scalar_uniform {D Q I : Type*} [Group D] [Group Q]
    [MulAction Q I] [Fintype I] [DecidableEq I]
    (φ : G →* WreathProduct D Q I) (ℓ : Representation k D k)
    (g : G) (i₀ : I) (hcycle : ∀ i, ∃ n : ℕ, (φ g).right^n • i₀ = i) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation φ ℓ) 1 ∧
      SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation φ ℓ).dual 1 := by
  let σ := MulAction.toPermHom Q I (φ g).right
  let scalar (i : I) : k := ℓ ((φ g).left i) 1
  have hnz (i : I) : scalar i ≠ 0 := by
    intro h
    have he : ℓ ((φ g).left i)⁻¹ (ℓ ((φ g).left i) 1) = 1 := by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,ℓ.map_one,Module.End.one_apply]
    change ℓ ((φ g).left i)⁻¹ (scalar i) = 1 at he
    rw [h,map_zero] at he
    exact zero_ne_one he
  let a (i : I) : kˣ := Units.mk0 (scalar i) (hnz i)
  apply cyclic_monomial_uniform (wreathCoordinateRepresentation φ ℓ) g σ a i₀
  · intro v i
    rw [wreathCoordinateRepresentation_apply]
    let x := v ((φ g).right⁻¹ • i)
    change ℓ ((φ g).left i) x = scalar i * x
    conv_lhs => rw [← mul_one x]
    change ℓ ((φ g).left i) (x • (1 : k)) = scalar i * x
    rw [map_smul,smul_eq_mul,mul_comm]
  · intro i
    obtain ⟨n,hn⟩ := hcycle i
    refine ⟨n,?_⟩
    change ((MulAction.toPermHom Q I (φ g).right)^n) i₀ = i
    rw [← map_pow]
    exact hn

end Erdos1162
end M817

section M821
open Equiv MulAction

namespace Erdos1162

theorem quartet_binary_dual_orbit_of_card_three {G : Type} [Group G] [Finite G]
    (ρ : Representation (ZMod 2) G QuartetBinaryPlane) (hG : Nat.card G = 3)
    (hρ : Function.Injective ρ) :
    ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
      ∀ w : Module.Dual (ZMod 2) QuartetBinaryPlane, w ≠ 0 → ∃ g : G, ρ.dual g v = w := by
  classical
  have hdual : Function.Injective ρ.dual := by
    intro g h hg
    have he : ρ g⁻¹ = ρ h⁻¹ := by
      apply LinearMap.ext
      intro v
      funext i
      exact LinearMap.congr_fun (LinearMap.congr_fun hg (LinearMap.proj i)) v
    exact inv_injective (hρ he)
  let V := Module.Dual (ZMod 2) QuartetBinaryPlane
  let X := {v : V // v ≠ 0}
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Fintype V := Fintype.ofFinite _
  let : MulAction G X := {
    smul := fun g v => ⟨ρ.dual g v.val, by
      intro h
      apply v.property
      have hh := congrArg (ρ.dual g⁻¹) h
      change (ρ.dual g⁻¹ * ρ.dual g) v.val = 0 at hh
      rw [← map_mul, inv_mul_cancel, map_one] at hh
      exact hh⟩
    one_smul := fun v => Subtype.ext (by
      change ρ.dual 1 v.val = v.val
      rw [map_one]
      rfl)
    mul_smul := fun g h v => Subtype.ext (by
      change ρ.dual (g*h) v.val = ρ.dual g (ρ.dual h v.val)
      rw [map_mul]
      rfl) }
  have hX : Nat.card X = 3 := by
    change Nat.card {v : V // ¬ v = 0} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
    change 2^Module.finrank (ZMod 2) (Module.Dual (ZMod 2) QuartetBinaryPlane) - _ = 3
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun, Fintype.card_subtype_eq]
    decide
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨x,hx⟩ : ∃ x : X, g • x ≠ x := by
    by_contra h
    apply hg
    apply hdual
    apply LinearMap.ext
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero]
    · have hh : g • (⟨v,hv⟩ : X) = ⟨v,hv⟩ := not_ne_iff.mp fun hz => h ⟨⟨v,hv⟩,hz⟩
      rw [map_one]
      exact congrArg Subtype.val hh
  let O := orbit G x
  let x₀ : O := ⟨x,mem_orbit_self x⟩
  let x₁ : O := ⟨g • x,⟨g,rfl⟩⟩
  let : Nontrivial O := ⟨⟨x₁,x₀,fun h => hx (congrArg Subtype.val h)⟩⟩
  have hdvd : Nat.card O ∣ 3 := by
    have h := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod, hG] at h
    exact ⟨_,h.symm⟩
  have hcard : Nat.card O = 3 := ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left
    (Nat.ne_of_gt Finite.one_lt_card)
  let : Fintype O := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  have hs : Function.Surjective (Subtype.val : O → X) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hX]⟩).2
  refine ⟨x.val,x.property,fun w hw => ?_⟩
  obtain ⟨y,hy⟩ := hs ⟨w,hw⟩
  have hm : (⟨w,hw⟩ : X) ∈ orbit G x := hy ▸ y.property
  obtain ⟨a,ha⟩ := mem_orbit_iff.mp hm
  exact ⟨a,congrArg Subtype.val ha⟩

theorem quartet_pairing_sign_kernel_card_three (L : Subgroup (Perm (Fin 3)))
    (hL : 3 ∣ Nat.card L) : Nat.card (Equiv.Perm.sign.comp L.subtype).ker = 3 := by
  let σ := Equiv.Perm.sign.comp L.subtype
  let f : σ.ker →* alternatingGroup (Fin 3) :=
    (L.subtype.comp σ.ker.subtype).codRestrict _ (fun g => g.property)
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : alternatingGroup (Fin 3) => z.val) h))
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [hA] at hd
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
  · exfalso
    have hQ := σ.ker.card_eq_card_quotient_mul_card_subgroup
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange σ).toEquiv, h, mul_one] at hQ
    have hZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
    have hh := σ.range.card_subgroup_dvd_card
    rw [hZ, ← hQ] at hh
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (hL.trans hh)
  · exact h

theorem quartet_pairing_cubic_dual_orbit (L : Subgroup (Perm (Fin 3))) (hL : 3 ∣ Nat.card L) :
    let N := (Equiv.Perm.sign.comp L.subtype).ker
    let ρ := quartetPairingRepresentation.comp (L.subtype.comp N.subtype)
    ∃ v : Module.Dual (ZMod 2) QuartetBinaryPlane, v ≠ 0 ∧
      ∀ w : Module.Dual (ZMod 2) QuartetBinaryPlane, w ≠ 0 →
        ∃ g : N, (Representation.dual ρ) g v = w :=
  quartet_binary_dual_orbit_of_card_three _ (quartet_pairing_sign_kernel_card_three L hL)
    (quartetPairingRepresentation_injective.comp
      (Subtype.val_injective.comp Subtype.val_injective))

end Erdos1162
end M821

section M841
namespace Erdos1162.AbelianOrbit

private theorem mixed_orbit_bounds {m a u : ℕ} (hu : Odd u) (h : 2^a * u ≤ max 1 m) :
    (16*a + (if m=2 ∨ m=4 then 0 else m) ≤ 8*m) ∧ u^3 ≤ 3^(m - 2*a) := by
  have hup : 0 < u := Nat.pos_of_ne_zero (fun he => by simp [he] at hu)
  have ht : 2^a ≤ max 1 m := (Nat.le_mul_of_pos_right _ hup).trans h
  constructor
  · by_cases hm : m = 0
    · subst m
      have ha : a = 0 := by
        by_contra! hpos
        have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
        simp only [max_eq_left (by decide : 0 ≤ 1), pow_one] at *
        omega
      simp [ha]
    · apply binary_orbit_dimension_deficit
      rwa [max_eq_right (by omega : 1 ≤ m)] at ht
  · by_cases hu₁ : u = 1
    · subst u
      rw [one_pow]
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    · have h₂ : 2 ≤ u := by omega
      have hm : 1 ≤ m := by
        have hh := Nat.le_mul_of_pos_left u (Nat.two_pow_pos a)
        omega
      rw [max_eq_right hm] at h
      have hh := (Nat.mul_le_mul_right u (Nat.lt_two_pow_self (n := a))).trans h
      have ha := Nat.mul_le_mul_left a h₂
      rw [Nat.succ_mul] at hh
      exact (cube_le_three_pow u).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem exists_mixed_orbit_parameters {n : ℕ} (f : Fin n → Fin n)
    (L : ∀ i, Subgroup (Equiv.Perm (Fiber f i)))
    (hL : ∀ i, Nat.card (L i) ≤ max 1 (Nat.card (Fiber f i))) :
    ∃ a u : ℕ, Nat.card (∀ i, L i) = 2^a * u ∧ Odd u ∧
      16*a + badPointCount f ≤ 8*n ∧ u ≤ 3^((n-2*a)/3+1) := by
  classical
  let m (i : Fin n) := Nat.card (Fiber f i)
  choose a u ho he using fun i => Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := L i)).ne'
  have hl (i : Fin n) := mixed_orbit_bounds (m := m i) (a := a i) (u := u i) (ho i)
    ((he i).symm.trans_le (hL i))
  refine ⟨∑ i, a i, ∏ i, u i, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_pi]
    simp only [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · exact Finset.prod_induction u Odd (fun _ _ hx hy => hx.mul hy) odd_one (fun i _ => ho i)
  · have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hl i).1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, show ∑ i, m i = n from sum_fibers f] at ht
    exact ht
  · have hsum : (∑ i, (m i - 2*a i)) + 2 * (∑ i, a i) = n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hi (i : Fin n) : 2*a i ≤ m i := by have := (hl i).1; omega
      simpa only [Nat.sub_add_cancel (hi _)] using sum_fibers f
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
    calc
      _ = ∏ i, u i ^ 3 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ i, 3^(m i - 2*a i) := Finset.prod_le_prod' (fun i _ => (hl i).2)
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

end Erdos1162.AbelianOrbit
end M841

section M842
namespace Erdos1162

private theorem odd_subgroup_growth {G : Type*} [Group G] [Finite G] (hG : Odd (Nat.card G)) :
    SubgroupGrowth G 3 := by
  intro A B h
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le h.le
  have hodd : Odd d := hG.of_dvd_nat ((show d ∣ Nat.card B from ⟨_, hd.trans (Nat.mul_comm ..)⟩).trans
    B.card_subgroup_dvd_card)
  have hgt : Nat.card A < Nat.card B := lt_of_not_ge fun hba =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le hba)
  have hne : d ≠ 1 := by rintro rfl; simp [hd] at hgt
  have hthree : 3 ≤ d := by
    rw [Nat.odd_iff] at hodd
    omega
  rw [hd, Nat.mul_comm (Nat.card A)]
  exact Nat.mul_le_mul_right _ hthree

theorem card_subgroups_odd_le {G : Type*} [Group G] [Finite G]
    (a : ℕ) (hodd : Odd (Nat.card G)) (horder : Nat.card G ≤ 3 ^ a) :
    Nat.card (Subgroup G) ≤ (a + 1) * 3 ^ ((a + 1) ^ 2 / 4) := by
  classical
  let F (b : Fin (a + 1)) := {H : Subgroup G // Nat.log 3 (Nat.card H) = b.val}
  let forget (x : Σ b, F b) := x.2.val
  have hs : Function.Surjective forget := by
    intro H
    have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      ((Nat.pow_log_le_self 3 (Nat.card_pos (α := H)).ne').trans (H.card_le_card_group.trans horder))
    exact ⟨⟨⟨_, Nat.lt_succ_of_le hb⟩, H, rfl⟩, rfl⟩
  calc
    _ ≤ Nat.card (Σ b, F b) := Nat.card_le_card_of_surjective forget hs
    _ = ∑ b, Nat.card (F b) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (a + 1), 3 ^ ((a + 1) ^ 2 / 4) := by
      apply Finset.sum_le_sum
      intro b _
      apply rank_count_le_quarter_sq_pow (by decide : 0 < 3) (Nat.le_of_lt_succ b.isLt)
      calc
        _ ≤ (Nat.card G) ^ b.val := by
          apply card_subgroup_family_mul_le_tuples (fun H : Subgroup G => Nat.log 3 (Nat.card H) = b.val)
          intro H hH
          rw [← hH]
          exact generatingTuples_card_lower_of_growth (by decide : 2 ≤ 3)
            (Nat.pow_log_le_self 3 (Nat.card_pos (α := H)).ne')
            (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)
            (odd_subgroup_growth (hodd.of_dvd_nat H.card_subgroup_dvd_card))
        _ ≤ (3 ^ a) ^ b.val := Nat.pow_le_pow_left horder b.val
        _ = 3 ^ (a * b.val) := (pow_mul ..).symm
    _ = _ := by simp

end Erdos1162
end M842

section M849
namespace Erdos1162.AbelianOrbit

abbrev ComponentChoices {n : ℕ} (f : Fin n → Fin n) :=
  ∀ i, {K : Subgroup (Equiv.Perm (Fiber f i)) // Group.rank K ≤ Nat.log 2 n}

private theorem card_small_fiber_groups {α : Type*} [Finite α] (hm : Nat.card α ≤ 4) :
    Nat.card (Subgroup (Equiv.Perm α)) ≤ 2 ^ (24 : ℕ) := by
  classical
  let := Fintype.ofFinite α
  let toSet (K : Subgroup (Equiv.Perm α)) := (K : Set (Equiv.Perm α))
  have hi : Function.Injective toSet := SetLike.coe_injective
  have hc := Nat.card_le_card_of_injective toSet hi
  have hc : Nat.card (Subgroup (Equiv.Perm α)) ≤ 2^(Nat.card α).factorial := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_perm] using hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) (Nat.factorial_le hm))

theorem componentChoices_card_bound {n : ℕ} (f : Fin n → Fin n) :
    Nat.card (ComponentChoices f) ≤ 2^(24*n) *
      n^(badPointCount f * Nat.log 2 n) := by
  classical
  let m (i : Fin n) := Nat.card (Fiber f i)
  let b (i : Fin n) := if m i = 2 ∨ m i = 4 then 0 else m i
  have h (i : Fin n) :
      Nat.card {K : Subgroup (Equiv.Perm (Fiber f i)) // Group.rank K ≤ Nat.log 2 n} ≤
      2^24 * n^(b i * Nat.log 2 n) := by
    by_cases hgood : m i = 2 ∨ m i = 4
    · have hb : b i = 0 := if_pos hgood
      simp only [hb, Nat.zero_mul, pow_zero, Nat.mul_one]
      exact (Finite.card_subtype_le _).trans (card_small_fiber_groups (by change m i ≤ 4; omega))
    · have hm : m i ≤ n := by simpa only [Nat.card_fin] using Finite.card_subtype_le (fun x => f x = i)
      have hc := card_subgroup_rank_le_le_pow (Equiv.Perm (Fiber f i)) (Nat.log 2 n)
      rw [Nat.card_perm] at hc
      have hb : b i = m i := if_neg hgood
      rw [hb, pow_mul]
      exact hc.trans ((Nat.pow_le_pow_left ((m i).factorial_le_pow.trans (Nat.pow_le_pow_left hm _)) _).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i, 2 ^ 24 * n ^ (b i * Nat.log 2 n) := Finset.prod_le_prod' (fun i _ => h i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
      simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rfl

abbrev ImageProduct {n : ℕ} {f : Fin n → Fin n} (c : ComponentChoices f) := ∀ i, (c i).val

def imageRealize {n : ℕ} {f : Fin n → Fin n} (c : ComponentChoices f) : ImageProduct c →* Equiv.Perm (Fin n) :=
  (combine f).comp {
    toFun := fun g i => (g i).val
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

theorem exists_abelian_images {n : ℕ} (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    [IsMulCommutative H] : ∃ (f : Fin n → Fin n) (c : ComponentChoices f),
      IsOrbitLabel f ∧ IsMulCommutative (ImageProduct c) ∧
      (∀ i, Nat.card (c i).val ≤ max 1 (Nat.card (Fiber f i))) ∧ H ≤ (imageRealize c).range := by
  let f := label H
  let L (i : Fin n) := (restrict H i).range
  have hr (i : Fin n) : Nat.card (L i) ≤ max 1 (Nat.card (Fiber f i)) := by
    by_cases h : Nonempty (Fiber f i)
    · exact (card_range_le_fiber H (regularOrbitImages_of_commutative H) i h.some).trans (le_max_right ..)
    · let := not_nonempty_iff.mp h
      rw [Nat.card_unique (α := L i)]
      exact le_max_left ..
  have hd (i : Fin n) : Group.rank (L i) ≤ Nat.log 2 n :=
    (rank_le_natLog_card _).trans (Nat.log_mono_right ((hr i).trans (max_le hn (by
      simpa only [Nat.card_fin] using Finite.card_subtype_le (fun x => f x = i)) )))
  let c : ComponentChoices f := fun i => ⟨L i, hd i⟩
  refine ⟨f, c, ?_, ?_, hr, ?_⟩
  · intro x
    change (Quotient.mk _ (Quotient.mk _ x).out).out = (Quotient.mk _ x).out
    rw [Quotient.out_eq]
  · apply IsMulCommutative.of_comm
    intro x y
    funext i
    obtain ⟨a, ha⟩ := (x i).property
    obtain ⟨b, hb⟩ := (y i).property
    apply Subtype.ext
    change (x i).val * (y i).val = (y i).val * (x i).val
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm' a b]
  · intro x hx
    let s : ImageProduct c := fun i => ⟨restrict H i ⟨x, hx⟩, ⟨⟨x, hx⟩,rfl⟩⟩
    exact ⟨s, Equiv.ext fun _ => rfl⟩

end Erdos1162.AbelianOrbit
end M849

section M893
open MulAction
open scoped BigOperators MonoidAlgebra

namespace Erdos1162

variable {G D Q I k V : Type*} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V] [Finite I]

theorem wreath_coordinate_generatedBy_orbits
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (hvector : ∀ i : I, ∃ v : V, ∀ z : V, z ≠ 0 → ∃ g : G,
      (ρ g).right • i = i ∧ ℓ ((ρ g).left i) v = z)
    {n : ℕ} (hcount : letI := MulAction.compHom I (wreathTopHom ρ)
      Nat.card (orbitRel.Quotient G I) ≤ n) :
    GeneratedByAtMost (wreathCoordinateRepresentation ρ ℓ) n := by
  classical
  let : MulAction G I := MulAction.compHom I (wreathTopHom ρ)
  let O := orbitRel.Quotient G I
  let : Fintype O := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let R := wreathCoordinateRepresentation ρ ℓ
  choose v hv using hvector
  let seed (o : O) : R.asModule := R.asModuleEquiv.symm (Pi.single o.out (v o.out))
  let S : Submodule k[G] R.asModule := Submodule.span k[G] (Set.range seed)
  let P : Subrepresentation R := Subrepresentation.ofSubmodule' S
  have hseed (o : O) : Pi.single o.out (v o.out) ∈ P.toSubmodule := by
    change seed o ∈ S
    exact Submodule.subset_span ⟨o,rfl⟩
  have hlocal (o : O) (z : V) : Pi.single o.out z ∈ P.toSubmodule := by
    by_cases hz : z = 0
    · rw [hz, Pi.single_zero]
      exact Submodule.zero_mem _
    · obtain ⟨g,hg,hz'⟩ := hv o.out z hz
      have h := P.apply_mem_toSubmodule g (hseed o)
      change wreathCoordinateRepresentation ρ ℓ g (Pi.single o.out (v o.out)) ∈ P.toSubmodule at h
      rw [wreathCoordinateRepresentation_single, hg, hz'] at h
      exact h
  have hsingle (i : I) (z : V) : Pi.single i z ∈ P.toSubmodule := by
    let : Setoid I := orbitRel G I
    let o : O := Quotient.mk' i
    have he : (Quotient.mk' o.out : O) = Quotient.mk' i := Quotient.out_eq' o
    have hr : orbitRel G I i o.out := Quotient.exact he.symm
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hr)
    change (ρ g).right • o.out = i at hg
    let a := (ρ g).left i
    have ha : ℓ a (ℓ a⁻¹ z) = z := by
      change (ℓ a * ℓ a⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have h := P.apply_mem_toSubmodule g (hlocal o (ℓ a⁻¹ z))
    change wreathCoordinateRepresentation ρ ℓ g (Pi.single o.out (ℓ a⁻¹ z)) ∈ P.toSubmodule at h
    rw [wreathCoordinateRepresentation_single, hg, ha] at h
    exact h
  have hspan : S = ⊤ := by
    apply top_unique
    intro z _
    change R.asModuleEquiv z ∈ P.toSubmodule
    rw [← Finset.univ_sum_single (R.asModuleEquiv z)]
    exact Submodule.sum_mem _ (fun i _ => hsingle i (R.asModuleEquiv z i))
  exact GeneratedByAtMost.of_card_le seed (by
    rwa [← Nat.card_eq_fintype_card]) hspan

end Erdos1162
end M893

section M911
open MulAction
open scoped BigOperators MonoidAlgebra

namespace Erdos1162

open WreathProduct

variable {G D Q I k V : Type*} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V] [Finite I]

theorem wreath_coordinate_generatedBy_of_orbit_basis
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    {ι : Type*} [Fintype ι] (basis : Module.Basis ι k V)
    {n : ℕ} (hcount : letI := MulAction.compHom I (wreathTopHom ρ)
      Nat.card (orbitRel.Quotient G I) * Fintype.card ι ≤ n) :
    GeneratedByAtMost (wreathCoordinateRepresentation ρ ℓ) n := by
  classical
  let : MulAction G I := MulAction.compHom I (wreathTopHom ρ)
  let O := orbitRel.Quotient G I
  let : Fintype O := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let R := wreathCoordinateRepresentation ρ ℓ
  let seed (a : O × ι) : R.asModule := R.asModuleEquiv.symm (Pi.single a.1.out (basis a.2))
  let S : Submodule k[G] R.asModule := Submodule.span k[G] (Set.range seed)
  let P : Subrepresentation R := Subrepresentation.ofSubmodule' S
  have hlocal (o : O) (z : V) : Pi.single o.out z ∈ P.toSubmodule := by
    let f := LinearMap.single k (fun _ : I => V) o.out
    have hle : Submodule.span k (Set.range basis) ≤ P.toSubmodule.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change seed (o,j) ∈ S
      exact Submodule.subset_span ⟨(o,j),rfl⟩
    apply hle
    rw [basis.span_eq]
    exact Submodule.mem_top
  have hsingle (i : I) (z : V) : Pi.single i z ∈ P.toSubmodule := by
    let : Setoid I := orbitRel G I
    let o : O := Quotient.mk' i
    have he : (Quotient.mk' o.out : O) = Quotient.mk' i := Quotient.out_eq' o
    have hr : orbitRel G I i o.out := Quotient.exact he.symm
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hr)
    change (ρ g).right • o.out = i at hg
    let a := (ρ g).left i
    have ha : ℓ a (ℓ a⁻¹ z) = z := by
      change (ℓ a * ℓ a⁻¹) z = z
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    have h := P.apply_mem_toSubmodule g (hlocal o (ℓ a⁻¹ z))
    change wreathCoordinateRepresentation ρ ℓ g (Pi.single o.out (ℓ a⁻¹ z)) ∈ P.toSubmodule at h
    rw [wreathCoordinateRepresentation_single,hg,ha] at h
    exact h
  have hspan : S = ⊤ := by
    apply top_unique
    intro z _
    change R.asModuleEquiv z ∈ P.toSubmodule
    rw [← Finset.univ_sum_single (R.asModuleEquiv z)]
    exact Submodule.sum_mem _ (fun i _ => hsingle i (R.asModuleEquiv z i))
  exact GeneratedByAtMost.of_card_le seed (by
    rwa [Fintype.card_prod,← Nat.card_eq_fintype_card (α := O)]) hspan

end Erdos1162
end M911

section M961
open Equiv MulAction
open scoped IsMulCommutative commutatorElement

namespace Erdos1162

theorem ternary_extension_embeds_symmetricThree_times_two {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hA : Nat.card A = 3)
    (hQ : Nat.card (G ⧸ A) ≤ 4) (hsq : ∀ q : G ⧸ A, q^2 = 1)
    (hconj : Nat.card (G ⧸ A) = 4 → ∃ (g : G) (a : A), g*a.val ≠ a.val*g) :
    ∃ f : G →* (Perm (Fin 3) × Multiplicative (ZMod 2)), Function.Injective f := by
  classical
  let Q := G ⧸ A
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQgroup : IsPGroup 2 Q := isPGroup_iff_pow_pow_eq_one.mpr fun q =>
    ⟨1,by simpa only [pow_one] using hsq q⟩
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp hQgroup
  have hd' : d ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (by simpa only [← hd] using hQ)
  have hQcases : Nat.card Q = 1 ∨ Nat.card Q = 2 ∨ Nat.card Q = 4 := by
    interval_cases d <;> simp_all
  have hG : Nat.card G = Nat.card Q * 3 := by
    rw [← hA]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup A
  let P : Sylow 2 G := Classical.choice inferInstance
  have hP : (P : Subgroup G).index = 3 := by
    rw [Subgroup.index_eq_card_div,P.card_eq_multiplicity,hG,hd,
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),add_zero,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]
  let X := G ⧸ (P : Subgroup G)
  let e : X ≃ Fin 3 := Finite.equivFinOfCardEq (P.1.index_eq_card.symm.trans hP)
  let π : G →* Perm (Fin 3) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
  have hKle : π.ker ≤ (P : Subgroup G) := by
    intro g hg
    have he : MulAction.toPermHom G X g = 1 := by
      apply e.permCongrHom.injective
      rw [map_one]
      change π g = 1
      exact MonoidHom.mem_ker.mp hg
    rw [← MulAction.stabilizer_quotient (P : Subgroup G)]
    exact MulAction.mem_stabilizer_iff.mpr
      (Equiv.congr_fun he ((1 : G) : X))
  have hAgroup : IsPGroup 3 A := IsPGroup.iff_card.mpr ⟨1,by simpa using hA⟩
  have hdis : Disjoint A (P : Subgroup G) :=
    IsPGroup.disjoint_of_coprime hAgroup P.isPGroup' (by decide)
  have hone {g : G} (ha : g ∈ A) (hg : g ∈ π.ker) : g = 1 :=
    Subgroup.disjoint_def.mp hdis ha (hKle hg)
  let πA := π.rangeRestrict.comp A.subtype
  have hπA : Function.Injective πA := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro a ha
    exact Subgroup.mem_bot.mpr (Subtype.ext
      (hone a.property (MonoidHom.mem_ker.mpr
        (congrArg Subtype.val (MonoidHom.mem_ker.mp ha)))))
  have hdiv : 3 ∣ Nat.card π.range := by
    simpa only [hA] using Subgroup.card_dvd_of_injective πA hπA
  have hlarge : 3 ≤ Nat.card π.range := Nat.le_of_dvd Nat.card_pos hdiv
  have hsize : Nat.card π.ker ≤ 2 := by
    have hmul := Subgroup.card_ker_mul_card_range π
    by_cases hfour : Nat.card Q = 4
    · have hcard : Nat.card π.range = 6 := by
        have hupper : Nat.card π.range ≤ 6 := π.range.card_le_card_group.trans
          (by rw [Nat.card_perm,Nat.card_fin]; decide)
        suffices hne : Nat.card π.range ≠ 3 by omega
        intro hthree
        let : IsCyclic π.range := isCyclic_of_prime_card hthree
        let : IsMulCommutative π.range := inferInstance
        obtain ⟨g,a,ha⟩ := hconj hfour
        have hcomm : ⁅g,a.val⁆ ∈ A := (Subgroup.commutator_le_right ⊤ A)
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) a.property)
        have hker : ⁅g,a.val⁆ ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
          exact congrArg Subtype.val (mul_comm' (π.rangeRestrict g) (π.rangeRestrict a.val))
        exact ha (commutatorElement_eq_one_iff_mul_comm.mp (hone hcomm hker))
      rw [hG,hfour,hcard] at hmul
      omega
    · have hG' : Nat.card G ≤ 6 := by rw [hG]; omega
      have hh := Nat.mul_le_mul_left (Nat.card π.ker) hlarge
      omega
  have hdet : ∃ χ : G →* Multiplicative (ZMod 2),
      Function.Injective (χ.comp π.ker.subtype) := by
    rcases subsingleton_or_nontrivial π.ker with hsub | hnontriv
    · exact ⟨1,fun _ _ _ => hsub.allEq _ _⟩
    let : Nontrivial π.ker := hnontriv
    obtain ⟨k,hk⟩ := exists_ne (1 : π.ker)
    let q := QuotientGroup.mk' A
    have hqk : q k.val ≠ 1 := fun h =>
      hk (Subtype.ext (hone ((QuotientGroup.eq_one_iff k.val).mp h) k.property))
    have hinv (z : Q) : z⁻¹ = z :=
      inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq z)
    let : IsMulCommutative Q := ⟨⟨fun a b => by
      rw [← hinv (a*b),mul_inv_rev,hinv b,hinv a]⟩⟩
    let : Module (ZMod 2) (Additive Q) := zmodModule hsq
    have hk' : (Additive.ofMul (q k.val) : Additive Q) ≠ 0 :=
      fun h => hqk (Additive.ofMul.injective h)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hk'
    let χ : G →* Multiplicative (ZMod 2) := l.toAddMonoidHom.toMultiplicative.comp q
    let χK := χ.comp π.ker.subtype
    have hne : χK k ≠ 1 := by
      intro h
      exact hl (congrArg Multiplicative.toAdd h)
    have hrange : 1 < Nat.card χK.range := χK.range.one_lt_card_iff_ne_bot.mpr (by
      intro h
      exact hne (Subgroup.mem_bot.mp (h ▸ (show χK k ∈ χK.range from ⟨k,rfl⟩))))
    have hmul := Subgroup.card_ker_mul_card_range χK
    have hh := Nat.mul_le_mul_left (Nat.card χK.ker) (show 2 ≤ Nat.card χK.range from hrange)
    have hkpos : 0 < Nat.card χK.ker := Nat.card_pos
    have hkcard : Nat.card χK.ker = 1 := by omega
    exact ⟨χ,(MonoidHom.ker_eq_bot_iff χK).mp (χK.ker.eq_bot_of_card_eq hkcard)⟩
  obtain ⟨χ,hχ⟩ := hdet
  let f := π.prod χ
  refine ⟨f,(MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr ?_)⟩
  intro g hg
  have hπg : g ∈ π.ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp hg))
  have hχg : χ g = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hg)
  have hg' : (⟨g,hπg⟩ : π.ker) = 1 :=
    hχ (hχg.trans (map_one (χ.comp π.ker.subtype)).symm)
  exact Subgroup.mem_bot.mpr (congrArg Subtype.val hg')

theorem ternary_extension_embeds_five {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hA : Nat.card A = 3)
    (hQ : Nat.card (G ⧸ A) ≤ 4) (hsq : ∀ q : G ⧸ A, q^2 = 1)
    (hconj : Nat.card (G ⧸ A) = 4 → ∃ (g : G) (a : A), g*a.val ≠ a.val*g) :
    ∃ f : G →* Perm (Fin 5), Function.Injective f := by
  obtain ⟨f,hf⟩ := ternary_extension_embeds_symmetricThree_times_two A hA hQ hsq hconj
  let C := Multiplicative (ZMod 2)
  let e : C ≃ Fin 2 := Finite.equivFinOfCardEq
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))
  let ρ := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom C C)
  have hρ : Function.Injective ρ := e.permCongrHom.injective.comp MulAction.toPerm_injective
  let θ := (MonoidHom.id (Perm (Fin 3))).prodMap ρ
  have hθ : Function.Injective θ := Function.Injective.prodMap Function.injective_id hρ
  let l : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  exact ⟨l.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp (θ.comp f)),
    l.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp (hθ.comp hf))⟩

end Erdos1162
end M961

section M1034
open Equiv MulAction

namespace Erdos1162

theorem no_support_four_involution_of_transitive_nine
    (M : Subgroup (Perm (Fin 9))) [IsPretransitive M (Fin 9)]
    (hthree : ∀ g ∈ M, ¬ g.IsThreeCycle) (hfive : ∀ g ∈ M, orderOf g ≠ 5) :
    ∀ g ∈ M, g ^ 2 = 1 → g.support.card ≠ 4 :=
  no_support_four_involution_of_pairing_bounds M
    (no_support_four_involution_pair_odd_intersection M hthree hfive)

end Erdos1162
end M1034

section M1048
open Equiv MulAction

namespace Erdos1162

open WreathProduct

variable [Fact (Nat.Prime 5)]

def affineFiveScalarRepresentation : Representation (ZMod 5) (ZMod 5)ˣ (ZMod 5) where
  toFun u := LinearMap.lsmul (ZMod 5) (ZMod 5) u.val
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

@[simp] theorem affineFiveScalarRepresentation_apply (u : (ZMod 5)ˣ) (x : ZMod 5) :
    affineFiveScalarRepresentation u x = u.val*x := rfl

private theorem affine_five_scalar_top_embedding {Q I : Type*} [Group Q] [Finite I]
    [MulAction Q I] [FaithfulSMul Q I] (hI : Nat.card I = 2) :
    ∃ f : ((ZMod 5)ˣ × Q) →* Perm (Fin 6), Function.Injective f := by
  have hc : Nat.card (ZMod 5)ˣ = 4 := by rw [Nat.card_units,Nat.card_zmod]
  let e : (ZMod 5)ˣ ⊕ I ≃ Fin 6 := Finite.equivFinOfCardEq (by rw [Nat.card_sum,hc,hI])
  let f := (MulAction.toPermHom (ZMod 5)ˣ (ZMod 5)ˣ).prodMap (MulAction.toPermHom Q I)
  refine ⟨e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp f),?_⟩
  exact e.permCongrHom.injective.comp (Perm.sumCongrHom_injective.comp
    (MulAction.toPerm_injective.prodMap MulAction.toPerm_injective))

theorem two_five_affine_scalar_comparator_of_eigenline
    {A Q I : Type*} [Group A] [Group Q] [Finite I] [MulAction Q I] [FaithfulSMul Q I]
    (ρ : A →* WreathProduct (ZMod 5)ˣ Q I)
    (hρ : Function.Injective ρ)
    (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : Nat.card I = 2)
    (v : I → ZMod 5) (hv : v ≠ 0)
    (hspan : ∀ a : A, ∃ c : ZMod 5, ∀ i : I,
      ((ρ a).left i).val * v ((ρ a).right⁻¹ • i) = c*v i) :
    ∃ f : A →* Perm (Fin 6), Function.Injective f := by
  classical
  obtain ⟨i₀,hi₀⟩ : ∃ i : I, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hne (i : I) : v i ≠ 0 := by
    obtain ⟨a,ha⟩ := hTop i₀ i
    obtain ⟨c,hc⟩ := hspan a
    intro hi
    have h := hc i
    rw [← ha,inv_smul_smul,ha,hi,mul_zero] at h
    exact (mul_ne_zero ((ρ a).left i).ne_zero hi₀) h
  let characterValue (a : A) : (ZMod 5)ˣ := (ρ a).left i₀ *
    Units.mk0 (v ((ρ a).right⁻¹ • i₀)) (hne _) * (Units.mk0 (v i₀) hi₀)⁻¹
  have hCharacterValue (a : A) :
      (characterValue a).val*v i₀ = ((ρ a).left i₀).val * v ((ρ a).right⁻¹ • i₀) := by
    simp [characterValue,mul_assoc,hi₀]
  have hCharacter (a : A) (i : I) :
      ((ρ a).left i).val * v ((ρ a).right⁻¹ • i) = (characterValue a).val*v i := by
    obtain ⟨c,hc⟩ := hspan a
    have he : (characterValue a).val = c :=
      mul_right_cancel₀ hi₀ ((hCharacterValue a).trans (hc i₀))
    rw [he]
    exact hc i
  let F := wreathCoordinateRepresentation ρ affineFiveScalarRepresentation
  have hF (a : A) : F a v = (characterValue a).val • v := by
    funext i
    exact hCharacter a i
  let χ : A →* (ZMod 5)ˣ := {
    toFun := characterValue
    map_one' := by
      apply Units.ext
      change (characterValue (1 : A)).val = 1
      apply mul_right_cancel₀ hi₀
      rw [hCharacterValue]
      simp
    map_mul' a b := by
      apply Units.ext
      change (characterValue (a*b)).val = (characterValue a).val*(characterValue b).val
      apply mul_right_cancel₀ hi₀
      have e : (characterValue (a*b)).val • v = ((characterValue a).val*(characterValue b).val) • v := by
        rw [← hF, map_mul, Module.End.mul_apply, hF, map_smul, hF,smul_smul,mul_comm]
      exact congrFun e i₀ }
  let p := χ.prod (wreathTopHom ρ)
  have hp : Function.Injective p := by
    intro a b hab
    have hc : characterValue a = characterValue b := congrArg Prod.fst hab
    have ht : (ρ a).right = (ρ b).right := congrArg Prod.snd hab
    apply hρ
    apply SemidirectProduct.ext
    · funext i
      apply Units.ext
      apply mul_right_cancel₀ (hne ((ρ a).right⁻¹ • i))
      rw [hCharacter a i,ht,hCharacter b i,hc]
    · exact ht
  obtain ⟨f,hf⟩ := affine_five_scalar_top_embedding (Q := Q) hI
  exact ⟨f.comp p,hf.comp hp⟩

theorem two_five_affine_scalar_comparator_of_invariant_line
    {A Q I : Type*} [Group A] [Group Q] [Finite I] [MulAction Q I] [FaithfulSMul Q I]
    (ρ : A →* WreathProduct (ZMod 5)ˣ Q I)
    (hρ : Function.Injective ρ)
    (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : Nat.card I = 2)
    (M : Subrepresentation (wreathCoordinateRepresentation ρ affineFiveScalarRepresentation))
    (hM : Module.finrank (ZMod 5) M.toSubmodule = 1) :
    ∃ f : A →* Perm (Fin 6), Function.Injective f := by
  have hne : M.toSubmodule ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hM
    omega
  obtain ⟨v,hvm,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hM hvm hv
  apply two_five_affine_scalar_comparator_of_eigenline ρ hρ hTop hI v hv
  intro a
  have ha := M.apply_mem_toSubmodule a hvm
  rw [hspan] at ha
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨c,fun i => (congrFun hc i).symm⟩

theorem two_five_affine_scalar_comparator_of_reducible
    {A Q I : Type*} [Group A] [Group Q] [Finite I] [MulAction Q I] [FaithfulSMul Q I]
    (ρ : A →* WreathProduct (ZMod 5)ˣ Q I)
    (hρ : Function.Injective ρ)
    (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j)
    (hI : Nat.card I = 2)
    (M : Subrepresentation (wreathCoordinateRepresentation ρ affineFiveScalarRepresentation))
    (hM : M.toSubmodule ≠ ⊥) (hM' : M.toSubmodule ≠ ⊤) :
    ∃ f : A →* Perm (Fin 6), Function.Injective f := by
  let : Fintype I := Fintype.ofFinite I
  have hlt := Submodule.finrank_lt hM'
  rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,hI] at hlt
  obtain ⟨v,hv,hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  have hp : 0 < Module.finrank (ZMod 5) M.toSubmodule := by
    apply Module.finrank_pos_iff.mpr
    refine ⟨⟨v,hv⟩,0,?_⟩
    exact fun h => hv₀ (congrArg Subtype.val h)
  exact two_five_affine_scalar_comparator_of_invariant_line ρ hρ hTop hI M (by omega)

end Erdos1162
end M1048

section M14
open Equiv

namespace Erdos1162

namespace OrbitFibre

variable {G U Q : Type} [Group G] [Group U] [Group Q]
    {J : Subgroup G} (π : U →* Q)

private abbrev p14_project := (MonoidHom.id G).prodMap π

def quotientImage (hπ : Function.Surjective π) (S : OrbitFibre J U) : OrbitFibre J Q := by
  refine ⟨S.val.map ((MonoidHom.id G).prodMap π),?_,?_⟩
  · rw [Subgroup.map_map]
    exact S.property.1
  · rw [Subgroup.map_map]
    change S.val.map (π.comp (MonoidHom.snd ..)) = ⊤
    rw [← Subgroup.map_map,S.property.2,Subgroup.map_top_of_surjective _ hπ]

abbrev exteriorKernel (T : OrbitFibre J Q) := T.val.comap (MonoidHom.inl G Q)

abbrev FibreAbove (T : OrbitFibre J Q) :=
  {S : Subgroup (G × U) // S.map ((MonoidHom.id G).prodMap π) = T.val}

abbrev KernelRestriction (T : OrbitFibre J Q) :=
  {R : Subgroup (G × π.ker) // R.map (MonoidHom.fst ..) = exteriorKernel T}

def kernelRestriction {T : OrbitFibre J Q} (S : FibreAbove π T) : KernelRestriction π T := by
  let K := S.val.comap ((MonoidHom.id G).prodMap π.ker.subtype)
  refine ⟨K,?_⟩
  ext g
  change (∃ a ∈ K, (MonoidHom.fst G π.ker) a = g) ↔ (g,1) ∈ T.val
  rw [← S.property]
  constructor
  · rintro ⟨⟨x,k⟩,hx,rfl⟩
    exact ⟨(x,k.val),hx,Prod.ext rfl k.property⟩
  · rintro ⟨⟨x,u⟩,hx,hxu⟩
    exact ⟨(x,⟨u,congrArg Prod.snd hxu⟩),hx,congrArg Prod.fst hxu⟩

def asFibreAbove {hπ : Function.Surjective π} {T : OrbitFibre J Q}
    (S : {S : OrbitFibre J U // quotientImage π hπ S = T}) : FibreAbove π T :=
  ⟨S.val.val,congrArg Subtype.val S.property⟩

def restrictKernel {hπ : Function.Surjective π} {T : OrbitFibre J Q}
    (S : OrbitFibre J U) (he : quotientImage π hπ S = T) : OrbitFibre (exteriorKernel T) π.ker := by
  let R := kernelRestriction π (asFibreAbove π ⟨S,he⟩)
  refine ⟨R.val,R.property,?_⟩
  apply top_unique
  intro k _
  have hk : k.val ∈ S.val.map (MonoidHom.snd ..) := by rw [S.property.2]; exact Subgroup.mem_top _
  obtain ⟨⟨x,u⟩,hx,hu⟩ := hk
  change u = k.val at hu
  subst u
  exact ⟨(x,k),hx,rfl⟩

private theorem card_lifts_of_restriction [Finite G] [Finite U] [Finite Q]
    (hπ : Function.Surjective π) (T : OrbitFibre J Q)
    {X R : Type} [Finite X] [Finite R] (f : X → FibreAbove π T) (hf : Function.Injective f)
    (r : X → R) (hr : ∀ x y, r x = r y → kernelRestriction π (f x) = kernelRestriction π (f y)) :
    Nat.card X ≤ Nat.card (Set.range r) * Nat.card π.ker ^ Group.rank Q := by
  classical
  obtain ⟨D,hD,hgen⟩ := Group.rank_spec Q
  have chooseRow (q : D) : ∃ g : G, (g,q.val) ∈ T.val := by
    have hq : q.val ∈ T.val.map (MonoidHom.snd ..) := by rw [T.property.2]; exact Subgroup.mem_top _
    obtain ⟨⟨g,t⟩,ht,rfl⟩ := hq
    exact ⟨g,ht⟩
  choose g hg using chooseRow
  let u (q : Q) := (hπ q).choose
  have hu (q : Q) : π (u q) = q := (hπ q).choose_spec
  have lifts (x : X) (q : D) : ∃ k : π.ker, (g q,k.val*u q.val) ∈ (f x).val := by
    have ht : (g q,q.val) ∈ (f x).val.map (p14_project π) := by
      rw [(f x).property]
      exact hg q
    obtain ⟨⟨g',v⟩,hv,he⟩ := ht
    have he₁ : g' = g q := congrArg Prod.fst he
    have he₂ : π v = q.val := congrArg Prod.snd he
    exact ⟨⟨v*(u q.val)⁻¹,by change π _ = 1; simp [he₂,hu]⟩,by simpa [← he₁] using hv⟩
  choose k hk using lifts
  let enc (x : X) : Set.range r × (D → π.ker) := (⟨r x,x,rfl⟩,k x)
  have hi : Function.Injective enc := by
    intro x y h
    let loc := π.comp (MonoidHom.snd G U)
    let A := (f x).val ⊓ (f y).val
    have he : k x = k y := congrArg Prod.snd h
    have hrest := congrArg Subtype.val (hr x y (congrArg (fun z => z.1.val) h))
    have hA : A.map loc = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply (Subgroup.closure_le _).mpr
      intro q hq
      let i : D := ⟨q,hq⟩
      exact ⟨(g i,(k x i).val*u q),⟨hk x i,he.symm ▸ hk y i⟩,by
        change π ((k x i).val*u q) = q
        rw [map_mul,(k x i).property,one_mul,hu]⟩
    apply hf
    apply Subtype.ext
    ext z
    have hz : loc z ∈ A.map loc := by rw [hA]; exact Subgroup.mem_top _
    obtain ⟨a,ha,hea⟩ := hz
    let d := z*a⁻¹
    have hd : π d.2 = 1 := by
      change π (z.2*a.2⁻¹) = 1
      change π a.2 = π z.2 at hea
      simp [hea]
    let t : G × π.ker := (d.1,⟨d.2,hd⟩)
    have hh : d ∈ (f x).val ↔ d ∈ (f y).val := Iff.of_eq (congrArg (fun S => t ∈ S) hrest)
    have back : d*a = z := by simp [d]
    constructor
    · intro hz
      exact back ▸ (f y).val.mul_mem (hh.mp ((f x).val.mul_mem hz ((f x).val.inv_mem ha.1))) ha.2
    · intro hz
      exact back ▸ (f x).val.mul_mem (hh.mpr ((f y).val.mul_mem hz ((f y).val.inv_mem ha.2))) ha.1
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := ↥D),Fintype.card_coe,hD]
    using Nat.card_le_card_of_injective enc hi

theorem card_fibreAbove_le_range [Finite G] [Finite U] [Finite Q]
    (hπ : Function.Surjective π) (T : OrbitFibre J Q) :
    Nat.card (FibreAbove π T) ≤ Nat.card (Set.range (kernelRestriction (T := T) π)) *
      Nat.card π.ker ^ Group.rank Q :=
  card_lifts_of_restriction π hπ T id Function.injective_id (kernelRestriction π) (fun _ _ h => h)

theorem card_quotientImage_fibre_le_range [Finite G] [Finite U] [Finite Q]
    (hπ : Function.Surjective π) (T : OrbitFibre J Q) :
    Nat.card {S : OrbitFibre J U // quotientImage π hπ S = T} ≤
      Nat.card (Set.range (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
        restrictKernel π x.val x.property)) * Nat.card π.ker ^ Group.rank Q :=
  card_lifts_of_restriction π hπ T (asFibreAbove π)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun S : FibreAbove π T => S.val) h)))
    (fun x => restrictKernel π x.val x.property)
    (fun _ _ h => Subtype.ext (congrArg (fun S : OrbitFibre (exteriorKernel T) π.ker => S.val) h))

end OrbitFibre

theorem orbitQuotientMap_le_kernel_mul {G U Q : Type} [Group G] [Group U] [Group Q]
    [Finite G] [Finite U] [Finite Q] (J : Subgroup G) (π : U →* Q) (hπ : Function.Surjective π)
    (B : ℕ) (hB : ∀ F : Subgroup G, F ≤ J → Nat.card (OrbitQuotientMap F π.ker) ≤ B) :
    Nat.card (OrbitQuotientMap J U) ≤ B * Nat.card π.ker ^ Group.rank Q * Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := OrbitFibre.quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have bound (T : OrbitFibre J Q) : Nat.card (OrbitFibre T.exteriorKernel π.ker) ≤ B := by
    rw [← card_orbitQuotientMap_eq_fibre]
    apply hB
    intro g hg
    rw [← T.property.1]
    exact ⟨(g,1),hg,rfl⟩
  refine (Finset.sum_le_sum (fun T _ => (OrbitFibre.card_quotientImage_fibre_le_range π hπ T).trans
    (Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (bound T))))).trans_eq ?_
  simp [← Nat.card_eq_fintype_card,mul_comm]

theorem orbitQuotientMap_le_kernel_order {b k : ℕ} {U Q : Type} [Group U] [Finite U]
    [Group Q] [Finite Q] (J : Subgroup (Perm (Fin b))) (π : U →* Q)
    (hπ : Function.Surjective π) (hK : Nat.card π.ker ≤ 2^k) :
    Nat.card (OrbitQuotientMap J U) ≤ 2^(k*(b+2*k+Group.rank Q)) * Nat.card (OrbitQuotientMap J Q) := by
  apply (orbitQuotientMap_le_kernel_mul J π hπ _ (fun F _ => small_orbit_quotient_maps_le F π.ker hK)).trans
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)).trans_eq
  rw [← pow_mul,← pow_add]
  congr 1
  ring

end Erdos1162
end M14

section M35
open Filter
open scoped Topology

namespace Erdos1162

theorem pow_le_configuration_card (R : ℕ) (ε : Bool) :
    2 ^ ((R / 2) ^ 2) ≤ Nat.card (LabelledConfiguration R ε) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (LabelledConfiguration R ε))
  let f (S : Submodule (ZMod 2) (Fin R → ZMod 2)) : LabelledConfiguration R ε :=
    ⟨x.1, x.2.1, S⟩
  have hi : Function.Injective f := fun _ _ h => congrArg (fun z => z.2.2) h
  have hk : R / 2 ≤ R := Nat.div_le_self ..
  calc
    _ ≤ 2 ^ ((R - R / 2) * (R / 2)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ binaryRankCount R (R / 2) := pow_le_binaryRankCount _ _ hk
    _ ≤ Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := Finite.card_subtype_le _
    _ ≤ _ := Nat.card_le_card_of_injective _ hi

def lowRankCutoff (n : ℕ) : ℕ := n / (64 * (Nat.log 2 n + 1))

noncomputable def lowRankSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.rank H ≤ lowRankCutoff n}

theorem lowRankCount_mul_pow_le (n : ℕ) (hn : 12 ≤ n) :
    lowRankSubgroupCount n * 2 ^ ((n / 4) ^ 2 / 2) ≤
      Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) := by
  let k := n / 4
  let l := Nat.log 2 n + 1
  let d := lowRankCutoff n
  have hd : d * (64 * l) ≤ n := Nat.div_mul_le_self n _
  have hn' : n ≤ 5 * k := by dsimp [k]; omega
  have hde : 64 * (l * n * d) ≤ 25 * (k ^ 2) := calc
    _ = (d * (64 * l)) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hd
    _ ≤ (5*k)*(5*k) := Nat.mul_le_mul hn' hn'
    _ = _ := by ring
  have hsum : l * n * d + k^2/2 ≤ k^2 := by omega
  have hfact : n.factorial ^ d ≤ 2 ^ (l * n * d) := calc
    _ ≤ (n ^ n) ^ d := Nat.pow_le_pow_left n.factorial_le_pow d
    _ ≤ ((2 ^ l) ^ n) ^ d := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le n) d
    _ = _ := by simp only [pow_mul]
  have hcard : lowRankSubgroupCount n ≤ n.factorial ^ d := by
    simpa only [d, lowRankSubgroupCount, Nat.card_perm, Nat.card_fin] using
      card_subgroup_rank_le_le_pow (Equiv.Perm (Fin n)) (lowRankCutoff n)
  calc
    _ ≤ 2 ^ (l * n * d) * 2 ^ (k ^ 2 / 2) := Nat.mul_le_mul_right _ (hcard.trans hfact)
    _ ≤ 2 ^ (k ^ 2) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hsum
    _ ≤ _ := by
      simpa only [Nat.div_div_eq_div_mul] using
        pow_le_configuration_card (n / 2) (decide (n % 2 = 1))

theorem lowRankSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (lowRankSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ => (n / 4)^2 / 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (8 * (b + 1))] with n hn
    have h : 2 * (b + 1) ≤ n / 4 := by omega
    have h' : n/4 ≤ (n/4)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdec : Tendsto (fun n : ℕ => ((2 : ℝ) ^ ((n / 4)^2 / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hexp)
  apply squeeze_zero' _ _ hdec
  · filter_upwards with n
    rw [← card_configuration_eq_benchmark]
    positivity
  · filter_upwards [eventually_ge_atTop 12] with n hn
    rw [← card_configuration_eq_benchmark]
    have h : (lowRankSubgroupCount n : ℝ) * (2 : ℝ)^((n / 4)^2/2) ≤
        Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) := by
      exact_mod_cast lowRankCount_mul_pow_le n hn
    have hc : (0 : ℝ) < Nat.card (LabelledConfiguration (n/2) (decide (n %2 = 1))) :=
      by exact_mod_cast Nat.card_pos
    rw [← one_div, div_le_div_iff₀ hc (by positivity), one_mul]
    exact h

end Erdos1162
end M35

section M46
namespace Erdos1162

noncomputable def configurationQuotientSubgroup {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Subgroup (∀ i : ProfileBlock ε p.val, Multiplicative (Fin (profileOrbitRank i.1) → ZMod 2)) :=
  U.toAddSubgroup.toSubgroup.map (configurationQuotientEquiv p).toMonoidHom

theorem configurationQuotientSubgroup_injective {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :
    Function.Injective (configurationQuotientSubgroup p) :=
  (Subgroup.map_injective (f := (configurationQuotientEquiv p).toMonoidHom)
    (configurationQuotientEquiv p).injective).comp
    (AddSubgroup.toSubgroup.injective.comp Submodule.toAddSubgroup_injective)

theorem configurationQuotientSubgroup_full_iff {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (i : ProfileBlock ε p.val) :
    Function.Surjective (fun u : configurationQuotientSubgroup p U => u.val i) ↔
      U.map (configurationProjection p i) = ⊤ := by
  rw [Submodule.eq_top_iff']
  constructor
  · intro h v
    obtain ⟨⟨_, x, hx, rfl⟩, he⟩ := h (Multiplicative.ofAdd v)
    exact ⟨x.toAdd, hx, he⟩
  · intro h v
    obtain ⟨x, hx, he⟩ := h v.toAdd
    exact ⟨⟨configurationQuotientEquiv p (Multiplicative.ofAdd x),
      Multiplicative.ofAdd x, hx, rfl⟩, he⟩

theorem card_configurationQuotientSubgroup {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card (configurationQuotientSubgroup p U) = 2 ^ Module.finrank (ZMod 2) U := by
  rw [configurationQuotientSubgroup, Subgroup.card_map_of_injective (configurationQuotientEquiv p).injective]
  change Nat.card U = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

private theorem card_ker_piMap {ι : Type*} [Fintype ι] {G B : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group (B i)] (q : (i : ι) → G i →* B i) :
    Nat.card (blockMap q).ker = ∏ i, Nat.card (q i).ker := by
  let e : (blockMap q).ker ≃ (∀ i, (q i).ker) :=
    { toFun := fun x i => ⟨x.val i, congrFun (show blockMap q x.val = 1 from x.property) i⟩
      invFun := fun y => ⟨fun i => (y i).val, funext fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]

variable (M : (i : Fin 6) → BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i))

theorem card_configurationKernel {ε : Bool} (p : OrbitProfile) :
    Nat.card (blockMap (fun i : ProfileBlock ε p => (M i.1).quotient)).ker =
      2 ^ (p.1.1.1.1 + p.1.2) * 3 ^ p.2.toNat := by
  rw [card_ker_piMap]
  simp_rw [BinaryOrbitBlock.card_ker]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [profileMultiplicity, profileOrbitKernelCard, Fin.prod_univ_succ, pow_add, mul_assoc]

theorem card_configurationBlockLift {R : ℕ} {ε : Bool} {Ω : Type*} (p : ↥(profileFiber R ε))
    (label : (Σ i : ProfileBlock ε p.val, Fin (profileOrbitDegree i.1)) ≃ Ω)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card (realizeBlockLift (fun i : ProfileBlock ε p.val => (M i.1).group) label
      (fun i => (M i.1).quotient) (configurationQuotientSubgroup p U)) =
      2 ^ (Module.finrank (ZMod 2) U + p.val.1.1.1.1 + p.val.1.2) * 3 ^ p.val.2.toNat := by
  let q := blockMap (fun i : ProfileBlock ε p.val => (M i.1).quotient)
  let H := configurationQuotientSubgroup p U
  have hsur : Function.Surjective q := Function.Surjective.piMap fun i => (M i.1).quotient_surjective
  have h := Subgroup.relIndex_mul_relIndex ⊥ q.ker (H.comap q) bot_le (Subgroup.ker_le_comap q H)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_ker,
    Subgroup.map_comap_eq_self_of_surjective hsur] at h
  rw [card_realizeBlockLift]
  change Nat.card (H.comap q) = _
  rw [← h, card_configurationKernel M p.val, card_configurationQuotientSubgroup]
  simp only [pow_add]
  ac_rfl

end Erdos1162
end M46

section M57
open Filter Topology

namespace Erdos1162

theorem configurationFull_failure_le (R : ℕ) (ε : Bool) :
    uniformFraction (fun x : LabelledConfiguration R ε => ¬ ConfigurationFull x) ≤
      80 * ((R : ℝ) + 1) * (1 / 2 : ℝ) ^ (R / 4) := by
  classical
  change uniformFraction (fun x : LabelledConfiguration R ε =>
    ¬ ∀ i, x.2.2.map (configurationProjection x.1 i) = ⊤) ≤ _
  refine labelledConfiguration_probability_le ε R (fun p _ S =>
    ¬ ∀ i, S.map (configurationProjection p i) = ⊤) ?_
  intro p _
  simp only [not_forall]
  apply (uniformFraction_projection_failure_le R (ι := ProfileBlock ε p.val)
    (d := fun i => profileOrbitRank i.1) (fun i => profileOrbitRank_le_four i.1)
    (configurationProjection p) (configurationProjection_surjective p)).trans
  have hc : (Nat.card (ProfileBlock ε p.val) : ℝ) ≤ (R : ℝ) + 1 := by
    exact_mod_cast card_profileBlock_le p
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)

theorem configurationFull_failure_tendsto (rank : ℕ → ℕ) (parity : ℕ → Bool)
    (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun n => uniformFraction (fun x : LabelledConfiguration (rank n) (parity n) =>
      ¬ ConfigurationFull x)) atTop (𝓝 0) := by
  have hquarter : Tendsto (fun R : ℕ => R / 4) atTop atTop := by
    exact tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun R hR => by omega⟩
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp (hquarter.comp hrank)
  have h := ((tendsto_rank_mul_half_pow_quarter.comp hrank).add hp).const_mul 80
  simp only [add_zero, mul_zero, Function.comp_apply] at h
  apply squeeze_zero (fun n => by unfold uniformFraction; positivity) _ h
  intro n
  simpa only [add_mul, one_mul, mul_add, mul_assoc] using configurationFull_failure_le (rank n) (parity n)

theorem configurationFull_failure_tendsto_degree :
    Tendsto (fun n : ℕ => uniformFraction (fun x : LabelledConfiguration (n / 2) (decide (n % 2 = 1)) =>
      ¬ ConfigurationFull x)) atTop (𝓝 0) :=
  configurationFull_failure_tendsto _ _ <|
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩

end Erdos1162
end M57

section M61
namespace Erdos1162.ExtraspecialBlock

private lemma bit_add_self (b : Bit) : b + b = 0 := by
  have h : ∀ c : Bit, c + c = 0 := by decide
  exact h b

private lemma exists_fiberPerm (g : Equiv.Perm Point)
    (h : ∀ a : Plane, g (a, 1) = ((g (a, 0)).1, (g (a, 0)).2 + 1)) :
    ∃ π : Equiv.Perm Plane, ∃ t : Plane → Bit, ∀ p : Point, g p = (π p.1, p.2 + t p.1) := by
  let f (a : Plane) := (g (a, 0)).1
  let t (a : Plane) := (g (a, 0)).2
  have hg (a : Plane) (b : Bit) : g (a, b) = (f a, b + t a) := by
    have hbits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
    rcases hbits b with rfl | rfl
    · simp [f, t]
    · simpa [f, t, add_comm] using h a
  have hf : Function.Injective f := by
    intro a b hab
    have heq : g (a, t a) = g (b, t b) := by simp [hg, hab, bit_add_self]
    exact congrArg Prod.fst (g.injective heq)
  let π := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
  exact ⟨π, t, fun p => hg p.1 p.2⟩

private theorem normalizer_commutes_flip {g : Equiv.Perm Point} (hg : g ∈ Subgroup.normalizer block) :
    Commute g flip := by
  have hmem : MulAut.conj g flip ∈ block := (Subgroup.mem_normalizer_iff.mp hg flip).mp flip_mem
  have hcentral (h : Equiv.Perm Point) (hh : h ∈ block) : Commute (MulAut.conj g flip) h := by
    have hpre : (MulAut.conj g).symm h ∈ block := (Subgroup.mem_normalizer_iff''.mp hg h).mp hh
    simpa only [MulEquiv.apply_symm_apply] using (flip_commute_of_mem hpre).map (MulAut.conj g)
  rcases central_eq_one_or_flip hmem hcentral with h | h
  · exact (flip_ne_one ((MulAut.conj g).injective (h.trans (map_one _).symm))).elim
  · exact (mul_inv_eq_iff_eq_mul.mp h : g * flip = flip * g)

theorem normalizer_block : Subgroup.normalizer block = Subgroup.centralizer {flip} := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    exact (normalizer_commutes_flip hg).eq
  · intro hc
    have hplane (a : Plane) :
        g (a, 1) = ((g (a, 0)).1, (g (a, 0)).2 + 1) := by
      simpa only [Equiv.Perm.mul_apply, flip_apply, zero_add] using
        DFunLike.congr_fun hc (a, 0)
    obtain ⟨π, t, h⟩ := exists_fiberPerm g hplane
    exact mem_normalizer_of_fiber_form π t g h

private theorem map_centralizer_singleton {G K : Type*} [Group G] [Group K] (e : G ≃* K) (g : G) :
    (Subgroup.centralizer ({g} : Set G)).map e.toMonoidHom =
      Subgroup.centralizer ({e g} : Set K) := by
  ext k
  obtain ⟨x, rfl⟩ := e.surjective k
  rw [Subgroup.mem_map_equiv, e.symm_apply_apply, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy, Commute, SemiconjBy, ← map_mul, ← map_mul, e.injective.eq_iff]

theorem normalizer_finBlock : Subgroup.normalizer finBlock = Subgroup.centralizer {octetFlip} := by
  rw [finBlock, ← Subgroup.map_equiv_normalizer_eq, normalizer_block, map_centralizer_singleton,
    label_flip]

theorem card_normalizer_finBlock :
    Nat.card (Subgroup.normalizer (finBlock : Set (Equiv.Perm (Fin 8)))) = 384 := by
  rw [normalizer_finBlock, Equiv.Perm.nat_card_centralizer, octetFlip_cycleType]
  decide

end Erdos1162.ExtraspecialBlock
end M61

section M96
namespace Erdos1162

open MulAction

universe v w

private theorem prime_power_bound_fits_ternary (p n : ℕ) : (p ^ (n / p)) ^ 3 ≤ 3 ^ n := by

  have hp3 : p ^ 3 ≤ 3 ^ p := by
    rcases (show p < 3 ∨ 3 ≤ p by omega) with hp | hp
    · interval_cases p <;> norm_num
    · induction p, hp using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h₁ : m ^ 2 * 3 ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
        have h₂ : m * 3 ≤ m * m := Nat.mul_le_mul_left _ hm
        have h₃ : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by nlinarith
        rw [pow_succ 3 m]
        linarith
  calc (p ^ (n / p)) ^ 3 = (p ^ 3) ^ (n / p) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (3 ^ p) ^ (n / p) := Nat.pow_le_pow_left hp3 _
    _ = 3 ^ (p * (n / p)) := by rw [← pow_mul]
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)

private theorem one_lt_card_of_faithfulSMul {G Z : Type*} [Group G] [Nontrivial G] [MulAction G Z]
    [FaithfulSMul G Z] [Finite Z] : 1 < Nat.card Z := by
  by_contra h
  have : Subsingleton Z := Finite.card_le_one_iff_subsingleton.mp (not_lt.mp h)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (FaithfulSMul.eq_of_smul_eq_smul fun z : Z => Subsingleton.elim _ _)

private theorem card_pow_three_le_aux (n : ℕ) :
    ∀ (Y E : Type v) [Finite Y] [Group E] [Group.IsNilpotent E] [MulAction E Y]
      [FaithfulSMul E Y], Nat.card Y = n → ∀ (A : Type w) [Group A] [IsMulCommutative A]
        (φ : E →* A), Function.Surjective φ → Nat.card A ^ 3 ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y E _ _ _ _ _ hn A _ _ φ hφ
  subst hn
  have : Finite E := Finite.of_injective _ (toInducedGroup_injective (G := E) (Y := Y))
  have : Finite A := Finite.of_surjective φ hφ
  by_cases htr : IsPretransitive E Y
  swap
  · 
    obtain ⟨Y₁, hY₁, hY₂⟩ := exists_subMulAction_of_not_isPretransitive htr
    obtain ⟨χ, hχ, -⟩ :=
      exists_surjective_comp_eq_mk'_comp (toInducedGroup E Y₁) toInducedGroup_surjective φ hφ
    have : Group.IsNilpotent (inducedGroup E Y₁) :=
      Group.nilpotent_of_surjective _ toInducedGroup_surjective
    have hK : Nat.card ((restrictionKernel E Y₁).map φ) ^ 3 ≤ 3 ^ Nat.card ↥Y₁ᶜ :=
      ih _ (card_compl_lt_card_of_nonempty Y₁) ↥Y₁ᶜ (restrictionKernel E Y₁) rfl _
        (φ.subgroupMap _) (φ.subgroupMap_surjective _)
    have hQ : Nat.card (A ⧸ (restrictionKernel E Y₁).map φ) ^ 3 ≤ 3 ^ Nat.card Y₁ :=
      ih _ (card_lt_card_of_nonempty_compl Y₁) Y₁ (inducedGroup E Y₁) rfl _ χ hχ
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ((restrictionKernel E Y₁).map φ),
      mul_pow, ← card_add_card_compl Y₁, pow_add]
    exact Nat.mul_le_mul hQ hK
  rcases subsingleton_or_nontrivial E with _ | _
  · 
    have : Subsingleton A := hφ.subsingleton
    rw [Nat.card_of_subsingleton (1 : A), one_pow]
    exact Nat.one_le_pow _ _ (by norm_num)
  rcases isPGroup_or_exists_mulEquiv_prod E with ⟨p, hp, -, hpE⟩ | ⟨P, O, _, _, hPO, ⟨e⟩⟩
  · 
    have : Fact p.Prime := ⟨hp⟩
    exact (Nat.pow_le_pow_left (card_le_pow_of_isPGroup_of_surjective hpE φ hφ) 3).trans
      (prime_power_bound_fits_ternary p _)

  have : Nonempty Y := Finite.one_lt_card_iff_nontrivial.mp
    (one_lt_card_of_faithfulSMul (G := E)) |>.to_nonempty
  obtain ⟨HP, HO, _, _, hcard⟩ := exists_faithfulSMul_quotient_of_mulEquiv_prod (Y := Y) e hPO
  have ha : 1 < Nat.card (P ⧸ HP) := one_lt_card_of_faithfulSMul (G := P)
  have hb : 1 < Nat.card (O ⧸ HO) := one_lt_card_of_faithfulSMul (G := O)

  let φP : P →* A := φ.comp (e.symm.toMonoidHom.comp (MonoidHom.inl P O))
  let φO : O →* A := φ.comp (e.symm.toMonoidHom.comp (MonoidHom.inr P O))
  have hPb : Nat.card φP.range ^ 3 ≤ 3 ^ Nat.card (P ⧸ HP) :=
    ih _ (by rw [← hcard]; nlinarith) (P ⧸ HP) P rfl _ φP.rangeRestrict
      φP.rangeRestrict_surjective
  have hOb : Nat.card φO.range ^ 3 ≤ 3 ^ Nat.card (O ⧸ HO) :=
    ih _ (by rw [← hcard]; nlinarith) (O ⧸ HO) O rfl _ φO.rangeRestrict
      φO.rangeRestrict_surjective

  have hA : Nat.card A ≤ Nat.card φP.range * Nat.card φO.range := by
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_surjective (fun x : φP.range × φO.range => (x.1 : A) * x.2)
      fun a => ?_
    obtain ⟨g, rfl⟩ := hφ a
    refine ⟨(φP.rangeRestrict (e g).1, φO.rangeRestrict (e g).2), ?_⟩
    have hg : MonoidHom.inl P O (e g).1 * MonoidHom.inr P O (e g).2 = e g := by
      ext <;> simp
    show φ (e.symm (MonoidHom.inl P O (e g).1)) * φ (e.symm (MonoidHom.inr P O (e g).2)) = φ g
    rw [← map_mul, ← map_mul, hg, MulEquiv.symm_apply_apply]
  calc Nat.card A ^ 3 ≤ (Nat.card φP.range * Nat.card φO.range) ^ 3 := Nat.pow_le_pow_left hA 3
    _ = Nat.card φP.range ^ 3 * Nat.card φO.range ^ 3 := mul_pow _ _ _
    _ ≤ 3 ^ Nat.card (P ⧸ HP) * 3 ^ Nat.card (O ⧸ HO) := Nat.mul_le_mul hPb hOb
    _ = 3 ^ (Nat.card (P ⧸ HP) + Nat.card (O ⧸ HO)) := (pow_add _ _ _).symm
    _ ≤ 3 ^ Nat.card Y := Nat.pow_le_pow_right (by norm_num) (by rw [← hcard]; nlinarith)

theorem card_pow_three_le_three_pow_of_surjective {G Y A : Type*} [Group G] [MulAction G Y]
    [Finite Y] [FaithfulSMul G Y] [Group A] [IsMulCommutative A] (φ : G →* A)
    (hφ : Function.Surjective φ) : Nat.card A ^ 3 ≤ 3 ^ Nat.card Y := by
  have : Finite G := Finite.of_injective _ (toInducedGroup_injective (G := G) (Y := Y))

  obtain ⟨E, hE, hEA⟩ := exists_nilpotent_lift φ hφ ⊤
  have hφE : Function.Surjective (φ.comp E.subtype) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype, hEA]

  let e : E ≃* inducedGroup E Y :=
    MulEquiv.ofBijective _ ⟨toInducedGroup_injective, toInducedGroup_surjective⟩
  have : Group.IsNilpotent (inducedGroup E Y) :=
    Group.nilpotent_of_surjective _ toInducedGroup_surjective
  exact card_pow_three_le_aux _ Y (inducedGroup E Y) rfl A
    ((φ.comp E.subtype).comp e.symm.toMonoidHom) (hφE.comp e.symm.surjective)

theorem card_abelianization_pow_three_le_three_pow {G Y : Type*} [Group G] [MulAction G Y]
    [Finite Y] [FaithfulSMul G Y] : Nat.card (Group.Abelianization G) ^ 3 ≤ 3 ^ Nat.card Y :=
  card_pow_three_le_three_pow_of_surjective Group.Abelianization.of QuotientGroup.mk_surjective

end Erdos1162
end M96

section M119
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

section

variable {A D D' Q I : Type} [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I]
  (ρ : A →* WreathProduct D Q I) (φ : D →* D')

def compressionCoordinateStabilizer (i : I) : Subgroup A :=
  (MulAction.stabilizer Q i).comap (rightHom.comp ρ)

theorem compressionCoordinateStabilizer_fixed (i : I)
    (a : compressionCoordinateStabilizer ρ i) : (ρ a.val).right • i = i :=
  MulAction.mem_stabilizer_iff.mp a.property

theorem compressionCoordinateStabilizer_index [MulAction.IsPretransitive Q I]
    (hTop : Function.Surjective fun a => (ρ a).right) (i : I) :
    (compressionCoordinateStabilizer ρ i).index = Nat.card I := by
  let : MulAction A I := MulAction.compHom I (rightHom.comp ρ)
  let : MulAction.IsPretransitive A I := ⟨fun j k => by
    obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q j k
    obtain ⟨a,ha⟩ := hTop q
    change (ρ a).right = q at ha
    exact ⟨a,show (ρ a).right • j = k by rw [ha,hq]⟩⟩
  let e : MulAction.orbit A i ≃ I :=
    { toFun := Subtype.val
      invFun := fun j => ⟨j, by rw [MulAction.orbit_eq_univ A i]; exact Set.mem_univ j⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  change (MulAction.stabilizer A i).index = Nat.card I
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr ((MulAction.orbitEquivQuotientStabilizer A i).symm.trans e)

def compressionStabilizerComponent (i : I) : compressionCoordinateStabilizer ρ i →* D where
  toFun a := (ρ a.val).left i
  map_one' := by simp
  map_mul' a b := by
    have h : (ρ a.val).right⁻¹ • i = i :=
      inv_smul_eq_iff.mpr (compressionCoordinateStabilizer_fixed ρ i a).symm
    change (ρ (a.val * b.val)).left i = (ρ a.val).left i * (ρ b.val).left i
    simp [h]

variable [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
  {p : ℕ} (hLocal : ∀ x : φ.ker, x^p = 1)
  (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1)

def elementaryCompressionStabilizerRep (i : I) :
    letI := zmodModule hLocal
    Representation (ZMod p) (compressionCoordinateStabilizer ρ i) (Additive φ.ker) :=
  letI := zmodModule hLocal
  (conjRepresentation φ.ker p).comp (compressionStabilizerComponent ρ i)

theorem elementaryCompressionCoordinate_equivariant (i : I)
    (a : compressionCoordinateStabilizer ρ i) (x : Additive ((WreathProduct.map φ).comp ρ).ker) :
    letI := zmodModule hKernel
    elementaryCompressionCoordinate ρ φ hLocal hKernel i
      (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p a.val x) =
    elementaryCompressionStabilizerRep ρ φ hLocal i a
      (elementaryCompressionCoordinate ρ φ hLocal hKernel i x) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have hx : (ρ x.toMul.val).right = 1 := (mem_ker_map_comp.mp x.toMul.property).1
  change (ρ (a.val * x.toMul.val * a.val⁻¹)).left i =
    (ρ a.val).left i * (ρ x.toMul.val).left i * ((ρ a.val).left i)⁻¹
  rw [map_mul, map_mul, map_inv]
  exact conj_left_of_smul_eq _ hx (compressionCoordinateStabilizer_fixed ρ i a)

def elementaryCompressionToCoind (i : I) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).IntertwiningMap
      (Representation.coind (compressionCoordinateStabilizer ρ i).subtype
        (elementaryCompressionStabilizerRep ρ φ hLocal i)) := by
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  let S := compressionCoordinateStabilizer ρ i
  let τ := conjRepresentation ((WreathProduct.map φ).comp ρ).ker p
  let σ := elementaryCompressionStabilizerRep ρ φ hLocal i
  let c := elementaryCompressionCoordinate ρ φ hLocal hKernel i
  refine
    { toFun := fun x => ⟨fun a => c (τ a x), ?_⟩
      map_add' := ?_
      map_smul' := ?_
      isIntertwining' := ?_ }
  · intro b a
    change c (τ (b.val * a) x) = σ b (c (τ a x))
    rw [map_mul, Module.End.mul_apply]
    exact elementaryCompressionCoordinate_equivariant ρ φ hLocal hKernel i b _
  · intro x y
    apply Subtype.ext
    funext a
    change c (τ a (x + y)) = c (τ a x) + c (τ a y)
    rw [map_add, map_add]
  · intro t x
    apply Subtype.ext
    funext a
    change c (τ a (t • x)) = t • c (τ a x)
    rw [map_smul, map_smul]
  · intro a
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext b
    change c (τ b (τ a x)) = c (τ (b * a) x)
    rw [map_mul, Module.End.mul_apply]

@[simp]
theorem elementaryCompressionToCoind_apply (i : I)
    (x : Additive ((WreathProduct.map φ).comp ρ).ker) (a : A) :
    letI := zmodModule hKernel
    (elementaryCompressionToCoind ρ φ hLocal hKernel i x).val a =
      elementaryCompressionCoordinate ρ φ hLocal hKernel i
        (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p a x) :=
  rfl

theorem elementaryCompressionToCoind_injective [MulAction.IsPretransitive Q I]
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right) (i : I) :
    Function.Injective (elementaryCompressionToCoind ρ φ hLocal hKernel i) := by
  intro x y hxy
  apply Additive.toMul.injective
  apply WreathProduct.pi_kernelCoordinate_injective hρ φ
  funext j
  obtain ⟨q,hq⟩ := MulAction.exists_smul_eq Q j i
  obtain ⟨a,ha⟩ := hTop q
  have haj : (ρ a).right⁻¹ • i = j := inv_smul_eq_iff.mpr (ha.symm ▸ hq).symm
  have hx : (ρ x.toMul.val).right = 1 := (mem_ker_map_comp.mp x.toMul.property).1
  have hy : (ρ y.toMul.val).right = 1 := (mem_ker_map_comp.mp y.toMul.property).1
  have h := congrArg (fun f => f.val a) hxy
  simp only [elementaryCompressionToCoind_apply, elementaryCompressionCoordinate_apply,
    conjRepresentation_apply_eq_ofMul] at h
  have hf := congrArg (fun z : Additive φ.ker => z.toMul.val) h
  change (ρ (a * x.toMul.val * a⁻¹)).left i = (ρ (a * y.toMul.val * a⁻¹)).left i at hf
  simp only [map_mul, map_inv, conj_eq_inl _ hx, conj_eq_inl _ hy, SemidirectProduct.left_inl,
    haj] at hf
  apply Subtype.ext
  exact mul_left_cancel (mul_right_cancel hf)

open CategoryTheory in

noncomputable def elementaryCompressionToInd (i : I)
    [(compressionCoordinateStabilizer ρ i).FiniteIndex] :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    Rep.of (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p) ⟶
      Rep.ind (compressionCoordinateStabilizer ρ i).subtype
        (Rep.of (elementaryCompressionStabilizerRep ρ φ hLocal i)) := by
  classical
  letI := zmodModule hLocal
  letI := zmodModule hKernel
  exact Rep.ofHom (elementaryCompressionToCoind ρ φ hLocal hKernel i) ≫
    (Rep.indCoindIso (Rep.of (elementaryCompressionStabilizerRep ρ φ hLocal i))).inv

theorem elementaryCompressionToInd_injective [MulAction.IsPretransitive Q I]
    (hρ : Function.Injective ρ) (hTop : Function.Surjective fun a => (ρ a).right) (i : I)
    [(compressionCoordinateStabilizer ρ i).FiniteIndex] :
    Function.Injective (elementaryCompressionToInd ρ φ hLocal hKernel i).hom := by
  classical
  let := zmodModule hLocal
  let := zmodModule hKernel
  have h := elementaryCompressionToCoind_injective ρ φ hLocal hKernel hρ hTop i
  let e := Rep.indCoindIso (Rep.of (elementaryCompressionStabilizerRep ρ φ hLocal i))
  have hi : Function.Injective e.inv.hom := (Rep.mono_iff_injective e.inv).mp inferInstance
  exact hi.comp h

end

end Erdos1162
end M119

section M130
open MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem card_le_of_preprimitive_elementary_normal {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] [FaithfulSMul G X] (hP : IsPreprimitive G X)
    (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    {p : ℕ} (hp : p.Prime) (hpow : ∀ n : N, n ^ p = 1) :
    ∃ d : ℕ, Nat.card X = p ^ d ∧ Nat.card G ≤ p ^ (d * (d + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsPretransitive G X := hP.toIsPretransitive
  let ev := primitive_commutative_normal_eval_equiv hP x N hN
  let := zmodModule hpow
  have : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  set d := Module.finrank (ZMod p) (Additive N)
  have hcardN : Nat.card N = p ^ d := by
    rw [Nat.card_congr (Additive.ofMul : N ≃ Additive N),
      Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  refine ⟨d, (Nat.card_congr ev).symm.trans hcardN, ?_⟩
  let b := Module.finBasis (ZMod p) (Additive N)
  let Φ (g : stabilizer G x) (i : Fin d) : Additive N :=
    conjRepresentation N p (g : G) (b i)
  have hΦinj : Function.Injective Φ := by
    intro g g' hgg'
    have hlin : conjRepresentation N p (g : G) = conjRepresentation N p (g' : G) :=
      b.ext fun i => congrFun hgg' i
    have hconj (n : N) : (g : G) * n * (g : G)⁻¹ = (g' : G) * n * (g' : G)⁻¹ := by
      have hv := LinearMap.congr_fun hlin (Additive.ofMul n)
      simp only [conjRepresentation_apply_eq_ofMul, toMul_ofMul] at hv
      have hv' := congrArg (fun v : Additive N => ((v.toMul : N) : G)) hv
      simpa only [toMul_ofMul, MulAut.conjNormal_apply] using hv'
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y => ?_)
    obtain ⟨n, rfl⟩ := ev.surjective y
    rw [primitive_commutative_normal_eval_equiv_apply, Subgroup.smul_def]
    have hshift (c : G) (hc : c • x = x) : c • (n : G) • x = (c * n * c⁻¹) • x := by
      have hinv : c⁻¹ • x = x := inv_smul_eq_iff.mpr hc.symm
      rw [mul_smul, mul_smul, hinv]
    rw [hshift g (mem_stabilizer_iff.mp g.2), hshift g' (mem_stabilizer_iff.mp g'.2), hconj]
  have hstab : Nat.card (stabilizer G x) ≤ p ^ (d * d) := by
    have hle := Nat.card_le_card_of_injective Φ hΦinj
    rwa [Nat.card_fun, Nat.card_fin, ← Nat.card_congr (Additive.ofMul : N ≃ Additive N),
      hcardN, ← pow_mul] at hle
  calc Nat.card G = Nat.card (stabilizer G x) * (stabilizer G x).index :=
        (Subgroup.card_mul_index _).symm
    _ = Nat.card (stabilizer G x) * Nat.card X := by rw [index_stabilizer_of_transitive]
    _ ≤ p ^ (d * d) * p ^ d := Nat.mul_le_mul hstab ((Nat.card_congr ev).symm.trans hcardN).le
    _ = p ^ (d * (d + 1)) := by rw [← pow_add, mul_add, mul_one]

end Erdos1162
end M130

section M132
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

section

variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)

include hP hN in

theorem primitive_affine_isComplement_stabilizer : N.IsComplement' (stabilizer G x) := by
  let e := primitive_commutative_normal_eval_equiv hP x N hN
  apply Subgroup.isComplement'_stabilizer x
  · intro n hn
    exact e.injective (show e n = e 1 by simpa [e] using hn)
  · intro g
    let e' := primitive_commutative_normal_eval_equiv hP (g • x) N hN
    obtain ⟨n,hn⟩ := e'.surjective x
    exact ⟨n,hn⟩

include hP hN in

noncomputable def primitive_affine_complement_projection : G →* stabilizer G x :=
  SemidirectProduct.rightHom.comp
    (SemidirectProduct.mulEquivSubgroup (primitive_affine_isComplement_stabilizer hP x N hN)).symm.toMonoidHom

theorem primitive_affine_complement_projection_surjective :
    Function.Surjective (primitive_affine_complement_projection hP x N hN) := by
  intro h
  let e := SemidirectProduct.mulEquivSubgroup (primitive_affine_isComplement_stabilizer hP x N hN)
  refine ⟨e (SemidirectProduct.inr h),?_⟩
  change (e.symm (e (SemidirectProduct.inr h))).right = h
  simp only [MulEquiv.symm_apply_apply,SemidirectProduct.right_inr]

theorem primitive_affine_complement_projection_ker :
    (primitive_affine_complement_projection hP x N hN).ker = N := by
  let e := SemidirectProduct.mulEquivSubgroup (primitive_affine_isComplement_stabilizer hP x N hN)
  ext g
  constructor
  · intro hg
    let z := e.symm g
    have hr : z.right = 1 := MonoidHom.mem_ker.mp hg
    have hz : z = SemidirectProduct.inl z.left := by
      ext <;> simp [hr]
    have hvalue : g = (z.left : G) := by
      calc
        g = e z := by simp [z]
        _ = e (SemidirectProduct.inl z.left) := congrArg e hz
        _ = (z.left : G) := by simp [e]
    rw [hvalue]
    exact z.left.property
  · intro hg
    let n : N := ⟨g,hg⟩
    have he : e (SemidirectProduct.inl n) = g := by simp [e,n]
    rw [MonoidHom.mem_ker,← he]
    change (e.symm (e (SemidirectProduct.inl n))).right = 1
    simp only [MulEquiv.symm_apply_apply,SemidirectProduct.right_inl]

def primitive_affine_complement_action (x : X) (N : Subgroup G) [N.Normal] :
    stabilizer G x →* MulAut N :=
  (MulAut.conjNormal (H := N)).comp (stabilizer G x).subtype

include hP hN in

theorem primitive_affine_complement_action_injective :
    Function.Injective (primitive_affine_complement_action x N) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨n,hn⟩ := (primitive_commutative_normal_eval_equiv hP x N hN).surjective y
  change (n : G) • x = y at hn
  have hfix : (g : G) • x = x := g.property
  have hconj : (g : G) * (n : G) * (g : G)⁻¹ = n := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hg n)
    exact h
  have hcomm : (g : G) * (n : G) = (n : G) * (g : G) := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun z : G => z * (g : G)) hconj
  change (g : G) • y = (1 : G) • y
  rw [← hn,← mul_smul,hcomm,mul_smul,hfix,one_smul]

include hP x hN in

theorem primitive_affine_degree_eq_prime_pow_finrank [Finite X] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ n : N, n^p = 1) :
    let := zmodModule hpow
    Nat.card X = p ^ Module.finrank (ZMod p) (Additive N) := by
  let := zmodModule hpow
  let e := primitive_commutative_normal_eval_equiv hP x N hN
  let : Fintype X := Fintype.ofFinite X
  let : Fintype (Additive N) := Fintype.ofEquiv X (e.symm.trans Additive.ofMul)
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive N)
  rw [← Nat.card_eq_fintype_card,ZMod.card] at h
  exact (Nat.card_congr (Additive.toMul.trans e)).symm.trans h

end

theorem commutative_exponent_two_of_card_le_two (E : Type*) [Group E] [Finite E]
    (hE : Nat.card E ≤ 2) : IsMulCommutative E ∧ ∀ x : E, x^2 = 1 := by
  have hsplit : Nat.card E = 1 ∨ Nat.card E = 2 := by
    have hpos : 0 < Nat.card E := Nat.card_pos
    omega
  rcases hsplit with h | h
  · let : Subsingleton E := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨⟨⟨fun a b => Subsingleton.elim (a*b) (b*a)⟩⟩,fun x => Subsingleton.elim (x^2) 1⟩
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨(isCyclic_of_prime_card h).isMulCommutative,fun x => ?_⟩
    rw [← h]
    exact pow_card_eq_one'

end Erdos1162
end M132

section M143
namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock

def vector (a : BitVec 8) (i : Fin 8) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

theorem vector_injective : Function.Injective vector := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have he := congrFun h ⟨i,hi⟩
  change (if a.getLsbD i then 1 else 0 : ZMod 2) =
    (if b.getLsbD i then 1 else 0 : ZMod 2) at he
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

@[simp] theorem vector_zero : vector 0 = 0 := by
  funext i
  simp [vector]

@[simp] theorem vector_xor (a b : BitVec 8) : vector (a ^^^ b) = vector a + vector b := by
  funext i
  change (if (a ^^^ b).getLsbD i then 1 else 0 : ZMod 2) =
    (if a.getLsbD i then 1 else 0) + (if b.getLsbD i then 1 else 0)
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> decide +kernel

def fromBits (a : Fin 8 → Bool) : BitVec 8 :=
  (BitVec.ofBoolListLE (List.ofFn a)).cast (by simp)

private theorem getLsbD_fromBits (a : Fin 8 → Bool) (i : Fin 8) :
    (fromBits a).getLsbD i.val = a i := by
  simp only [fromBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some]

theorem vector_surjective : Function.Surjective vector := by
  intro v
  use fromBits fun i => decide (v i = 1)
  funext i
  rw [vector,getLsbD_fromBits]
  exact (show ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0) = x by decide +kernel) (v i)

def actWord (w : Fin 128) (a : BitVec 8) : BitVec 8 :=
  fromBits fun i => a.getLsbD (TreeSylowEight.bitAction w i).val

theorem vector_actWord (w : Fin 128) (a : BitVec 8) (i : Fin 8) :
    vector (actWord w a) i = vector a (TreeSylowEight.action (TreeSylowEight.word w) i) := by
  simp only [vector,actWord,getLsbD_fromBits,TreeSylowEight.action_word_eq_bitAction]

def actionWords : List (Fin 128) :=
  (List.finRange 128).filter fun w => blockWordMask.testBit w.val

theorem mem_actionWords (w : Fin 128) :
    w ∈ actionWords ↔ TreeSylowEight.action (TreeSylowEight.word w) ∈ finBlock := by
  simp only [actionWords,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · intro hw
    exact mem_finBlock_iff_exists_masked_word.mpr ⟨w,hw,rfl⟩
  · intro hw
    obtain ⟨u,hu,he⟩ := mem_finBlock_iff_exists_masked_word.mp hw
    have hwu := TreeSylowEight.wordEquiv.injective (TreeSylowEight.action_injective he)
    exact hwu ▸ hu

def inMask (m : BitVec 256) (a : BitVec 8) : Bool := m.getLsbD a.toNat

def fixingWords (m : BitVec 256) (a : BitVec 8) : List (Fin 128) :=
  actionWords.filter fun w => inMask m (actWord w a ^^^ a)

private theorem card_subtype_mem_list_le {α : Type*} [DecidableEq α] (l : List α) :
    Nat.card {a : α // a ∈ l} ≤ l.length := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_le l

theorem card_le_fixingWords_length (H : Subgroup (Equiv.Perm (Fin 8))) (hH : H ≤ finBlock)
    (R : Set (Fin 8 → ZMod 2)) (m : BitVec 256) (a : BitVec 8)
    (hm : ∀ b : BitVec 8, vector b ∈ R ↔ inMask m b = true)
    (hfix : ∀ g : H, (fun i => vector a (g.val i) + vector a i) ∈ R) :
    Nat.card H ≤ (fixingWords m a).length := by
  classical
  have he (g : H) := mem_finBlock_iff_exists_masked_word.mp (hH g.property)
  let f (g : H) : {w : Fin 128 // w ∈ fixingWords m a} := by
    refine ⟨(he g).choose,?_⟩
    have hw := (he g).choose_spec
    apply List.mem_filter.mpr
    refine ⟨(mem_actionWords _).mpr (hw.2 ▸ hH g.property),hm _ |>.mp ?_⟩
    convert hfix g using 1
    funext i
    rw [vector_xor,Pi.add_apply,vector_actWord,← hw.2]
  refine (Nat.card_le_card_of_injective f ?_).trans (card_subtype_mem_list_le _)
  intro g h hgh
  apply Subtype.ext
  have hw : (he g).choose = (he h).choose := congrArg Subtype.val hgh
  rw [(he g).choose_spec.2,(he h).choose_spec.2,hw]

end Erdos1162.ExtraspecialBinaryModule
end M143

noncomputable section M153
open scoped Classical

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem top_isPretransitive_of_range [MulAction.IsPretransitive F.blockPerm.range I] :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    MulAction.IsPretransitive U I := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  constructor
  intro i j
  obtain ⟨v,hv⟩ := MulAction.exists_smul_eq F.blockPerm.range i j
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective v
  exact ⟨u,hv⟩

private theorem mem_binary_normalSpace (L : Subgroup U) (hL : L ≤ F.blockKernel) (v : I → ZMod 2) :
    v ∈ F.normalSpace L hL ↔
      ∃ k : L, F.displacement (⟨k.val,hL k.property⟩ : F.blockKernel) = v := by
  rfl

theorem binary_normalSpace_stable (L : Subgroup U) [L.Normal] (hL : L ≤ F.blockKernel) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    BinaryPermutationGeneration.Stable U (F.normalSpace L hL) := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  change BinaryPermutationGeneration.Stable U (F.normalSpace L hL)
  intro g v hv
  obtain ⟨k,rfl⟩ := (F.mem_binary_normalSpace L hL v).mp hv
  let a : F.blockKernel := ⟨k.val,hL k.property⟩
  let b : L := ⟨g*k.val*g⁻¹, (inferInstance : L.Normal).conj_mem _ k.property g⟩
  refine (F.mem_binary_normalSpace L hL _).mpr ⟨b,?_⟩
  funext i
  change F.displacement (MulAut.conjNormal g a) i = F.displacement a (F.blockPerm g⁻¹ i)
  rw [map_inv, MulAut.conjNormal_apply]
  exact F.displacement_conj g a.2 i

theorem normalGen_le_of_binary_generated (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (m : ℕ) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    BinaryPermutationGeneration.Generated U (F.normalSpace N hN) m → normalGenerationNumber N ≤ m := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  change BinaryPermutationGeneration.Generated U (F.normalSpace N hN) m → normalGenerationNumber N ≤ m
  rintro ⟨a,ha⟩
  choose x hx using fun i => (F.mem_binary_normalSpace N hN (a i).val).mp (a i).property
  let z : Fin m → U := fun i => (x i).val
  let H := Subgroup.normalClosure (Set.range z)
  have hHN : H ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact (x i).property
  have hHK : H ≤ F.blockKernel := hHN.trans hN
  have hspan : F.normalSpace N hN ≤ F.normalSpace H hHK := by
    apply ha.ge.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,i⟩,rfl⟩
    apply F.binary_normalSpace_stable H hHK g (a i).val
    exact (F.mem_binary_normalSpace H hHK _).mpr
      ⟨⟨z i,Subgroup.subset_normalClosure (Set.mem_range_self i)⟩,hx i⟩
  apply normalGenerationNumber_le (f := z)
  apply le_antisymm hHN
  intro n hn
  let k : F.blockKernel := ⟨n,hN hn⟩
  have hv : F.displacement k ∈ F.normalSpace H hHK :=
    hspan ((F.mem_binary_normalSpace N hN _).mpr ⟨⟨n,hn⟩,rfl⟩)
  obtain ⟨y,hy⟩ := (F.mem_binary_normalSpace H hHK _).mp hv
  have he : (⟨y.val,hHK y.property⟩ : F.blockKernel) = k :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hy)
  have hey : y.val = n := congrArg Subtype.val he
  exact hey ▸ y.property

end Erdos1162.CyclicBlockCoordinates
end M153

section M165
namespace Erdos1162.TreeSylowEight

def zeroFibers (point : Fin 8) : Mask :=
  ![88270393494406864711640624495919121,
    22597220734568157366179999870955294976,
    353081573977627458846562497983676484,
    90388882938272629464719999483821179904,
    176540786988813729423281248991838242,
    45194441469136314732359999741910589952,
    706163147955254917693124995967352968,
    180777765876545258929439998967642359808] point

set_option maxRecDepth 10000 in
theorem zeroFibers_exact : ∀ (x : Fin 8) (g : Element),
    maskHas (zeroFibers x) g ↔ bitAction g.val 0 = x := by
  decide +kernel

def ReachesAllLeaves (G : Subgroup Element) : Prop :=
  ∀ x : Fin 8, ∃ g ∈ G, bitAction g.val 0 = x

def elementPermutation : Element →* Equiv.Perm (Fin 8) :=
  action.comp elementEquiv.toMonoidHom

@[simp] theorem elementPermutation_apply (g : Element) (x : Fin 8) :
    elementPermutation g x = bitAction g.val x :=
  action_word_eq_bitAction g.val x

theorem reachesAllLeaves_iff_image (G : Subgroup Element) :
    ReachesAllLeaves G ↔
      ∀ x : Fin 8, ∃ g ∈ G.map elementPermutation, g 0 = x := by
  constructor
  · intro h x
    obtain ⟨g, hg, hx⟩ := h x
    exact ⟨elementPermutation g, ⟨g, hg, rfl⟩, (elementPermutation_apply g 0).trans hx⟩
  · intro h x
    obtain ⟨g, ⟨u, hu, rfl⟩, hx⟩ := h x
    exact ⟨u, hu, (elementPermutation_apply u 0).symm.trans hx⟩

def TransitiveMask (m : Mask) : Prop :=
  ∀ x : Fin 8, (m &&& zeroFibers x) ≠ 0

instance instDecidableTransitiveMask (m : Mask) : Decidable (TransitiveMask m) := by
  unfold TransitiveMask
  infer_instance

theorem transitiveMask_of_reachesAllLeaves {G : Subgroup Element}
    {gm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hG : ReachesAllLeaves G) : TransitiveMask gm := by
  intro x hx
  obtain ⟨g, hg, he⟩ := hG x
  have hg' : maskHas gm g :=
    mem_maskRow.mp (hgm ▸ IndexTwoCensus.mem_members.mpr hg)
  have hf := (zeroFibers_exact x g).mpr he
  have hh : maskHas (gm &&& zeroFibers x) g := by
    simp [maskHas, show gm.getLsbD g.val.val = true from hg',
      show (zeroFibers x).getLsbD g.val.val = true from hf]
  simp [hx, maskHas] at hh

theorem and_eq_of_maskRow_subset {gm nm : Mask}
    (hle : maskRow nm ⊆ maskRow gm) : nm &&& gm = nm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let g : Element := ⟨⟨i, hi⟩⟩
  change maskHas (nm &&& gm) g = maskHas nm g
  apply Bool.eq_iff_iff.mpr
  have hh : maskHas (nm &&& gm) g ↔ maskHas nm g ∧ maskHas gm g := by
    simp [maskHas, Bool.and_eq_true]
  rw [hh]
  exact ⟨And.left, fun h => ⟨h, mem_maskRow.mp (hle (mem_maskRow.mpr h))⟩⟩

def exceptionalSectionMask : Mask := 259199474627786946894132321794119434435

inductive SectionOutcome where
  | rank (row : RankRow) (sound : row.checked)
  | nonnormal (ambientElement normalElement : Element)
  | exception

def SectionOutcome.checked (gm nm : Mask) : SectionOutcome → Prop
  | .rank row _ => row.ambient = gm ∧ row.normal = nm
  | .nonnormal g n =>
    maskHas gm g ∧ maskHas nm n ∧ maskHas nm (g * n * g⁻¹) = false
  | .exception => gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask

instance instDecidableSectionOutcomeChecked (gm nm : Mask) (outcome : SectionOutcome) : Decidable (outcome.checked gm nm) := by
  cases outcome <;> unfold SectionOutcome.checked <;> infer_instance

theorem SectionOutcome.sound {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    {gm nm : Mask} (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (outcome : SectionOutcome) (h : outcome.checked gm nm) :
    normalGenerationNumber N ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask) := by
  cases outcome with
  | rank row hc =>
    exact Or.inl (row.normalGen_le hc N (h.1 ▸ hgm) (h.2 ▸ hnm))
  | nonnormal g n =>
    exfalso
    have hg : g ∈ G := IndexTwoCensus.mem_members.mp (hgm ▸ mem_maskRow.mpr h.1)
    have hn := IndexTwoCensus.mem_members.mp (hnm ▸ mem_maskRow.mpr h.2.1)
    obtain ⟨y, hy, rfl⟩ := hn
    let x : G := ⟨g, hg⟩
    have hc : g * y.val * g⁻¹ ∈ N.map G.subtype :=
      ⟨x*y*x⁻¹, Subgroup.Normal.conj_mem y hy x, rfl⟩
    have hh := mem_maskRow.mp (hnm.symm ▸ IndexTwoCensus.mem_members.mpr hc)
    have hf : maskHas nm (g * y.val * g⁻¹) = false := h.2.2
    change maskHas nm (g * y.val * g⁻¹) = true at hh
    rw [hf] at hh
    contradiction
  | exception =>
    exact Or.inr h

structure SectionBlock where
  ambient : Mask
  outcomes : List (Mask × SectionOutcome)

def SectionBlock.checked (largeMasks : List Mask) (block : SectionBlock) : Prop :=
  (∀ c ∈ block.outcomes, c.2.checked block.ambient c.1) ∧
  ∀ nm ∈ largeMasks, nm &&& block.ambient = nm → nm ∈ block.outcomes.map Prod.fst

instance instDecidableSectionBlockChecked (largeMasks : List Mask) (block : SectionBlock) :
    Decidable (block.checked largeMasks) := by
  unfold SectionBlock.checked
  infer_instance

theorem section_coverage {masks largeMasks : List Mask} {blocks : List SectionBlock}
    (hlarge : ∀ nm ∈ masks, nm ∈ largeMasks ∨ (maskRow nm).card ≤ 8)
    (htrans : ∀ gm ∈ masks, TransitiveMask gm → gm ∈ blocks.map SectionBlock.ambient)
    (hblocks : ∀ block ∈ blocks, block.checked largeMasks)
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ masks) (hnm_mem : nm ∈ masks) :
    normalGenerationNumber N ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask) := by
  rcases hlarge nm hnm_mem with hnlarge | hnsmall
  · obtain ⟨block, hb, rfl⟩ :=
      List.mem_map.mp (htrans gm hgm_mem (transitiveMask_of_reachesAllLeaves hgm hG))
    have hsub : maskRow nm ⊆ maskRow block.ambient := by
      intro x hx
      rw [hnm, IndexTwoCensus.mem_members] at hx
      rw [hgm, IndexTwoCensus.mem_members]
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    have hbm := (hblocks block hb).2 nm hnlarge (and_eq_of_maskRow_subset hsub)
    obtain ⟨⟨m, outcome⟩, ho, rfl⟩ := List.mem_map.mp hbm
    exact outcome.sound N hgm hnm ((hblocks block hb).1 (m, outcome) ho)
  · left
    apply normalGen_le_of_relativeBurnside_relIndex (element_isPGroup.to_subgroup G)
    apply rank_certificate (k := 1) N hgm hnm (fun _ => [])
    · simp
    · intro i j _
      exact Subsingleton.elim i j
    · simpa using hnsmall

end Erdos1162.TreeSylowEight
end M165

section M169
namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks0 : List Mask := [
  1]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks1 : List Mask := [
  3,
  5,
  17,
  65,
  129,
  257,
  4097,
  65537,
  1048577,
  16777217,
  67108865,
  268435457,
  1073741825,
  4294967297,
  17179869185,
  1099511627777,
  2199023255553,
  281474976710657,
  36028797018963969,
  72057594037927937,
  288230376151711745,
  18446744073709551617,
  73786976294838206465,
  4722366482869645213697,
  604462909807314587353089,
  1208925819614629174706177,
  2417851639229258349412353,
  309485009821345068724781057,
  1237940039285380274899124225,
  79228162514264337593543950337,
  316912650057057350374175801345,
  1267650600228229401496703205377,
  5070602400912917605986812821505,
  20282409603651670423947251286017,
  324518553658426726783156020576257,
  5192296858534827628530496329220097,
  83076749736557242056487941267521537,
  1329227995784915872903807060280344577,
  2658455991569831745807614120560689153,
  5316911983139663491615228241121378305,
  21267647932558653966460912964485513217,
  85070591730234615865843651857942052865,
  170141183460469231731687303715884105729]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks2 : List Mask := [
  85,
  105,
  195,
  4369,
  1114129,
  16843009,
  17040385,
  17829889,
  20987905,
  83886085,
  268505089,
  269484289,
  285212689,
  335544385,
  1090519105,
  1140850705,
  1342177285,
  21474836485,
  1103806595329,
  1108101562881,
  3298534883331,
  281479271743489,
  282024740913153,
  282574505115649,
  1130297970130945,
  36310271995674753,
  72057598349672449,
  72057611284905985,
  72058693549621249,
  72339069014638849,
  288230380513787905,
  288230393348358145,
  360287970189639685,
  92233720368547758085,
  4740813226943354765569,
  7083549724304467853313,
  151115727460625813602305,
  604462909809514684350465,
  609185276290184232566913,
  1208944266358702884323329,
  1208962713102776593940481,
  1213648186097498836697089,
  2417851675258056442118145,
  3626777458843887524118531,
  4854592744389995296456705,
  9671406565924233726132225,
  309485028268089142451109889,
  309485083608321363630096385,
  309489732187827938370060289,
  310693935640959697899487489,
  1237940057732124348675784705,
  1237940113072356569754107905,
  1547425049106725343623905285,
  79228162532711081671548469249,
  79228162588051313905562025985,
  79228162809412242841616252929,
  79228163694855958585833160705,
  79228167236630821562700791809,
  79228238072128081100053413889,
  79229371440084233697695367169,
  79247505327382675259966619649,
  79537647524157740256306659329,
  80466102553837948244594786305,
  84179922672558780197747294209,
  99035203147442108010357325825,
  316912650075504094465065222145,
  316912650130844326673308975105,
  317222135067166925819052294145,
  318150590096414788243112853505,
  396140812571321687967719751685,
  1346878762742493739090247155729,
  1584563250285286751870879006785,
  5070602400912919892970998595585,
  5070602400912953636982855041025,
  5070605423227466642559749586945,
  5070641124318077137077565128705,
  5149830563427181943580356771905,
  5387515050969974956360988622865,
  6338253001141147007483516026885,
  20282409603670117169120472465409,
  20282409608374036906821191467009,
  20282410812577562096170463920129,
  20282719088661492050490952777729,
  20361637766165934761540795236609,
  21550060203879899825443954495489,
  40564820416229304577711753134081,
  324597781820940991120749564530689,
  325786204258654956184652723781889,
  344800963262078397207103271862289,
  2596188043348670946715519913295873,
  5192296858534846075556045015482369,
  5192296858539550067070960012361729,
  5192296859743753448145129798893569,
  5192297168019837449876664565628929,
  5192376086697341892868089873235969,
  5193564509135055857931993033474049,
  5212579268138479298954443597283329,
  5516815412193254355313652618231809,
  10384594336039674899752229619630081,
  20850317072553917195817774338801665,
  83076828964719756320825534812520449,
  83078017387157470285889437970792449,
  83097032146160893726911888787243009,
  83401268290215668783271097304875009,
  88269046595092069685018437596741649,
  333605073160862675133084389169168385,
  664613997892462668041758436640161793,
  1329227995784915891422608728027824129,
  1329227995784915946979013731270262785,
  1329227995784920595270571404902268929,
  1329227995784925317637335749524193281,
  1329227995785218104376725116083503105,
  1329227995785520335849643171886661633,
  1329227995786124798723422788966678529,
  1329227995787333724543038517653012481,
  1329227995862287125359213696205717505,
  1329227995939658377814620332131090433,
  1329227996094400882725152133300092929,
  1329227997022855912189187352359337985,
  1329228075013078387168144653841072129,
  1329228154241240901432482247401799681,
  1329228312697565929961157434523254785,
  1329229263435516101133208557251985409,
  1329233066387316785821413048166907905,
  1329238136989717698739019036053471233,
  1329248278194519524574231007531696129,
  1329552514338574299630590216301969409,
  1334420292643450700532337556609564929,
  1412304745521473114960295001547870209,
  2658455991571040671627230948758650881,
  2658455991572249597446844478421729281,
  3987683987354747618711421180841033731,
  5316911983139663510350202690982641665,
  5316911983139663565474262129997512705,
  5316911983449148501436573327026028545,
  5316911984377603530900608520315469825,
  5316912062367826005879565834732437505,
  5316912300052313548672578615313956865,
  5316913250790263719844629738898325505,
  5316917053742064404532834228202635265,
  6646139978924579364519035301401722885,
  21267648011786816480725250558297899009,
  21267648249471304023518263339735056385,
  21267649200209254194690314461205495809,
  21267653003161054879378518951365443585,
  21267668214968257618131336911737847809,
  21267972451112312393187696120506155009,
  21272840229417188794089443460814737409,
  21350724682295211208517400905753035009,
  22596875928343569839364720024765857809,
  26584559915698317458076141205606891585,
  53169119831396634916152282411213783105,
  85070591809462778380107989452559745025,
  85070592047147265922901002232386289665,
  85070592364059915979958352606830526465,
  85070592997885216094073053354712367105,
  85070594265535816322302454851482681345,
  85070596800837016778761257844771651585,
  86399819726019531738747458918222397505,
  87729047721804447611651265978502742145,
  90387503713374279357458880099063431185,
  106338239662793269832304564822427566085,
  170141183460469236454089815382548283393,
  170141183460469836194597392505448169473,
  171470411456254147604591110776164450433,
  172799639452039063477494917836444794945,
  255211775190703847597530955573826158595]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks3 : List Mask := [
  255,
  84215045,
  89149445,
  286331153,
  289686545,
  1091834945,
  1094795585,
  1426063445,
  3311419785987,
  1412872525578245,
  36310826054910081,
  72340172838076673,
  73187896303289345,
  288512967836959745,
  289360691301777665,
  360287991748362245,
  611564906275692764758401,
  755578637270139491319825,
  3626832799076108652969987,
  6068240930487494183485445,
  12089258241182289161617425,
  310698676454186641271095553,
  314339621012479137731052545,
  1239153761258454068574290945,
  1242794705816746565033853185,
  1547425141340445712255549445,
  396140812663555408357742346245,
  396140814047061214208081264645,
  397688237620788701281533296645,
  420899613362793900988736471045,
  1346878763056088388416323977233,
  1346878763996872336394554441745,
  1346878843022723966565913460753,
  1346899314481431972860821241873,
  1352140007910681584357213208593,
  1367923743415245120158111367185,
  5149830563796116825140447150145,
  5149830564626220308650650501185,
  5156020263625049996835610951745,
  5169947089070253116659932856385,
  6338253001141185325463744020485,
  6338294746860855575147205099525,
  6734393813712468695451235778645,
  20361637770906747989587956596993,
  20361637842018946410295377002753,
  20361948460101648060307709362433,
  20366608869137347541811421249793,
  60847232437732686288511391760387,
  324597781825958505509966793674753,
  324597781896517301608334078513153,
  324598110648764002861078749908993,
  324602734790025105459457919291393,
  346147842024820890946193519022353,
  2616470762437332474513332908327041,
  5192376087906286159508272029171713,
  5192376106040450159111004368207873,
  5192376396187074152754721792786433,
  5192381038533058051054200586043393,
  5212579269352127557109540750098433,
  5212579272993072331574832208543745,
  5212579577623507567326160519954433,
  5212580506078592372441311287967745,
  15576891504059512349629993696886787,
  20850317073767565670145666490302465,
  20850317077408510012265367951376385,
  20850317382038945465037214726488065,
  20850318310494030268456918564470785,
  26062896340692396494772217986416645,
  83076828965928977288626887036239873,
  83076828984062587885907279239708673,
  83076829274280324077971704084692993,
  83076833916484636981752108172705793,
  88270393473854812178757527845011473,
  88613847558354148082225541153816593,
  104251585362769585979088872700641345,
  338817652429001154432038833823416385,
  354455390233416592328902163759628305,
  417006341451078343916355486524375045,
  669806294751601958652153841594663041,
  1329228075014292035354524727149330433,
  1329228075015505683540904800457588737,
  1329228075017932979913664947074105345,
  1329228075032496758150225826773204993,
  1329228075090751871096469345569603585,
  1329228075168425355024794037298135041,
  1329228075322563415508291394608300033,
  1329228076251018500528731616909983745,
  1329228079964838840610492506116718593,
  1329228094820120200937536062943657985,
  1329228154242459271985626665331982337,
  1329228154243663475438478049396391937,
  1329228154319216616833724994933489665,
  1329228154396285637816213575055704065,
  1329228313007051013857709178532921345,
  1329228313935505987765339394349727745,
  1329233066388827943113946832656400385,
  1329233066390339100406480617145892865,
  1329233066397139308114797905559158785,
  1329233066426040190983231123104989185,
  1329233066464692760643584028714205185,
  1329233066542068735465755009261502465,
  1329238136991531087504470876346122241,
  1329238136992437781851168549229297665,
  1329238137067098395927954361222692865,
  1329238137144464926016596652526141441,
  1329248278195728468912648403965509633,
  1329248278504009256762340425173368833,
  1329268560605332139101874018964340737,
  1329390265042636653005647610848477185,
  1329552514338876605178714943095046145,
  1329552515653885591371377144306335745,
  1329877032892535105980704770106589185,
  1331824183828269266217005999603056641,
  1334420292643455441417903568978968833,
  1334420292954144636173298358315647233,
  1334440654281216866467099097421644033,
  1334746078847709355488522209602830593,
  1339612590122164473623173927664615937,
  1350078392085632304363962428163359745,
  1370766370730566338989111034758825985,
  1412304745598844441490908308463161345,
  1412304746759715385718593349430022145,
  1412326295581676994860120445770862593,
  1412629343303294055951415751130222593,
  1495381497734212667060461582776541185,
  1662833148173941062301229042997673985,
  1993841993677380902129088406719856641,
  2658476273980644360263200637467099137,
  2658496556390247993558938105046695937,
  2663648288740269434896720052065665537,
  2668840585908289272346595612824699137,
  3987683987354761785811714214706806787,
  3987683987355654313130175348250509315,
  3987683987358374396170268366900035587,
  3987683987586861376077641088617152515,
  3987684225039235161504433961523216387,
  3987699199161950357464239144500723715,
  5316912062677311089559944809513222145,
  5316912063605766063899920563787792385,
  5316912067319587344765629431224991745,
  5316912082174866934205241499618115585,
  5316912300053527196859806412087230465,
  5316912300057168141417251185081974785,
  5316912300361798577228898151079870465,
  5316912301290253661816992783384182785,
  5316917053745086719084157785325174785,
  5316917053780787809728396314997161985,
  5322124879320452027971533058894726145,
  5337762617124867465868396389636047105,
  5400313568342529217455849712606265345,
  5650517373213176223805663004467400705,
  6646139978924579457113043640139120645,
  6646139980472004413625760666500464645,
  6646140375065391935840723269205360645,
  6646146317177580505666042786259927045,
  21267648011788100964408890168958779393,
  21267648011806164016210072193877409793,
  21267648012096301785766558469132910593,
  21267648013024757700890482201637945345,
  21267648016738576657466437240505761793,
  21267648031593857187689997287129350145,
  21267648249473872990920982019843293185,
  21267648249481579892993997085998055425,
  21272861779477392673989268904787054593,
  21273164827199009735080564210647764993,
  21288499517281808111886132235531730945,
  21350745043932977374452162446817755393,
  21351050468499469863473585558493659393,
  21601254273370116869823398850358150145,
  22596877275222332581858459115298226193,
  22596881315858620809339676386895331345,
  22597220729306831917761927128038834193,
  22685144974938661909049738462362603793,
  26584561500261567743362893077576417345,
  26584565065528880885258084786299207745,
  79753679747094952374228423616820674755,
  85070591809772264570593013107611664385,
  85070591810700718714829505351682883585,
  85070591814414538612189408368781164545,
  85070591829269819031732503947377639425,
  85075809380105155258060212288356368385,
  85091447117909570695957075619094728705,
  85153998069127232447544528942060012545,
  85404201873997879453894342233924108545,
  86399819726019838692587141318647480385,
  86399819726020145646426823719072563265,
  86399819726098111917022481282834104385,
  86399819726176692095297503647445811265,
  86399821310582782024034210789436948545,
  86399822895146032309320962660651499585,
  86399824875850095165929402499669688385,
  86399830025680658593111346081116979265,
  87729049623280347953995368224161529985,
  87729050574018298125167419346487607425,
  90387505060253042099952619190451437585,
  90387509100889330327433836460337266705,
  106338240058934082403626252791489495045,
  106338246001046270973451572306027479045,
  112984379641717849196823600123829289045,
  139568939557416166654899741329436180585,
  170141203743188924856089162071188439041,
  170143779648513184865543826554679787521,
  170146375757327773642973644907738071041,
  170805797458361694418211835023252783361,
  171470411456254459280797557521211457665,
  171470411456254756789903711232392691841,
  171470411456333936708685748869462491265,
  171470411456410099035321539776701530241,
  171470416685312873546037391951172468865,
  171470421676687111944690660345498304641,
  199384199367737380935571059042051686505,
  225968759283435698393647200247658578005,
  255211776141441797768703006697158868995,
  255211778993655648282219160064137101315,
  259199459178058595216242376754667192515]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks4 : List Mask := [
  1431655765,
  361700864190383365,
  1553493382270933206355477765,
  6734393815280441942081619886165,
  6760700039553407921786066042965,
  346147842105414715822995262148881,
  346153123821728017025231059161361,
  26062896346760637785547703750492165,
  26062897888117537836630802599772165,
  88270393494406864711640624495919121,
  88270398735180260596830270477369361,
  443069237791770740411127705769082965,
  1334440654591915542993625911497130241,
  1334440655524011572573206353723588865,
  1334440659252395690891528122629423361,
  1334440674165932164164815198252761345,
  1334461016229686449813953464678613249,
  1337026622046348443110363411303629057,
  1339633030988102617074603419028750849,
  1339653234169539050632727095844930049,
  1350078392399971925449629462163620865,
  1350078393324786065910929464540529665,
  1350078397115066241734634972167537665,
  1350078411912092489115435010198078465,
  1370928719139380612372800598765471745,
  1371101031726976075570015147876419585,
  1412477155984005239706082888122896385,
  1412629343632197455273643664829583361,
  1412629344618907653240327405927665665,
  1412629348256268157580143676714127361,
  1412629363115190462466327453465841665,
  1412953942478099920762061462425309185,
  1495706174898938701301939868760285185,
  1496030614147063435384185466285727745,
  1662833148561099574569700475493433345,
  1662833149431299546643897178998718465,
  1662833153130556108489097188506353665,
  1662833167982196524257000525408518145,
  1993872417756013894366882674614829057,
  1996438260950101013159476323667705857,
  3987684225042876106063574181447991299,
  3987684225272255613289408036708810755,
  3987699199166483829341840497969201155,
  3987699199394078281930752086142615555,
  3987744834587185406737945211896528899,
  3988657543016629815536144829285138435,
  4003260878862433908519895074946941699,
  4236914240279146157155780048290066435,
  5322124879634791649272525164428657665,
  5322124880559605789303175023738225665,
  5337762617435566142611943722175234305,
  5337762618367662171757483127474290945,
  6646140375071460176772623635746652165,
  6646140375162483790751129133866024965,
  6646140376612817077541456973041500165,
  6646140399824194203052462530583592965,
  6646146317219326225412928430176993285,
  6646146317342154977603769604746772485,
  6672203271406084332335495487108220165,
  7063146716516470279757078755651112965,
  21273164827527842575606693757062287361,
  21273164832152054395505390503516508161,
  21350745044243747163177109968313647361,
  21350745048904085086678170764605128961,
  22596877275242964601026920361538617361,
  22596877275304860658532304100259790865,
  22596877280483578063640953708341100561,
  22596877296267314508988437487469723665,
  22596881315871465646218128813266567185,
  22596881316052096164145836422928007185,
  22685491122780686729940684656167948561,
  22951332665455749174187361278777115665,
  26584565071718582282164503111847116865,
  26584565085645406897264139425965670465,
  26688813085624337329341981949190816065,
  26923379152690568897794931910310630465,
  86399824875874368129657003965834854465,
  86399824875898641093384605432000020545,
  86399824875928982298044107264706478145,
  86399824876007869430158812029743267905,
  86399824882039795732732337315014246465,
  86399824895966622008038940649539502145,
  86399830025759852679065733246578851905,
  86399830025838125903501073210765475905,
  86504076461212864751908491371281126465,
  86738642528279096320361441332406862145,
  90387505065514288522519061761724776465,
  90387505081298023086298649584392470545,
  90476122948447684475516062001210344465,
  90741964491122746919762738623812800785,
  106338240060481508928832792345664552965,
  106338240083692883287332186202528808965,
  106364308897386963369946344523935272965,
  106755252342497349317367927792468296965,
  112984386376111662909292295576491130965,
  112984393110505476621760991029152972885,
  139568947876373230652655188653312573545,
  139568951441640543794550380363545313385,
  171470416685393271835444630500698751105,
  171470416685469136652974267696756555905,
  171470421676767212724991745183843352705,
  171470421676843672560733689802263625857,
  171470898245305884702344346232205869185,
  171473027927017194122341914847364579457,
  171595026580938773238447340820273043585,
  172140217751005751942909560398286979457,
  259199459178059516077761423955942441155,
  259199459178294335751067443848502313155,
  259199463931748346072102632368310845635,
  259199474627550285497788207499009065155,
  338953138925153547590470800371487867135]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks5 : List Mask := [
  4003321963775746628980877734491390723,
  4050235191345198725203904916502612995,
  4237888033856722959720982217782996995,
  4988499503946589572771001576225554435,
  6672203272959577714968129557485651205,
  6672203296261978454457640613147116805,
  7063146718160987276368218324147916805,
  7063146741281340787900718383570636805,
  22685491128062564230891640495451214097,
  22685491143908196733744508013301010705,
  22951332670799522732643700856781554705,
  22951332686521363120485800897189004305,
  86504076467481452450826130951662474305,
  86504076481353664557745630987316106305,
  86608328059033922603608154638618470465,
  86738642534493069850891977613916586305,
  86738642548474510294585684247313465665,
  87077460221020038291127261229920453185,
  112984386376214823005134601807693086805,
  112984386376317983100976908038895042645,
  112984386402417890318204768541705502805,
  113427455613903433649703423280839742805,
  139568947876500663712225096350679695465,
  139568947876555277880612199649551319145,
  171595523590343997248411934497397282945,
  171658074537847838659917626931157410945,
  171814451928966824064914367969218413185,
  172142844442357105046177742583129801089,
  259199474627623104388971011897504563395,
  259199474627786946894132321794119434435,
  338953159128334988727876886729473392895]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks6 : List Mask := [
  113427455640312821154458202477256070485,
  113870524904410819303781803146819054165,
  140116268732151132014330720707198675305,
  140350834813144189858090274002849666665,
  259512229402444357352478392854987422915,
  260215927645423530883757052741940396995,
  338953159128644469015403805423079260415]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMasks7 : List Mask := [
  340282366920938463463374607431768211455]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
def fastMaskLayers : List (List Mask) := [fastMasks0, fastMasks1, fastMasks2, fastMasks3, fastMasks4, fastMasks5, fastMasks6, fastMasks7]

set_option maxRecDepth 30000 in
def fastMasks : List Mask := fastMaskLayers.flatten

set_option maxHeartbeats 10000000 in
theorem fastMasks0_subset : fastMasks0 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks0, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks1_subset : fastMasks1 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks1, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks2_subset : fastMasks2 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks2, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks3_subset : fastMasks3 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks3, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks4_subset : fastMasks4 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks4, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks5_subset : fastMasks5 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks5, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks6_subset : fastMasks6 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks6, by simp [fastMaskLayers], hx⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem fastMasks7_subset : fastMasks7 ⊆ fastMasks := by
  intro x hx
  exact List.mem_flatten.mpr ⟨fastMasks7, by simp [fastMaskLayers], hx⟩

end Erdos1162.TreeSylowEight
end M169
