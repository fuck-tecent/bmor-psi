import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SplitTypeIIFinite
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LocalDensity
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorElimination
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LargeGcdSplit
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorLatticeIndex
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrimePowerSlicing

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorParameterModel (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardProjective

open Polynomial Finset

variable (K : Type*) [Field K] [Fintype K]

private noncomputable def boundedEmbedding (k : ℕ) : (Fin k → K) ↪ K[X] :=
  (degreeLTEquiv K k).symm.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def boundedPolys (k : ℕ) : Finset K[X] :=
  Finset.univ.map (boundedEmbedding K k)

theorem mem_boundedPolys (k : ℕ) (p : K[X]) : p ∈ boundedPolys K k ↔ p.degree < k := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := mem_map.mp h
    exact mem_degreeLT.mp ((degreeLTEquiv K k).symm x).property
  · intro h
    let v : degreeLT K k := ⟨p,mem_degreeLT.mpr h⟩
    exact mem_map.mpr ⟨degreeLTEquiv K k v, mem_univ _, congrArg Subtype.val ((degreeLTEquiv K k).symm_apply_apply v)⟩

theorem card_boundedPolys (k : ℕ) : (boundedPolys K k).card = (Fintype.card K)^k := by
  simp [boundedPolys]

private noncomputable def monicEncoding (r : ℕ) : (Fin r → K) ≃ {p : K[X] // p.Monic ∧ p.natDegree = r} :=
  (degreeLTEquiv K r).symm.toEquiv.trans (monicEquivDegreeLT (R := K) r).symm

noncomputable def exactMonics (r : ℕ) : Finset K[X] :=
  Finset.univ.map ((monicEncoding K r).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)

theorem mem_exactMonics (r : ℕ) (p : K[X]) : p ∈ exactMonics K r ↔ p.Monic ∧ p.natDegree = r := by
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := mem_map.mp h
    exact (monicEncoding K r v).property
  · intro h
    let v : {p : K[X] // p.Monic ∧ p.natDegree = r} := ⟨p,h⟩
    exact mem_map.mpr ⟨(monicEncoding K r).symm v, mem_univ _, congrArg Subtype.val ((monicEncoding K r).apply_symm_apply v)⟩

theorem card_exactMonics (r : ℕ) : (exactMonics K r).card = (Fintype.card K)^r := by
  simp [exactMonics]

noncomputable def boundedMonics (t : ℕ) : Finset K[X] := by
  classical
  exact (boundedPolys K t).filter Polynomial.Monic

theorem mem_boundedMonics (t : ℕ) (p : K[X]) : p ∈ boundedMonics K t ↔ p.Monic ∧ p.degree < t := by
  classical
  change p ∈ Finset.filter _ _ ↔ _
  rw [mem_filter, mem_boundedPolys, and_comm]

theorem card_boundedMonics (t : ℕ) : (boundedMonics K t).card = ∑ j ∈ range t, (Fintype.card K)^j := by
  classical
  have h : boundedMonics K t = (range t).biUnion (exactMonics K) := by
    ext p
    rw [mem_boundedMonics, mem_biUnion]
    constructor
    · rintro ⟨hp, hdeg⟩
      exact ⟨p.natDegree, mem_range.mpr ((natDegree_lt_iff_degree_lt hp.ne_zero).mpr hdeg),
        (mem_exactMonics K _ p).mpr ⟨hp,rfl⟩⟩
    · rintro ⟨j,hj,hp⟩
      obtain ⟨hmon,heq⟩ := (mem_exactMonics K j p).mp hp
      exact ⟨hmon, (natDegree_lt_iff_degree_lt hmon.ne_zero).mp (heq.trans_lt (mem_range.mp hj))⟩
  have hdis : Set.PairwiseDisjoint ((range t : Finset ℕ) : Set ℕ) (exactMonics K) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact hne (((mem_exactMonics K i p).mp hpi).2.symm.trans ((mem_exactMonics K j p).mp hpj).2)
  rw [h, Finset.card_biUnion hdis]
  simp_rw [card_exactMonics]

theorem card_boundedMonics_le (t : ℕ) (ht : 0 < t) :
    (boundedMonics K t).card ≤ 2 * (Fintype.card K)^(t-1) := by
  rw [card_boundedMonics]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  clear ht
  simp only [Nat.succ_sub_one]
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  change ∑ j ∈ range (a+1), q^j ≤ 2*q^a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have hpow : 2*q^a ≤ q^(a+1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hq
    exact (Nat.add_le_add_right ih _).trans (by omega)

end MaynardProjective

namespace MaynardProjective

open Polynomial
open Finset hiding normalize_gcd gcd_mul_left

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

noncomputable def relationLayer (k r : ℕ) : Finset (K[X] × K[X]) := by
  classical
  exact ((boundedPolys K k) ×ˢ (boundedPolys K k)).filter
    (fun x => (x.1.Monic ∨ x.2.Monic) ∧ (gcd x.1 x.2).natDegree = r)

theorem mem_relationLayer (k r : ℕ) (A B : K[X]) : (A,B) ∈ relationLayer K k r ↔
    A.degree < k ∧ B.degree < k ∧ (A.Monic ∨ B.Monic) ∧ (gcd A B).natDegree = r := by
  classical
  simp only [relationLayer, mem_filter, mem_product, mem_boundedPolys]
  tauto

omit [Fintype K] in
private theorem cofactor_degree_lt {k r : ℕ} {G A : K[X]} (hG : G.Monic) (hGr : G.natDegree = r)
    (h : (G*A).degree < k) : A.degree < (k-r : ℕ) := by
  by_cases ha : A=0
  · subst A; simp
  · have hlt := (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hG.ne_zero ha)).mpr h
    rw [Polynomial.natDegree_mul hG.ne_zero ha, hGr] at hlt
    exact (Polynomial.natDegree_lt_iff_degree_lt ha).mp (by omega)

private theorem rank_lt {k r : ℕ} {A B : K[X]} (h : (A,B) ∈ relationLayer K k r) : r < k := by
  obtain ⟨ha,hb,hmon,hr⟩ := (mem_relationLayer K k r A B).mp h
  rw [←hr]
  rcases hmon with ha' | hb'
  · exact (Polynomial.natDegree_le_of_dvd (gcd_dvd_left A B) ha'.ne_zero).trans_lt
      ((Polynomial.natDegree_lt_iff_degree_lt ha'.ne_zero).mpr ha)
  · exact (Polynomial.natDegree_le_of_dvd (gcd_dvd_right A B) hb'.ne_zero).trans_lt
      ((Polynomial.natDegree_lt_iff_degree_lt hb'.ne_zero).mpr hb)

theorem relationLayer_empty_of_le {k r : ℕ} (h : k ≤ r) : relationLayer K k r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨A,B⟩ hm
  exact (not_lt_of_ge h) (rank_lt K hm)

private theorem cover_layer (k r : ℕ) : relationLayer K k r ⊆
    ((exactMonics K r) ×ˢ (((boundedMonics K (k-r)) ×ˢ (boundedPolys K (k-r))) ∪
      ((boundedPolys K (k-r)) ×ˢ (boundedMonics K (k-r))))).image
        (fun v => (v.1*v.2.1, v.1*v.2.2)) := by
  classical
  rintro ⟨A,B⟩ h
  obtain ⟨ha,hb,hmon,hr⟩ := (mem_relationLayer K k r A B).mp h
  let G := gcd A B
  have hG0 : G ≠ 0 := by
    intro hz
    obtain ⟨hAz,hBz⟩ := (gcd_eq_zero_iff A B).mp hz
    exact hmon.elim (fun hm => hm.ne_zero hAz) (fun hm => hm.ne_zero hBz)
  have hG : G.Monic := by
    have hn := Polynomial.monic_normalize hG0
    change (normalize (gcd A B)).Monic at hn
    simpa only [normalize_gcd] using hn
  obtain ⟨U,hU⟩ := gcd_dvd_left A B
  obtain ⟨V,hV⟩ := gcd_dvd_right A B
  change A = G*U at hU
  change B = G*V at hV
  have hu : U.degree < (k-r : ℕ) := cofactor_degree_lt K hG hr (hU ▸ ha)
  have hv : V.degree < (k-r : ℕ) := cofactor_degree_lt K hG hr (hV ▸ hb)
  refine mem_image.mpr ⟨(G,U,V),mem_product.mpr ⟨(mem_exactMonics K r G).mpr ⟨hG,hr⟩,?_⟩,?_⟩
  · rcases hmon with hma | hmb
    · apply mem_union_left
      exact mem_product.mpr ⟨(mem_boundedMonics K _ _).mpr ⟨hG.of_mul_monic_left (hU ▸ hma),hu⟩,
        (mem_boundedPolys K _ _).mpr hv⟩
    · apply mem_union_right
      exact mem_product.mpr ⟨(mem_boundedPolys K _ _).mpr hu,
        (mem_boundedMonics K _ _).mpr ⟨hG.of_mul_monic_left (hV ▸ hmb),hv⟩⟩
  · exact Prod.ext hU.symm hV.symm

theorem relationLayer_card_le (k r : ℕ) :
    (relationLayer K k r).card ≤ 4 * (Fintype.card K)^(2*k-r-1) := by
  classical
  by_cases h : r < k
  · let t := k-r
    let q := Fintype.card K
    let U := boundedPolys K t
    let V := boundedMonics K t
    let M := exactMonics K r
    let pairs := (V ×ˢ U) ∪ (U ×ˢ V)
    have ht : 0 < t := by dsimp [t]; omega
    have hu : U.card = q^t := card_boundedPolys K t
    have hv : V.card ≤ 2*q^(t-1) := card_boundedMonics_le K t ht
    have hm : M.card = q^r := card_exactMonics K r
    have hquot : pairs.card ≤ 4*(q^(t-1) * q^t) := by
      calc
        _ ≤ (V ×ˢ U).card + (U ×ˢ V).card := card_union_le _ _
        _ = 2*(V.card * U.card) := by simp only [card_product]; ring
        _ ≤ 2*((2*q^(t-1)) * q^t) := by rw [hu]; gcongr
        _ = _ := by ring
    have hbase : (relationLayer K k r).card ≤ (M ×ˢ pairs).card :=
      (card_le_card (cover_layer K k r)).trans Finset.card_image_le
    calc
      _ ≤ _ := hbase
      _ = q^r * pairs.card := by rw [card_product,hm]
      _ ≤ q^r * (4*(q^(t-1)*q^t)) := Nat.mul_le_mul_left _ hquot
      _ = 4*(q^r * q^(t-1) * q^t) := by ring
      _ = _ := by
        rw [←pow_add, ←pow_add]
        congr 2
        dsimp [t]
        omega
  · rw [relationLayer_empty_of_le K (Nat.le_of_not_gt h), card_empty]
    exact Nat.zero_le _

omit [Fintype K] [DecidableEq K] in
private theorem can_make_monic {A : K[X]} (hA : A ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (C c * A).Monic := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hA
  refine ⟨A.leadingCoeff⁻¹, inv_ne_zero hl, ?_⟩
  change (C A.leadingCoeff⁻¹ * A).leadingCoeff = 1
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hl]

theorem normalize_relation {k : ℕ} {A B : K[X]} (hA : A.degree < k) (hB : B.degree < k)
    (hne : A≠0 ∨ B≠0) : ∃ c : K, c ≠ 0 ∧
      (C c * A, C c * B) ∈ relationLayer K k (gcd A B).natDegree := by
  have h : ∃ c : K, c≠0 ∧ ((C c*A).Monic ∨ (C c*B).Monic) := by
    rcases hne with ha | hb
    · obtain ⟨c,hc,hm⟩ := can_make_monic K ha
      exact ⟨c,hc,Or.inl hm⟩
    · obtain ⟨c,hc,hm⟩ := can_make_monic K hb
      exact ⟨c,hc,Or.inr hm⟩
  obtain ⟨c,hc,hm⟩ := h
  refine ⟨c,hc,(mem_relationLayer K _ _ _ _).mpr ⟨by simpa only [degree_C_mul hc] using hA,
    by simpa only [degree_C_mul hc] using hB,hm,?_⟩⟩
  have hu : IsUnit (C c : K[X]) := (isUnit_iff_ne_zero.mpr hc).map (Polynomial.C : K →+* K[X])
  simp only [gcd_mul_left, normalize_eq_one.mpr hu, one_mul]

end MaynardProjective

namespace MaynardTypeIIBadCount

open Polynomial Finset MaynardProjective MaynardSplitRows MaynardTypeIISelectedRank MaynardSplitCounts
open scoped Classical

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] {n m : ℕ}

theorem mem_parameterSolutions_iff (α : Fin n → K) (v : Fin m → Fin n → F) (A B : F[X])
    (z : (Fin m → F) × (Fin m → F)) :
    z ∈ parameterSolutions α v A B ↔ ∀ i : Fin n,
      (A.map (algebraMap F K)).eval (α i) *
        parameterEvaluation α (fun a b => algebraMap F K (v a b)) (fun j => algebraMap F K (z.1 j)) i +
      (B.map (algebraMap F K)).eval (α i) *
        parameterEvaluation α (fun a b => algebraMap F K (v a b)) (fun j => algebraMap F K (z.2 j)) i = 0 := by
  classical
  unfold parameterSolutions
  rw [mem_filter, and_iff_right (mem_univ _)]
  exact funext_iff

private theorem scale_preserves_solutions (α : Fin n → K) (v : Fin m → Fin n → F)
    (A B : F[X]) (c : F) {z : (Fin m → F) × (Fin m → F)} (h : z ∈ parameterSolutions α v A B) :
    z ∈ parameterSolutions α v (C c*A) (C c*B) := by
  rw [mem_parameterSolutions_iff] at h ⊢
  intro i
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]
  linear_combination (algebraMap F K c) * h i

noncomputable def badParameters (α : Fin n → K) (v : Fin m → Fin n → F) (k : ℕ) :
    Finset ((Fin m → F) × (Fin m → F)) := by
  classical
  exact univ.filter fun z => ∃ A B : F[X], A.degree < k ∧ B.degree < k ∧
    (A ≠ 0 ∨ B ≠ 0) ∧ z ∈ parameterSolutions α v A B

theorem mem_badParameters (α : Fin n → K) (v : Fin m → Fin n → F) (k : ℕ)
    (z : (Fin m → F) × (Fin m → F)) : z ∈ badParameters α v k ↔
      ∃ A B : F[X], A.degree < k ∧ B.degree < k ∧ (A ≠ 0 ∨ B ≠ 0) ∧
        z ∈ parameterSolutions α v A B := by
  classical
  simp only [badParameters, mem_filter, mem_univ, true_and]

noncomputable def layerPoints (α : Fin n → K) (v : Fin m → Fin n → F) (k r : ℕ) :
    Finset ((Fin m → F) × (Fin m → F)) := by
  classical
  exact (relationLayer F k r).biUnion (fun p => parameterSolutions α v p.1 p.2)

theorem badParameters_eq_union (α : Fin n → K) (v : Fin m → Fin n → F) (k : ℕ) :
    badParameters α v k = (range k).biUnion (fun r => layerPoints α v k r) := by
  classical
  ext z
  rw [mem_badParameters, mem_biUnion]
  constructor
  · rintro ⟨A,B,hA,hB,hne,hz⟩
    let r := (GCDMonoid.gcd A B).natDegree
    have hr : r < k := by
      rcases hne with h | h
      · exact (Polynomial.natDegree_le_of_dvd (gcd_dvd_left A B) h).trans_lt ((natDegree_lt_iff_degree_lt h).mpr hA)
      · exact (Polynomial.natDegree_le_of_dvd (gcd_dvd_right A B) h).trans_lt ((natDegree_lt_iff_degree_lt h).mpr hB)
    obtain ⟨c,_,hc⟩ := normalize_relation F hA hB hne
    refine ⟨r,mem_range.mpr hr,?_⟩
    exact mem_biUnion.mpr ⟨(C c*A,C c*B),hc,scale_preserves_solutions α v A B c hz⟩
  · rintro ⟨r,_,hz⟩
    obtain ⟨⟨A,B⟩,hpair,hz⟩ := mem_biUnion.mp hz
    obtain ⟨ha,hb,hmon,_⟩ := (mem_relationLayer F k r A B).mp hpair
    exact ⟨A,B,ha,hb,hmon.imp (fun h => h.ne_zero) (fun h => h.ne_zero),hz⟩

theorem layerPoints_card_le (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → F)
    (hv : LinearIndependent F v) {k r : ℕ} (hr : r < k) :
    (layerPoints α v k r).card ≤ 4*(Fintype.card F)^(m+2*k-1) := by
  classical
  let q := Fintype.card F
  let T := relationLayer F k r
  calc
    _ ≤ ∑ p ∈ T, (parameterSolutions α v p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T, q^(m+r) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_,_,hmon,heq⟩ := (mem_relationLayer F k r p.1 p.2).mp hp
      exact (parameterSolutions_card α hα v hv p.1 p.2 (hmon.imp (fun h => h.ne_zero) (fun h => h.ne_zero))).trans_eq
        (by rw [heq])
    _ = T.card * q^(m+r) := by simp
    _ ≤ (4*q^(2*k-r-1)) * q^(m+r) := Nat.mul_le_mul_right _ (relationLayer_card_le F k r)
    _ = 4*q^(2*k-r-1+(m+r)) := by rw [mul_assoc, ←pow_add]
    _ = _ := by rw [show 2*k-r-1+(m+r)=m+2*k-1 by omega]

theorem badParameters_card_le (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → F)
    (hv : LinearIndependent F v) (k : ℕ) :
    (badParameters α v k).card ≤ 4*k*(Fintype.card F)^(m+2*k-1) := by
  classical
  rw [badParameters_eq_union]
  calc
    _ ≤ ∑ r ∈ range k, (layerPoints α v k r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ range k, 4*(Fintype.card F)^(m+2*k-1) :=
      sum_le_sum fun r hr => layerPoints_card_le α hα v hv (mem_range.mp hr)
    _ = 4*k*(Fintype.card F)^(m+2*k-1) := by simp; ring

theorem badParameters_codimension_two (α : Fin n → K) (hα : Function.Injective α)
    (v : Fin m → Fin n → F) (hv : LinearIndependent F v) {k : ℕ} (hm : 2*k + 1 ≤ m) :
    (badParameters α v k).card ≤ 4*k*(Fintype.card F)^(2*m-2) := by
  apply (badParameters_card_le α hα v hv k).trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

theorem mod_p_badParameters {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → ZMod p)
    (hv : LinearIndependent (ZMod p) v) {k : ℕ} (hm : 2*k+1 ≤ m) :
    (badParameters α v k).card ≤ 4*k*p^(2*m-2) := by
  simpa only [ZMod.card] using badParameters_codimension_two α hα v hv hm

end MaynardTypeIIBadCount

namespace MaynardActualTypeIIBad

open Finset Polynomial MaynardSplitRows MaynardSplitCounts MaynardLocalFactors MaynardTypeIIGeometry
open MaynardTypeIIBadCount

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {n m k : ℕ}

noncomputable def actualRows (hkn : k≤n) (θ : F) (v : Fin m → Fin n → F)
    (z : (Fin m → F) × (Fin m → F)) : Matrix (Fin k ⊕ Fin k) (Fin n) F :=
  rawTail hkn θ (parameterCoefficients (RingHom.id F) v z.1) (parameterCoefficients (RingHom.id F) v z.2)

private theorem rawTail_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hkn : k ≤ n)
    (θ : R) (x y : ℕ → R) :
    (rawTail hkn θ x y).map φ = rawTail hkn (φ θ) (φ ∘ x) (φ ∘ y) := by
  ext v c
  cases v <;> simp only [rawTail, rawMatrix, Matrix.of_apply, Matrix.map_apply,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply] <;> split <;> simp

omit [Algebra F K] in
private theorem parameter_map (φ : F →+* K) (v : Fin m → Fin n → F) (x : Fin m → F) :
    φ ∘ parameterCoefficients (RingHom.id F) v x =
      parameterCoefficients (RingHom.id K) (fun i j => φ (v i j)) (fun i => φ (x i)) := by
  funext l
  simp only [Function.comp_apply,parameterCoefficients]
  split <;> simp [map_sum]

theorem actualRows_transform (hn : 0<n) (hkn : k ≤ n) (θ : F) (α : Fin n → K)
    (hr : ∀ j, α j ^ n = algebraMap F K θ) (v : Fin m → Fin n → F)
    (z : (Fin m → F) × (Fin m → F)) :
    let φ := algebraMap F K
    let E := parameterEvaluation α (fun i j => φ (v i j))
    ((actualRows hkn θ v z).map φ) * reversedVandermonde α = splitRows k α
      (E (fun i => φ (z.1 i))) (E (fun i => φ (z.2 i))) := by
  dsimp only [actualRows]
  rw [rawTail_map, parameter_map, parameter_map,
    rawTail_mul_reversedVandermonde hn hkn (algebraMap F K θ) α hr]
  have hi : (RingHom.id K : K → K) ∘ α = α := rfl
  congr 2 <;> funext j <;>
    simpa only [hi, RingHom.id_apply, parameterEvaluation_apply] using
      (evaluation_parameters (RingHom.id K) α (fun i j => algebraMap F K (v i j)) _ j)

private theorem coeffPoly_coeff {a : Fin k → F} (i : Fin k) : (coeffPoly a).coeff i.val = a i :=
  congrFun ((degreeLTEquiv F k).apply_symm_apply a) i

private theorem eval_ground_coeff (c : Fin k → F) (t : K) :
    ((coeffPoly c).map (algebraMap F K)).eval t = ∑ i, algebraMap F K (c i) * t^i.val := by
  simp [coeffPoly_eq_sum]

private theorem split_relation (α x y : Fin n → K) (coeffs : Fin k ⊕ Fin k → F) (j : Fin n) :
    Matrix.vecMul ((algebraMap F K) ∘ coeffs) (splitRows k α x y) j =
    ((coeffPoly (coeffs ∘ Sum.inl)).map (algebraMap F K)).eval (α j) * x j +
    ((coeffPoly (coeffs ∘ Sum.inr)).map (algebraMap F K)).eval (α j) * y j := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, splitRows, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, eval_ground_coeff, Function.comp_apply, sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem base_relation_iff [Fintype F] (hn : 0<n) (hkn : k ≤ n) (θ : F) (α : Fin n → K)
    (hα : Function.Injective α) (hr : ∀ j, α j ^ n = algebraMap F K θ)
    (v : Fin m → Fin n → F) (z : (Fin m → F) × (Fin m → F)) (coeffs : Fin k ⊕ Fin k → F) :
    Matrix.vecMul coeffs (actualRows hkn θ v z) = 0 ↔
      z ∈ parameterSolutions α v (coeffPoly (coeffs ∘ Sum.inl)) (coeffPoly (coeffs ∘ Sum.inr)) := by
  classical
  let φ := algebraMap F K
  let A := actualRows hkn θ v z
  let V := reversedVandermonde α
  let E := parameterEvaluation α (fun i j => φ (v i j))
  let x := E (fun i => φ (z.1 i))
  let y := E (fun i => φ (z.2 i))
  let T := splitRows k α x y
  have htransform : (A.map φ) * V = T := actualRows_transform hn hkn θ α hr v z
  have hu : IsUnit V := reversedVandermonde_unit α (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hα))
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr hu
  have hmap : Matrix.vecMul (φ ∘ coeffs) (A.map φ) = φ ∘ Matrix.vecMul coeffs A :=
    funext fun j => (RingHom.map_vecMul φ A coeffs j).symm
  have htrans : Matrix.vecMul (φ ∘ coeffs) T = Matrix.vecMul (φ ∘ Matrix.vecMul coeffs A) V := by
    rw [← hmap, Matrix.vecMul_vecMul, htransform]
  rw [mem_parameterSolutions_iff]
  constructor
  · intro h j
    change Matrix.vecMul coeffs A = 0 at h
    have hzero : φ ∘ Matrix.vecMul coeffs A = 0 := by rw [h]; ext; simp
    have hh : Matrix.vecMul (φ ∘ coeffs) T = 0 := by rw [htrans, hzero, Matrix.zero_vecMul]
    exact (split_relation α x y coeffs j).symm.trans (congrFun hh j)
  · intro h
    have hh : Matrix.vecMul (φ ∘ coeffs) T = 0 := funext fun j => (split_relation α x y coeffs j).trans (h j)
    have hzero : (φ ∘ Matrix.vecMul coeffs A) = 0 := hinj ((htrans.symm.trans hh).trans (Matrix.zero_vecMul V).symm)
    funext j
    exact φ.injective ((congrFun hzero j).trans (map_zero φ).symm)

theorem actual_bad_iff [Fintype F] (hn : 0<n) (hkn : k ≤ n) (θ : F) (α : Fin n → K)
    (hα : Function.Injective α) (hr : ∀ j, α j ^ n = algebraMap F K θ)
    (v : Fin m → Fin n → F) (z : (Fin m → F) × (Fin m → F)) :
    (∀ j : Fin k ⊕ Fin k ↪ Fin n, ((actualRows hkn θ v z).submatrix id j).det = 0) ↔
      z ∈ badParameters α v k := by
  classical
  let M := actualRows hkn θ v z
  have hdeg (l : Fin k → F) : (coeffPoly l).degree < k :=
    mem_degreeLT.mp ((degreeLTEquiv F k).symm l).property
  rw [mem_badParameters]
  constructor
  · intro hz
    have hd : ¬ LinearIndependent F M.row := fun h => by
      obtain ⟨j,hj⟩ := (independent_rows_iff_minor M).mp h
      exact hj (hz j)
    rw [← Matrix.vecMul_injective_iff] at hd
    obtain ⟨l,hl,hlne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h => hd (LinearMap.ker_eq_bot.mp h : Function.Injective (Matrix.vecMulLinear M)))
    have hzero : Matrix.vecMul l M = 0 := LinearMap.mem_ker.mp hl
    have hne : coeffPoly (l ∘ Sum.inl) ≠ 0 ∨ coeffPoly (l ∘ Sum.inr) ≠ 0 := by
      by_contra! h
      apply hlne
      funext j
      cases j with
      | inl j =>
        change l (Sum.inl j) = 0
        simpa only [h.1, coeff_zero, Function.comp_apply] using (coeffPoly_coeff (a := l ∘ Sum.inl) j).symm
      | inr j =>
        change l (Sum.inr j) = 0
        simpa only [h.2, coeff_zero, Function.comp_apply] using (coeffPoly_coeff (a := l ∘ Sum.inr) j).symm
    exact ⟨_,_,hdeg _,hdeg _,hne,(base_relation_iff hn hkn θ α hα hr v z l).mp hzero⟩
  · rintro ⟨A,B,hA,hB,hne,hm⟩ j
    by_contra hj
    let l : Fin k ⊕ Fin k → F := Sum.elim (fun i => A.coeff i.val) (fun i => B.coeff i.val)
    have normP (P : F[X]) (hP : P.degree < k) : coeffPoly (fun i : Fin k => P.coeff i.val) = P :=
      congrArg Subtype.val ((degreeLTEquiv F k).symm_apply_apply ⟨P,mem_degreeLT.mpr hP⟩)
    have hp : coeffPoly (l ∘ Sum.inl) = A := normP A hA
    have hq : coeffPoly (l ∘ Sum.inr) = B := normP B hB
    have hz := (base_relation_iff hn hkn θ α hα hr v z l).mpr (by simpa only [hp, hq] using hm)
    have hli := (independent_rows_iff_minor M).mpr ⟨j,hj⟩
    have hlinj := Matrix.vecMul_injective_iff.mpr hli
    have hl : l = 0 := hlinj (hz.trans (Matrix.zero_vecMul M).symm)
    have hzP : coeffPoly (fun _ : Fin k => (0:F)) = 0 := by simp [coeffPoly_eq_sum]
    have hzA : A=0 := by rw [← hp, hl]; exact hzP
    have hzB : B=0 := by rw [← hq, hl]; exact hzP
    exact hne.elim (fun h => h hzA) (fun h => h hzB)

noncomputable def actualBad [Fintype F] (hkn : k ≤ n) (θ : F) (v : Fin m → Fin n → F) :
    Finset ((Fin m → F) × (Fin m → F)) := by
  classical
  exact univ.filter fun z => ∀ j : Fin k ⊕ Fin k ↪ Fin n, ((actualRows hkn θ v z).submatrix id j).det = 0

theorem actualBad_eq_badParameters [Fintype F] (hn : 0<n) (hkn : k ≤ n) (θ : F) (α : Fin n → K)
    (hα : Function.Injective α) (hr : ∀ j, α j ^ n = algebraMap F K θ) (v : Fin m → Fin n → F) :
    actualBad hkn θ v = badParameters α v k := by
  classical
  ext z
  exact ((@Finset.mem_filter _ _ _ _ _).trans (and_iff_right (mem_univ _))).trans (actual_bad_iff hn hkn θ α hα hr v z)

theorem actualBad_count [Fintype F] (hkn : k ≤ n) (θ : F) (hn : (n:F) ≠ 0) (hθ : θ≠0)
    (v : Fin m → Fin n → F) (hv : LinearIndependent F v) :
    (actualBad hkn θ v).card ≤ 4*k*(Fintype.card F)^(m+2*k-1) := by
  classical
  let L := ((X:F[X])^n-C θ).SplittingField
  obtain ⟨α,hα,hroot⟩ := splitting_field_coordinates hn hθ
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  rw [actualBad_eq_badParameters (K := L) hn0 hkn θ α hα hroot v]
  exact badParameters_card_le α hα v hv k

theorem actualBad_codim_two [Fintype F] (hkn : k ≤ n) (θ : F) (hn : (n:F) ≠ 0) (hθ : θ≠0)
    (v : Fin m → Fin n → F) (hv : LinearIndependent F v) (hm : 2*k+1 ≤ m) :
    (actualBad hkn θ v).card ≤ 4*k*(Fintype.card F)^(2*m-2) := by
  apply (actualBad_count hkn θ hn hθ v hv).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by omega))

theorem frozen_mod_p_bad_count (p n k θ : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hn : 3*k < n)
    (hp : ¬p ∣ n*θ) (v : Fin (n-k) → Fin n → ZMod p) (hv : LinearIndependent (ZMod p) v) :
    (actualBad (by omega : k ≤ n) (θ:ZMod p) v).card ≤ 4*k*p^(2*(n-k)-2) := by
  have hpn : (n : ZMod p) ≠ 0 := fun h => hp (((ZMod.natCast_eq_zero_iff n p).mp h).trans (dvd_mul_right n θ))
  have hpθ : (θ : ZMod p) ≠ 0 := fun h => hp (((ZMod.natCast_eq_zero_iff θ p).mp h).trans (dvd_mul_left θ n))
  simpa only [ZMod.card] using actualBad_codim_two (by omega : k ≤ n) (θ:ZMod p) hpn hpθ v hv (by omega)

end MaynardActualTypeIIBad

namespace MaynardSmallPrimeWitness

open Finset Module MaynardSplitRows MaynardLattice

variable {F : Type*} [Field F]

private theorem exists_with_zero_coords {n : ℕ} (W : Submodule F (Fin n → F))
    (J : Finset (Fin n)) (h : J.card < finrank F W) :
    ∃ b ∈ W, b ≠ 0 ∧ ∀ i ∈ J, b i = 0 := by
  classical
  let T : W →ₗ[F] (↥J → F) := LinearMap.pi fun i : ↥J =>
    (LinearMap.proj i.1 : (Fin n → F) →ₗ[F] F).comp W.subtype
  have hk : T.ker ≠ ⊥ := by
    intro hT
    have hd := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hT)
    have hi : finrank F W ≤ J.card := by simpa only [Module.finrank_pi, Fintype.card_coe] using hd
    omega
  obtain ⟨b, hb, hb0⟩ := T.ker.ne_bot_iff.mp hk
  refine ⟨b.1, b.property, fun h0 => hb0 (Subtype.ext h0), ?_⟩
  intro j hj
  exact congrFun (LinearMap.mem_ker.mp hb) (⟨j,hj⟩ : ↥J)

private theorem has_nonzero_coord {n : ℕ} {x : Fin n → F} (h : x ≠ 0) : ∃ j, x j ≠ 0 := by
  by_contra! ha
  exact h (funext ha)

theorem exists_separated_leading_coefficients {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (W : Submodule F (Fin n → F)) (hW : 2*k ≤ finrank F W) :
    ∃ b ∈ W, ∃ c ∈ W, ∃ i j : Fin n,
      b i ≠ 0 ∧ c j ≠ 0 ∧ (∀ t, i < t → b t = 0) ∧ (∀ t, j < t → c t = 0) ∧
      i.val+k ≤ j.val ∧ j.val+k ≤ n := by
  classical
  let T := (univ : Finset (Fin n)).filter (fun j => n-k < j.val)
  have hT : T.card ≤ k-1 := by
    have h := card_le_card_of_injOn (s := T) (t := range (k-1)) (fun j => n-1-j.val)
    apply (show T.card ≤ (range (k-1)).card from ?_).trans_eq (card_range _)
    apply h
    · intro j hj
      have hp := (mem_filter.mp hj).2
      exact mem_range.mpr (by change n-1-j.val < k-1; omega)
    · intro a _ b _ he
      change n-1-a.val = n-1-b.val at he
      exact Fin.ext (by omega)
  let G := (univ : Finset (Fin n)).filter (fun j => ∃ x ∈ W, (∀ i ∈ T, x i = 0) ∧ x j ≠ 0)
  have hG : G.Nonempty := by
    obtain ⟨x,hx,hx0,hxT⟩ := exists_with_zero_coords W T (by omega)
    obtain ⟨j,hj⟩ := has_nonzero_coord hx0
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,x,hx,hxT,hj⟩⟩
  let j := G.max' hG
  obtain ⟨c,hc,hcz,hcj⟩ := (mem_filter.mp (G.max'_mem hG)).2
  have hmax {x : Fin n → F} (hx : x ∈ W) (hxT : ∀ r ∈ T, x r = 0) {t : Fin n} (ht : x t ≠ 0) : t ≤ j :=
    G.le_max' _ (mem_filter.mpr ⟨mem_univ _,x,hx,hxT,ht⟩)
  have hjn : j.val+k ≤ n := by
    by_contra! hf
    exact hcj (hcz j (mem_filter.mpr ⟨mem_univ _, by omega⟩))
  let B := (univ : Finset (Fin n)).filter (fun i => i.val ≤ j.val ∧ j.val < i.val+k)
  have hB : B.card ≤ k := by
    apply (show B.card ≤ (range k).card from ?_).trans_eq (card_range _)
    apply card_le_card_of_injOn (fun i => j.val-i.val)
    · intro i hi
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
      exact mem_range.mpr (by change j.val-i.val < k; omega)
    · intro a ha b hb he
      change j.val-a.val = j.val-b.val at he
      have h₁ := (mem_filter.mp ha).2.1
      have h₂ := (mem_filter.mp hb).2.1
      exact Fin.ext (by omega)
  have hu := card_union_le T B
  obtain ⟨b,hb,hb0,hbz⟩ := exists_with_zero_coords W (T ∪ B) (by omega)
  let L := (univ : Finset (Fin n)).filter (fun i => b i ≠ 0)
  have hL : L.Nonempty := by
    obtain ⟨i,hi⟩ := has_nonzero_coord hb0
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := L.max' hL
  have hbi := (mem_filter.mp (L.max'_mem hL)).2
  have hij : i ≤ j := hmax hb (fun _ ht => hbz _ (mem_union_left _ ht)) hbi
  have hsep : i.val+k ≤ j.val := by
    by_contra! h
    exact hbi (hbz i (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hij,h⟩)))
  refine ⟨b,hb,c,hc,i,j,hbi,hcj,?_,?_,hsep,hjn⟩
  · intro t ht
    by_contra hh
    exact ht.not_ge (L.le_max' _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  · intro t ht
    by_contra hh
    exact ht.not_ge (hmax hc hcz hh)

private theorem high_column {n k : ℕ} (hkn : k ≤ n) (θ : F) (b : Fin n → F)
    (i : Fin k) (t : Fin n) (hit : i.val ≤ t.val) :
    rawMatrix n θ (coefficients b) (i.castLE hkn).rev t.rev =
      b ⟨t.val-i.val, (Nat.sub_le ..).trans_lt t.isLt⟩ := by
  have h1 : t.rev.val ≤ (i.castLE hkn).rev.val := by
    simp only [Fin.val_rev, Fin.val_castLE]
    omega
  have h2 : (i.castLE hkn).rev.val - t.rev.val = t.val - i.val := by
    simp only [Fin.val_rev, Fin.val_castLE]
    omega
  simp only [rawMatrix, Matrix.of_apply, ite_eq_left h1, h2, coefficients,
    dite_eq_left ((Nat.sub_le ..).trans_lt t.isLt)]

private theorem determinant_from_pivots {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I F) (pos : I → ℕ) (hinj : Function.Injective pos)
    (hdiag : ∀ r, M r r ≠ 0) (hbelow : ∀ r s, pos r < pos s → M r s = 0) : M.det ≠ 0 := by
  let _ : LinearOrder I := LinearOrder.lift' pos hinj
  have htri : M.IsLowerTriangular := fun {_ _} hrs => hbelow _ _ hrs
  exact (Matrix.IsLowerTriangular.det_ne_zero_iff htri).mpr hdiag

theorem raw_minor_of_leading_coefficients {n k : ℕ} (hkn : k ≤ n) (θ : F)
    {b c : Fin n → F} {i j : Fin n} (hbi : b i ≠ 0) (hcj : c j ≠ 0)
    (hb : ∀ t, i < t → b t = 0) (hc : ∀ t, j < t → c t = 0)
    (hij : i.val+k ≤ j.val) (hjn : j.val+k ≤ n) :
    ∃ cols : (Fin k ⊕ Fin k) ↪ Fin n,
      ((rawTail hkn θ (coefficients b) (coefficients c)).submatrix id cols).det ≠ 0 := by
  classical
  let V := fun r : Fin k ⊕ Fin k => r.elim (fun _ => b) (fun _ => c)
  let lead := fun r : Fin k ⊕ Fin k => r.elim (fun _ => i) (fun _ => j)
  let shift := fun r : Fin k ⊕ Fin k => r.elim id id
  let pos := fun r : Fin k ⊕ Fin k => (lead r).val + (shift r).val
  have hpos (r : Fin k ⊕ Fin k) : pos r < n := by
    cases r with
    | inl t => change i.val+t.val<n; omega
    | inr t => change j.val+t.val<n; omega
  have hinj : Function.Injective pos := by
    intro r s h
    cases r with
    | inl r =>
      cases s with
      | inl s => change i.val+r.val=i.val+s.val at h; exact congrArg Sum.inl (Fin.ext (by omega))
      | inr s => change i.val+r.val=j.val+s.val at h; omega
    | inr r =>
      cases s with
      | inl s => change j.val+r.val=i.val+s.val at h; omega
      | inr s => change j.val+r.val=j.val+s.val at h; exact congrArg Sum.inr (Fin.ext (by omega))
  let idx (r : Fin k ⊕ Fin k) : Fin n := ⟨pos r, hpos r⟩
  let cols : (Fin k ⊕ Fin k) ↪ Fin n := ⟨fun r => (idx r).rev,
    fun _ _ h => hinj (congrArg Fin.val (Fin.rev_injective h))⟩
  let M := (rawTail hkn θ (coefficients b) (coefficients c)).submatrix id cols
  have hrow (r s : Fin k ⊕ Fin k) : M r s =
      rawMatrix n θ (coefficients (V r)) ((shift r).castLE hkn).rev (idx s).rev := by
    cases r <;> rfl
  have hlead (r : Fin k ⊕ Fin k) : V r (lead r) ≠ 0 := by
    cases r <;> first | exact hbi | exact hcj
  have htop (r : Fin k ⊕ Fin k) (t : Fin n) (h : lead r < t) : V r t = 0 := by
    cases r <;> first | exact hb t h | exact hc t h
  have hdiag (r : Fin k ⊕ Fin k) : M r r ≠ 0 := by
    have hst : (shift r).val ≤ (idx r).val := Nat.le_add_left _ _
    rw [hrow, high_column hkn θ (V r) (shift r) (idx r) hst]
    have heq : (⟨(idx r).val - (shift r).val, (Nat.sub_le ..).trans_lt (idx r).isLt⟩ : Fin n) = lead r := by
      apply Fin.ext
      exact Nat.add_sub_cancel _ _
    rw [heq]
    exact hlead r
  have hzero (r s : Fin k ⊕ Fin k) (hrs : pos r < pos s) : M r s = 0 := by
    have hr : (lead r).val+(shift r).val < (idx s).val := hrs
    rw [hrow, high_column hkn θ (V r) (shift r) (idx s) (by omega)]
    exact htop r _ (show (lead r).val < (idx s).val - (shift r).val by omega)
  exact ⟨cols, determinant_from_pivots M pos hinj hdiag hzero⟩

theorem raw_minor_of_subspace {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (θ : F)
    (W : Submodule F (Fin n → F)) (hW : 2*k ≤ finrank F W) :
    ∃ b ∈ W, ∃ c ∈ W, ∃ cols : (Fin k ⊕ Fin k) ↪ Fin n,
      ((rawTail hkn θ (coefficients b) (coefficients c)).submatrix id cols).det ≠ 0 := by
  obtain ⟨b,hb,c,hc,_,_,hbi,hcj,htb,htc,hsep,hjn⟩ := exists_separated_leading_coefficients hk hkn W hW
  exact ⟨b,hb,c,hc,raw_minor_of_leading_coefficients hkn θ hbi hcj htb htc hsep hjn⟩

theorem raw_minor_of_independent_frame {n k m : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (θ : F) (U : Fin m → Fin n → F) (hU : LinearIndependent F U) (hm : 2*k ≤ m) :
    ∃ u v : Fin m → F, ∃ cols : (Fin k ⊕ Fin k) ↪ Fin n,
      ((rawTail hkn θ (coefficients (∑ i, u i • U i))
        (coefficients (∑ i, v i • U i))).submatrix id cols).det ≠ 0 := by
  let W := Submodule.span F (Set.range U)
  have hdim : finrank F W = m := by
    simpa only [Set.finrank, Fintype.card_fin] using (linearIndependent_iff_card_eq_finrank_span.mp hU).symm
  obtain ⟨b,hb,c,hc,J,hJ⟩ := raw_minor_of_subspace hk hkn θ W (hdim.symm ▸ hm)
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hb
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hc
  refine ⟨u,v,J,?_⟩
  rw [hu,hv]
  exact hJ

end MaynardSmallPrimeWitness

namespace MaynardMinorModel

open Finset MvPolynomial MaynardSplitRows MaynardActualMinor MaynardLattice
open MaynardActualTypeIIBad MaynardMinorCRT MaynardSmallPrimeWitness MaynardMinorIndex

noncomputable section

variable {n k m : ℕ} (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)

abbrev Params (m : ℕ) := Fin m ⊕ Fin m
abbrev Cols (k n : ℕ) := (Fin k ⊕ Fin k) ↪ Fin n

def forms (j : Cols k n) : MvPolynomial (Params m) ℤ :=
  ((rawParameterTail hkn (θ : ℤ) v).submatrix id j).det

def rows {S : Type*} [CommRing S] (z : Params m → S) : Matrix (Fin k ⊕ Fin k) (Fin n) S :=
  rawTail hkn (θ : S)
    (coefficients (∑ i, z (.inl i) • (fun j => (v i j : S))))
    (coefficients (∑ i, z (.inr i) • (fun j => (v i j : S))))

theorem eval₂_forms {S : Type*} [CommRing S] (z : Params m → S) (j : Cols k n) :
    MvPolynomial.eval₂ (Int.castRingHom S) z (forms hkn θ v j) =
      ((rows hkn θ v z).submatrix id j).det := by
  let φ := Int.castRingHom S
  change (eval₂Hom φ z) ((rawParameterTail hkn (θ:ℤ) v).submatrix id j).det = _
  rw [RingHom.map_det]
  change (((rawParameterTail hkn (θ:ℤ) v).map (eval₂Hom φ z)).submatrix id j).det = _
  rw [eval_rawParameterTail, map_natCast]
  rfl

theorem eval_forms (z : Params m → ℤ) (j : Cols k n) :
    MvPolynomial.eval z (forms hkn θ v j) = ((rows hkn θ v z).submatrix id j).det := by
  have h := eval₂_forms hkn θ v z j
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext i; simp
  rw [hid] at h
  exact h

theorem divisibility (z : Params m → ℤ) (D : ℕ) :
    (∀ j, (D:ℤ) ∣ MvPolynomial.eval z (forms hkn θ v j)) ↔ D ∣ minorGcd (rows hkn θ v z) := by
  simp only [eval_forms, dvd_minorGcd_iff]

theorem field_rows {F : Type*} [Field F] (z : Params m → F) :
    rows hkn θ v z = actualRows hkn (θ:F) (fun i j => (v i j:F))
      (Equiv.sumArrowEquivProdArrow _ _ _ z) := by
  unfold rows actualRows
  congr 1 <;> funext l <;>
    simp only [parameterCoefficients, coefficients, RingHom.id_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.sumArrowEquivProdArrow_apply_snd]

theorem mod_p_count (p : ℕ) [Fact p.Prime] :
    (zeroes (forms hkn θ v) p).card =
      (actualBad hkn (θ:ZMod p) (fun i j => (v i j : ZMod p))).card := by
  classical
  apply Finset.card_equiv (Equiv.sumArrowEquivProdArrow _ _ _)
  intro z
  simp only [mem_zeroes, eval₂_forms, field_rows, actualBad, mem_filter, mem_univ, true_and]

theorem witness (p : ℕ) [Fact p.Prime] (hk : 0 < k) (hm : 2*k ≤ m)
    (hv : LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    ∃ w : Params m → ℤ, ∃ j : Cols k n, ¬ (p:ℤ) ∣ MvPolynomial.eval w (forms hkn θ v j) := by
  classical
  obtain ⟨x,y,j,hj⟩ := raw_minor_of_independent_frame hk hkn (θ:ZMod p) _ hv hm
  let t : Params m → ZMod p := Sum.elim x y
  have ht : t ∉ zeroes (forms hkn θ v) p := by
    intro h
    have hdet := (mem_zeroes _ _ _).mp h j
    rw [eval₂_forms] at hdet
    exact hj hdet
  let w := fun i => ((t i).val : ℤ)
  have hw : (fun i => (w i:ZMod p)) = t := by ext; simp [w]
  rw [← hw, mem_zeroes_int] at ht
  exact ⟨w, not_forall.mp ht⟩

private theorem rows_add (x y : Params m → ℤ) :
    rows hkn θ v (x+y) = rows hkn θ v x + rows hkn θ v y := by
  ext i j
  cases i <;>
    simp only [rows, rawTail, rawMatrix, coefficients, Matrix.of_apply, Matrix.add_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_smul, sum_add_distrib] <;>
    split_ifs <;> simp [mul_add]

private theorem rows_smul (a : ℤ) (x : Params m → ℤ) :
    rows hkn θ v (a • x) = a • rows hkn θ v x := by
  ext i j
  cases i <;>
    simp only [rows, rawTail, rawMatrix, coefficients, Matrix.of_apply, Matrix.smul_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.smul_apply] <;>
    split_ifs <;> simp [Finset.sum_apply, mul_assoc, mul_left_comm, Finset.mul_sum]

def minorLinear (j : Cols k n) : (Params m → ℤ) →ₗ[ℤ] Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ where
  toFun x := (rows hkn θ v x).submatrix id j
  map_add' x y := by rw [rows_add]; rfl
  map_smul' a x := by rw [rows_smul]; rfl

theorem prime_power_count (p e : ℕ) [Fact p.Prime] (he : 0 < e) (hk : 0 < k) (hm : 2*k ≤ m)
    (hv : LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    p^e * (zeroes (forms hkn θ v) (p^e)).card ≤
      (p^e)^(2*m) * ((2*k) * p^(e-(e ⌈/⌉ (2*k)))) := by
  obtain ⟨w,j,hw⟩ := witness hkn θ v p hk hm hv
  rw [eval_forms] at hw
  have hc : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp [two_mul]
  have hm' : Fintype.card (Params m) = 2*m := by simp [Params,two_mul]
  have h := MaynardPrimeSlicing.determinant_line_density (p:=p) he (by omega : 0 < Fintype.card (Fin k ⊕ Fin k))
    (minorLinear hkn θ v j) w hw (zeroes (forms hkn θ v) (p^e)) (fun z hz => by
      have hh := (mem_zeroes_int _ _ _).mp hz j
      rw [eval_forms, Nat.cast_pow] at hh
      exact hh)
  rw [hc,hm'] at h
  exact h

end
end MaynardMinorModel
