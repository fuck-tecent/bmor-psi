import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part016
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part050
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part051
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_PlanarOzekiMain
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
theorem ozeki_I_twoConnected
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozeki_I_twoConnected_F hIH h2 h0 hx hy hyf hxy hab hpath

end PGraph

end GNW
end Source_PlanarOzekiMain

section Source_TorusCylArcHole
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

 
noncomputable def holeSet : Finset D := Finset.univ.filter fun d => S.cut.face d = S.hIn

open Classical in
 
noncomputable def inSec (x : D) : ℤ := if ∃ i, x ∈ S.sector i then 1 else 0

 
noncomputable def holeInd (x : D) : ℤ := if S.cut.face (M.α x) = S.hIn then 1 else 0

variable {S}

 

lemma mem_holeSet {d : D} : d ∈ S.holeSet ↔ S.cut.face d = S.hIn := by
  unfold holeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma ind_holeSet (d : D) :
    (if d ∈ S.holeSet then (1 : ℤ) else 0) = if S.cut.face d = S.hIn then 1 else 0 := by
  by_cases h : S.cut.face d = S.hIn
  · rw [if_pos (mem_holeSet.2 h), if_pos h]
  · rw [if_neg (fun h' => h (mem_holeSet.1 h')), if_neg h]

lemma inSec_eq_one {x : D} (h : ∃ i, x ∈ S.sector i) : S.inSec x = 1 := by
  rw [inSec, if_pos h]

lemma inSec_eq_zero {x : D} (h : ¬ ∃ i, x ∈ S.sector i) : S.inSec x = 0 := by
  rw [inSec, if_neg h]

 
lemma vert_cut_φ (d : D) : M.vert (S.cut.φ d) = M.head d :=
  vert_eq_of_cut_vert_eq (S.cut.vert_σ (M.α d))

lemma face_α_inC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.α (S.inC i)) = S.hIn :=
  (S.cut.cornerFace_eq (S.inC i)).symm.trans (cut_cornerFace_inC hS i 0)

lemma face_α_outC_ne_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.α (S.outC i)) ≠ S.hIn := fun h =>
  cut_cornerFace_inC_ne_outC hS 0 i (h.symm.trans (S.cut.cornerFace_eq (S.outC i)).symm)

lemma face_σ_outC_eq_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.σ (S.outC i)) = S.hIn :=
  (cut_cornerFace_inC_eq_face hS i).symm.trans (cut_cornerFace_inC hS i 0)

lemma face_σ_inC_ne_hIn (hS : S.IsSimple) (i : Fin (n + 1)) :
    S.cut.face (M.σ (S.inC i)) ≠ S.hIn := fun h =>
  cut_cornerFace_inC_ne_outC hS 0 i ((cut_cornerFace_outC_eq_face hS i).trans h).symm

lemma inC_not_mem_sector' (hS : S.IsSimple) (i j : Fin (n + 1)) : S.inC i ∉ S.sector j := by
  intro h
  have hv : S.vertex i = S.vertex j := mem_sector_vert h
  have hij : i = j := hS.1 hv
  subst hij
  exact inC_not_mem_sector i h

lemma σ_inC_mem_sector (i : Fin (n + 1)) : M.σ (S.inC i) ∈ S.sector i := by
  simpa using pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)

lemma σ_outC_not_mem_sector (hS : S.IsSimple) (i j : Fin (n + 1)) :
    M.σ (S.outC i) ∉ S.sector j := by
  intro h
  have hv := mem_sector_vert h
  rw [M.vert_σ, vert_outC] at hv
  have hij : i = j := hS.1 hv
  subst hij
  unfold VFCurve.sector at h
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at ht
  have h2 : (M.σ ^ (S.sectorLen i - t)) (S.inC i) = S.inC i := by
    apply (M.σ ^ (t + 1)).injective
    rw [hteq, ← Perm.mul_apply, ← pow_add,
      show t + 1 + (S.sectorLen i - t) = S.sectorLen i + 1 by omega,
      pow_succ' M.σ (S.sectorLen i), Perm.mul_apply, S.pow_sectorLen i]
  exact pow_inC_ne_inC (S := S) (by omega) (by omega) h2

lemma mem_sector_of_σ_mem {i : Fin (n + 1)} {x : D} (h : M.σ x ∈ S.sector i)
    (hx : x ≠ S.inC i) : x ∈ S.sector i := by
  unfold VFCurve.sector at h
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at ht
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have h1 : S.inC i = x := by simpa using hteq
    exact absurd h1.symm hx
  · have h1 : (M.σ ^ t) (S.inC i) = x := by
      apply M.σ.injective
      rw [← hteq, pow_succ', Perm.mul_apply]
    rw [← h1]
    exact pow_mem_sector htpos (by omega)

lemma inSec_σ_of_ne (hS : S.IsSimple) {x : D} (hx : ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i) :
    S.inSec (M.σ x) = S.inSec x := by
  have key : (∃ i, M.σ x ∈ S.sector i) ↔ ∃ i, x ∈ S.sector i := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, mem_sector_of_σ_mem hi (hx i).1⟩
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 := cut_σ_mem_sector hS hi
      rwa [cut_σ_of_ne hx] at h1
  by_cases h : ∃ i, x ∈ S.sector i
  · rw [inSec_eq_one h, inSec_eq_one (key.2 h)]
  · rw [inSec_eq_zero h, inSec_eq_zero (fun h' => h (key.1 h'))]

 

 
theorem holeSet_balanced (hS : S.IsSimple) : M.Balanced S.holeSet := by
  intro v
  symm
  apply Finset.card_nbij' S.cut.φ S.cut.φ.symm
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_holeSet] at hd ⊢
    exact ⟨by rw [S.cut.face_φ]; exact hd.1, by rw [vert_cut_φ]; exact hd.2⟩
  · intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_holeSet] at he ⊢
    have h1 : S.cut.φ (S.cut.φ.symm e) = e := S.cut.φ.apply_symm_apply e
    refine ⟨?_, ?_⟩
    · rw [← S.cut.face_φ (S.cut.φ.symm e), h1]; exact he.1
    · rw [← vert_cut_φ (S := S), h1]; exact he.2
  · intro d _
    exact S.cut.φ.symm_apply_apply d
  · intro e _
    exact S.cut.φ.apply_symm_apply e

 
theorem cls_holeSet (hS : S.IsSimple) (τ : M.TorusCoords) : τ.cls S.holeSet = τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  rw [τ.curveCls_eq_radSum S hG]
  have hperm : ∑ d ∈ S.holeSet, G (S.cut.φ d) = ∑ d ∈ S.holeSet, G d :=
    Finset.sum_equiv S.cut.φ (fun d => by simp only [mem_holeSet, S.cut.face_φ])
      (fun d _ => rfl)
  have hω : τ.cls S.holeSet = ∑ d ∈ S.holeSet, (G (M.φ d) - G (S.cut.φ d)) := by
    unfold TorusCoords.cls
    rw [Finset.sum_sub_distrib, hperm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hG]
    abel
  rw [hω]
  have hsub : (Finset.univ.image fun i => M.α (S.inC i)) ⊆ S.holeSet := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    exact mem_holeSet.2 (face_α_inC_eq_hIn hS i)
  have hzero : ∀ d ∈ S.holeSet, d ∉ (Finset.univ.image fun i => M.α (S.inC i)) →
      G (M.φ d) - G (S.cut.φ d) = 0 := by
    intro d hd hnot
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      refine ⟨fun h => hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩), fun h => ?_⟩
      · show M.α (S.inC i) = d
        rw [← h, α_α']
      · apply face_α_outC_ne_hIn hS i
        rw [← h, α_α']
        exact mem_holeSet.1 hd
    rw [cut_φ_of_ne hne, sub_self]
  have hinj : Set.InjOn (fun i => M.α (S.inC i)) (Finset.univ : Finset (Fin (n + 1))) :=
    fun i _ j _ h => inC_injective hS (M.α.injective h)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]
  unfold VFCurve.radSum
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [cut_φ_α_inC hS i]
  simp only [φ_apply, α_α']
  abel

 
theorem flow_holeSet_σ (hS : S.IsSimple) (x : D) :
    M.flow S.holeSet (M.σ x) = (S.holeInd x + S.inSec x) - (S.holeInd (M.σ x) + S.inSec (M.σ x)) := by
  have hflow : M.flow S.holeSet (M.σ x) =
      (if S.cut.face (M.σ x) = S.hIn then 1 else 0) - S.holeInd (M.σ x) := by
    show (if M.σ x ∈ S.holeSet then (1 : ℤ) else 0) - (if M.α (M.σ x) ∈ S.holeSet then 1 else 0) =
      (if S.cut.face (M.σ x) = S.hIn then 1 else 0) -
        (if S.cut.face (M.α (M.σ x)) = S.hIn then 1 else 0)
    rw [ind_holeSet, ind_holeSet]
  have hI : ∀ y, S.holeInd y = if S.cut.face (M.α y) = S.hIn then 1 else 0 := fun y => rfl
  have key : (if S.cut.face (M.σ x) = S.hIn then (1 : ℤ) else 0) =
      S.holeInd x + S.inSec x - S.inSec (M.σ x) := by
    by_cases hin : ∃ i, x = S.inC i
    · obtain ⟨i, rfl⟩ := hin
      rw [if_neg (face_σ_inC_ne_hIn hS i), hI, if_pos (face_α_inC_eq_hIn hS i),
        inSec_eq_zero (fun ⟨j, hj⟩ => inC_not_mem_sector' hS i j hj),
        inSec_eq_one ⟨i, σ_inC_mem_sector i⟩] <;> norm_num
    by_cases hout : ∃ i, x = S.outC i
    · obtain ⟨i, rfl⟩ := hout
      rw [if_pos (face_σ_outC_eq_hIn hS i), hI, if_neg (face_α_outC_ne_hIn hS i),
        inSec_eq_one ⟨i, outC_mem_sector (S := S) i⟩,
        inSec_eq_zero (fun ⟨j, hj⟩ => σ_outC_not_mem_sector hS i j hj)] <;> norm_num
    push_neg at hin hout
    have hx : ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i := fun i => ⟨hin i, hout i⟩
    have hf : S.cut.face (M.σ x) = S.cut.face (M.α x) := by
      rw [← cut_σ_of_ne hx]
      exact S.cut.cornerFace_eq x
    rw [inSec_σ_of_ne hS hx, hf, hI]
    ring
  rw [hflow, key]
  ring

 
theorem crossing_holeSet (hS : S.IsSimple) {n' : ℕ} (S' : M.VFCurve n') :
    S'.crossing S.holeSet = ∑ j, ((S.holeInd (S'.inC j) + S.inSec (S'.inC j)) -
      (S.holeInd (S'.outC j) + S.inSec (S'.outC j))) := by
  have hQ : ∀ c, (-(S.holeInd (M.σ c) + S.inSec (M.σ c))) =
      (-(S.holeInd c + S.inSec c)) + M.flow S.holeSet (M.σ c) := by
    intro c
    rw [flow_holeSet_σ hS c]
    ring
  rw [S'.crossing_eq_crossingN, S'.crossingN_eq_radSum (f := M.flow S.holeSet)
    (Q := fun y => -(S.holeInd y + S.inSec y)) hQ]
  unfold VFCurve.radSum
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  ring

end VFCurve

end GNW.CMap
end Source_TorusCylArcHole

section Source_TorusCylArcSector
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

 

 
lemma vert_of_mem_sectorOf (N : CMap D) {c e d : D} (hd : d ∈ N.sectorOf c e) :
    N.vert d = N.vert c := by
  classical
  unfold sectorOf at hd
  rw [Finset.mem_filter] at hd
  obtain ⟨j, -, rfl, -⟩ := hd.2
  exact (N.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

 
lemma exists_first_pos_arrival (N : CMap D) {x y : D} (hxy : N.σ.SameCycle x y) :
    ∃ T, 0 < T ∧ (N.σ ^ T) x = y ∧ ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y := by
  classical
  obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
  have hex : ∃ t, 0 < t ∧ (N.σ ^ t) x = y := by
    refine ⟨k + orderOf N.σ, by have := orderOf_pos N.σ; omega, ?_⟩
    rw [pow_add, pow_orderOf_eq_one, mul_one, hk]
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun t ht0 htT h => Nat.find_min hex htT ⟨ht0, h⟩⟩

 
lemma pow_succ_injOn_of_first (N : CMap D) {x y : D} {T : ℕ} (hTy : (N.σ ^ T) x = y)
    (hmin : ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y) :
    Set.InjOn (fun j => (N.σ ^ (j + 1)) x) (Finset.range T : Set ℕ) := by
  have key : ∀ a b, a < b → b < T → (N.σ ^ (a + 1)) x = (N.σ ^ (b + 1)) x → False := by
    intro a b hab hb heq
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h1 : (N.σ ^ (p + 1)) x = x := by
      have : (N.σ ^ (a + 1)) ((N.σ ^ (p + 1)) x) = (N.σ ^ (a + 1)) x := by
        rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
      exact (N.σ ^ (a + 1)).injective this
    have h2 : (N.σ ^ (T - (p + 1))) x = y := by
      have : (N.σ ^ T) x = (N.σ ^ (T - (p + 1))) ((N.σ ^ (p + 1)) x) := by
        rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
      rw [h1] at this; rw [← this]; exact hTy
    exact hmin (T - (p + 1)) (by omega) (by omega) h2
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hb hab
  · exact key b a hlt ha hab.symm

 
lemma sectorOf_eq_image (N : CMap D) {x y : D} {T : ℕ} (hT : 0 < T) (hTy : (N.σ ^ T) x = y)
    (hmin : ∀ t, 0 < t → t < T → (N.σ ^ t) x ≠ y) :
    N.sectorOf x y = (Finset.range T).image fun j => (N.σ ^ (j + 1)) x := by
  classical
  ext d
  simp only [sectorOf, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨J, hJ0, rfl, hJ⟩
    by_cases hJL : J ≤ T
    · exact ⟨J - 1, by omega, by rw [Nat.sub_add_cancel hJ0]⟩
    · exact absurd hTy (hJ _ hT (by omega))
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, Nat.succ_pos _, rfl, fun j' hj'0 hj'j => hmin j' hj'0 (by omega)⟩

 

lemma sectorOf_congr (N N' : CMap D) {c c' e z : D} (hc : N.σ c = N'.σ c')
    (hreach : N.σ.SameCycle c e) (hz : c = z ∨ e = z)
    (hagree : ∀ x, N.σ.SameCycle c x → x ≠ z → N.σ x = N'.σ x) :
    N.sectorOf c e = N'.sectorOf c' e := by
  obtain ⟨T, hT, hTy, hmin⟩ := N.exists_first_pos_arrival hreach
  have hne : ∀ t, 0 < t → t < T → (N.σ ^ t) c ≠ z := by
    intro t ht0 htT h
    rcases hz with hcz | hez
    · subst hcz
      apply hmin (T - t) (by omega) (by omega)
      rw [← hTy]
      conv_rhs => rw [show T = (T - t) + t by omega, pow_add, Perm.mul_apply, h]
    · exact hmin t ht0 htT (h.trans hez.symm)
  have heq : ∀ t, 0 < t → t ≤ T → (N.σ ^ t) c = (N'.σ ^ t) c' := by
    intro t ht0 htT
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simpa using hc
      · rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih ht (by omega)]
        exact hagree _ (sameCycle_pow_apply _ _ _) (hne t ht (by omega))
  have hTy' : (N'.σ ^ T) c' = e := by rw [← heq T hT le_rfl]; exact hTy
  have hmin' : ∀ t, 0 < t → t < T → (N'.σ ^ t) c' ≠ e := fun t ht0 htT => by
    rw [← heq t ht0 htT.le]; exact hmin t ht0 htT
  rw [N.sectorOf_eq_image hT hTy hmin, N'.sectorOf_eq_image hT hTy' hmin']
  refine Finset.image_congr fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hj
  exact heq (j + 1) (Nat.succ_pos _) (by omega)

 
lemma sum_sectorOf_eq (N : CMap D) {f Q : D → ℤ} (hQ : ∀ c, Q (N.σ c) = Q c + f (N.σ c))
    {x y : D} (hxy : N.σ.SameCycle x y) : ∑ d ∈ N.sectorOf x y, f d = Q y - Q x := by
  obtain ⟨T, hT, hTy, hmin⟩ := N.exists_first_pos_arrival hxy
  rw [N.sectorOf_eq_image hT hTy hmin, Finset.sum_image (N.pow_succ_injOn_of_first hTy hmin)]
  have := potential_pow' (π := N.σ) (h := f) (G := Q) hQ T x
  rw [hTy] at this
  linarith

 

variable {M : CMap D}

 
lemma flow_sum_eq_card_sub (A K : Finset D) :
    ∑ d ∈ K, M.flow A d = ((K.filter (· ∈ A)).card : ℤ) - (K.filter fun d => M.α d ∈ A).card := by
  simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]

lemma IsFamily.card_filter_out_le {A : Finset D} (hA : M.IsFamily A) {K : Finset D}
    {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v) : (K.filter (· ∈ A)).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (hA.out_le v)
  intro d hd
  rw [Finset.mem_filter] at hd ⊢
  exact ⟨hd.2, hK d hd.1⟩

lemma IsFamily.card_filter_in_le {A : Finset D} (hA : M.IsFamily A) {K : Finset D}
    {v : M.Vertex} (hK : ∀ d ∈ K, M.vert d = v) : (K.filter fun d => M.α d ∈ A).card ≤ 1 := by
  refine Finset.card_le_one.2 fun d1 h1 d2 h2 => ?_
  rw [Finset.mem_filter] at h1 h2
  have : M.α d1 = M.α d2 := hA.in_unique h1.2 h2.2 (by
    show M.vert (M.α (M.α d1)) = M.vert (M.α (M.α d2))
    rw [M.α_α', M.α_α', hK d1 h1.1, hK d2 h2.1])
  exact M.α.injective this

 
lemma IsFamily.flow_sum_bounds {A : Finset D} (hA : M.IsFamily A) {K : Finset D} {v : M.Vertex}
    (hK : ∀ d ∈ K, M.vert d = v) :
    -1 ≤ ∑ d ∈ K, M.flow A d ∧ ∑ d ∈ K, M.flow A d ≤ 1 := by
  rw [flow_sum_eq_card_sub]
  have h1 := hA.card_filter_out_le hK
  have h2 := hA.card_filter_in_le hK
  constructor <;> omega

 
lemma IsFamily.of_flow_sum_one {A : Finset D} (hA : M.IsFamily A) {K : Finset D} {v : M.Vertex}
    (hK : ∀ d ∈ K, M.vert d = v) (h1 : ∑ d ∈ K, M.flow A d = 1) :
    (∀ d ∈ A, M.vert d = v → d ∈ K) ∧ (∀ e ∈ A, M.head e = v → M.α e ∉ K) := by
  rw [flow_sum_eq_card_sub] at h1
  have ha := hA.card_filter_out_le hK
  have hb0 : (K.filter fun d => M.α d ∈ A).card = 0 := by omega
  obtain ⟨d0, hd0⟩ := Finset.card_pos.1 (by omega : 0 < (K.filter (· ∈ A)).card)
  rw [Finset.mem_filter] at hd0
  refine ⟨fun d hd hdv => ?_, fun e he _ hαe => ?_⟩
  · have : d = d0 := hA.out_unique hd hd0.2 (hdv.trans (hK d0 hd0.1).symm)
    rw [this]; exact hd0.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
    exact hb0 hαe (by rw [M.α_α']; exact he)

 
lemma of_flow_sum_zero {A K : Finset D} (hKA : ∀ d ∈ K, d ∉ A)
    (h0 : ∑ d ∈ K, M.flow A d = 0) : ∀ e ∈ A, M.α e ∉ K := by
  rw [flow_sum_eq_card_sub] at h0
  have ha : (K.filter (· ∈ A)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hKA
  rw [ha] at h0
  have hb0 : (K.filter fun d => M.α d ∈ A).card = 0 := by omega
  intro e he hαe
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
  exact hb0 hαe (by rw [M.α_α']; exact he)

 
lemma IsFamily.potential_diff_bounds {A : Finset D} (hA : M.IsFamily A) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) {x y : D} (hxy : M.vert x = M.vert y) :
    -1 ≤ Q y - Q x ∧ Q y - Q x ≤ 1 := by
  have hs := M.sum_sectorOf_eq (f := M.flow A) hQ ((M.vert_eq_iff _ _).1 hxy)
  have hb := hA.flow_sum_bounds (K := M.sectorOf x y) (v := M.vert x)
    (fun d hd => M.vert_of_mem_sectorOf hd)
  rw [hs] at hb
  exact hb

 
lemma IsFamily.potential_top_bot {A : Finset D} (hA : M.IsFamily A) {Q : D → ℤ}
    (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c)) {x1 y1 x2 y2 : D}
    (h12 : M.vert x1 = M.vert x2) (hy1 : M.vert x1 = M.vert y1) (hy2 : M.vert x1 = M.vert y2)
    (h1 : Q y1 - Q x1 = 1) (h2 : Q y2 - Q x2 = 1) : Q x1 = Q x2 ∧ Q y1 = Q y2 := by
  have b1 := hA.potential_diff_bounds hQ (h12.symm.trans hy1)
  have b2 := hA.potential_diff_bounds hQ hy2
  constructor <;> omega

 
lemma TorusCoords.potential_tight {τ : M.TorusCoords} (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {Q : D → ℤ} (hQ : ∀ c, Q (M.σ c) = Q c + M.flow A (M.σ c))
    {n : ℕ} (S : M.VFCurve n) (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (i : Fin (n + 1)) : Q (S.outC i) - Q (S.inC i) = 1 := by
  obtain ⟨⟨d0, hd0A, hd0s⟩, -, hin⟩ := TorusCoords.tight_local hτ hA S hSN i
  have hK : ∀ d ∈ S.sector i, M.vert d = S.vertex i := fun d hd => VFCurve.mem_sector_vert hd
  have ha1 := hA.card_filter_out_le hK
  have ha0 : 0 < ((S.sector i).filter (· ∈ A)).card :=
    Finset.card_pos.2 ⟨d0, Finset.mem_filter.2 ⟨hd0s, hd0A⟩⟩
  have hb0 : ((S.sector i).filter fun d => M.α d ∈ A).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hαd
    have hhead : M.head (M.α d) = S.vertex i := by
      show M.vert (M.α (M.α d)) = S.vertex i
      rw [M.α_α']; exact hK d hd
    exact hin (M.α d) hαd hhead (by rw [M.α_α']; exact hd)
  have hsum : ∑ d ∈ S.sector i, M.flow A d = 1 := by
    rw [flow_sum_eq_card_sub, hb0]; omega
  rw [VFCurve.sector_eq_sectorOf, M.sum_sectorOf_eq (f := M.flow A) hQ (S.same_vertex i)] at hsum
  exact hsum

 

namespace VFCurve

variable {n : ℕ} {S : M.VFCurve n}

 
lemma not_corner_of_vert_ne_all {x : D} (hx : ∀ i, M.vert x ≠ S.vertex i) :
    ∀ i, x ≠ S.inC i ∧ x ≠ S.outC i :=
  fun i => ⟨fun h => hx i (by rw [h]; rfl), fun h => hx i (by rw [h]; exact VFCurve.vert_outC S i)⟩

 
lemma not_corner_of_inC_part (hS : S.IsSimple) {i : Fin (n + 1)} {w : D}
    (hwv : M.vert w = S.vertex i) (hws : w ∉ S.sector i) (hwi : w ≠ S.inC i) :
    ∀ j, w ≠ S.inC j ∧ w ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij
    exact ⟨hwi, fun h => hws (by rw [h]; exact outC_mem_sector (S := S) j)⟩
  · have hv : M.vert w ≠ S.vertex j := by
      rw [hwv]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩

 
lemma cut_sectorOf_of_not {x y : D} (hx : ∀ i, M.vert x ≠ S.vertex i) (hxy : M.vert x = M.vert y) :
    S.cut.sectorOf x y = M.sectorOf x y := by
  have hnc : ∀ w, M.vert w = M.vert x → S.cut.σ w = M.σ w := fun w hw =>
    cut_σ_of_ne (S := S) (not_corner_of_vert_ne_all (fun i => by rw [hw]; exact hx i))
  refine sectorOf_congr S.cut M (hnc x rfl) ?_ (Or.inl rfl) (fun w hw _ => hnc w ?_)
  · exact (S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_iff_of_not hx y).2 hxy)
  · exact (vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 hw)).symm

 
lemma cut_sectorOf_outC_left (hS : S.IsSimple) (i : Fin (n + 1)) {x : D} (hx : x ∈ S.sector i) :
    S.cut.sectorOf (S.outC i) x = M.sectorOf (S.inC i) x := by
  refine sectorOf_congr S.cut M (cut_σ_outC hS i) ?_ (Or.inl rfl) (fun w hw hwo => ?_)
  · exact ((S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_outC_iff hS i x).2 hx)).symm
  · have hws : w ∈ S.sector i :=
      (cut_vert_eq_outC_iff hS i w).1 ((S.cut.vert_eq_iff _ _).2 hw).symm
    exact cut_σ_of_ne (not_corner_of_mem_sector hS hws hwo)

 
lemma cut_sectorOf_inC_left (hS : S.IsSimple) (i : Fin (n + 1)) {x : D}
    (hxv : M.vert x = S.vertex i) (hx : x ∉ S.sector i) :
    S.cut.sectorOf (S.inC i) x = M.sectorOf (S.outC i) x := by
  refine sectorOf_congr S.cut M (cut_σ_inC hS i) ?_ (Or.inl rfl) (fun w hw hwi => ?_)
  · exact ((S.cut.vert_eq_iff _ _).1 ((cut_vert_eq_inC_iff hS i x).2 ⟨hxv, hx⟩)).symm
  · obtain ⟨hwv, hws⟩ := (cut_vert_eq_inC_iff hS i w).1 ((S.cut.vert_eq_iff _ _).2 hw).symm
    exact cut_σ_of_ne (not_corner_of_inC_part hS hwv hws hwi)

 
lemma cut_sectorOf_outC_right (hS : S.IsSimple) (i : Fin (n + 1)) {x : D} (hx : x ∈ S.sector i)
    (hxo : x ≠ S.outC i) : S.cut.sectorOf x (S.outC i) = M.sectorOf x (S.outC i) := by
  have hxo' : S.cut.vert x = S.cut.vert (S.outC i) := (cut_vert_eq_outC_iff hS i x).2 hx
  refine sectorOf_congr S.cut M (cut_σ_of_ne (not_corner_of_mem_sector hS hx hxo))
    ((S.cut.vert_eq_iff _ _).1 hxo') (Or.inr rfl) (fun w hw hwo => ?_)
  have hws : w ∈ S.sector i :=
    (cut_vert_eq_outC_iff hS i w).1 (((S.cut.vert_eq_iff _ _).2 hw).symm.trans hxo')
  exact cut_σ_of_ne (not_corner_of_mem_sector hS hws hwo)

 
lemma cut_sectorOf_inC_right (hS : S.IsSimple) (i : Fin (n + 1)) {x : D}
    (hxv : M.vert x = S.vertex i) (hx : x ∉ S.sector i) (hxi : x ≠ S.inC i) :
    S.cut.sectorOf x (S.inC i) = M.sectorOf x (S.inC i) := by
  have hxi' : S.cut.vert x = S.cut.vert (S.inC i) := (cut_vert_eq_inC_iff hS i x).2 ⟨hxv, hx⟩
  refine sectorOf_congr S.cut M (cut_σ_of_ne (not_corner_of_inC_part hS hxv hx hxi))
    ((S.cut.vert_eq_iff _ _).1 hxi') (Or.inr rfl) (fun w hw hwi => ?_)
  obtain ⟨hwv, hws⟩ :=
    (cut_vert_eq_inC_iff hS i w).1 (((S.cut.vert_eq_iff _ _).2 hw).symm.trans hxi')
  exact cut_σ_of_ne (not_corner_of_inC_part hS hwv hws hwi)

end VFCurve

end GNW.CMap
end Source_TorusCylArcSector
