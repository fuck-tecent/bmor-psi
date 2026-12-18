import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part002
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part020
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part021
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylBasic
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
 

noncomputable def sectorOf (N : CMap D) (c e : D) : Finset D :=
  Finset.univ.filter fun d => ∃ j : ℕ, 0 < j ∧ (N.σ ^ j) c = d ∧
    ∀ j' : ℕ, 0 < j' → j' < j → (N.σ ^ j') c ≠ e

variable {M : CMap D}

namespace VFCurve

variable {n : ℕ} (S : M.VFCurve n)

lemma sector_eq_sectorOf (i : Fin (n + 1)) : S.sector i = M.sectorOf (S.inC i) (S.outC i) := by
  classical
  ext d
  simp only [VFCurve.sector, sectorOf, Finset.mem_image, Finset.mem_range, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, Nat.succ_pos _, rfl, fun j' hj'0 hj'j => S.sectorLen_min i (by omega) hj'0⟩
  · rintro ⟨J, hJ0, rfl, hJ⟩
    by_cases hJL : J ≤ S.sectorLen i
    · exact ⟨J - 1, by omega, by rw [Nat.sub_add_cancel hJ0]⟩
    · exact absurd (S.pow_sectorLen i) (hJ _ (S.sectorLen_pos i) (by omega))

 
def hIn : S.cut.Face := S.cut.cornerFace (S.inC 0)

 
def hOut : S.cut.Face := S.cut.cornerFace (S.outC 0)

variable {S}

 
lemma mem_sector_vert {i : Fin (n + 1)} {d : D} (hd : d ∈ S.sector i) : M.vert d = S.vertex i := by
  unfold VFCurve.sector at hd
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
  exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma pow_inC_ne_inC {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ≠ S.inC i := by
  intro h
  have hL := S.pow_sectorLen i
  have h2 : (M.σ ^ S.sectorLen i) (S.inC i) = (M.σ ^ (S.sectorLen i - t)) (S.inC i) := by
    conv_lhs => rw [show S.sectorLen i = (S.sectorLen i - t) + t by omega, pow_add, Perm.mul_apply, h]
  rw [h2] at hL
  by_cases h0 : S.sectorLen i - t = 0
  · rw [h0, pow_zero, Perm.one_apply] at hL; exact S.ne i hL
  · exact S.sectorLen_min i (by omega) (by omega) hL

lemma inC_not_mem_sector (i : Fin (n + 1)) : S.inC i ∉ S.sector i := by
  intro h
  unfold VFCurve.sector at h
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hj
  exact pow_inC_ne_inC (S := S) (Nat.succ_pos j) (by omega) hj'

lemma outC_mem_sector (i : Fin (n + 1)) : S.outC i ∈ S.sector i := by
  have hpos := S.sectorLen_pos i
  unfold VFCurve.sector
  refine Finset.mem_image.2 ⟨S.sectorLen i - 1, by rw [Finset.mem_range]; omega, ?_⟩
  rw [Nat.sub_add_cancel hpos]; exact S.pow_sectorLen i

lemma pow_mem_sector {i : Fin (n + 1)} {t : ℕ} (ht0 : 0 < t) (htL : t ≤ S.sectorLen i) :
    (M.σ ^ t) (S.inC i) ∈ S.sector i := by
  unfold VFCurve.sector
  exact Finset.mem_image.2 ⟨t - 1, by rw [Finset.mem_range]; omega, by rw [Nat.sub_add_cancel ht0]⟩

 
lemma not_corner_of_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i)
    (hxe : x ≠ S.outC i) : ∀ j, x ≠ S.inC j ∧ x ≠ S.outC j := by
  intro j
  by_cases hij : j = i
  · subst hij; exact ⟨fun h => inC_not_mem_sector (S := S) j (h ▸ hx), hxe⟩
  · have hv : M.vert x ≠ S.vertex j := by
      rw [mem_sector_vert hx]; exact fun h => hij (hS.1 h).symm
    exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩

lemma cut_σ_pow_outC (hS : S.IsSimple) (i : Fin (n + 1)) :
    ∀ t, 1 ≤ t → t ≤ S.sectorLen i → (S.cut.σ ^ t) (S.outC i) = (M.σ ^ t) (S.inC i) := by
  intro t ht1 htL
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [VFCurve.cut_σ_outC hS]
    · rw [pow_succ', Perm.mul_apply, ih ht0 (by omega), pow_succ' M.σ t, Perm.mul_apply]
      have hmem : (M.σ ^ t) (S.inC i) ∈ S.sector i := pow_mem_sector ht0 (by omega)
      have hne : (M.σ ^ t) (S.inC i) ≠ S.outC i := S.sectorLen_min i (by omega) ht0
      exact VFCurve.cut_σ_of_ne (S := S) (not_corner_of_mem_sector hS hmem hne)

 
lemma cut_σ_mem_sector (hS : S.IsSimple) {i : Fin (n + 1)} {x : D} (hx : x ∈ S.sector i) :
    S.cut.σ x ∈ S.sector i := by
  by_cases hxe : x = S.outC i
  · rw [hxe, VFCurve.cut_σ_outC hS]
    simpa using pow_mem_sector (S := S) (i := i) (t := 1) one_pos (S.sectorLen_pos i)
  · rw [VFCurve.cut_σ_of_ne (S := S) (not_corner_of_mem_sector hS hx hxe)]
    unfold VFCurve.sector at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < S.sectorLen i := by
      by_contra hcon
      apply hxe
      rw [show j + 1 = S.sectorLen i by omega]; exact S.pow_sectorLen i
    rw [← Perm.mul_apply, ← pow_succ']
    exact pow_mem_sector (by omega) (by omega)

 
theorem cut_vert_eq_outC_iff (hS : S.IsSimple) (i : Fin (n + 1)) (d : D) :
    S.cut.vert d = S.cut.vert (S.outC i) ↔ d ∈ S.sector i := by
  rw [CMap.vert_eq_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := sameCycle_iff_nat.1 h.symm
    rw [← hk]
    clear hk
    induction k with
    | zero => simpa using outC_mem_sector (S := S) i
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact cut_σ_mem_sector hS ih
  · intro hd
    unfold VFCurve.sector at hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_range] at hj
    exact (sameCycle_iff_nat.2 ⟨j + 1, cut_σ_pow_outC hS i (j + 1) (by omega) (by omega)⟩).symm

 
theorem cut_vert_eq_inC_iff (hS : S.IsSimple) (i : Fin (n + 1)) (d : D) :
    S.cut.vert d = S.cut.vert (S.inC i) ↔ M.vert d = S.vertex i ∧ d ∉ S.sector i := by
  constructor
  · intro h
    refine ⟨?_, fun hd => ?_⟩
    · have h' := h
      rw [CMap.vert_eq_iff] at h'
      exact (M.vert_eq_iff _ _).2 (M.sameCycle_of_splitCorners S.pairs S.pairsAtVertices h')
    · have h1 := (cut_vert_eq_outC_iff hS i d).2 hd
      exact inC_not_mem_sector (S := S) i ((cut_vert_eq_outC_iff hS i (S.inC i)).1 (h.symm.trans h1))
  · rintro ⟨hdv, hds⟩
    
    set Mi := M.splitCorners [(S.inC i, S.outC i)] with hMi
    have hpair : M.PairsAtVertices [(S.inC i, S.outC i)] := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact S.same_vertex i
    have hagree : ∀ w, M.vert w = S.vertex i → S.cut.σ w = Mi.σ w := by
      intro w hw
      by_cases h1 : w = S.inC i
      · rw [h1, VFCurve.cut_σ_inC hS]; simp [hMi]
      by_cases h2 : w = S.outC i
      · rw [h2, VFCurve.cut_σ_outC hS]; simp [hMi]
      rw [VFCurve.cut_σ_of_ne (S := S) (fun j => ?_)]
      · simp [hMi, splitCorners, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      · by_cases hij : j = i
        · subst hij; exact ⟨h1, h2⟩
        · have hv : M.vert w ≠ S.vertex j := by rw [hw]; exact fun h => hij (hS.1 h).symm
          exact ⟨fun h => hv (by rw [h]; rfl), fun h => hv (by rw [h]; exact VFCurve.vert_outC S j)⟩
    have hequiv : ∀ z, M.vert z = S.vertex i → ∀ w,
        (S.cut.vert z = S.cut.vert w ↔ Mi.vert z = Mi.vert w) := by
      intro z hz w
      rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
      refine sameCycle_iff_of_agree (fun w' hw' => hagree w' ?_) w
      have := M.sameCycle_of_splitCorners _ hpair hw'
      rw [← hz]; exact ((M.vert_eq_iff _ _).2 this).symm
    have hcv : M.vert d = M.vert (S.inC i) := hdv
    rcases M.splitCorners_single_vert_cases (S.ne i) (S.same_vertex i) hcv with h | h
    · exact (hequiv d hdv _).2 h
    · exfalso
      have h' := (hequiv d hdv _).2 h
      exact hds ((cut_vert_eq_outC_iff hS i d).1 h')

 
theorem cut_vert_eq_iff_of_not {d : D} (hd : ∀ i, M.vert d ≠ S.vertex i) (d' : D) :
    S.cut.vert d = S.cut.vert d' ↔ M.vert d = M.vert d' := by
  rw [CMap.vert_eq_iff, CMap.vert_eq_iff]
  refine sameCycle_iff_of_agree (fun w hw => ?_) d'
  have hwv : M.vert w = M.vert d := ((M.vert_eq_iff _ _).2 hw).symm
  refine VFCurve.cut_σ_of_ne (S := S) (fun i => ⟨fun h => hd i ?_, fun h => hd i ?_⟩)
  · rw [← hwv, h]; rfl
  · rw [← hwv, h]; exact VFCurve.vert_outC S i

 
theorem vert_eq_of_cut_vert_eq {d d' : D} (h : S.cut.vert d = S.cut.vert d') :
    M.vert d = M.vert d' := by
  rw [CMap.vert_eq_iff] at h ⊢
  exact M.sameCycle_of_splitCorners S.pairs S.pairsAtVertices h

end VFCurve

 
private lemma reach_of_sameCycle_aux (K : CMap D) {a b : D} (h : K.σ.SameCycle a b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.tail (Or.inl rfl)

 
private lemma reach_symm_aux (K : CMap D) {a b : D}
    (h : Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | rfl
    · exact (reach_of_sameCycle_aux K
        (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))).trans ih
    · have h1 : Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) (K.α x) x :=
        Relation.ReflTransGen.single (Or.inr (K.α_α' x).symm)
      exact h1.trans ih

 

namespace TorusCoords

variable {τ : M.TorusCoords}

 

theorem tight_local (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    (∃ d ∈ A, d ∈ S.sector i) ∧ (∀ d ∈ A, M.vert d = S.vertex i → d ∈ S.sector i) ∧
      ∀ e ∈ A, M.head e = S.vertex i → M.α e ∉ S.sector i := by
  classical
  
  have hsec : ∀ j, ∀ d ∈ S.sector j, M.vert d = S.vertex j := by
    intro j d hd
    unfold VFCurve.sector at hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  set a : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (· ∈ A)).card with ha
  set b : Fin (n + 1) → ℕ := fun j => ((S.sector j).filter (fun d => M.α d ∈ A)).card with hb
  have hflow : ∀ j, ∑ d ∈ S.sector j, M.flow A d = (a j : ℤ) - b j := by
    intro j
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole, ha, hb]
  have ha1 : ∀ j, a j ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hA.out_le (S.vertex j))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hsec j d hd.1⟩
  have hsum : ∑ j, ((a j : ℤ) - b j) = n + 1 := by
    have h1 := hτ.1 n S A hA.balanced
    unfold VFCurve.crossing at h1
    simp only [hflow] at h1
    rw [h1, ← hSN]; push_cast; ring
  have hone : ∀ j, (a j : ℤ) - b j = 1 := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ((a j : ℤ) - b j) := by
      intro j _; have := ha1 j; omega
    have hz : ∑ j, (1 - ((a j : ℤ) - b j)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz j (Finset.mem_univ _)
    linarith
  have hai : a i = 1 := by have := hone i; have := ha1 i; omega
  have hbi : b i = 0 := by have := hone i; have := ha1 i; omega
  obtain ⟨d0, hd0⟩ : ((S.sector i).filter (· ∈ A)).Nonempty := by
    rw [← Finset.card_pos]; change 0 < a i; omega
  rw [Finset.mem_filter] at hd0
  refine ⟨⟨d0, hd0.2, hd0.1⟩, fun d hd hdv => ?_, fun e he hev hαe => ?_⟩
  · have : d = d0 := hA.out_unique hd hd0.2 (hdv.trans (hsec i d0 hd0.1).symm)
    rw [this]; exact hd0.1
  · have : M.α e ∈ (S.sector i).filter (fun d => M.α d ∈ A) := by
      rw [Finset.mem_filter]; exact ⟨hαe, by rw [M.α_α]; exact he⟩
    have hb0 : 0 < b i := Finset.card_pos.2 ⟨_, this⟩
    omega

 
theorem cut_connected_of_tight (hM : M.Connected) (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) : S.cut.Connected := by
  classical
  have hsymm : ∀ a b, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) b a :=
    fun a b h => reach_symm_aux S.cut h
  have hα : ∀ a, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a (M.α a) :=
    fun a => Relation.ReflTransGen.single (Or.inr rfl)
  have hvert : ∀ a b, S.cut.vert a = S.cut.vert b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b :=
    fun a b h => reach_of_sameCycle_aux S.cut ((S.cut.vert_eq_iff a b).1 h)
  have hface : ∀ a b, S.cut.φ.SameCycle a b →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) a b :=
    fun a b h => reach_of_face_eq S.cut ((S.cut.face_eq_iff a b).2 h)
  have hin : ∀ i j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.inC i) (S.inC j) := fun i j =>
    (hα _).trans ((hface _ _ (VFCurve.cut_sameCycle_inC hS i j)).trans (hsymm _ _ (hα _)))
  have hout : ∀ i j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC i) (S.outC j) := fun i j =>
    (hα _).trans ((hface _ _ (VFCurve.cut_sameCycle_outC hS i j)).trans (hsymm _ _ (hα _)))
  
  have key : ∃ j, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC 0) (S.inC j) := by
    obtain ⟨d0, hd0A, hd0s⟩ := (tight_local hτ hA S hSN 0).1
    have hd0v : M.vert d0 = S.vertex 0 := VFCurve.mem_sector_vert hd0s
    have hR0 : Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0) d0 :=
      hvert _ _ ((VFCurve.cut_vert_eq_outC_iff hS 0 d0).2 hd0s).symm
    have hhit : ∀ d ∈ A, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) d → ∀ j, M.head d = S.vertex j →
        Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0) (S.inC j) := by
      intro d hdA hRd j hj
      have h3 := (tight_local hτ hA S hSN j).2.2 d hdA hj
      have hv : M.vert (M.α d) = S.vertex j := by rw [← hj]; rfl
      exact (hRd.trans (hα d)).trans (hvert _ _ ((VFCurve.cut_vert_eq_inC_iff hS j _).2 ⟨hv, h3⟩))
    by_contra hno
    push_neg at hno
    have hstep : ∀ d ∈ A, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) d →
        Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) (S.outC 0)
          (M.famNext A d) ∧ ∀ j, M.head d ≠ S.vertex j := by
      intro d hdA hRd
      have hnot : ∀ j, M.head d ≠ S.vertex j := fun j hj => hno j (hhit d hdA hRd j hj)
      refine ⟨?_, hnot⟩
      have hv : M.vert (M.α d) = M.head d := rfl
      have hcv : S.cut.vert (M.α d) = S.cut.vert (M.famNext A d) :=
        (VFCurve.cut_vert_eq_iff_of_not (by rw [hv]; exact hnot) _).2
          (by rw [hv, hA.vert_famNext hdA])
      exact (hRd.trans (hα d)).trans (hvert _ _ hcv)
    have hall : ∀ t, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
        (S.outC 0) ((M.famNext A)^[t] d0) := by
      intro t
      induction t with
      | zero => exact hR0
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep _ (hA.famNext_iterate_mem hd0A t) ih).1
    obtain ⟨N, hN0, hN⟩ := hA.famNext_exists_period
    have heA : (M.famNext A)^[N - 1] d0 ∈ A := hA.famNext_iterate_mem hd0A _
    have hfe : M.famNext A ((M.famNext A)^[N - 1] d0) = d0 := by
      have h := hN d0 hd0A
      rw [show N = N - 1 + 1 by omega, Function.iterate_succ_apply'] at h
      exact h
    apply (hstep _ heA (hall _)).2 0
    rw [← hA.vert_famNext heA, hfe, hd0v]
  obtain ⟨j0, hj0⟩ := key
  have hio : ∀ i, Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x)
      (S.outC i) (S.inC i) := fun i => (hout i 0).trans (hj0.trans (hin j0 i))
  have step : ∀ x y, (y = M.σ x ∨ y = M.α x) →
      Relation.ReflTransGen (fun x y => y = S.cut.σ x ∨ y = S.cut.α x) x y := by
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ i, x = S.inC i ∨ x = S.outC i
      · obtain ⟨i, rfl | rfl⟩ := hx
        · rw [← VFCurve.cut_σ_outC hS i]
          exact (hsymm _ _ (hio i)).trans (Relation.ReflTransGen.single (Or.inl rfl))
        · rw [← VFCurve.cut_σ_inC hS i]
          exact (hio i).trans (Relation.ReflTransGen.single (Or.inl rfl))
      · push_neg at hx
        exact Relation.ReflTransGen.single (Or.inl (VFCurve.cut_σ_of_ne hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  intro d e
  induction hM d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)

 
theorem cut_isSphere_of_tight (hM : M.IsTorus) (hτ : τ.IsGood) {A : Finset D}
    (hA : M.IsFamily A) {n : ℕ} {S : M.VFCurve n} (hS : S.IsSimple)
    (hSN : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) : S.cut.IsSphere :=
  VFCurve.cut_isSphere hM hS (cut_connected_of_tight hM.1 hτ hA hS hSN)

end TorusCoords

 

variable {n : ℕ} (S : M.VFCurve n)

 
structure CylArc where
   
  m : ℕ
  bL : S.cut.Face
  bR : S.cut.Face
  arc : S.cut.VFArc bL bR m
  simple : arc.IsSimple
  holes : (bL = S.hOut ∧ bR = S.hIn) ∨ (bL = S.hIn ∧ bR = S.hOut)
   
  inner : ∀ k : Fin (m + 1), 0 < k.val → k.val < m → ∀ i, M.vert (arc.inC k) ≠ S.vertex i
   

  start : ∀ i, M.vert (arc.inC 0) = S.vertex i →
    arc.inC 0 = S.inC i ∨ arc.inC 0 = S.outC i ∨
      (m = 0 ∧ (arc.outC (Fin.last m) = S.inC i ∨ arc.outC (Fin.last m) = S.outC i))
   
  stop : ∀ i, M.vert (arc.outC (Fin.last m)) = S.vertex i →
    arc.outC (Fin.last m) = S.inC i ∨ arc.outC (Fin.last m) = S.outC i ∨
      (m = 0 ∧ (arc.inC 0 = S.inC i ∨ arc.inC 0 = S.outC i))

namespace CylArc

variable {S} (CA : CylArc S)

 
noncomputable def sector (k : Fin (CA.m + 1)) : Finset D := S.cut.sectorOf (CA.arc.inC k) (CA.arc.outC k)

 
def Split (d : D) : Prop :=
  (∃ i, M.vert d = S.vertex i) ∨ ∃ k, S.cut.vert d = CA.arc.vertex k

 
def High (d : D) : Prop :=
  (∀ i, M.vert d = S.vertex i → d ∈ S.sector i) ∧
    ∀ k, S.cut.vert d = CA.arc.vertex k → d ∈ CA.sector k

 
def Low (d : D) : Prop :=
  (∀ i, M.vert d = S.vertex i → d ∉ S.sector i) ∧
    ∀ k, S.cut.vert d = CA.arc.vertex k → d ∉ CA.sector k

 

def APos (A : Finset D) : Prop :=
  (∀ k, ∀ d ∈ A, S.cut.vert d = CA.arc.vertex k → d ∈ CA.sector k) ∧
  (∀ k, ∀ e ∈ A, S.cut.head e = CA.arc.vertex k → M.α e ∉ CA.sector k) ∧
  ∀ k, (∀ i, M.vert (CA.arc.inC k) ≠ S.vertex i) → ∃ d ∈ A, S.cut.vert d = CA.arc.vertex k

 
abbrev disc : CMap D := CA.arc.cut

 
theorem vert_eq_of_disc_vert_eq {d d' : D} (h : CA.disc.vert d = CA.disc.vert d') : M.vert d = M.vert d' := by
  apply VFCurve.vert_eq_of_cut_vert_eq (S := S)
  rw [CMap.vert_eq_iff] at h ⊢
  exact S.cut.sameCycle_of_splitCorners CA.arc.pairs (VFArc.pairsAtVertices CA.arc) h

 
theorem disc_vert_eq_of_not_split {d d' : D} (hd : ¬ CA.Split d) (h : M.vert d = M.vert d') :
    CA.disc.vert d = CA.disc.vert d' := by
  have hS0 : ∀ i, M.vert d ≠ S.vertex i := fun i hi => hd (Or.inl ⟨i, hi⟩)
  have hA0 : ∀ k, S.cut.vert d ≠ CA.arc.vertex k := fun k hk => hd (Or.inr ⟨k, hk⟩)
  have hcut : S.cut.vert d = S.cut.vert d' := (VFCurve.cut_vert_eq_iff_of_not hS0 d').2 h
  rw [CMap.vert_eq_iff] at hcut ⊢
  refine (sameCycle_iff_of_agree (f := S.cut.σ) (g := CA.disc.σ) (fun w hw => ?_) d').2 hcut
  have hwv : S.cut.vert w = S.cut.vert d := ((S.cut.vert_eq_iff _ _).2 hw).symm
  refine VFArc.cut_σ_of_ne (A := CA.arc) (fun k => ⟨fun hk => hA0 k ?_, fun hk => hA0 k ?_⟩)
  · rw [← hwv, hk]; rfl
  · rw [← hwv, hk]; exact (S.cut.vert_eq_iff _ _).2 (CA.arc.same_vertex k).symm

 
theorem split_iff_of_vert_eq {d d' : D} (h : M.vert d = M.vert d') : CA.Split d ↔ CA.Split d' := by
  by_cases hS0 : ∃ i, M.vert d = S.vertex i
  · obtain ⟨i, hi⟩ := hS0
    exact ⟨fun _ => Or.inl ⟨i, h ▸ hi⟩, fun _ => Or.inl ⟨i, hi⟩⟩
  · push_neg at hS0
    have hcut : S.cut.vert d = S.cut.vert d' := (VFCurve.cut_vert_eq_iff_of_not hS0 d').2 h
    unfold Split
    constructor
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact absurd hi (hS0 i)
      · exact Or.inr ⟨k, hcut.symm.trans hk⟩
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · exact absurd (h.trans hi) (hS0 i)
      · exact Or.inr ⟨k, hcut.trans hk⟩

 
theorem disc_isSphere (hZ : S.cut.IsSphere) : CA.disc.IsSphere := VFArc.cut_isSphere hZ CA.simple

 
theorem disc_isSimple (hMs : M.IsSimple) : CA.disc.IsSimple := by
  refine ⟨fun d h => ?_, fun d e hv hh => ?_⟩
  · exact hMs.head_ne d (CA.vert_eq_of_disc_vert_eq h)
  · exact hMs.eq_of_vert_head d e (CA.vert_eq_of_disc_vert_eq hv) (CA.vert_eq_of_disc_vert_eq hh)

end CylArc

end GNW.CMap
end Source_TorusCylBasic

section Source_TorusFoldCyc
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace FoldCyc

open FamHeight

 
lemma vert_of_mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {d : D}
    (hd : d ∈ S.sector i) : M.vert d = M.vert (S.inC i) := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
  exact vert_pow _ _

lemma mem_sector {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) {j : ℕ} (hj : j < S.sectorLen i) :
    (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i :=
  Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩

lemma sum_ind_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) ≤ 1 := by
  calc ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0)
      = (((S.sector i).filter (· ∈ A)).card : ℤ) := by rw [Finset.sum_boole]
    _ ≤ ((A.filter fun d => M.vert d = M.vert (S.inC i)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card fun d hd => by
          rw [Finset.mem_filter] at hd ⊢
          exact ⟨hd.2, vert_of_mem_sector S i hd.1⟩
    _ ≤ 1 := by exact_mod_cast hA.out_le _

lemma sum_flow_eq (A : Finset D) {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = ∑ d ∈ S.sector i, (if d ∈ A then (1 : ℤ) else 0) -
      ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) := by
  unfold flow
  rw [Finset.sum_sub_distrib]

 
lemma sector_flow_le_one {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) : ∑ d ∈ S.sector i, M.flow A d ≤ 1 := by
  rw [sum_flow_eq]
  have h1 := sum_ind_le_one hA S i
  have h2 : 0 ≤ ∑ d ∈ S.sector i, (if M.α d ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
  linarith

 
lemma α_not_mem_of_sector {A : Finset D} (hA : M.IsFamily A) {n : ℕ} (S : M.VFCurve n)
    (i : Fin (n + 1)) (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) {d : D} (hd : d ∈ S.sector i) :
    M.α d ∉ A := by
  intro hαd
  rw [sum_flow_eq] at h1
  have h2 := sum_ind_le_one hA S i
  have h3 : (if M.α d ∈ A then (1 : ℤ) else 0) ≤
      ∑ x ∈ S.sector i, (if M.α x ∈ A then (1 : ℤ) else 0) :=
    Finset.single_le_sum (f := fun x => if M.α x ∈ A then (1 : ℤ) else 0)
      (fun x _ => by split_ifs <;> norm_num) hd
  simp only [hαd, ↓reduceIte] at h3
  linarith

 
lemma exists_mem_sector {A : Finset D} {n : ℕ} (S : M.VFCurve n) (i : Fin (n + 1))
    (h1 : ∑ d ∈ S.sector i, M.flow A d = 1) : ∃ d ∈ S.sector i, d ∈ A := by
  by_contra hne
  have h0 : ∑ d ∈ S.sector i, M.flow A d ≤ 0 := by
    refine Finset.sum_nonpos fun d hd => ?_
    have : d ∉ A := fun hdA => hne ⟨d, hd, hdA⟩
    unfold flow
    simp only [this, ↓reduceIte]
    split_ifs <;> norm_num
  linarith

end FoldCyc

open FoldCyc FamHeight

 
theorem sector_flow_eq_one (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∑ d ∈ S.sector i, M.flow A d = 1 := by
  have hcr := hτ.1 n S A hA.balanced
  unfold VFCurve.crossing at hcr
  rw [← hSA] at hcr
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 - ∑ d ∈ S.sector j, M.flow A d :=
    fun j _ => sub_nonneg.2 (sector_flow_le_one hA S j)
  have h0 : ∑ j, (1 - ∑ d ∈ S.sector j, M.flow A d) = 0 := by
    rw [Finset.sum_sub_distrib, hcr]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 h0 i (Finset.mem_univ _)
  linarith

 
theorem exists_mem_vertex (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)) (i : Fin (n + 1)) :
    ∃ d ∈ A, M.vert d = S.vertex i := by
  obtain ⟨d, hd, hdA⟩ := exists_mem_sector S i (sector_flow_eq_one hτ hA S hSA i)
  exact ⟨d, hdA, vert_of_mem_sector S i hd⟩

 
theorem dvd_sub_of_mem_cyc (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {a : ℤ × ℤ}
    (hcyc : ∀ C ∈ M.famCycles A, τ.cls C = a) {k : ℕ} (hk : (M.famCycles A).card = k) {n : ℕ}
    (S : M.VFCurve n) (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    {C : Finset D} (hC : C ∈ M.famCycles A) {i j : Fin (n + 1)}
    (hi : ∃ d ∈ C, M.vert d = S.vertex i) (hj : ∃ d ∈ C, M.vert d = S.vertex j) :
    (k : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
  classical
  obtain ⟨hCcyc, hCA⟩ := hA.mem_famCycles hC
  have hCf : M.IsFamily C := hCcyc.isFamily
  
  have hclsA : τ.cls A = k • a := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl hcyc, Finset.sum_const, hk]
  have hdetA : ∀ w, det (τ.cls A) w = (k : ℤ) * det (τ.cls C) w := by
    intro w
    rw [hclsA, hcyc C hC]
    unfold det
    rw [Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul]
    ring
  
  obtain ⟨hgA, hσA, hshA⟩ := exists_height hτ A hA.balanced
  obtain ⟨hgC, hσC, hshC⟩ := exists_height hτ C hCf.balanced
  obtain ⟨PA, hPA⟩ : ∃ P : D → ℤ, ∀ d, P d = hgA (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ P : D → ℤ, ∀ d, P d = hgC (τ.cover.face (d, 0)) := ⟨_, fun _ => rfl⟩
  have hPAσ : ∀ x, PA (M.σ x) = PA x + M.flow A x := by
    intro x; rw [hPA, hPA]; exact hgt_σ hσA x
  have hPCσ : ∀ x, PC (M.σ x) = PC x + M.flow C x := by
    intro x; rw [hPC, hPC]; exact hgt_σ hσC x
  have hPAφ : ∀ d, PA d = PA (M.σ (M.α d)) + det (τ.cls A) (τ.ω d) := by
    intro d; rw [hPA, hPA]; exact hgt_φ hshA d
  have hPCφ : ∀ d, PC d = PC (M.σ (M.α d)) + det (τ.cls C) (τ.ω d) := by
    intro d; rw [hPC, hPC]; exact hgt_φ hshC d
  
  obtain ⟨f, hfdef⟩ : ∃ f : D → ℤ, ∀ x, f x = M.flow A x - (k : ℤ) * M.flow C x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D → ℤ, ∀ d, Ψ d = PA d - (k : ℤ) * PC d := ⟨_, fun _ => rfl⟩
  have hΨσ : ∀ x, Ψ (M.σ x) = Ψ x + f x := by
    intro x; rw [hΨ, hΨ, hPAσ, hPCσ, hfdef]; ring
  have hΨφ : ∀ d, Ψ (M.φ d) = Ψ d := by
    intro d
    have e1 := hPAφ d
    have e2 := hPCφ d
    rw [hdetA] at e1
    rw [hΨ, hΨ, M.φ_apply]
    linear_combination -e1 + (k : ℤ) * e2
  have hΨface : ∀ x y, M.face x = M.face y → Ψ x = Ψ y := fun x y h =>
    sameCycle_const hΨφ ((M.face_eq_iff x y).1 h)
  
  have hΨnext : ∀ d ∈ C, Ψ (M.famNext C d) = Ψ d := by
    intro d hd
    have e1 := walk hA hPAσ (hCA hd)
    have e2 := walk hCf hPCσ hd
    have e3 := hA.famNext_of_subset hCf hCA hd
    rw [← hΨφ d, M.φ_apply, hΨ, hΨ, e2, e3, e1]
  obtain ⟨d₀, hd₀C, hd₀v⟩ := hi
  have hΨC : ∀ d ∈ C, Ψ d = Ψ d₀ := by
    intro d hd
    obtain ⟨t, rfl⟩ := hCcyc.exists_iterate hd₀C hd
    clear hd
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', hΨnext _ (hCf.famNext_iterate_mem hd₀C t), ih]
  
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : D → ℤ, ∀ c, Φ c = Ψ (M.σ c) := ⟨_, fun _ => rfl⟩
  have hΦ : ∀ c, Φ (M.σ c) = Φ c + f (M.σ c) := by
    intro c; rw [hΦdef, hΦdef, hΨσ]
  have hsec : ∀ i, Φ (S.outC i) = Φ (S.inC i) + ∑ d ∈ S.sector i, f d := by
    intro i
    rw [S.sum_sector f i, ← S.pow_sectorLen i, potential_pow' hΦ]
  
  have hstep : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC (i + 1)) - Φ (S.inC i) - 1 := by
    intro i
    have e1 : Φ (S.outC i) = Φ (S.inC (i + 1)) := by
      rw [hΦdef, hΦdef]
      exact hΨface _ _ (S.same_face i)
    have e2 := hsec i
    have e3 : ∑ d ∈ S.sector i, f d =
        ∑ d ∈ S.sector i, M.flow A d - (k : ℤ) * ∑ d ∈ S.sector i, M.flow C d := by
      simp only [hfdef]
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sector_flow_eq_one hτ hA S hSA i] at e3
    refine ⟨-∑ d ∈ S.sector i, M.flow C d, ?_⟩
    rw [← e1, e2, e3]
    ring
  have hind : ∀ i : Fin (n + 1), (k : ℤ) ∣ Φ (S.inC i) - Φ (S.inC 0) - ((i : ℕ) : ℤ) := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h1 := hstep i.castSucc
      rw [Fin.coeSucc_eq_succ] at h1
      have h2 := dvd_add h1 ih
      convert h2 using 1
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      ring
  
  have hon : ∀ i : Fin (n + 1), (∃ d ∈ C, M.vert d = S.vertex i) → Φ (S.inC i) = Ψ d₀ := by
    rintro i ⟨o, hoC, hov⟩
    have hs1 := sector_flow_eq_one hτ hA S hSA i
    obtain ⟨o', ho'sec, ho'A⟩ := exists_mem_sector S i hs1
    have hoo' : o' = o :=
      hA.out_unique ho'A (hCA hoC) ((vert_of_mem_sector S i ho'sec).trans hov.symm)
    have ho'C : o' ∈ C := hoo' ▸ hoC
    obtain ⟨r, hr, hro⟩ := Finset.mem_image.1 ho'sec
    have hrm : r < S.sectorLen i := Finset.mem_range.1 hr
    have hex : ∃ r, (M.σ ^ (r + 1)) (S.inC i) = o' := ⟨r, hro⟩
    have hr₀spec : (M.σ ^ (Nat.find hex + 1)) (S.inC i) = o' := Nat.find_spec hex
    have hr₀le : Nat.find hex ≤ r := Nat.find_min' hex hro
    have hz : ∀ j ∈ Finset.range (Nat.find hex), f ((M.σ ^ (j + 1)) (S.inC i)) = 0 := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have hxsec : (M.σ ^ (j + 1)) (S.inC i) ∈ S.sector i := mem_sector S i (by omega)
      have hαx : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ A := α_not_mem_of_sector hA S i hs1 hxsec
      have hxo : (M.σ ^ (j + 1)) (S.inC i) ≠ o' := Nat.find_min hex hj'
      have hxA : (M.σ ^ (j + 1)) (S.inC i) ∉ A := fun hxA => hxo (hA.out_unique hxA ho'A
        ((vert_of_mem_sector S i hxsec).trans (vert_of_mem_sector S i ho'sec).symm))
      have hxC : (M.σ ^ (j + 1)) (S.inC i) ∉ C := fun h => hxA (hCA h)
      have hαxC : M.α ((M.σ ^ (j + 1)) (S.inC i)) ∉ C := fun h => hαx (hCA h)
      rw [hfdef]
      simp [flow, hxA, hαx, hxC, hαxC]
    have hfo : f o' = 1 - k := by
      rw [hfdef]
      simp [flow, ho'A, hA.α_not_mem _ ho'A, ho'C, hCf.α_not_mem _ ho'C]
    have e1 := potential_pow' hΦ (Nat.find hex + 1) (S.inC i)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero hz, hr₀spec, hfo] at e1
    have e2 : Φ o' = Ψ o' + f o' := by rw [hΦdef, hΨσ]
    rw [hfo] at e2
    rw [← hΨC o' ho'C]
    linarith
  have hYi := hon i ⟨d₀, hd₀C, hd₀v⟩
  have hYj := hon j hj
  have h := dvd_sub (hind j) (hind i)
  convert h using 1
  rw [hYi, hYj]
  ring

end GNW.CMap.TorusCoords
end Source_TorusFoldCyc

section Source_TorusSpanCyc
namespace GNW

open SimpleGraph CMap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 
theorem isHamiltonian_of_spanning_cyc (h4 : G.IsKVertexConnected 4) (ρ : G.RotationSystem)
    {A : Finset G.Dart} (hA : ρ.toCMap.IsFamily A)
    (hspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    (h1 : (ρ.toCMap.famCycles A).card = 1) : G.IsHamiltonian := by
  classical
  set M := ρ.toCMap with hMdef
  have hconnG : G.Connected := h4.connected (by norm_num)
  have hcard : 2 ≤ Nat.card V := by
    have h1 := h4.one_lt_card (by norm_num)
    rw [ENat.card_eq_coe_natCard V] at h1
    exact_mod_cast h1
  
  have hout : ∀ u : V, ∃ d ∈ A, d.fst = u := by
    intro u
    obtain ⟨w, huw⟩ := hconnG.exists_adj_of_two_le_card hcard u
    obtain ⟨d, hd, hdv⟩ := hspan (M.vert (⟨(u, w), huw⟩ : G.Dart))
    exact ⟨d, hd, (ρ.vert_eq_vert_iff d _).1 hdv⟩
  have hin : ∀ u : V, ∃ d ∈ A, d.snd = u := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := (hA.exists_head_iff (M.vert d)).2 ⟨d, hd, rfl⟩
    exact ⟨e, he, by rw [← hdu]; exact (ρ.head_eq_vert_iff e d).1 heu⟩
  have out_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.fst = d'.fst → d = d' := fun d hd d' hd' h =>
    hA.out_unique hd hd' ((ρ.vert_eq_vert_iff d d').2 h)
  have in_uniq : ∀ d ∈ A, ∀ d' ∈ A, d.snd = d'.snd → d = d' := by
    intro d hd d' hd' h
    apply hA.in_unique hd hd'
    obtain ⟨e, -, he⟩ := hout d.snd
    have h2 : M.head d = M.vert e := (ρ.head_eq_vert_iff d e).2 he.symm
    have h3 : M.head d' = M.vert e := (ρ.head_eq_vert_iff d' e).2 (h.symm.trans he.symm)
    rw [h2, h3]
  
  let R : V → V → Prop := fun u v => ∃ d ∈ A, d.fst = u ∧ d.snd = v
  let H : SimpleGraph V := SimpleGraph.fromRel R
  have hHG : H ≤ G := by
    intro u v huv
    rcases huv with ⟨-, ⟨d, -, rfl, rfl⟩ | ⟨d, -, rfl, rfl⟩⟩
    · exact d.adj
    · exact d.adj.symm
  have hnbr : ∀ u, (H.neighborSet u).ncard = 2 := by
    intro u
    obtain ⟨d, hd, hdu⟩ := hout u
    obtain ⟨e, he, heu⟩ := hin u
    have hne : d.snd ≠ e.fst := by
      intro h
      have : e = d.symm := by
        ext
        · simp [h]
        · simp [heu, hdu]
      apply hA.α_not_mem d hd
      have : M.α d = e := by rw [this]; rfl
      rw [this]; exact he
    have hset : H.neighborSet u = {d.snd, e.fst} := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, H, SimpleGraph.fromRel_adj, R, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, ⟨d', hd', hfst, hsnd⟩ | ⟨d', hd', hfst, hsnd⟩⟩
        · left; rw [← hsnd, out_uniq d' hd' d hd (hfst.trans hdu.symm)]
        · right; rw [← hfst, in_uniq d' hd' e he (hsnd.trans heu.symm)]
      · rintro (rfl | rfl)
        · refine ⟨?_, Or.inl ⟨d, hd, hdu, rfl⟩⟩
          rw [← hdu]; exact d.adj.ne
        · refine ⟨?_, Or.inr ⟨e, he, rfl, heu⟩⟩
          rw [← heu]; exact e.adj.ne.symm
    rw [hset, Set.ncard_pair hne]
  
  have hstep : ∀ d ∈ A, H.Reachable d.fst (M.famNext A d).fst ∧ M.famNext A d ∈ A := by
    intro d hd
    have hex : ∃ e ∈ A, M.vert e = M.head d := by
      obtain ⟨e, he, h⟩ := (hA.exists_head_iff (M.head d)).1 ⟨d, hd, rfl⟩
      exact ⟨e, he, h⟩
    have hspec : M.famNext A d ∈ A ∧ M.vert (M.famNext A d) = M.head d := by
      unfold CMap.famNext
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    refine ⟨?_, hspec.1⟩
    have hfst : (M.famNext A d).fst = d.snd := ((ρ.head_eq_vert_iff d _).1 hspec.2.symm).symm
    rw [hfst]
    exact SimpleGraph.Adj.reachable ⟨d.adj.ne, Or.inl ⟨d, hd, rfl, rfl⟩⟩
  have hiter : ∀ d ∈ A, ∀ k : ℕ, H.Reachable d.fst ((M.famNext A)^[k] d).fst ∧
      (M.famNext A)^[k] d ∈ A := by
    intro d hd k
    induction k with
    | zero => exact ⟨SimpleGraph.Reachable.refl _, hd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1', h2'⟩ := hstep _ ih.2
      exact ⟨ih.1.trans h1', h2'⟩
  have hconn : H.Connected := by
    have : Nonempty V := hconnG.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨du, hdu, rfl⟩ := hout u
    obtain ⟨dv, hdv, rfl⟩ := hout v
    have hcu : M.famCycle A du ∈ M.famCycles A := Finset.mem_image_of_mem _ hdu
    have hcv : M.famCycle A dv ∈ M.famCycles A := Finset.mem_image_of_mem _ hdv
    have heq : M.famCycle A dv = M.famCycle A du :=
      Finset.card_le_one.1 h1.le _ hcv _ hcu
    have hmem : dv ∈ M.famCycle A du := by
      rw [← heq]; unfold CMap.famCycle; simp only [Finset.mem_filter]
      exact ⟨hdv, 0, rfl⟩
    unfold CMap.famCycle at hmem
    simp only [Finset.mem_filter] at hmem
    obtain ⟨-, k, hk⟩ := hmem
    have := (hiter du hdu k).1
    rw [hk] at this
    exact this
  exact isHamiltonian_of_twoRegular G H hHG hnbr hconn


end GNW
end Source_TorusSpanCyc
