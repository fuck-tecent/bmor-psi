import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part069
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusCylGlueDeltaCurve
open Equiv Function


namespace GNW.CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

namespace VFCurve

 

lemma segDisp_eq_of_cut_invariant (hS : S.IsSimple) {τ : M.TorusCoords} {Q : D → ℤ × ℤ}
    (hQ : ∀ x, Q (S.cut.σ x) = Q x) (hω : ∀ d, τ.ω d = Q (M.α d) - Q d) (i : Fin (n + 1)) :
    τ.segDisp S i = Q (S.inC (i + 1)) - Q (S.inC i) := by
  unfold TorusCoords.segDisp
  set L := S.segLen i with hL
  set d0 := M.σ (S.outC i) with hd0
  have hLspec : (M.φ ^ L) d0 = M.σ (S.inC (i + 1)) := S.pow_segLen i
  have hLmin : ∀ t, t < L → (M.φ ^ t) d0 ≠ M.σ (S.inC (i + 1)) :=
    fun t ht => Nat.find_min (S.exists_segLen i) ht
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exfalso
      have h' := hLspec
      rw [h, pow_zero, Perm.one_apply] at h'
      exact inC_ne_outC hS (i + 1) i (M.σ.injective h').symm
    · exact h
  have hface : ∀ t, M.face ((M.φ ^ t) d0) = S.face i := fun t =>
    (M.face_eq_iff _ _).2 (Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _))
  have hnc : ∀ t, t + 1 < L → ∀ j,
      M.α ((M.φ ^ t) d0) ≠ S.inC j ∧ M.α ((M.φ ^ t) d0) ≠ S.outC j := by
    intro t ht j
    have hstep : (M.φ ^ (t + 1)) d0 = M.σ (M.α ((M.φ ^ t) d0)) := by
      rw [pow_succ', Perm.mul_apply, φ_apply]
    have hf := hface (t + 1)
    rw [hstep] at hf
    constructor
    · intro hj
      rw [hj] at hstep hf
      have hj' : S.face (j - 1) = S.face i := by
        rw [← hf]
        show M.cornerFace (S.outC (j - 1)) = M.cornerFace (S.inC j)
        rw [S.same_face (j - 1), sub_add_cancel]
      have hji : j = i + 1 := by rw [← hS.2 hj', sub_add_cancel]
      rw [hji] at hstep
      exact hLmin (t + 1) ht hstep
    · intro hj
      rw [hj] at hstep hf
      have hji : j = i := hS.2 hf
      rw [hji] at hstep
      have hstep' : (M.φ ^ (t + 1)) d0 = d0 := hstep
      apply hLmin (L - (t + 1)) (by omega)
      rw [← hLspec]
      conv_rhs => rw [show L = (L - (t + 1)) + (t + 1) by omega, pow_add, Perm.mul_apply, hstep']
  have hend : M.α ((M.φ ^ (L - 1)) d0) = S.inC (i + 1) := by
    apply M.σ.injective
    have h' := hLspec
    rw [show L = (L - 1) + 1 by omega, pow_succ', Perm.mul_apply, φ_apply] at h'
    exact h'
  have hstepQ : ∀ t, t + 1 < L → Q ((M.φ ^ (t + 1)) d0) = Q (M.α ((M.φ ^ t) d0)) := by
    intro t ht
    rw [pow_succ', Perm.mul_apply, φ_apply, ← cut_σ_of_ne (S := S) (hnc t ht), hQ]
  have h0Q : Q d0 = Q (S.inC i) := by
    rw [hd0, ← cut_σ_inC hS i, hQ]
  let g : ℕ → ℤ × ℤ := fun t => if t = 0 then Q (S.inC i) else Q (M.α ((M.φ ^ (t - 1)) d0))
  have hg1 : ∀ t, g (t + 1) = Q (M.α ((M.φ ^ t) d0)) := fun t => by simp [g]
  have hg0 : ∀ t, t < L → g t = Q ((M.φ ^ t) d0) := by
    intro t ht
    rcases t with _ | t
    · simp [g, h0Q]
    · rw [hg1, hstepQ t ht]
  have hterm : ∀ t ∈ Finset.range L, τ.ω ((M.φ ^ t) d0) = g (t + 1) - g t := by
    intro t ht
    rw [hω, hg1, hg0 t (Finset.mem_range.1 ht)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub, show L = (L - 1) + 1 by omega, hg1, hend]
  simp [g]

end VFCurve

namespace CylArc

variable (CA : CylArc S)

 
lemma disc_potential_cut_σ {P : CA.disc.Vertex → ℤ × ℤ} (h0 : ∀ k, CA.delta P k = 0) (x : D) :
    P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) := by
  by_cases hx : ∃ k, x = CA.arc.inC k ∨ x = CA.arc.outC k
  · obtain ⟨k, rfl | rfl⟩ := hx
    · rw [← VFArc.cut_σ_outC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact (sub_eq_zero.1 h).symm
    · rw [← VFArc.cut_σ_inC CA.simple k, CMap.vert_σ]
      have h := h0 k
      unfold delta at h
      exact sub_eq_zero.1 h
  · push Not at hx
    rw [← VFArc.cut_σ_of_ne (A := CA.arc) hx, CMap.vert_σ]

 
theorem curveCls_eq_zero_of_delta (hS : S.IsSimple) {τ : M.TorusCoords}
    {P : CA.disc.Vertex → ℤ × ℤ} (hP : ∀ d, τ.ω d = P (CA.disc.head d) - P (CA.disc.vert d))
    (h0 : ∀ k, CA.delta P k = 0) : τ.curveCls S = 0 := by
  have hQ : ∀ x, P (CA.disc.vert (S.cut.σ x)) = P (CA.disc.vert x) :=
    CA.disc_potential_cut_σ h0
  have hω : ∀ d, τ.ω d = P (CA.disc.vert (M.α d)) - P (CA.disc.vert d) := fun d => hP d
  unfold TorusCoords.curveCls
  rw [Finset.sum_congr rfl (fun i _ =>
      VFCurve.segDisp_eq_of_cut_invariant (Q := fun x => P (CA.disc.vert x)) hS hQ hω i),
    Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)

end CylArc

end GNW.CMap
end Source_TorusCylGlueDeltaCurve

section Source_TorusCylGlueCross
open Equiv Function


namespace GNW

lemma det_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) y = ∑ i ∈ s, det (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]

 
lemma det_eq_zero_of_ne_zero {x y z : ℤ × ℤ} (hx : x ≠ 0) (hy : det x y = 0) (hz : det x z = 0) :
    det y z = 0 := by
  by_contra h
  apply hx
  have h1 : det y z * x.1 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.1 * hz - z.1 * hy
  have h2 : det y z * x.2 = 0 := by
    unfold det at hy hz ⊢
    linear_combination y.2 * hz - z.2 * hy
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left h) ((mul_eq_zero.1 h2).resolve_left h)

 
lemma eq_or_eq_neg_of_det_eq_zero {x y : ℤ × ℤ} (hx : Lattice.Primitive x)
    (hy : Lattice.Primitive y) (h : det x y = 0) : x = y ∨ x = -y := by
  obtain ⟨t, rfl⟩ := Lattice.eq_smul_of_det_eq_zero hy h
  have h1 : Int.gcd (t * y.1) (t * y.2) = 1 := hx
  have hy' : Int.gcd y.1 y.2 = 1 := hy
  rw [Int.gcd_mul_left, hy', mul_one] at h1
  rcases Int.natAbs_eq_iff.1 h1 with ht | ht
  · left
    rw [ht]
    simp
  · right
    rw [ht]
    simp

 
lemma eq_of_nsmul_eq_nsmul {x a : ℤ × ℤ} (hx : Lattice.Primitive x) (ha : Lattice.Primitive a)
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (h : r • x = k • a) : r = k ∧ x = a := by
  have hc1 : (r : ℤ) * x.1 = (k : ℤ) * a.1 := by
    have := congrArg Prod.fst h
    simpa [Prod.smul_fst, nsmul_eq_mul] using this
  have hc2 : (r : ℤ) * x.2 = (k : ℤ) * a.2 := by
    have := congrArg Prod.snd h
    simpa [Prod.smul_snd, nsmul_eq_mul] using this
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdet : det x a = 0 := by
    have e : (r : ℤ) * det x a = 0 := by
      unfold det
      linear_combination a.2 * hc1 - a.1 * hc2
    exact (mul_eq_zero.1 e).resolve_left hr'
  have ha0 := ha.ne_zero
  rcases eq_or_eq_neg_of_det_eq_zero hx ha hdet with hxa | hxa
  · subst hxa
    refine ⟨?_, rfl⟩
    by_contra hne
    have hrk : ((r : ℤ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.1 = 0 by linear_combination hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) - k) * x.2 = 0 by linear_combination hc2)).resolve_left hrk)
  · subst hxa
    exfalso
    simp only [Prod.fst_neg, Prod.snd_neg] at hc1 hc2
    have hrk : ((r : ℤ) + k) ≠ 0 := by positivity
    apply ha0
    exact Prod.ext
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.1 = 0 by linear_combination -hc1)).resolve_left hrk)
      ((mul_eq_zero.1 (show ((r : ℤ) + k) * a.2 = 0 by linear_combination -hc2)).resolve_left hrk)

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {n : ℕ} {S : M.VFCurve n}

 
theorem CylArc.det_cls_curveCls_of_locPos (CA : CylArc S) {τ : M.TorusCoords} (hτ : τ.IsGood)
    {C : Finset D} (hC : M.IsFamily C) (hCp : CA.LocPos C) :
    0 ≤ det (τ.cls C) (τ.curveCls S) ∧
      (det (τ.cls C) (τ.curveCls S) = 0 → ∀ d ∈ C, ∀ i, M.vert d ≠ S.vertex i) := by
  classical
  have hcr := hτ.1 n S C hC.balanced
  have hsec : ∀ i, ∑ d ∈ S.sector i, M.flow C d = (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    intro i
    have h0 : (S.sector i).filter (fun d => M.α d ∈ C) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hαd
      have hv : M.vert d = S.vertex i := VFCurve.mem_sector_vert hd
      have hs : CA.Split (M.α (M.α d)) := by
        rw [M.α_α']
        exact Or.inl ⟨i, hv⟩
      have hL := hCp.2 (M.α d) hαd hs
      rw [M.α_α'] at hL
      exact hL.1 i hv hd
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [h0]
    simp
  have hcross : S.crossing C = ∑ i, (((S.sector i).filter (· ∈ C)).card : ℤ) := by
    unfold VFCurve.crossing
    exact Finset.sum_congr rfl fun i _ => hsec i
  rw [← hcr, hcross]
  refine ⟨Finset.sum_nonneg (fun i _ => by positivity), fun h0 d hd i hdi => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i
    (Finset.mem_univ _)
  have hH := hCp.1 d hd (Or.inl ⟨i, hdi⟩)
  have hmem : d ∈ (S.sector i).filter (· ∈ C) := Finset.mem_filter.2 ⟨hH.1 i hdi, hd⟩
  have : 0 < ((S.sector i).filter (· ∈ C)).card := Finset.card_pos.2 ⟨d, hmem⟩
  omega

end CMap

end GNW
end Source_TorusCylGlueCross

section Source_TorusSixArcHole
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

namespace SixData

variable {E : SixData τ}

 

section Aux

variable {n : ℕ} {S : M.VFCurve n}

 

lemma sah_anchor (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) {i : Fin (n + 1)}
    {x y : D} (hxy : (x = M.α (S.outC i) ∧ y = M.α (S.inC (i + 1))) ∨
      (x = M.α (S.inC (i + 1)) ∧ y = M.α (S.outC i)))
    (hi : M.face p.1 = S.face i)
    (hex : ∃ m : ℕ, (M.φ ^ m) p.1 = x ∧ ∀ k < m, (M.φ ^ k) p.1 ≠ y) :
    ∃ p' : D × ℤ × ℤ, τ.InStripD S p' ∧ p'.1 = x ∧ τ.cover.face p' = τ.cover.face p := by
  obtain ⟨m, hm, hr⟩ := sr_reach_anchor (τ := τ) hS hxy hi hex
  exact ⟨(τ.cover.φ ^ m) p, hp.cylReach hr, (sr_cover_φ_pow_fst m p).trans hm,
    sr_cover_face_pow m p⟩

end Aux

namespace ArcCtx

variable (C : E.ArcCtx)
include C

 
lemma sah_shift {p q : D × ℤ × ℤ} (hp : τ.InStripD E.S p) (hq : τ.InStripD E.S q)
    (h : p.1 = q.1) :
    ∃ t : ℤ, τ.sface E.S q = τ.sshift E.S (t • τ.curveCls E.S) (τ.sface E.S p) := by
  obtain ⟨t, ht⟩ := InStripD.eq_shift C.hτ C.hZ E.hS E.hA.balanced E.hB.balanced E.det_cls_A_B
    E.ha hp hq h
  refine ⟨t, ?_⟩
  have e : q = shift (t • τ.curveCls E.S) p := Prod.ext h.symm ht
  rw [e]
  rfl

 
lemma sah_corner (i : Fin (E.n + 1)) (z : ℤ × ℤ) :
    C.hQ (τ.cover.cornerFace (E.S.outC i, z)) = C.hQ (τ.cover.cornerFace (E.S.inC i, z)) + 1 := by
  have hP := potential_pow' (π := M.σ) (G := fun c => C.hQ (τ.cover.cornerFace (c, z)))
    (h := M.flow C.Q) (fun c => C.hQh.rot (c, z)) (E.S.sectorLen i) (E.S.inC i)
  rw [E.S.pow_sectorLen i, ← E.S.sum_sector (M.flow C.Q) i, C.hQpos i] at hP
  exact hP

 
theorem lGap_of_hOut {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hOut) :
    ∃ k, X = τ.lGap E.S k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.outC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push Not at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).2 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inl ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_outC_iff E.hS hi).1 hc)
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, ← VFCurve.cut_cornerFace_outC E.hS i 0, E.S.cut.cornerFace_eq]
    rfl
  have hq : τ.InStripD E.S
      (τ.cover.α (E.S.outC (sIdx E.n ((i : ℕ) : ℤ)), τ.sPos E.S ((i : ℕ) : ℤ))) :=
    sr_cylReach_lgap E.hS (τ.sPos_succ E.S) _
  rw [sIdx_fin] at hq
  obtain ⟨t, ht⟩ := C.sah_shift hq hp' hp'1.symm
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [lGap_add_zsmul, ← hsf, ht]
  unfold lGap
  rw [sIdx_fin]

 
theorem rGap_of_hIn {X : τ.SFace E.S} (hX : τ.InStrip E.S X) (h : X.2 = E.S.hIn) :
    ∃ k, X = τ.rGap E.S E.a k := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff E.hS X).1 hX
  have hc : E.S.cut.face p.1 = E.S.cut.cornerFace (E.S.inC 0) := h
  obtain ⟨i, hi⟩ : ∃ i, M.face p.1 = E.S.face i := by
    by_contra hno
    push Not at hno
    exact (VFCurve.cut_face_ne_new_of_not_mem hno).1 hc
  obtain ⟨p', hp', hp'1, hp'f⟩ := sah_anchor E.hS hp (Or.inr ⟨rfl, rfl⟩) hi
    ((VFCurve.cut_face_eq_inC_iff E.hS hi).1 hc)
  have hcx : E.S.cut.face (M.α (E.S.inC (i + 1))) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC E.hS (i + 1) 0, E.S.cut.cornerFace_eq]
    rfl
  have hsf : τ.sface E.S p' = τ.sface E.S p := by
    refine Prod.ext hp'f ?_
    show E.S.cut.face p'.1 = E.S.cut.face p.1
    rw [hc, hp'1, hcx]
  
  have hq : τ.InStripD E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    have := srg_inStripD_rGap C.hτ E.hS E.hA E.tight_A E.hAa E.ha ((i : ℕ) : ℤ)
    rwa [sIdx_fin] at this
  have hqR : τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) =
      τ.rGap E.S E.a ((i : ℕ) : ℤ) := by
    unfold rGap
    rw [sIdx_fin]
  have hqi : M.face (M.σ (E.S.outC i)) = E.S.face i := rfl
  have hqc : E.S.cut.face (M.σ (E.S.outC i)) = E.S.cut.cornerFace (E.S.inC 0) := by
    rw [← VFCurve.cut_cornerFace_inC_eq_face E.hS i, VFCurve.cut_cornerFace_inC E.hS i 0]
  obtain ⟨q', hq', hq'1, hq'f⟩ := sah_anchor E.hS hq (Or.inr ⟨rfl, rfl⟩) hqi
    ((VFCurve.cut_face_eq_inC_iff E.hS hqi).1 hqc)
  have hqsf : τ.sface E.S q' = τ.sface E.S (M.σ (E.S.outC i), τ.sPos E.S ((i : ℕ) : ℤ) + E.a) := by
    refine Prod.ext hq'f ?_
    show E.S.cut.face q'.1 = E.S.cut.face (M.σ (E.S.outC i))
    rw [hqc, hq'1, hcx]
  obtain ⟨t, ht⟩ := C.sah_shift hq' hp' (hq'1.trans hp'1.symm)
  refine ⟨((i : ℕ) : ℤ) + t * (E.n + 1), ?_⟩
  rw [rGap_add_zsmul, ← hsf, ht, hqsf, hqR]

 
theorem lcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) :
    SameSV E.S r (E.S.outC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧
      τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) := by
  have hsv : SameSV E.S r (E.S.outC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_outC_iff E.hS i r.1).2 hi)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.outC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hout : E.S.cut.cornerFace (E.S.outC i) = E.S.hOut := VFCurve.cut_cornerFace_outC E.hS i 0
  obtain ⟨k, hk⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hout)
  obtain ⟨k', hk'⟩ := C.lGap_of_hOut (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hout)
  have e1 : (τ.scf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.outC i), r.2) = τ.cover.face (M.σ (E.S.inC i), r.2)
    rw [VFCurve.cut_σ_outC E.hS]
  have e2 : (τ.ccf E.S (E.S.outC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hk, hk', C.hQL k, C.hQL k'] at h1
  exact ⟨k, hk, by rw [hk', h1]⟩

 
theorem rcopy {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) :
    SameSV E.S r (E.S.inC i, r.2) ∧ ∃ k, τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
      τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k := by
  have hsv : SameSV E.S r (E.S.inC i, r.2) :=
    sameSV_of_cut_vert rfl ((VFCurve.cut_vert_eq_inC_iff E.hS i r.1).2 ⟨hv, hi⟩)
  refine ⟨hsv, ?_⟩
  have hu : τ.InStripD E.S (E.S.inC i, r.2) := hr.cylReach (cylReach_of_sameSV hsv)
  have hin : E.S.cut.cornerFace (E.S.inC i) = E.S.hIn := VFCurve.cut_cornerFace_inC E.hS i 0
  obtain ⟨ka, hka⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_scf _)) ((scf_snd _).trans hin)
  obtain ⟨kb, hkb⟩ := C.rGap_of_hIn (AtV.inStrip E.hS hu (atV_ccf _)) ((ccf_snd _).trans hin)
  have e1 : (τ.scf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.outC i, r.2) := by
    rw [scf_fst]
    show τ.cover.face (E.S.cut.σ (E.S.inC i), r.2) = τ.cover.face (M.σ (E.S.outC i), r.2)
    rw [VFCurve.cut_σ_inC E.hS]
  have e2 : (τ.ccf E.S (E.S.inC i, r.2)).1 = τ.cover.cornerFace (E.S.inC i, r.2) := ccf_fst _
  have h1 := C.sah_corner i r.2
  rw [← e1, ← e2, hka, hkb, C.hQR ka, C.hQR kb] at h1
  have hab : ka = kb + 1 := by linarith
  exact ⟨kb, by rw [hka, hab], hkb⟩

 
theorem lcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hi : r.1 ∈ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.outC i, r.2) = τ.lGap E.S k ∧ τ.ccf E.S (E.S.outC i, r.2) = τ.lGap E.S (k + 1) ∧
    ∀ X, τ.AtV E.S X r → (τ.fL E.S X = k ∨ τ.fL E.S X = k + 1) ∧ k + 1 ≤ τ.gR E.S E.a X ∧
      (C.hQ X.1 = k ∨ C.hQ X.1 = k + 1) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.lcopy hr hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.lGap E.S k) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.lGap E.S (k + 1)) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have f1 := C.f_atV (inStrip_lGap E.hS k) hA hX
  have f2 := C.f_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have g2 := C.g_atV (inStrip_lGap E.hS (k + 1)) hB hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.f_lGap k] at f1
  rw [C.f_lGap (k + 1)] at f2
  rw [C.hQL k] at q1
  rw [C.hQL (k + 1)] at q2
  have g0 := C.g_lGap (k + 1)
  rw [abs_le] at f1 f2 g2 q1 q2
  refine ⟨by omega, by omega, by omega⟩

 
theorem rcopy_vals {r : D × ℤ × ℤ} (hr : τ.InStripD E.S r) {i : Fin (E.n + 1)}
    (hv : M.vert r.1 = E.S.vertex i) (hi : r.1 ∉ E.S.sector i) : ∃ k,
    τ.scf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a (k + 1) ∧
    τ.ccf E.S (E.S.inC i, r.2) = τ.rGap E.S E.a k ∧
    ∀ X, τ.AtV E.S X r → (τ.gR E.S E.a X = k + 1 ∨ τ.gR E.S E.a X = k + 2) ∧
      k + 2 ≤ τ.fL E.S X ∧ (C.hQ X.1 = k + 1 ∨ C.hQ X.1 = k + 2) := by
  obtain ⟨hsv, k, hk, hk'⟩ := C.rcopy hr hv hi
  refine ⟨k, hk, hk', fun X hX => ?_⟩
  have hA : τ.AtV E.S (τ.rGap E.S E.a (k + 1)) r := by
    rw [← hk]; exact (atV_scf _).congr hsv.symm
  have hB : τ.AtV E.S (τ.rGap E.S E.a k) r := by
    rw [← hk']; exact (atV_ccf _).congr hsv.symm
  have g1 := C.g_atV (C.hR0 (k + 1)) hA hX
  have g2 := C.g_atV (C.hR0 k) hB hX
  have f1 := C.f_atV (C.hR0 (k + 1)) hA hX
  have q1 := C.q_atV hA hX
  have q2 := C.q_atV hB hX
  rw [C.g_rGap (k + 1)] at g1
  rw [C.g_rGap k] at g2
  rw [C.hQR (k + 1)] at q1
  rw [C.hQR k] at q2
  have f0 := C.f_rGap (k + 1)
  rw [abs_le] at g1 g2 f1 q1 q2
  refine ⟨by omega, by omega, by omega⟩

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcHole
