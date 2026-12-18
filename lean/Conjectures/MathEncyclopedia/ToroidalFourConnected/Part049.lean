import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part037
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part041
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part042
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part046
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part047
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFamily
open Equiv Function

namespace GNW

 
lemma lattice_det_eq (x y : ℤ × ℤ) : Lattice.det x y = det x y := rfl

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

variable {M : CMap D}

theorem IsFamily.mem_famCycles {A C : Finset D} (hA : M.IsFamily A) (hC : C ∈ M.famCycles A) :
    M.IsCyc C ∧ C ⊆ A :=
  hA.mem_famCycles_aux hC

theorem IsFamily.famCycles_disjoint {A C C' : Finset D} (hA : M.IsFamily A)
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') : Disjoint C C' :=
  hA.famCycles_disjoint_aux hC hC' hne

 
theorem IsFamily.famCycles_vertex_disjoint {A C C' : Finset D} (hA : M.IsFamily A)
    (hC : C ∈ M.famCycles A) (hC' : C' ∈ M.famCycles A) (hne : C ≠ C') :
    ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d' :=
  hA.famCycles_vertex_disjoint_aux hC hC' hne

theorem IsFamily.sup_famCycles {A : Finset D} (hA : M.IsFamily A) :
    (M.famCycles A).sup id = A :=
  hA.sup_famCycles_aux

 
theorem IsFamily.sup_subset {A : Finset D} (hA : M.IsFamily A) (s : Finset (Finset D))
    (hs : s ⊆ M.famCycles A) : M.IsFamily (s.sup id) :=
  hA.sup_subset_aux s hs

 
theorem IsFamily.reverse {A : Finset D} (hA : M.IsFamily A) : M.IsFamily (A.image M.α) :=
  hA.famImageα_aux

theorem IsFamily.balanced {A : Finset D} (hA : M.IsFamily A) : M.Balanced A :=
  hA.famBalanced_aux

namespace TorusCoords

variable {τ : M.TorusCoords}

theorem cls_eq_sum_famCycles {A : Finset D} (hA : M.IsFamily A) :
    τ.cls A = ∑ C ∈ M.famCycles A, τ.cls C :=
  cls_eq_sum_famCycles_aux hA

theorem cls_reverse {A : Finset D} (hA : M.IsFamily A) : τ.cls (A.image M.α) = - τ.cls A :=
  cls_famImageα_aux A

 
theorem cls_cyc_primitive (hτ : τ.IsGood) {C : Finset D} (hC : M.IsCyc C) :
    τ.cls C = 0 ∨ Lattice.Primitive (τ.cls C) :=
  cls_cyc_primitive_aux hτ hC

 
theorem det_cls_eq_zero_of_disjoint (hτ : τ.IsGood) {C C' : Finset D} (hC : M.IsFamily C)
    (hC' : M.IsFamily C') (hdisj : ∀ d ∈ C, ∀ d' ∈ C', M.vert d ≠ M.vert d') :
    det (τ.cls C) (τ.cls C') = 0 :=
  det_cls_eq_zero_of_disjoint_aux hτ hC hC' hdisj

 
theorem det_cls_curveCls_le (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) {n : ℕ}
    (S : M.VFCurve n) : det (τ.cls A) (τ.curveCls S) ≤ n + 1 :=
  det_cls_curveCls_le_aux hτ hA S

theorem mem_famW {X : ℤ × ℤ} : X ∈ famW τ ↔ ∃ A, IsParFamily τ A ∧ τ.cls A = X :=
  mem_famW_aux

theorem zero_mem_famW : (0 : ℤ × ℤ) ∈ famW τ := by
  rw [mem_famW]
  refine ⟨∅, ⟨⟨fun v => by simp, fun v => by simp, fun d hd => by simp at hd⟩, ?_⟩, ?_⟩
  · intro C hC
    simp [famCycles] at hC
  · simp [cls]

theorem famW_negClosed : Lattice.NegClosed (famW τ) := by
  intro X hX
  obtain ⟨A, ⟨hA, hpar⟩, rfl⟩ := mem_famW.1 hX
  refine mem_famW.2 ⟨A.image M.α, ⟨hA.reverse, ?_⟩, cls_reverse hA⟩
  intro C hC C' hC'
  rw [hA.famCycles_reverse, Finset.mem_image] at hC hC'
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨C₀', hC₀', rfl⟩ := hC'
  rw [cls_famImageα_aux, cls_famImageα_aux, hpar C₀ hC₀ C₀' hC₀']

theorem famW_spans (hτ : τ.IsGood) (hM : M.IsTorus) : Lattice.Spans (famW τ) :=
  famW_spans_aux hτ

 
theorem famW_realize (hτ : τ.IsGood) {X a : ℤ × ℤ} {k : ℤ} (hX : X ∈ famW τ) (hk : 0 < k)
    (ha : Lattice.Primitive a) (hXa : X = k • a) :
    ∃ A, IsParFamily τ A ∧ τ.cls A = X ∧ ((M.famCycles A).card : ℤ) = k ∧
      ∀ C ∈ M.famCycles A, τ.cls C = a := by
  obtain ⟨A, ⟨hA, hsame⟩, rfl⟩ := mem_famW.1 hX
  have ha0 : a ≠ 0 := ha.ne_zero
  have hX0 : τ.cls A ≠ 0 := by
    intro h0
    rw [h0] at hXa
    exact hk.ne' (Lattice.eq_zero_of_smul_eq_zero ha0 hXa.symm)
  have hne : (M.famCycles A).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hX0 (by rw [cls_eq_sum_famCycles hA, h, Finset.sum_empty])
  obtain ⟨C₀, hC₀⟩ := hne
  set c := τ.cls C₀ with hcdef
  have hsum : τ.cls A = ((M.famCycles A).card : ℤ) • c := by
    rw [cls_eq_sum_famCycles hA, Finset.sum_congr rfl (fun C hC => hsame C hC C₀ hC₀),
      Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hX0
    rw [hsum, h0, smul_zero]
  have hcp : Lattice.Primitive c :=
    (cls_cyc_primitive hτ (hA.mem_famCycles hC₀).1).resolve_left hc0
  have hg1 := Lattice.gcd_smul_primitive (Nat.cast_nonneg (M.famCycles A).card) hcp
  have hg2 := Lattice.gcd_smul_primitive hk.le ha
  rw [← hsum, hXa, hg2] at hg1
  have hkk : k • c = k • a := by rw [← hXa, hsum, hg1]
  have hca : c = a := by
    have h1 := congrArg Prod.fst hkk
    have h2 := congrArg Prod.snd hkk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    exact Prod.ext (mul_left_cancel₀ hk.ne' h1) (mul_left_cancel₀ hk.ne' h2)
  exact ⟨A, ⟨hA, hsame⟩, rfl, hg1.symm, fun C hC => (hsame C hC C₀ hC₀).trans hca⟩

private lemma det_sum_left' {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) (Y : ℤ × ℤ) :
    det (∑ i ∈ s, f i) Y = ∑ i ∈ s, det (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, det_add_left, ih]

 
private lemma exists_cycle_dir (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) :
    ∃ p : ℤ × ℤ, ∀ C ∈ M.famCycles A, τ.cls C = 0 ∨ τ.cls C = p ∨ τ.cls C = -p := by
  by_cases h : ∃ C₀ ∈ M.famCycles A, τ.cls C₀ ≠ 0
  · obtain ⟨C₀, hC₀, hne⟩ := h
    have hp : Lattice.Primitive (τ.cls C₀) :=
      (cls_cyc_primitive hτ (hA.mem_famCycles hC₀).1).resolve_left hne
    refine ⟨τ.cls C₀, fun C hC => ?_⟩
    by_cases hCC : C = C₀
    · subst hCC
      exact Or.inr (Or.inl rfl)
    rcases cls_cyc_primitive hτ (hA.mem_famCycles hC).1 with h0 | hCp
    · exact Or.inl h0
    have hdet : Lattice.det (τ.cls C) (τ.cls C₀) = 0 :=
      det_cls_eq_zero_of_disjoint hτ (hA.mem_famCycles hC).1.isFamily
        (hA.mem_famCycles hC₀).1.isFamily (hA.famCycles_vertex_disjoint hC hC₀ hCC)
    obtain ⟨t, ht⟩ := Lattice.eq_smul_of_det_eq_zero hp hdet
    have ht1 : Int.natAbs t = 1 := by
      have h1 := hCp
      rw [ht] at h1
      have hp' : Int.gcd (τ.cls C₀).1 (τ.cls C₀).2 = 1 := hp
      unfold Lattice.Primitive at h1
      simpa only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hp', mul_one]
        using h1
    rcases Int.natAbs_eq_iff.1 ht1 with h1 | h1
    · right; left
      rw [ht, h1]
      simp
    · right; right
      rw [ht, h1]
      simp
  · push Not at h
    exact ⟨0, fun C hC => Or.inl (h C hC)⟩

 
private lemma exists_posPart (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (Y : ℤ × ℤ) :
    ∃ B, IsParFamily τ B ∧ det (τ.cls A) Y ≤ det (τ.cls B) Y ∧
      (det (τ.cls A) Y = det (τ.cls B) Y → 0 < det (τ.cls A) Y → τ.cls A = τ.cls B) := by
  obtain ⟨p, hp⟩ := exists_cycle_dir hτ hA
  have hs : (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y) ⊆ M.famCycles A :=
    Finset.filter_subset _ _
  have key : ∀ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y),
      (τ.cls C = p ∧ 0 < det p Y) ∨ (τ.cls C = -p ∧ det p Y < 0) := by
    intro C hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
    rcases hp C hC1 with h0 | h0 | h0
    · rw [h0, det_zero_left] at hC2
      exact absurd hC2 (lt_irrefl 0)
    · left
      rw [h0] at hC2
      exact ⟨h0, hC2⟩
    · right
      rw [h0, det_neg_left] at hC2
      exact ⟨h0, by linarith⟩
  have hsplit : det (τ.cls A) Y =
      ∑ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y), det (τ.cls C) Y +
      ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y := by
    rw [cls_eq_sum_famCycles hA, det_sum_left', Finset.sum_filter_add_sum_filter_not]
  have hB : det (τ.cls (((M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y)).sup id)) Y =
      ∑ C ∈ (M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y), det (τ.cls C) Y := by
    rw [cls_sup_famCycles hA hs, det_sum_left']
  have hneg : ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y ≤ 0 :=
    Finset.sum_nonpos (fun C hC => not_lt.1 (Finset.mem_filter.1 hC).2)
  refine ⟨((M.famCycles A).filter (fun C => 0 < det (τ.cls C) Y)).sup id,
    ⟨hA.sup_subset _ hs, ?_⟩, ?_, ?_⟩
  · rw [hA.famCycles_sup hs]
    intro C hC C' hC'
    rcases key C hC with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key C' hC' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1, h1']
    · linarith
    · linarith
    · rw [h1, h1']
  · rw [hsplit, hB]
    linarith
  · intro heq hpos
    rw [hB] at heq
    have hz : ∑ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), det (τ.cls C) Y = 0 := by
      linarith
    have hz' := (Finset.sum_eq_zero_iff_of_nonpos
      (fun C hC => not_lt.1 (Finset.mem_filter.1 hC).2)).1 hz
    
    have hpY : det p Y ≠ 0 := by
      intro hpY
      have : det (τ.cls A) Y = 0 := by
        rw [cls_eq_sum_famCycles hA, det_sum_left']
        refine Finset.sum_eq_zero fun C hC => ?_
        rcases hp C hC with h0 | h0 | h0
        · rw [h0, det_zero_left]
        · rw [h0, hpY]
        · rw [h0, det_neg_left, hpY, neg_zero]
      linarith
    have hzero : ∀ C ∈ (M.famCycles A).filter (fun C => ¬ 0 < det (τ.cls C) Y), τ.cls C = 0 := by
      intro C hC
      have hd := hz' C hC
      rcases hp C (Finset.mem_filter.1 hC).1 with h0 | h0 | h0
      · exact h0
      · rw [h0] at hd
        exact absurd hd hpY
      · rw [h0, det_neg_left, neg_eq_zero] at hd
        exact absurd hd hpY
    rw [cls_sup_famCycles hA hs, cls_eq_sum_famCycles hA,
      ← Finset.sum_filter_add_sum_filter_not (M.famCycles A) (fun C => 0 < det (τ.cls C) Y),
      Finset.sum_eq_zero hzero, add_zero]

 
theorem det_cls_le_sMax (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A) (Y : ℤ × ℤ) :
    det (τ.cls A) Y ≤ Lattice.sMax (famW τ) Y := by
  obtain ⟨B, hB, hle, -⟩ := exists_posPart hτ hA Y
  exact le_trans hle (Lattice.le_sMax (mem_famW.2 ⟨B, hB, rfl⟩) Y)

 
theorem cls_mem_famW_of_eq_sMax (hτ : τ.IsGood) {A : Finset D} (hA : M.IsFamily A)
    {Y : ℤ × ℤ} (hpos : 0 < Lattice.sMax (famW τ) Y)
    (h : det (τ.cls A) Y = Lattice.sMax (famW τ) Y) : τ.cls A ∈ famW τ := by
  obtain ⟨B, hB, hle, heq⟩ := exists_posPart hτ hA Y
  have hBW : τ.cls B ∈ famW τ := mem_famW.2 ⟨B, hB, rfl⟩
  have h2 : det (τ.cls B) Y ≤ Lattice.sMax (famW τ) Y := Lattice.le_sMax hBW Y
  rw [heq (by linarith) (by linarith)]
  exact hBW

end TorusCoords

end CMap

end GNW
end Source_TorusFamily

section Source_TorusStripReach
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)

 
noncomputable def sBase : D × ℤ × ℤ := τ.cover.α (S.outC (sIdx n 0), τ.sPos S 0)

lemma sface_sBase : τ.sface S (τ.sBase S) = τ.lGap S 0 := rfl

 
def InStripD (p : D × ℤ × ℤ) : Prop := τ.CylReach S (τ.sBase S) p

variable {τ S}

lemma cylReach_symm {p q : D × ℤ × ℤ} (h : τ.CylReach S p q) : τ.CylReach S q p :=
  sr_cylReach_symm h

lemma cylReach_of_sameSV {p q : D × ℤ × ℤ} (h : SameSV S p q) : τ.CylReach S p q :=
  sr_cylReach_of_sameSV h

lemma InStripD.cylReach {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (h : τ.CylReach S p q) :
    τ.InStripD S q :=
  Relation.ReflTransGen.trans hp h

lemma InStripD.α {p : D × ℤ × ℤ} (hp : τ.InStripD S p) : τ.InStripD S (τ.cover.α p) :=
  Relation.ReflTransGen.tail hp (Or.inr rfl)

lemma InStripD.inStrip (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) :
    τ.InStrip S (τ.sface S p) :=
  sr_reachable_of_cylReach hp

theorem inStrip_iff (hS : S.IsSimple) (X : τ.SFace S) :
    τ.InStrip S X ↔ ∃ p, τ.InStripD S p ∧ τ.sface S p = X := by
  constructor
  · intro hX
    have hX' : Relation.ReflTransGen (τ.stripGraph S).Adj (τ.lGap S 0) X :=
      (SimpleGraph.reachable_iff_reflTransGen _ _).1 hX
    clear hX
    induction hX' with
    | refl => exact ⟨τ.sBase S, Relation.ReflTransGen.refl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨p, hp, rfl⟩ := ih
      obtain ⟨-, p', q', hpq', hX', hY'⟩ := hadj
      have hp' : τ.InStripD S p' := by
        rcases hX' with h | h
        · exact hp.cylReach (sr_cylReach_of_sface_eq hS h)
        · have h1 := (hp.cylReach (sr_cylReach_of_sface_eq hS h)).α
          rwa [τ.cover.α_α] at h1
      have hq' := hp'.cylReach (cylReach_of_sameSV hpq')
      rcases hY' with h | h
      · exact ⟨q', hq', h.symm⟩
      · exact ⟨τ.cover.α q', hq'.α, h.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp.inStrip hS

 
theorem InStripD.shift (hS : S.IsSimple) {p : D × ℤ × ℤ} (hp : τ.InStripD S p) (k : ℤ) :
    τ.InStripD S (p.1, p.2 + k • τ.curveCls S) := by
  have h1 : τ.CylReach S (τ.sBase S) ((τ.sBase S).1, (τ.sBase S).2 + k • τ.curveCls S) :=
    sr_cylReach_zsmul_of (sr_cylReach_base_shift hS (τ.sPos_succ S) (τ.sPos_add S 0)) k
  exact Relation.ReflTransGen.trans h1 (sr_cylReach_shift _ hp)

 
theorem InStripD.eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {p q : D × ℤ × ℤ} (hp : τ.InStripD S p) (hq : τ.InStripD S q) (hpq : p.1 = q.1) :
    ∃ k : ℤ, q.2 = p.2 + k • τ.curveCls S := by
  have hr : τ.CylReach S p q := Relation.ReflTransGen.trans (cylReach_symm hp) hq
  have h0 : det (q.2 - p.2) (τ.curveCls S) = 0 := by
    exact cylReach_same_dart hτ hZ hS h₁ h₂ hdet hr hpq
  refine ⟨det a (q.2 - p.2), ?_⟩
  rw [← sr_eq_smul_of_det ha h0]
  abel

 
theorem inStrip_sface_eq_shift (hτ : τ.IsGood) (hZ : τ.ZeroClassBd) (hS : S.IsSimple)
    {C₁ C₂ : Finset D} (h₁ : M.Balanced C₁) (h₂ : M.Balanced C₂)
    (hdet : det (τ.cls C₁) (τ.cls C₂) ≠ 0) {a : ℤ × ℤ} (ha : det a (τ.curveCls S) = 1)
    {X Y : τ.SFace S} (hX : τ.InStrip S X) (hY : τ.InStrip S Y) (hXY : X.2 = Y.2)
    (hin : X.2 ≠ S.cut.cornerFace (S.inC 0)) (hout : X.2 ≠ S.cut.cornerFace (S.outC 0)) :
    ∃ k : ℤ, Y = τ.sshift S (k • τ.curveCls S) X := by
  obtain ⟨p, hp, rfl⟩ := (inStrip_iff hS X).1 hX
  obtain ⟨q, hq, rfl⟩ := (inStrip_iff hS Y).1 hY
  have hXY' : S.cut.face p.1 = S.cut.face q.1 := hXY
  have hnv : ∀ i, M.face p.1 ≠ S.face i := by
    intro i hi
    rcases VFCurve.cut_face_of_mem hS hi with h | h
    · exact hin h
    · exact hout h
  have hMf : M.face p.1 = M.face q.1 := (VFCurve.cut_face_eq_iff_of_not_mem hnv q.1).1 hXY'
  obtain ⟨m, hm⟩ := ((M.face_eq_iff _ _).1 hMf).exists_nat_pow_eq
  have hr : τ.CylReach S p ((τ.cover.φ ^ m) p) := sr_cylReach_cover_φ_pow fun j _ =>
    sr_cut_φ_of_not_mem fun i hi => hnv i (by
      rw [← hi]; exact (M.face_eq_iff _ _).2 (sameCycle_pow_apply _ _ j))
  have hr1 : ((τ.cover.φ ^ m) p).1 = q.1 := by rw [sr_cover_φ_pow_fst, hm]
  obtain ⟨k, hk⟩ := InStripD.eq_shift hτ hZ hS h₁ h₂ hdet ha (hp.cylReach hr) hq hr1
  refine ⟨k, ?_⟩
  have hq_eq : q = shift (k • τ.curveCls S) ((τ.cover.φ ^ m) p) := Prod.ext hr1.symm hk
  show (τ.cover.face q, S.cut.face q.1) =
    (τ.shiftFace (k • τ.curveCls S) (τ.cover.face p), S.cut.face p.1)
  rw [← hXY', hq_eq, ← shiftFace_face, sr_cover_face_pow]

end GNW.CMap.TorusCoords
end Source_TorusStripReach

section Source_TorusFiveDiscPDisc
open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

instance nT_neZero : NeZero Sh.nT := ⟨by have := Sh.hh; unfold nT; omega⟩

 
noncomputable def ringHyp (Q : PGraph Rg.X) (hQ : ∀ u w, Q.adj u w ↔ Sh.E u w) :
    RingHyp Q (fun j : Fin Sh.nT => Sh.term j) where
  N := Sh.ringL.length
  hN := by have := Sh.ringL_length; omega
  r := Sh.rr
  r_per := Sh.rr_per
  r_inj := fun i j hi hj h => by
    rw [Sh.rr_eq_iff, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h; exact h
  r_adj := fun i => (hQ _ _).2 (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  π := fun j => Sh.πr j
  π_mono := fun a b hab => Sh.πr_mono hab b.isLt
  π_lt := fun j => Sh.πr_lt j.isLt
  len := fun j => Sh.len j
  len_pos := fun j => Sh.len_pos j
  sp := fun j o => Sh.sp j o
  sp_zero := fun j => Sh.sp_zero j
  sp_len := fun j => by rw [Sh.sp_len, Sh.rr_πr j.isLt]
  sp_adj := fun j i hi => (hQ _ _).2 (Or.inr (Or.inl ⟨j, j.isLt, i, hi, Or.inl ⟨rfl, rfl⟩⟩))
  sp_int := fun j i h0 hi => by
    refine ⟨fun h => ?_, fun u hu => ?_⟩
    · have := (Sh.sp_inj j.isLt j.isLt (by omega) (by omega) h).2; omega
    · rcases (hQ _ _).1 hu with ⟨h1, -, -⟩ | ⟨j', hj', o', ho', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', h⟩
      · have := (Sh.sp_mem_R_iff j.isLt).1 h1; omega
      · obtain ⟨rfl, rfl⟩ := Sh.sp_inj j.isLt hj' hi.le ho'.le h1
        exact Or.inr h2
      · obtain ⟨rfl, rfl⟩ := Sh.sp_inj j.isLt hj' hi.le ho' h2
        exact Or.inl (by rw [h1]; rfl)
      · exfalso
        have hm : Sh.sp j i ∈ Sh.ringL := by
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact Sh.rr_mem _
        have := (Sh.sp_mem_ringL_iff j.isLt hi.le).1 hm; omega
  sp_off := fun j i hi k h => by
    have hm : Sh.sp j i ∈ Sh.ringL := by rw [show Sh.sp j i = Sh.rr k from h]; exact Sh.rr_mem _
    have := (Sh.sp_mem_ringL_iff j.isLt hi.le).1 hm; omega
  r_nb := fun i u hu => by
    have hpos := Sh.ringL_pos
    rcases (hQ _ _).1 hu with ⟨h1, -, -⟩ | ⟨j, hj, o, ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i', h⟩
    · exact (Sh.ringL_disj_R (Sh.rr_mem i) h1).elim
    · exfalso
      have hm : Sh.sp j o ∈ Sh.ringL := by rw [← h1]; exact Sh.rr_mem _
      have := (Sh.sp_mem_ringL_iff hj ho.le).1 hm; omega
    · have hm : Sh.sp j (o + 1) ∈ Sh.ringL := by rw [← h2]; exact Sh.rr_mem _
      have ho1 := (Sh.sp_mem_ringL_iff hj ho).1 hm
      refine Or.inr (Or.inr ⟨⟨j, hj⟩, ?_, ?_⟩)
      · have : Sh.rr i = Sh.rr (Sh.πr j) := by
          rw [h2, show o + 1 = Sh.len j from ho1, Sh.sp_len, Sh.rr_πr hj]
        rw [Sh.rr_eq_iff, Nat.mod_eq_of_lt (Sh.πr_lt hj)] at this
        exact this
      · show u = Sh.sp j (Sh.len j - 1)
        rw [h1, show Sh.len j - 1 = o by omega]
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left
        rw [h2, Sh.rr_eq_iff]
        have := (Sh.rr_eq_iff).1 h1
        rw [Nat.add_mod, ← this, ← Nat.add_mod]
      · left
        rw [h1, Sh.rr_eq_iff]
        have := (Sh.rr_eq_iff).1 h2
        have h3 : Nat.ModEq Sh.ringL.length (i' + 1) (i + Sh.ringL.length - 1 + 1) := by
          unfold Nat.ModEq
          rw [← this, show i + Sh.ringL.length - 1 + 1 = i + Sh.ringL.length by omega,
            Nat.add_mod_right]
        exact Nat.ModEq.add_right_cancel' 1 h3
  conn := fun j => by
    have hj0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
    have hmono : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ Sh.R ∧ b ∈ Sh.R ∧ Fr.adj a b) a b →
        Q.ReachIn {v | ∀ k, v ≠ Sh.rr k} a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        refine ih.tail ⟨(hQ _ _).2 (Or.inl hbc), fun k e => ?_, fun k e => ?_⟩
        · exact Sh.ringL_disj_R (e ▸ Sh.rr_mem k) hbc.1
        · exact Sh.ringL_disj_R (e ▸ Sh.rr_mem k) hbc.2.1
    exact hmono _ _ (Sh.conn _ (Sh.term_mem_R hj0) _ (Sh.term_mem_R j.isLt))

omit Sh in
lemma infinite_X : Infinite Rg.X := by
  obtain ⟨g, -⟩ := Rg.cycΓ
  refine Infinite.of_injective (fun n : ℕ => (Rg.next ^ (n : ℤ)) g) fun a b h => ?_
  have := RowGraph.zpow_inj h
  exact_mod_cast this

 
theorem exists_pdisc : ∃ D : PDisc Rg.X Sh.nT, D.Γ.verts = insert D.ω Sh.R ∧ D.ω ∉ Sh.R ∧
    (∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w)) ∧
    ∀ j : Fin Sh.nT, D.t j = Sh.term j := by
  obtain ⟨Q, hQv, hQ⟩ := Sh.exists_Q
  obtain ⟨Q', hv', ha', hface⟩ := (Sh.ringHyp Q hQ).exists_face
  have hQ' : ∀ u w, Q'.adj u w ↔ Sh.E u w := by intro u w; rw [ha']; exact hQ u w
  haveI : Infinite Rg.X := infinite_X
  obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset Sh.S
  have hωR : ω ∉ Sh.R := fun h => hω (Sh.R_sub_S h)
  set Z : Finset Rg.X := Sh.S \ Sh.R with hZ
  have hspZ : ∀ j, j < Sh.nT → ∀ o, 1 ≤ o → o ≤ Sh.len j → Sh.sp j o ∈ Z := by
    intro j hj o h1 h2
    rw [hZ, Finset.mem_sdiff]
    refine ⟨Sh.sp_mem_S hj h2, fun h => ?_⟩
    have := (Sh.sp_mem_R_iff hj).1 h; omega
  have hrZ : ∀ i, Sh.rr i ∈ Z := by
    intro i
    rw [hZ, Finset.mem_sdiff]
    exact ⟨Sh.rr_mem_S i, fun h => Sh.ringL_disj_R (Sh.rr_mem i) h⟩
  
  have hsp_reach : ∀ j, j < Sh.nT → ∀ o, 1 ≤ o → o ≤ Sh.len j →
      Q'.ReachIn ↑Z (Sh.sp j 1) (Sh.sp j o) := by
    intro j hj o h1 h2
    induction o with
    | zero => omega
    | succ o ih =>
      rcases Nat.eq_zero_or_pos o with rfl | ho
      · exact Relation.ReflTransGen.refl
      · refine (ih ho (by omega)).tail ⟨(hQ' _ _).2 (Or.inr (Or.inl ⟨j, hj, o, by omega,
          Or.inl ⟨rfl, rfl⟩⟩)), hspZ j hj o ho (by omega), hspZ j hj (o + 1) (by omega) h2⟩
  have hring_reach : ∀ a d, Q'.ReachIn ↑Z (Sh.rr a) (Sh.rr (a + d)) := by
    intro a d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      exact ih.tail ⟨(hQ' _ _).2 (Or.inr (Or.inr ⟨a + d, Or.inl ⟨rfl, rfl⟩⟩)), hrZ _, hrZ _⟩
  have H : OmegaHyp Q' Sh.R Z (fun j => Sh.term j) (fun j => Sh.sp j 1) ω :=
    { verts := by
        rw [hv', hQv, hZ]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hx; by_cases h : x ∈ Sh.R
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        · rintro (h | ⟨h, -⟩)
          · exact Sh.R_sub_S h
          · exact h
      disj := by rw [hZ]; exact Finset.disjoint_sdiff
      ωR := hωR
      t_inj := fun a b h => Fin.ext (Sh.term_inj a.isLt b.isLt h)
      tR := fun j => Sh.term_mem_R j.isLt
      oZ := fun j => hspZ j j.isLt 1 le_rfl (Sh.len_pos j)
      t_o := fun j => (hQ' _ _).2 (Or.inr (Or.inl ⟨j, j.isLt, 0, Sh.len_pos j,
        Or.inl ⟨(Sh.sp_zero j).symm, rfl⟩⟩))
      RZ := fun v hv u hu huv => by
        have huR : u ∉ Sh.R := (Finset.mem_sdiff.1 hu).2
        rcases (hQ' _ _).1 huv with ⟨-, h2, -⟩ | ⟨j, hj, o, ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨i, h⟩
        · exact absurd h2 huR
        · have h0 : o = 0 := (Sh.sp_mem_R_iff hj).1 (h1 ▸ hv)
          subst h0
          exact ⟨⟨j, hj⟩, by rw [h1, Sh.sp_zero], h2.symm⟩
        · have := (Sh.sp_mem_R_iff hj).1 (h2 ▸ hv); omega
        · exfalso
          rcases h with ⟨h1, -⟩ | ⟨-, h1⟩ <;>
            exact Sh.ringL_disj_R (h1 ▸ Sh.rr_mem _) hv
      face := fun j => hface j
      reach := fun j => by
        set j' := finRotate Sh.nT j with hj'
        have h1 := hsp_reach j j.isLt (Sh.len j) (Sh.len_pos j) le_rfl
        have h3 := Q'.reachIn_symm (hsp_reach j' j'.isLt (Sh.len j') (Sh.len_pos j') le_rfl)
        have hj1 : Sh.sp j (Sh.len j) = Sh.rr (Sh.πr j) := by rw [Sh.sp_len, Sh.rr_πr j.isLt]
        have hj2 : Sh.sp j' (Sh.len j') = Sh.rr (Sh.πr j') := by rw [Sh.sp_len, Sh.rr_πr j'.isLt]
        rw [hj1] at h1
        rw [hj2] at h3
        refine Q'.reachIn_trans h1 (Q'.reachIn_trans ?_ h3)
        have hv := Pairing.val_finRotate j
        rw [← hj'] at hv
        by_cases hlt : (j : ℕ) + 1 < Sh.nT
        · rw [Nat.mod_eq_of_lt hlt] at hv
          have hmono := Sh.πr_mono (show (j : ℕ) < j' by omega) j'.isLt
          have := hring_reach (Sh.πr j) (Sh.πr j' - Sh.πr j)
          rwa [Nat.add_sub_cancel' hmono.le] at this
        · have hjv : (j : ℕ) + 1 = Sh.nT := by have := j.isLt; omega
          rw [hjv, Nat.mod_self] at hv
          have hlt' := Sh.πr_lt j.isLt
          have := hring_reach (Sh.πr j) (Sh.πr j' + Sh.ringL.length - Sh.πr j)
          rw [Nat.add_sub_cancel' (by omega), Sh.rr_per] at this
          exact this }
  refine ⟨H.toPDisc, by rw [H.toPDisc_verts, H.toPDisc_ω], by rw [H.toPDisc_ω]; exact hωR,
    fun u w hu hw => ?_, fun j => by rw [H.toPDisc_t]⟩
  rw [H.toPDisc_adj_R hu hw, hQ']
  exact Sh.E_R hu hw

end Shape

end GNW.Five
end Source_TorusFiveDiscPDisc
