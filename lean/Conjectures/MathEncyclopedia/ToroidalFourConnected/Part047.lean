import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part003
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part042
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part043
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusStripHeight
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} (τ : M.TorusCoords) {n : ℕ}
  (S : M.VFCurve n)

 

 
def InStrip (X : τ.SFace S) : Prop := (τ.stripGraph S).Reachable (τ.lGap S 0) X

 
def sshift (w : ℤ × ℤ) (X : τ.SFace S) : τ.SFace S := (τ.shiftFace w X.1, X.2)

 
structure IsHeight (C : Finset D) (ψ : τ.cover.Face → ℤ) : Prop where
  rot : ∀ p : D × ℤ × ℤ, ψ (τ.cover.cornerFace (M.σ p.1, p.2)) =
    ψ (τ.cover.cornerFace p) + M.flow C (M.σ p.1)
  shift : ∀ (F : τ.cover.Face) (w : ℤ × ℤ), ψ (τ.shiftFace w F) = ψ F + det (τ.cls C) w

 
def PosCross (C : Finset D) : Prop := ∀ i, ∑ d ∈ S.sector i, M.flow C d = 1

 

section Aux

variable {τ S}

lemma strip_cover_face_φ_pow (j : ℕ) (p : D × ℤ × ℤ) :
    τ.cover.face ((τ.cover.φ ^ j) p) = τ.cover.face p :=
  (τ.cover.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))

lemma strip_cover_φ_pow (j : ℕ) (d : D) (z : ℤ × ℤ) :
    (τ.cover.φ ^ j) (d, z) = ((M.φ ^ j) d, z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, cover_φ_apply]
    refine Prod.ext ?_ ?_
    · show M.φ ((M.φ ^ j) d) = (M.φ ^ (j + 1)) d
      rw [pow_succ', Perm.mul_apply]
    · show z + ∑ t ∈ Finset.range j, τ.ω ((M.φ ^ t) d) + τ.ω ((M.φ ^ j) d) =
        z + ∑ t ∈ Finset.range (j + 1), τ.ω ((M.φ ^ t) d)
      rw [Finset.sum_range_succ, add_assoc]

lemma strip_cover_α_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.cover.α (shift w p) = shift w (τ.cover.α p) := by
  refine Prod.ext rfl ?_
  show p.2 + w + τ.ω p.1 = p.2 + τ.ω p.1 + w
  abel

lemma strip_sface_shift (w : ℤ × ℤ) (p : D × ℤ × ℤ) :
    τ.sface S (shift w p) = τ.sshift S w (τ.sface S p) := rfl

lemma strip_shiftFace_neg (w : ℤ × ℤ) (F : τ.cover.Face) :
    τ.shiftFace (-w) (τ.shiftFace w F) = F := by
  obtain ⟨p, rfl⟩ := τ.cover.face_surjective F
  rw [shiftFace_face, shiftFace_face]
  congr 1
  refine Prod.ext rfl ?_
  show p.2 + w + -w = p.2
  abel

lemma strip_shiftFace_injective (w : ℤ × ℤ) : Injective (τ.shiftFace w) := fun F G h => by
  rw [← strip_shiftFace_neg w F, h, strip_shiftFace_neg]

lemma strip_sshift_neg (w : ℤ × ℤ) (X : τ.SFace S) : τ.sshift S (-w) (τ.sshift S w X) = X :=
  Prod.ext (strip_shiftFace_neg w X.1) rfl

 
lemma strip_sameCycle_inv {X Y : Type*} {π : Perm X} {v : X → Y} (hv : ∀ x, v (π x) = v x)
    {x y : X} (h : π.SameCycle x y) : v x = v y :=
  strip_sameCycle_invariant hv h

 
lemma strip_cover_face_proj {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) :
    M.face p.1 = M.face q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => M.face r.1)
    (fun r => by simp only [cover_φ_apply]; exact M.face_φ r.1)
    ((τ.cover.face_eq_iff _ _).1 h)

 
lemma strip_cover_face_inv {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d)
    {p q : D × ℤ × ℤ} (h : τ.cover.face p = τ.cover.face q) : p.2 - G p.1 = q.2 - G q.1 :=
  strip_sameCycle_inv (v := fun r : D × ℤ × ℤ => r.2 - G r.1)
    (fun r => by simp only [cover_φ_apply, hG]; abel) ((τ.cover.face_eq_iff _ _).1 h)

lemma sIdx_eq_iff {k l : ℤ} : sIdx n k = sIdx n l ↔ k % ((n : ℤ) + 1) = l % ((n : ℤ) + 1) := by
  rw [Fin.ext_iff, ← sIdx_val, ← sIdx_val, Nat.cast_inj]

lemma sIdx_add (k : ℤ) : sIdx n (k + (n + 1)) = sIdx n k := by
  rw [sIdx_eq_iff]
  have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
  rwa [one_mul] at this

lemma sIdx_succ (k : ℤ) : sIdx n (k + 1) = sIdx n k + 1 := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', ← Nat.cast_inj (R := ℤ), sIdx_val]
  push_cast
  rw [sIdx_val]
  exact Int.add_emod k 1 _

lemma sIdx_fin (i : Fin (n + 1)) : sIdx n ((i : ℕ) : ℤ) = i := by
  rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), sIdx_val]
  have := i.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)

lemma emod_succ_cases (k : ℤ) :
    ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) ∧
        (k + 1) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) + 1 ∧ k % ((n : ℤ) + 1) + 1 < (n : ℤ) + 1) ∨
      ((k + 1) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 ∧ (k + 1) % ((n : ℤ) + 1) = 0 ∧
        k % ((n : ℤ) + 1) + 1 = (n : ℤ) + 1) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  have hr1 : k % ((n : ℤ) + 1) < (n : ℤ) + 1 := Int.emod_lt_of_pos _ hN
  have hqr : k % ((n : ℤ) + 1) + ((n : ℤ) + 1) * (k / ((n : ℤ) + 1)) = k :=
    Int.emod_add_mul_ediv k _
  rcases lt_or_eq_of_le (show k % ((n : ℤ) + 1) + 1 ≤ (n : ℤ) + 1 by omega) with hlt | heq
  · left
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := k % ((n : ℤ) + 1) + 1)
      (q := k / ((n : ℤ) + 1)) hN).2 ⟨by linear_combination hqr, by omega, hlt⟩
    exact ⟨h1, h2, hlt⟩
  · right
    obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique (a := k + 1) (r := 0)
      (q := k / ((n : ℤ) + 1) + 1) hN).2 ⟨by linear_combination hqr - heq, le_refl _, hN⟩
    exact ⟨h1, h2, heq⟩

end Aux

variable {τ S}

lemma IsHeight.add_const {C : Finset D} {ψ : τ.cover.Face → ℤ} (h : τ.IsHeight C ψ) (c : ℤ) :
    τ.IsHeight C (fun F => ψ F + c) :=
  ⟨fun p => by simp only [h.rot p]; ring, fun F w => by simp only [h.shift F w]; ring⟩

variable (τ S)

lemma sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hN : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hr0 : 0 ≤ k % ((n : ℤ) + 1) := Int.emod_nonneg _ hN.ne'
  unfold sPos
  rcases emod_succ_cases (n := n) k with ⟨h1, h2, hlt⟩ | ⟨h1, h2, heq⟩
  · have e : sIdx n (((k % ((n : ℤ) + 1)).toNat : ℕ) : ℤ) = sIdx n k := by
      rw [Int.toNat_of_nonneg hr0, sIdx_eq_iff, Int.emod_emod]
    rw [h1, h2, show (k % ((n : ℤ) + 1) + 1).toNat = (k % ((n : ℤ) + 1)).toNat + 1 by omega,
      Finset.sum_range_succ, e]
    abel
  · have hn : (k % ((n : ℤ) + 1)).toNat = n := by omega
    have e : sIdx n k = sIdx n ((n : ℕ) : ℤ) := by
      rw [sIdx_eq_iff, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (n : ℤ)) (by omega)]
      omega
    rw [h1, h2, hn, e]
    simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, add_zero, add_smul, one_smul]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n]
    unfold curveCls
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) (n + 1)]
    simp only [sIdx_fin]

lemma sPos_add (k : ℤ) : τ.sPos S (k + (n + 1)) = τ.sPos S k + τ.curveCls S := by
  have hN : ((n : ℤ) + 1) ≠ 0 := by omega
  unfold sPos
  have h1 : (k + ((n : ℤ) + 1)) / ((n : ℤ) + 1) = k / ((n : ℤ) + 1) + 1 := by
    have := Int.add_mul_ediv_right k 1 hN
    rwa [one_mul] at this
  have h2 : (k + ((n : ℤ) + 1)) % ((n : ℤ) + 1) = k % ((n : ℤ) + 1) := by
    have := Int.add_mul_emod_self_right k 1 ((n : ℤ) + 1)
    rwa [one_mul] at this
  rw [h1, h2, add_smul, one_smul]
  abel

 

section Shift

variable {τ S}

lemma stripGraph_adj_sshift_of (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Adj X Y) :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) := by
  obtain ⟨hne, p, q, hpq, hX, hY⟩ := h
  refine ⟨fun h' => hne ?_, shift w p, shift w q, ⟨?_, hpq.2⟩, ?_, ?_⟩
  · rw [← strip_sshift_neg w X, h', strip_sshift_neg]
  · show p.2 + w = q.2 + w
    rw [hpq.1]
  · rcases hX with rfl | rfl
    · exact Or.inl (strip_sface_shift w p).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]
  · rcases hY with rfl | rfl
    · exact Or.inl (strip_sface_shift w q).symm
    · right
      rw [strip_cover_α_shift, strip_sface_shift]

 
def sshiftHom (w : ℤ × ℤ) : τ.stripGraph S →g τ.stripGraph S where
  toFun := τ.sshift S w
  map_rel' h := stripGraph_adj_sshift_of w h

lemma sshiftHom_apply (w : ℤ × ℤ) (X : τ.SFace S) :
    sshiftHom (τ := τ) (S := S) w X = τ.sshift S w X := rfl

lemma Reachable.sshift (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
  have := h.map (sshiftHom (τ := τ) (S := S) w)
  simpa only [sshiftHom_apply] using this

lemma sdist_sshift_le (w : ℤ × ℤ) {X Y : τ.SFace S} (h : (τ.stripGraph S).Reachable X Y) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) ≤ τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  unfold sdist
  rw [← hp]
  have := SimpleGraph.dist_le (p.map (sshiftHom (τ := τ) (S := S) w))
  rw [SimpleGraph.Walk.length_map] at this
  simpa only [sshiftHom_apply] using this

end Shift

variable {τ S}

lemma stripGraph_adj_sshift (w : ℤ × ℤ) {X Y : τ.SFace S} :
    (τ.stripGraph S).Adj (τ.sshift S w X) (τ.sshift S w Y) ↔ (τ.stripGraph S).Adj X Y := by
  refine ⟨fun h => ?_, stripGraph_adj_sshift_of w⟩
  have := stripGraph_adj_sshift_of (-w) h
  rwa [strip_sshift_neg, strip_sshift_neg] at this

lemma sdist_sshift (w : ℤ × ℤ) (X Y : τ.SFace S) :
    τ.sdist S (τ.sshift S w X) (τ.sshift S w Y) = τ.sdist S X Y := by
  by_cases h : (τ.stripGraph S).Reachable X Y
  · apply le_antisymm (sdist_sshift_le w h)
    have := sdist_sshift_le (-w) (Reachable.sshift w h)
    rwa [strip_sshift_neg, strip_sshift_neg] at this
  · have h' : ¬ (τ.stripGraph S).Reachable (τ.sshift S w X) (τ.sshift S w Y) := by
      intro h'
      apply h
      have := Reachable.sshift (-w) h'
      rwa [strip_sshift_neg, strip_sshift_neg] at this
    unfold sdist
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h']

lemma lGap_snd (hS : S.IsSimple) (k : ℤ) : (τ.lGap S k).2 = S.cut.cornerFace (S.outC 0) := by
  show S.cut.face (M.α (S.outC (sIdx n k))) = _
  rw [CMap.cornerFace_eq, VFCurve.cut_α, CMap.face_eq_iff]
  exact VFCurve.cut_sameCycle_outC hS _ _

lemma rGap_snd (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).2 = S.cut.cornerFace (S.inC 0) := by
  show S.cut.face (M.σ (S.outC (sIdx n k))) = _
  rw [← VFCurve.cut_cornerFace_inC_eq_face hS]
  exact VFCurve.cut_cornerFace_inC hS _ _

lemma rGap_fst (T : ℤ × ℤ) (k : ℤ) : (τ.rGap S T k).1 = τ.shiftFace T (τ.lGap S k).1 := by
  show τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k + T) =
    τ.shiftFace T (τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)))
  rw [shiftFace_face, ← strip_cover_α_shift, τ.cover.face_α_eq_face_σ]
  rfl

lemma lGap_add (k : ℤ) : τ.lGap S (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.lGap S k) := by
  unfold lGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift, ← strip_cover_α_shift]
  rfl

lemma rGap_add (T : ℤ × ℤ) (k : ℤ) :
    τ.rGap S T (k + (n + 1)) = τ.sshift S (τ.curveCls S) (τ.rGap S T k) := by
  unfold rGap
  rw [sIdx_add, sPos_add, ← strip_sface_shift]
  show τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + τ.curveCls S + T) =
    τ.sface S (M.σ (S.outC (sIdx n k)), τ.sPos S k + T + τ.curveCls S)
  rw [add_right_comm]

 

 
lemma lGap_fst_eq (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.face (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)) := by
  have e1 : (τ.lGap S k).1 = τ.cover.face (M.σ (S.outC (sIdx n k)), τ.sPos S k) := by
    show τ.cover.face (τ.cover.α (S.outC (sIdx n k), τ.sPos S k)) = _
    rw [τ.cover.face_α_eq_face_σ]
    rfl
  have e2 : (τ.cover.φ ^ S.segLen (sIdx n k)) (M.σ (S.outC (sIdx n k)), τ.sPos S k) =
      (M.σ (S.inC (sIdx n k + 1)), τ.sPos S k + τ.segDisp S (sIdx n k)) := by
    rw [strip_cover_φ_pow, S.pow_segLen]
    rfl
  rw [e1, sPos_succ, sIdx_succ, ← e2, strip_cover_face_φ_pow]

lemma lGap_witness (hS : S.IsSimple) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.lGap S k) p ∧ τ.SAt S (τ.lGap S (k + 1)) q := by
  refine ⟨(M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1)),
    (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)), ⟨rfl, ?_⟩, Or.inl ?_, Or.inr rfl⟩
  · have h : S.cut.σ.SameCycle (S.outC (sIdx n (k + 1))) (S.cut.σ (S.outC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rw [VFCurve.cut_σ_outC hS] at h
    exact h.symm
  · refine Prod.ext (lGap_fst_eq k) ?_
    rw [lGap_snd hS]
    show S.cut.cornerFace (S.outC 0) = S.cut.face (M.σ (S.inC (sIdx n (k + 1))))
    rw [← VFCurve.cut_cornerFace_outC_eq_face hS]
    exact VFCurve.cut_cornerFace_outC hS _ _

lemma rGap_witness (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    ∃ p q, SameSV S p q ∧ τ.SAt S (τ.rGap S T k) p ∧ τ.SAt S (τ.rGap S T (k + 1)) q := by
  refine ⟨(S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T),
    (M.σ (S.outC (sIdx n (k + 1))), τ.sPos S (k + 1) + T), ⟨rfl, ?_⟩, Or.inr ?_, Or.inl rfl⟩
  · have h : S.cut.σ.SameCycle (S.inC (sIdx n (k + 1))) (S.cut.σ (S.inC (sIdx n (k + 1)))) :=
      (Perm.SameCycle.refl _ _).apply_right
    rwa [VFCurve.cut_σ_inC hS] at h
  · refine Prod.ext ?_ ?_
    · rw [rGap_fst, lGap_fst_eq]
      show τ.cover.face (shift T (M.σ (S.inC (sIdx n (k + 1))), τ.sPos S (k + 1))) =
        τ.cover.face (τ.cover.α (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1) + T))
      rw [τ.cover.face_α_eq_face_σ]
      rfl
    · rw [rGap_snd hS]
      exact (VFCurve.cut_cornerFace_inC hS 0 _).trans (S.cut.cornerFace_eq _)

 
lemma lGap_fst_ne (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.lGap S k).1 ≠ (τ.lGap S (k + 1)).1 := by
  intro h
  have h' : τ.cover.face (M.α (S.outC (sIdx n k)), τ.sPos S k + τ.ω (S.outC (sIdx n k))) =
      τ.cover.face (M.α (S.outC (sIdx n (k + 1))),
        τ.sPos S (k + 1) + τ.ω (S.outC (sIdx n (k + 1)))) := h
  have hf := strip_cover_face_proj h'
  dsimp only at hf
  rw [VFCurve.face_α_outC, VFCurve.face_α_outC] at hf
  have hi := hS.2 hf
  have hn : n = 0 := by
    have hm := sIdx_eq_iff.1 hi
    rcases emod_succ_cases (n := n) k with ⟨-, h2, -⟩ | ⟨-, h2, heq⟩
    · omega
    · omega
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  have hz := strip_cover_face_inv hG h'
  dsimp only at hz
  rw [← hi, sPos_succ] at hz
  have hseg : τ.segDisp S (sIdx n k) = 0 := by linear_combination -hz
  apply hΓ
  have hall : ∀ i : Fin (n + 1), i = sIdx n k := fun i =>
    Fin.ext (by have := i.isLt; have := (sIdx n k).isLt; omega)
  unfold curveCls
  rw [Finset.sum_eq_single (sIdx n k) (fun i _ hi' => absurd (hall i) hi')
    (fun h0 => absurd (Finset.mem_univ _) h0)]
  exact hseg

 
lemma lGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.lGap S k) (τ.lGap S (k + 1)) :=
  ⟨fun h => lGap_fst_ne hS hΓ k (congrArg Prod.fst h), lGap_witness hS k⟩

lemma rGap_adj (hS : S.IsSimple) (hΓ : τ.curveCls S ≠ 0) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Adj (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  refine ⟨fun h => ?_, rGap_witness hS T k⟩
  have h1 := congrArg Prod.fst h
  rw [rGap_fst, rGap_fst] at h1
  exact lGap_fst_ne hS hΓ k (strip_shiftFace_injective T h1)

lemma lGap_reach_succ (hS : S.IsSimple) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.lGap S k) (τ.lGap S (k + 1)) := by
  by_cases h : τ.lGap S k = τ.lGap S (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, lGap_witness hS k⟩

lemma rGap_reach_succ (hS : S.IsSimple) (T : ℤ × ℤ) (k : ℤ) :
    (τ.stripGraph S).Reachable (τ.rGap S T k) (τ.rGap S T (k + 1)) := by
  by_cases h : τ.rGap S T k = τ.rGap S T (k + 1)
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨h, rGap_witness hS T k⟩

lemma inStrip_lGap (hS : S.IsSimple) (k : ℤ) : τ.InStrip S (τ.lGap S k) := by
  unfold InStrip
  induction k using Int.induction_on with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih => exact ih.trans (lGap_reach_succ hS _)
  | pred i ih =>
    have h := lGap_reach_succ (τ := τ) hS (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact ih.trans h.symm

lemma InStrip.of_adj {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    τ.InStrip S Y :=
  SimpleGraph.Reachable.trans hX h.reachable

lemma InStrip.sshift_curveCls (hS : S.IsSimple) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.InStrip S (τ.sshift S (τ.curveCls S) X) := by
  have h1 := Reachable.sshift (τ.curveCls S) hX
  rw [← lGap_add] at h1
  exact SimpleGraph.Reachable.trans (inStrip_lGap hS _) h1

 

lemma IsHeight.lGap_succ {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hS : S.IsSimple) (hpos : PosCross S C) (k : ℤ) :
    ψ (τ.lGap S (k + 1)).1 = ψ (τ.lGap S k).1 + 1 := by
  have e1 : (τ.lGap S k).1 = τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    lGap_fst_eq k
  have e2 : (τ.lGap S (k + 1)).1 =
      τ.cover.cornerFace (S.outC (sIdx n (k + 1)), τ.sPos S (k + 1)) :=
    (τ.cover.cornerFace_eq _).symm
  rw [e1, e2, ← S.pow_sectorLen (sIdx n (k + 1))]
  have hP : ψ (τ.cover.cornerFace ((M.σ ^ S.sectorLen (sIdx n (k + 1))) (S.inC (sIdx n (k + 1))),
      τ.sPos S (k + 1))) = ψ (τ.cover.cornerFace (S.inC (sIdx n (k + 1)), τ.sPos S (k + 1))) +
      ∑ j ∈ Finset.range (S.sectorLen (sIdx n (k + 1))),
        M.flow C ((M.σ ^ (j + 1)) (S.inC (sIdx n (k + 1)))) :=
    potential_pow' (π := M.σ) (G := fun c => ψ (τ.cover.cornerFace (c, τ.sPos S (k + 1))))
      (h := M.flow C) (fun c => hC.rot (c, τ.sPos S (k + 1))) _ _
  rw [hP, ← S.sum_sector (M.flow C) (sIdx n (k + 1)), hpos (sIdx n (k + 1))]

lemma IsHeight.rGap {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ) (T : ℤ × ℤ)
    (k : ℤ) : ψ (τ.rGap S T k).1 = ψ (τ.lGap S k).1 + det (τ.cls C) T := by
  rw [rGap_fst, hC.shift]

 
lemma strip_abs_flow_partial {C : Finset D} (hC : M.IsFamily C) {P : D → ℤ}
    (hP : ∀ c, P (M.σ c) = P c + M.flow C (M.σ c)) {c c' : D} (h : M.vert c = M.vert c') :
    |P c' - P c| ≤ 1 := by
  classical
  have hex : ∃ t : ℕ, (M.σ ^ t) c = c' := ((M.vert_eq_iff _ _).1 h).exists_nat_pow_eq
  have ht : (M.σ ^ Nat.find hex) c = c' := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, (M.σ ^ m) c ≠ c' := fun m hm => Nat.find_min hex hm
  have hpot := potential_pow' hP (Nat.find hex) c
  rw [ht] at hpot
  have hinj : Set.InjOn (fun j => (M.σ ^ (j + 1)) c) (Finset.range (Nat.find hex) : Set ℕ) := by
    have key : ∀ a b, a < b → b < Nat.find hex → (M.σ ^ (a + 1)) c = (M.σ ^ (b + 1)) c → False := by
      intro a b hab hb heq
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have h1 : (M.σ ^ (p + 1)) c = c := by
        have : (M.σ ^ (a + 1)) ((M.σ ^ (p + 1)) c) = (M.σ ^ (a + 1)) c := by
          rw [← Perm.mul_apply, ← pow_add, heq]; congr 2; omega
        exact (M.σ ^ (a + 1)).injective this
      have h2 : (M.σ ^ (Nat.find hex - (p + 1))) c = c' := by
        have : (M.σ ^ Nat.find hex) c = (M.σ ^ (Nat.find hex - (p + 1))) ((M.σ ^ (p + 1)) c) := by
          rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
        rw [h1] at this; rw [← this]; exact ht
      exact hmin _ (by omega) h2
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a b hlt hb hab
    · exact key b a hlt ha hab.symm
  set T := (Finset.range (Nat.find hex)).image (fun j => (M.σ ^ (j + 1)) c) with hT
  have hsum : ∑ j ∈ Finset.range (Nat.find hex), M.flow C ((M.σ ^ (j + 1)) c) =
      ∑ d ∈ T, M.flow C d := (Finset.sum_image hinj).symm
  have hTv : ∀ d ∈ T, M.vert d = M.vert c := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _))
  have hflow : ∑ d ∈ T, M.flow C d =
      ((T.filter (· ∈ C)).card : ℤ) - (T.filter (fun d => M.α d ∈ C)).card := by
    simp only [CMap.flow, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : (T.filter (· ∈ C)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card ?_) (hC.out_le (M.vert c))
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.2, hTv d hd.1⟩
  have h2 : (T.filter (fun d => M.α d ∈ C)).card ≤ 1 := by
    rw [← Finset.card_image_of_injective _ M.α.injective]
    refine le_trans (Finset.card_le_card ?_) (hC.in_le (M.vert c))
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨hd.2, ?_⟩
    show M.vert (M.α (M.α d)) = M.vert c
    rw [M.α_α']
    exact hTv d hd.1
  rw [hpot, add_sub_cancel_left, hsum, hflow, abs_le]
  constructor <;> omega

 
lemma strip_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · rw [← M.vert_σ (M.σ.symm p.1), Equiv.apply_symm_apply]
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply]
      simp
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩

 
lemma IsHeight.sLip {C : Finset D} {ψ : τ.cover.Face → ℤ} (hC : τ.IsHeight C ψ)
    (hCf : M.IsFamily C) : τ.SLip S ψ := by
  intro X Y hXY
  obtain ⟨-, p, q, hpq, hX, hY⟩ := hXY
  obtain ⟨c, hc, hcX⟩ := strip_sAt_corner hX
  obtain ⟨c', hc', hcY⟩ := strip_sAt_corner hY
  have hv : M.vert p.1 = M.vert q.1 :=
    strip_sameCycle_inv (VFCurve.strip_vert_cut_σ (S := S)) hpq.2
  rw [hcX, hcY, ← hpq.1, abs_sub_comm]
  exact strip_abs_flow_partial (P := fun x => ψ (τ.cover.cornerFace (x, p.2))) hCf
    (fun x => hC.rot (x, p.2)) (hc.trans (hv.trans hc'.symm))

 

variable (τ S)

 
noncomputable def fL (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + τ.sdist S (τ.lGap S k) X}

 
noncomputable def gR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = k + 1 + τ.sdist S (τ.rGap S T k) X}

 
noncomputable def hR (T : ℤ × ℤ) (X : τ.SFace S) : ℤ := min (τ.fL S X) (τ.gR S T X)

 
noncomputable def mdist (a : ℤ → ℤ) (G : ℤ → τ.SFace S) (X : τ.SFace S) : ℤ :=
  sInf {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}

variable {τ S}

 

section MDist

lemma SLip.abs_le_length {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (p : (τ.stripGraph S).Walk X Y) : |χ X.1 - χ Y.1| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons U V W h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    have h1 := hχ U V h
    calc |χ U.1 - χ W.1| ≤ |χ U.1 - χ V.1| + |χ V.1 - χ W.1| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

lemma SLip.le_dist {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) {X Y : τ.SFace S}
    (hr : (τ.stripGraph S).Reachable X Y) : χ Y.1 ≤ χ X.1 + τ.sdist S X Y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h := hχ.abs_le_length p
  rw [hp] at h
  have := (abs_le.1 h).1
  unfold sdist
  linarith

variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG

theorem mdist_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.mdist S a G X = a k + τ.sdist S (G k) X) ∧
      ∀ k, τ.mdist S a G X ≤ a k + τ.sdist S (G k) X := by
  have hbdd : BddBelow {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X} := by
    refine ⟨χ X.1, ?_⟩
    rintro v ⟨k, rfl⟩
    have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
    rw [hχG k] at this
    exact this
  have hne : {v : ℤ | ∃ k : ℤ, v = a k + τ.sdist S (G k) X}.Nonempty := ⟨_, 0, rfl⟩
  exact ⟨Int.csInf_mem hne hbdd, fun k => csInf_le hbdd ⟨k, rfl⟩⟩

theorem mdist_ge {X : τ.SFace S} (hX : τ.InStrip S X) : χ X.1 ≤ τ.mdist S a G X := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  rw [hk]
  have := hχ.le_dist (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm (hG k)) hX)
  rw [hχG k] at this
  exact this

theorem mdist_G (k : ℤ) : τ.mdist S a G (G k) = a k := by
  apply le_antisymm
  · have := (mdist_spec hG hχ hχG (hG k)).2 k
    simpa [sdist] using this
  · have := mdist_ge hG hχ hχG (hG k)
    rwa [hχG k] at this

theorem mdist_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.mdist S a G X - τ.mdist S a G Y| ≤ 1 := by
  have key : ∀ {U V : τ.SFace S}, τ.InStrip S U → (τ.stripGraph S).Adj U V →
      τ.mdist S a G V ≤ τ.mdist S a G U + 1 := by
    intro U V hU hUV
    obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hU
    have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hU hUV)).2 k
    have h2 : τ.sdist S (G k) V ≤ τ.sdist S (G k) U + 1 := by
      have := hUV.reachable.dist_triangle_right (G k)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hUV] at this
      exact this
    have h2' : (τ.sdist S (G k) V : ℤ) ≤ τ.sdist S (G k) U + 1 := by exact_mod_cast h2
    rw [hk]
    linarith
  rw [abs_le]
  constructor <;> linarith [key hX h, key (InStrip.of_adj hX h) h.symm]

theorem mdist_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ G k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.mdist S a G Y = τ.mdist S a G X - 1 := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  have hr : (τ.stripGraph S).Reachable X (G k) := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hX) (hG k)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (hne k) p
  refine ⟨Y, hXY, le_antisymm ?_ ?_⟩
  · have h1 := (mdist_spec hG hχ hχG (InStrip.of_adj hX hXY)).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have h2' : (τ.sdist S (G k) Y : ℤ) ≤ p'.length := by exact_mod_cast h2
    rw [hk, h3]
    push_cast
    linarith
  · have := mdist_lip hG hχ hχG hX hXY
    rw [abs_le] at this
    linarith [this.2]

theorem mdist_shift (c : ℤ × ℤ) (N : ℤ) (hGs : ∀ k, G (k + N) = τ.sshift S c (G k))
    (has : ∀ k, a (k + N) = a k + N) {X : τ.SFace S} (hX : τ.InStrip S X)
    (hX' : τ.InStrip S (τ.sshift S c X)) :
    τ.mdist S a G (τ.sshift S c X) = τ.mdist S a G X + N := by
  obtain ⟨⟨k, hk⟩, hle⟩ := mdist_spec hG hχ hχG hX
  obtain ⟨⟨k', hk'⟩, hle'⟩ := mdist_spec hG hχ hχG hX'
  apply le_antisymm
  · have := hle' (k + N)
    rw [hGs, sdist_sshift, has] at this
    rw [hk]
    linarith
  · have := hle (k' - N)
    have e1 := hGs (k' - N)
    rw [sub_add_cancel] at e1
    have e2 := has (k' - N)
    rw [sub_add_cancel] at e2
    rw [hk', e1, sdist_sshift, e2]
    linarith

end MDist

section F

variable (hS : S.IsSimple) {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ)
  (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
include hS hψ hψL

theorem fL_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.fL S X = k + τ.sdist S (τ.lGap S k) X) ∧
      ∀ k, τ.fL S X ≤ k + τ.sdist S (τ.lGap S k) X :=
  mdist_spec (a := fun k => k) (inStrip_lGap hS) hψ hψL hX

 
theorem fL_ge {X : τ.SFace S} (hX : τ.InStrip S X) : ψ X.1 ≤ τ.fL S X :=
  mdist_ge (a := fun k => k) (inStrip_lGap hS) hψ hψL hX

theorem fL_lGap (k : ℤ) : τ.fL S (τ.lGap S k) = k :=
  mdist_G (a := fun k => k) (inStrip_lGap hS) hψ hψL k

theorem fL_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.fL S X - τ.fL S Y| ≤ 1 :=
  mdist_lip (a := fun k => k) (inStrip_lGap hS) hψ hψL hX h

theorem fL_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.lGap S k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.fL S Y = τ.fL S X - 1 :=
  mdist_descent (a := fun k => k) (inStrip_lGap hS) hψ hψL hX hne

theorem fL_shift {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.fL S (τ.sshift S (τ.curveCls S) X) = τ.fL S X + (n + 1) :=
  mdist_shift (a := fun k => k) (inStrip_lGap hS) hψ hψL (τ.curveCls S) ((n : ℤ) + 1)
    lGap_add (fun _ => rfl) hX (InStrip.sshift_curveCls hS hX)

end F

section G

variable (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
  {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
include hS hR0 hφ hφR

lemma strip_sLip_add_one : τ.SLip S (fun F => φ F + 1) := fun X Y h => by
  show |φ X.1 + 1 - (φ Y.1 + 1)| ≤ 1
  rw [show φ X.1 + 1 - (φ Y.1 + 1) = φ X.1 - φ Y.1 by ring]
  exact hφ X Y h

lemma strip_rGap_add_one : ∀ k, (fun F => φ F + 1) (τ.rGap S T k).1 = (fun k : ℤ => k + 1) k :=
  fun k => by
    show φ (τ.rGap S T k).1 + 1 = k + 1
    rw [hφR]

theorem gR_spec {X : τ.SFace S} (hX : τ.InStrip S X) :
    (∃ k, τ.gR S T X = k + 1 + τ.sdist S (τ.rGap S T k) X) ∧
      ∀ k, τ.gR S T X ≤ k + 1 + τ.sdist S (τ.rGap S T k) X :=
  mdist_spec (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX

theorem gR_ge {X : τ.SFace S} (hX : τ.InStrip S X) : φ X.1 + 1 ≤ τ.gR S T X :=
  mdist_ge (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX

theorem gR_rGap (k : ℤ) : τ.gR S T (τ.rGap S T k) = k + 1 :=
  mdist_G (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) k

theorem gR_lip {X Y : τ.SFace S} (hX : τ.InStrip S X) (h : (τ.stripGraph S).Adj X Y) :
    |τ.gR S T X - τ.gR S T Y| ≤ 1 :=
  mdist_lip (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX h

theorem gR_descent {X : τ.SFace S} (hX : τ.InStrip S X) (hne : ∀ k, X ≠ τ.rGap S T k) :
    ∃ Y, (τ.stripGraph S).Adj X Y ∧ τ.gR S T Y = τ.gR S T X - 1 :=
  mdist_descent (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) hX hne

theorem gR_shift (hT : det T (τ.curveCls S) = 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    τ.gR S T (τ.sshift S (τ.curveCls S) X) = τ.gR S T X + (n + 1) :=
  mdist_shift (a := fun k => k + 1) hR0 (strip_sLip_add_one hS hR0 hφ hφR)
    (strip_rGap_add_one hS hR0 hφ hφR) (τ.curveCls S) ((n : ℤ) + 1) (rGap_add T)
    (fun k => by ring) hX (InStrip.sshift_curveCls hS hX)

end G

 

theorem le_hR (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {χ : τ.cover.Face → ℤ} (hχ : τ.SLip S χ) (hχL : ∀ k, χ (τ.lGap S k).1 = k)
    (hχR : ∀ k, χ (τ.rGap S T k).1 = k + 1) {X : τ.SFace S} (hX : τ.InStrip S X) :
    χ X.1 ≤ τ.hR S T X := by
  have hφ : τ.SLip S (fun F => χ F - 1) := fun X Y h => by
    show |χ X.1 - 1 - (χ Y.1 - 1)| ≤ 1
    rw [show χ X.1 - 1 - (χ Y.1 - 1) = χ X.1 - χ Y.1 by ring]
    exact hχ X Y h
  have hφR : ∀ k, (fun F => χ F - 1) (τ.rGap S T k).1 = k := fun k => by
    show χ (τ.rGap S T k).1 - 1 = k
    rw [hχR]
    ring
  have h1 := fL_ge hS hχ hχL hX
  have h2 := gR_ge hS hR0 hφ hφR hX
  unfold hR
  refine le_min h1 ?_
  have : χ X.1 - 1 + 1 ≤ τ.gR S T X := h2
  linarith

 
theorem fL_lt_gR_lGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφL : ∀ k, φ (τ.lGap S k).1 = k)
    (hφR : ∀ k, φ (τ.rGap S T k).1 = k) (k : ℤ) :
    τ.fL S (τ.lGap S k) = k ∧ k + 1 ≤ τ.gR S T (τ.lGap S k) := by
  refine ⟨fL_lGap hS hφ hφL k, ?_⟩
  have := gR_ge hS hR0 hφ hφR (inStrip_lGap hS k)
  rwa [hφL] at this

 

theorem gR_lt_fL_rGap (hS : S.IsSimple) {T : ℤ × ℤ} (hR0 : ∀ k, τ.InStrip S (τ.rGap S T k))
    {φ : τ.cover.Face → ℤ} (hφ : τ.SLip S φ) (hφR : ∀ k, φ (τ.rGap S T k).1 = k)
    {ψ : τ.cover.Face → ℤ} (hψ : τ.SLip S ψ) (hψL : ∀ k, ψ (τ.lGap S k).1 = k)
    (hψR : ∀ k, k + 2 ≤ ψ (τ.rGap S T k).1) (k : ℤ) :
    τ.gR S T (τ.rGap S T k) = k + 1 ∧ k + 2 ≤ τ.fL S (τ.rGap S T k) := by
  refine ⟨gR_rGap hS hR0 hφ hφR k, ?_⟩
  exact le_trans (hψR k) (fL_ge hS hψ hψL (hR0 k))

end GNW.CMap.TorusCoords
end Source_TorusStripHeight

section Source_TorusFiveDiscBuild
open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

namespace Shape

variable {Fr : CoverFrame Rg G} (Sh : Shape Fr)

 

lemma ringL_pos : 0 < Sh.ringL.length := by have := Sh.ringL_length; omega

 
noncomputable def rr (i : ℕ) : Rg.X := Sh.ringL[i % Sh.ringL.length]'(Nat.mod_lt _ Sh.ringL_pos)

lemma rr_mem (i : ℕ) : Sh.rr i ∈ Sh.ringL := List.getElem_mem _

lemma rr_mod (i : ℕ) : Sh.rr i = Sh.rr (i % Sh.ringL.length) := by
  unfold rr; simp only [Nat.mod_mod]

lemma rr_per (i : ℕ) : Sh.rr (i + Sh.ringL.length) = Sh.rr i := by
  unfold rr; simp only [Nat.add_mod_right]

lemma rr_eq_iff {i i' : ℕ} : Sh.rr i = Sh.rr i' ↔ i % Sh.ringL.length = i' % Sh.ringL.length := by
  unfold rr
  constructor
  · intro h; exact (List.Nodup.getElem_inj_iff Sh.ringL_nodup).1 h
  · intro h; simp only [h]

lemma rr_of_lt {i : ℕ} (hi : i < Sh.ringL.length) : Sh.rr i = Sh.ringL[i] := by
  unfold rr; simp only [Nat.mod_eq_of_lt hi]

lemma mem_ringL_iff (x : Rg.X) : x ∈ Sh.ringL ↔ ∃ i, Sh.rr i = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, Sh.rr_of_lt hi⟩
  · rintro ⟨i, rfl⟩; exact Sh.rr_mem i

lemma rr_adj (i : ℕ) : Fr.adj (Sh.rr i) (Sh.rr (i + 1)) := by
  have hpos := Sh.ringL_pos
  rw [Sh.rr_mod i, Sh.rr_mod (i + 1)]
  have hm := Nat.mod_lt i hpos
  by_cases h : i % Sh.ringL.length + 1 < Sh.ringL.length
  · have : (i + 1) % Sh.ringL.length = i % Sh.ringL.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < Sh.ringL.length by have := Sh.ringL_length; omega),
        Nat.mod_eq_of_lt h]
    rw [this, Sh.rr_of_lt hm, Sh.rr_of_lt h]
    exact (List.isChain_iff_getElem.1 Sh.ringL_chain) _ h
  · have h1 : i % Sh.ringL.length = Sh.ringL.length - 1 := by omega
    have h2 : (i + 1) % Sh.ringL.length = 0 := by
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt (show 1 < Sh.ringL.length by
        have := Sh.ringL_length; omega)]
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [h1, h2, Sh.rr_of_lt (by omega), Sh.rr_of_lt hpos]
    apply Sh.ringL_wrap
    · rw [List.getLast?_eq_getElem?]; simp
    · rw [List.head?_eq_getElem?]; simp

 

 
noncomputable def πr (j : ℕ) : ℕ :=
  if j < Sh.nL then (catUpTo Sh.piece (Sh.eIdx j)).length
  else (catUpTo Sh.piece (2 * Sh.h + 5 - Sh.eIdx j)).length - 1

lemma piece_len_pos (k : ℕ) : 1 ≤ (Sh.piece k).length := by
  have := Sh.piece_ne_nil k; rw [← List.length_pos_iff] at this; omega

lemma cat_len_lt {k k' : ℕ} (h : k < k') :
    (catUpTo Sh.piece k).length < (catUpTo Sh.piece k').length := by
  have h1 := (catUpTo_prefix Sh.piece (show k + 1 ≤ k' from h)).length_le
  rw [catUpTo_succ, List.length_append] at h1
  have := Sh.piece_len_pos k
  omega

lemma cat_len_le {k k' : ℕ} (h : k ≤ k') :
    (catUpTo Sh.piece k).length ≤ (catUpTo Sh.piece k').length :=
  (catUpTo_prefix Sh.piece h).length_le

lemma πr_lt {j : ℕ} (hj : j < Sh.nT) : Sh.πr j < Sh.ringL.length := by
  unfold πr ringL
  split_ifs with hl
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    exact Sh.cat_len_lt (by omega)
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    have := Sh.cat_len_le (show 2 * Sh.h + 5 - Sh.eIdx j ≤ 2 * Sh.h + 6 by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j by omega)
    omega

lemma πr_mono {j j' : ℕ} (hjj : j < j') (hj' : j' < Sh.nT) : Sh.πr j < Sh.πr j' := by
  unfold πr
  split_ifs with h1 h2 h2
  · have e1 := Sh.eIdx_left h1; have e2 := Sh.eIdx_left h2; have := Sh.bN_le
    exact Sh.cat_len_lt (by omega)
  · have e1 := Sh.eIdx_left h1
    have e2 := Sh.eIdx_right (j := j') (by omega) hj'
    have := Sh.cat_len_lt (show Sh.eIdx j < 2 * Sh.h + 4 - Sh.eIdx j' by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j' < 2 * Sh.h + 5 - Sh.eIdx j' by omega)
    omega
  · omega
  · have e1 := Sh.eIdx_right (j := j) (by omega) (by omega)
    have e2 := Sh.eIdx_right (j := j') (by omega) hj'
    have := Sh.cat_len_lt (show 2 * Sh.h + 5 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j' by omega)
    have := Sh.cat_len_lt (show 2 * Sh.h + 4 - Sh.eIdx j < 2 * Sh.h + 5 - Sh.eIdx j by omega)
    omega

lemma rr_πr {j : ℕ} (hj : j < Sh.nT) : Sh.rr (Sh.πr j) = Sh.spEnd j := by
  rw [Sh.rr_of_lt (Sh.πr_lt hj)]
  by_cases hl : j < Sh.nL
  · obtain ⟨-, hle⟩ := Sh.eIdx_left hl
    have hidx : Sh.πr j = (catUpTo Sh.piece (Sh.eIdx j)).length + 0 := by
      unfold πr; rw [if_pos hl]; rfl
    simp only [ringL, hidx]
    rw [getElem_catUpTo Sh.piece (show Sh.eIdx j < 2 * Sh.h + 6 by omega) (Sh.piece_len_pos _)]
    have hh := Sh.piece_head (Sh.eIdx j)
    rw [if_pos hle, List.head?_eq_getElem?] at hh
    have := (List.getElem?_eq_some_iff.1 hh).2
    rw [this]; unfold spEnd; rw [if_pos hl]
  · obtain ⟨-, h1, h2⟩ := Sh.eIdx_right (j := j) (by omega) hj
    set k := 2 * Sh.h + 4 - Sh.eIdx j with hk
    have hlen := Sh.piece_len_pos k
    have hidx : Sh.πr j = (catUpTo Sh.piece k).length + ((Sh.piece k).length - 1) := by
      unfold πr; rw [if_neg hl, show 2 * Sh.h + 5 - Sh.eIdx j = k + 1 by omega, catUpTo_succ,
        List.length_append]
      omega
    simp only [ringL, hidx]
    rw [getElem_catUpTo Sh.piece (show k < 2 * Sh.h + 6 by omega) (by omega)]
    have hl' := Sh.piece_last k
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      List.getLast?_eq_getElem?] at hl'
    have := (List.getElem?_eq_some_iff.1 hl').2
    rw [this]; unfold spEnd
    rw [if_neg hl, show 2 * Sh.h + 4 - k = Sh.eIdx j by omega]

 

 
def spE (u w : Rg.X) : Prop :=
  ∃ j, j < Sh.nT ∧ ∃ o, o < Sh.len j ∧
    ((u = Sh.sp j o ∧ w = Sh.sp j (o + 1)) ∨ (w = Sh.sp j o ∧ u = Sh.sp j (o + 1)))

 
def rgE (u w : Rg.X) : Prop :=
  ∃ i, (u = Sh.rr i ∧ w = Sh.rr (i + 1)) ∨ (w = Sh.rr i ∧ u = Sh.rr (i + 1))

 
def E (u w : Rg.X) : Prop := (u ∈ Sh.R ∧ w ∈ Sh.R ∧ Fr.adj u w) ∨ Sh.spE u w ∨ Sh.rgE u w

 
noncomputable def spokeSet : Finset Rg.X :=
  (Finset.range Sh.nT).biUnion fun j => (Finset.range (Sh.len j + 1)).image (Sh.sp j)

 
noncomputable def S : Finset Rg.X := Sh.R ∪ Sh.spokeSet ∪ Sh.ringL.toFinset

lemma sp_mem_S {j o : ℕ} (hj : j < Sh.nT) (ho : o ≤ Sh.len j) : Sh.sp j o ∈ Sh.S := by
  unfold S spokeSet
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact Or.inl (Or.inr ⟨j, hj, o, by omega, rfl⟩)

lemma rr_mem_S (i : ℕ) : Sh.rr i ∈ Sh.S := by
  unfold S; simp only [Finset.mem_union, List.mem_toFinset]; exact Or.inr (Sh.rr_mem i)

lemma R_sub_S {u : Rg.X} (hu : u ∈ Sh.R) : u ∈ Sh.S := by
  unfold S; simp only [Finset.mem_union]; exact Or.inl (Or.inl hu)

lemma E_symm {u w : Rg.X} (h : Sh.E u w) : Sh.E w u := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨j, hj, o, ho, h⟩ | ⟨i, h⟩
  · exact Or.inl ⟨h2, h1, Fr.adj_symm _ _ h3⟩
  · exact Or.inr (Or.inl ⟨j, hj, o, ho, h.symm⟩)
  · exact Or.inr (Or.inr ⟨i, h.symm⟩)

lemma E_adj {u w : Rg.X} (h : Sh.E u w) : Fr.adj u w := by
  rcases h with ⟨-, -, h3⟩ | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h3
  · exact Fr.rp_adj ho
  · exact Fr.adj_symm _ _ (Fr.rp_adj ho)
  · exact Sh.rr_adj i
  · exact Fr.adj_symm _ _ (Sh.rr_adj i)

lemma E_mem {u w : Rg.X} (h : Sh.E u w) : u ∈ Sh.S := by
  rcases h with ⟨h1, -, -⟩ | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Sh.R_sub_S h1
  · exact Sh.sp_mem_S hj ho.le
  · exact Sh.sp_mem_S hj ho
  · exact Sh.rr_mem_S i
  · exact Sh.rr_mem_S _

lemma E_R {u w : Rg.X} (hu : u ∈ Sh.R) (hw : w ∈ Sh.R) : Sh.E u w ↔ Fr.adj u w := by
  constructor
  · exact Sh.E_adj
  · intro h; exact Or.inl ⟨hu, hw, h⟩

lemma E_R_only {u w : Rg.X} (hu : u ∈ Sh.R) (hw : w ∈ Sh.R) (h : Sh.E u w) :
    u ∈ Sh.R ∧ w ∈ Sh.R ∧ Fr.adj u w := by
  rcases h with h | ⟨j, hj, o, ho, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · exact absurd ((Sh.sp_mem_R_iff hj).1 hw) (by omega)
  · exact absurd ((Sh.sp_mem_R_iff hj).1 hu) (by omega)
  · exact (Sh.ringL_disj_R (Sh.rr_mem i) hu).elim
  · exact (Sh.ringL_disj_R (Sh.rr_mem i) hw).elim

lemma rtg_E_symm {a b : Rg.X} (h : Relation.ReflTransGen Sh.E a b) :
    Relation.ReflTransGen Sh.E b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (Sh.E_symm hbc) ih

 
lemma reach_term0 {u : Rg.X} (hu : u ∈ Sh.S) : Relation.ReflTransGen Sh.E u (Sh.term 0) := by
  have h0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
  have hR : ∀ v ∈ Sh.R, Relation.ReflTransGen Sh.E v (Sh.term 0) := by
    intro v hv
    have hmono : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ Sh.R ∧ b ∈ Sh.R ∧ Fr.adj a b) a b →
        Relation.ReflTransGen Sh.E a b := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (Or.inl hab)
    exact hmono _ _ (Sh.conn v hv _ (Sh.term_mem_R h0))
  have hsp : ∀ j, j < Sh.nT → ∀ o, o ≤ Sh.len j → Relation.ReflTransGen Sh.E (Sh.sp j o) (Sh.term 0) := by
    intro j hj o ho
    induction o with
    | zero => rw [sp_zero]; exact hR _ (Sh.term_mem_R hj)
    | succ o ih =>
      exact Relation.ReflTransGen.head (Or.inr (Or.inl ⟨j, hj, o, by omega, Or.inr ⟨rfl, rfl⟩⟩))
        (ih (by omega))
  have hring : ∀ i, Relation.ReflTransGen Sh.E (Sh.rr 0) (Sh.rr i) := by
    intro i
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact ih.tail (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  have hring0 : Relation.ReflTransGen Sh.E (Sh.rr 0) (Sh.term 0) := by
    have := hring (Sh.πr 0)
    rw [Sh.rr_πr h0, ← sp_len] at this
    exact this.trans (hsp 0 h0 _ le_rfl)
  unfold S spokeSet at hu
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    List.mem_toFinset] at hu
  rcases hu with (hu | ⟨j, hj, o, ho, rfl⟩) | hu
  · exact hR u hu
  · exact hsp j hj o (by omega)
  · obtain ⟨i, rfl⟩ := (Sh.mem_ringL_iff u).1 hu
    exact (Sh.rtg_E_symm (hring i)).trans hring0

 
lemma exists_Q : ∃ Q : PGraph Rg.X, Q.verts = Sh.S ∧ ∀ u w, Q.adj u w ↔ Sh.E u w := by
  have h0 : (0 : ℕ) < Sh.nT := by have := Sh.hh; unfold nT; omega
  refine Fr.planar Sh.S Sh.E (fun u w h => Sh.E_adj h) (fun u w h => Sh.E_symm h)
    (fun u w h => Sh.E_mem h) (fun u hu w hw => ?_) ⟨Sh.sp 0 0, Sh.sp 0 1,
      Or.inr (Or.inl ⟨0, h0, 0, by have := Sh.len_pos 0; omega, Or.inl ⟨rfl, rfl⟩⟩)⟩
  exact (Sh.reach_term0 hu).trans (Sh.rtg_E_symm (Sh.reach_term0 hw))

end Shape

end GNW.Five
end Source_TorusFiveDiscBuild

section Source_TorusTightRows
open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 
theorem existsUnique_X (v : ℤ) : ∃! q : D × ℤ × ℤ, T.IsX q.1 q.2 ∧ T.lev q.1 q.2 = v :=
  T.existsUnique_X_pf v

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightRows
