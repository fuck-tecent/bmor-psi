import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part004
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part009
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part010
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingCylinder
open Equiv Function

namespace GNW.CMap


variable {D : Type*} [DecidableEq D] {M : CMap D}

 
lemma reach_of_face_eq [Finite D] (K : CMap D) {a b : D} (h : K.face a = K.face b) :
    Relation.ReflTransGen (fun x y => y = K.σ x ∨ y = K.α x) a b := by
  rw [face_eq_iff] at h
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)

 
theorem VFCurve.cut_isSphere [Fintype D] {n : ℕ} {S : M.VFCurve n} (hM : M.IsTorus)
    (hS : S.IsSimple) (hc : S.cut.Connected) : S.cut.IsSphere :=
  ⟨hc, by rw [VFCurve.cut_euler hS, hM.2]; norm_num⟩

namespace VFArc

variable {bL bR : M.Face} {m : ℕ} {A : M.VFArc bL bR m}

lemma inC_injective (hA : A.IsSimple) : Injective A.inC := fun i j h =>
  hA.1 (by simp only [vertex, h])

lemma outC_injective (hA : A.IsSimple) : Injective A.outC := fun i j h =>
  hA.1 (by rw [← vert_outC, ← vert_outC, h])

lemma inC_ne_outC (hA : A.IsSimple) (i j : Fin (m + 1)) : A.inC i ≠ A.outC j := by
  intro h
  by_cases hij : i = j
  · subst hij
    exact A.ne i h
  · exact hij (hA.1 (show M.vert (A.inC i) = A.vertex j by rw [h, vert_outC]))

theorem cut_σ_inC (hA : A.IsSimple) (i : Fin (m + 1)) : A.cut.σ (A.inC i) = M.σ (A.outC i) := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_left (List.nodup_finRange _) (inC_injective hA)
    (outC_injective hA) (inC_ne_outC hA) (List.mem_finRange i)]

theorem cut_σ_outC (hA : A.IsSimple) (i : Fin (m + 1)) : A.cut.σ (A.outC i) = M.σ (A.inC i) := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_right (List.nodup_finRange _) (inC_injective hA)
    (outC_injective hA) (inC_ne_outC hA) (List.mem_finRange i)]

lemma cut_σ_of_ne {z : D} (hz : ∀ i, z ≠ A.inC i ∧ z ≠ A.outC i) : A.cut.σ z = M.σ z := by
  rw [cut_σ, Perm.mul_apply, prod_map_swap_apply_of_forall_ne _ _ _ _ (fun i _ => hz i)]

lemma onFace_α_inC (i : Fin (m + 1)) : A.OnFace (M.α (A.inC i)) := by
  induction i using Fin.cases with
  | zero => exact Or.inl A.face_α_inC_zero
  | succ j => exact Or.inr (Or.inr ⟨j, A.face_α_inC_succ j⟩)

lemma onFace_α_outC (i : Fin (m + 1)) : A.OnFace (M.α (A.outC i)) := by
  induction i using Fin.lastCases with
  | last => exact Or.inr (Or.inl A.face_α_outC_last)
  | cast j => exact Or.inr (Or.inr ⟨j, A.face_α_outC_castSucc j⟩)

 
lemma cut_face_σ_inC_eq_outC [Fintype D] (hA : A.IsSimple) (i : Fin (m + 1)) :
    A.cut.face (A.cut.σ (A.inC i)) = A.cut.face (A.cut.σ (A.outC i)) := by
  rw [← face_α_eq_face_σ, ← face_α_eq_face_σ, cut_α,
    cut_face_eq_bnd hA (onFace_α_inC i), cut_face_eq_bnd hA (onFace_α_outC i)]

 
theorem cut_connected [Fintype D] (hM : M.Connected) (hA : A.IsSimple) : A.cut.Connected := by
  have step : ∀ x y, (y = M.σ x ∨ y = M.α x) →
      Relation.ReflTransGen (fun x y => y = A.cut.σ x ∨ y = A.cut.α x) x y := by
    rintro x y (rfl | rfl)
    · by_cases hx : ∃ i, x = A.inC i ∨ x = A.outC i
      · obtain ⟨i, rfl | rfl⟩ := hx
        · rw [← cut_σ_outC hA i]
          exact Relation.ReflTransGen.head (Or.inl rfl)
            (reach_of_face_eq _ (cut_face_σ_inC_eq_outC hA i))
        · rw [← cut_σ_inC hA i]
          exact Relation.ReflTransGen.head (Or.inl rfl)
            (reach_of_face_eq _ (cut_face_σ_inC_eq_outC hA i).symm)
      · push Not at hx
        exact Relation.ReflTransGen.single (Or.inl (cut_σ_of_ne hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  intro d e
  induction hM d e with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih => exact ih.trans (step _ _ hxy)

 
theorem cut_isSphere [Fintype D] (hM : M.IsSphere) (hA : A.IsSimple) : A.cut.IsSphere :=
  ⟨cut_connected hM.1 hA, by rw [cut_euler hA, hM.2]⟩

 
lemma pairsAtVertices (A : M.VFArc bL bR m) : M.PairsAtVertices A.pairs := by
  intro p hp
  simp only [pairs, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact A.same_vertex i

end VFArc

end GNW.CMap
end Source_EmbeddingCylinder

section Source_TorusCylDiscCyc
open Equiv Function


namespace GNW

variable {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α)

 
def HitB (z u v : α) : Prop := ∃ n : ℕ, (f ^ n) z = u ∧ ∀ k < n, (f ^ k) z ≠ v

variable {f}

theorem hitB_self (z v : α) : HitB f z z v := ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

lemma pow_succ_apply_eq_apply (n : ℕ) (z : α) : (f ^ (n + 1)) z = (f ^ n) (f z) := by
  rw [pow_succ, Perm.mul_apply]

 
lemma pow_mod_apply_of_pow_apply_eq {L : ℕ} {x : α} (hL : (f ^ L) x = x) (t : ℕ) :
    (f ^ (t % L)) x = (f ^ t) x := by
  have h1 : ((f ^ L) ^ (t / L)) x = x := Perm.pow_apply_eq_self_of_apply_eq_self hL _
  have e : (f ^ t) x = (f ^ (t % L)) (((f ^ L) ^ (t / L)) x) := by
    rw [← Perm.mul_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e, h1]

 
theorem hitB_step {z u v : α} (hu : z ≠ u) (hv : z ≠ v) : HitB f z u v ↔ HitB f (f z) u v := by
  constructor
  · rintro ⟨n, hn, hk⟩
    cases n with
    | zero => exact (hu (by simpa using hn)).elim
    | succ m =>
      refine ⟨m, by rw [← pow_succ_apply_eq_apply]; exact hn, fun k hk' => ?_⟩
      rw [← pow_succ_apply_eq_apply]
      exact hk (k + 1) (by omega)
  · rintro ⟨m, hm, hk⟩
    refine ⟨m + 1, by rw [pow_succ_apply_eq_apply]; exact hm, fun k hk' => ?_⟩
    cases k with
    | zero => simpa using hv
    | succ j =>
      rw [pow_succ_apply_eq_apply]
      exact hk j (by omega)

theorem hitB_trans {z a b c : α} (h1 : HitB f z a b) (h2 : HitB f z b c) : HitB f z a c := by
  obtain ⟨n1, h1a, h1b⟩ := h1
  obtain ⟨n2, h2b, h2c⟩ := h2
  refine ⟨n1, h1a, fun k hk => h2c k ?_⟩
  by_contra hcon
  exact h1b n2 (by omega) h2b

 
theorem hitB_after {a b : α} (h : f.SameCycle a b) : HitB f (f a) b a := by
  obtain ⟨m, hm, hk⟩ := CMap.exists_hit_after f h
  exact ⟨m, hm, fun k hk' => (hk k hk').1⟩

theorem hitB_total {z a b : α} (h : f.SameCycle z a) : HitB f z a b ∨ HitB f z b a := by
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 h
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f z a b ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact Or.inl ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exact Or.inr ⟨m, hm, fun k hk => (hmin k hk).1⟩

theorem hitB_antisymm {z a b : α} (hab : a ≠ b) (h : HitB f z a b) : ¬ HitB f z b a := by
  rintro ⟨n2, h2b, h2a⟩
  obtain ⟨n1, h1a, h1b⟩ := h
  rcases lt_trichotomy n1 n2 with hlt | heq | hgt
  · exact h2a n1 hlt h1a
  · subst heq
    exact hab (h1a.symm.trans h2b)
  · exact h1b n2 hgt h2b

 
theorem hitB_rotate {x y w : α} (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w)
    (hy : f.SameCycle x y) (hw : f.SameCycle x w) (h : HitB f (f x) y w) : HitB f (f y) w x := by
  obtain ⟨n, hn, hnw⟩ := h
  have hxy' : (f ^ (n + 1)) x = y := by rw [pow_succ_apply_eq_apply]; exact hn
  have hyw' : f.SameCycle (f y) w := (Perm.SameCycle.refl f y).apply_left.trans (hy.symm.trans hw)
  obtain ⟨t, ht⟩ := sameCycle_iff_nat.1 hyw'
  obtain ⟨m, hm, hmin⟩ := CMap.exists_first_hit f (f y) w x ⟨t, Or.inl ht⟩
  rcases hm with hm | hm
  · exact ⟨m, hm, fun k hk => (hmin k hk).2⟩
  · exfalso
    
    have hL : (f ^ ((m + 1) + (n + 1))) x = x := by
      rw [pow_add, Perm.mul_apply, hxy', pow_succ_apply_eq_apply, hm]
    have hnot : ∀ j < (m + 1) + (n + 1), (f ^ j) x ≠ w := by
      intro j hj
      by_cases hj1 : j ≤ n + 1
      · cases j with
        | zero => simpa using hxw
        | succ i =>
          rw [pow_succ_apply_eq_apply]
          by_cases hi : i < n
          · exact hnw i hi
          · have hin : i = n := by omega
            subst hin
            rw [hn]
            exact hyw
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + (n + 1 + 1) := ⟨j - (n + 1 + 1), by omega⟩
        rw [pow_add, Perm.mul_apply, pow_succ' f (n + 1), Perm.mul_apply, hxy']
        exact (hmin k (by omega)).1
    obtain ⟨s, hs⟩ := sameCycle_iff_nat.1 hw
    exact hnot (s % ((m + 1) + (n + 1))) (Nat.mod_lt _ (by omega))
      (by rw [pow_mod_apply_of_pow_apply_eq hL, hs])

 

theorem firstMark_of_hitB {T : α → Prop} {z u : α} (hzu : f.SameCycle z u)
    (h : ∀ v, T v → f.SameCycle z v → v ≠ u → HitB f z u v) :
    ∃ t : ℕ, (f ^ t) z = u ∧ ∀ k < t, ¬ T ((f ^ k) z) := by
  have hex : ∃ t : ℕ, (f ^ t) z = u := sameCycle_iff_nat.1 hzu
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk hT => ?_⟩
  have hne : (f ^ k) z ≠ u := Nat.find_min hex hk
  obtain ⟨n, hn, hnv⟩ := h _ hT (CMap.sameCycle_pow_apply f z k) hne
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
  exact hnv k (by omega) rfl

end GNW
end Source_TorusCylDiscCyc

section Source_TorusFoldCut
open Equiv Function

namespace GNW

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D]

 
theorem sum_smul_eq_neg_sum_pot (M' : CMap D) (ω : D → ℤ × ℤ) (hω : ∀ d, ω (M'.α d) = -ω d)
    (c : D → ℤ) (g : M'.Face → ℤ)
    (hg : ∀ e, g (M'.face (M'.α e)) = g (M'.face e) + (c e - c (M'.α e))) :
    ∑ d, c d • ω d = -∑ d, g (M'.face d) • ω d := by
  set X := ∑ d, c d • ω d with hX
  set Y := ∑ d, g (M'.face d) • ω d with hY
  have hcα : ∑ d, c (M'.α d) • ω d = -X := by
    rw [← Equiv.sum_comp M'.α (fun d => c (M'.α d) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hX]
  have hgα : ∑ d, g (M'.face (M'.α d)) • ω d = -Y := by
    rw [← Equiv.sum_comp M'.α (fun d => g (M'.face (M'.α d)) • ω d)]
    simp only [M'.α_α', hω, smul_neg, Finset.sum_neg_distrib, hY]
  have h1 : ∑ d, (c d - c (M'.α d)) • ω d = X + X := by
    simp only [sub_smul, Finset.sum_sub_distrib, hcα, ← hX, sub_neg_eq_add]
  have h2 : ∑ d, (c d - c (M'.α d)) • ω d = -Y - Y := by
    have e : ∀ d, (c d - c (M'.α d)) = g (M'.face (M'.α d)) - g (M'.face d) := fun d => by
      rw [hg]; ring
    simp only [e, sub_smul, Finset.sum_sub_distrib, hgα, ← hY]
  have h3 : X + X = -Y - Y := h1.symm.trans h2
  have h4 := congrArg Prod.fst h3
  have h5 := congrArg Prod.snd h3
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
    Prod.snd_neg] at h4 h5
  exact Prod.ext (by simp only [Prod.fst_neg]; linarith) (by simp only [Prod.snd_neg]; linarith)

namespace VFCurve

variable {M : CMap D} {n : ℕ} (S : M.VFCurve n)

 
theorem sum_pot_smul_ω_cut (τ : M.TorusCoords) (hS : S.IsSimple) (g : S.cut.Face → ℤ) :
    ∑ d, g (S.cut.face d) • τ.ω d =
      (g (S.cut.cornerFace (S.inC 0)) - g (S.cut.cornerFace (S.outC 0))) • τ.curveCls S := by
  obtain ⟨G, hG⟩ := τ.exists_facePotential
  set Hin := S.cut.cornerFace (S.inC 0) with hHin
  set Hout := S.cut.cornerFace (S.outC 0) with hHout
  have hsplit : ∀ d, τ.ω d = (G (S.cut.φ d) - G d) - (G (S.cut.φ d) - G (M.φ d)) := by
    intro d; rw [hG]; abel
  
  have htel : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    have : ∑ d, g (S.cut.face d) • G (S.cut.φ d) = ∑ d, g (S.cut.face d) • G d := by
      rw [← Equiv.sum_comp S.cut.φ (fun d => g (S.cut.face d) • G d)]
      simp only [S.cut.face_φ]
    rw [this, sub_self]
  
  set T1 : Finset D := Finset.univ.image fun i => M.α (S.inC i) with hT1
  set T2 : Finset D := Finset.univ.image fun i => M.α (S.outC i) with hT2
  have hinj1 : Injective fun i => M.α (S.inC i) :=
    fun i j h => inC_injective hS (M.α.injective h)
  have hinj2 : Injective fun i => M.α (S.outC i) :=
    fun i j h => outC_injective hS (M.α.injective h)
  have hdisj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
    exact inC_ne_outC hS i j (M.α.injective hj).symm
  have hzero : ∀ d ∉ T1 ∪ T2, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) = 0 := by
    intro d hd
    have hne : ∀ i, M.α d ≠ S.inC i ∧ M.α d ≠ S.outC i := by
      intro i
      constructor
      · intro h
        apply hd
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
      · intro h
        apply hd
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
        rw [← h, M.α_α']
    rw [cut_φ_of_ne hne, sub_self, smul_zero]
  have hface_in : ∀ i, S.cut.face (M.α (S.inC i)) = Hin := by
    intro i
    rw [hHin, ← cut_α S, ← cornerFace_eq, cut_cornerFace_inC hS i 0]
  have hface_out : ∀ i, S.cut.face (M.α (S.outC i)) = Hout := by
    intro i
    rw [hHout, ← cut_α S, ← cornerFace_eq, cut_cornerFace_outC hS i 0]
  have hcorr : ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) =
      (g Hin - g Hout) • ∑ i, (G (M.σ (S.outC i)) - G (M.σ (S.inC i))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (T1 ∪ T2)) (fun d _ hd => hzero d hd),
      Finset.sum_union hdisj, hT1, hT2, Finset.sum_image (fun i _ j _ h => hinj1 h),
      Finset.sum_image (fun i _ j _ h => hinj2 h)]
    simp only [hface_in, hface_out, cut_φ_α_inC hS, cut_φ_α_outC hS, M.φ_apply, M.α_α']
    try rw [Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul, ← neg_sub (G (M.σ (S.outC i))) (G (M.σ (S.inC i))), smul_neg]
    abel
  have hcls := τ.curveCls_eq_sumG' S hG
  calc ∑ d, g (S.cut.face d) • τ.ω d
      = ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G d) -
          ∑ d, g (S.cut.face d) • (G (S.cut.φ d) - G (M.φ d)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [← smul_sub, ← hsplit]
    _ = (g Hin - g Hout) • τ.curveCls S := by
        rw [htel, hcorr, zero_sub, hcls, ← smul_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [neg_sub]

 

theorem pairN_eq_of_cut_pot (τ : M.TorusCoords) (hS : S.IsSimple) (c : D → ℤ)
    (g : S.cut.Face → ℤ) (hg : ∀ e, g (S.cut.face (M.α e)) = g (S.cut.face e) + M.flowN c e) :
    τ.pairN c =
      (g (S.cut.cornerFace (S.outC 0)) - g (S.cut.cornerFace (S.inC 0))) • τ.curveCls S := by
  unfold TorusCoords.pairN
  rw [sum_smul_eq_neg_sum_pot S.cut τ.ω (fun d => τ.ω_α d) c g (fun e => hg e),
    sum_pot_smul_ω_cut S τ hS g, ← neg_smul, neg_sub]

end VFCurve

end CMap

end GNW
end Source_TorusFoldCut
