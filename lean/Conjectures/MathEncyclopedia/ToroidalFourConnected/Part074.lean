import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part035
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part069
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part070
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part071
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusSixArcArms
open Equiv Function


namespace GNW.CMap.TorusCoords

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords} {n : ℕ}
  {S : M.VFCurve n}

variable (τ S) in
 
structure Arm (φ : τ.SFace S → ℤ) (G : τ.SFace S → Prop) (F : τ.SFace S) where
  len : ℕ
  P : ℕ → τ.SFace S
  v : ℕ → D × ℤ × ℤ
  P0 : P 0 = F
  atL : ∀ i < len, τ.AtV S (P i) (v i)
  atR : ∀ i < len, τ.AtV S (P (i + 1)) (v i)
  val : ∀ i ≤ len, φ (P i) = φ F - i
  last : G (P len)

namespace Arm

variable {φ : τ.SFace S → ℤ} {G : τ.SFace S → Prop} {F : τ.SFace S}

 
lemma inStrip (A : τ.Arm S φ G F) (hF : τ.InStrip S F) : ∀ i ≤ A.len, τ.InStrip S (A.P i) := by
  intro i hi
  induction i with
  | zero => rw [A.P0]; exact hF
  | succ i ih =>
    have h := ih (by omega)
    by_cases he : A.P i = A.P (i + 1)
    · rw [← he]; exact h
    · exact InStrip.of_adj h ((A.atL i (by omega)).adj (A.atR i (by omega)) he)

 
lemma bound (A : τ.Arm S φ G F) (hF : τ.InStrip S F) {ψ : τ.SFace S → ℤ}
    (hψ : ∀ X Y u, τ.InStrip S X → τ.AtV S X u → τ.AtV S Y u → |ψ X - ψ Y| ≤ 1) :
    ∀ i ≤ A.len, |ψ (A.P i) - ψ F| ≤ i := by
  intro i hi
  induction i with
  | zero => simp [A.P0]
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hψ _ _ _ (A.inStrip hF i (by omega)) (A.atL i (by omega)) (A.atR i (by omega))
    rw [abs_sub_comm] at h2
    have h3 := abs_sub_le (ψ (A.P (i + 1))) (ψ (A.P i)) (ψ F)
    push_cast
    linarith

 
lemma trunc (A : τ.Arm S φ G F) {i : ℕ} (hi : i ≤ A.len) (hG : G (A.P i)) :
    ∃ A' : τ.Arm S φ G F, A'.len = i ∧ (∀ k ≤ i, A'.P k = A.P k) ∧ ∀ k < i, A'.v k = A.v k :=
  ⟨⟨i, A.P, A.v, A.P0, fun k hk => A.atL k (by omega), fun k hk => A.atR k (by omega),
    fun k hk => A.val k (by omega), hG⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

 
lemma replace (A : τ.Arm S φ G F) {i : ℕ} (hi : i < A.len) {Z : τ.SFace S}
    (hZ : τ.AtV S Z (A.v i)) (hZv : φ Z = φ F - (i + 1)) (hZG : G Z) :
    ∃ A' : τ.Arm S φ G F, A'.len = i + 1 ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k ≤ i, A'.v k = A.v k := by
  refine ⟨⟨i + 1, fun k => if k ≤ i then A.P k else Z, A.v, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_,
    fun _ _ => rfl⟩
  · show (if 0 ≤ i then A.P 0 else Z) = F
    rw [ite_eq_left (Nat.zero_le _), A.P0]
  · intro k hk
    show τ.AtV S (if k ≤ i then A.P k else Z) (A.v k)
    rw [ite_eq_left (by omega)]
    exact A.atL k (by omega)
  · intro k hk
    show τ.AtV S (if k + 1 ≤ i then A.P (k + 1) else Z) (A.v k)
    by_cases h : k + 1 ≤ i
    · rw [ite_eq_left h]
      exact A.atR k (by omega)
    · rw [ite_eq_right h]
      obtain rfl : k = i := by omega
      exact hZ
  · intro k hk
    show φ (if k ≤ i then A.P k else Z) = φ F - k
    by_cases h : k ≤ i
    · rw [ite_eq_left h]
      exact A.val k (by omega)
    · rw [ite_eq_right h, hZv]
      obtain rfl : k = i + 1 := by omega
      push_cast
      ring
  · show G (if i + 1 ≤ i then A.P (i + 1) else Z)
    rw [ite_eq_right (by omega)]
    exact hZG
  · intro k hk
    show (if k ≤ i then A.P k else Z) = A.P k
    rw [ite_eq_left hk]

 
lemma nil (hG : G F) : Nonempty (τ.Arm S φ G F) := by
  obtain ⟨p, -⟩ := τ.cover.face_surjective F.1
  refine ⟨⟨0, fun _ => F, fun _ => p, rfl, fun k hk => absurd hk (Nat.not_lt_zero k),
    fun k hk => absurd hk (Nat.not_lt_zero k), ?_, hG⟩⟩
  intro k hk
  obtain rfl : k = 0 := by omega
  simp

section Shift

variable (hS : S.IsSimple) (hF : τ.InStrip S F)
  (hsh : ∀ (X : τ.SFace S) (t : ℤ), τ.InStrip S X →
    φ (τ.sshift S (t • τ.curveCls S) X) = φ X + t * (n + 1))
  (hGsh : ∀ (X : τ.SFace S) (t : ℤ), G X → G (τ.sshift S (t • τ.curveCls S) X))
include hS hF hsh hGsh

 
lemma cut_face (A : τ.Arm S φ G F) {i j : ℕ} (hij : i < j) (hj : j ≤ A.len) {t : ℤ}
    (h : A.P j = τ.sshift S (t • τ.curveCls S) (A.P i)) :
    ∃ A' : τ.Arm S φ G F, A'.len + (j - i) = A.len ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k < i, A'.v k = A.v k := by
  have hPi := A.inStrip hF i (by omega)
  have hback : τ.sshift S ((-t) • τ.curveCls S) (A.P j) = A.P i := by
    rw [h, sshift_add, ← add_smul, add_neg_cancel, zero_smul, sshift_zero]
  have ht : t * ((n : ℤ) + 1) = (i : ℤ) - j := by
    have e1 := A.val j hj
    have e2 := A.val i (by omega)
    have e3 := hsh (A.P i) t hPi
    rw [← h] at e3
    linarith
  refine ⟨⟨A.len - (j - i),
    fun k => if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))),
    fun k => if k < i then A.v k else
      ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S),
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (if 0 < i then A.P 0 else τ.sshift S ((-t) • τ.curveCls S) (A.P (0 + (j - i)))) = F
    by_cases h0 : 0 < i
    · rw [ite_eq_left h0, A.P0]
    · rw [ite_eq_right h0]
      obtain rfl : i = 0 := by omega
      rw [show 0 + (j - 0) = j by omega, hback, A.P0]
  · intro k hk
    show τ.AtV S (if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))))
      (if k < i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases hk' : k < i
    · rw [ite_eq_left hk', ite_eq_left hk']
      exact A.atL k (by omega)
    · rw [ite_eq_right hk', ite_eq_right hk']
      exact (A.atL (k + (j - i)) (by omega)).translate _
  · intro k hk
    show τ.AtV S (if k + 1 < i then A.P (k + 1) else
        τ.sshift S ((-t) • τ.curveCls S) (A.P (k + 1 + (j - i))))
      (if k < i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases h1 : k + 1 < i
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact A.atR k (by omega)
    by_cases h2 : k < i
    · rw [ite_eq_right h1, ite_eq_left h2, show k + 1 + (j - i) = j by omega, hback]
      obtain rfl : i = k + 1 := by omega
      exact A.atR k (by omega)
    · rw [ite_eq_right h1, ite_eq_right h2]
      have := (A.atR (k + (j - i)) (by omega)).translate ((-t) • τ.curveCls S)
      rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
  · intro k hk
    show φ (if k < i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) =
      φ F - k
    by_cases hk' : k < i
    · rw [ite_eq_left hk']
      exact A.val k (by omega)
    · rw [ite_eq_right hk', hsh _ _ (A.inStrip hF _ (by omega)), A.val _ (by omega)]
      have e : ((k + (j - i) : ℕ) : ℤ) = k + j - i := by omega
      rw [e]
      linear_combination -ht
  · show G (if A.len - (j - i) < i then A.P (A.len - (j - i)) else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (A.len - (j - i) + (j - i))))
    rw [ite_eq_right (by omega), show A.len - (j - i) + (j - i) = A.len by omega]
    exact hGsh _ _ A.last
  · show A.len - (j - i) + (j - i) = A.len
    omega
  · intro k hk
    show (if k < i then A.P k else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) = A.P k
    by_cases hk' : k < i
    · rw [ite_eq_left hk']
    · rw [ite_eq_right hk']
      obtain rfl : k = i := by omega
      rw [show k + (j - k) = j by omega, hback]
  · intro k hk
    show (if k < i then A.v k else _) = A.v k
    rw [ite_eq_left hk]

 
lemma cut_vert (A : τ.Arm S φ G F)
    (hlip : ∀ X Y u, τ.InStrip S X → τ.AtV S X u → τ.AtV S Y u → |φ X - φ Y| ≤ 1)
    {i j : ℕ} (hij : i < j) (hj : j < A.len) {t : ℤ}
    (h : SameSV S ((A.v i).1, (A.v i).2 + t • τ.curveCls S) (A.v j)) :
    ∃ A' : τ.Arm S φ G F, A'.len + (j - i) = A.len ∧ (∀ k ≤ i, A'.P k = A.P k) ∧
      ∀ k ≤ i, A'.v k = A.v k := by
  have hs : SameSV S ((A.v j).1, (A.v j).2 + (-t) • τ.curveCls S) (A.v i) := by
    have h1 : (A.v i).2 + t • τ.curveCls S = (A.v j).2 := h.1
    refine ⟨?_, h.2.symm⟩
    show (A.v j).2 + (-t) • τ.curveCls S = (A.v i).2
    rw [← h1, neg_smul, add_neg_cancel_right]
  have hYj : τ.AtV S (τ.sshift S ((-t) • τ.curveCls S) (A.P j)) (A.v i) :=
    AtV.congr hs ((A.atL j hj).translate _)
  have hYj1 : τ.AtV S (τ.sshift S ((-t) • τ.curveCls S) (A.P (j + 1))) (A.v i) :=
    AtV.congr hs ((A.atR j hj).translate _)
  have ht : t * ((n : ℤ) + 1) = (i : ℤ) - j := by
    have e1 := hlip _ _ _ (A.inStrip hF i (by omega)) (A.atL i (by omega)) hYj1
    have e2 := hlip _ _ _ (A.inStrip hF (i + 1) (by omega)) (A.atR i (by omega)) hYj
    rw [hsh _ _ (A.inStrip hF (j + 1) (by omega)), A.val (j + 1) (by omega),
      A.val i (by omega)] at e1
    rw [hsh _ _ (A.inStrip hF j (by omega)), A.val j (by omega), A.val (i + 1) (by omega)] at e2
    rw [abs_le] at e1 e2
    push_cast at e1 e2
    obtain ⟨e1a, e1b⟩ := e1
    obtain ⟨e2a, e2b⟩ := e2
    linarith
  refine ⟨⟨A.len - (j - i),
    fun k => if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))),
    fun k => if k ≤ i then A.v k else
      ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S),
    ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (if 0 ≤ i then A.P 0 else τ.sshift S ((-t) • τ.curveCls S) (A.P (0 + (j - i)))) = F
    rw [ite_eq_left (Nat.zero_le _), A.P0]
  · intro k hk
    show τ.AtV S (if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i))))
      (if k ≤ i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases hk' : k ≤ i
    · rw [ite_eq_left hk', ite_eq_left hk']
      exact A.atL k (by omega)
    · rw [ite_eq_right hk', ite_eq_right hk']
      exact (A.atL (k + (j - i)) (by omega)).translate _
  · intro k hk
    show τ.AtV S (if k + 1 ≤ i then A.P (k + 1) else
        τ.sshift S ((-t) • τ.curveCls S) (A.P (k + 1 + (j - i))))
      (if k ≤ i then A.v k else
        ((A.v (k + (j - i))).1, (A.v (k + (j - i))).2 + (-t) • τ.curveCls S))
    by_cases h1 : k + 1 ≤ i
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact A.atR k (by omega)
    by_cases h2 : k ≤ i
    · rw [ite_eq_right h1, ite_eq_left h2]
      obtain rfl : k = i := by omega
      rw [show k + 1 + (j - k) = j + 1 by omega]
      exact hYj1
    · rw [ite_eq_right h1, ite_eq_right h2]
      have := (A.atR (k + (j - i)) (by omega)).translate ((-t) • τ.curveCls S)
      rwa [show k + (j - i) + 1 = k + 1 + (j - i) by omega] at this
  · intro k hk
    show φ (if k ≤ i then A.P k else τ.sshift S ((-t) • τ.curveCls S) (A.P (k + (j - i)))) =
      φ F - k
    by_cases hk' : k ≤ i
    · rw [ite_eq_left hk']
      exact A.val k (by omega)
    · rw [ite_eq_right hk', hsh _ _ (A.inStrip hF _ (by omega)), A.val _ (by omega)]
      have e : ((k + (j - i) : ℕ) : ℤ) = k + j - i := by omega
      rw [e]
      linear_combination -ht
  · show G (if A.len - (j - i) ≤ i then A.P (A.len - (j - i)) else
      τ.sshift S ((-t) • τ.curveCls S) (A.P (A.len - (j - i) + (j - i))))
    rw [ite_eq_right (by omega), show A.len - (j - i) + (j - i) = A.len by omega]
    exact hGsh _ _ A.last
  · show A.len - (j - i) + (j - i) = A.len
    omega
  · intro k hk
    show (if k ≤ i then A.P k else _) = A.P k
    rw [ite_eq_left hk]
  · intro k hk
    show (if k ≤ i then A.v k else _) = A.v k
    rw [ite_eq_left hk]

end Shift

 
lemma cons {X₁ : τ.SFace S} (A : τ.Arm S φ G X₁) {u : D × ℤ × ℤ} (hFu : τ.AtV S F u)
    (hXu : τ.AtV S X₁ u) (hv : φ X₁ = φ F - 1) :
    ∃ A' : τ.Arm S φ G F, A'.len = A.len + 1 ∧ A'.v 0 = u ∧ A'.P 1 = X₁ := by
  refine ⟨⟨A.len + 1, fun k => if k = 0 then F else A.P (k - 1),
    fun k => if k = 0 then u else A.v (k - 1), ite_eq_left rfl, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro k hk
    show τ.AtV S (if k = 0 then F else A.P (k - 1)) (if k = 0 then u else A.v (k - 1))
    rcases k with _ | k
    · simpa using hFu
    · simpa using A.atL k (by omega)
  · intro k hk
    show τ.AtV S (if k + 1 = 0 then F else A.P (k + 1 - 1)) (if k = 0 then u else A.v (k - 1))
    rcases k with _ | k
    · simpa [A.P0] using hXu
    · simpa using A.atR k (by omega)
  · intro k hk
    show φ (if k = 0 then F else A.P (k - 1)) = φ F - k
    rcases k with _ | k
    · simp
    · have e : (if k + 1 = 0 then F else A.P (k + 1 - 1)) = A.P k := by simp
      rw [e, A.val k (by omega), hv]
      push_cast
      ring
  · show G (if A.len + 1 = 0 then F else A.P (A.len + 1 - 1))
    simpa using A.last
  · show (if 0 = 0 then u else A.v (0 - 1)) = u
    exact ite_eq_left rfl
  · show (if 1 = 0 then F else A.P (1 - 1)) = X₁
    simp [A.P0]

end Arm

 

section MArm

variable {a : ℤ → ℤ} {G : ℤ → τ.SFace S} (hG : ∀ k, τ.InStrip S (G k)) {χ : τ.cover.Face → ℤ}
  (hχ : τ.SLip S χ) (hχG : ∀ k, χ (G k).1 = a k)
include hG hχ hχG

 
lemma exists_mdistArm_aux (d : ℕ) : ∀ (X : τ.SFace S) (k : ℤ), τ.InStrip S X →
    τ.mdist S a G X = a k + τ.sdist S (G k) X → τ.sdist S (G k) X = d →
    Nonempty (τ.Arm S (τ.mdist S a G) (fun Z => ∃ k, Z = G k) X) := by
  induction d with
  | zero =>
    intro X k hX _ hd
    have e : G k = X := ((hG k).symm.trans hX).dist_eq_zero_iff.1 hd
    exact Arm.nil ⟨k, e.symm⟩
  | succ d ih =>
    intro X k hX hk hd
    have hne : X ≠ G k := by
      rintro rfl
      simp [sdist] at hd
    obtain ⟨p, hp⟩ := (hX.symm.trans (hG k)).exists_walk_length_eq_dist
    obtain ⟨Y, hXY, p', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
    have hY := InStrip.of_adj hX hXY
    have h1 := (mdist_spec hG hχ hχG hY).2 k
    have h2 : τ.sdist S (G k) Y ≤ p'.length := by
      unfold sdist
      rw [SimpleGraph.dist_comm]
      exact SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    have h3 : τ.sdist S (G k) X = p'.length + 1 := by
      unfold sdist
      rw [SimpleGraph.dist_comm, ← hp]
    have hl := (abs_le.1 (mdist_lip hG hχ hχG hX hXY)).2
    rw [hk, hd] at hl
    push_cast at hl
    have hdY : τ.sdist S (G k) Y = d := by
      have e1 : p'.length = d := by omega
      have e2 : (d : ℤ) ≤ τ.sdist S (G k) Y := by linarith
      omega
    have hkY : τ.mdist S a G Y = a k + τ.sdist S (G k) Y := by
      rw [hdY] at h1 ⊢
      linarith
    obtain ⟨A⟩ := ih Y k hY hkY hdY
    obtain ⟨u, hXu, hYu⟩ := exists_atV_of_adj hXY
    have hv : τ.mdist S a G Y = τ.mdist S a G X - 1 := by
      rw [hkY, hk, hdY, hd]
      push_cast
      ring
    obtain ⟨A', -⟩ := A.cons hXu hYu hv
    exact ⟨A'⟩

 
theorem exists_mdistArm {X : τ.SFace S} (hX : τ.InStrip S X) :
    Nonempty (τ.Arm S (τ.mdist S a G) (fun Z => ∃ k, Z = G k) X) := by
  obtain ⟨⟨k, hk⟩, -⟩ := mdist_spec hG hχ hχG hX
  exact exists_mdistArm_aux hG hχ hχG _ X k hX hk rfl

end MArm

namespace SixData

variable {E : SixData τ}

namespace ArcCtx

variable (C : E.ArcCtx)
include C

 
theorem exists_fArm {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    Nonempty (τ.Arm E.S (τ.fL E.S) (fun Z => ∃ k, Z = τ.lGap E.S k) X) :=
  exists_mdistArm (a := fun k => k) (inStrip_lGap E.hS) C.q_lip C.hQL hX

 
theorem exists_gArm {X : τ.SFace E.S} (hX : τ.InStrip E.S X) :
    Nonempty (τ.Arm E.S (τ.gR E.S E.a) (fun Z => ∃ k, Z = τ.rGap E.S E.a k) X) :=
  exists_mdistArm (a := fun k => k + 1) C.hR0 (strip_sLip_add_one E.hS C.hR0 C.φ_lip C.φR)
    (strip_rGap_add_one E.hS C.hR0 C.φ_lip C.φR) hX

end ArcCtx

end SixData

end GNW.CMap.TorusCoords
end Source_TorusSixArcArms

section Source_TorusFiveShortWalk
open Equiv Function


namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}

 

lemma fs_cover_phi_zpow {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) :
    ∀ (i : ℤ) (d : D) (z : ℤ × ℤ),
      (τ.cover.φ ^ i) (d, z) = ((M.φ ^ i) d, z + (G ((M.φ ^ i) d) - G d)) := by
  intro i
  induction i using Int.induction_on with
  | zero => intro d z; simp
  | succ i ih =>
    intro d z
    rw [zpow_add_one, Perm.mul_apply, cover_φ_apply, ih, zpow_add_one, Perm.mul_apply, hG]
    refine Prod.ext rfl ?_
    simp only
    abel
  | pred i ih =>
    intro d z
    have hinv : (τ.cover.φ)⁻¹ (d, z) = (M.φ⁻¹ d, z - τ.ω (M.φ⁻¹ d)) := by
      rw [Perm.inv_eq_iff_eq, cover_φ_apply]
      refine Prod.ext ?_ ?_
      · exact (Equiv.apply_symm_apply M.φ d).symm
      · show z = z - τ.ω (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d); abel
    rw [zpow_sub_one, Perm.mul_apply, hinv, ih, zpow_sub_one, Perm.mul_apply]
    have hG' : G d = G (M.φ⁻¹ d) + τ.ω (M.φ⁻¹ d) := by
      have h0 := hG (M.φ⁻¹ d)
      rwa [show M.φ (M.φ⁻¹ d) = d from Equiv.apply_symm_apply M.φ d] at h0
    refine Prod.ext rfl ?_
    simp only
    rw [hG']
    abel

lemma fs_cover_face_eq {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {d d' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.face (d, z) = τ.cover.face (d', z')) :
    M.face d = M.face d' ∧ z - G d = z' - G d' := by
  obtain ⟨i, hi⟩ := ((τ.cover.face_eq_iff _ _).1 h)
  rw [fs_cover_phi_zpow hG] at hi
  have h1 : (M.φ ^ i) d = d' := congrArg Prod.fst hi
  have h2 : z + (G ((M.φ ^ i) d) - G d) = z' := congrArg Prod.snd hi
  refine ⟨(M.face_eq_iff _ _).2 ⟨i, h1⟩, ?_⟩
  rw [← h2, h1]
  abel

lemma fs_hs_of_cornerFace {G : D → ℤ × ℤ} (hG : ∀ d, G (M.φ d) = G d + τ.ω d) {c c' : D}
    {z z' : ℤ × ℤ} (h : τ.cover.cornerFace (c, z) = τ.cover.cornerFace (c', z')) :
    FsHs M G c z c' z' :=
  fs_cover_face_eq hG h

lemma FsHs.symm {G : D → ℤ × ℤ} {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M G c z c' z') :
    FsHs M G c' z' c z := ⟨h.1.symm, h.2.symm⟩

lemma FsHs.trans {G : D → ℤ × ℤ} {c c' c'' : D} {z z' z'' : ℤ × ℤ} (h : FsHs M G c z c' z')
    (h' : FsHs M G c' z' c'' z'') : FsHs M G c z c'' z'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma FsHs.H_eq (U : τ.TightSetup) {c c' : D} {z z' : ℤ × ℤ} (h : FsHs M U.G c z c' z') :
    U.H (c, z) = U.H (c', z') :=
  U.H_face c z c' z' h.1 h.2

 

variable {n : ℕ} {S : M.VFCurve n}

lemma fs_sAt_corner {X : τ.SFace S} {p : D × ℤ × ℤ} (h : τ.SAt S X p) :
    ∃ c, M.vert c = M.vert p.1 ∧ X.1 = τ.cover.cornerFace (c, p.2) := by
  rcases h with rfl | rfl
  · refine ⟨M.σ.symm p.1, ?_, ?_⟩
    · have := M.vert_σ (M.σ.symm p.1)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · show τ.cover.face p = τ.cover.face (τ.cover.σ (M.σ.symm p.1, p.2))
      rw [cover_σ_apply, Equiv.apply_symm_apply]
  · exact ⟨p.1, rfl, (τ.cover.cornerFace_eq p).symm⟩

lemma fs_sameSV_vert {p q : D × ℤ × ℤ} (h : SameSV S p q) : M.vert p.1 = M.vert q.1 :=
  VFCurve.vert_eq_of_cut_vert_eq ((S.cut.vert_eq_iff _ _).2 h.2)

lemma fs_lGap_fst (k : ℤ) :
    (τ.lGap S k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k) :=
  (τ.cover.cornerFace_eq _).symm

lemma fs_rGap_fst (T : ℤ × ℤ) (k : ℤ) :
    (τ.rGap S T k).1 = τ.cover.cornerFace (S.outC (sIdx n k), τ.sPos S k + T) := rfl

 

lemma fs_sPos_zero : τ.sPos S 0 = 0 := by
  simp [TorusCoords.sPos]

lemma fs_sPos_succ (k : ℤ) : τ.sPos S (k + 1) = τ.sPos S k + τ.segDisp S (sIdx n k) := by
  have hNpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  obtain ⟨a, q, ha0, haN, hdec, hka, hkq⟩ : ∃ a q : ℤ, 0 ≤ a ∧ a < (n : ℤ) + 1 ∧
      k = a + q * ((n : ℤ) + 1) ∧ k % ((n : ℤ) + 1) = a ∧ k / ((n : ℤ) + 1) = q :=
    ⟨k % ((n : ℤ) + 1), k / ((n : ℤ) + 1), Int.emod_nonneg _ hNpos.ne',
      Int.emod_lt_of_pos _ hNpos,
      by have := Int.emod_add_mul_ediv k ((n : ℤ) + 1)
         linarith [mul_comm ((n : ℤ) + 1) (k / ((n : ℤ) + 1))], rfl, rfl⟩
  have hidx : sIdx n k = sIdx n (a.toNat : ℤ) := by
    apply Fin.ext
    simp only [sIdx]
    rw [hka, Int.toNat_of_nonneg ha0, Int.emod_eq_of_lt ha0 haN]
  unfold TorusCoords.sPos
  rw [hka, hkq]
  by_cases hlast : a + 1 < (n : ℤ) + 1
  · have e1 : (k + 1) % ((n : ℤ) + 1) = a + 1 := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) hlast]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q := by
      rw [show k + 1 = (a + 1) + q * ((n : ℤ) + 1) by linarith,
        Int.add_mul_ediv_right _ _ hNpos.ne', Int.ediv_eq_zero_of_lt (by omega) hlast, zero_add]
    rw [e1, e2, show (a + 1).toNat = a.toNat + 1 by omega, Finset.sum_range_succ, hidx, add_assoc]
  · have e1 : (k + 1) % ((n : ℤ) + 1) = 0 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_emod_left]
    have e2 : (k + 1) / ((n : ℤ) + 1) = q + 1 := by
      rw [show k + 1 = (q + 1) * ((n : ℤ) + 1) by rw [add_mul, one_mul]; linarith,
        Int.mul_ediv_cancel _ hNpos.ne']
    rw [e1, e2, show (0 : ℤ).toNat = 0 from rfl, Finset.sum_range_zero, add_zero, add_smul,
      one_smul, add_assoc, hidx]
    congr 1
    have hat : a.toNat = n := by omega
    rw [hat, ← Finset.sum_range_succ (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ))) n,
      Finset.sum_range (fun i : ℕ => τ.segDisp S (sIdx n (i : ℤ)))]
    show ∑ i, τ.segDisp S i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply Fin.ext
    simp only [sIdx]
    rw [Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
    simp

lemma FsLift.pos_eq_sPos {U : τ.TightSetup} (Λ : U.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r) :
    ∀ r, Λ.pos r = τ.sPos S r + Λ.pos 0 := by
  intro r
  induction r using Int.induction_on with
  | zero => rw [fs_sPos_zero, zero_add]
  | succ i ih => rw [Λ.pos_succ, fs_sPos_succ, ih, hidx]; abel
  | pred i ih =>
    have h1 := Λ.pos_succ (-(i : ℤ) - 1)
    have h2 := fs_sPos_succ (τ := τ) (S := S) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2, hidx] at h1
    set x := -(i : ℤ) - 1
    set sg := τ.segDisp S (sIdx n x)
    calc Λ.pos x = (Λ.pos x + sg) - sg := by abel
      _ = (τ.sPos S x + sg + Λ.pos 0) - sg := by rw [h1]
      _ = τ.sPos S x + Λ.pos 0 := by abel

 

variable (St : τ.TightSetup)

 
theorem fs_barrier_of_walk (hspan : ∀ v : M.Vertex, ∃ d ∈ St.A, M.vert d = v)
    (Λ : St.FsLift S) (hidx : ∀ r, Λ.idx r = sIdx n r)
    (hHo : ∀ r, St.H (S.outC (Λ.idx r), Λ.pos r) = r + 1)
    (T : ℤ × ℤ) {u v : ℤ} (hvu : v < u) (hlen : u - v < det (τ.cls St.A) (St.Y - T))
    (p : (τ.stripGraph S).Walk (τ.lGap S u) (τ.rGap S T (v - det (τ.cls St.A) T)))
    (hp : (p.length : ℤ) ≤ u - v) :
    ∃ Br : St.FsBarrier S Λ T, Br.u = u ∧ Br.v = v := by
  classical
  set z₀ := Λ.pos 0 with hz₀
  have hpos : ∀ r, Λ.pos r = τ.sPos S r + z₀ := Λ.pos_eq_sPos hidx
  set L := p.length with hL
  
  have hstep : ∀ t : ℕ, ∃ (z : ℤ × ℤ) (c c' : D), t < L →
      M.vert c = M.vert c' ∧ (p.getVert t).1 = τ.cover.cornerFace (c, z) ∧
        (p.getVert (t + 1)).1 = τ.cover.cornerFace (c', z) := by
    intro t
    by_cases ht : t < L
    · obtain ⟨-, q₁, q₂, hsv, hX, hY⟩ := p.adj_getVert_succ ht
      obtain ⟨c, hc, hcX⟩ := fs_sAt_corner hX
      obtain ⟨c', hc', hcY⟩ := fs_sAt_corner hY
      refine ⟨q₁.2, c, c', fun _ => ⟨?_, hcX, ?_⟩⟩
      · rw [hc, hc', fs_sameSV_vert hsv]
      · rw [hcY, hsv.1]
    · exact ⟨0, S.inC 0, S.inC 0, fun h => absurd h ht⟩
  choose z c c' hzc using hstep
  
  have hHsh : ∀ (d : D) (x : ℤ × ℤ), St.H (d, x + z₀) = St.H (d, x) + det (τ.cls St.A) z₀ :=
    fun d x => St.H_shift d x z₀
  set c₀ := det (τ.cls St.A) z₀ with hc₀
  
  have hstart : ∀ (d : D) (x : ℤ × ℤ), (p.getVert 0).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = u + 1 - c₀ := by
    intro d x h
    rw [p.getVert_zero, fs_lGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo u
    rw [hpos u, hidx u, hHsh] at e
    linarith
  have hend : ∀ (d : D) (x : ℤ × ℤ), (p.getVert L).1 = τ.cover.cornerFace (d, x) →
      St.H (d, x) = v + 1 - c₀ := by
    intro d x h
    rw [hL, p.getVert_length, fs_rGap_fst] at h
    have hh := (fs_hs_of_cornerFace St.hG h).H_eq St
    rw [← hh]
    have e := hHo (v - det (τ.cls St.A) T)
    rw [hpos (v - det (τ.cls St.A) T), hidx (v - det (τ.cls St.A) T), hHsh] at e
    rw [St.H_shift]
    linarith
  
  have hvert : ∀ t, t < L → St.H (c' t, z t) ≤ St.H (c t, z t) + 1 ∧
      St.H (c t, z t) ≤ St.H (c' t, z t) + 1 := by
    intro t ht
    obtain ⟨o, ho, hov⟩ := hspan (M.vert (c t))
    have h1 := St.H_bound ho hov.symm (z t)
    have h2 := St.H_bound ho (((hzc t ht).1).symm.trans hov.symm) (z t)
    omega
  
  have hlink : ∀ t, t + 1 < L → FsHs M St.G (c' t) (z t) (c (t + 1)) (z (t + 1)) := by
    intro t ht
    exact fs_hs_of_cornerFace St.hG (((hzc t (by omega)).2.2).symm.trans (hzc (t + 1) ht).2.1)
  
  have hL1 : 1 ≤ L := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    have hX : (p.getVert L).1 = τ.cover.cornerFace (S.outC (sIdx n u), τ.sPos S u) := by
      rw [hL, h0', p.getVert_zero, fs_lGap_fst]
    have h1 := hstart _ _ (by rw [p.getVert_zero, fs_lGap_fst])
    have h2 := hend _ _ hX
    omega
  have hfwd : ∀ t, t < L → u + 1 - t - c₀ ≤ St.H (c t, z t) := by
    intro t
    induction t with
    | zero => intro _; have := hstart _ _ (hzc 0 (by omega)).2.1; push_cast; omega
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := (hvert t (by omega)).2
      have h3 := (hlink t ht).H_eq St
      push_cast at h1 ⊢
      omega
  have hlast : St.H (c' (L - 1), z (L - 1)) = v + 1 - c₀ := by
    apply hend
    have := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega] at this
    exact this
  have hp' : (L : ℤ) ≤ u - v := hp
  have hLeq : (L : ℤ) = u - v := by
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have h1 := hfwd L' (by omega)
    have h2 := (hvert L' (by omega)).2
    have h3 : St.H (c' L', z L') = v + 1 - c₀ := by
      rw [show L' = L - 1 by omega]; exact hlast
    have h4 : (L : ℤ) = (L' : ℤ) + 1 := by exact_mod_cast hL'
    omega
  have hbwd : ∀ s, s < L → St.H (c (L - 1 - s), z (L - 1 - s)) ≤ v + 2 + s - c₀ ∧
      St.H (c' (L - 1 - s), z (L - 1 - s)) ≤ v + 1 + s - c₀ := by
    intro s
    induction s with
    | zero =>
      intro _
      have h2 := (hvert (L - 1) (by omega)).2
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      exact ⟨by omega, by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨h1a, h1b⟩ := ih (by omega)
      have h3 := (hlink (L - 1 - (s + 1)) (by omega)).H_eq St
      rw [show L - 1 - (s + 1) + 1 = L - 1 - s by omega] at h3
      have h2 := (hvert (L - 1 - (s + 1)) (by omega)).2
      push_cast
      constructor <;> omega
  have hH : ∀ t, t < L → St.H (c t, z t) = u + 1 - t - c₀ ∧
      St.H (c' t, z t) = u - t - c₀ := by
    intro t ht
    have h1 := hfwd t ht
    have h2 := hbwd (L - 1 - t) (by omega)
    rw [show L - 1 - (L - 1 - t) = t by omega] at h2
    have h3 := (hvert t ht).1
    have h4 := (hvert t ht).2
    have : ((L - 1 - t : ℕ) : ℤ) = (L : ℤ) - 1 - t := by omega
    rw [this] at h2
    constructor <;> omega
  
  let aO : D → D := fun d => Classical.choose (hspan (M.vert d))
  have haO : ∀ d, aO d ∈ St.A ∧ M.vert (aO d) = M.vert d := fun d =>
    Classical.choose_spec (hspan (M.vert d))
  let ti : ℤ → ℕ := fun r => (u - r).toNat
  have hti : ∀ r, v < r → r ≤ u → ti r < L ∧ ((ti r : ℕ) : ℤ) = u - r := by
    intro r h1 h2
    exact ⟨by simp only [ti]; omega, by simp only [ti]; omega⟩
  refine ⟨{
    u := u
    v := v
    hvu := hvu
    hlen := hlen
    w := fun r => aO (c (ti r))
    wz := fun r => z (ti r) + z₀
    cl := fun r => c' (ti r)
    ch := fun r => c (ti r)
    w_mem := fun r _ _ => (haO _).1
    w_row := fun r h1 h2 => ?_
    cl_vert := fun r h1 h2 => ?_
    ch_vert := fun r h1 h2 => (haO _).2.symm
    ne := fun r h1 h2 => ?_
    link := fun r h1 h2 => ?_
    top := ?_
    bot := ?_ }, rfl, rfl⟩
  · 
    obtain ⟨ht, htv⟩ := hti r h1 h2
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have b1 := St.H_bound (haO (c (ti r))).1 (haO (c (ti r))).2.symm (z (ti r) + z₀)
    have b2 := St.H_bound (haO (c (ti r))).1
      (((hzc (ti r) ht).1).symm.trans (haO (c (ti r))).2.symm) (z (ti r) + z₀)
    rw [hHsh] at b1 b2
    show St.lev (aO (c (ti r))) (z (ti r) + z₀) = r
    omega
  · obtain ⟨ht, -⟩ := hti r h1 h2
    exact ((hzc (ti r) ht).1.symm).trans (haO _).2.symm
  · obtain ⟨ht, -⟩ := hti r h1 h2
    intro hcc
    obtain ⟨hA, hB⟩ := hH (ti r) ht
    have hcc' : c' (ti r) = c (ti r) := hcc
    rw [hcc'] at hB
    omega
  · obtain ⟨ht, htv⟩ := hti r h1 (by omega)
    obtain ⟨ht', htv'⟩ := hti (r + 1) (by omega) h2
    have e : ti r = ti (r + 1) + 1 := by omega
    have h := hlink (ti (r + 1)) (by omega)
    rw [← e] at h
    exact (h.symm.shift z₀)
  · 
    obtain ⟨ht, htv⟩ := hti u hvu le_rfl
    have e0 : ti u = 0 := by simp only [ti]; omega
    show FsHs M St.G (c (ti u)) (z (ti u) + z₀) (S.inC (Λ.idx (u + 1))) (Λ.pos (u + 1))
    rw [e0]
    have h1 : FsHs M St.G (c 0) (z 0) (S.outC (sIdx n u)) (τ.sPos S u) := by
      have := (hzc 0 (by omega)).2.1
      rw [p.getVert_zero, fs_lGap_fst] at this
      exact fs_hs_of_cornerFace St.hG this.symm
    have h2 := h1.shift z₀
    rw [← hpos u, ← hidx u] at h2
    exact h2.trans (Λ.hs u)
  · 
    obtain ⟨ht, htv⟩ := hti (v + 1) (by omega) (by omega)
    have e0 : ti (v + 1) = L - 1 := by simp only [ti]; omega
    show FsHs M St.G (S.outC (Λ.idx (v - det (τ.cls St.A) T))) (Λ.pos (v - det (τ.cls St.A) T) + T) (c' (ti (v + 1)))
      (z (ti (v + 1)) + z₀)
    rw [e0]
    have h1 := (hzc (L - 1) (by omega)).2.2
    rw [show L - 1 + 1 = L by omega, p.getVert_length, fs_rGap_fst] at h1
    have h2 := (fs_hs_of_cornerFace St.hG h1).shift z₀
    rw [hidx, hpos]
    rw [show τ.sPos S (v - det (τ.cls St.A) T) + z₀ + T = τ.sPos S (v - det (τ.cls St.A) T) + T + z₀ by abel]
    exact h2

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusFiveShortWalk

section Source_DiscLemma1Aux
open Classical

namespace GNW

 
lemma Pairing.ext' {n : ℕ} {P Q : Pairing n} (h : ∀ i, P.π i = Q.π i) : P = Q := by
  obtain ⟨π, hπ⟩ := P
  obtain ⟨π', hπ'⟩ := Q
  have : π = π' := funext h
  subst this
  rfl

namespace PDisc

variable {V : Type*}

 
def Lemma1At (V : Type*) (n : ℕ) : Prop :=
  ∀ (D : PDisc V n) (P : Pairing n), P.NonCrossing → P.leaves.card ≤ 3 → D.Linkage P →
    ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves

 
def Lemma1AtFree (V : Type*) (n : ℕ) : Prop :=
  ∀ (D : PDisc V n) (P : Pairing n), D.NoFree → P.NonCrossing → P.leaves.card ≤ 3 →
    D.Linkage P → ∃ L' : D.Linkage P, L'.IsTutte ∧ L'.CtrlLeaves

variable {n : ℕ}

 
noncomputable def inner (D : PDisc V n) : PGraph V := D.Γ.deleteVerts {D.ω}

lemma mem_inner_verts (D : PDisc V n) {x : V} : x ∈ D.inner.verts ↔ x ∈ D.Γ.verts ∧ x ≠ D.ω := by
  show x ∈ D.Γ.verts \ {D.ω} ↔ _
  rw [Finset.mem_sdiff, Finset.mem_singleton]

lemma inner_inducedIn (D : PDisc V n) : D.inner.InducedIn D.Γ :=
  PGraph.inducedIn_deleteVerts D.Γ {D.ω}

 
lemma comp_att_inner (D : PDisc V n) {S : Finset V} (hωS : D.ω ∈ S) (ht : ∀ i, D.t i ∈ S)
    (u : V) : D.Γ.comp S u = D.inner.comp S u ∧ D.Γ.att S u = D.inner.att S u := by
  by_cases hu : u ∈ D.inner.verts
  · have hcomp : ∀ w ∈ D.Γ.comp S u, w ∈ D.inner.verts := by
      intro w hw
      rw [D.mem_inner_verts]
      exact ⟨D.Γ.mem_verts_of_mem_comp hw, fun h => D.Γ.not_mem_of_mem_comp hw (h ▸ hωS)⟩
    obtain ⟨h1, h2⟩ := D.inner_inducedIn.comp_att_eq hu hcomp
    refine ⟨h1.symm, ?_⟩
    rw [h2]
    symm
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨-, w, hw, hwp⟩ := (D.Γ.mem_att).1 hp
    rw [D.mem_inner_verts]
    refine ⟨D.Γ.adj_mem' hwp, ?_⟩
    rintro rfl
    obtain ⟨i, hi⟩ := D.t_all w (D.Γ.adj_symm hwp)
    exact D.Γ.not_mem_of_mem_comp hw (hi ▸ ht i)
  · have h1 : u ∉ D.Γ.verts \ S := by
      intro h
      rw [Finset.mem_sdiff] at h
      apply hu
      rw [D.mem_inner_verts]
      exact ⟨h.1, fun e => h.2 (e ▸ hωS)⟩
    have h2 : u ∉ D.inner.verts \ S := fun h => hu (Finset.mem_sdiff.1 h).1
    rw [D.Γ.comp_eq_empty h1, D.Γ.att_eq_empty h1, D.inner.comp_eq_empty h2,
      D.inner.att_eq_empty h2]
    exact ⟨rfl, rfl⟩

 
private lemma merged_around_ω (D : PDisc V n) (SD : D.Γ.SubData) (hK : ∀ v, ¬ SD.K D.ω v)
    (i : Fin n) (d : ℕ) :
    D.Γ.Merged SD (D.t i) D.ω (D.tN (Fin.pos i) (i.val + d)) D.ω := by
  induction d with
  | zero => rw [Nat.add_zero, D.tN_val]; exact PGraph.Merged.base
  | succ d ih =>
    have h1 := PGraph.Merged.step ih
    rw [D.rot_tN] at h1
    rw [← Nat.add_assoc]
    exact PGraph.Merged.cross h1 (hK _)

 

lemma seg_onFace_inner (D : PDisc V n) (i : Fin n) (hi : ∃ w, D.Γ.adj (D.t i) w ∧ w ≠ D.ω)
    {j : Fin n} {x : V} (hx : x ∈ D.seg j) (hxdeg : ∃ w, D.Γ.adj x w ∧ w ≠ D.ω)
    (hconn : D.inner.ReachIn ↑D.inner.verts (D.t i) x) :
    D.inner.adj (D.t i) (D.Γ.rot (D.t i) D.ω) ∧
      D.inner.OnFace (D.t i) (D.Γ.rot (D.t i) D.ω) x := by
  have hn : 0 < n := Fin.pos i
  have hilt := i.isLt
  have hjlt := j.isLt
  let SD : D.Γ.SubData :=
    { W := D.Γ.verts \ {D.ω}
      K := fun u v => D.Γ.adj u v ∧ u ∉ ({D.ω} : Finset V) ∧ v ∉ ({D.ω} : Finset V)
      K_symm := fun ⟨h, hu, hv⟩ => ⟨D.Γ.adj_symm h, hv, hu⟩
      K_adj := fun h => h.1
      K_mem := fun ⟨h, hu, _⟩ => Finset.mem_sdiff.2 ⟨D.Γ.adj_mem h, hu⟩
      W_sub := Finset.sdiff_subset }
  have hK : ∀ v, ¬ SD.K D.ω v := fun v h => h.2.1 (Finset.mem_singleton_self _)
  have hti : D.t i ≠ D.ω := (D.Γ.adj_ne (D.t_adj i)).symm
  have h0 : D.Γ.adj (D.t i) D.ω := D.Γ.adj_symm (D.t_adj i)
  have hrω : D.Γ.rot (D.t i) D.ω ≠ D.ω := by
    intro hre
    obtain ⟨w, hw, hwω⟩ := hi
    obtain ⟨k, hk⟩ := D.Γ.rot_orbit h0 hw
    apply hwω
    rw [← hk]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hre
  have hm1 : D.Γ.Merged SD (D.t i) D.ω (D.t i) (D.Γ.rot (D.t i) D.ω) := by
    have h := merged_around_ω D SD hK i (n - 1)
    have h2 := PGraph.Merged.step h
    rw [D.rot_tN, show i.val + (n - 1) + 1 = i.val + n by omega,
      D.tN_eq_of_mod hn (show (i.val + n) % n = i.val % n by simp), D.tN_val] at h2
    exact PGraph.Merged.step h2
  have hmj : D.Γ.Merged SD (D.t i) D.ω (D.t j) D.ω := by
    have h := merged_around_ω D SD hK i (j.val + n - i.val)
    rwa [show i.val + (j.val + n - i.val) = j.val + n by omega,
      D.tN_eq_of_mod hn (show (j.val + n) % n = j.val % n by simp), D.tN_val] at h
  obtain ⟨hxω, hxf⟩ := hx
  have hj0 : D.Γ.adj (D.t j) D.ω := D.Γ.adj_symm (D.t_adj j)
  obtain ⟨u, hu⟩ := D.Γ.onFace_merged SD hj0 hxf
  have hux := PGraph.merged_trans SD hmj hu
  obtain ⟨w, hxw, hwω⟩ := hxdeg
  have hab : SD.K (D.t i) (D.Γ.rot (D.t i) D.ω) :=
    ⟨D.Γ.rot_adj h0, by simpa using hti, by simpa using hrω⟩
  refine ⟨hab, ?_⟩
  exact D.Γ.merged_onFace SD h0 hab hm1 hux
    (Finset.mem_sdiff.2 ⟨D.Γ.adj_mem hxw, by simpa using hxω⟩)
    ⟨w, hxw, by simpa using hxω, by simpa using hwω⟩ hconn

end PDisc

end GNW
end Source_DiscLemma1Aux
