import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part010
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part015
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part016
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part017
import Mathlib.Tactic.Linarith

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_EmbeddingBridgeDelete
open Equiv Function

namespace GNW


namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

open Equiv.Perm

private lemma pow_mem_pair {f : Perm D} {a b : D} (ha : f a = b) (hb : f b = a) (n : ℕ) :
    (f ^ n) a = a ∨ (f ^ n) a = b := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · right; exact ha
    · left; exact hb

private lemma mem_pair_of_sameCycle {f : Perm D} {a b y : D} (ha : f a = b) (hb : f b = a)
    (h : f.SameCycle a y) : y = a ∨ y = b := by
  obtain ⟨n, hn⟩ := sameCycle_iff_nat.1 h
  rcases pow_mem_pair ha hb n with h' | h'
  · left; rw [← hn, h']
  · right; rw [← hn, h']

 
lemma isRestrict_insert' {T : Finset D} {σT αT : Perm D} (h : M.IsRestrict T σT αT) {d : D}
    (hd : d ∉ T) (hd' : M.α d ∉ T)
    (hy : ∃ y, y ∉ insert d (insert (M.α d) T) ∧ M.σ.SameCycle d y) :
    M.IsRestrict (insert d (insert (M.α d) T)) (removeFrom (removeFrom σT d) (M.α d))
      (αT * swap d (M.α d)) := by
  set d' := M.α d with hd'def
  have hdd' : d ≠ d' := (M.α_ne d).symm
  have hαd' : M.α d' = d := M.α_α d
  have hαTd : αT d = d' := by rw [h.α_apply, ite_eq_right hd]
  have hαTd' : αT d' = d := by rw [h.α_apply, ite_eq_right hd', hαd']
  have mem : ∀ x, x ∈ insert d (insert d' T) ↔ x = d ∨ x = d' ∨ x ∈ T := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Perm.mul_apply]
    by_cases h1 : x = d
    · subst h1
      rw [swap_apply_left, hαTd', ite_eq_left ((mem _).2 (Or.inl rfl))]
    by_cases h2 : x = d'
    · subst h2
      rw [swap_apply_right, hαTd, ite_eq_left ((mem _).2 (Or.inr (Or.inl rfl)))]
    rw [swap_apply_of_ne_of_ne h1 h2, h.α_apply]
    by_cases h3 : x ∈ T
    · rw [ite_eq_left h3, ite_eq_left ((mem _).2 (Or.inr (Or.inr h3)))]
    · rw [ite_eq_right h3, ite_eq_right (by rw [mem]; tauto)]
  · intro x hx
    rcases (mem x).1 hx with rfl | rfl | hx
    · exact removeFrom_apply_of_fixed (removeFrom_apply_self σT x)
    · exact removeFrom_apply_self _ _
    · exact removeFrom_apply_of_fixed (removeFrom_apply_of_fixed (h.σ_fixed x hx))
  · intro x y hxy
    exact h.sameCycle_le _ _ (sameCycle_of_removeFrom (sameCycle_of_removeFrom hxy))
  · intro x y hx hy hxy
    rw [mem] at hx hy
    push Not at hx hy
    rw [sameCycle_removeFrom_iff hx.2.1 hy.2.1, sameCycle_removeFrom_iff hx.1 hy.1]
    exact h.sameCycle_ge x y hx.2.2 hy.2.2 hxy
  · 
    have hcard : (insert d (insert d' T)).card = T.card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hd']
      rw [Finset.mem_insert]; push Not; exact ⟨hdd', hd⟩
    set φT := σT * αT with hφT
    set ψ := φT * swap d d' with hψ
    have hτd : (αT * swap d d') d = d := by rw [Perm.mul_apply, swap_apply_left, hαTd']
    have hτd' : (αT * swap d d') d' = d' := by rw [Perm.mul_apply, swap_apply_right, hαTd]
    have heq : removeFrom (removeFrom σT d) d' * (αT * swap d d') =
        removeFrom (removeFrom ψ d) d' := by
      rw [removeFrom_mul hτd', removeFrom_mul hτd, hψ, hφT, mul_assoc]
    have hψd : ψ d = σT d := by
      rw [hψ, Perm.mul_apply, swap_apply_left, hφT, Perm.mul_apply, hαTd']
    have hψd' : ψ d' = σT d' := by
      rw [hψ, Perm.mul_apply, swap_apply_right, hφT, Perm.mul_apply, hαTd]
    have hφd : φT d = σT d' := by rw [hφT, Perm.mul_apply, hαTd]
    have hφd' : φT d' = σT d := by rw [hφT, Perm.mul_apply, hαTd']
    have key : numCycles φT + 1 ≤ numCycles (removeFrom (removeFrom ψ d) d') := by
      by_cases hsc : φT.SameCycle d d'
      · have h1 : numCycles ψ = numCycles φT + 1 := numCycles_mul_swap_of_sameCycle hdd' hsc
        have h2 := numCycles_le_removeFrom ψ d
        have h3 := numCycles_le_removeFrom (removeFrom ψ d) d'
        omega
      · have h1 : numCycles ψ + 1 = numCycles φT := numCycles_mul_swap_of_not_sameCycle hsc
        have hσd : σT d ≠ d := by
          intro e
          apply hsc
          have : φT d' = d := by rw [hφd', e]
          have hs : φT.SameCycle d' d := ⟨1, by simpa using this⟩
          exact hs.symm
        have hσd' : σT d' ≠ d' := by
          intro e
          apply hsc
          have : φT d = d' := by rw [hφd, e]
          exact ⟨1, by simpa using this⟩
        have h2 : numCycles (removeFrom ψ d) = numCycles ψ + 1 :=
          numCycles_removeFrom_of_ne (by rw [hψd]; exact hσd)
        have hψ1 : removeFrom ψ d d' ≠ d' := by
          simp only [removeFrom, Perm.mul_apply]
          by_cases hinv : ψ⁻¹ d = d'
          · rw [hinv, swap_apply_left, hψd]
            intro e
            have hψd'' : ψ d' = d := by rw [← hinv]; simp
            have hσd'' : σT d' = d := by rw [← hψd', hψd'']
            obtain ⟨y, hyT, hyc⟩ := hy
            rw [mem] at hyT
            push Not at hyT
            have hyc' : σT.SameCycle d y := h.sameCycle_ge d y hd hyT.2.2 hyc
            rcases mem_pair_of_sameCycle e hσd'' hyc' with h5 | h5
            · exact hyT.1 h5
            · exact hyT.2.1 h5
          · rw [swap_apply_of_ne_of_ne (Ne.symm hinv) hdd'.symm, hψd']
            exact hσd'
        have h3 : numCycles (removeFrom (removeFrom ψ d) d') =
            numCycles (removeFrom ψ d) + 1 := numCycles_removeFrom_of_ne hψ1
        omega
    have hc : 2 * numCycles M.φ + T.card ≤ 2 * numCycles φT := h.card_le
    rw [hcard, heq]
    omega

 
theorem exists_isRestrict' (T : Finset D) (hT : ∀ x ∈ T, M.α x ∈ T)
    (hy : ∀ x ∈ T, ∃ y, y ∉ T ∧ M.σ.SameCycle x y) :
    ∃ σT αT : Perm D, M.IsRestrict T σT αT := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨_, _, M.isRestrict_empty⟩
    set T₀ := (T.erase d).erase (M.α d) with hT₀
    have hmem : ∀ x, x ∈ T₀ ↔ x ≠ M.α d ∧ x ≠ d ∧ x ∈ T := by
      intro x; simp [hT₀]
    have hdT₀ : d ∉ T₀ := by rw [hmem]; tauto
    have hd'T₀ : M.α d ∉ T₀ := by rw [hmem]; tauto
    have hsub : T₀ ⊂ T := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, hd, hdT₀⟩
      · intro x hx; exact ((hmem x).1 hx).2.2
    have hT₀cl : ∀ x ∈ T₀, M.α x ∈ T₀ := by
      intro x hx
      rw [hmem] at hx ⊢
      refine ⟨fun e => hx.2.1 (M.α.injective e), fun e => hx.1 ?_, hT x hx.2.2⟩
      rw [← e, M.α_α]
    have hy₀ : ∀ x ∈ T₀, ∃ y, y ∉ T₀ ∧ M.σ.SameCycle x y := by
      intro x hx
      obtain ⟨y, hyT, hyc⟩ := hy x ((hmem x).1 hx).2.2
      exact ⟨y, fun h' => hyT ((hmem y).1 h').2.2, hyc⟩
    obtain ⟨σ₀, α₀, h₀⟩ := ih T₀ hsub hT₀cl hy₀
    have hTeq : insert d (insert (M.α d) T₀) = T := by
      ext x
      rw [Finset.mem_insert, Finset.mem_insert, hmem]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hx⟩)
        · exact hd
        · exact hT _ hd
        · exact hx
      · intro hx
        by_cases h1 : x = d
        · exact Or.inl h1
        by_cases h2 : x = M.α d
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
    have hyd : ∃ y, y ∉ insert d (insert (M.α d) T₀) ∧ M.σ.SameCycle d y := by
      rw [hTeq]; exact hy d hd
    exact ⟨_, _, hTeq ▸ M.isRestrict_insert' h₀ hdT₀ hd'T₀ hyd⟩

end CMap

namespace Bridge

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {V : Type*} [Finite V] {G : SimpleGraph V}

 


theorem exists_rotation_of_cover' (M : CMap D) (L : Finset D) (hLα : ∀ x ∈ L, M.α x ∈ L)
    (κ : D → G.Dart)
    (hα : ∀ x, x ∉ L → κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, x ∉ L → y ∉ L → (M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst))
    (hL : ∀ x ∈ L, ∃ y, y ∉ L ∧ M.σ.SameCycle x y)
    (hsurj : ∀ e, ∃ x, x ∉ L ∧ κ x = e) :
    ∃ ρ : G.RotationSystem,
      2 * numCycles M.φ + Nat.card G.Dart ≤ 2 * ρ.numFaces + Nat.card D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hLα' : ∀ x, x ∉ L → M.α x ∉ L := by
    intro x hx h'
    apply hx
    have := hLα _ h'
    rwa [M.α_α] at this
  choose xs hxsL hxs using hsurj
  let idx : G.Dart → ℕ := fun e => (Fintype.equivFin G.Dart e : ℕ)
  have hidx : Injective idx := fun a b h => (Fintype.equivFin G.Dart).injective (Fin.ext h)
  let s : G.Dart → D := fun e => if idx e < idx e.symm then xs e else M.α (xs e.symm)
  have hsL : ∀ e, s e ∉ L := by
    intro e
    by_cases h : idx e < idx e.symm
    · simp only [s, h, ↓reduceIte]; exact hxsL e
    · simp only [s, h, ↓reduceIte]; exact hLα' _ (hxsL _)
  have hκs : ∀ e, κ (s e) = e := by
    intro e
    by_cases h : idx e < idx e.symm
    · simp only [s, h, ↓reduceIte, hxs]
    · simp only [s, h, ↓reduceIte]
      rw [hα _ (hxsL _), hxs, SimpleGraph.Dart.symm_symm]
  have hsinj : Injective s := fun a b h => by rw [← hκs a, ← hκs b, h]
  have hsymm : ∀ e, s e.symm = M.α (s e) := by
    intro e
    have hne : idx e ≠ idx e.symm := fun h => (SimpleGraph.Dart.symm_ne e) (hidx h).symm
    have hss : e.symm.symm = e := SimpleGraph.Dart.symm_symm e
    show (if idx e.symm < idx e.symm.symm then xs e.symm else M.α (xs e.symm.symm)) =
      M.α (if idx e < idx e.symm then xs e else M.α (xs e.symm))
    rw [hss]
    by_cases h : idx e < idx e.symm
    · have h' : ¬ idx e.symm < idx e := by omega
      simp only [h, h', ↓reduceIte]
    · have h' : idx e.symm < idx e := by omega
      simp only [h, h', ↓reduceIte, M.α_α]
  
  set T : Finset D := Finset.univ.filter (fun x => x ∉ Set.range s) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ x ∉ Set.range s := by intro x; simp [hTdef]
  have hT : ∀ x ∈ T, M.α x ∈ T := by
    intro x hx
    rw [hmemT] at hx ⊢
    rintro ⟨e, he⟩
    apply hx
    refine ⟨e.symm, ?_⟩
    rw [hsymm, he, M.α_α]
  have hns : ∀ e, s e ∉ T := fun e he => (hmemT _).1 he ⟨e, rfl⟩
  have hyT : ∀ x ∈ T, ∃ y, y ∉ T ∧ M.σ.SameCycle x y := by
    intro x _
    have toS : ∀ z, z ∉ L → M.σ.SameCycle z (s (κ z)) := by
      intro z hz
      rw [hσ _ _ hz (hsL _), hκs]
    by_cases hxL : x ∈ L
    · obtain ⟨y, hyL, hyc⟩ := hL x hxL
      exact ⟨s (κ y), hns _, hyc.trans (toS y hyL)⟩
    · exact ⟨s (κ x), hns _, toS x hxL⟩
  obtain ⟨σT, αT, h⟩ := M.exists_isRestrict' T hT hyT
  have hrange : ∀ (f : Perm D), (∀ x ∈ T, f x = x) → ∀ e, f (s e) ∈ Set.range s := by
    intro f hf e
    by_contra hc
    have hT' : f (s e) ∈ T := (hmemT _).2 hc
    have := hf _ hT'
    exact hns e (f.injective this ▸ hT')
  have hσTfix : ∀ x ∈ T, σT x = x := h.σ_fixed
  have hσTfix' : ∀ x ∈ T, σT⁻¹ x = x := by
    intro x hx
    have := hσTfix x hx
    rw [Perm.inv_eq_iff_eq]; exact this.symm
  let f1 : G.Dart → G.Dart := fun e => κ (σT (s e))
  let f2 : G.Dart → G.Dart := fun e => κ (σT⁻¹ (s e))
  have hf1 : ∀ e, s (f1 e) = σT (s e) := by
    intro e
    obtain ⟨e', he'⟩ := hrange σT hσTfix e
    simp only [f1, ← he', hκs]
  have hf2 : ∀ e, s (f2 e) = σT⁻¹ (s e) := by
    intro e
    obtain ⟨e', he'⟩ := hrange σT⁻¹ hσTfix' e
    simp only [f2, ← he', hκs]
  let σ' : Perm G.Dart :=
    { toFun := f1
      invFun := f2
      left_inv := fun e => hsinj (by rw [hf2, hf1]; simp)
      right_inv := fun e => hsinj (by rw [hf1, hf2]; simp) }
  have hcomm : ∀ e, s (σ' e) = σT (s e) := hf1
  let ρ : G.RotationSystem :=
    { σ := σ'
      fst_σ := fun e => by
        have h1 : σT.SameCycle (s e) (σT (s e)) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
        have h2 := h.sameCycle_le _ _ h1
        rw [← hcomm, hσ _ _ (hsL _) (hsL _), hκs, hκs] at h2
        exact h2.symm
      sameCycle := fun e f hef => by
        have h1 : M.σ.SameCycle (s e) (s f) := by
          rw [hσ _ _ (hsL _) (hsL _), hκs, hκs]; exact hef
        have h2 := h.sameCycle_ge _ _ (hns e) (hns f) h1
        exact (sameCycle_semiconj_iff hsinj hcomm e f).1 h2 }
  refine ⟨ρ, ?_⟩
  have hfaces : numCycles (σT * αT) =
      numCycles ρ.toCMap.φ + Nat.card {x : D // ¬ x ∈ Set.range s} := by
    refine numCycles_semiconj hsinj (fun b => ?_) (fun x => x ∈ Set.range s) (fun x => ?_)
      (fun x hx => ?_)
    · show s (σ' (b.symm)) = σT (αT (s b))
      rw [hcomm, h.α_apply, ite_eq_right (hns b), hsymm]
    · exact Iff.rfl
    · have hxT : x ∈ T := (hmemT x).2 hx
      rw [Perm.mul_apply, h.α_apply, ite_eq_left hxT, h.σ_fixed x hxT]
  have hTcard : Nat.card {x : D // ¬ x ∈ Set.range s} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hDcard : Nat.card D = Nat.card G.Dart + T.card := by
    have h1 : Nat.card (Set.range s) = Nat.card G.Dart :=
      (Nat.card_congr (Equiv.ofInjective s hsinj)).symm
    have h2 : Nat.card (Set.range s) + Nat.card {x : D // ¬ x ∈ Set.range s} = Nat.card D := by
      have e := Nat.card_congr (Equiv.sumCompl (fun x : D => x ∈ Set.range s))
      rw [Nat.card_sum] at e
      exact e
    omega
  have hc := h.card_le
  rw [numFaces_eq]
  omega

 
theorem exists_rotation_euler_of_cover' (M : CMap D) (L : Finset D)
    (hLα : ∀ x ∈ L, M.α x ∈ L) (κ : D → G.Dart)
    (hα : ∀ x, x ∉ L → κ (M.α x) = (κ x).symm)
    (hσ : ∀ x y, x ∉ L → y ∉ L → (M.σ.SameCycle x y ↔ (κ x).fst = (κ y).fst))
    (hL : ∀ x ∈ L, ∃ y, y ∉ L ∧ M.σ.SameCycle x y)
    (hsurj : ∀ e, ∃ x, x ∉ L ∧ κ x = e) :
    ∃ ρ : G.RotationSystem,
      2 * (Nat.card V : ℤ) + 2 * numCycles M.φ - Nat.card D ≤ 2 * ρ.euler := by
  obtain ⟨ρ, hρ⟩ := exists_rotation_of_cover' M L hLα κ hα hσ hL hsurj
  refine ⟨ρ, ?_⟩
  rw [two_mul_euler]
  have : (2 * numCycles M.φ + Nat.card G.Dart : ℤ) ≤ 2 * ρ.numFaces + Nat.card D := by
    exact_mod_cast hρ
  linarith

end Bridge

end GNW
end Source_EmbeddingBridgeDelete

section Source_DiscBridgeBase
open Classical

namespace GNW

namespace Disc

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D}

 
structure Compat (K : Disc M) (PD : PDisc M.Vertex K.n) : Prop where
  adj : ∀ v w, PD.Γ.adj v w ↔ M.Adj v w
  mem : ∀ v, v ∈ PD.Γ.verts
  ω_eq : PD.ω = K.ω
  t_eq : ∀ i, PD.t i = K.t i

namespace Bridge

variable (K : Disc M)

omit [Fintype D] [DecidableEq D] in
theorem head_α (d : D) : M.head (M.α d) = M.vert d := by
  simp [CMap.head]

omit [Fintype D] [DecidableEq D] in
theorem vert_α (d : D) : M.vert (M.α d) = M.head d := rfl

omit [Fintype D] [DecidableEq D] in
theorem vert_σ_pow (k : ℕ) (d : D) : M.vert ((M.σ ^ k) d) = M.vert d := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vert_σ, ih]

theorem vert_tDart (i : Fin K.n) : M.vert (K.tDart i) = K.ω := by
  simp [Disc.tDart, Disc.ω, vert_σ_pow]

theorem t_ne_ω (i : Fin K.n) : K.t i ≠ K.ω := K.head_ne _ (vert_tDart K i)

theorem t_inj : Function.Injective K.t := fun i j h => K.term_inj i j h

omit [Fintype D] [DecidableEq D] in
 
theorem freach_symm {F : Finset D} (hF : ∀ d ∈ F, M.α d ∈ F) {v w : M.Vertex}
    (h : M.FReach F v w) : M.FReach F w v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨M.α d, hF d hd, rfl, head_α d⟩ ih

include K in
 
theorem card_darts_to {v : M.Vertex} (W : Finset M.Vertex) (hW : ∀ w ∈ W, M.Adj v w) :
    (Finset.univ.filter fun d => M.vert d = v ∧ M.head d ∈ W).card = W.card := by
  refine Finset.card_bij (fun d _ => M.head d) ?_ ?_ ?_
  · intro d hd
    exact (Finset.mem_filter.1 hd).2.2
  · intro d₁ h₁ d₂ h₂ h
    rw [Finset.mem_filter] at h₁ h₂
    exact K.noMulti _ _ (h₁.2.1.trans h₂.2.1.symm) h
  · intro w hw
    obtain ⟨d, hd, hdw⟩ := hW w hw
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hdw ▸ hw⟩, hdw⟩

end Bridge

end Disc

end GNW
end Source_DiscBridgeBase

section Source_PlanarTYSetup
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
def TYIIbProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 z₁ z₂ : V⦄ ⦃i j : ℕ⦄, Q.adj u0 v0 → i < j → Q.SegInj u0 v0 i j →
    Q.OnFace u0 v0 z₁ → Q.OnFace u0 v0 z₂ → z₁ ∉ Q.faceSeg u0 v0 i j → z₂ ∉ Q.faceSeg u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 i) (Q.faceSeq u0 v0 j) ∧ z₁ ∉ l ∧ z₂ ∉ l ∧
      Q.IsTutte (l.toFinset ∪ {z₁, z₂}) ∧
      Q.Controls (l.toFinset ∪ {z₁, z₂}) (Q.faceSeg u0 v0 i j)

 
def TYIIaProp (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 : V⦄ ⦃i k j : ℕ⦄, Q.adj u0 v0 → i < k → k < j → Q.SegInj u0 v0 i j →
    ∃ l, Q.IsPathFT l (Q.faceSeq u0 v0 k) (Q.faceSeq u0 v0 j) ∧ Q.faceSeq u0 v0 i ∉ l ∧
      Q.IsTutte (insert (Q.faceSeq u0 v0 i) l.toFinset) ∧
      Q.Controls (insert (Q.faceSeq u0 v0 i) l.toFinset) (Q.faceSeg u0 v0 i j)

 
def TYI0Prop (Q : PGraph V) : Prop :=
  ∀ ⦃u0 v0 x y : V⦄, Q.adj u0 v0 → Q.OnFace u0 v0 x → y ∈ Q.verts → Q.OnFace u0 v0 y → x ≠ y →
    Q.ReachIn ↑Q.verts x y →
    ∃ l, Q.IsPathFT l x y ∧ Q.IsTutte l.toFinset ∧ Q.Controls l.toFinset {z | Q.OnFace u0 v0 z}

 
structure TYSet where
  u0 : V
  v0 : V
  n : ℕ
  i : ℕ
  j : ℕ
  T : List V
  hC : P.IsFaceCycle u0 v0 n
  hi : 0 < i
  hij : i ≤ j
  hjn : j + 1 < n
  hT : P.IsPathFT T (P.faceSeq u0 v0 0) (P.faceSeq u0 v0 (j + 1))
  hTS : ∀ z ∈ T, z ∉ (P.segList u0 v0 i j).toFinset
  hT1 : ∀ w ∈ P.verts \ ((P.segList u0 v0 i j).toFinset ∪ T.toFinset),
    (P.att ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w \
      (P.segList u0 v0 i j).toFinset).card ≤ 3
  hT2 : ∀ w ∈ P.verts \ ((P.segList u0 v0 i j).toFinset ∪ T.toFinset),
    (∃ z ∈ P.comp ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w,
      (∃ s ∈ (P.segList u0 v0 i j).toFinset, P.adj z s) ∨
      (∃ t, j + 1 < t ∧ t < n ∧ z = P.faceSeq u0 v0 t)) →
    (P.att ((P.segList u0 v0 i j).toFinset ∪ T.toFinset) w \
      (P.segList u0 v0 i j).toFinset).card ≤ 2
   
  Ex : Set V

namespace TYSet

variable {P} (X : P.TYSet)

 
def c (t : ℕ) : V := P.faceSeq X.u0 X.v0 t

 
noncomputable def arc (a b : ℕ) : Finset V := (P.segList X.u0 X.v0 a b).toFinset

 
noncomputable def S : Finset V := X.arc X.i X.j

 
noncomputable def R : Finset V := X.S ∪ X.T.toFinset

 
noncomputable def SAtt (w : V) : Finset ℕ := (Finset.Icc X.i X.j).filter (fun m => X.c m ∈ P.att X.R w)

 
noncomputable def TAtt (w : V) : Finset V := P.att X.R w \ X.S

 
def IsCut (m : ℕ) : Prop :=
  X.i ≤ m ∧ m ≤ X.j ∧ ∀ w ∈ P.verts \ X.R, ∀ p ∈ X.SAtt w, ∀ q ∈ X.SAtt w, ¬ (p < m ∧ m < q)

 
noncomputable def grp (m : ℕ) : Finset ℕ :=
  (Finset.Ico X.i m).filter (fun a => ∃ w ∈ P.verts \ X.R, a ∈ X.SAtt w ∧ m ∈ X.SAtt w)

 
noncomputable def nxt (m : ℕ) : ℕ := if h : (X.grp m).Nonempty then (X.grp m).min' h else m - 1

 
noncomputable def GComp (a m : ℕ) : Finset V :=
  (P.verts \ X.R).filter (fun w => X.SAtt w ⊆ Finset.Icc a m ∧ (X.SAtt w).Nonempty ∧
    X.SAtt w ≠ {a} ∧ X.SAtt w ≠ {m})

 
noncomputable def U (a m : ℕ) : Finset V := (X.GComp a m).biUnion X.TAtt

 
noncomputable def Wg (a m : ℕ) : Finset V := X.arc a m ∪ X.GComp a m ∪ X.U a m

 
def ArcSet (a m : ℕ) : Set V := {z | ∃ t, a ≤ t ∧ t ≤ m ∧ X.c t = z}

 

lemma c_mem_verts (t : ℕ) : X.c t ∈ P.verts := X.hC.seq_mem t

lemma c_inj {s t : ℕ} (hs : s < X.n) (ht : t < X.n) (h : X.c s = X.c t) : s = t :=
  X.hC.seq_inj hs ht h

lemma c_adj (t : ℕ) : P.adj (X.c t) (X.c (t + 1)) := X.hC.adj_seq t

lemma c_n : X.c X.n = X.c 0 := X.hC.seq_n

lemma mem_arc {a b : ℕ} {z : V} : z ∈ X.arc a b ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ X.c t = z := by
  unfold arc c; rw [List.mem_toFinset, mem_segList]

lemma c_mem_arc {a b t : ℕ} (h1 : a ≤ t) (h2 : t ≤ b) : X.c t ∈ X.arc a b :=
  X.mem_arc.2 ⟨t, h1, h2, rfl⟩

lemma mem_S {z : V} : z ∈ X.S ↔ ∃ t, X.i ≤ t ∧ t ≤ X.j ∧ X.c t = z := X.mem_arc

lemma c_mem_S {t : ℕ} (h1 : X.i ≤ t) (h2 : t ≤ X.j) : X.c t ∈ X.S := X.c_mem_arc h1 h2

lemma j_lt_n : X.j < X.n := by have := X.hjn; omega

 
lemma c_eq_iff {s t : ℕ} (hs : s ≤ X.j) (ht : t ≤ X.j) : X.c s = X.c t ↔ s = t :=
  ⟨fun h => X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) h,
    fun h => h ▸ rfl⟩

lemma T_not_S {z : V} (hz : z ∈ X.T) : z ∉ X.S := X.hTS z hz

lemma mem_R {z : V} : z ∈ X.R ↔ z ∈ X.S ∨ z ∈ X.T := by
  unfold R; rw [Finset.mem_union, List.mem_toFinset]

lemma S_sub_verts : X.S ⊆ P.verts := by
  intro z hz; obtain ⟨t, -, -, rfl⟩ := X.mem_S.1 hz; exact X.c_mem_verts t

lemma R_sub_verts : X.R ⊆ P.verts := by
  intro z hz
  rcases X.mem_R.1 hz with h | h
  · exact X.S_sub_verts h
  · exact X.hT.mem_verts h

lemma c_zero_not_S : X.c 0 ∉ X.S := by
  intro h; obtain ⟨t, h1, h2, ht⟩ := X.mem_S.1 h
  have := X.c_inj (by have := X.j_lt_n; omega) (by have := X.j_lt_n; omega) ht
  have := X.hi; omega

lemma mem_SAtt {w : V} {m : ℕ} :
    m ∈ X.SAtt w ↔ X.i ≤ m ∧ m ≤ X.j ∧ X.c m ∈ P.att X.R w := by
  unfold SAtt; rw [Finset.mem_filter, Finset.mem_Icc]; tauto

lemma mem_TAtt {w p : V} : p ∈ X.TAtt w ↔ p ∈ P.att X.R w ∧ p ∉ X.S := by
  unfold TAtt; rw [Finset.mem_sdiff]

lemma TAtt_mem_T {w p : V} (h : p ∈ X.TAtt w) : p ∈ X.T := by
  obtain ⟨h1, h2⟩ := X.mem_TAtt.1 h
  rcases X.mem_R.1 (P.att_subset _ _ h1) with h3 | h3
  · exact absurd h3 h2
  · exact h3

lemma SAtt_eq_of_mem_comp {w z : V} (hz : z ∈ P.comp X.R w) : X.SAtt z = X.SAtt w := by
  unfold SAtt; rw [P.att_eq_of_mem hz]

lemma TAtt_eq_of_mem_comp {w z : V} (hz : z ∈ P.comp X.R w) : X.TAtt z = X.TAtt w := by
  unfold TAtt; rw [P.att_eq_of_mem hz]

 
lemma att_cases {w p : V} (hp : p ∈ P.att X.R w) :
    (∃ y ∈ X.SAtt w, p = X.c y) ∨ p ∈ X.TAtt w := by
  by_cases hS : p ∈ X.S
  · obtain ⟨t, h1, h2, rfl⟩ := X.mem_S.1 hS
    exact Or.inl ⟨t, X.mem_SAtt.2 ⟨h1, h2, hp⟩, rfl⟩
  · exact Or.inr (X.mem_TAtt.2 ⟨hp, hS⟩)

lemma mem_grp {m a : ℕ} :
    a ∈ X.grp m ↔ X.i ≤ a ∧ a < m ∧ ∃ w ∈ P.verts \ X.R, a ∈ X.SAtt w ∧ m ∈ X.SAtt w := by
  unfold grp; rw [Finset.mem_filter, Finset.mem_Ico]; tauto

lemma nxt_lt {m : ℕ} (h : 0 < m) : X.nxt m < m := by
  unfold nxt
  split_ifs with hg
  · exact (X.mem_grp.1 ((X.grp m).min'_mem hg)).2.1
  · omega

lemma nxt_eq_min {m : ℕ} (hg : (X.grp m).Nonempty) : X.nxt m = (X.grp m).min' hg := by
  unfold nxt; rw [dif_pos hg]

lemma nxt_eq_pred {m : ℕ} (hg : ¬ (X.grp m).Nonempty) : X.nxt m = m - 1 := by
  unfold nxt; rw [dif_neg hg]

lemma mem_GComp {a m : ℕ} {w : V} :
    w ∈ X.GComp a m ↔ w ∈ P.verts \ X.R ∧ X.SAtt w ⊆ Finset.Icc a m ∧ (X.SAtt w).Nonempty ∧
      X.SAtt w ≠ {a} ∧ X.SAtt w ≠ {m} := by
  unfold GComp; rw [Finset.mem_filter]

lemma mem_U {a m : ℕ} {z : V} : z ∈ X.U a m ↔ ∃ w ∈ X.GComp a m, z ∈ X.TAtt w := by
  unfold U; rw [Finset.mem_biUnion]

lemma U_sub_T {a m : ℕ} {z : V} (h : z ∈ X.U a m) : z ∈ X.T := by
  obtain ⟨w, -, hz⟩ := X.mem_U.1 h; exact X.TAtt_mem_T hz

lemma mem_Wg {a m : ℕ} {z : V} : z ∈ X.Wg a m ↔ z ∈ X.arc a m ∨ z ∈ X.GComp a m ∨ z ∈ X.U a m := by
  unfold Wg; rw [Finset.mem_union, Finset.mem_union]; tauto

lemma Wg_sub_verts (a m : ℕ) : X.Wg a m ⊆ P.verts := by
  intro z hz
  rcases X.mem_Wg.1 hz with h | h | h
  · obtain ⟨t, -, -, rfl⟩ := X.mem_arc.1 h; exact X.c_mem_verts t
  · exact (Finset.mem_sdiff.1 (X.mem_GComp.1 h).1).1
  · exact X.hT.mem_verts (X.U_sub_T h)

 
noncomputable def Jd (a m : ℕ) : P.SubData where
  W := X.Wg a m
  K := fun x y => P.adj x y ∧ x ∈ X.Wg a m ∧ y ∈ X.Wg a m
  K_symm := fun ⟨h, hx, hy⟩ => ⟨P.adj_symm h, hy, hx⟩
  K_adj := fun h => h.1
  K_mem := fun h => h.2.1
  W_sub := X.Wg_sub_verts a m

 
noncomputable def J (a m : ℕ) : PGraph V := P.restrict (X.Jd a m)

 
def Ctl (a m : ℕ) : Set V := X.ArcSet a m ∪ X.Ex

 

def GrpPathSpec (a m : ℕ) (l : List V) : Prop :=
  (X.J a m).IsPathFT l (X.c a) (X.c m) ∧ (∀ z ∈ X.U a m, z ∉ l) ∧
    (X.J a m).IsTutte (l.toFinset ∪ X.U a m) ∧
    (X.J a m).Controls (l.toFinset ∪ X.U a m) (X.Ctl a m)

 

def GrpOK : Prop :=
  ∀ m, X.IsCut m → X.i < m → (X.grp m).Nonempty → ∃ l, X.GrpPathSpec (X.nxt m) m l

end TYSet

end PGraph

end GNW
end Source_PlanarTYSetup
