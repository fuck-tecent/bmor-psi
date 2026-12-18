import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part042
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part063
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part065
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part070
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part074
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part087
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part090
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part097
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveShortMain
open Equiv Function


namespace GNW.CMap.TorusCoords

namespace TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (St : τ.TightSetup)

 
lemma fs_reach_row {g h : St.Gap} (hgh : Relation.ReflTransGen St.gArc g h) :
    ∀ t, St.gRow h ≤ t → t ≤ St.gRow g → ∃ g', Relation.ReflTransGen St.gArc g g' ∧
      Relation.ReflTransGen St.gArc g' h ∧ St.gRow g' = t := by
  induction hgh using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro t h1 h2
    exact ⟨h, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, by omega⟩
  | head hab hbc ih =>
    rename_i a b
    intro t h1 h2
    by_cases ht : t ≤ St.gRow b
    · obtain ⟨g', h3, h4, h5⟩ := ih t h1 ht
      exact ⟨g', h3.head hab, h4, h5⟩
    · have := (St.gArc_row hab).2
      exact ⟨a, Relation.ReflTransGen.refl, hbc.head hab, by omega⟩

end TightSetup

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
lemma fs_sep {R : Set F.coverRowGraph.X} (hR : F.coverRowGraph.IsSep R) :
    F.setup.FsSep F.T R :=
  ⟨hR.closed, hR.periodic, hR.shiftT, hR.strictT, hR.row_in, hR.row_out⟩

lemma fs_det_AB : det (τ.cls F.A) (τ.cls F.B) ≠ 0 := by
  have hB : τ.cls F.B = τ.cls F.A - τ.curveCls F.S := by rw [← F.hd]; abel
  rw [hB, det_sub_right, det_self, zero_sub, neg_ne_zero]
  have := F.N_pos
  omega

 
lemma fs_cross (F : FiveData ρ τ) : ∀ (m : ℕ) (S' : ρ.toCMap.VFCurve m) (c : G.Dart → ℤ), ρ.toCMap.BalancedN c →
    τ.pairN c = 0 → S'.crossingN (ρ.toCMap.flowN c) = 0 := by
  intro m S' c hc h0
  rw [crossingN_balancedN (S := S') F.hτ F.hZ F.hA.balanced F.hB.balanced F.fs_det_AB hc, h0,
    det_zero_left]

lemma fs_hne : τ.cls F.B ≠ τ.cls F.A := by
  intro h
  have h1 := F.hd
  rw [h, sub_self] at h1
  have := F.N_pos
  rw [← h1, det_zero_right] at this
  exact lt_irrefl 0 this

lemma fs_hσ : 0 ≤ det (τ.cls F.A) F.T := by
  have := F.hσk; have := F.hk2; omega

lemma fs_β : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.A) (τ.curveCls F.S - F.T) := by
  rw [det_sub_right]; exact F.hβ'

 

theorem fs_shortT (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : (F.ℓ : ℤ) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h) :
    F.coverRowGraph.add h (-F.coverRowGraph.T) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  
  have hl0 : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (F.setup.gRow h + F.ℓ)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a, b, ⟨hab, -, p, hp⟩, ha, hb⟩ := hblue (F.setup.gRow h + 1)
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hl' : (F.ℓ : ℤ) ≤ F.setup.gRow g - F.setup.gRow h := hl
  obtain ⟨Br, hBu, hBv⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b) (v := a - 1) (by omega) (by omega) p (le_trans hp (le_of_eq (by ring)))
  have hres := Br.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross
    ((hRight g').2 hg') (by rw [hBu, hg'row]; omega) (by rw [hBv, hg'row]; omega) hg'h
    (by rw [hBu]; omega) (by rw [hBv]; omega)
  exact (hRight _).1 hres

end FiveData

end GNW.CMap.TorusCoords
end Source_TorusFiveShortMain

section Source_TorusFiveShortTwo
open Equiv Function


namespace GNW.CMap.TorusCoords

namespace TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  {St : τ.TightSetup}

lemma fs_reach_add {x y : St.Gap} (h : Relation.ReflTransGen St.gArc x y) (w : ℤ × ℤ) :
    Relation.ReflTransGen St.gArc (St.gAdd x w) (St.gAdd y w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (St.gArc_add _ _ w hbc)

namespace FsLift

variable {n : ℕ} {S : M.VFCurve n}

lemma right_reach (Λ : St.FsLift S) (hS : S.IsSimple) (htr : St.FsTransverse S)
    (hcross : ∀ c : D → ℤ, M.BalancedN c → τ.pairN c = 0 → S.crossingN (M.flowN c) = 0)
    {x y : St.Gap} (hx : Λ.Right x) (h : Relation.ReflTransGen St.gArc x y) : Λ.Right y := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact Λ.right_closed hS htr hcross ih hbc

lemma right_of_sep_eq {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    {x : St.Gap} (hx : Λ₂.Right x) (hsep : Λ₂.sep (St.gRow x) = Λ.sep (St.gRow x)) : Λ.Right x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← hsep]; exact hk⟩

lemma right_of_sep_shift {n₂ : ℕ} {S₂ : M.VFCurve n₂} (Λ₂ : St.FsLift S₂) (Λ : St.FsLift S)
    (w : ℤ × ℤ) {x : St.Gap} (hx : Λ₂.Right x)
    (hsep : Λ₂.sep (St.gRow x) = St.gAdd (Λ.sep (St.gRow x - det (τ.cls St.A) w)) w) :
    Λ.Right (St.gAdd x (-w)) := by
  obtain ⟨k, hk⟩ := hx
  rw [hsep] at hk
  refine ⟨k, ?_⟩
  have hrow : St.gRow (St.gAdd x (-w)) = St.gRow x - det (τ.cls St.A) w := by
    rw [St.gRow_add, det_neg_right]; ring
  rw [hrow]
  conv_rhs => rw [← hk]
  rw [gNext_pow_gAdd, St.gAdd_add, add_neg_cancel, St.gAdd_zero]

end FsLift

end TightSetup

namespace FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
theorem fs_short2T (hH : ¬ G.IsHamiltonian) {R : Set F.coverRowGraph.X}
    (hR : F.coverRowGraph.IsSep R) {g h : F.coverRowGraph.X} (hg : g ∈ R)
    (hgh : F.coverRowGraph.Reach g h)
    (hl : 2 * ((F.ℓ : ℤ) - 1) ≤ F.coverRowGraph.row g - F.coverRowGraph.row h - 1) :
    F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
  have hS := F.fs_sep hR
  obtain ⟨n, S, Λ, hSs, htr, hcS, hnS, hRight, hidx, hHo⟩ :=
    hS.exists_curve F.hτ F.hAspan F.hB F.hSB F.fs_hne F.hTΓ
  have hcrossS := F.fs_cross n S
  have hgh' : Relation.ReflTransGen F.setup.gArc g h := hgh
  set j := F.setup.gRow h with hj
  have hl0 : 2 * ((F.ℓ : ℤ) - 1) ≤ F.setup.gRow g - j - 1 := hl
  have hk2 : (2 : ℤ) ≤ F.k := by exact_mod_cast F.hk2
  have hl2 : (2 : ℤ) ≤ F.ℓ := by exact_mod_cast F.hℓ2
  have hβ : (F.k : ℤ) + F.ℓ - 1 ≤ det (τ.cls F.setup.A) (F.setup.Y - F.T) := F.fs_β
  have hσ : 0 ≤ det (τ.cls F.setup.A) F.T := F.fs_hσ
  set σ := det (τ.cls F.setup.A) F.T with hσdef
  set β := det (τ.cls F.setup.A) (F.setup.Y - F.T) with hβdef
  
  obtain ⟨g', hgg', hg'h, hg'row⟩ := F.setup.fs_reach_row hgh' (j + 2 * F.ℓ - 1)
    (by omega) (by omega)
  have hg' : g' ∈ R := by
    clear hg'h hg'row
    induction hgg' with
    | refl => exact hg
    | tail _ hbc ih => exact hS.closed _ _ ih hbc
  have hg'Λ : Λ.Right g' := (hRight g').2 hg'
  
  obtain ⟨-, hblue⟩ := F.redBlue_main hH S hSs hnS hcS
  obtain ⟨a₁, b₁, ⟨hab₁, -, p₁, hp₁⟩, ha₁, hb₁⟩ := hblue (j + F.ℓ)
  obtain ⟨a₂, b₂, ⟨hab₂, -, p₂, hp₂⟩, ha₂, hb₂⟩ := hblue (j + 1 - σ)
  obtain ⟨Br₁, hBu₁, hBv₁⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₁) (v := a₁ - 1) (by omega) (by omega) p₁ (le_trans hp₁ (le_of_eq (by ring)))
  obtain ⟨Br₂, hBu₂, hBv₂⟩ := F.setup.fs_barrier_of_walk F.hAspan Λ hidx hHo F.T
    (u := b₂) (v := a₂ - 1) (by omega) (by omega) p₂ (le_trans hp₂ (le_of_eq (by ring)))
  have hrowT : ∀ x : F.setup.Gap, F.setup.gRow (F.setup.gAdd x (-F.T)) = F.setup.gRow x - σ := by
    intro x; rw [F.setup.gRow_add, det_neg_right]; ring
  have hfin : Λ.Right (F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T)) →
      F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) ∈ R := by
    intro hx
    have e : F.coverRowGraph.add h (-(2 • F.coverRowGraph.T)) =
        F.setup.gAdd (F.setup.gAdd h (-F.T)) (-F.T) := by
      apply Subtype.ext
      show (h.1.1, h.1.2 + -(2 • F.T)) = (h.1.1, h.1.2 + -F.T + -F.T)
      rw [two_smul, neg_add, add_assoc]
    rw [e]
    exact (hRight _).1 hx
  rcases (show b₂ + σ + 1 ≤ a₁ - 1 ∨ b₂ + σ = a₁ - 1 by omega) with hna | hadj
  · 
    obtain ⟨g₁, hg'g₁, hg₁h, hg₁row⟩ := F.setup.fs_reach_row hg'h (a₁ - 1) (by omega)
      (by omega)
    have h1 := Br₁.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross hg'Λ
      (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega) hg'g₁
      (by rw [hBu₁, hg₁row]; omega) (by rw [hBv₁, hg₁row])
    obtain ⟨g₂, hg₁g₂, hg₂h, hg₂row⟩ := F.setup.fs_reach_row hg₁h (b₂ + σ + 1) (by omega)
      (by omega)
    have h2 : Λ.Right (F.setup.gAdd g₂ (-F.T)) :=
      Λ.right_reach hSs htr hcrossS h1 (TightSetup.fs_reach_add hg₁g₂ _)
    have h3 := Br₂.reach_shift F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ F.fs_cross h2
      (by rw [hBu₂, hrowT g₂, hg₂row]; omega) (by rw [hBv₂, hrowT g₂, hg₂row]; omega)
      (TightSetup.fs_reach_add hg₂h _) (by rw [hBu₂, hrowT h]; omega)
      (by rw [hBv₂, hrowT h]; omega)
    exact hfin h3
  · 
    set t := a₁ - 1 with ht
    obtain ⟨m₁, S₁, Λ₁, hS₁, htr₁, hsame₁, hshift₁, -, hcT₁⟩ :=
      Br₁.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    obtain ⟨m₂, S₂, Λ₂', hS₂, htr₂, hsame₂, hshift₂, hcS₂, -⟩ :=
      Br₂.exists_curve F.hτ hcS hnS F.hB F.hd F.hTΓ F.fs_hσ
    have hac : Λ₁.sep t = (Λ.shift F.T).sep t := by
      rw [hshift₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])]; rfl
    have hac' := hcT₁ t (by rw [hBu₁]; omega) (by rw [hBv₁])
    have hbc : (Λ₂'.shift F.T).sep (t + 1) = (Λ.shift F.T).sep (t + 1) := by
      show F.setup.gAdd (Λ₂'.sep (t + 1 - σ)) F.T = F.setup.gAdd (Λ.sep (t + 1 - σ)) F.T
      rw [hsame₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)]
    have hbc' := hcS₂ (t + 1 - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)
    
    have hP : ∀ x, Relation.ReflTransGen F.setup.gArc g' x →
        Λ₁.Right x ∧ (F.setup.gRow x ≤ t → (Λ₂'.shift F.T).Right x) := by
      intro x hx
      induction hx with
      | refl =>
        refine ⟨TightSetup.FsLift.right_of_sep_eq Λ Λ₁ hg'Λ ?_, fun h' => by omega⟩
        rw [hsame₁ _ (by rw [hBu₁, hg'row]; omega) (by rw [hBv₁, hg'row]; omega)]
      | @tail x y _ hxy ih =>
        refine ⟨Λ₁.right_closed hS₁ htr₁ (F.fs_cross m₁ S₁) ih.1 hxy, fun hy => ?_⟩
        by_cases hxr : F.setup.gRow x ≤ t
        · exact (Λ₂'.shift F.T).right_closed hS₂ htr₂ (F.fs_cross m₂ S₂) (ih.2 hxr) hxy
        · have hr := F.setup.gArc_row hxy
          exact TightSetup.FsLift.junction Λ₁ (Λ₂'.shift F.T) (Λ.shift F.T) hS₁ hS₂ hSs htr₁ htr₂ htr F.fs_cross t hac
            hac'.1 hac'.2 hbc hbc'.1 hbc'.2 ih.1 (by omega) (by omega) hxy
    have hh₂' : (Λ₂'.shift F.T).Right h := (hP h hg'h).2 (by omega)
    have hh₂ := (TightSetup.FsLift.right_shift Λ₂' F.T h).1 hh₂'
    refine hfin (TightSetup.FsLift.right_of_sep_shift Λ₂' Λ F.T hh₂ ?_)
    rw [hrowT h]
    exact hshift₂ (j - σ) (by rw [hBu₂]; omega) (by rw [hBv₂]; omega)

 
theorem shortArc (hH : ¬ G.IsHamiltonian) : F.coverRowGraph.ShortArc :=
  fun _ hR _ _ hg hgh => ⟨fun hl => F.fs_shortT hH hR hg hgh hl,
    fun hl => F.fs_short2T hH hR hg hgh hl⟩

end FiveData

end GNW.CMap.TorusCoords
end Source_TorusFiveShortTwo

section Source_TorusFive
namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 



theorem five_hamiltonian (h4 : G.IsKVertexConnected 4) (hnp : ¬ G.IsPlanar)
    (ρ : G.RotationSystem) (hT : ρ.toCMap.IsTorus) {τ : ρ.toCMap.TorusCoords} (hτ : τ.IsGood)
    (hZ : τ.ZeroClassBd)
    {A B : Finset G.Dart} (hA : ρ.toCMap.IsFamily A) (hB : ρ.toCMap.IsFamily B)
    (hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v)
    {a b : ℤ × ℤ} (ha : Lattice.Primitive a) (hb : Lattice.Primitive b)
    (hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a) (hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b)
    {k ℓ : ℕ} (hk : (ρ.toCMap.famCycles A).card = k) (hℓ : (ρ.toCMap.famCycles B).card = ℓ)
    (hk2 : 2 ≤ k) (hℓ2 : 2 ≤ ℓ)
    {n : ℕ} (S : ρ.toCMap.VFCurve n) (hS : S.IsSimple)
    (hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S))
    (hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S))
    (hd : τ.cls A - τ.cls B = τ.curveCls S)
    (hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S))
    (hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
      det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
      τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B)
    {T : ℤ × ℤ} (hTΓ : det T (τ.curveCls S) = 1) (hσk : (k : ℤ) ≤ det (τ.cls A) T)
    (hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T)
    {n' : ℕ} (S' : ρ.toCMap.VFCurve n') (hS' : S'.IsSimple)
    (hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S'))
    (hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0)
    (hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
      a₀ ≤ n + 1 - k) :
    G.IsHamiltonian := by
  let F : FiveData ρ τ :=
    { h4 := h4
      hnp := hnp
      hT := hT
      hτ := hτ
      hZ := hZ
      A := A
      B := B
      hA := hA
      hB := hB
      hAspan := hAspan
      a := a
      b := b
      ha := ha
      hb := hb
      hcA := hcA
      hcB := hcB
      k := k
      ℓ := ℓ
      hk := hk
      hℓ := hℓ
      hk2 := hk2
      hℓ2 := hℓ2
      n := n
      S := S
      hS := hS
      hSA := hSA
      hSB := hSB
      hd := hd
      hmax := hmax
      hedge := hedge
      T := T
      hTΓ := hTΓ
      hσk := hσk
      hβ := hβ
      n' := n'
      S' := S'
      hS' := hS'
      hS'A := hS'A
      hδ := hδ
      hshort := hshort }
  exact F.hamiltonian_of_parts F.shortArc (fun hPQ => F.hamiltonian_of_rewiring hPQ)

end GNW.CMap.TorusCoords
end Source_TorusFive
