import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part014
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part043
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part049
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part050

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveData
namespace GNW.CMap.TorusCoords

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

 
structure FiveData (ρ : G.RotationSystem) (τ : ρ.toCMap.TorusCoords) where
  h4 : G.IsKVertexConnected 4
  hnp : ¬ G.IsPlanar
  hT : ρ.toCMap.IsTorus
  hτ : τ.IsGood
  hZ : τ.ZeroClassBd
  A : Finset G.Dart
  B : Finset G.Dart
  hA : ρ.toCMap.IsFamily A
  hB : ρ.toCMap.IsFamily B
  hAspan : ∀ v : ρ.toCMap.Vertex, ∃ d ∈ A, ρ.toCMap.vert d = v
  a : ℤ × ℤ
  b : ℤ × ℤ
  ha : Lattice.Primitive a
  hb : Lattice.Primitive b
  hcA : ∀ C ∈ ρ.toCMap.famCycles A, τ.cls C = a
  hcB : ∀ C ∈ ρ.toCMap.famCycles B, τ.cls C = b
  k : ℕ
  ℓ : ℕ
  hk : (ρ.toCMap.famCycles A).card = k
  hℓ : (ρ.toCMap.famCycles B).card = ℓ
  hk2 : 2 ≤ k
  hℓ2 : 2 ≤ ℓ
  n : ℕ
  S : ρ.toCMap.VFCurve n
  hS : S.IsSimple
  hSA : ((n + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S)
  hSB : det (τ.cls B) (τ.curveCls S) = det (τ.cls A) (τ.curveCls S)
  hd : τ.cls A - τ.cls B = τ.curveCls S
  hmax : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) ≤ det (τ.cls A) (τ.curveCls S)
  hedge : ∀ A' : Finset G.Dart, ρ.toCMap.IsFamily A' →
    det (τ.cls A') (τ.curveCls S) = det (τ.cls A) (τ.curveCls S) →
    τ.cls A' = τ.cls A ∨ τ.cls A' = τ.cls B
  T : ℤ × ℤ
  hTΓ : det T (τ.curveCls S) = 1
  hσk : (k : ℤ) ≤ det (τ.cls A) T
  hβ : (k : ℤ) + ℓ - 1 ≤ (n + 1 : ℤ) - det (τ.cls A) T
  n' : ℕ
  S' : ρ.toCMap.VFCurve n'
  hS' : S'.IsSimple
  hS'A : ((n' + 1 : ℕ) : ℤ) = det (τ.cls A) (τ.curveCls S')
  hδ : det (τ.curveCls S') (τ.curveCls S) ≠ 0
  hshort : ∀ a₀ : ℤ, 0 ≤ a₀ → a₀ * |det (τ.curveCls S') (τ.curveCls S)| ≤ n' + 1 →
    a₀ ≤ n + 1 - k

end GNW.CMap.TorusCoords
end Source_TorusFiveData

section Source_TorusFiveDiscJDisc
open Classical

namespace GNW.Five

open GNW GNW.FiveDisc

universe u

namespace RowGraph

variable {Rg : RowGraph.{u}} {V0 : Type*} {G : SimpleGraph V0}

 
structure JDisc (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge) where
  Sh : Shape Fr
  r₁_eq : Sh.r₁ = JR.r₁
  h_eq : Sh.h = JR.h
  p_eq : Sh.p = JR.p
  q_eq : Sh.q = JR.q
  mem_R : ∀ u, u ∈ Sh.R ↔ (Sh.be = true ∧ u = Sh.eb) ∨ (Sh.te = true ∧ u = Sh.et) ∨ JR.Seg u
  be_iff : Sh.be = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.eb
  te_iff : Sh.te = true ↔ ∃ z, JR.Inner z ∧ Fr.adj z Sh.et
  inner_adj : ∀ z w, JR.Inner z → Fr.adj z w → w ∈ Sh.R
  D : PDisc Rg.X Sh.nT
  verts : D.Γ.verts = insert D.ω Sh.R
  ω_not : D.ω ∉ Sh.R
  adj : ∀ u w, u ∈ Sh.R → w ∈ Sh.R → (D.Γ.adj u w ↔ Fr.adj u w)
  t_eq : ∀ j : Fin Sh.nT, D.t j = Sh.term j

 
theorem JRows.exists_jdisc (Fr : CoverFrame Rg G) {gs ge : Rg.X} (JR : Rg.JRows gs ge)
    (hfin : (Rg.Jset gs ge).Finite) : Nonempty (JDisc Fr JR) := by
  obtain ⟨Sh, h1, h2, h3, h4, h5, h6, h7, h8⟩ := JR.exists_shape Fr hfin
  obtain ⟨D, hv, hω, hadj, ht⟩ := Sh.exists_pdisc
  exact ⟨⟨Sh, h1, h2, h3, h4, h5, h6, h7, h8, D, hv, hω, hadj, ht⟩⟩

 

theorem exists_discs_of_rewiring [Finite V0] (Fr : CoverFrame Rg G) {Pm Qm : Rg.X}
    (hRP : Rg.RewiringPoints Pm Qm) :
    ∃ (JRp : Rg.JRows (Rg.next Pm) (Rg.next Qm)) (JRm : Rg.JRows Pm Qm)
      (_ : JDisc Fr JRp) (_ : JDisc Fr JRm),
      JRp.p (Rg.row Pm) = Rg.next Pm ∧ JRp.p (Rg.row Qm) = Rg.next Qm ∧
      JRm.q (Rg.row Pm) = Rg.next Pm ∧ JRm.q (Rg.row Qm) = Rg.next Qm ∧
      JRp.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRp.r₁ + JRp.h ∧
      JRm.r₁ ≤ Rg.row Pm ∧ Rg.row Qm < JRm.r₁ + JRm.h ∧
      (∀ z u, (JRp.Inner z ∨ JRm.Inner z) → (JRp.Seg u ∨ JRm.Seg u) →
        Fr.proj u = Fr.proj z → u = z) ∧
      (∀ z u, JRp.Inner z → JRm.Seg u → Fr.proj u ≠ Fr.proj z) ∧
      (∀ z u, JRm.Inner z → JRp.Seg u → Fr.proj u ≠ Fr.proj z) := by
  obtain ⟨hfp, hfm, JRp, JRm, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_JRows_rewiring Fr hRP
  obtain ⟨Dp⟩ := JRp.exists_jdisc Fr hfp
  obtain ⟨Dm⟩ := JRm.exists_jdisc Fr hfm
  exact ⟨JRp, JRm, Dp, Dm, h1, h2, h3, h4, h5, h6, h7, h8,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).1,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).2.1,
    fun z u => (proj_inner_seg Fr hRP JRp JRm (z := z) (u := u)).2.2⟩

end RowGraph

end GNW.Five
end Source_TorusFiveDiscJDisc

section Source_TorusTightStrip
open Equiv Function

namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 

theorem exists_strip {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') :=
  T.exists_strip_pf hx hl hx' hl'

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightStrip
