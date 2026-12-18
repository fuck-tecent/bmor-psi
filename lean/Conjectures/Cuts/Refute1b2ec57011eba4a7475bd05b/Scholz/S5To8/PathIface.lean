import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Eq18Data
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.Defs

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S58

def hiMatBound (T : TruncData) (Rr Rc : ℕ) : ℤ :=
  (Fintype.card (Option T.σ) : ℤ) * T.Hc Rr * max 1 (max (Rr : ℤ) (4 * (Rc : ℤ)))

def hiDetBound (T : TruncData) (Rr Rc : ℕ) : ℤ :=
  ((Fintype.card (Option T.σ)).factorial : ℤ) *
    (hiMatBound T Rr Rc) ^ Fintype.card (Option T.σ)

set_option maxRecDepth 4096 in
structure PathData (T : TruncData) (i0 : ℕ) where

  Rr : ℕ
   
  Rc : ℕ
   
  R2 : ℕ
   
  R6 : ℕ
   
  R7 : ℕ
   
  R9 : ℕ
   
  R12 : ℕ
   
  Rfar : ℕ
   
  Gstar : ℕ
  hRr_pos : 1 ≤ Rr
  hRc_pos : 1 ≤ Rc
  hR2_pos : 1 ≤ R2
  hR6_pos : 1 ≤ R6
  hR7_pos : 1 ≤ R7
  hR9_pos : 1 ≤ R9
  hR12_pos : 16 ≤ R12
  hHi_R6 : ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T Rr Rc * (R2 : ℤ) < (R6 : ℤ)
  hHi_R7 : 10 * hiDetBound T Rr Rc < (R7 : ℤ)
  hHi_G : 4 * ((Fintype.card (Option T.σ) : ℤ) + 1) * hiDetBound T Rr Rc *
    (hiDetBound T Rr Rc + (R6 : ℤ)) < (2 : ℤ) ^ Gstar
  hR7_R9 : 10 * R7 < R9
  hR7_R12 : 4 * R7 ≤ R12
  hR6_G : R6 * R12 < 2 ^ Gstar
  hR7_G : 10 * R7 * R9 < 2 ^ Gstar
  hRfar_G : Rfar * R7 < 2 ^ Gstar
  hAi0_pos : 1 ≤ T.val (T.A i0)
  hBs_le_Ai0 : ∀ s, 1 ≤ s → s < i0 → T.val (T.B s) ≤ T.val (T.A i0)
  hBi0_ge : (2 : ℤ) ^ Gstar * T.val (T.A i0) ≤ T.val (T.B i0)
  hB_step : ∀ j, i0 ≤ j → j < T.r → (2 : ℤ) ^ Gstar * T.val (T.B j) ≤ T.val (T.B (j + 1))
  
  Node : Type
  [instNF : Fintype Node]
  [instND : DecidableEq Node]
  pos : Node → ℕ
  pos_inj : Function.Injective pos
  src : Node
  snk : Node
  pos_src : ∀ x, pos src ≤ pos x
  pos_snk : ∀ x, pos x ≤ pos snk
  ht : Node → ℤ
  ht_mono : ∀ x y, pos x ≤ pos y → ht x ≤ ht y
  hZ : Node → ZV T.σ
  hZ_val : ∀ x, evZ T.val (hZ x) = ht x
  hZ_coef : ∀ x o, |hZ x o| ≤ Rc
  
  mkL : ℕ → ℕ
  mkR : ℕ → ℕ
  mk_lt : ∀ j, mkL j < mkR j
  mkIn : ℕ → Node
  mkOut : ℕ → Node
  pos_mkIn : ∀ j, pos (mkIn j) = mkL j
  pos_mkOut : ∀ j, pos (mkOut j) = mkR j
   
  mk_disj : ∀ j j', 1 ≤ j → j ≤ T.r → 1 ≤ j' → j' ≤ T.r → j ≠ j' →
    mkR j ≤ mkL j' ∨ mkR j' ≤ mkL j
   
  hiMk_span : ∀ j, i0 < j → j ≤ T.r → ∀ x y : Node, pos x ≤ mkL j → mkR j ≤ pos y →
    T.val (T.B i0) ≤ 2 * (ht y - ht x) + 2
  midPos : ℕ
  midHt : ℤ
  mid_in : mkL i0 < midPos ∧ midPos < mkR i0
  midHt_between : ∀ x y : Node, pos x ≤ midPos → midPos ≤ pos y → ht x ≤ midHt ∧ midHt ≤ ht y
  
  Gate : Type
  [instGF : Fintype Gate]
  [instGD : DecidableEq Gate]
  head : Gate → Node
  head_inj : Function.Injective head
  sparent : Gate → Node
  sparent_lt : ∀ g, pos (sparent g) < pos (head g)
  span : Gate → ZV T.σ
  span_val : ∀ g, evZ T.val (span g) = ht (head g) - ht (sparent g)
  span_coef : ∀ g o, |span g o| ≤ Rc
   
  gateCol : Gate → ℕ
  gateCol_le : ∀ g, gateCol g ≤ T.r
  μ : Gate → Finset ℕ
  μ_iff : ∀ g j, j ∈ μ g ↔ 1 ≤ j ∧ j ≤ T.r ∧ pos (sparent g) ≤ mkL j ∧ mkR j ≤ pos (head g)
  P : Finset Gate
  D : Finset Gate
  P_sub_D : P ⊆ D
   
  μ_P : ∀ g, (μ g).Nonempty → g ∈ P
   
  head_inj_notD : ∀ g₁ g₂, g₁ ∉ D → g₂ ∉ D → g₁ ≠ g₂ →
    pos (head g₁) ≤ pos (sparent g₂) ∨ pos (head g₂) ≤ pos (sparent g₁)
   
  selP : T.Term → Finset Gate
  selP_sub : ∀ π, selP π ⊆ P
   
  hmiss : ∀ π j, 1 ≤ j → j ≤ T.r →
    (if j ∈ T.I π then (0 : ℕ) else 1) = ∑ g ∈ selP π, if j ∈ μ g then 1 else 0
   
  hD : 2 * m - 1 ≤ P.card → (D.card : ℝ) ≤ 2 * m + 2 ^ 30 * (q : ℝ) ^ 3
   
  Xh : Finset Node
  hXh_card : 2 * m - 1 ≤ P.card → (Xh.card : ℝ) ≤ 2 ^ 29 * (q : ℝ) ^ 3
  
  Ω : Type
  [instOF : Fintype Ω]
  [instOD : DecidableEq Ω]
  os : Ω → Node
  ot : Ω → Node
  dl : Ω → ZV T.σ
  os_le_ot : ∀ o, pos (os o) ≤ pos (ot o)
  dl_self : ∀ o, os o = ot o → dl o = 0
  dl_coef : ∀ o o', |dl o o'| ≤ Rc
  dl_val : ∀ o, |evZ T.val (dl o)| ≤ R2 * T.val (T.A i0)
   
  os_out : ∀ o j, ¬ (mkL j < pos (os o) ∧ pos (os o) < mkR j)
  ot_out : ∀ o j, ¬ (mkL j < pos (ot o) ∧ pos (ot o) < mkR j)
   
  concat : ∀ o₁ o₂, ot o₁ = os o₂ → ∃ o, os o = os o₁ ∧ ot o = ot o₂ ∧ dl o = dl o₁ + dl o₂
   
  Mand : Node → Node → Node → Prop
  split : ∀ u w v, Mand u w v → ∀ o, os o = u → ot o = v →
    ∃ o₁ o₂, os o₁ = u ∧ ot o₁ = w ∧ os o₂ = w ∧ ot o₂ = v ∧ dl o = dl o₁ + dl o₂
   
  mand_mk : ∀ j, 1 ≤ j → j ≤ T.r → ∀ o, pos (os o) ≤ mkL j → mkR j ≤ pos (ot o) →
    Mand (os o) (mkIn j) (ot o) ∧ Mand (os o) (mkOut j) (ot o)
   
  Lconn : Node → Prop
  Lconn_src : Lconn src
  Lconn_snk : Lconn snk
  Lsrc : ∀ u, Lconn u → ∃ o, os o = src ∧ ot o = u
  Lsnk : ∀ u, Lconn u → ∃ o, os o = u ∧ ot o = snk
   
  Lpath_far : ∀ u v, Lconn u → Lconn v → pos u ≤ pos v →
    (Rfar : ℤ) * T.val (T.A i0) < ht v - ht u → ∃ o, os o = u ∧ ot o = v
  os_L : ∀ o, Lconn (os o)
  ot_L : ∀ o, Lconn (ot o)
   
  dc : ZV T.σ
  Lfull : ∀ o, os o = src → ot o = snk →
    ∃ π ∈ T.pres (T.en (i0 - 1)), toQ (T.d π - (dc + dl o)) ∈ relSpace T.val Rr
  
  Ξ : Type
  [instXF : Fintype Ξ]
  [instXD : DecidableEq Ξ]
  xs : Ξ → Node
  xt : Ξ → Node
  xs_lt : ∀ ξ, pos (xs ξ) < pos (xt ξ)
  xs_L : ∀ ξ, Lconn (xs ξ)
  xt_L : ∀ ξ, Lconn (xt ξ)
  xs_out : ∀ ξ j, ¬ (mkL j < pos (xs ξ) ∧ pos (xs ξ) < mkR j)
  xt_out : ∀ ξ j, ¬ (mkL j < pos (xt ξ) ∧ pos (xt ξ) < mkR j)
  dx : Ξ → ZV T.σ
  dx_coef : ∀ ξ o, |dx ξ o| ≤ Rc
  slots : Ξ → Finset Gate
  last : Ξ → Gate
  last_mem : ∀ ξ, last ξ ∈ slots ξ
  head_last : ∀ ξ, head (last ξ) = xt ξ
   
  excCol : Ξ → ℕ
  excCol_ge : ∀ ξ, i0 ≤ excCol ξ
  excCol_le_r : ∀ ξ, excCol ξ ≤ T.r
  gateCol_last_ge : ∀ ξ, i0 ≤ gateCol (last ξ)
  gateCol_last_le : ∀ ξ, gateCol (last ξ) ≤ excCol ξ
   
  slots_disj : ∀ ξ, ∀ g ∈ slots ξ, ∀ g' ∈ slots ξ, g ≠ g' →
    pos (head g) ≤ pos (sparent g') ∨ pos (head g') ≤ pos (sparent g)
  slots_in : ∀ ξ, ∀ g ∈ slots ξ, pos (xs ξ) ≤ pos (sparent g) ∧ pos (head g) ≤ pos (xt ξ)
   
  slots_D : ∀ ξ, ∀ g ∈ slots ξ, g ≠ last ξ → g ∈ D
   
  slots_no_skip_not_P : ∀ ξ, (∀ j, 1 ≤ j → j ≤ T.r → ∀ g ∈ slots ξ, j ∉ μ g) →
    ∀ g ∈ slots ξ, g ∉ P
   
  intNodes : Ξ → Finset Node
  intNodes_ht : ∀ ξ, ∀ u ∈ intNodes ξ, ht (xs ξ) ≤ ht u ∧ ht u ≤ ht (sparent (last ξ))
  unique_of_no_Xh : ∀ ξ₁ ξ₂, last ξ₁ = last ξ₂ → last ξ₁ ∉ D →
    (∀ g ∈ slots ξ₁, g ∉ P) → (∀ g ∈ slots ξ₂, g ∉ P) →
    Disjoint (intNodes ξ₁) Xh → Disjoint (intNodes ξ₂) Xh → ξ₁ = ξ₂
   
  dx_Δ : ∀ ξ, ∃ κ : ℤ, toQ (dx ξ - (hZ (xt ξ) - hZ (xs ξ)) - κ • oneZ) ∈ relSpace T.val Rr
   
  Δ_slots : ∀ ξ, ∃ κ : ℤ,
    toQ (hZ (xt ξ) - hZ (xs ξ) - ∑ g ∈ slots ξ, span g - κ • oneZ) ∈ relSpace T.val Rr
   
  skip_iff : ∀ ξ j, 1 ≤ j → j ≤ T.r →
    ((pos (xs ξ) ≤ mkL j ∧ mkR j ≤ pos (xt ξ)) ↔ ∃ g ∈ slots ξ, j ∈ μ g)
   
  Ends : Finset Node
  ends_card : (Ends.card : ℝ) < 2 ^ 340 * K
  xs_mem : ∀ ξ, xs ξ ∈ Ends
  xt_mem : ∀ ξ, xt ξ ∈ Ends
  
  lp0 : T.Term → Ω
  seg : T.Term → List (Ξ × Ω)
   
  shT : T.Term → Multiset (T.Tr × ℕ)
  os_lp0 : ∀ π, os (lp0 π) = src
   
  seg_head : ∀ π (h : 0 < (seg π).length), xs ((seg π)[0]'h).1 = ot (lp0 π)
  seg_in : ∀ π, ∀ b ∈ seg π, xt b.1 = os b.2
  seg_next : ∀ π k (h : k + 1 < (seg π).length),
    ot ((seg π)[k]'(by omega)).2 = xs ((seg π)[k + 1]'h).1
  seg_last : ∀ π, ((seg π).getLast?.map (fun b => ot b.2)).getD (ot (lp0 π)) = snk
   
  d_eq : ∀ π, toQ (T.d π - (dc + dl (lp0 π) + ((seg π).map (fun b => dx b.1 + dl b.2)).sum +
    ((shT π).map (fun x => (2 ^ x.2 : ℤ) • T.e (T.U x.1))).sum)) ∈ relSpace T.val Rr
   
  I_eq : ∀ π j, 1 ≤ j → j ≤ T.r → (j ∈ T.I π ↔ ∀ b ∈ seg π, ¬ ∃ g ∈ slots b.1, j ∈ μ g)
   
  exc_high : ∀ π, seg π ≠ [] → π ∉ T.pres (T.en (i0 - 1))
   
  excCol_le_col : ∀ t, ∀ π ∈ T.pres t, ∀ b ∈ seg π, excCol b.1 ≤ T.col t
   
  sh_high : ∀ π, ∀ x ∈ shT π, i0 ≤ T.col x.1
  sh_before : ∀ t, ∀ π ∈ T.pres t, ∀ x ∈ shT π, T.col x.1 ≤ T.col t
  
  reattach : ∀ t, i0 ≤ T.col t → ∀ π ∈ T.pres t, ∀ b ∈ seg π, ∀ o₁ o₂,
    os o₁ = src → ot o₁ = xs b.1 → os o₂ = xt b.1 → ot o₂ = snk →
    ∃ π' ∈ T.pres t, lp0 π' = o₁ ∧ seg π' = [(b.1, o₂)] ∧ shT π' = 0
   
  reattach_new : ∀ t, i0 ≤ T.col t → ∀ π ∈ T.pres t, ∀ b ∈ seg π, excCol b.1 = T.col t →
    ∀ o₁ o₂, os o₁ = src → ot o₁ = xs b.1 → os o₂ = xt b.1 → ot o₂ = snk →
    ∃ π' ∈ T.newTerms t, lp0 π' = o₁ ∧ seg π' = [(b.1, o₂)] ∧ shT π' = 0
   
  reattach_excCol : ∀ ξ o₁ o₂, os o₁ = src → ot o₁ = xs ξ → os o₂ = xt ξ → ot o₂ = snk →
    ∃ π' ∈ T.newTerms (T.en (excCol ξ)), lp0 π' = o₁ ∧ seg π' = [(ξ, o₂)] ∧ shT π' = 0
   
  replace : ∀ t, i0 ≤ T.col t → ∀ π ∈ T.newTerms t, ∀ o₀ (l : List Ω)
    (hl : l.length = (seg π).length),
    os o₀ = src → ot o₀ = ot (lp0 π) →
    (∀ k (h : k < l.length), os (l[k]'h) = os ((seg π)[k]'(by rw [← hl]; exact h)).2 ∧
      ot (l[k]'h) = ot ((seg π)[k]'(by rw [← hl]; exact h)).2) →
    ∃ π' ∈ T.newTerms t, lp0 π' = o₀ ∧ seg π' = ((seg π).map Prod.fst).zip l ∧ shT π' = shT π
   
  endObs : ∀ ξ o, os o = xt ξ → ot o = snk →
    ∃ π'' ∈ T.newTerms (T.en (gateCol (last ξ))), ∃ κ : ℤ,
      toQ (T.d π'' - (dc + span (last ξ) + dl o) - κ • oneZ) ∈ relSpace T.val Rr
  
  dp : ℕ → ℕ
  hdp : ∑ i ∈ Icc 1 T.r, dp i ≤ 2 ^ 300 * K
  card_gateCol_le : ∀ i, (Finset.univ.filter fun g : Gate => gateCol g = i).card ≤ dp i
  nrun : ℕ → ℕ
  nrun_le : ∀ i, nrun i ≤ dp i
  run : ℕ → ℕ → T.Tr
  run_col : ∀ i j, j < nrun i → T.col (run i j) = i
  run_mono : ∀ i j j', j ≤ j' → j' < nrun i → T.pres (run i j) ⊆ T.pres (run i j')
  run_st : ∀ i j, j < nrun i → T.pres (T.st i) ⊆ T.pres (run i j)
  run_en : ∀ i j, j < nrun i → T.pres (run i j) ⊆ T.pres (T.en i)
   
  en_rel : ∀ i, i0 ≤ i → i ≤ T.r → ∃ k : ℕ,
    toQ (T.e (T.U (T.en i)) - (2 ^ k : ℤ) • T.e (T.U (if nrun i = 0 then T.st i
      else run i (nrun i - 1)))) ∈ relSpace T.val Rr
   
  sh_run : ∀ i j, j < nrun i → ∀ π ∈ T.pres (run i j), ∀ x ∈ shT π, T.col x.1 = i →
    x.1 = T.st i ∨ ∃ j' < j, x.1 = run i j'
  sh_en : ∀ i, ∀ π ∈ T.pres (T.en i), ∀ x ∈ shT π, T.col x.1 = i →
    x.1 = T.st i ∨ ∃ j' < nrun i, x.1 = run i j'

instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : Fintype d.Node := d.instNF
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : DecidableEq d.Node := d.instND
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : Fintype d.Gate := d.instGF
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : DecidableEq d.Gate := d.instGD
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : Fintype d.Ω := d.instOF
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : DecidableEq d.Ω := d.instOD
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : Fintype d.Ξ := d.instXF
instance {T : TruncData} {i0 : Nat} (d : PathData T i0) : DecidableEq d.Ξ := d.instXD

end Scholz.S58
