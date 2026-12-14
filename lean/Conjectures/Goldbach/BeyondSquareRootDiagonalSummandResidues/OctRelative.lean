import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctCut
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctStep
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctStrong

/-!
Relative octahedron estimate by deletion of sparse edges.
The cut-norm input always stays at the original all-false edge.
-/

namespace GBDiag.Oct
open Finset MrtTt2018
open scoped BigOperators

section
variable {P : ℕ} [NeZero P] {ρ f : ZMod P → ℝ} {S : Finset Edge}
variable {h : Edge → Trip (ZMod P) → ℝ} {j : Edge}

private def Supported (ρ f : ZMod P → ℝ) (S : Finset Edge)
    (h : Edge → Trip (ZMod P) → ℝ) : Prop :=
  origin ∉ S ∧ (∀ v, h origin v = f (∑ i, v i)) ∧
    ∀ e v, |h e v| ≤ envelope ρ (insert origin S) e v

private theorem Supported.erase (hh : Supported ρ f S h) (hj : j ∈ S) :
    Supported ρ f (S.erase j) (replaceEdge h j) := by
  have hne : origin ≠ j := fun he => hh.1 (he.symm ▸ hj)
  refine ⟨fun he => hh.1 (mem_erase.mp he).2, ?_, ?_⟩
  · intro v
    simpa [replaceEdge, hne] using hh.2.1 v
  · intro e v
    by_cases he : e = j
    · subst e
      simpa [envelope, hne.symm] using replaceEdge_same h j v
    · simpa [replaceEdge, he, envelope] using hh.2.2 e v

private theorem Supported.dense (hh : Supported ρ f S h) (hempty : S = ∅)
    {δ : ℝ} (hc : CutSmall3 P f δ) : |GBDiag.Oct.count h| ≤ 8 * δ := by
  refine count_dense hc hh.2.1 fun e he v => ?_
  simpa [envelope, he, hempty] using hh.2.2 e v

private theorem Supported.lift (hh : Supported ρ f S h) (hj : j ∈ S)
    {η τ : ℝ} (hlf : Grid ρ η) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hη3 : 3 * η ≤ τ) (hη8 : 2 ^ 7 * 256 * η ≤ τ ^ 8)
    (hsm : |GBDiag.Oct.count (replaceEdge h j)| ≤ τ) :
    (GBDiag.Oct.count h) ^ 2 ≤ 8 * τ := by
  let T := univ.filter (fun e => turn j e ∈ insert origin S)
  let r := fun e => h (turn j e)
  have hr (e v) : |r e v| ≤ envelope ρ T e v := by
    simpa [r, T, envelope] using hh.2.2 (turn j e) v
  have h0 (v) : |h j v| ≤ ρ (∑ i, v i) := by
    simpa [envelope, hj] using hh.2.2 j v
  rw [count_replace] at hsm
  rw [count_turn _ j]
  have hs := strong hlf r (envelope_admissible hr)
  exact edge_step hlf hη hη1 hη3 hη8 hr ((le_abs_self _).trans hsm) hs (h j) h0

end

private theorem deletion (n : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
    ∀ (P : ℕ) [NeZero P] (ρ f : ZMod P → ℝ),
      Grid ρ η → CutSmall3 P f δ →
      ∀ (S : Finset Edge) (h : Edge → Trip (ZMod P) → ℝ), S.card ≤ n →
      Supported ρ f S h → |GBDiag.Oct.count h| ≤ γ := by
  induction n generalizing γ with
  | zero =>
    refine ⟨γ / 8, 1, by positivity, one_pos, ?_⟩
    intro P inst ρ f _ hc S h hcard hh
    have he : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact (hh.dense he hc).trans_eq (by ring)
  | succ n ih =>
    let τ := γ ^ 2 / 8
    have hτ : 0 < τ := by unfold τ; positivity
    obtain ⟨δ, η, hd, he, hsmall⟩ := ih τ hτ
    let δ' := min δ (γ / 8)
    let η' := min η (min 1 (min (τ / 3) (τ ^ 8 / (2 ^ 7 * 256))))
    have hd' : 0 < δ' := by unfold δ'; positivity
    have he' : 0 < η' := by unfold η'; positivity
    refine ⟨δ', η', hd', he', ?_⟩
    intro P inst ρ f hlf hc S h hcard hh
    rcases S.eq_empty_or_nonempty with hS|⟨j,hj⟩
    · have hδ := min_le_right δ (γ / 8)
      exact (hh.dense hS hc).trans (by unfold δ'; linarith)
    have hnext : (S.erase j).card ≤ n := by
      rw [card_erase_of_mem hj]
      omega
    have hlarge : Grid ρ η := ⟨hlf.1, fun t => (hlf.2 t).trans (min_le_left _ _)⟩
    have hc' : CutSmall3 P f δ := cutSmall3_mono hc (min_le_left _ _)
    have hsm := hsmall P ρ f hlarge hc' (S.erase j) _ hnext (hh.erase hj)
    have hcap : η' ≤ min 1 (min (τ / 3) (τ ^ 8 / (2 ^ 7 * 256))) := min_le_right _ _
    obtain ⟨h1, h3, h8⟩ := (show η' ≤ 1 ∧ η' ≤ τ / 3 ∧ η' ≤ τ ^ 8 / (2 ^ 7 * 256)
        from by simpa only [le_min_iff] using hcap)
    have hb := hh.lift hj hlf he'.le h1 (by linarith : 3 * η' ≤ τ)
      (by linarith : 2 ^ 7 * 256 * η' ≤ τ ^ 8) hsm
    apply le_of_sq_le_sq _ hγ.le
    rw [sq_abs]
    exact hb.trans_eq (by unfold τ; ring)

theorem relative (γ : ℝ) (hγ : 0 < γ) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ (P : ℕ) [NeZero P] (ρ f : ZMod P → ℝ),
      Grid ρ η → (∀ x, |f x| ≤ ρ x) → MrtTt2018.CutSmall3 P f δ →
      |GBDiag.Oct.count (P := P) (fun _ v => f (∑ i, v i))| ≤ γ := by
  obtain ⟨δ, η, hd, he, hmain⟩ := deletion (univ.erase origin).card γ hγ
  refine ⟨δ, η, hd, he, ?_⟩
  intro P inst ρ f hlf hf hc
  refine hmain P ρ f hlf hc (univ.erase origin) _ le_rfl ?_
  refine ⟨notMem_erase _ _, fun _ => rfl, fun e v => ?_⟩
  rw [insert_erase (mem_univ origin)]
  simpa [envelope] using hf (∑ i, v i)

end GBDiag.Oct
