import Conjectures.Erdos.P838.TreePack
import Conjectures.Erdos.P838.BandData
import Conjectures.Erdos.P838.Scale

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def bandBudget (P : Finset Pt) (step width : ℝ) (r : ℕ) : ℝ :=
  breakAt P step (r + 1) - breakAt P step r + 4 * width

def selectedBandRules (P : Finset Pt) (step : ℝ) (B : Finset ℕ) (p η : ℝ)
    (hp : 0 < p) (hη : 0 < η) : Tree.Rules where
  cost := minGap P
  edge := fun a b => ∃ r ∈ B, OnBand P (breakAt P step r) (breakAt P step (r + 1)) a b
  p := p
  η := η
  pos := hp
  tol := hη

def SelectedBandSampling : Prop :=
  ∀ {γ δ w β ε : ℝ}, 0 < γ → γ ≤ 1 → 0 < w → w < δ → 0 < β → (hε : 0 < ε) → ε ≤ 1 →
    ∃ M₀ > 0, ∀ (M : ℝ) (hM : 0 < M), M₀ ≤ M →
      ∃ L₀ ≥ M, ∀ (P S : Finset Pt) (hL : 0 < lnN P.card), L₀ ≤ lnN P.card →
        chainScore P ≤ 70 →
        BandData P S (β * lnN P.card) (δ * lnN P.card) (w * lnN P.card) →
        γ * lnN P.card ≤ lnN S.card →
        ∃ (B : Finset ℕ), B ⊆ range (bandCount P (β * lnN P.card)) ∧
          ∃ T ⊆ S, T.Nonempty ∧
            (M / lnN P.card) * lnN S.card - 4 * ε * M ≤ lnN T.card ∧
            lnN T.card ≤ 2 * M ∧
            Tree.Admissible (selectedBandRules P (β * lnN P.card) B (M / lnN P.card)
              (ε * lnN P.card) (div_pos hM hL) (mul_pos hε hL)) T ∧
            (∑ r ∈ B, bandBudget P (β * lnN P.card) (w * lnN P.card) r) ≤
              (M / lnN P.card) * (∑ r ∈ range (bandCount P (β * lnN P.card)),
                bandBudget P (β * lnN P.card) (w * lnN P.card) r) + ε * M * lnN P.card

theorem BandData.incoming_exp_le_one {P S : Finset Pt} {step ell w : ℝ}
    (d : BandData P S step ell w) {b : Pt} (hb : b ∈ S) :
    (∑ a ∈ S.filter (fun a => x a < x b), Real.exp (-minGap P a b)) ≤ 1 :=
  (d.thin b hb).trans (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (d.width_pos.trans d.width_lt).le))

theorem bandBudget_nonneg {P : Finset Pt} {step w : ℝ} (hstep : 0 ≤ step) (hw : 0 ≤ w) (r : ℕ) :
    0 ≤ bandBudget P step w r := by
  have hm := breakAt_mono P hstep (Nat.le_succ r)
  unfold bandBudget
  linarith

theorem bandBudget_le {P : Finset Pt} {step w : ℝ} (hstep : 0 ≤ step) (r : ℕ) :
    bandBudget P step w r ≤ step + 4 * w := by
  unfold bandBudget
  linarith only [breakAt_incr_le P hstep r]

theorem bandTotal_eq_lnN_prodCount {P : Finset Pt} (hP : P.Nonempty) :
    bandTotal P = lnN (prodCount P) := by
  rw [prodCount, lnN_mul (chains_pos true hP) (chains_pos false hP)]
  rfl

theorem sum_bandBudget {P : Finset Pt} (hP : P.Nonempty) {step w : ℝ} (hstep : 0 < step) :
    (∑ r ∈ range (bandCount P step), bandBudget P step w r) =
      bandTotal P + 4 * w * bandCount P step := by
  have aux (q : ℕ) :
      (∑ r ∈ range q, bandBudget P step w r) =
        breakAt P step q - breakAt P step 0 + 4 * w * q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [sum_range_succ, ih, bandBudget, Nat.cast_succ]
      ring
  rw [aux, breakAt_end P hstep, breakAt_zero hP, sub_zero]

theorem selectedBand_normalized_degree {P T : Finset Pt} {B : Finset ℕ} {L M ε step : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε)
    (h : Tree.Admissible (selectedBandRules P step B (M / L) (ε * L)
      (div_pos hM hL) (mul_pos hε hL)) T) :
    ∀ a ∈ T, ∀ t ≥ 0,
      ((laterWithin T (fun i j => minGap P i j / L) a t).card : ℝ) ≤
        Real.exp ((t + 8 * ε) * M) := by
  intro a ha t ht
  have he : laterWithin T (fun i j => minGap P i j / L) a t =
      laterWithin T (minGap P) a (t * L) := by
    ext b
    simp only [mem_laterWithin, div_le_iff₀ hL]
  rw [he]
  have hd := h.degree a ha (t * L) (mul_nonneg ht hL.le)
  change ((laterWithin T (minGap P) a (t * L)).card : ℝ) ≤
    Real.exp (M / L * (t * L + 8 * (ε * L))) at hd
  have he' : M / L * (t * L + 8 * (ε * L)) = (t + 8 * ε) * M := by
    field_simp [hL.ne']
  rwa [he'] at hd

end Erdos838
