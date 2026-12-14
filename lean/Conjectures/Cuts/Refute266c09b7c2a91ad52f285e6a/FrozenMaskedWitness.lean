import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.DeepVaughan
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.MaskAssembly
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcIndex
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcMeasurability
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FourierSelection
import Mathlib.Tactic.Linarith

open MeasureTheory Set Finset
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval

namespace SignedArcs

noncomputable def smallArc (X : ℝ) (Q : ℕ) : Set ℝ :=
  {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ (Q : ℝ)/X}

noncomputable def grownArc (X P : ℝ) : Set ℝ :=
  {x : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ 2*P/((q : ℝ)*X)}

noncomputable def deepBound (X P A : ℝ) : ℝ :=
  10016 * (2*X/Real.sqrt P + X^(4/5 : ℝ)) * (Real.log X)^4 * A

noncomputable def maskedPeak (S : ℝ → ℂ) (a : ℝ) (old : Set ℝ) (n : ℤ) : ℂ :=
  flightFourier (maskedSquare S (oldᶜ ∩ {x : ℝ | a ≤ ‖S x‖})) n

noncomputable def grownAnnulus (S : ℝ → ℂ) (old grown : Set ℝ) (n : ℤ) : ℂ :=
  ∫ x in (Set.Ioc (0 : ℝ) 1 \ old) ∩ grown, S x ^ 2 * e (-(n : ℝ)*x)

theorem phase_flight (n : ℤ) (x : ℝ) :
    e (-(n : ℝ)*x) = Complex.exp (((2 * Real.pi * (-(n : ℝ)*x) : ℝ) : ℂ) * Complex.I) := by
  simp [e]

theorem windowLogPrimeSum_continuous (w : ℝ → ℂ) (X : ℝ) :
    Continuous (windowLogPrimeSum w X) := by
  rw [windowLogPrimeSum_eq_expSum]
  exact continuous_expSum _ _

theorem deepBound_pointwise (w : ℝ → ℂ) {X P x A B : ℝ}
    (hX : 2 ≤ X) (hP : 0 < P) (hsep : 2*P < X) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hw' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv w u‖ ≤ A)
    (hwB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖w u‖ ≤ B) (hout : x ∉ grownArc X P) :
    ‖windowLogPrimeSum w X x‖ ≤ deepBound X P A := by
  apply deep_arc_weighted_vaughan w hX hP (by linarith) hw h0 h1 hw' hwB
  intro q hq
  apply lt_of_not_ge
  intro hd
  exact hout ((explicit_enlarged_arc_iff hx hP.le hsep).mp ⟨q,hq,hd⟩)

set_option maxHeartbeats 1000000 in
theorem mask_peak_estimate (w : ℝ → ℂ) {X P a A B b K : ℝ} (Q : ℕ) (F : Finset ℤ)
    (hX : 2 ≤ X) (hP : 0 < P) (hsep : 2*P < X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (h1 : w 1 = 0)
    (hw' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv w u‖ ≤ A)
    (hwB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖w u‖ ≤ B)
    (hbudget : deepBound X P A ^ 2 * (X*(B*Real.log X)^2) < (F.card : ℝ)*b^2)
    (hsmall : a^2 * (8*P^2/X) ≤ b)
    (hmain : ∀ n ∈ F, (grownAnnulus (windowLogPrimeSum w X) (smallArc X Q) (grownArc X P) n).re ≤ -K-2*b) :
    ∃ n ∈ F, (maskedPeak (windowLogPrimeSum w X) a (smallArc X Q) n).re ≤ -K := by
  let S := windowLogPrimeSum w X
  let old := smallArc X Q
  let grown := grownArc X P
  let L := {x : ℝ | a ≤ ‖S x‖}
  let D := (oldᶜ \ grown) ∩ L
  have hXp : 0 < X := by linarith
  have hS := windowLogPrimeSum_continuous w X
  have hL : MeasurableSet L := measurableSet_le continuous_const.measurable hS.norm.measurable
  have hOld : MeasurableSet old := measurable_indexed_arcs (· ≤ Q) (fun _ => (Q : ℝ)/X)
  have hGrown : MeasurableSet grown := measurable_indexed_arcs
    (fun q => (q : ℝ) ≤ P) (fun q => 2*P/((q : ℝ)*X))
  have hD : MeasurableSet D := (hOld.compl.diff hGrown).inter hL
  have hM : 0 ≤ deepBound X P A := by unfold deepBound; positivity
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ D → ‖S t‖ ≤ deepBound X P A :=
    fun t ht hD => deepBound_pointwise w hX hP hsep ht hw h0 h1 hw' hwB hD.1.2
  let err : ℤ → ℂ := fun n =>
    maskedPeak S a old n - grownAnnulus S old grown n - flightFourier (maskedSquare S D) n
  refine signed_peak_select_masked_square F S D hD hS (deepBound X P A) b K hM hb hbound
    (maskedPeak S a old) (grownAnnulus S old grown) err ?_ ?_ hmain ?_
  · apply lt_of_le_of_lt _ hbudget
    exact mul_le_mul_of_nonneg_left (windowLogPrimeSum_energy w (by linarith) hB hwB) (sq_nonneg _)
  · intro n _
    unfold err
    abel
  · intro n _
    have hn : ∀ t : ℝ, ‖e (-(n : ℝ)*t)‖ = 1 := fun t => norm_e _
    have hc := continuous_e.comp (continuous_const.mul continuous_id :
      Continuous (fun t : ℝ => -(n : ℝ)*t))
    have h := signed_masks_split_error S (fun t => e (-(n : ℝ)*t)) a old grown hOld hGrown
      hS hc hn (8*P^2/X) (by positivity) (enlarged_arcs_volume hXp hP.le)
    have hInd (T : Set ℝ) (t : ℝ) : T.indicator (fun x => S x ^ 2 * e (-(n : ℝ)*x)) t =
        maskedSquare S T t * e (-(n : ℝ)*t) := by
      by_cases ht : t ∈ T <;> simp [maskedSquare, ht]
    apply le_trans _ hsmall
    simpa only [err, maskedPeak, flightFourier, grownAnnulus, ← phase_flight, ← hInd, D, L] using h

end SignedArcs
