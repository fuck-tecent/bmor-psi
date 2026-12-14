import Conjectures.Tfc.Tf081.Trial
import Conjectures.Tfc.Tf081.BudgetDen
import Conjectures.Tfc.Tf081.SmallUnique
import Conjectures.Tfc.Tf086SmoothTests

/- The two compactness steps combine the TF082 optimizer limit with the
TF085 endpoint estimate, using the TF086 bubble characterization. -/
open MeasureTheory Filter Topology Set TF082Q
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF081

def Strong (F : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  Tendsto (fun n => eLpNorm (fun x => F n x - g x) 2 volume) atTop (𝓝 0)

structure UpperInput : Prop where
  upper_sub : ∀ {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X},
    0 < a → Tendsto k atTop (𝓝 r) → Tendsto e atTop (𝓝 0) → Tendsto s atTop (𝓝 t) →
    data a b k e s u y → ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ TF082.valid f ∧ TF082.decreasing f ∧
        Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
          (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
        (∀ z : ℝ, F (t/r) f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) < z)
  rawCap : ∀ {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X},
    0 < a → Tendsto k atTop (𝓝 r) → Tendsto e atTop (𝓝 0) → Tendsto s atTop (𝓝 t) →
    data a b k e s u y → ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ TF082.valid f ∧ TF082.decreasing f ∧
        Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
          (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
        (∀ z : ℝ, J f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) +
          Real.log (den (k (sub (j n))) (e (sub (j n))) (s (sub (j n))) (profile e u y (sub (j n)))) /
            (k (sub (j n)) * (e (sub (j n)))^2) < z)

theorem limitFixed (hup : UpperInput) {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r))
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y) (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    Tendsto (scaled k e s u y) atTop (𝓝 (S (t/r))) ∧
    ∃ (j : ℕ → ℕ) (g : TF085.Winner (t/r)), StrictMono j ∧
      Strong (fun n => profile e u y (sub (j n))) g.f ∧ S (t/r) = F (t/r) g.f := by
  obtain ⟨hq,h⟩ := finish ha hk he hs hd (hup.upper_sub ha hk he hs hd)
  obtain ⟨j,g,hj,⟨hg,⟨p,hr,hg'⟩,hm⟩,hstrong,_⟩ := h sub hsub
  let w : TF085.Winner (t/r) := ⟨g,p,(Tf086LocalProof.TF086transfer.adm_iff _).mpr hg,
    TF085.Winner.of_max (κ := κ) g hg hm,hg',hr⟩
  exact ⟨hq,j,w,hj,by simpa only [Strong,w,ENNReal.ofReal_ofNat] using hstrong,TF082.Seq.max_value hg hm⟩

theorem coef : κ = physicalKappa := by
  rw [← TF082Q.first_eq]
  unfold TfcTf000.AlphaZero.firstCoefficient TfcTf000.AlphaZero.kernelMassFactor physicalKappa
  norm_num only [Nat.cast_ofNat]
  conv_lhs => arg 1; ext a; rw [mul_comm (Real.Gamma (3/2))]



theorem winnerLimit {t : ℕ → ℝ} (ht : ∀ n, 0 < t n ∧ t n ≤ 1)
    (hl : Tendsto t atTop (𝓝 0)) (w : ∀ n, TF085.Winner (t n))
    (hs : ∀ n, S (t n) = F (t n) (w n).f) :
    Tendsto (fun n => S (t n)) atTop (𝓝 (Tf086LocalProof.TF082.J physicalKappa trialBubble)) ∧
    ∃ k : ℕ → ℕ, StrictMono k ∧ Strong (fun n => (w (k n)).f) trialBubble := by
  have hv n := (Tf086LocalProof.TF086transfer.adm_iff _).mp (w n).valid
  have hr (n : ℕ) : TF082.decreasing (w n).f :=
    ⟨(w n).r,(w n).dec.mono Ioi_subset_Ici_self,(w n).rep⟩
  have sharp := TF085.pairSharp ht hl (fun n => (w n).valid) (fun n => (w n).max)
    (fun n => ⟨(w n).r,(w n).rep⟩)
  have hu (n : ℕ) := (sharp _ (hv n) (hr n)).1
  have hb (n : ℕ) := (w n).original _ ((Tf086LocalProof.TF086transfer.adm_iff _).mp
    trialBubble_admissible)
  have hh (n : ℕ) : M (w n).f ≤ M trialBubble :=
    Tf086LocalProof.TF086c.penalty_trial (ht n).1 (hu n) (hb n)
  constructor
  · have h := tendsto_const_nhds (x := Tf086LocalProof.TF082.J physicalKappa trialBubble) (f := atTop (α := ℕ))
    have hl' := h.sub ((hl.mul_const (M trialBubble)).div_const 2)
    rw [zero_mul,zero_div,sub_zero] at hl'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl' h ?_ ?_
    · intro n
      dsimp only
      rw [hs n,F,TF082Q.J,coef]
      exact hb n
    · intro n
      have hmn : 0 ≤ M (w n).f := integral_nonneg fun _ => sq_nonneg _
      dsimp only
      rw [hs n,F,TF082Q.J,coef]
      exact (sub_le_self _ (div_nonneg (mul_nonneg (ht n).1.le hmn) (by norm_num))).trans (hu n)
  · obtain ⟨j,g,hj,hg,hdg,hJ,hl'⟩ := sharp_subsequence ht hl hv hr
      (fun v hv' hvd => (sharp v hv' hvd).1) hb
    obtain ⟨C,R,hC,hR,hg'⟩ := (sharp g hg hdg).2 hJ
    have hae := unique_bubble hg hC hR hg'
    have ht' : ∀ᵐ x ∂volume, Tendsto (fun n => (w (j n)).f x) atTop (𝓝 (trialBubble x)) := by
      filter_upwards [hae,hl'] with x hx hy
      rwa [← hx]
    have hs' := (TF082.sq_limit (F := fun n => (w (j n)).f)
      (fun n => hv (j n)) (fun n => hr (j n)) (fun n => hh (j n)) ht').2.2.2
    exact ⟨j,hj,by simpa only [Strong,ENNReal.ofReal_ofNat] using hs'⟩

end TF081
