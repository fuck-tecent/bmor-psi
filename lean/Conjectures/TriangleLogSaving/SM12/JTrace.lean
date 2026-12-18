import Conjectures.TriangleLogSaving.SM12.JMoment
import Conjectures.TriangleLogSaving.SM12.JCompare
import Conjectures.TriangleLogSaving.SM12.JApproach
import Conjectures.TriangleLogSaving.SM12.JCosts
import Conjectures.TriangleLogSaving.SM12.Holder

open Filter MeasureTheory Set Real
open scoped Topology

noncomputable section
namespace Mesh12.Jensen

variable {ι : Type} [Fintype ι]

/-- A weighted divisor statistic is continuous even at collisions. The stronger
two-point estimate holds on a full-measure set and has an L² coefficient. -/
theorem trace_control {D V : Set ℂ} {Y : (ι → ℝ) → ℂ → ℂ} {w : ℂ → ℂ}
    (hD : IsCompact D) (hDV : D ⊆ interior V)
    (hY : Regular V Y) (hsmall : Small D Y) (hw : Test D w) :
    ContinuousOn (fun x => trace D w (Y x)) (cube ι) ∧
    ∃ (M : (ι → ℝ) → ℝ) (S : Set (ι → ℝ)), MemLp M 2 (volume.restrict (cube ι)) ∧
      MeasurableSet S ∧ (∀ᵐ x ∂volume.restrict (cube ι), x ∈ S) ∧
      ∀ x ∈ cube ι, x ∈ S → ∀ y ∈ cube ι, y ∈ S →
        ‖trace D w (Y x) - trace D w (Y y)‖ ≤ dist x y * (M x + M y) := by
  have hsub := hDV.trans interior_subset
  obtain ⟨δ,C,hd,hd',hC,hlocal⟩ := moment hD hDV hY
  obtain ⟨L,hL,hLip⟩ := hY.2.2
  have hreg : Regular D Y :=
    ⟨hY.1.mono (fun _ h => ⟨h.1,hsub h.2⟩),
      fun x z hz => hY.2.1 x z (hsub hz),
      L,hL,fun x hx y hy z hz => hLip x hx y hy z (hsub hz)⟩
  have hclose (x) (hx : x ∈ cube ι) (y) (hy : y ∈ cube ι) :
      ∀ z ∈ D, ‖Y x z - Y y z‖ ≤ L * dist x y := fun z hz => hLip x hx y hy z (hsub hz)
  obtain ⟨B,hB,he⟩ := compare hD hw
  have hi (x) (hx : x ∈ cube ι) : IntegrableOn (fun z => log ‖Y x z‖) D :=
    int_log hD (fun z hz => (hreg.2.1 x z hz).1.continuousAt.continuousWithinAt)
      hd hd' (hlocal x hx).1
  have hctrl (x) (hx : x ∈ cube ι) (y) (hy : y ∈ cube ι) :
      ‖trace D w (Y x) - trace D w (Y y)‖ ≤ B * cost D (Y x) (Y y) :=
    he _ _ (hi x hx) (hi y hy) (approach hD hw (hreg.2.1 x)) (approach hD hw (hreg.2.1 y))
  constructor
  · intro x hx
    have ht : ContinuousAt (fun y => B * (1/δ * (L * dist y x)^δ * (C+C))) x := by
      exact continuousAt_const.mul ((continuousAt_const.mul
        ((continuousAt_const.mul (continuousAt_id.dist continuousAt_const)).rpow_const
          (Or.inr hd.le))).mul continuousAt_const)
    have ht' : Tendsto (fun y => B * (1/δ * (L * dist y x)^δ * (C+C))) (𝓝[cube ι] x) (𝓝 0) := by
      simpa only [ContinuousWithinAt, dist_self,mul_zero,Real.zero_rpow hd.ne',zero_mul] using ht.continuousWithinAt
        (s := cube ι)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine (hctrl y hy x hx).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    refine (cost_est hD _ _ (hreg.2.1 y) (hreg.2.1 x) hd hd'.le (by positivity)
      (hclose y hy x hx) (hlocal y hy).1 (hlocal x hx).1).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hlocal y hy).2 (hlocal x hx).2) (by positivity)
  · obtain ⟨M,hM,S,hS,ha,hmb⟩ := holder D Y hD hreg hsmall hd hd' hC hlocal
    refine ⟨_, S, hM.const_mul (B*L), hS, ha, ?_⟩
    intro x hx hx' y hy hy'
    obtain ⟨hix,hbx⟩ := hmb x hx hx'
    obtain ⟨hiy,hby⟩ := hmb y hy hy'
    have hinv (u : ι → ℝ) :
        (fun z => ‖Y u z‖^(-(1:ℝ))) = (fun z => ‖Y u z‖⁻¹) := by
      ext z; exact Real.rpow_neg_one _
    have hk := cost_est hD _ _ (hreg.2.1 x) (hreg.2.1 y) one_pos le_rfl (by positivity)
      (hclose x hx y hy) (by rw [hinv]; exact hix) (by rw [hinv]; exact hiy)
    rw [hinv,hinv,div_one,one_mul,Real.rpow_one] at hk
    refine (hctrl x hx y hy).trans ?_
    calc
      _ ≤ B * (L * dist x y * (M x + M y)) := mul_le_mul_of_nonneg_left
        (hk.trans (mul_le_mul_of_nonneg_left (add_le_add hbx hby) (by positivity))) hB.le
      _ = _ := by ring

end Mesh12.Jensen
