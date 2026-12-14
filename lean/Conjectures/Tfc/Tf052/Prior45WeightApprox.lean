import Conjectures.Tfc.Tf052.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

private def envelope (A : ℝ → ℝ) (j : ℕ) (r : ℝ) :=
  ⨅ t : ℝ, A t + (j:ℝ) * max (r-t) 0

private theorem lowerApprox {A : ℝ → ℝ} (h : Monotone A) (h0 : ∀ t, A 0 ≤ A t) :
    (∀ j, Continuous (envelope A j) ∧ Monotone (envelope A j) ∧ ∀ r, envelope A j r ≤ A r) ∧
      ∀ x, ContinuousAt A x → Tendsto (fun j => envelope A j x) atTop (𝓝 (A x)) := by
  have b (j : ℕ) (r : ℝ) : BddBelow (range fun t => A t+(j:ℝ)*max (r-t) 0) := by
    refine ⟨A 0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (h0 t).trans (le_add_of_nonneg_right (by positivity))
  have le (j : ℕ) (r : ℝ) : envelope A j r ≤ A r := by
    simpa [envelope] using ciInf_le (b j r) r
  constructor
  · intro j
    have d (x y : ℝ) : envelope A j x - (j:ℝ)*|x-y| ≤ envelope A j y := by
      apply le_ciInf
      intro t
      have d' : max (x-t) 0 ≤ max (y-t) 0 + |x-y| := by
        apply max_le
        · linarith [le_max_left (y-t) 0,le_abs_self (x-y)]
        · positivity
      rw [sub_le_iff_le_add]
      exact (ciInf_le (b j x) t).trans (by linarith [mul_le_mul_of_nonneg_left d' (Nat.cast_nonneg j)])
    refine ⟨?_,?_,le j⟩
    · apply Metric.continuous_iff.mpr
      intro x ε he
      refine ⟨ε/((j:ℝ)+1),by positivity,?_⟩
      intro y hy
      rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hy
      rw [Real.dist_eq,abs_lt]
      have dy := d x y
      rw [abs_sub_comm] at dy
      constructor <;> linarith [d y x,abs_nonneg (y-x)]
    · intro x y hxy
      apply le_ciInf
      intro t
      exact (ciInf_le (b j x) t).trans (by gcongr)
  · intro x hc
    apply tendsto_order.mpr
    refine ⟨?_,fun a ha => .of_forall fun j => (le j x).trans_lt ha⟩
    intro a ha
    obtain ⟨y,hy,hxy⟩ := ((hc.continuousWithinAt (s:=Iio x)).eventually (lt_mem_nhds ha) |>.and
      self_mem_nhdsWithin).exists
    have pos := sub_pos.mpr hxy
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((A y - A 0)/(x-y))] with j hj
    refine lt_of_lt_of_le hy (le_ciInf ?_)
    intro t
    rcases le_total y t with ht|ht
    · exact (h ht).trans (le_add_of_nonneg_right (by positivity))
    · have ht' := mul_le_mul_of_nonneg_left
        ((sub_le_sub_left ht x).trans (le_max_left (x-t) 0)) (Nat.cast_nonneg j : (0:ℝ) ≤ j)
      linarith [(div_le_iff₀ pos).mp hj,h0 t]

theorem approxWeight {A : ℝ → ℝ} (h : Monotone A) (h0 : ∀ t, A 0 ≤ A t)
    (hg : 0 < γ) (hc : 0<c) (hl : ∀ r : ℝ, 0 ≤ r → c*(1+r)^γ-C ≤ A r) :
    ∃ V : ℕ → ℝ → ℝ, (∀ j, Continuous (V j) ∧ StrictMono (V j) ∧ ∀ r : ℝ,
      0 ≤ r → c*(1+r)^γ-C ≤ V j r) ∧
      ∀ r : ℝ, 0 ≤ r → ContinuousAt A r →
      (∀ j, V j r ≤ A r + 1/((j:ℝ)+1)) ∧ Tendsto (fun j => V j r) atTop (𝓝 (A r)) := by
  obtain ⟨h1,h2⟩ := lowerApprox h h0
  let D := fun r : ℝ => c*(1+max r 0)^γ-C
  let S := fun r : ℝ => 1/(1+Real.exp (-r))
  have hd : Continuous D := by
    unfold D
    exact (continuous_const.mul ((continuous_const.add (continuous_id.max continuous_const)).rpow_const
      (fun _ => Or.inr hg.le))).sub continuous_const
  have hmd : Monotone D := by intro x y hxy; unfold D; gcongr
  have hms : StrictMono S := by
    intro x y hxy
    exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)
  let V := fun (j : ℕ) r => max (envelope A j r) (D r) + (1/((j:ℝ)+1))*S r
  refine ⟨V,?_,?_⟩
  · intro j
    refine ⟨((h1 j).1.max hd).add (continuous_const.mul (show Continuous S by unfold S; fun_prop (disch := intro x; positivity))),?_,?_⟩
    · intro x y hxy
      exact add_lt_add_of_le_of_lt (max_le_max ((h1 j).2.1 hxy.le) (hmd hxy.le))
        (mul_lt_mul_of_pos_left (hms hxy) (by positivity))
    · intro r hr
      have e : D r = c*(1+r)^γ-C := by simp [D,hr]
      rw [← e]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (by unfold S; positivity))
  intro r hr hz
  have le : D r ≤ A r := by simpa [D,hr] using hl r hr
  refine ⟨fun j => add_le_add (max_le ((h1 j).2.2 _) le) ?_,?_⟩
  · exact mul_le_of_le_one_right (by positivity) ((div_le_iff₀ (by positivity)).mpr (by simp; positivity))
  · simpa only [max_eq_left le,zero_mul,add_zero] using
      ((h2 r hz).max (tendsto_const_nhds (x:=D r))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (S r))
end TF45
