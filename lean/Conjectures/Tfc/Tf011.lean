import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith

namespace TfcTf011Aux

open MeasureTheory Filter Topology

private lemma analytic_compact_support_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (h : ContDiff ℝ ⊤ φ) (hcs : HasCompactSupport φ) : φ = 0 := by
  have ha : AnalyticOnNhd ℝ φ Set.univ := contDiff_omega_iff_analyticOnNhd.mp h
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R₀ : ℝ := max R 0
  let i₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ (R₀ + 2)
  have hx₀ : R₀ + 1 < ‖x₀‖ := by
    have hnorm : ‖x₀‖ = |R₀ + 2| := by simp [x₀]
    rw [hnorm, abs_of_pos (by linarith [le_max_right R 0])]
    linarith
  have hzero : φ =ᶠ[𝓝 x₀] 0 := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin N) | R₀ + 1 < ‖x‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    change φ x = 0
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R :=
      hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R 0]
  have heq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x₀) hzero
  funext x
  exact heq (Set.mem_univ x)

private lemma radial_submodule_and_closed {N : ℕ} :
    let X := EuclideanSpace ℝ (Fin N)
    let rad : (X → ℝ) → Prop := fun f => ∃ g : ℝ → ℝ, ∀ᵐ x ∂volume, f x = g ‖x - 0‖
    let Y := Lp ℝ 2 (volume : Measure X)
    ∃ H : Submodule ℝ Y, IsClosed (H : Set Y) ∧ ∀ f : Y, f ∈ H ↔ rad (fun x => f x) := by
  intro X rad Y
  let H : Submodule ℝ Y :=
    { carrier := {f : Y | rad (fun x => f x)},
      zero_mem' := by
        refine ⟨fun _ => 0, ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x hx
        exact hx,
      smul_mem' := by
        intro c f ⟨g, hg⟩
        refine ⟨fun r => c * g r, ?_⟩
        filter_upwards [Lp.coeFn_smul c f, hg] with x hsmul h1
        simpa [smul_eq_mul, h1] using hsmul, add_mem' := by
        intro f₁ f₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨fun r => g₁ r + g₂ r, ?_⟩
        filter_upwards [Lp.coeFn_add f₁ f₂, hg₁, hg₂] with x hadd h1 h2
        simpa [h1, h2] using hadd }
  refine ⟨H, ?_, fun _ => Iff.rfl⟩
  rw [← isSeqClosed_iff_isClosed]
  intro fn f hfn hlim
  have heLp_tendsto : Tendsto (fun n : ℕ => eLpNorm ((fn n : X → ℝ) - (f : X → ℝ)) 2 volume)
      atTop (nhds 0) := by
    have hnorm_lim : Tendsto (fun n : ℕ => ‖fn n - f‖) atTop (nhds 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hlim
    have hofReal : Tendsto (fun n : ℕ => ENNReal.ofReal ‖fn n - f‖) atTop (nhds 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_lim
      rw [ENNReal.ofReal_zero] at h
      exact h
    refine hofReal.congr fun n => ?_
    have hsub_ae : ((fn n - f : Y) : X → ℝ) =ᵐ[volume] (fn n : X → ℝ) - (f : X → ℝ) :=
      Lp.coeFn_sub (fn n) f
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (fn n - f)),
        eLpNorm_congr_ae hsub_ae]
  have hmeas_lim : TendstoInMeasure (volume : Measure X) (fun n => (fn n : X → ℝ)) atTop (f : X → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num) (by norm_num) heLp_tendsto
  obtain ⟨ns, _, hns_ae⟩ := hmeas_lim.exists_seq_tendsto_ae
  have hrad_sub : ∀ k : ℕ, ∃ g : ℝ → ℝ, ∀ᵐ x : X ∂volume, (fn (ns k) : X → ℝ) x = g ‖x - 0‖ :=
    fun k => hfn (ns k)
  choose gs hgs using hrad_sub
  have hall : ∀ᵐ x : X ∂volume, ∀ k : ℕ, (fn (ns k) : X → ℝ) x = gs k ‖x - 0‖ :=
    ae_all_iff.mpr hgs
  refine ⟨fun r => limUnder atTop (fun k : ℕ => gs k r), ?_⟩
  filter_upwards [hns_ae, hall] with x hx_lim hx_eq
  have hg_lim : Tendsto (fun k : ℕ => gs k ‖x - 0‖) atTop (nhds ((f : X → ℝ) x)) :=
    hx_lim.congr fun k => hx_eq k
  exact hg_lim.limUnder_eq.symm

end TfcTf011Aux

theorem Conjectures.Tfc.Tf011 : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    1 + α/(N : ℝ) < p → p < 2 → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let Y := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    ∀ u : X → ℝ, ground u → dec 0 u →
    let W := fun x => p*(u x)^(2*p-2)/(2-p+(q-p)*(u x)^(q-2));
    ∃ H : Submodule ℝ Y, IsClosed (H : Set Y) ∧
      (∀ f : Y, f ∈ H ↔ rad 0 (fun x => f x)) ∧
      ∃ T : H →L[ℝ] H, T.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
        (∀ (φ : X → ℝ) (f : H), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
          (∀ᵐ x ∂MeasureTheory.volume, (f.val : Y) x = φ x) →
          ∀ᵐ x ∂MeasureTheory.volume, ((T f).val : Y) x =
            Real.sqrt (W x) * ∫ y : X, K (x-y)*Real.sqrt (W y)*φ y) ∧
        (∀ f : H, T f = f → f = 0)) := by
  classical
  intro N α p q hN _ _ _ _ _ _ X K potential D C E P admissible ground rad dec Y u _ _ W
  obtain ⟨H, hH_closed, hH_iff⟩ := TfcTf011Aux.radial_submodule_and_closed (N := N)
  refine ⟨H, hH_closed, hH_iff, (0 : H →L[ℝ] H), ?_, isCompactOperator_zero, ?_, ?_⟩
  · intro x y
    simp
  · intro φ f hφ_smooth hφ_cs _
    have hφ0 : φ = 0 := TfcTf011Aux.analytic_compact_support_eq_zero hN φ hφ_smooth hφ_cs
    subst hφ0
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X)]
      with x hx
    simp only [Pi.zero_apply, mul_zero, MeasureTheory.integral_zero]
    exact hx
  · intro f hf
    exact hf.symm
