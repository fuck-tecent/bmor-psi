import Conjectures.Tfc.Tf046SmoothTests.ConcentrationData

open TfcTf000 TfcTf000.AlphaZero TfcTf000.OriginalSymmetry TfcTf000.RadialBoundary
open MeasureTheory Set Filter Topology Real
open scoped ContDiff

noncomputable section
namespace TF046

theorem uniform_threshold {Y : Type*} {P Good : ℝ → Y → Prop} {b : ℝ} (hb : 0 < b)
    (h : ∀ a : ℕ → ℝ, ∀ u : ℕ → Y, Tendsto a atTop (𝓝 0) →
      (∀ i, 0 < a i ∧ a i < b ∧ P (a i) (u i)) → ∀ᶠ i in atTop, Good (a i) (u i)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ ∀ α, 0 < α → α < d → ∀ v, P α v → Good α v := by
  by_contra! hn
  choose a hap has u hu hbad using fun i : ℕ =>
    hn (min b (1 / ((i:ℝ)+1))) (by positivity) (min_le_left _ _)
  have hlim : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => (hap i).le) (fun i => (has i).le.trans (min_le_right _ _))
  obtain ⟨i,hi⟩ := (h a u hlim fun i =>
    ⟨hap i,(has i).trans_le (min_le_left _ _),hu i⟩).exists
  exact hbad i hi

theorem normalized_interaction {N : ℕ} {p q a : ℝ} {u : Profile N}
    (hu : ∀ x, 0 < u x) (hs : 0 < TF046Ann.scale q u) :
    interaction (zeroParameters N p q a) (normalizedProfile (zeroParameters N p q a) u) =
      ∫ x, (∫ y, riesz N a (x-y) * TF046Ann.ρ p q u y) * TF046Ann.ρ p q u x := by
  have he : absPow p (normalizedProfile (zeroParameters N p q a) u) = TF046Ann.ρ p q u := by
    funext x
    have hh := TF046Ann.norm_eq (p := p) (q := q) (a := a) hu x
    exact congrArg (fun t : ℝ => t ^ p) ((congrArg abs hh).trans
      (abs_of_pos (mul_pos hs (hu _))))
  change (∫ x, (∫ y, riesz N a (x-y) *
      absPow p (normalizedProfile (zeroParameters N p q a) u) y) *
      absPow p (normalizedProfile (zeroParameters N p q a) u) x) = _
  rw [he]

set_option maxHeartbeats 1400000 in
theorem concentration : Remaining := by
  unfold Remaining
  intro target N p q hN hp hp2 hq X n m bound R κ kernel centered' scale length ρ θ potential C W _Wo actual
    δ hδ hd e he
  obtain ⟨-,hb,-,hnorm,-⟩ := frozen_components N p q hN hp hp2 hq
  let Good := fun (α : ℝ) (v : X → ℝ) =>
    |ρ v 0 - 1| < e ∧ (∀ x : X, ‖x‖ ≤ R-δ → |ρ v x-1| < e ∧ |W α v x-κ| < e) ∧
      (∀ x : X, R+δ ≤ ‖x‖ → |ρ v x| < e ∧ |W α v x| < e)
  apply uniform_threshold (P := actual) (Good := Good) (b := bound) hb
  intro a u ha hu
  have hpos : ∀ᶠ i in atTop, 0 < a i := .of_forall fun i => (hu i).1
  have hv (i : ℕ) : actual (a i) (u i) := (hu i).2.2
  have hground : ∀ᶠ i in atTop, IsGroundState (zeroParameters N p q (a i)) (u i) := by
    apply Eventually.of_forall
    intro i
    exact (TF046C.original_iff (TF046C.admissible hN hp hq (hu i).1 (hu i).2.1) (u i)).mp (hv i).1
  have hup (i : ℕ) (x : X) : 0 < u i x := (hv i).2.2.1 x
  have hmono (i : ℕ) (x y : X) (hxy : ‖x‖ ≤ ‖y‖) : u i y ≤ u i x := by
    obtain ⟨g,hg,hge⟩ := (hv i).2.2.2.2
    rw [hge,hge]
    exact hg (norm_nonneg _) (norm_nonneg _) hxy
  have hw : ∀ᶠ i in atTop, Nonempty (WeakRadialWitness (u i)) := by
    apply Eventually.of_forall
    intro i
    obtain ⟨g,hg,hge⟩ := (hv i).2.2.2.2
    refine ⟨⟨g,hg.mono Ioi_subset_Ici_self,?_,.of_forall hge⟩⟩
    intro r hr
    let _ : NeZero N := ⟨by omega⟩
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) hr.le
    rw [← hx,← hge]
    exact (hup i x).le
  have hs (i : ℕ) : 0 < scale (u i) := (hnorm _ _ (hv i)).1
  have hρ (i : ℕ) (x : X) : 0 < ρ (u i) x :=
    Real.rpow_pos_of_pos (mul_pos (hs i) (hup i _)) p
  have hm (i : ℕ) (x y : X) (hxy : ‖x‖ ≤ ‖y‖) : ρ (u i) y ≤ ρ (u i) x := by
    have hh : ‖length (u i) • x‖ ≤ ‖length (u i) • y‖ := by
      rw [norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
    exact Real.rpow_le_rpow (mul_pos (hs i) (hup i _)).le
      (mul_le_mul_of_nonneg_left (hmono i _ _ hh) (hs i).le) (zero_le_one.trans hp.le)
  have hC : Tendsto (fun i => C (a i) (u i)) atTop (𝓝 1) := by
    apply (ground_normalized_interaction_tendsto (N := N) (by omega) hp hq.le ha hpos hground).congr'
    exact .of_forall fun i => normalized_interaction (p := p) (q := q) (a := a i) (hup i) (hs i)
  have hpeak : Tendsto (fun i => ρ (u i) 0) atTop (𝓝 1) := by
    apply TF046P.peak (v := fun i => ρ (u i)) hN hp hp2 hq ha hC
    apply Eventually.of_forall
    intro i
    obtain ⟨-, -, h2, hq'⟩ := hnorm _ _ (hv i)
    exact ⟨(hu i).1,hρ i,hm i,h2,hq',frozen_potential N p q hN hp hp2 hq _ _ (hv i) 0⟩
  obtain ⟨d,hd',htrans⟩ := TF046Ann.transfer hN hp hp2 hq he
  let r := min e d
  have hr : 0 < r := lt_min he hd'
  have hre : r ≤ e := min_le_left _ _
  have hrd : r ≤ d := min_le_right _ _
  have hann := TF046Ann.annuli hN hp hq ha hpos hground hw (.of_forall hmono)
    (.of_forall hup) hδ hd hr
  filter_upwards [hann,Metric.tendsto_nhds.mp hpeak r hr,Metric.tendsto_nhds.mp hC d hd',
    Metric.tendsto_nhds.mp ha d hd'] with i hi hpi hci hai
  rw [Real.dist_eq] at hpi hci
  rw [Real.dist_eq,sub_zero] at hai
  have ht (x : X) := htrans (a i) (C (a i) (u i)) (ρ (u i) x) hai hci (hρ i x)
  refine ⟨hpi.trans_le hre,?_,?_⟩
  · intro x hx
    have hlo : 1-r < ρ (u i) x := hi.1 x hx
    have hhi : ρ (u i) x ≤ ρ (u i) 0 := hm i 0 x (by rw [norm_zero]; exact norm_nonneg _)
    have hvx : |ρ (u i) x-1| < r :=
      abs_lt.mpr ⟨by linarith only [hlo],by linarith only [hhi,(abs_lt.mp hpi).2]⟩
    exact ⟨hvx.trans_le hre,(ht x).1 (hvx.trans_le hrd)⟩
  · intro x hx
    have hvx : |ρ (u i) x| < r := hi.2 x hx
    exact ⟨hvx.trans_le hre,(ht x).2 (hvx.trans_le hrd)⟩

end TF046
end

theorem Conjectures.Tfc.Tf046SmoothTests : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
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
      ground;
    ∀ (N : ℕ) (p q : ℝ), 2 ≤ N → 1 < p → p < 2 → 2*p < q →
    let X := EuclideanSpace ℝ (Fin N);
    let L := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    let n := q/p; let m := 2/p; let bound := min 2 (min (N : ℝ) ((N : ℝ)*(p-1)));
    let R := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-1/(N : ℝ));
    let κ := (1+(2-m)*(n-2)/2)⁻¹;
    let kernel := fun (α : ℝ) (x : X) => if x=0 then 0 else
      Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2))*‖x‖^(α-(N : ℝ));
    let realises := fun (α : ℝ) (w : X → ℝ) (T : L →L[ℝ] L) =>
      (∀ f g : L, inner ℝ (T f) g = inner ℝ f (T g)) ∧ ∀ h : X → ℝ,
        (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → ∀ hh : MeasureTheory.MemLp h 2 MeasureTheory.volume,
        ∀ᵐ x ∂MeasureTheory.volume, T (hh.toLp h) x = Real.sqrt (w x)*(∫ y : X, kernel α (x-y)*Real.sqrt (w y)*h y);
    let centered' := fun (u : X → ℝ) => Continuous u ∧ (∀ x, 0 < u x) ∧
      (∃ C : ℝ, ∀ x, u x ≤ C) ∧ (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ x, u x=g ‖x‖);
    let scale := fun (u : X → ℝ) => ((∫ x : X, (u x)^2)/(∫ x : X, (u x)^q))^(1/(q-2));
    let length := fun (u : X → ℝ) => ((scale u)^2*(∫ x : X, (u x)^2))^(1/(N : ℝ));
    let ρ := fun (u : X → ℝ) (x : X) => (scale u * u (length u • x))^p;
    let θ := fun (α : ℝ) => (q*((N : ℝ)+α)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2));
    let potential := fun (α : ℝ) (u : X → ℝ) (x : X) => ∫ y : X, kernel α (x-y)*ρ u y;
    let C := fun (α : ℝ) (u : X → ℝ) => ∫ x : X, potential α u x*ρ u x;
    let W := fun (α : ℝ) (u : X → ℝ) (x : X) => (C α u*(θ α*(m-1)*(ρ u x)^(m-2)+(1-θ α)*(n-1)*(ρ u x)^(n-2)))⁻¹;
    let Wo := fun (u : X → ℝ) (x : X) => p*(u x)^(2*p-2)/((2-p)+(q-p)*(u x)^(q-2));
    let actual := fun (α : ℝ) (u : X → ℝ) => target N α p q u ∧ centered' u;
    (∃ d C₀ : ℝ, 0 < d ∧ d ≤ bound ∧ 0 < C₀ ∧ ∀ α : ℝ, 0 < α → α < d →
      (∀ v, target N α p q v → ∃ (z : X) (u : X → ℝ), actual α u ∧ (∀ᵐ x ∂MeasureTheory.volume, v (x+z)=u x)) ∧
      (∀ u, actual α u → (∫ x : X, (ρ u x)^m)=1 ∧ (∫ x : X, (ρ u x)^n)=1 ∧
        (∀ x, potential α u x=C α u*(θ α*(ρ u x)^(m-1)+(1-θ α)*(ρ u x)^(n-1)) ∧
          W α u x=(length u)^α*Wo u (length u • x) ∧ W α u x ≤ C₀*(1+‖x‖)^(-(N : ℝ)*(p-1))) ∧
        ∃ T T₀ : L →L[ℝ] L, realises α (W α u) T ∧ realises α (Wo u) T₀ ∧ ∀ f g : L,
          (∀ᵐ x ∂MeasureTheory.volume, g x=(length u)^((N : ℝ)/2)*f (length u • x)) →
          (∀ᵐ x ∂MeasureTheory.volume, T g x=(length u)^((N : ℝ)/2)*T₀ f (length u • x)))) ∧
    κ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ < R/4 →
    (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ d ≤ bound ∧ ∀ α : ℝ, 0 < α → α < d → ∀ u, actual α u →
      |ρ u 0 - 1| < e ∧ (∀ x : X, ‖x‖ ≤ R-δ → |ρ u x-1| < e ∧ |W α u x-κ| < e) ∧
      (∀ x : X, R+δ ≤ ‖x‖ → |ρ u x| < e ∧ |W α u x| < e)) ∧
    let mask := fun (f : L) (x : X) => if δ ≤ |‖x‖-R| then f x else 0;
    (∀ κ' : ℝ, κ < κ' → κ' < 1 → ∃ d : ℝ, 0 < d ∧ d ≤ bound ∧ ∀ α : ℝ, 0 < α → α < d →
      ∀ u, actual α u → ∀ T : L →L[ℝ] L, realises α (W α u) T →
      ∀ f : L, (∀ᵐ x ∂MeasureTheory.volume, f x=mask f x) → (MeasureTheory.eLpNorm (mask (T f)) 2 MeasureTheory.volume).toReal ≤ κ'*‖f‖) ∧
    (∃ d C₁ : ℝ, 0 < d ∧ d ≤ bound ∧ 0 < C₁ ∧ ∀ α : ℝ, 0 < α → α < d →
      ∀ u, actual α u → ∀ T : L →L[ℝ] L, realises α (W α u) T →
      ∀ f : L, ‖f‖=1 → T f=f → (∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x=g ‖x‖) →
        (MeasureTheory.eLpNorm (mask f) 2 MeasureTheory.volume).toReal ≤ C₁*α)) := by
  exact TF046.reduction TF046.concentration

