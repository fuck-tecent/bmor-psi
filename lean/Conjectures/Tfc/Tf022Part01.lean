import Conjectures.Tfc.Tf022Part01.FixedExplicitSubseq
import Conjectures.Tfc.Tf022Part01.FrozenLogLimit
import Conjectures.Tfc.Tf022Part01.LocalSubsequence
open TfcTf000 SmallSetInteraction CriticalScale HardCap MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 2000000 in
theorem Conjectures.Tfc.Tf022Part01 : (by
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
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → let X := EuclideanSpace ℝ (Fin N);
    let r := (2 * (N : ℝ) * p / ((N : ℝ) + α));
    let m := (N : ℝ)-α;
    let t := 2*(N : ℝ)/((N : ℝ)+α);
    let c := Real.Gamma (m/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2));
    let c₀ := Real.Gamma (m/2)/((2 : ℝ)^α*Real.Gamma (((N : ℝ)+α)/2));
    let a₀ := c₀^(-1/α);
    let w₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-((N : ℝ)+α)/(2*p));
    let v₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-m/2);
    let ker : X → ℝ := fun z => if z=0 then 0 else c*‖z‖^(-m);
    let L := (r*(p-2)/(2*(r-p)))^(1/(r-2));
    let Vb := L^(2-p)+L^(r-p);
    let CR := a₀*Vb^(-1/m);
    let tend := fun (v : ℕ → ℝ) (b : ℝ) => Filter.Tendsto v Filter.atTop (nhds b);
    let strong := fun (k : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x - b x) (ENNReal.ofReal k) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∀ (q : ℕ → ℝ) (u : ℕ → X → ℝ), Antitone q → (∀ j, r < q j) → tend q r →
    (∀ j, target N α p (q j) (u j)) →
    let M := fun j => essSup (u j) MeasureTheory.volume;
    let μ := fun j => (M j)^(2-q j);
    let ℓ := fun j => (M j)^((q j-2*p)/α);
    let δ := fun j => q j-r;
    ∃ (z : ℕ → X) (u₀ : ℕ → X → ℝ) (R : ℕ → ℝ),
    (∀ j, (∀ᵐ x ∂MeasureTheory.volume, u₀ j x = u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ ∀ x, u₀ j x = f ‖x‖) ∧
      u₀ j 0 = M j ∧ 0 < R j ∧ (∀ x, ‖x‖ < R j → 0 < u₀ j x) ∧ (∀ x, R j ≤ ‖x‖ → u₀ j x=0)) ∧
    let w := fun (j : ℕ) (x : X) => u₀ j (ℓ j • x) / M j;
    let ρ := fun (j : ℕ) (x : X) => (w j x)^p;
    let v := fun (j : ℕ) (x : X) => ∫ y : X, ker (x-y) * ρ j y;
    Filter.Tendsto M Filter.atTop Filter.atTop ∧ tend ℓ 0 ∧ tend μ 0 ∧
    Filter.Tendsto (fun j => R j/ℓ j) Filter.atTop Filter.atTop ∧
    TendstoLocallyUniformly w w₀ Filter.atTop ∧ TendstoLocallyUniformly v v₀ Filter.atTop ∧
    strong t ρ (fun x => (w₀ x)^p) ∧ strong r w w₀ ∧ tend (fun j => δ j*Real.log (M j)) 0) := by
  classical
  intro target N α p hn ha han hp X r m t c c₀ a₀ w₀ v₀ ker L Vb CR tend strong q u _ hqr hq hg M μ l δ
  have hq' : Tendsto q atTop (𝓝 r) := hq
  have hg' (j) : frozenGround N α p (q j) (u j) := hg j
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn').mpr haN
  have hgs j := from_frozen_one hn ha han (by linarith : 1+α/N<p) (hqr j) (hg' j)
  choose z v R hW using fun j => exists_centeredWitness (hgs j) hp
  obtain ⟨hv,hMt,hlt,hμ,hR,_⟩ := fixed_profile_compact hn ha han hp hq' hqr hg' z v R hW
  refine ⟨z,v,R,hv,?_⟩
  intro w ρ V
  have hnw j x : 0≤w j x := by
    have hvp : 0≤v j (l j • x) := by
      by_cases h : ‖l j • x‖ < R j
      · exact ((hv j).2.2.2.2.1 _ h).le
      · rw [(hv j).2.2.2.2.2 _ (le_of_not_gt h)]
    exact div_nonneg hvp (peak_ae_bound (hgs j)).2.le
  have hker : ker=rieszKernel N α := by
    funext x
    dsimp [ker,m,c,rieszKernel,rieszKernelWithOrigin,rieszConstant]
    rw [neg_sub]
  have hpot (j) : V j=densityPotential N α (absPow p (w j)) := by
    funext x
    change (∫ y, ker (x-y)*(w j y)^p) = ∫ y, rieszKernel N α (x-y)*|w j y|^p
    rw [hker]
    simp only [abs_of_nonneg (hnw j _)] <;> rfl
  have extract (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun n => w (σ (φ n))) w₀ atTop ∧
        TendstoLocallyUniformly (fun n => V (σ (φ n))) v₀ atTop ∧
        Tendsto (fun n => eLpNorm (fun x => (w (σ (φ n)) x)^p-(w₀ x)^p) (ENNReal.ofReal t) volume) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => w (σ (φ n)) x-w₀ x) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    obtain ⟨φ,hφ,hw,hV,hρ,hstrong⟩ := fixed_explicit_subsequence hn ha han hp (hq'.comp hσ)
      (fun n => hqr (σ n)) (fun n => hg' (σ n)) (z ∘ σ) (v ∘ σ) (R ∘ σ) (fun n => hW (σ n))
    exact ⟨φ,hφ,hw,by simp only [hpot]; exact hV,hρ,hstrong⟩
  refine ⟨hMt,hlt,hμ,hR,?_,?_,?_,?_,frozen_log_limit hn ha han hp hq' hqr hg'⟩
  · apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,hw,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hw⟩
  · apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,_,hV,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hV⟩
  · apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨φ,_,_,_,hρ,_⟩ := extract σ hσ
    exact ⟨φ,hρ⟩
  · apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨φ,_,_,_,_,hw⟩ := extract σ hσ
    exact ⟨φ,hw⟩
