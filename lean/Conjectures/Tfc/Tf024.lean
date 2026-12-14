import Conjectures.Tfc.Tf024.LimitEnergy
import Conjectures.Tfc.Tf024.LimitPositive
import Conjectures.Tfc.Tf024.LimitGeometry
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1500000 in

theorem Conjectures.Tfc.Tf024 : (by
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
    ∀ (N : ℕ) (α p : ℝ), 2 ≤ N → 0 < α → α < min 2 (N : ℝ) → 1+α/(N : ℝ) < p → p < 2 → let X := EuclideanSpace ℝ (Fin N);
    let k := fun z : X => if z=0 then 0 else Real.Gamma (((N : ℝ)-α)/2) /
      (Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-(N : ℝ));
    let pot := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun (u : X → ℝ) => ∫ x : X, |u x|^2;
    let D := fun (u : X → ℝ) => ∫ x : X, pot u x*|u x|^p;
    let feasible := fun (u : X → ℝ) => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, |u x| ≤ 1) ∧
      ¬(u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ (N : ℝ)*A u/2-((N : ℝ)+α)*D u/(2*p)=0;
    let capMin := fun (u : X → ℝ) => feasible u ∧ ∀ w, feasible w →
      A u/2-D u/(2*p) ≤ A w/2-D w/(2*p);
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∀ (q : ℕ → ℝ) (g : ℕ → X → ℝ), Filter.Tendsto q Filter.atTop Filter.atTop →
    (∀ j, 2*(N : ℝ)*p/((N : ℝ)+α) < q j ∧ target N α p (q j) (g j)) →
    ∃ (z : ℕ → X) (v : ℕ → X → ℝ), (∀ j, (∀ᵐ x ∂MeasureTheory.volume, v j x=g j (x+z j)) ∧
      Continuous (v j) ∧ centered (v j)) ∧
    tend (fun j => v j 0) 1 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (u V : X → ℝ), let g' := fun j => v (s j);
    let ρ := fun (x : X) => (u x)^p;
    let ρj := fun (j : ℕ) (x : X) => (g' j x)^p;
    let J := ∫ x : X, max (V x-1) 0;
    let H := (N : ℝ)*(p-1)-α;
    Continuous u ∧ Continuous V ∧ centered u ∧ centered V ∧
    Filter.Tendsto u (Filter.cocompact X) (nhds 0) ∧ Filter.Tendsto V (Filter.cocompact X) (nhds 0) ∧
    u 0=1 ∧ (∀ x, 0 < u x ∧ u x ≤ 1 ∧ 0 < V x ∧ u x=min ((V x)^(1/(2-p))) 1 ∧ V x=pot u x) ∧
    strong 2 g' u ∧ strong 1 ρj ρ ∧ TendstoUniformly g' u Filter.atTop ∧
    TendstoUniformly ρj ρ Filter.atTop ∧ TendstoUniformly (fun j => pot (g' j)) V Filter.atTop ∧
    tend (fun j => ∫ x : X, |g' j x|^(q (s j))) J ∧ 0 < J ∧ J=H/((N : ℝ)+α)*A u ∧
    tend (fun j => D (g' j)) (D u) ∧ D u=(N : ℝ)*p/((N : ℝ)+α)*A u ∧ capMin u) := by
  classical
  intro target N α p hN ha han hp hp2 X k pot A D feasible capMin centered tend strong q g hq hg
  have hn : 1≤N := by omega
  have haN := han.trans_le (min_le_right _ _)
  obtain ⟨z,v,s,t,hr,hpeak,hs,hg',hpos,ht,hs2,hs1,hf⟩ :=
    HardCap.frozen_compact hN ha han hp hp2 hq (g:=g) hg
  refine ⟨z,v,hr,hpeak,s,hs,?_⟩
  let vs := v ∘ s
  let qs := q ∘ s
  have hqs := hq.comp hs.tendsto_atTop
  have hgs (j : ℕ) : TfcTf000.IsGroundState ⟨N,α,p,qs j⟩ (vs j) := hg' (s j)
  have hcs (j : ℕ) : Continuous (vs j) := (hr (s j)).2.1
  have hrs (j : ℕ) : HardCap.centerData (vs j) := (hr (s j)).2.2
  have hps (j : ℕ) (x : TfcTf000.Space N) : 0<vs j x := hpos _ _
  obtain ⟨u,V,he,hV,hu,hu0,hl,hul,hrl,hfl⟩ :=
    HardCap.identify_profile hn ha haN hp hp2 (q:=qs) (v:=vs) hqs hgs hcs hps ht (hpeak.comp hs.tendsto_atTop) hf
  obtain ⟨hcent,hcV,hudec,hdec,hnnu,hcap,hVp⟩ :=
    HardCap.limit_geometry hn ha haN hp hp2 hqs hgs hcs hps hrs hu hu0 hl hul hfl
  have hw j := HardCap.centered_witness (hgs j).isSolution.2.1 (hrs j)
  have hnnV x := (hVp x).le
  have hca x : |u x|≤1 := by rw [abs_of_nonneg (hnnu x)]; exact hcap x
  obtain ⟨hJ,hJp,hJr,hD,hDr,hL2,hnz,hbal,hmin⟩ :=
    HardCap.limit_energy hn ha haN hp hp2 hqs hgs hw hcs hu hV hu0 hul hfl hnnV hl
  refine ⟨u,V,hu,hV,hcent,hcV,hudec,hdec,hu0,fun x => ⟨?_,hcap x,hVp x,(hl x).1,(hl x).2⟩,
    ?_,?_,hul,hrl,hfl,hJ,hJp,hJr,hD,hDr,⟨hL2,ae_of_all _ hca,hnz,hbal⟩,?_⟩
  · rw [(hl x).1]; exact lt_min (Real.rpow_pos_of_pos (hVp x) _) zero_lt_one
  · apply hs2.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (he.mono fun x hx => by simp only [hx])
  · apply hs1.congr'
    refine Eventually.of_forall fun j => eLpNorm_congr_ae ?_
    filter_upwards [he] with x hx
    change |v (s j) x|^p-|t x|^p=(v (s j) x)^p-(u x)^p
    rw [←hx,abs_of_pos (hpos (s j) x),abs_of_nonneg (hnnu x)]
  · intro w hw'
    exact hmin w hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2

