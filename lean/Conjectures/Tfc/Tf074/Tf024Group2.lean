import Conjectures.Tfc.Tf074.Tf024Group1
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf024 by team109 (ba3104d23), Apache-2.0, with local module paths. -/
namespace TF075Prior

-- Conjectures.Tfc.Tf024.LimitInteraction
section
open TfcTf000 MeasureTheory Filter Set RadialBoundary
open scoped Topology
namespace HardCap
theorem limit_interaction {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hc : ∀ j, Continuous (v j))
    {u V : Profile N} (hu : Continuous u) (hV : Continuous V)
    (hv : TendstoUniformly v u atTop)
    (hf : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop) :
    Integrable (fun x => V x*|u x|^p) (lebesgue N) ∧ Integrable (fun x => |u x|^2) (lebesgue N) ∧
    Tendsto (fun j => interaction ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 (∫ x, V x*|u x|^p ∂lebesgue N)) := by
  obtain ⟨G,hG,hb⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  obtain ⟨Q,C,hbound⟩ := field_uniform hn ha han hp hp2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  let F := fun j => potential ⟨N,α,p,q j⟩ (v j)
  have hrow : ∀ᶠ j in atTop, ∀ x, |F j x|≤C := (hq.eventually_ge_atTop Q).mono fun j hj =>
    hbound _ hj _ (hg j)
  have hlim x := (hf.tendsto_at x).mul ((hv.tendsto_at x).abs.rpow_const (Or.inr hp0.le))
  have hG' := bound_limit_powers hp0 (ae_of_all _ fun x => hv.tendsto_at x) hb
  have hvB x : |V x|≤C := le_of_tendsto (hf.tendsto_at x).abs (hrow.mono fun j hj => hj x)
  have hC : 0≤C := (abs_nonneg _).trans (hvB 0)
  have bound {t W g : ℝ} (h1 : |W|≤C) (h2 : |t|^p≤g) : ‖W*|t|^p‖≤C*g := by
    rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg t) _) hC
  have hmaj := hG.const_mul C
  refine ⟨hmaj.mono' ((hV.mul (hu.abs.rpow_const fun _ => Or.inr hp0.le)).aestronglyMeasurable)
    (hG'.mono fun x hx => bound (hvB x) hx.1), hG.mono' ((hu.abs.pow 2).aestronglyMeasurable)
    (hG'.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg |u x|)] using hx.2),?_⟩
  unfold interaction
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C*G x)
  · exact Eventually.of_forall fun j => ((ground_continuous_potential (hg j) hp2).mul
      ((hc j).abs.rpow_const fun _ => Or.inr hp0.le)).aestronglyMeasurable
  · filter_upwards [hb,hrow] with j hj hk
    exact hj.mono fun x hx => bound (hk x) hx.1
  · exact hmaj
  · exact ae_of_all _ hlim
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitEnergy
section
open TfcTf000 MeasureTheory Filter RadialBoundary
open scoped Topology
namespace HardCap
set_option maxHeartbeats 850000 in
theorem limit_energy {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hc : ∀ j, Continuous (v j))
    {u V : Profile N} (hu : Continuous u) (hV : Continuous V) (hzero : u 0=1)
    (hv : TendstoUniformly v u atTop) (hf : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop)
    (hnn : ∀ x, 0≤V x) (hl : ∀ x, u x=min ((V x)^(1/(2-p))) 1 ∧ V x=potential ⟨N,α,p,0⟩ u x) :
    let A := massL2 u
    let D := interaction ⟨N,α,p,0⟩ u
    let J := ∫ x, max (V x-1) 0 ∂lebesgue N
    Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 J) ∧ 0<J ∧
    J=((N:ℝ)*(p-1)-α)/((N:ℝ)+α)*A ∧
    Tendsto (fun j => interaction ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 D) ∧ D=(N:ℝ)*p/((N:ℝ)+α)*A ∧
    MemLp u 2 (lebesgue N) ∧ NonzeroAE u ∧ (N:ℝ)*A/2-((N:ℝ)+α)*D/(2*p)=0 ∧
    (∀ w : Profile N, MemLp w 2 (lebesgue N) → (∀ᵐ x ∂lebesgue N, |w x|≤1) → NonzeroAE w →
      (N:ℝ)*massL2 w/2-((N:ℝ)+α)*interaction ⟨N,α,p,0⟩ w/(2*p)=0 →
      A/2-D/(2*p) ≤ massL2 w/2-interaction ⟨N,α,p,0⟩ w/(2*p)) := by
  intro A D J
  have hVeq : V=potential ⟨N,α,p,0⟩ u := funext fun x => (hl x).2
  obtain ⟨hiD,hiA,hd⟩ := limit_interaction hn ha han hp hp2 hq hg hw hc hu hV hv hf
  obtain ⟨hA,hB,hd'⟩ := limit_moments hn ha han hp hp2 hq hg hw hc (ae_of_all _ fun x => hv.tendsto_at x)
  have hDI : (∫ x, V x*|u x|^p ∂lebesgue N)=D := by rw [hVeq]; rfl
  rw [hDI] at hd
  have hD := tendsto_nhds_unique hd hd'
  have hJ : J=D-A := (integral_excess hp2 hnn (fun x => (hl x).1) hiD hiA).trans (by rw [hDI]; rfl)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  have hr : J=((N:ℝ)*(p-1)-α)/((N:ℝ)+α)*A := by
    rw [hJ,hD]; dsimp [A]; field_simp [hs.ne']; ring
  have hu2 : MemLp u 2 (lebesgue N) := (integrable_norm_rpow_iff hu.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).1
    (by simpa [Real.norm_eq_abs,Real.rpow_two] using hiA)
  have hnz : NonzeroAE u := by
    intro hz
    have hh := congrFun (Measure.eq_of_ae_eq (μ:=(volume : Measure (Space N))) hz hu (continuous_const (y:=(0:ℝ)))) 0
    simp [hzero] at hh
  have hAd : AdmissibleFunction ⟨N,α,p,2⟩ u := ⟨hu2,by simpa using hu2⟩
  have hmass := hAd.massL2_pos hnz
  have hnum : 0<(N:ℝ)*(p-1)-α := by
    have hh := (div_lt_iff₀ hn0).1 (show α/N<p-1 by linarith)
    nlinarith
  have hbal : (N:ℝ)*A/2-((N:ℝ)+α)*D/(2*p)=0 := by
    rw [hD]; dsimp [A]; field_simp [hs.ne',hp0.ne']; ring
  have hBj : Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 J) := by rw [hr]; exact hB
  refine ⟨hBj,hr ▸ mul_pos (div_pos hnum hs) hmass,hr,hd,hD,hu2,hnz,hbal,?_⟩
  have hcost := (hA.div_const 2).add (hBj.div_atTop hq)
  have hE : Tendsto (fun j => energy ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 (A/2-D/(2*p))) := by
    simpa only [energy,localEnergy,add_zero] using hcost.sub (hd.div_const (2*p))
  exact fun _ => limit_minimality hq hg hE
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitTail
section
open TfcTf000 MeasureTheory Filter RadialBoundary PotentialRegularity SmallSetInteraction
open scoped Topology
namespace HardCap
theorem limit_density_tail {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) {u : Profile N} (hu : Continuous u)
    (hnn : ∀ x, 0≤u x) (hl : TendstoUniformly v u atTop) :
    Integrable (absPow p u) (lebesgue N) ∧
    Tendsto (potential ⟨N,α,p,0⟩ u) (cocompact (Space N)) (𝓝 0) := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  obtain ⟨G,hG,hGv⟩ := integrable_envelope hn ha han hp hp2 hq hg hw
  have hbG := bound_limit_powers hp0 (ae_of_all _ fun x => hl.tendsto_at x) hGv
  have hi : Integrable (absPow p u) (lebesgue N) := hG.mono'
    ((hu.abs.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable)
    (hbG.mono fun x hx => by simpa only [absPow,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) p)] using hx.1)
  refine ⟨hi,densityPotential_tendsto_zero hn ha han hi ?_⟩
  obtain ⟨b,hpb,C,hC,hbound⟩ := ground_power_envelope hn ha han hp hp2 hq hg hw
  have hb : 0<b := pos_of_mul_pos_right (hn0.trans hpb) hp0.le
  obtain ⟨J,hJ⟩ := eventually_atTop.1 hbound
  have hall := ae_all_iff.2 (fun j : ℕ => hJ (max j J) (le_max_right _ _))
  have ht : Tendsto (fun r : ℝ => (C*r^(-b))^p) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp0.ne'] using ((tendsto_rpow_neg_atTop hb).const_mul C).rpow_const (Or.inr hp0.le)
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
  refine ⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hall] with x hx hr
  have hnorm : 0<‖x‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hux : u x≤C*‖x‖^(-b) := le_of_tendsto (hl.tendsto_at x) ((eventually_ge_atTop J).mono fun j hj =>
    by simpa only [max_eq_left hj] using hx j (norm_pos_iff.mp hnorm))
  change ‖|u x|^p‖≤ε
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hnn x)]
  exact (Real.rpow_le_rpow (hnn x) hux hp0.le).trans (hR _ ((le_max_right _ _).trans hr)).le
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitPositive
section
open TfcTf000 MeasureTheory Filter PotentialRegularity SmallSetInteraction
open scoped Topology
namespace HardCap
theorem positive_limit_field {N : ℕ} (hn : 1≤N) {α p : ℝ} (ha : 0<α) (han : α<N) (hp : 0<p)
    {u : Profile N} (hu : Continuous u) (h0 : u 0=1) (hc : ∀ x, |u x|≤1)
    (hi : Integrable (absPow p u) (lebesgue N)) (x : Space N) :
    0<potential ⟨N,α,p,0⟩ u x := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hb : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x 2 → ‖absPow p u y‖≤1 := ae_of_all _ fun y _ => by
    rw [absPow,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (hc y) hp.le
  have row := (densityPotential_clipped_error hn ha han hi (by norm_num : (0:ℝ)<2) zero_le_one hb
    (δ:=1) zero_lt_one (by norm_num) (x:=x) (by norm_num)).1
  have hnn y : 0≤rieszKernel N α (x-y)*absPow p u y :=
    mul_nonneg (rieszKernel_nonneg ha han _) (Real.rpow_nonneg (abs_nonneg _) _)
  refine lt_of_le_of_ne (integral_nonneg hnn) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) row).1 h.symm
  have hne : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
  have he : u =ᵐ[(volume : Measure (Space N))] fun _ => 0 := by
    filter_upwards [hz,hne] with y hy hxy
    by_contra hny
    exact (mul_pos (rieszKernel_pos_of_ne_zero ha han (sub_ne_zero.mpr hxy.symm))
      (Real.rpow_pos_of_pos (abs_pos.mpr hny) p)).ne' hy
  have hbad := congrFun (Measure.eq_of_ae_eq he hu continuous_const) 0
  rw [h0] at hbad
  norm_num at hbad
end HardCap
end

-- Conjectures.Tfc.Tf024.CenteredLimit
section
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
def centerData {N : ℕ} (u : Profile N) := ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧
  u =ᵐ[lebesgue N] fun x => f ‖x‖
theorem center_limit {N : ℕ} {v : ℕ → Profile N} {u : Profile N} (hr : ∀ j, centerData (v j))
    (hl : ∀ᵐ x ∂lebesgue N, Tendsto (fun j => v j x) atTop (𝓝 (u x))) {C : ℝ}
    (hb : ∀ x, u x ∈ Icc 0 C) : centerData u := by
  choose f hf he using hr
  let t := fun (j : ℕ) r => max 0 (min C (f j r))
  let F := fun r => limsup (fun j => t j r) atTop
  refine ⟨F,?_,?_⟩
  · intro r hr s hs hrs
    apply limsup_le_limsup
    · exact Eventually.of_forall fun j => max_le_max le_rfl (min_le_min le_rfl (hf j hr hs hrs))
    · exact isCoboundedUnder_le_of_le atTop (x:=0) (fun j => le_max_left _ _)
    · exact ⟨max 0 C, eventually_map.mpr (Eventually.of_forall fun j => max_le_max le_rfl (min_le_left _ _))⟩
  · filter_upwards [ae_all_iff.2 he,hl] with x hx hlim
    have ht : Tendsto (fun j => t j ‖x‖) atTop (𝓝 (u x)) := by
      have h := (tendsto_const_nhds (x:=(0:ℝ))).max ((tendsto_const_nhds (x:=C)).min hlim)
      simpa only [t,←hx,min_eq_right (hb x).2,max_eq_right (hb x).1] using h
    exact ht.limsup_eq.symm
theorem center_field {a : Parameters} {v : Profile a.N} (h : IsGroundState a v) (hp : a.p<2)
    (hc : Continuous v) (hn : ∀ x,0<v x) (hr : centerData v) : centerData (potential a v) := by
  obtain ⟨f,hf,he⟩ := hr
  let R := fun t : ℝ => (max 0 t)^(2-a.p)+(max 0 t)^(a.q-a.p)
  have hR : Monotone R := by
    intro x y hxy
    exact add_le_add (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl hxy) (sub_nonneg.mpr hp.le))
      (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl hxy) (sub_nonneg.mpr h.isAdmissible.q_gt_p.le))
  refine ⟨R ∘ f,fun _ hx _ hy hxy => hR (hf hx hy hxy),?_⟩
  filter_upwards [he] with x hx
  simpa only [Function.comp_apply,R,←hx,max_eq_right (hn x).le] using continuous_ground_law h hp hc hn x
end HardCap
end

-- Conjectures.Tfc.Tf024.LimitGeometry
section
open TfcTf000 MeasureTheory Filter Set
open scoped Topology
namespace HardCap
theorem limit_geometry {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (haN : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {qs : ℕ → ℝ} (hqs : Tendsto qs atTop atTop)
    {vs : ℕ → Profile N} (hgs : ∀ j, IsGroundState ⟨N,α,p,qs j⟩ (vs j))
    (hcs : ∀ j, Continuous (vs j)) (hps : ∀ j x, 0<vs j x) (hrs : ∀ j, centerData (vs j))
    {u V : Profile N} (hu : Continuous u) (hu0 : u 0=1)
    (hl : ∀ x, u x=min ((V x)^(1/(2-p))) 1 ∧ V x=potential ⟨N,α,p,0⟩ u x)
    (hul : TendstoUniformly vs u atTop) (hfl : TendstoUniformly (fun j => potential ⟨N,α,p,qs j⟩ (vs j)) V atTop) :
    centerData u ∧ centerData V ∧ Tendsto u (cocompact (Space N)) (𝓝 0) ∧
    Tendsto V (cocompact (Space N)) (𝓝 0) ∧ (∀ x, 0≤u x) ∧ (∀ x, u x≤1) ∧ (∀ x, 0<V x) := by
  have hnnu x : 0≤u x := ge_of_tendsto (hul.tendsto_at x) (Eventually.of_forall fun j => (hps j x).le)
  have hcap x : u x≤1 := by rw [(hl x).1]; exact min_le_right _ _
  have hca x : |u x|≤1 := by rw [abs_of_nonneg (hnnu x)]; exact hcap x
  have hw j := HardCap.centered_witness (hgs j).isSolution.2.1 (hrs j)
  have hnnV x : 0≤V x := ge_of_tendsto (hfl.tendsto_at x) (Eventually.of_forall fun j => (HardCap.field_pos (a:=⟨N,α,p,qs j⟩) (u:=vs j) (hgs j) x).le)
  have hcent := HardCap.center_limit (N:=N) (v:=vs) (u:=u) hrs (ae_of_all _ fun x => hul.tendsto_at x) (fun x => And.intro (hnnu x) (hcap x))
  obtain ⟨Q,C,hB⟩ := HardCap.field_uniform hn ha haN hp hp2
  have hVB x : V x≤C := le_of_tendsto (hfl.tendsto_at x)
    ((hqs.eventually_ge_atTop Q).mono fun j hj => (le_abs_self _).trans (hB _ hj _ (hgs j) x))
  have hcV := HardCap.center_limit (N:=N) (u:=V) (v:=fun j => potential ⟨N,α,p,qs j⟩ (vs j)) (fun j => HardCap.center_field (a:=⟨N,α,p,qs j⟩) (v:=vs j) (hgs j) hp2 (hcs j) (hps j) (hrs j))
    (ae_of_all _ fun x => hfl.tendsto_at x) (fun x => And.intro (hnnV x) (hVB x))
  obtain ⟨hi,hdec⟩ := HardCap.limit_density_tail hn ha haN hp hp2 hqs hgs hw hu hnnu hul
  have hVeq : V=TfcTf000.potential ⟨N,α,p,0⟩ u := funext fun x => (hl x).2
  rw [←hVeq] at hdec
  have hVp x : 0<V x := by rw [(hl x).2]; exact HardCap.positive_limit_field hn ha haN (hgs 0).isAdmissible.p_pos hu hu0 hca hi x
  have heps := one_div_pos.mpr (sub_pos.mpr hp2)
  have hudec : Tendsto u (cocompact (Space N)) (𝓝 0) := by
    have h := (hdec.rpow_const (Or.inr heps.le)).min (tendsto_const_nhds (x:=(1:ℝ)))
    have hh : (fun x => min ((V x)^(1/(2-p))) 1)=u := funext fun x => (hl x).1.symm
    simpa only [hh,Real.zero_rpow heps.ne',min_eq_left zero_le_one] using h
  exact ⟨hcent,hcV,hudec,hdec,hnnu,hcap,hVp⟩
end HardCap
end

-- Conjectures.Tfc.Tf024
section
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
end

end TF075Prior
