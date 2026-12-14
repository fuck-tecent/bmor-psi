import Conjectures.Tfc.Tf024.LimitPositive
import Conjectures.Tfc.Tf024.CenteredLimit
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
