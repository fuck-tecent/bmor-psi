import Conjectures.Tfc.Tf055.PackBadShell
import Conjectures.Tfc.Tf055.PackSSelect
import Conjectures.Tfc.Tf055.PackGoodShell
import Conjectures.Tfc.Tf055.PackMassDim

-- Conjectures.Tfc.Tf055.ExcludeMass
section UnitConjecturesTfcTf055ExcludeMass
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f g : Profile N}

private lemma penalty (N : ℕ) (R : ℝ) :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ r, 0 ≤ P r ∧ P r ≤ 1) ∧
      ∀ h : Profile N, (∫ x, P ‖x‖ * h x^2) = massL2 (fun x => shell (R⁻¹ • x)*h x) := by
  let A := fun r : ℝ => max 0 (1 - |2*(‖R⁻¹‖*r) - 3|)
  refine ⟨fun r => A r ^ 2,by unfold A; fun_prop,fun r => ⟨sq_nonneg _,?_⟩,?_⟩
  · exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (sub_le_self _ (abs_nonneg _)))
  intro h
  simp only [massL2,lebesgue,sq_abs,mul_pow,shell,norm_smul,A]

theorem massNonzero (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Model p t f g)
    (sel : ∃ K : ℝ, 0<K ∧ ∀ P : ℝ → ℝ, Continuous P → (∀ r,0≤P r ∧ P r≤1) →
      ∀ b : ℝ, 0<b → (∫ x,P ‖x‖*g x^2) ≤ b →
      ∃ h : Profile N, Mode p t f h ∧ S.One h ∧ radial h ∧ (∫ x,P ‖x‖*h x^2) ≤ K*b) :
    (∫ x,g x) ≠ 0 := by
  intro hz
  obtain ⟨K,_,chooseMode⟩ := sel
  let d := (N:ℝ)-2*((N:ℝ)/(2/p-1))
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have he (j) : 0 < ε j := by unfold ε; positivity
  have tk : Tendsto (fun j => K*ε j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
  have step (j : ℕ) : ∃ R : ℝ, (j:ℝ) < R ∧ ∃ h : Profile N,
      Mode p t f h ∧ S.One h ∧ massL2 (fun x => shell (R⁻¹ • x)*h x) / R^d ≤ K*ε j := by
    obtain ⟨R,hR,hb⟩ := ((eventually_gt_atTop (j:ℝ)).and
      (badShell hn hp hu ht hf hg (modeKernel hn hp hu ht hf hg.1) hz (ε j) (he j))).exists
    have hr := lt_of_le_of_lt (Nat.cast_nonneg _) hR
    obtain ⟨P,hc,hp',eq⟩ := penalty N R
    obtain ⟨h,hm,ho,_,hle⟩ := chooseMode P hc hp' (ε j*R^d)
      (mul_pos (he j) (Real.rpow_pos_of_pos hr d)) (by rw [eq]; exact hb)
    rw [eq] at hle
    exact ⟨R,hR,h,hm,ho,(div_le_iff₀ (Real.rpow_pos_of_pos hr d)).mpr
      (hle.trans_eq (mul_assoc _ _ _).symm)⟩
  choose R hR h hh ho hl using step
  have tr : Tendsto R atTop atTop := tendsto_atTop_mono (fun j => (hR j).le)
    tendsto_natCast_atTop_atTop
  have tm : Tendsto (fun j => massL2 (fun x => shell ((R j)⁻¹ • x)*h j x) / (R j)^d)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun j => div_nonneg (massL2_nonneg _) ?_) hl tk
    exact Real.rpow_nonneg ((Nat.cast_nonneg j).trans (hR j).le) _
  obtain ⟨φ,hφ,v,hs,hv,ov⟩ := modeCompact hn hp hu ht hf (h:=h)
    (tendsto_const_nhds (x:=(0:ℝ)))
    (fun j => ⟨(hh j).dom.l2,(hh j).unit,ho j,(hh j).dom.near,(hh j).cost,
      by rw [zero_add]; exact (hh j).eq.le⟩)
    (by simp only [fun j => (hh j).ortho]; exact tendsto_const_nhds)
  exact goodShell hn hp hu ht hf (fun j => hh (φ j)) (fun j => ho (φ j))
    hs hv ov (tr.comp hφ.tendsto_atTop) (tm.comp hφ.tendsto_atTop)
end TF55
end UnitConjecturesTfcTf055ExcludeMass

-- Conjectures.Tfc.Tf055.SFinish
section UnitConjecturesTfcTf055SFinish
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55.S
open Dot042 (Domain mixed dot)
variable {N : ℕ} {p t δ e ℓ : ℝ} {f g h w n : Profile N}


set_option maxHeartbeats 800000 in
theorem selection (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Model p t f g) :
    ∃ K : ℝ, 0<K ∧ ∀ P : ℝ → ℝ, Continuous P → (∀ r,0≤P r ∧ P r≤1) →
      ∀ b : ℝ, 0<b → (∫ x,P ‖x‖*g x^2) ≤ b →
      ∃ h : Profile N, Mode p t f h ∧ One h ∧ radial h ∧ (∫ x,P ‖x‖*h x^2) ≤ K*b := by
  obtain ⟨w,δ,hd,hw,hdw⟩ := direct hn hp hu ht hf hg
  obtain ⟨D,hD,rankD⟩ := rank hn hp hu ht
  let L := 8*(dot f w)^2/δ
  have lp : 0<L := by unfold L; positivity
  refine ⟨(1+D*L)*16,by positivity,?_⟩
  intro P pm pb b bp bg
  obtain ⟨r,_,hr,tr⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < min 1
    (min (δ/8) (δ/8/(16*b))) by positivity)
  let e := fun i => r i*(16*b)
  have te : Tendsto e atTop (𝓝 0) := by simpa [e] using tr.mul_const (16*b)
  have aux (i : ℕ) : ∃ v:Profile N, radial v ∧ (dot f v)^2 ≤ L*e i ∧
      MemLp v 2 volume ∧ massL2 v=1 ∧ One v ∧ FiniteNearForm v ∧
      Integrable (fun x=>pot p t f x*v x^2) volume ∧
      (∫ x,pot p t f x*v x^2) + r i*(∫ x,P ‖x‖*v x^2) ≤ e i+criticalForm v := by
    obtain ⟨a,z⟩ := hr i
    obtain ⟨c,d⟩ := lt_min_iff.mp z
    obtain ⟨d,d'⟩ := lt_min_iff.mp d
    apply pickStep hn hp hu ht hf hg hw hd hdw (by positivity)
      ((lt_div_iff₀ (by positivity : 0 < 16*b)).mp d') a d c.le pm pb
    linarith only [mul_le_mul_of_nonneg_left bg a.le]
  choose v rv ov mv nv sv fv iv ev using aux
  have ho : Tendsto (fun i=>dot f (v i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := squeeze_zero (fun i => sq_nonneg (dot f (v i))) ov
      (by simpa using te.const_mul L)
    simpa [Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using h.sqrt
  have vh (i) : (∫ x,pot p t f x*v i x^2) ≤ e i+criticalForm (v i) :=
    (le_add_of_nonneg_right (mul_nonneg (hr i).1.le (penalty (mv i) pm pb).2)).trans (ev i)
  obtain ⟨φ,hφ,u,hs,hm,h1⟩ := modeCompact hn hp hu ht hf te
    (fun i => ⟨mv i,nv i,sv i,fv i,iv i,vh i⟩) ho
  refine ⟨u,hm,h1,radialLimit hs (fun i => rv (φ i)),passBound pm pb (fun i=>mv (φ i)) hs ?_⟩
  intro j
  let i := φ j
  apply le_of_mul_le_mul_left _ (hr i).1
  have h := rankD hf (mv i) (fv i) (iv i)
  have he := mul_le_mul_of_nonneg_left (ov i) hD.le
  change r i*(∫ x,P ‖x‖*v i x^2) ≤ _
  have eq : r i*((1+D*L)*16*b) = (1+D*L)*e i := by unfold e; ring
  rw [eq]
  linarith only [ev i,h,he]

theorem nonzeroMoment (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Model p t f g) :
    (∫ x,f x*Real.log (f x)*g x) ≠ 0 := by
  have nz (h : Profile N) (hh : Model p t f h) :=
    massNonzero hn hp hu ht hf hh (selection hn hp hu ht hf hh)
  obtain ⟨_,_,sel⟩ := selection hn hp hu ht hf hg
  obtain ⟨u,hm,ho,hr,_⟩ := sel (fun _ => 0) continuous_const (fun _=>⟨le_rfl,zero_le_one⟩)
    1 one_pos (by simp)
  exact massMoment hn hp hu ht hf nz ⟨u,⟨hm,hr,nullDecay hn hp hu ht hf hm
    (modeKernel hn hp hu ht hf hm)⟩,ho⟩ hg

end TF55.S
end
end UnitConjecturesTfcTf055SFinish
