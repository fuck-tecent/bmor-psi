import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part052
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

section
namespace GoldbachDot.HinzMitsuiHeatRemoteCell
open Set HinzMitsuiHeatWeight HinzMitsuiHeatComparable

 


theorem remote_cell_comparable {P τ T R : ℝ} (hP : 0<P) (hT : 0<T) (hR : 0≤R)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (hA : ∀ z, ‖z‖≤T*‖A z‖)
    {x q : ℝ×ℝ} (hq : q∈Metric.closedBall x R) (hs : heatWeight P τ (A q)≠0)
    (hr : 4*T*Real.exp (2*P)*‖A‖*R + 2*R ≤ ‖x‖)
    {p : ℝ×ℝ} (hp : p∈Metric.closedBall x R) :
    let u := ‖x‖/(2*T*Real.exp (2*P))
    let K := 4*T*Real.exp (2*P)*‖A‖
    (A p).1∈Icc u (K*u) ∧ (A p).2∈Icc u (K*u) := by
  let k := Real.exp (2*P)
  let u := ‖x‖/(2*T*k)
  let K := 4*T*k*‖A‖
  have hk : 0<k := Real.exp_pos _
  have hTk : 0<T*k := mul_pos hT hk
  have hK : 0≤K := by dsimp [K]; positivity
  have hremote : K*R+2*R≤‖x‖ := hr
  have hRle : R≤‖x‖ := by linarith [mul_nonneg hK hR]
  have hqR : ‖q-x‖≤R := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hq
  have hpR : ‖p-x‖≤R := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hp
  have hqxR : ‖x-q‖≤R := by rwa [norm_sub_rev]
  have hxq : ‖x‖-R≤‖q‖ := by
    have h := norm_add_le q (x-q)
    rw [show q+(x-q)=x by abel] at h
    linarith
  obtain ⟨hz₁,hz₂,hcomp⟩ := heatWeight_support_ratio hP hs
  have hnq : ‖A q‖ = max (A q).1 (A q).2 := by
    rw [Prod.norm_def,Real.norm_of_nonneg hz₁.le,Real.norm_of_nonneg hz₂.le]
  have hmin : (‖x‖-R)/(T*k)≤ min (A q).1 (A q).2 := by
    apply (div_le_iff₀ hTk).2
    have hh := hxq.trans (hA q)
    rw [hnq] at hh
    exact hh.trans (by simpa only [mul_assoc,mul_comm (min (A q).1 (A q).2)] using
      mul_le_mul_of_nonneg_left hcomp hT.le)
  have hlo : u ≤ (‖x‖-R)/(T*k) - 2*‖A‖*R := by
    rw [le_sub_iff_add_le]
    apply (le_div_iff₀ hTk).2
    rw [add_mul,show u*(T*k)=‖x‖/2 by dsimp [u]; field_simp]
    dsimp [K] at hremote
    nlinarith only [hremote]
  have hdpq : ‖A p-A q‖ ≤ 2*‖A‖*R := by
    rw [←A.map_sub]
    refine (A.le_opNorm _).trans ?_
    have hh := norm_add_le (p-x) (x-q)
    rw [show p-x+(x-q)=p-q by abel] at hh
    calc
      _ ≤ ‖A‖*(2*R) := mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (norm_nonneg _)
      _ = _ := by ring
  have hup : ‖A p‖≤K*u := by
    have hh := norm_add_le (p-x) x
    rw [show p-x+x=p by abel] at hh
    calc
      _ ≤ ‖A‖*‖p‖ := A.le_opNorm p
      _ ≤ ‖A‖*(2*‖x‖) := mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (norm_nonneg _)
      _ = _ := by dsimp [K,u]; field_simp; ring
  have h₁a : ‖(A p).1-(A q).1‖ ≤ 2*‖A‖*R := (norm_fst_le (A p-A q)).trans hdpq
  have h₂a : ‖(A p).2-(A q).2‖ ≤ 2*‖A‖*R := (norm_snd_le (A p-A q)).trans hdpq
  have h₁b : (A q).1≤(A p).1+2*‖A‖*R := by
    rw [Real.norm_eq_abs,abs_le] at h₁a
    linarith [h₁a.1]
  have h₂b : (A q).2≤(A p).2+2*‖A‖*R := by
    rw [Real.norm_eq_abs,abs_le] at h₂a
    linarith [h₂a.1]
  have h₁c : u≤(A p).1 := by
    linarith [hmin.trans (min_le_left (A q).1 (A q).2)]
  have h₂c : u≤(A p).2 := by
    linarith [hmin.trans (min_le_right (A q).1 (A q).2)]
  have h₁d : (A p).1≤K*u := (le_abs_self _).trans ((norm_fst_le (A p)).trans hup)
  have h₂d : (A p).2≤K*u := (le_abs_self _).trans ((norm_snd_le (A p)).trans hup)
  exact ⟨⟨h₁c,h₁d⟩,⟨h₂c,h₂d⟩⟩

 

theorem remote_midpoint {P τ T R : ℝ} (hP : 0<P) (hτ : 0≤τ) (hT : 0<T) (hR : 0≤R)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (hA : ∀ z, ‖z‖≤T*‖A z‖)
    {x : ℝ×ℝ} (hx : x≠0)
    (hr : 4*T*Real.exp (2*P)*‖A‖*R + 2*R ≤ ‖x‖) :
    let u := ‖x‖/(2*T*Real.exp (2*P))
    let K := 4*T*Real.exp (2*P)*‖A‖
    ‖(∫ v in Metric.closedBall (0:ℝ×ℝ) R, heatWeight P τ (A (x+v))) -
      (2*R)^2 • heatWeight P τ (A x)‖ ≤
      (heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖A‖^2)*R^2*(2*R)^2 := by
  dsimp only
  let u := ‖x‖/(2*T*Real.exp (2*P))
  let K := 4*T*Real.exp (2*P)*‖A‖
  have hu : 0<u := div_pos (norm_pos_iff.mpr hx) (by positivity)
  have hK : 0≤K := by dsimp [K]; positivity
  by_cases hh : ∃ q∈Metric.closedBall x R, heatWeight P τ (A q)≠0
  · obtain ⟨q,hq,hs⟩ := hh
    exact heat_square_midpoint hτ hu hK hR A x (fun _ hp ↦
      remote_cell_comparable hP hT hR A hA hq hs hr hp)
  · push Not at hh
    have hval : heatWeight P τ (A x)=0 := hh x (Metric.mem_closedBall_self hR)
    have hcell : ∀ v∈Metric.closedBall (0:ℝ×ℝ) R, heatWeight P τ (A (x+v))=0 := by
      intro v hv
      exact hh (x+v) (by simpa [Metric.mem_closedBall,dist_eq_norm,add_comm x v] using hv)
    have hI : (∫ v in Metric.closedBall (0:ℝ×ℝ) R, heatWeight P τ (A (x+v)))=0 := by
      calc
        _ = ∫ v in Metric.closedBall (0:ℝ×ℝ) R, (0:ℝ) :=
          MeasureTheory.setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hcell
        _ = 0 := by simp
    rw [hval,hI,smul_zero,sub_zero,norm_zero]
    have := heatConstant_nonneg P hK
    positivity

end GoldbachDot.HinzMitsuiHeatRemoteCell

end

section
namespace GoldbachDot.HinzMitsuiHeatGoldenCell
open Set GoldenTypeI HinzVaughan HinzMitsuiHeatWeight
  HinzMitsuiHeatComparable HinzMitsuiHeatRemoteCell

 

noncomputable def embeddingCLM (r s : ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (X+r • Y).prod (X+s • Y)

noncomputable def embeddingInv (r s : ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((r-s)⁻¹ • (r • Y-s • X)).prod ((r-s)⁻¹ • (X-Y))

theorem embeddingCLM_apply (r s : ℝ) (v : ℝ×ℝ) :
    embeddingCLM r s v=(v.1+r*v.2,v.1+s*v.2) := by
  simp [embeddingCLM]

theorem embeddingInv_apply (r s : ℝ) (v : ℝ×ℝ) :
    embeddingInv r s v=((r-s)⁻¹*(r*v.2-s*v.1),(r-s)⁻¹*(v.1-v.2)) := by
  simp [embeddingInv]

theorem embeddingCLM_integral (r s : ℝ) (a : GI) :
    embeddingCLM r s ((a.re:ℝ),(a.im:ℝ)) = (σ r a,σ s a) := by
  rw [embeddingCLM_apply,σ,σ]
  simp only
  congr 1 <;> ring

theorem embeddingInv_left {r s : ℝ} (hrs : r≠s) (v : ℝ×ℝ) :
    embeddingInv r s (embeddingCLM r s v)=v := by
  rw [embeddingCLM_apply, embeddingInv_apply]
  apply Prod.ext
  · simp only
    field_simp
    <;> ring
  · simp only
    field_simp
    <;> ring

noncomputable def inverseBound (r s : ℝ) : ℝ :=
  max 1 ‖embeddingInv r s‖

theorem inverseBound_pos (r s : ℝ) : 0 < inverseBound r s :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem embeddingCLM_norm_lower {r s : ℝ} (hrs : r≠s) (v : ℝ×ℝ) :
    ‖v‖ ≤ inverseBound r s*‖embeddingCLM r s v‖ := calc
  ‖v‖ = ‖embeddingInv r s (embeddingCLM r s v)‖ := by rw [embeddingInv_left hrs]
  _ ≤ ‖embeddingInv r s‖*‖embeddingCLM r s v‖ := (embeddingInv r s).le_opNorm _
  _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem golden_remote_midpoint {r s τ R : ℝ} (hr : 1<r) (hrs : r≠s) (hτ : 0≤τ) (hR : 0≤R)
    {x : ℝ×ℝ} (hx : x≠0)
    (hremote : 4*inverseBound r s*Real.exp (2*Real.log (r^2))*‖embeddingCLM r s‖*R + 2*R ≤ ‖x‖) :
    let P := Real.log (r^2)
    let A := embeddingCLM r s
    let T := inverseBound r s
    let u := ‖x‖/(2*T*Real.exp (2*P))
    let K := 4*T*Real.exp (2*P)*‖A‖
    ‖(∫ v in Metric.closedBall (0:ℝ×ℝ) R, heatWeight P τ (A (x+v))) -
      (2*R)^2 • heatWeight P τ (A x)‖ ≤
      (heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖A‖^2)*R^2*(2*R)^2 :=
  remote_midpoint (Real.log_pos (by nlinarith)) hτ (inverseBound_pos _ _) hR
    (embeddingCLM r s) (embeddingCLM_norm_lower hrs) hx hremote

end GoldbachDot.HinzMitsuiHeatGoldenCell

end

section
namespace GoldbachDot.HinzMitsuiHeatTiling

open Set MeasureTheory Function
open scoped Topology

noncomputable def center (m : ℝ) (a : ℝ×ℝ) (n : ℤ×ℤ) : ℝ×ℝ :=
  (a.1+m*n.1,a.2+m*n.2)

noncomputable def offsets (m : ℝ) : Set (ℝ×ℝ) :=
  Ico (-(m/2)) (m/2) ×ˢ Ico (-(m/2)) (m/2)

noncomputable def cell (m : ℝ) (a : ℝ×ℝ) (n : ℤ×ℤ) : Set (ℝ×ℝ) :=
  Ico ((center m a n).1-m/2) ((center m a n).1+m/2) ×ˢ
  Ico ((center m a n).2-m/2) ((center m a n).2+m/2)

noncomputable def cellIndex (m : ℝ) (a x : ℝ×ℝ) : ℤ×ℤ :=
  (⌊(x.1-a.1+m/2)/m⌋,⌊(x.2-a.2+m/2)/m⌋)

private theorem scalar_mem_iff {m a x : ℝ} (hm : 0<m) (j : ℤ) :
    x∈Ico (a+m*j-m/2) (a+m*j+m/2) ↔ ⌊(x-a+m/2)/m⌋ = j := by
  rw [mem_Ico,Int.floor_eq_iff,le_div_iff₀ hm,div_lt_iff₀ hm]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

theorem mem_cell_iff {m : ℝ} (hm : 0<m) {a x : ℝ×ℝ} {n : ℤ×ℤ} :
    x∈cell m a n ↔ cellIndex m a x=n := by
  simp only [cell,Set.mem_prod,center,cellIndex,Prod.ext_iff]
  rw [scalar_mem_iff hm,scalar_mem_iff hm]

theorem cell_pairwise (m : ℝ) (hm : 0<m) (a : ℝ×ℝ) :
    Pairwise (Disjoint on cell m a) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hxi hxj
  exact hij ((mem_cell_iff hm).mp hxi ▸ (mem_cell_iff hm).mp hxj)

theorem cell_iUnion (m : ℝ) (hm : 0<m) (a : ℝ×ℝ) :
    (⋃ n : ℤ×ℤ, cell m a n)=univ := by
  refine eq_univ_of_forall ?_
  intro x
  exact mem_iUnion.mpr ⟨cellIndex m a x,(mem_cell_iff hm).mpr rfl⟩

theorem cell_measurable (m : ℝ) (a : ℝ×ℝ) (n : ℤ×ℤ) : MeasurableSet (cell m a n) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem translate_offsets (m : ℝ) (a : ℝ×ℝ) (n : ℤ×ℤ) :
    (fun v : ℝ×ℝ ↦ center m a n+v) '' offsets m = cell m a n := by
  let c := center m a n
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    change (c.1+v.1∈ Ico (c.1-m/2) (c.1+m/2)) ∧
      (c.2+v.2∈ Ico (c.2-m/2) (c.2+m/2))
    change v.1∈Ico (-(m/2)) (m/2) ∧ v.2∈Ico (-(m/2)) (m/2) at hv
    exact ⟨⟨by linarith [hv.1.1],by linarith [hv.1.2]⟩,
      ⟨by linarith [hv.2.1],by linarith [hv.2.2]⟩⟩
  · intro hx
    change x.1∈Ico (c.1-m/2) (c.1+m/2) ∧ x.2∈Ico (c.2-m/2) (c.2+m/2) at hx
    refine ⟨x-c,?_,by change c+(x-c)=x; abel⟩
    change (x.1-c.1∈Ico (-(m/2)) (m/2)) ∧ (x.2-c.2∈Ico (-(m/2)) (m/2))
    exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩⟩

private theorem closedSquare_eq (m : ℝ) :
    Metric.closedBall (0 : ℝ×ℝ) (m/2) = Icc (-(m/2)) (m/2) ×ˢ Icc (-(m/2)) (m/2) := by
  ext v
  simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
    Set.mem_prod,Set.mem_Icc,Real.norm_eq_abs,abs_le]

theorem restrict_offsets (m : ℝ) :
    (volume : Measure (ℝ×ℝ)).restrict (offsets m) =
      volume.restrict (Metric.closedBall 0 (m/2)) := by
  rw [offsets,closedSquare_eq, Measure.volume_eq_prod,←Measure.prod_restrict,
    restrict_Ico_eq_restrict_Icc, ←Measure.prod_restrict]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

 


theorem cell_integral_eq (m : ℝ) (a : ℝ×ℝ) (n : ℤ×ℤ) (f : (ℝ×ℝ) → F) :
    (∫ x in cell m a n, f x) =
      ∫ v in Metric.closedBall 0 (m/2), f (center m a n+v) := by
  let c := center m a n
  have h₁ := measurePreserving_add_left (volume : Measure ℝ) c.1
  have h₂ := measurePreserving_add_left (volume : Measure ℝ) c.2
  have h : MeasurePreserving (fun v : ℝ×ℝ ↦ c+v) volume volume := h₁.prod h₂
  have he := (MeasurableEquiv.addLeft c).measurableEmbedding
  have hi := (h.restrict_image_emb he (offsets m)).integral_comp he f
  rw [translate_offsets,restrict_offsets] at hi
  exact hi.symm

 


theorem hasSum_cell_integral {m : ℝ} (hm : 0<m) (a : ℝ×ℝ)
    {f : (ℝ×ℝ) → F} (hf : Integrable f) :
    HasSum (fun n : ℤ×ℤ ↦ ∫ v in Metric.closedBall 0 (m/2), f (center m a n+v))
      (∫ x, f x) := by
  have h := hasSum_integral_iUnion (cell_measurable m a) (cell_pairwise m hm a)
    (f:=f) (μ:=volume) (by rw [cell_iUnion m hm a,integrableOn_univ]; exact hf)
  simp_rw [cell_iUnion m hm a,setIntegral_univ,cell_integral_eq] at h
  exact h


end GoldbachDot.HinzMitsuiHeatTiling

end

section
namespace GoldbachDot.HinzMitsuiHeatIntegrable

open Set MeasureTheory HinzMitsuiHeatWeight HinzMitsuiHeatScalars HinzMitsuiHeatGoldenCell
  HinzMitsuiSmoothAngle HinzMitsuiHeatBump

theorem heatWeight_measurable (P τ : ℝ) : Measurable (heatWeight P τ) := by
  unfold heatWeight
  apply Measurable.ite
  · have h0 : Measurable (fun _ : ℝ×ℝ ↦ (0:ℝ)) := measurable_const
    exact (measurableSet_lt h0 measurable_fst).inter (measurableSet_lt h0 measurable_snd)
  · apply Measurable.mul
    · apply angularBump_contDiff.continuous.measurable.comp
      exact (((Real.measurable_log.comp measurable_fst).sub
        (Real.measurable_log.comp measurable_snd)).div_const _)
    · fun_prop
  · exact measurable_const

 

theorem heatWeight_majorant {P τ T : ℝ} (hP : 0<P) (hτ : 0≤τ) (hT : 0<T)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (hA : ∀ z, ‖z‖≤T*‖A z‖) (x : ℝ×ℝ) :
    ‖heatWeight P τ (A x)‖ ≤
      3*Real.exp (-(τ/(2*T^2*Real.exp (2*P)))*(x.1^2+x.2^2)) := by
  by_cases h : heatWeight P τ (A x)=0
  · rw [h,norm_zero]
    positivity
  let y := A x
  let K := Real.exp (2*P)
  let D := 2*T^2*K
  have hK : 0<K := Real.exp_pos _
  have hD : 0<D := by dsimp [D]; positivity
  obtain ⟨h₁,h₂,hs⟩ := heatWeight_support_ratio hP h
  have hN : ‖y‖^2≤K*(y.1*y.2) := by
    rw [Prod.norm_def,Real.norm_of_nonneg h₁.le,Real.norm_of_nonneg h₂.le]
    rcases le_total y.1 y.2 with hy | hy
    · rw [max_eq_right hy,min_eq_left hy] at hs
      rw [max_eq_right hy,pow_two]
      have hh := mul_le_mul_of_nonneg_right hs h₂.le
      dsimp [K]
      nlinarith only [hh]
    · rw [max_eq_left hy,min_eq_right hy] at hs
      rw [max_eq_left hy,pow_two]
      have hh := mul_le_mul_of_nonneg_right hs h₁.le
      dsimp [K]
      nlinarith only [hh]
  have hx : ‖x‖^2≤T^2*‖y‖^2 := by
    rw [←mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT.le (norm_nonneg _))).mpr (hA x)
  have hx₁ : x.1^2≤‖x‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg x.1) (norm_nonneg x)).mpr (norm_fst_le x)
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  have hx₂ : x.2^2≤‖x‖^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg x.2) (norm_nonneg x)).mpr (norm_snd_le x)
    simpa only [Real.norm_eq_abs, sq_abs] using hh
  have hratio : (x.1^2+x.2^2)/D ≤ y.1*y.2 := by
    apply (div_le_iff₀ hD).mpr
    have hh := mul_le_mul_of_nonneg_left hN (sq_nonneg T)
    dsimp [D]
    nlinarith only [hx₁,hx₂,hx,hh]
  change ‖heatWeight P τ y‖ ≤ 3*Real.exp (-(τ/D)*(x.1^2+x.2^2))
  rw [heatWeight,ite_eq_left ⟨h₁,h₂⟩,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul (bump_norm _) _ (Real.exp_pos _).le (by norm_num)
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonpos_left hratio (neg_nonpos.mpr hτ)
  rwa [show -τ*((x.1^2+x.2^2)/D) = -(τ/D)*(x.1^2+x.2^2) by ring] at hh

theorem heatWeight_integrable {P τ T : ℝ} (hP : 0<P) (hτ : 0<τ) (hT : 0<T)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (hA : ∀ z, ‖z‖≤T*‖A z‖) :
    Integrable (fun x ↦ heatWeight P τ (A x)) := by
  let b := τ/(2*T^2*Real.exp (2*P))
  have hb : 0<b := by dsimp [b]; positivity
  have hi : Integrable (fun x : ℝ ↦ Real.exp (-b*x^2)) := integrable_exp_neg_mul_sq hb
  have hmajor : Integrable (fun x : ℝ×ℝ ↦ 3*Real.exp (-b*(x.1^2+x.2^2))) := by
    have hprod := hi.mul_prod hi
    have he (x : ℝ×ℝ) : Real.exp (-b*(x.1^2+x.2^2)) =
      Real.exp (-b*x.1^2)*Real.exp (-b*x.2^2) := by rw [←Real.exp_add]; congr 1; ring
    simp_rw [he]
    exact hprod.const_mul _
  exact hmajor.mono' ((heatWeight_measurable P τ).comp A.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ (heatWeight_majorant hP hτ.le hT A hA))

theorem golden_heat_integrable {r s τ : ℝ} (hr : 1<r) (hrs : r≠s) (hτ : 0<τ) :
    Integrable (fun x ↦ heatWeight (Real.log (r^2)) τ (embeddingCLM r s x)) :=
  heatWeight_integrable (Real.log_pos (by nlinarith)) hτ (inverseBound_pos ..)
    (embeddingCLM r s) (embeddingCLM_norm_lower hrs)

 

theorem hasSum_golden_heat_cell {r s τ m : ℝ} (hr : 1<r) (hrs : r≠s) (hτ : 0<τ)
    (hm : 0<m) (a : ℝ×ℝ) :
    let P := Real.log (r^2)
    let A := embeddingCLM r s
    HasSum (fun n : ℤ×ℤ ↦ ∫ v in Metric.closedBall 0 (m/2),
      heatWeight P τ (A (HinzMitsuiHeatTiling.center m a n+v)))
      (∫ x, heatWeight P τ (A x)) := by
  dsimp only
  have hi : Integrable (fun x ↦ heatWeight (Real.log (r^2)) τ (embeddingCLM r s x)) :=
    golden_heat_integrable hr hrs hτ
  exact HinzMitsuiHeatTiling.hasSum_cell_integral (F:=ℝ)
    (f:=fun x ↦ heatWeight (Real.log (r^2)) τ (embeddingCLM r s x)) hm a hi

end GoldbachDot.HinzMitsuiHeatIntegrable

end

section
namespace GoldbachDot.HinzMitsuiHeatGridShell

open Finset

 
def box (j : ℕ) : Finset (ℤ×ℤ) :=
  Finset.Icc (-(j:ℤ)) (j:ℤ) ×ˢ Finset.Icc (-(j:ℤ)) (j:ℤ)

private theorem natAbs_iff {z : ℤ} {j : ℕ} : z.natAbs≤j ↔ -(j:ℤ)≤z ∧ z≤j := by
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]

theorem mem_box {j : ℕ} {v : ℤ×ℤ} :
    v∈box j ↔ max v.1.natAbs v.2.natAbs≤j := by
  simp only [box,Finset.mem_product,Finset.mem_Icc,max_le_iff,natAbs_iff]

theorem box_mono : Monotone box := by
  intro i j hij v hv
  exact mem_box.mpr ((mem_box.mp hv).trans hij)

theorem box_card (j : ℕ) : (box j).card=(2*j+1)^2 := by
  unfold box
  rw [Finset.card_product,Int.card_Icc,pow_two]
  have h : ((j:ℤ)+1-(-(j:ℤ))).toNat=2*j+1 := by omega
  rw [h]

 

def shell (j : ℕ) : Finset (ℤ×ℤ) :=
  box (j+1) \ box j

theorem mem_shell {j : ℕ} {v : ℤ×ℤ} :
    v∈shell j ↔ max v.1.natAbs v.2.natAbs=j+1 := by
  simp only [shell,Finset.mem_sdiff,mem_box,not_le]
  omega

theorem shell_card (j : ℕ) : (shell j).card=8*(j+1) := by
  unfold shell
  rw [Finset.card_sdiff_of_subset (box_mono (show j≤j+1 by omega)),box_card,box_card]
  have h : (2*(j+1)+1)^2 = (2*j+1)^2 + 8*(j+1) := by ring
  omega

end GoldbachDot.HinzMitsuiHeatGridShell

end
