import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part053
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

section
namespace GoldbachDot.HinzMitsuiHeatGaussianShell
open HinzMitsuiHeatGridShell

noncomputable def gaussianHarmonic (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a*((n:ℝ)+1)^2)/((n:ℝ)+1)

theorem gaussianHarmonic_nonneg (a : ℝ) (n : ℕ) : 0≤gaussianHarmonic a n := by
  unfold gaussianHarmonic
  positivity

private theorem gaussianHarmonic_le_power {a : ℝ} (ha : 0<a) (n : ℕ) :
    gaussianHarmonic a n ≤ (Real.exp (-a))^(n+1)/((n:ℝ)+1) := by
  have h : (1:ℝ)≤(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hsq : (n:ℝ)+1≤((n:ℝ)+1)^2 := by nlinarith
  rw [gaussianHarmonic, ←Real.exp_nat_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr ha.le)]

private theorem power_hasSum {a : ℝ} (ha : 0<a) :
    HasSum (fun n : ℕ ↦ (Real.exp (-a))^(n+1)/((n:ℝ)+1))
      (-Real.log (1-Real.exp (-a))) :=
  Real.hasSum_pow_div_log_of_abs_lt_one (by
    rw [abs_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ha)

theorem gaussianHarmonic_summable {a : ℝ} (ha : 0<a) : Summable (gaussianHarmonic a) :=
  (power_hasSum ha).summable.of_nonneg_of_le (gaussianHarmonic_nonneg a)
    (gaussianHarmonic_le_power ha)

 

theorem tsum_gaussianHarmonic_le {a : ℝ} (ha : 0<a) :
    (∑' n : ℕ, gaussianHarmonic a n) ≤ Real.log (1+a⁻¹) := by
  have h := (gaussianHarmonic_summable ha).tsum_le_tsum (gaussianHarmonic_le_power ha)
    (power_hasSum ha).summable
  rw [(power_hasSum ha).tsum_eq] at h
  refine h.trans ?_
  have h₁ : Real.exp (-a) ≤ (1+a)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm 1 a] using Real.add_one_le_exp a)
  have h₂ : (1+a⁻¹)⁻¹ ≤ 1-Real.exp (-a) := by
    have hh : (1+a⁻¹)⁻¹=1-(1+a)⁻¹ := by field_simp; ring
    rw [hh]
    linarith
  calc
    _ ≤ -Real.log ((1+a⁻¹)⁻¹) := neg_le_neg (Real.log_le_log (by positivity) h₂)
    _ = _ := by rw [Real.log_inv,neg_neg]

noncomputable def shellMajorant (a : ℝ) (j : ℕ) : ℝ :=
  ((shell j).card:ℝ)*Real.exp (-a*((j:ℝ)+1)^2) / ((j:ℝ)+1)^2

theorem shellMajorant_eq (a : ℝ) (j : ℕ) : shellMajorant a j=8*gaussianHarmonic a j := by
  unfold shellMajorant gaussianHarmonic
  rw [shell_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  norm_num
  field_simp

theorem shellMajorant_summable {a : ℝ} (ha : 0<a) :
    Summable (shellMajorant a) := by
  rw [show shellMajorant a = (fun j ↦ 8*gaussianHarmonic a j) from funext (shellMajorant_eq a)]
  exact (gaussianHarmonic_summable ha).mul_left _

 

theorem tsum_shellMajorant_le {a : ℝ} (ha : 0<a) :
    (∑' j : ℕ, shellMajorant a j) ≤ 8*Real.log (1+a⁻¹) := by
  simp_rw [shellMajorant_eq,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_gaussianHarmonic_le ha) (by norm_num)

end GoldbachDot.HinzMitsuiHeatGaussianShell

end

section
namespace GoldbachDot.HinzMitsuiHeatShellAssembly
open Set HinzMitsuiHeatGridShell HinzMitsuiHeatGaussianShell

def gridRadius (z : ℤ×ℤ) : ℕ := max z.1.natAbs z.2.natAbs

def layer : ℕ → Finset (ℤ×ℤ)
  | 0 => box 0
  | j+1 => shell j

theorem mem_layer {j : ℕ} {z : ℤ×ℤ} : z∈layer j ↔ gridRadius z=j := by
  cases j with
  | zero => simpa only [layer,mem_box,gridRadius,Nat.le_zero]
  | succ j => simpa only [layer,mem_shell,gridRadius]

noncomputable def radialValue (a : ℝ) (j : ℕ) : ℝ :=
  if j=0 then 0 else Real.exp (-a*(j:ℝ)^2)/(j:ℝ)^2

noncomputable def gridEnvelope (a : ℝ) (z : ℤ×ℤ) : ℝ :=
  radialValue a (gridRadius z)

theorem gridEnvelope_nonneg (a : ℝ) (z : ℤ×ℤ) : 0≤gridEnvelope a z := by
  unfold gridEnvelope radialValue
  split <;> positivity

private theorem layer_partition (z : ℤ×ℤ) : ∃! j, z ∈ (↑(layer j) : Set (ℤ×ℤ)) := by
  refine ⟨gridRadius z,mem_layer.mpr rfl,?_⟩
  intro j hj
  exact (mem_layer.mp hj).symm

private theorem gridEnvelope_fiberSum (a : ℝ) (j : ℕ) :
    (∑' z : (↑(layer j) : Set (ℤ×ℤ)), gridEnvelope a (z : ℤ×ℤ)) =
      ((layer j).card:ℝ)*radialValue a j := by
  letI : Fintype (↥(↑(layer j) : Set (ℤ×ℤ))) := Fintype.ofFinset (layer j) (fun _ ↦ Iff.rfl)
  have h (z : (↑(layer j) : Set (ℤ×ℤ))) : gridEnvelope a (z : ℤ×ℤ)=radialValue a j :=
    congrArg (radialValue a) (mem_layer.mp z.property)
  simp only [h,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  exact_mod_cast Fintype.card_ofFinset (layer j) (fun z ↦ Iff.rfl)

private theorem layerMajorant_succ (a : ℝ) (j : ℕ) :
    ((layer (j+1)).card:ℝ)*radialValue a (j+1)=shellMajorant a j := by
  simp only [layer,radialValue,Nat.add_one_ne_zero,ite_false,Nat.cast_add,Nat.cast_one,
    shellMajorant,mul_div_assoc]

private theorem layerMajorant_summable {a : ℝ} (ha : 0<a) :
    Summable fun j ↦ ((layer j).card:ℝ)*radialValue a j := by
  apply (summable_nat_add_iff 1).mp
  simp only [layerMajorant_succ]
  exact shellMajorant_summable ha

theorem gridEnvelope_summable {a : ℝ} (ha : 0<a) : Summable (gridEnvelope a) := by
  apply (summable_partition (gridEnvelope_nonneg a) layer_partition).mpr
  refine ⟨fun j ↦ ?_,?_⟩
  · letI : Fintype (↥(↑(layer j) : Set (ℤ×ℤ))) := Fintype.ofFinset (layer j) (fun _ ↦ Iff.rfl)
    exact (hasSum_fintype _).summable
  · simpa only [gridEnvelope_fiberSum] using layerMajorant_summable ha

theorem gridEnvelope_tsum_eq {a : ℝ} (ha : 0<a) :
    (∑' z : ℤ×ℤ, gridEnvelope a z) = ∑' j : ℕ, shellMajorant a j := by
  let e := Set.sigmaEquiv (fun j : ℕ ↦ (↑(layer j) : Set (ℤ×ℤ))) layer_partition
  let f := fun z ↦ gridEnvelope a (e z)
  have hf : Summable f := e.summable_iff.mpr (gridEnvelope_summable ha)
  have hfin (j : ℕ) : Summable fun z : (↑(layer j) : Set (ℤ×ℤ)) ↦ f ⟨j,z⟩ := by
    letI : Fintype (↥(↑(layer j) : Set (ℤ×ℤ))) := Fintype.ofFinset (layer j) (fun _ ↦ Iff.rfl)
    exact (hasSum_fintype _).summable
  calc
    _ = ∑' z, f z := (e.tsum_eq _).symm
    _ = ∑' j : ℕ, ∑' z : (↑(layer j) : Set (ℤ×ℤ)), f ⟨j,z⟩ := hf.tsum_sigma' hfin
    _ = ∑' j : ℕ, ((layer j).card:ℝ)*radialValue a j := by
      refine tsum_congr (fun j ↦ ?_)
      exact gridEnvelope_fiberSum a j
    _ = _ := by
      rw [(layerMajorant_summable ha).tsum_eq_zero_add,
        show radialValue a 0 = 0 by simp [radialValue],mul_zero,zero_add]
      exact tsum_congr (layerMajorant_succ a)

theorem tsum_gridEnvelope_le {a : ℝ} (ha : 0<a) :
    (∑' z : ℤ×ℤ, gridEnvelope a z) ≤ 8*Real.log (1+a⁻¹) := by
  rw [gridEnvelope_tsum_eq ha]
  exact tsum_shellMajorant_le ha

end GoldbachDot.HinzMitsuiHeatShellAssembly

end

section
namespace GoldbachDot.HinzMitsuiHeatCenterBounds
open Set HinzMitsuiHeatGoldenCell HinzMitsuiHeatComparable HinzMitsuiHeatWeight
  HinzMitsuiHeatShellAssembly HinzMitsuiHeatTiling

 

theorem center_norm_lower {m : ℝ} (hm : 0<m) {a : ℝ×ℝ}
    (ha₁ : a.1∈Icc 0 m) (ha₂ : a.2∈Icc 0 m) (n : ℤ×ℤ) :
    m*((gridRadius n:ℝ)-1)≤‖center m a n‖ := by
  let v : ℝ×ℝ := ((n.1:ℝ),(n.2:ℝ))
  have hv : ‖v‖=(gridRadius n:ℝ) := by
    unfold v gridRadius
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Nat.cast_max]
    simp only [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have hc : center m a n = a+m • v := by
    apply Prod.ext <;> rfl
  have ha : ‖a‖ ≤ m := by
    rw [Prod.norm_def,Real.norm_of_nonneg ha₁.1,Real.norm_of_nonneg ha₂.1,max_le_iff]
    exact ⟨ha₁.2,ha₂.2⟩
  have hh := norm_sub_le (center m a n) a
  rw [show center m a n-a=m • v by rw [hc]; abel, norm_smul,Real.norm_of_nonneg hm.le,hv] at hh
  linarith

theorem center_norm_lower_half {m : ℝ} (hm : 0<m) {a : ℝ×ℝ}
    (ha₁ : a.1∈Icc 0 m) (ha₂ : a.2∈Icc 0 m) {n : ℤ×ℤ} (hj : 2≤gridRadius n) :
    m*(gridRadius n:ℝ)/2≤‖center m a n‖ := by
  have hj' : (2:ℝ)≤(gridRadius n:ℝ) := by exact_mod_cast hj
  calc
    _ = m*((gridRadius n:ℝ)/2) := by ring
    _ ≤ m*((gridRadius n:ℝ)-1) := mul_le_mul_of_nonneg_left (by linarith) hm.le
    _ ≤ _ := center_norm_lower hm ha₁ ha₂ n

end GoldbachDot.HinzMitsuiHeatCenterBounds

end

section
namespace GoldbachDot.HinzMitsuiHeatRemoteEnvelope
open Set MeasureTheory HinzMitsuiHeatRemoteCell HinzMitsuiHeatWeight HinzMitsuiHeatComparable
  HinzMitsuiHeatShellAssembly HinzMitsuiHeatTiling HinzMitsuiHeatCenterBounds

noncomputable def cellAverage (m : ℝ) (f : (ℝ×ℝ) → ℝ) (x : ℝ×ℝ) : ℝ :=
  (∫ v in Metric.closedBall 0 (m/2), f (x+v))/m^2

noncomputable def shape (P T : ℝ) (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) : ℝ :=
  4*T*Real.exp (2*P)*‖A‖

noncomputable def distanceScale (P T : ℝ) : ℝ := 4*T*Real.exp (2*P)

noncomputable def gaussianScale (P T τ m : ℝ) : ℝ :=
  τ*m^2/(2*(distanceScale P T)^2)

noncomputable def envelopeConstant (P T : ℝ) (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) : ℝ :=
  heatConstant P (shape P T A)*‖A‖^2*(distanceScale P T)^2/4

theorem envelopeConstant_nonneg (P : ℝ) {T : ℝ} (hT : 0≤T)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) : 0≤envelopeConstant P T A := by
  unfold envelopeConstant
  have hK : 0≤shape P T A := by unfold shape; positivity
  have := heatConstant_nonneg P hK
  positivity

 


theorem remote_sample_sub_average {P τ T m : ℝ} (hP : 0<P) (hτ : 0≤τ) (hT : 0<T) (hm : 0<m)
    (A : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ)) (hA : ∀ z, ‖z‖≤T*‖A z‖)
    {a : ℝ×ℝ} (ha₁ : a.1∈Icc 0 m) (ha₂ : a.2∈Icc 0 m) {n : ℤ×ℤ}
    (hj : 2≤gridRadius n) (hj' : shape P T A+2≤(gridRadius n:ℝ)) :
    let f := fun x ↦ heatWeight P τ (A x)
    let x := center m a n
    ‖f x-cellAverage m f x‖ ≤
      envelopeConstant P T A*gridEnvelope (gaussianScale P T τ m) n := by
  let f := fun x ↦ heatWeight P τ (A x)
  let x := center m a n
  let j := (gridRadius n:ℝ)
  let d := distanceScale P T
  let K := shape P T A
  let u := ‖x‖/(2*T*Real.exp (2*P))
  let v := m*j/d
  have hjpos : 0<j := by
    have hn : 0<gridRadius n := by omega
    change 0 < (gridRadius n : ℝ)
    exact_mod_cast hn
  have hd : 0<d := by dsimp [d,distanceScale]; positivity
  have hv : 0<v := div_pos (mul_pos hm hjpos) hd
  have hcx : m*j/2≤‖x‖ := center_norm_lower_half hm ha₁ ha₂ hj
  have hx : x≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hcx)
  have hremote : 4*T*Real.exp (2*P)*‖A‖*(m/2)+2*(m/2)≤‖x‖ := by
    refine le_trans ?_ hcx
    have hh := mul_le_mul_of_nonneg_left hj' hm.le
    unfold shape at hh
    linarith
  have hraw := remote_midpoint hP hτ hT (by positivity : 0≤m/2) A hA hx hremote
  change ‖(∫ t in Metric.closedBall 0 (m/2), f (x+t))-(2*(m/2))^2 • f x‖ ≤
    (heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖A‖^2)*(m/2)^2*(2*(m/2))^2 at hraw
  rw [show 2*(m/2)=m by ring,smul_eq_mul] at hraw
  have hvu : v≤u := by
    apply (le_div_iff₀ (by positivity : 0<2*T*Real.exp (2*P))).mpr
    calc
      _ = m*j/2 := by dsimp [v,d,distanceScale]; field_simp; ring
      _ ≤ _ := hcx
  have hsq : v^2≤u^2 := (sq_le_sq₀ hv.le (hv.le.trans hvu)).mpr hvu
  have hi : (u^2)⁻¹≤(v^2)⁻¹ := inv_anti₀ (sq_pos_of_pos hv) hsq
  have he : Real.exp (-τ*u^2/2)≤Real.exp (-τ*v^2/2) := by
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hτ)])
  have hK : 0≤K := by dsimp [K,shape]; positivity
  have hC := heatConstant_nonneg P hK
  have hnum :
      (heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖A‖^2)*(m/2)^2 ≤
      (heatConstant P K*(v^2)⁻¹*Real.exp (-τ*v^2/2)*‖A‖^2)*(m/2)^2 := by
    gcongr
  have hnormalize :
      ‖f x-cellAverage m f x‖ ≤
        (heatConstant P K*(u^2)⁻¹*Real.exp (-τ*u^2/2)*‖A‖^2)*(m/2)^2 := by
    unfold cellAverage
    rw [show f x-(∫ t in Metric.closedBall 0 (m/2), f (x+t))/m^2 =
       -(((∫ t in Metric.closedBall 0 (m/2), f (x+t))-m^2*f x)/m^2) by field_simp; ring,
       norm_neg,norm_div,Real.norm_of_nonneg (sq_nonneg m)]
    exact (div_le_iff₀ (sq_pos_of_pos hm)).mpr hraw
  refine hnormalize.trans (hnum.trans_eq ?_)
  have hj0 : ¬ gridRadius n=0 := by omega
  rw [show -τ*v^2/2 = -(gaussianScale P T τ m)*j^2 by
    unfold gaussianScale; dsimp only [v,d]; field_simp]
  unfold gridEnvelope radialValue envelopeConstant
  rw [ite_eq_right hj0]
  change (heatConstant P K*(v^2)⁻¹*Real.exp (-(gaussianScale P T τ m)*j^2)*‖A‖^2)*(m/2)^2 =
    (heatConstant P K*‖A‖^2*d^2/4)*(Real.exp (-(gaussianScale P T τ m)*j^2)/j^2)
  dsimp only [v]
  field_simp
  ring

end GoldbachDot.HinzMitsuiHeatRemoteEnvelope

end

section
namespace GoldbachDot.HinzMitsuiHeatQuadratureAssembly
open HinzMitsuiHeatGridShell HinzMitsuiHeatShellAssembly

 


theorem grid_sum_sub_integral {a B C : ℝ} (ha : 0<a) (hC : 0≤C) {J : ℕ}
    {f g : (ℤ×ℤ) → ℝ} {I : ℝ} (hg : HasSum g I)
    (hnear : ∀ z∈box J, ‖f z-g z‖ ≤ B)
    (hfar : ∀ z∉box J, ‖f z-g z‖ ≤ C*gridEnvelope a z) :
    Summable f ∧ ‖(∑' z, f z)-I‖ ≤ ((box J).card:ℝ)*B + C*(8*Real.log (1+a⁻¹)) := by
  classical
  let e := fun z ↦ f z-g z
  let near := fun z ↦ if z∈box J then B else 0
  let far := fun z ↦ C*gridEnvelope a z
  have hn : HasSum near (((box J).card:ℝ)*B) := by
    have hh : HasSum near (∑ z ∈ box J, near z) :=
      hasSum_sum_of_ne_finset_zero (fun z hz ↦ by simp [near,hz])
    have hh' : (∑ z ∈ box J, near z)=((box J).card:ℝ)*B := by
      rw [Finset.sum_congr rfl (fun z hz ↦ show near z=B by simp [near,hz])]
      simp [nsmul_eq_mul]
    rwa [hh'] at hh
  have hfarSum := (gridEnvelope_summable ha).hasSum.mul_left C
  have hmajor := hn.add hfarSum
  have hm (z : ℤ×ℤ) : ‖e z‖ ≤ near z+far z := by
    by_cases hz : z∈box J
    · have hh : 0≤C*gridEnvelope a z := mul_nonneg hC (gridEnvelope_nonneg a z)
      simpa [near,far,hz] using le_trans (hnear z hz) (le_add_of_nonneg_right hh)
    · simpa [near,far,hz] using hfar z hz
  have he : Summable e := hmajor.summable.of_norm_bounded hm
  have hf : Summable f := by
    have hh := he.add hg.summable
    have h_eq : (fun z ↦ e z+g z)=f := by funext z; simp [e]
    rwa [h_eq] at hh
  refine ⟨hf,?_⟩
  have hbound : ‖∑' z, e z‖ ≤ ((box J).card:ℝ)*B + C*(∑' z, gridEnvelope a z) :=
    tsum_of_norm_bounded hmajor hm
  change ‖∑' z, (f z-g z)‖ ≤ _ at hbound
  rw [hf.tsum_sub hg.summable,hg.tsum_eq] at hbound
  exact hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tsum_gridEnvelope_le ha) hC))

end GoldbachDot.HinzMitsuiHeatQuadratureAssembly

end
