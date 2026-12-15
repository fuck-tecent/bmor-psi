import Conjectures.LogRank.SzProduct.Potential

/- Local perturbations, spectral variation and the pointwise density bound. -/

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Filter Topology Post
omit [DecidableEq I] in
lemma tiny (g : I → ℝ) : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1+t*g i := by
  refine eventually_all.mpr fun i => ?_
  have h : Continuous fun t : ℝ => 1+t*g i := by fun_prop
  exact h.continuousAt.eventually (eventually_gt_nhds (by simp))

omit [DecidableEq I] in
lemma variations (g : I → ℝ) (a b : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t*a + t^2*b + ∑ i, Real.log (1+t*g i)) :
    a + ∑ i, g i = 0 ∧ ∑ i, g i ^ 2 ≤ 2*b := by
  constructor
  · have hm : IsLocalMin (fun t : ℝ => t*(a+∑ i, g i) + t^2*b) 0 := by
      filter_upwards [h,tiny g] with t ht he
      have hl : (∑ i, Real.log (1+t*g i)) ≤ t * ∑ i, g i := by
        rw [Finset.mul_sum]
        exact sum_le_sum fun i _ => by linarith only [Real.log_le_sub_one_of_pos (he i)]
      linarith only [ht,hl]
    have hh := hm.hasDerivAt_eq_zero (((hasDerivAt_id' (0:ℝ)).mul_const (a+∑ i,g i)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b))
    simpa using hh
  · have ht : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (continuous_neg.continuousAt (x := (0:ℝ))).tendsto)
    have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    obtain ⟨t,hu,h₁,h₂,h₃,h₄⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) ((h₀.eventually h).and
        ((ht.eventually h).and ((h₀.eventually (tiny g)).and (ht.eventually (tiny g)))))).exists
    have he : (∑ i, Real.log (1+t*g i)) + (∑ i, Real.log (1+-t*g i)) ≤ -t^2 * ∑ i,g i ^ 2 := by
      rw [← sum_add_distrib,Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← Real.log_mul (h₃ i).ne' (h₄ i).ne']
      refine (Real.log_le_sub_one_of_pos (mul_pos (h₃ i) (h₄ i))).trans ?_
      exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ (pow_pos (show 0 < t from hu) 2)
    linarith only [he,h₁,h₂]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Filter Topology Post
variable {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ}

def flow (p f : X → ℝ) (t : ℝ) := fun i => p i * (1+t*f i)

lemma flow_law {t : ℝ} (hp : Law p) (hf : ∑ i, p i * f i = 0)
    (ht : ∀ i, 0 < 1+t*f i) : Law (flow p f t) ∧ withinSupport p (flow p f t) := by
  refine ⟨⟨fun i => mul_nonneg (hp.1 i) (ht i).le,?_⟩,
    fun i hi => pos_of_mul_pos_left hi (ht i).le⟩
  simp only [flow,mul_add,mul_one,mul_left_comm (p _) t,sum_add_distrib,
    ← Finset.mul_sum,hf,mul_zero,add_zero,hp.2]

lemma kl_flow {t : ℝ} (hp : Law p) (hb : Full b) (hf : ∑ i, p i * f i = 0)
    (ht : ∀ i, 0 < 1+t*f i) :
    KL (flow p f t) b ≤ KL p b + t * (∑ i, p i * f i * Real.log (p i/b i)) +
      t^2 * (∑ i,p i * (f i)^2) := by
  have h : KL (flow p f t) b ≤ KL p b + t * (∑ i, p i * f i * Real.log (p i/b i)) +
      t^2 * (∑ i,p i * (f i)^2) + t * (∑ i, p i * f i) := by
    simp only [KL,flow,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rcases (hp.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    rw [mul_div_right_comm,Real.log_mul (div_pos hi (hb.1 i)).ne' (ht i).ne']
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ht i))
      (mul_nonneg hi.le (ht i).le)
    linarith only [h]
  simpa only [hf,mul_zero,add_zero] using h

omit [Fintype I] in
lemma ridge_flow (ε t : ℝ) (p f : X → ℝ) (z : X → I → ℝ) :
    ridge ε (flow p f t) z = ridge ε p z + t • moment (fun i => p i * f i) z := by
  rw [ridge,ridge,add_assoc]
  congr 1
  simp only [moment,Finset.smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [smul_smul,← add_smul]
    unfold flow
    congr 1
    ring

omit [Fintype I] [DecidableEq I] in
lemma moment_herm (p : X → ℝ) (z : X → I → ℝ) : (moment p z).IsHermitian := by
  simp only [IsHermitian,conjTranspose_eq_transpose_of_trivial,moment,transpose_sum,
    transpose_smul,outer,transpose_vecMulVec]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Filter Topology Post
variable {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {R : Matrix I I ℝ}

def changeMat (U : Matrix I I ℝ) (p f : X → ℝ) (z : X → I → ℝ) :=
  U * moment (fun i => p i * f i) z * U

lemma Opt.diff (hn : 0 < n) (hv : 0 < V) (hb : Full b) (hp : Law p)
    (ho : Opt n V b z p) (hr : R.PosDef) (hrr : R*R = ridge (n^32)⁻¹ p z)
    (hf : ∑ i, p i * f i = 0) :
    let H := changeMat R⁻¹ p f z
    V * (∑ i, p i * f i * Real.log (p i/b i)) + trace H = 0 ∧
    trace (H*H) ≤ 2 * (V * ∑ i, p i * f i^2) := by
  intro H
  have he : H.IsHermitian := by
    unfold IsHermitian H changeMat
    rw [conjTranspose_mul,conjTranspose_mul,hr.inv.isHermitian.eq,
      (moment_herm _ _).eq,Matrix.mul_assoc]
  rw [diag_trace he,diag_square he]
  apply variations
  filter_upwards [tiny f,tiny he.eigenvalues] with t ht hl
  obtain ⟨ha,hc⟩ := flow_law hp hf ht
  have h := ho _ ha hc
  have hg := mul_le_mul_of_nonneg_left (kl_flow hp hb hf ht) hv.le
  have hd := transform hr hrr (moment (fun i => p i * f i) z) t
  change _ = _ * (1+t • H).det at hd
  rw [diag_det he] at hd
  unfold fee at h
  rw [ridge_flow,hd,Real.log_mul (ridge_pos (by positivity) hp z).det_pos.ne'
    (prod_ne_zero_iff.mpr fun i _ => (hl i).ne'),Real.log_prod fun i _ => (hl i).ne'] at h
  linarith only [h,hg]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Filter Topology Post
variable {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {U R : Matrix I I ℝ}

omit [DecidableEq I] in
lemma moment_conj (p : X → ℝ) (z : X → I → ℝ) (hu : Uᵀ = U) :
    U * moment p z * U = moment p (coords U z) := by
  have he (a : I → ℝ) : a ᵥ* U = U *ᵥ a := by rw [← vecMul_transpose,hu]
  simp only [moment,outer,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,he,coords]

omit [DecidableEq I] in
lemma tr_moment (p : X → ℝ) (z : X → I → ℝ) :
    trace (moment p z) = ∑ i, p i * (z i ⬝ᵥ z i) := by
  simp only [moment,outer,trace_sum,trace_smul,smul_eq_mul,trace_vecMulVec]

omit [Fintype I] [DecidableEq I] in
lemma pd_sym (hr : R.PosDef) : Rᵀ = R := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hr.isHermitian.eq

lemma leverage (hn : 0 < n) (hr : R.PosDef) (hrr : R*R = ridge (n^32)⁻¹ p z) :
    (∑ i, p i * (coords R⁻¹ z i ⬝ᵥ coords R⁻¹ z i)) ≤ Fintype.card I := by
  have hu := (Matrix.isUnit_iff_isUnit_det R).mp hr.isUnit
  have hh : R⁻¹ * ridge (n^32)⁻¹ p z * R⁻¹ = 1 := by
    rw [← hrr,← Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.one_mul,mul_nonsing_inv _ hu]
  rw [ridge,Matrix.mul_add,Matrix.add_mul,moment_conj _ _ (pd_sym hr.inv)] at hh
  have h := congrArg Matrix.trace hh
  rw [trace_add,tr_moment,trace_one] at h
  have h1 := (PosSemidef.one.smul (by positivity : 0 ≤ (n^32)⁻¹)).mul_mul_conjTranspose_same R⁻¹
  rw [hr.inv.isHermitian.eq] at h1
  linarith only [h,h1.trace_nonneg]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Filter Topology Post
variable {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {R : Matrix I I ℝ}

lemma tilt_one (hp : Law p) (i : X) (hi : 0 < p i) :
    ∃ f : X → ℝ, (∑ x, p x * f x = 0) ∧
      ∀ g : X → ℝ, ∑ x, p x * f x * g x = g i - ∑ x, p x * g x := by
  let f (x : X) := (if i=x then (p i)⁻¹ else 0) - 1
  have h (g : X → ℝ) : ∑ x, p x * f x * g x = g i - ∑ x, p x * g x := by
    simp [f,mul_sub,sub_mul,sum_sub_distrib,hi.ne']
  exact ⟨f,by simpa [hp.2] using h (fun _ => 1),h⟩

lemma Opt.likelihood (hn : 0 < n) (hv : 0 < V) (hb : Full b) (hp : Law p)
    (ho : Opt n V b z p) (i : X) (hi : 0 < p i) :
    V * Real.log (p i/b i) ≤ V * KL p b + Fintype.card I := by
  obtain ⟨R,hr,hrr⟩ := root (ridge_pos (by positivity : 0 < (n^32)⁻¹) hp z)
  obtain ⟨f,hf,hg⟩ := tilt_one hp i hi
  have h := (ho.diff hn hv hb hp hr hrr hf).1
  dsimp only [changeMat] at h
  rw [moment_conj _ _ (pd_sym hr.inv),tr_moment,hg (fun i => Real.log (p i/b i)),
    hg (fun i => coords R⁻¹ z i ⬝ᵥ coords R⁻¹ z i)] at h
  unfold KL
  linarith only [h,nn (coords R⁻¹ z i),leverage hn hr hrr]

end
end SZC.Reg
