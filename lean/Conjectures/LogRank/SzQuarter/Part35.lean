import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Conjectures.LogRank.SzQuarter.Part34

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentArity.Strip
noncomputable section
namespace LogRank.TangentArity
open Complex.HadamardThreeLines Real Finset Filter Set
open scoped Topology

structure Strip (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  bounded : ∃ B : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖f z‖ ≤ B

namespace Strip

variable {f g : ℂ → ℂ}

lemma const (c : ℂ) : Strip (fun _ => c) :=
  ⟨differentiable_const _,‖c‖,fun _ _ => le_rfl⟩

lemma add (hf : Strip f) (hg : Strip g) : Strip (fun z => f z + g z) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  exact ⟨hf.diff.add hg.diff, A+B,fun z hz =>
    (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩

lemma mul (hf : Strip f) (hg : Strip g) : Strip (fun z => f z * g z) := by
  obtain ⟨A,hA⟩ := hf.bounded
  obtain ⟨B,hB⟩ := hg.bounded
  exact ⟨hf.diff.mul hg.diff,A*B,fun z hz => (norm_mul _ _).le.trans
    (mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz)))⟩

lemma sum {I : Type} (v : I → ℂ → ℂ) (h : ∀ i, Strip (v i)) (s : Finset I) :
    Strip (fun z => ∑ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0:ℂ)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

lemma prod {I : Type} (v : I → ℂ → ℂ) (h : ∀ i, Strip (v i)) (s : Finset I) :
    Strip (fun z => ∏ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (1:ℂ)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a).mul ih

lemma exp_line (c : ℝ) : Strip (fun z => Complex.exp (z * c)) := by
  refine ⟨(differentiable_id.mul (differentiable_const _)).cexp,exp |c|,?_⟩
  intro z hz
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,exp_le_exp]
  change z.re ∈ Icc (0:ℝ) 1 at hz
  exact (mul_le_mul_of_nonneg_left (le_abs_self c) hz.1).trans
    (mul_le_of_le_one_left (abs_nonneg c) hz.2)

theorem derivative_bound (hf : Strip f) {d : ℂ} {R : ℝ} (hd : HasDerivAt f d 0)
    (hz : f 0 = 1)
    (h₀ : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (h₁ : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ exp R) :
    d.re ≤ R := by
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    obtain ⟨B,hB⟩ := hf.bounded
    exact ⟨B,fun _ ⟨z,hz,he⟩ => he ▸ hB z hz⟩
  have hL : HasDerivAt (fun x : ℝ => (f x).re) d.re 0 :=
    HasDerivAt.real_of_complex (by simpa only [Complex.ofReal_zero] using hd)
  have hR : HasDerivAt (fun x : ℝ => exp (R*x)) R 0 := by
    simpa only [id_eq,mul_zero,exp_zero,one_mul,mul_one] using
      ((hasDerivAt_id' (0:ℝ)).const_mul R).exp
  apply le_of_tendsto_of_tendsto hL.tendsto_slope_zero_right hR.tendsto_slope_zero_right
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hp, (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht ht'
  have ht₁ : (t:ℂ) ∈ verticalClosedStrip 0 1 := by
    exact ⟨ht.le,ht'.le⟩
  have hb := norm_le_interp_of_mem_verticalClosedStrip₀₁' f ht₁ hf.diff.diffContOnCl
    hB (a := 1) (b := exp R) h₀ h₁
  simp only [Complex.ofReal_re,one_rpow,one_mul,← exp_mul] at hb
  simp only [zero_add,Complex.ofReal_zero,hz,Complex.one_re,mul_zero,exp_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub ((Complex.re_le_norm _).trans hb) le_rfl)
    (by positivity)

end Strip
end LogRank.TangentArity
end

-- LogRank.TangentArity.Exponential
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix

variable {I : Type} [Fintype I]

def shifted (w θ : I → ℝ) (g : I → ℂ → ℂ) (z : ℂ) :=
  ∑ i, (w i:ℂ) * Complex.exp (z * θ i) * g i z

def unshifted (w : I → ℝ) (g : I → ℂ → ℂ) (z : ℂ) :=
  ∑ i, (w i:ℂ) * g i z

lemma shifted_regular (w θ : I → ℝ) (g : I → ℂ → ℂ) (hg : ∀ i, Strip (g i)) :
    Strip (shifted w θ g) :=
  Strip.sum _ (fun i => ((Strip.const (w i)).mul (Strip.exp_line (θ i))).mul (hg i)) univ

lemma shifted_zero (w θ : I → ℝ) (g : I → ℂ → ℂ) :
    shifted w θ g 0 = unshifted w g 0 := by
  simp only [shifted,zero_mul,Complex.exp_zero,mul_one,unshifted]

lemma shifted_derivative (w θ : I → ℝ) (g : I → ℂ → ℂ) (hg : ∀ i, Strip (g i))
    {d : ℂ} (h : HasDerivAt (unshifted w g) d 0) :
    HasDerivAt (shifted w θ g) (d + ∑ i, (w i:ℂ)*θ i*g i 0) 0 := by
  let f (i : I) (z : ℂ) := (w i:ℂ) * (Complex.exp (z * θ i) - 1) * g i z
  have hs (i : I) : HasDerivAt (f i) ((w i:ℂ)*θ i*g i 0) 0 := by
    have hh := (((((hasDerivAt_id' (0:ℂ)).mul_const (θ i:ℂ)).cexp).sub_const (1:ℂ)).const_mul
      (w i:ℂ)).mul ((hg i).diff 0).hasDerivAt
    simp only [zero_mul,Complex.exp_zero,sub_self,one_mul,mul_zero,add_zero] at hh
    exact hh
  have he : shifted w θ g = fun z => unshifted w g z + ∑ i, f i z := by
    funext z
    rw [shifted,unshifted,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    ring
  rw [he]
  exact h.add (HasDerivAt.fun_sum fun i _ => hs i)

lemma shifted_cauchy (r o θ : I → ℝ) (g : I → ℂ → ℂ)
    (hn : ∀ i, 0 ≤ r i) (hs : ∑ i, r i * (o i)^2 = 1)
    {z : ℂ} {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, 0 < r i → o i ≠ 0 → r i * exp (2*z.re*θ i) ≤ b i) :
    ‖shifted (fun i => r i*o i) θ g z‖^2 ≤ ∑ i, b i * ‖g i z‖^2 := by
  let u (i : I) := √(r i) * |o i|
  let v (i : I) := √(b i) * ‖g i z‖
  have hu : ∑ i, u i ^ 2 = 1 := by
    simp only [u,mul_pow,sq_abs,sq_sqrt (hn _),hs]
  have hv : ∑ i, v i ^ 2 = ∑ i, b i * ‖g i z‖^2 := by
    simp only [v,mul_pow,sq_sqrt (hb _)]
  have hm : ‖shifted (fun i => r i*o i) θ g z‖ ≤ ∑ i, u i * v i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (hn _)]
    unfold u v
    rcases (hn i).eq_or_lt with h|h
    · simp [← h]
    by_cases ho : o i = 0
    · simp [ho]
    have h₁ : √(r i) * exp (z.re * θ i) ≤ √(b i) := by
      apply le_sqrt_of_sq_le
      rw [mul_pow,sq_sqrt h.le,sq,← exp_add,show z.re*θ i+z.re*θ i=2*z.re*θ i by ring]
      exact hw _ h ho
    have h₂ := mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ √(r i) * |o i| * ‖g i z‖)
    linarith only [h₂,congrArg (fun y : ℝ => y * |o i| * exp (z.re*θ i)*‖g i z‖)
      (sq_sqrt h.le)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  rw [← hv,← one_mul (∑ i, v i ^ 2),← hu]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end LogRank.TangentArity
end

-- LogRank.TangentArity.Interpolate
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open PowersEntropy TangentStates
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R Z : State ι)

def ratioSlope (p : ι × ι) := (log (Z.eigen p.2) - log (R.eigen p.1))/2
def entryMass (p : ι × ι) := R.eigen p.1 * overlap R Z p.1 p.2

lemma weights_total :
    ∑ p : ι × ι, R.eigen p.1 * (overlap R Z p.1 p.2)^2 = 1 := by
  simp only [Fintype.sum_prod_type,← weight_eq,DPI.weight_sum]

lemma interpolation_zero (g : (ι × ι) → ℂ → ℂ)
    (h₀ : ∀ i, R.eigen i ≠ 0 → ∀ j, g (i,j) 0 = overlap R Z i j) :
    unshifted (entryMass R Z) g 0 = 1 := by
  have h : (∑ p : ι × ι, ((R.eigen p.1 * (overlap R Z p.1 p.2)^2:ℝ):ℂ)) = 1 :=
    by rw [← Complex.ofReal_sum,weights_total,Complex.ofReal_one]
  refine Eq.trans ?_ h
  unfold unshifted
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases h : R.eigen i = 0
  · simp [entryMass,h]
  simp only [h₀ i h,entryMass,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma entropy_slope (g : (ι × ι) → ℂ → ℂ)
    (h₀ : ∀ i, R.eigen i ≠ 0 → ∀ j, g (i,j) 0 = overlap R Z i j) :
    ∑ p, (entryMass R Z p : ℂ) * ratioSlope R Z p * g p 0 =
      ((-(R.rel Z)/2 : ℝ):ℂ) := by
  have he : ∑ i, ∑ j, DPI.weight R Z i j * ratioSlope R Z (i,j) = -(R.rel Z)/2 := by
    simp only [ratioSlope,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,
      DPI.weighted_log_left,DPI.weighted_log_right,State.rel_eq]
    ring
  rw [← he,Complex.ofReal_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight_eq]
  by_cases h : R.eigen i = 0
  · simp [entryMass,h]
  simp only [h₀ i h,entryMass,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma slope_weight (hac : R.AC Z) {z : ℂ} (hz : z.re = 1) (p : ι × ι)
    (hr : 0 < R.eigen p.1) (ho : overlap R Z p.1 p.2 ≠ 0) :
    R.eigen p.1 * exp (2*z.re*ratioSlope R Z p) ≤ Z.eigen p.2 := by
  have h₀ : DPI.weight R Z p.1 p.2 ≠ 0 := by
    rw [weight_eq]
    exact mul_ne_zero hr.ne' (pow_ne_zero _ ho)
  have hh := (DPI.weight_pos hac h₀).2
  rw [hz,mul_one,ratioSlope,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub,exp_log hh,exp_log hr,mul_div_cancel₀ _ hr.ne']

theorem interpolate (hac : R.AC Z) (g : (ι × ι) → ℂ → ℂ)
    (hg : ∀ i, Strip (g i))
    (h₀ : ∀ i, R.eigen i ≠ 0 → ∀ j, g (i,j) 0 = overlap R Z i j)
    {d : ℂ} (hd : HasDerivAt (unshifted (entryMass R Z) g) d 0)
    {c : ℝ}
    (hl : ∀ z : ℂ, z.re = 0 → ∑ p, R.eigen p.1 * ‖g p z‖^2 ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 → ∑ p, Z.eigen p.2 * ‖g p z‖^2 ≤ exp (2*c)) :
    2*d.re ≤ R.rel Z + 2*c := by
  let F := shifted (entryMass R Z) (ratioSlope R Z) g
  have hf : Strip F := shifted_regular _ _ _ hg
  have hz : F 0 = 1 := (shifted_zero _ _ _).trans (interpolation_zero R Z g h₀)
  have hs := shifted_derivative _ (ratioSlope R Z) _ hg hd
  rw [entropy_slope R Z g h₀] at hs
  suffices (d+((-(R.rel Z)/2 : ℝ):ℂ)).re ≤ c by
    rw [Complex.add_re,Complex.ofReal_re] at this
    linarith only [this]
  refine hf.derivative_bound hs hz ?_ ?_
  · intro z h
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    refine le_trans ?_ (hl z h)
    exact shifted_cauchy (I := ι × ι) (z := z) (fun p => R.eigen p.1) (fun p => overlap R Z p.1 p.2)
      (ratioSlope R Z) g (fun p => R.eigen_nonneg p.1) (weights_total R Z)
      (b := fun p => R.eigen p.1) (fun p => R.eigen_nonneg p.1) (fun p _ _ => by simp [h])
  · intro z h
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp c),← exp_add,← two_mul]
    refine le_trans ?_ (hr z h)
    exact shifted_cauchy (I := ι × ι) (z := z) (fun p => R.eigen p.1) (fun p => overlap R Z p.1 p.2)
      (ratioSlope R Z) g (fun p => R.eigen_nonneg p.1) (weights_total R Z)
      (b := fun p => Z.eigen p.2) (fun p => Z.eigen_nonneg p.2) (slope_weight R Z hac h)

end LogRank.TangentArity
end

-- LogRank.TangentArity.SpectralMean
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix ComplexConjugate

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I]
  {μ : Law X}

def meanC (μ : Law X) (f : X → ℂ) : ℂ := ∑ x, (μ x:ℂ) * f x

lemma meanC_lift (μ : Law X) (f : X → ℝ) :
    meanC μ (fun x => (f x:ℂ)) = (μ.E f:ℂ) := by
  simp only [meanC,Law.E,Complex.ofReal_sum,Complex.ofReal_mul]

omit [DecidableEq I] in
lemma meanC_sum (μ : Law X) (v : X → I → ℂ) :
    meanC μ (fun x => ∑ i, v x i) = ∑ i, meanC μ (fun x => v x i) := by
  simp only [meanC,mul_sum]
  exact sum_comm

lemma meanC_congr {f g : X → ℂ} (h : ∀ x, 0 < μ x → f x = g x) :
    meanC μ f = meanC μ g := by
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with h₀|h₀
  · simp [← h₀]
  rw [h x h₀]

omit [DecidableEq I] in
lemma meanC_quad (μ : Law X) (v : X → I → ℝ) (B : Matrix I I ℂ) :
    meanC μ (fun x => lift (v x) ⬝ᵥ (B *ᵥ lift (v x))) =
      ∑ i, ∑ j, B i j * (μ.E (fun x => v x i * v x j) : ℂ) := by
  simp only [dotProduct,mulVec,lift,Finset.mul_sum]
  rw [meanC_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [meanC_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [meanC,Law.E,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma spectral_entry (R : State I) (i j : I) :
    R.spectrum.E (fun k => R.U i k * R.U j k) = R.A i j := by
  conv_rhs => rw [← R.spectral, Matrix.mul_apply]
  simp only [Law.E,State.spectrum, Matrix.mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma spectral_quad (a : Signal μ I) (B : Matrix I I ℂ) :
    let R := a.ensemble.state
    meanC R.spectrum (fun i => lift (R.U.col i) ⬝ᵥ (B *ᵥ lift (R.U.col i))) =
      meanC μ (fun x => lift (a.v x) ⬝ᵥ (B *ᵥ lift (a.v x))) := by
  intro R
  rw [meanC_quad,meanC_quad]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (B i j * ·)
    (congrArg Complex.ofReal ((spectral_entry R i j).trans (TangentStates.signal_entry a i j)))

omit [DecidableEq I] in
lemma complex_gram (B : Matrix J I ℂ) (v : I → ℝ) :
    lift v ⬝ᵥ ((Bᴴ * B) *ᵥ lift v) = ((cnorm (B *ᵥ lift v))^2 : ℝ) := by
  have he : star (lift v) = lift v := by ext i; simp [lift]
  rw [← cnorm_star_mul, star_mulVec,he,← dotProduct_mulVec,mulVec_mulVec]

lemma spectral_norm (a : Signal μ I) (B : Matrix J I ℂ) :
    let R := a.ensemble.state
    R.spectrum.E (fun i => cnorm (B *ᵥ lift (R.U.col i)) ^ 2) =
      μ.E (fun x => cnorm (B *ᵥ lift (a.v x)) ^ 2) := by
  have h := spectral_quad a (Bᴴ * B)
  dsimp only at h
  simp_rw [complex_gram,meanC_lift] at h
  exact Complex.ofReal_injective h

lemma spectral_fixed (a : Signal μ I) (B : Matrix I I ℂ)
    (h : ∀ x, 0 < μ x → B *ᵥ lift (a.v x) = lift (a.v x)) (i : I)
    (hi : a.ensemble.state.eigen i ≠ 0) :
    B *ᵥ lift (a.ensemble.state.U.col i) = lift (a.ensemble.state.U.col i) := by
  let R := a.ensemble.state
  have he := spectral_norm a (B-1)
  have hz : μ.E (fun x => cnorm ((B-1) *ᵥ lift (a.v x))^2) = 0 := by
    rw [← μ.E_const 0]
    exact μ.E_congr fun x hx => by rw [sub_mulVec,one_mulVec,h x hx,sub_self,cnorm_zero]; norm_num
  have hs := he.trans hz
  rw [Law.E,sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (R.spectrum.nn i) (sq_nonneg _))] at hs
  have h₁ := (mul_eq_zero.mp (hs i (mem_univ _))).resolve_left hi
  rw [sub_mulVec,one_mulVec] at h₁
  exact sub_eq_zero.mp (cnorm_eq_zero.mp (sq_eq_zero_iff.mp h₁))

end LogRank.TangentArity
end

-- LogRank.TangentArity.MatrixEntry
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix SongZhang SongZhang.Gram
open TangentStates
open scoped Classical Matrix

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  (R Z : State I)

lemma frame_norm (v : I → ℂ) : cnorm (opC R.Uᵀ v) = cnorm v := by
  have h₀ : Small R.U := fun x => by rw [← quad_gram,R.U_left,quad_one]
  have h₁ : Small R.Uᵀ := fun x => by rw [← quad_gram,transpose_transpose,R.U_right,quad_one]
  refine le_antisymm (small_c h₁ v) ?_
  have hu := small_c h₀ (opC R.Uᵀ v)
  rwa [← opC_mul,R.U_right,opC_one] at hu

def entry (B : Matrix I I ℂ) (p : I × I) :=
  lift (R.U.col p.1) ⬝ᵥ (B *ᵥ lift (Z.U.col p.2))

lemma entry_left (B : Matrix I I ℂ) (i j : I) :
    entry R Z B (i,j) = opC Z.Uᵀ (Bᵀ *ᵥ lift (R.U.col i)) j := by
  rw [entry,← dotProduct_transpose_mulVec]
  rfl

lemma entry_right (B : Matrix I I ℂ) (i j : I) :
    entry R Z B (i,j) = opC R.Uᵀ (B *ᵥ lift (Z.U.col j)) i := rfl

lemma entry_plain (i j : I) :
    opC Z.Uᵀ (lift (R.U.col i)) j = (overlap R Z i j : ℂ) := by
  change lift (Z.U.col j) ⬝ᵥ lift (R.U.col i) = _
  rw [dotProduct_comm,dot_lift]
  rfl

lemma entry_orth (B : Matrix I I ℂ) (i : I) :
    ∑ j, (overlap R Z i j:ℂ) * entry R Z B (i,j) =
      lift (R.U.col i) ⬝ᵥ B *ᵥ lift (R.U.col i) := by
  simp_rw [← entry_plain,entry_left]
  rw [← dotProduct,opC_dot,transpose_transpose,← opC_mul,Z.U_right,opC_one,
    dotProduct_transpose_mulVec]

lemma entry_average (a : Signal μ I) (Z : State I) (B : ℂ → Matrix I I ℂ) :
    let R := a.ensemble.state
    unshifted (entryMass R Z) (fun p z => entry R Z (B z) p) =
      fun z => meanC μ (fun x => lift (a.v x) ⬝ᵥ (B z *ᵥ lift (a.v x))) := by
  intro R
  funext z
  rw [unshifted,← spectral_quad a (B z),Fintype.sum_prod_type]
  change _ = ∑ i, (R.eigen i : ℂ)*(lift (R.U.col i) ⬝ᵥ (B z *ᵥ lift (R.U.col i)))
  simp only [entryMass,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum,entry_orth]

lemma entry_left_sum (a : Signal μ I) (Z : State I) (B : Matrix I I ℂ) :
    let R := a.ensemble.state
    ∑ p, R.eigen p.1 * ‖entry R Z B p‖^2 =
      μ.E (fun x => cnorm (Bᵀ *ᵥ lift (a.v x))^2) := by
  intro R
  refine Eq.trans ?_ (spectral_norm a Bᵀ)
  rw [Fintype.sum_prod_type]
  simp only [entry_left,← Finset.mul_sum,← cnorm_sq,frame_norm]
  rfl

lemma entry_right_sum (R : State I) (b : Signal μ I) (B : Matrix I I ℂ) :
    let Z := b.ensemble.state
    ∑ p, Z.eigen p.2 * ‖entry R Z B p‖^2 =
      μ.E (fun x => cnorm (B *ᵥ lift (b.v x))^2) := by
  intro Z
  refine Eq.trans ?_ (spectral_norm b B)
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [entry_right,← Finset.mul_sum,← cnorm_sq,frame_norm]
  rfl

lemma entry_zero (a : Signal μ I) (Z : State I) (B : Matrix I I ℂ)
    (h : ∀ x, 0 < μ x → Bᵀ *ᵥ lift (a.v x) = lift (a.v x))
    (i : I) (hi : a.ensemble.state.eigen i ≠ 0) (j : I) :
    entry a.ensemble.state Z B (i,j) = overlap a.ensemble.state Z i j := by
  rw [entry_left,spectral_fixed a Bᵀ h i hi,entry_plain]

end LogRank.TangentArity
end

-- LogRank.TangentArity.MatrixStrip
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

variable {X Y I J K : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {μ : Law X} {ν : Law Y}

def OnStrip (B : ℂ → Matrix I J ℂ) := ∀ i j, Strip (fun z => B z i j)

namespace OnStrip

omit [Fintype I] [Fintype J] in
lemma const (A : Matrix I J ℂ) : OnStrip (fun _ => A) := fun _ _ => Strip.const _

omit [Fintype I] in
lemma mul {A : ℂ → Matrix I J ℂ} {B : ℂ → Matrix J K ℂ} (ha : OnStrip A) (hb : OnStrip B) :
    OnStrip (fun z => A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Strip.sum _ (fun k => (ha i k).mul (hb k j)) _

omit [Fintype I] in
lemma action {B : ℂ → Matrix I J ℂ} (hb : OnStrip B) (v : J → ℂ) (i : I) :
    Strip (fun z => (B z *ᵥ v) i) :=
  Strip.sum _ (fun j => (hb i j).mul (Strip.const (v j))) univ

lemma test {B : ℂ → Matrix I J ℂ} (hb : OnStrip B) (u : I → ℂ) (v : J → ℂ) :
    Strip (fun z => u ⬝ᵥ (B z *ᵥ v)) :=
  Strip.sum _ (fun i => (Strip.const (u i)).mul (hb.action v i)) univ

end OnStrip

variable [DecidableEq I]

theorem matrix_strip (a : Signal μ I) (b : Signal ν I)
    (hac : a.ensemble.state.AC b.ensemble.state)
    {B : ℂ → Matrix I I ℂ} (hB : OnStrip B)
    (h₀ : ∀ x, 0 < μ x → (B 0)ᵀ *ᵥ lift (a.v x) = lift (a.v x))
    {d : ℂ}
    (hd : HasDerivAt (fun z => meanC μ (fun x => lift (a.v x) ⬝ᵥ B z *ᵥ lift (a.v x))) d 0)
    {c : ℝ}
    (hl : ∀ z : ℂ, z.re = 0 → ∀ x, 0 < μ x → cnorm ((B z)ᵀ *ᵥ lift (a.v x)) ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 →
      ν.E (fun y => cnorm (B z *ᵥ lift (b.v y))^2) ≤ exp (2*c)) :
    2*d.re ≤ a.ensemble.state.rel b.ensemble.state + 2*c := by
  let R := a.ensemble.state
  let Z := b.ensemble.state
  let g (p : I × I) (z : ℂ) := entry R Z (B z) p
  refine interpolate R Z hac g (fun p => hB.test _ _) (entry_zero a Z _ h₀)
    (d := d) ?_ ?_ ?_
  · rw [entry_average a Z B]
    exact hd
  · intro z hz
    refine (entry_left_sum a Z (B z)).trans_le ?_
    exact μ.E_le_of_forall_le fun x hx =>
      (pow_le_pow_left₀ (cnorm_nn _) (hl z hz x hx) 2).trans_eq (one_pow _)
  · exact fun z hz => (entry_right_sum R b (B z)).trans_le (hr z hz)

lemma derivative_meanC (μ : Law X) (g : X → ℂ → ℂ) (d : X → ℂ)
    (h : ∀ x, 0 < μ x → HasDerivAt (g x) (d x) 0) :
    HasDerivAt (fun z => meanC μ (fun x => g x z)) (meanC μ d) 0 := by
  refine HasDerivAt.fun_sum (A := fun x z => (μ x : ℂ)*g x z) (fun x _ => ?_)
  rcases (μ.nn x).eq_or_lt with hx|hx
  · simp only [← hx,Complex.ofReal_zero,zero_mul]
    exact hasDerivAt_const _ _
  · exact (h x hx).const_mul _

end LogRank.TangentArity
end

-- LogRank.TangentArity.Phases
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix ComplexConjugate

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]

def spectralSum (F : Measurement A I) (r : A → ℂ) : Matrix I I ℂ :=
  ∑ j, r j • (F.F j).map Complex.ofReal

def rotation (F : Measurement A I) (c : A → ℝ) (z : ℂ) :=
  spectralSum F (fun j => Complex.exp (z * c j))

variable (F : Measurement A I) (r s : A → ℂ) (c : A → ℝ)

lemma spectralSum_one : spectralSum F (fun _ => 1) = 1 := by
  unfold spectralSum
  simp only [one_smul]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.map_apply,← Complex.ofReal_sum,← Matrix.sum_apply,F.total]
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

omit [DecidableEq I] in
lemma map_complex_mul {J K : Type} (A : Matrix J I ℝ) (B : Matrix I K ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

lemma spectralSum_mul :
    spectralSum F r * spectralSum F s = spectralSum F (fun a => r a * s a) := by
  rw [spectralSum,spectralSum,spectralSum,Matrix.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,sum_eq_single j]
  · rw [Matrix.smul_mul,Matrix.mul_smul,
      map_complex_mul,F.idem]
    exact smul_smul _ _ _
  · intro k _ hk
    rw [Matrix.smul_mul,Matrix.mul_smul,
      map_complex_mul,F.orth _ _ (Ne.symm hk)]
    simp
  · simp

lemma spectralSum_transpose : (spectralSum F r)ᵀ = spectralSum F r := by
  rw [spectralSum,Matrix.transpose_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul]
  change _ • (F.F j)ᵀ.map Complex.ofReal = _
  rw [F.symm]

lemma spectralSum_conj : (spectralSum F r)ᴴ = spectralSum F (star r) := by
  rw [spectralSum,spectralSum,Matrix.conjTranspose_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul,Pi.star_apply]
  congr 1
  ext i k
  have h : F.F j k i = F.F j i k := congrArg (fun M => M i k) (F.symm j)
  simp [h]

lemma spectralSum_gram (h : ∀ j, ‖r j‖ = 1) :
    (spectralSum F r)ᴴ * spectralSum F r = 1 := by
  rw [spectralSum_conj,spectralSum_mul,← spectralSum_one F]
  congr 1
  funext j
  rw [Pi.star_apply,mul_comm,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h]
  norm_num

lemma spectralSum_norm (h : ∀ j, ‖r j‖ = 1) (v : I → ℂ) :
    cnorm (spectralSum F r *ᵥ v) = cnorm v := by
  apply (sq_eq_sq₀ (cnorm_nn _) (cnorm_nn _)).mp
  apply Complex.ofReal_injective
  rw [← cnorm_star_mul,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    spectralSum_gram F r h,one_mulVec,cnorm_star_mul]

lemma rotation_strip : OnStrip (rotation F c) := by
  intro i j
  simp only [rotation,spectralSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Strip.sum _ (fun a => (Strip.exp_line (c a)).mul (Strip.const _)) univ

lemma rotation_zero : rotation F c 0 = 1 := by
  simp only [rotation,zero_mul,Complex.exp_zero,spectralSum_one]

lemma rotation_left {z : ℂ} (h : z.re = 0) (v : I → ℂ) :
    cnorm ((rotation F c z)ᵀ *ᵥ v) = cnorm v := by
  rw [rotation,spectralSum_transpose]
  exact spectralSum_norm _ _ (fun i => by simp [Complex.norm_exp,h]) _

end LogRank.TangentArity
end

-- LogRank.TangentArity.Insertion
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]

def alteration (F : Measurement A I) (c : A → ℝ) (u : I → ℝ) : ℝ :=
  ∑ j, c j * quad (F.F j) u

def insertMap (T : Mat I) (F : Measurement A I) (G : Measurement B I)
    (c : A → ℝ) (d : B → ℝ) (z : ℂ) :=
  T.map Complex.ofReal * rotation F c z * rotation G d z

variable (T : Mat I) (F : Measurement A I) (G : Measurement B I) (c : A → ℝ) (d : B → ℝ)

lemma insert_strip : OnStrip (insertMap T F G c d) :=
  ((OnStrip.const _).mul (rotation_strip F c)).mul (rotation_strip G d)

lemma insert_zero (u : I → ℝ) (h : Tᵀ *ᵥ u = u) :
    (insertMap T F G c d 0)ᵀ *ᵥ lift u = lift u := by
  rw [insertMap,rotation_zero,rotation_zero,Matrix.mul_one,Matrix.mul_one]
  change opC Tᵀ (lift u) = _
  rw [opC_lift,h]

lemma insert_left (u : I → ℝ) (hu : u ⬝ᵥ u = 1) (h : Tᵀ *ᵥ u = u) {z : ℂ}
    (hz : z.re = 0) :
    cnorm ((insertMap T F G c d z)ᵀ *ᵥ lift u) ≤ 1 := by
  rw [insertMap,transpose_mul,transpose_mul,← mulVec_mulVec,← mulVec_mulVec,
    rotation_left G d hz,rotation_left F c hz]
  change cnorm (opC Tᵀ (lift u)) ≤ 1
  rw [opC_lift,h,cnorm_lift]
  apply le_of_sq_le_sq _ zero_le_one
  rw [CubeJets.vnorm_sq,hu,one_pow]

lemma rotation_deriv (u : I → ℂ) (i : I) :
    HasDerivAt (fun z => (rotation F c z *ᵥ u) i)
      ((spectralSum F (fun j => (c j:ℂ)) *ᵥ u) i) 0 := by
  simp only [rotation,spectralSum,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hh := (((hasDerivAt_id' (0:ℂ)).mul_const (c j:ℂ)).cexp).mul_const
    (((F.F j).map Complex.ofReal *ᵥ u) i)
  simpa only [zero_mul,Complex.exp_zero,one_mul] using hh

lemma rotation_quad (u : I → ℝ) :
    lift u ⬝ᵥ (spectralSum F (fun j => (c j:ℂ)) *ᵥ lift u) =
      (alteration F c u:ℂ) := by
  simp only [spectralSum,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,mul_lift,dot_lift,alteration,quad,Complex.ofReal_sum,Complex.ofReal_mul]

omit [DecidableEq I] in
lemma derivative_dot {v w : ℂ → I → ℂ} {v' w' : I → ℂ}
    (hv : ∀ i, HasDerivAt (fun z => v z i) (v' i) 0)
    (hw : ∀ i, HasDerivAt (fun z => w z i) (w' i) 0) :
    HasDerivAt (fun z => v z ⬝ᵥ w z) (v' ⬝ᵥ w 0 + v 0 ⬝ᵥ w') 0 := by
  simp only [dotProduct,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hv i).mul (hw i)

lemma insert_pair (u : I → ℝ) (h : Tᵀ *ᵥ u = u) (z : ℂ) :
    lift u ⬝ᵥ insertMap T F G c d z *ᵥ lift u =
      (rotation F c z *ᵥ lift u) ⬝ᵥ (rotation G d z *ᵥ lift u) := by
  rw [insertMap,← mulVec_mulVec,← mulVec_mulVec]
  change lift u ⬝ᵥ opC T _ = _
  rw [dotProduct_comm,opC_dot,opC_lift,h,dotProduct_comm,← dotProduct_transpose_mulVec]
  unfold rotation
  rw [spectralSum_transpose,dotProduct_comm]

theorem insert_deriv (u : I → ℝ) (h : Tᵀ *ᵥ u = u) :
    HasDerivAt (fun z => lift u ⬝ᵥ insertMap T F G c d z *ᵥ lift u)
      ((alteration F c u + alteration G d u:ℝ):ℂ) 0 := by
  simp_rw [insert_pair T F G c d u h]
  have hh := derivative_dot (v := fun z => rotation F c z *ᵥ lift u)
    (w := fun z => rotation G d z *ᵥ lift u)
    (rotation_deriv F c (lift u)) (rotation_deriv G d (lift u))
  rw [rotation_zero,rotation_zero,one_mulVec,dotProduct_comm _ (lift u),
    rotation_quad,rotation_quad] at hh
  rw [Complex.ofReal_add]
  exact hh

lemma mean_alteration {X : Type} [Fintype X] {μ : Law X} (a : Signal μ I) :
    μ.E (fun x => alteration F c (a.v x)) = (F.law a.ensemble.state).E c := by
  simp only [alteration,Law.E_sum,Law.E_mul_left]
  change ∑ j, c j * a.ensemble.μ.E (a.ensemble.test (F.F j)) = _
  simp_rw [a.ensemble.mean_test,mul_comm (c _)]
  rfl

end LogRank.TangentArity
end

-- LogRank.TangentArity.Mark
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I V : Type} [Fintype X] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {μ : Law X} {u : Signal μ I} {H : Mat I} {c : ℝ}

def gate (J : High H 1) : Measurement Bool I where
  F i := if i then J.Q else 1-J.Q
  symm i := by cases i <;> simp [J.symm]
  idem i := by
    cases i
    · simp [Matrix.sub_mul,Matrix.mul_sub,J.square]
    exact J.square
  orth i j hij := by
    cases i <;> cases j <;> simp_all only [Bool.false_eq_true,ne_eq,not_true_eq_false,
      ite_false,ite_true,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,J.square,
      sub_self]
  total := by simp

def extend (V : Type) [Fintype V] [DecidableEq V] (G : Measurement Bool I) :
    Measurement Bool (I × V) where
  F i := G.F i ⊗ₖ (1:Mat V)
  symm i := by rw [kron_trans,transpose_one,G.symm]
  idem i := by rw [← mul_kronecker_mul,G.idem,Matrix.one_mul]
  orth i j hij := by rw [← mul_kronecker_mul,G.orth _ _ hij,zero_kronecker]
  total := by rw [Fintype.sum_bool,← add_kronecker,← Fintype.sum_bool,G.total,one_kronecker_one]

def penalty (c : ℝ) (i : Bool) : ℝ := if i then -c else 0

omit [DecidableEq I] in
lemma mark_quad (F : Mat I) (v : I → ℝ) (w : V → ℝ) (hw : w ⬝ᵥ w = 1) :
    quad (F ⊗ₖ (1:Mat V)) (prodVec v w) = quad F v := by
  rw [quad,kron_prodVec,one_mulVec,quad]
  simp only [prodVec,dotProduct,Fintype.sum_prod_type,mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ j, v i * (w j * ((F *ᵥ v) i * w j)) = v i * ((F *ᵥ v) i * (w ⬝ᵥ w)) := by
    rw [dotProduct,mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he,hw,mul_one]

lemma mean_penalty (u : Signal μ I) (a : Signal μ V) (J : High H 1) (c : ℝ) :
    ((extend V (gate J)).law (u.prod a).ensemble.state).E (penalty c) =
      -c * μ.E (fun x => quad J.Q (u.v x)) := by
  rw [← mean_alteration,← Law.E_mul_left]
  refine μ.E_congr fun x hx => ?_
  rw [alteration,Fintype.sum_bool]
  change -c * quad (J.Q ⊗ₖ (1:Mat V)) (prodVec _ _) + 0*_ = _
  rw [zero_mul,add_zero,mark_quad _ _ _ (a.unit x hx)]

lemma mark_cost (hu : u.ensemble.Isotropic 2) (a : Signal μ V)
    (J : High H 1) (hc : 0 ≤ c)
    (hh : 2*c*H.trace ≤ (Fintype.card I:ℝ)) :
    -1 ≤ ((extend V (gate J)).law (u.prod a).ensemble.state).E (penalty c) := by
  rw [mean_penalty,neg_mul,neg_le_neg_iff]
  have hj : J.Q.PosSemidef := by simpa only [J.symm,J.square] using gram_psd J.Q
  refine (mul_le_mul_of_nonneg_left (hu J.Q hj) hc).trans ?_
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr
    (PowersEntropy.State.rank_pos u.ensemble.state |>.trans_le (rank_le_card_height _))
  rw [← mul_div_assoc,div_le_iff₀ hd,one_mul,← mul_assoc,mul_comm c]
  have ht := J.lower.trace_le
  rw [one_smul] at ht
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*c)).trans hh

lemma gate_op (J : High H 1) (i : Bool) : Op ((gate J).F i) 1 := by
  cases i
  · exact J.comp_op
  exact J.op

lemma gate_dom (J : High H 1) :
    Dom (((gate J).F false)ᵀ * H * (gate J).F false) (1:Mat I) := by
  rw [(gate J).symm]
  simpa only [one_smul,gate,Bool.false_eq_true,ite_false] using J.upper

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Simultaneous
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {T X I V : Type} [Fintype T] [Fintype X] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V] {μ : Law X} {u : Signal μ I}
  {H : T → Mat I} {L : T → ℝ} {c : ℝ}

theorem simultaneous (hu : u.ensemble.Isotropic 2) (a : Signal μ V)
    (hc : 0 ≤ c) (hh : ∀ t, (H t).PosSemidef) (hl : ∀ t, 0 < L t)
    (hs : 2*c*(∑ t, (L t)⁻¹ * (H t).trace) ≤ (Fintype.card I:ℝ)) :
    ∃ G : Measurement Bool I, (∀ i, Op (G.F i) 1) ∧
      -1 ≤ ((extend V G).law (u.prod a).ensemble.state).E (penalty c) ∧
      ∀ t, Dom ((G.F false)ᵀ * H t * G.F false) (L t • (1:Mat I)) := by
  let F := ∑ t, (L t)⁻¹ • H t
  have hp : F.PosSemidef := posSemidef_sum _ fun t _ =>
    (hh t).smul (inv_nonneg.mpr (hl t).le)
  let J := High.make hp zero_le_one
  refine ⟨gate J,gate_op J,mark_cost hu a J hc ?_,fun t => ?_⟩
  · simpa only [F,trace_sum,trace_smul,smul_eq_mul] using hs
  · have hd : Dom ((L t)⁻¹ • H t) F := by
      intro v
      dsimp only [F]
      rw [quad_sum]
      exact single_le_sum (f:=fun t => quad ((L t)⁻¹ • H t) v)
        (fun t _ => quad_nonneg ((hh t).smul (inv_nonneg.mpr (hl t).le)) v) (mem_univ t)
    have he := ((hd.compress ((gate J).F false)).trans (gate_dom J)).scale (hl t).le
    rwa [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ (hl t).ne',one_smul] at he

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Approximation
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {W I V X Y : Type} [Fintype W] [Fintype I] [Fintype V] [Fintype X] [Fintype Y]
  [DecidableEq W] [DecidableEq I] {μ : Law X} {a : Signal μ V}
  {T T' : Matrix ((I × W) × Y) V ℝ} {M : Mat I} {v : V → ℝ}
  {R L P δ : ℝ} {y : Y → ℝ} {F : Matrix (W × Y) I ℝ}

def Approximable (F : Matrix (W × Y) I ℝ) (R δ : ℝ) : Prop :=
  ∀ y, vnorm y ≤ 1 →
    ∃ G : Matrix W I ℝ, Op G R ∧ hs2 (contractY W y * F - G) ≤ 12*Fintype.card I*δ^2

def LinearBound (F : Matrix (W × Y) I ℝ) : Prop :=
  ∀ y, vnorm y ≤ 1 → hs2 (contractY W y * F) ≤ 9*Fintype.card I

omit [DecidableEq I] in
lemma linear_bound (h : Op (block T v) 3) (hm : Op M 1) :
    LinearBound (response (restore (Fintype.card I) T) v * M) := by
  intro y hy
  rw [← Matrix.mul_assoc]
  refine (hm.hs_right _).trans ?_
  rw [one_pow,one_mul,contract_norm _ _ (by positivity),mul_comm (9:ℝ)]
  rw [vnorm_sq]
  refine mul_le_mul_of_nonneg_left ((h.quad y).trans ?_) (by positivity)
  linarith only [(vnorm_iff zero_le_one).mp hy]

omit [DecidableEq I] in
lemma discard_error (h : Op (block T v - block T' v) (2*δ)) (hm : Op M 1)
    (hy : vnorm y ≤ 1) :
    let d := (Fintype.card I:ℝ)
    hs2 (contractY W y * (response (restore d T) v * M - response (restore d T') v * M)) ≤
      4*d*δ^2 := by
  dsimp only
  rw [← Matrix.sub_mul,← Matrix.mul_assoc]
  refine (hm.hs_right _).trans ?_
  rw [one_pow,one_mul,Matrix.mul_sub]
  have he := h.quad y
  rw [sub_mulVec,← vnorm_sq] at he
  have hv := (vnorm_iff zero_le_one).mp hy
  have hn : vnorm (block T v *ᵥ y - block T' v *ᵥ y)^2 ≤ 4*δ^2 :=
    he.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (2*δ))])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (Fintype.card I:ℝ))).trans_eq (by ring))
  simp only [hs2,vnorm_sq,dot_sq,Fintype.sum_prod_type,Matrix.sub_apply,Pi.sub_apply,
    contract_entry,← mul_sub,mul_pow,sq_sqrt (Nat.cast_nonneg _),Finset.mul_sum]
  exact le_of_eq sum_comm

theorem approximate (h : Op (block T v - block T' v) (2*δ))
    (hg : let B := restore (Fintype.card I) T'
          hs2 (gram B v - baseline a B) ≤ Fintype.card I*δ^4)
    (hm : Op M 1)
    (hh : Dom (Mᵀ * baseline a (restore (Fintype.card I) T') * M) (L • (1:Mat I)))
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hlr : 2*L ≤ R^2) :
    Approximable (response (restore (Fintype.card I) T) v * M) R δ := by
  let B := response (restore (Fintype.card I) T') v * M
  obtain ⟨G,hG,hg'⟩ := corrected hg hm hh hl hr hlr
  intro y hy
  let F := response (restore (Fintype.card I) T) v * M
  let C := contractY W y
  have hc := contract_op W hy
  refine ⟨C*G,hc.on_left hG,?_⟩
  have hi : hs2 (C * (B-G)) ≤ 2*Fintype.card I*δ^2 := by
    simpa only [one_pow,one_mul] using (hc.hs_left (B-G)).trans
      (mul_le_mul_of_nonneg_left hg' (sq_nonneg 1))
  have hj : hs2 (C * (F-B)) ≤ 4*Fintype.card I*δ^2 := discard_error h hm hy
  change hs2 (C*F-C*G) ≤ _
  rw [← Matrix.mul_sub,show F-G = F-B+(B-G) by abel,Matrix.mul_add]
  have hadd (P Q : Matrix W I ℝ) : hs2 (P+Q) ≤ 2*(hs2 P + hs2 Q) := by
    simp only [hs2,Matrix.add_apply,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      by nlinarith only [sq_nonneg (P i j - Q i j)]
  refine le_trans (hadd _ _) ?_
  linarith only [hi,hj]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Geometric
noncomputable section
namespace LogRank.TangentArity
open Real

def jump (A : ℕ) : ℕ := 1000*(A+1)
def slope (k : ℕ) : ℝ := (3/2:ℝ)^k

lemma slope_one (k : ℕ) : 1 ≤ slope k := one_le_pow₀ (by norm_num)

lemma jump_pos (A : ℕ) : 1 ≤ jump A := by unfold jump; omega

variable {a : ℕ → ℝ} {A i k : ℕ}

lemma advance_many
    (h : ∀ j : ℕ, A ≤ j → j < jump A →
      a ((j+1)*i) ≥ a (j*i) + 2*a i - slope k*i/1000)
    (hi : slope k*i/32 ≤ a i) (t : ℕ) (ht : A+t ≤ jump A) :
    a (A*i) + t*(slope k*i/17) ≤ a ((A+t)*i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : 0 ≤ slope k * i := mul_nonneg (zero_le_one.trans (slope_one _)) (by positivity)
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [hs,hi,ih (by omega),h (A+t) (by omega) (by omega)]

theorem geometric {N : ℕ}
    (h₁ : 1/32 ≤ a 1)
    (h₀ : ∀ i : ℕ, i ≤ jump A ^ N → -(i:ℝ) ≤ a i)
    (h : ∀ k : ℕ, k < N → ∀ j : ℕ, A ≤ j → j < jump A →
      let i := jump A ^ k
      a ((j+1)*i) ≥ a (j*i) + 2*a i - slope k*i/1000) :
    slope N*(jump A ^ N : ℕ)/32 ≤ a (jump A ^ N) := by
  induction N with
  | zero => simpa [slope] using h₁
  | succ n ih =>
    let i := jump A ^ n
    have hi : 1 ≤ i := Nat.one_le_pow _ _ (jump_pos _)
    have hj : i ≤ jump A ^ (n+1) := Nat.pow_le_pow_right (jump_pos A) (by omega)
    have hk : A + (jump A - A) = jump A := by unfold jump; omega
    have hh := ih (fun i h' => h₀ i (h'.trans hj)) (fun k h' => h k (by omega))
    have hm := advance_many (A := A) (i := i) (k := n) (h n (by omega)) hh (jump A-A) hk.le
    rw [hk, Nat.cast_sub (show A ≤ jump A by unfold jump; omega)] at hm
    have hv := h₀ (A*i) (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by unfold jump; omega))
    have hw : (1:ℝ) ≤ slope n * i := one_le_mul_of_one_le_of_one_le (slope_one _)
      (by exact_mod_cast hi)
    have hs : (A:ℝ)*i ≤ A*slope n*i := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (slope_one _))
        (by positivity)
    have hx : 0 ≤ (A:ℝ) * slope n * i := by
      have hs := slope_one n
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (zero_le_one.trans hw)]
    rw [pow_succ']
    change slope (n+1)*((jump A*i:ℕ):ℝ)/32 ≤ a (jump A*i)
    rw [show slope (n+1) = slope n * (3/2) by rw [slope,slope,pow_succ],Nat.cast_mul]
    have he : (jump A:ℝ) = 1000*(A+1:ℝ) := by simp [jump]
    rw [he] at hm ⊢
    rw [Nat.cast_mul] at hv
    linarith only [hw,hx,hv,hm,hs]

end LogRank.TangentArity
end

-- LogRank.TangentArity.Recurrence
noncomputable section
namespace LogRank.TangentArity
open Real

def level (M : ℕ) (E : ℕ → ℝ) (i : ℕ) : ℝ :=
  E (M^i) / ((M^i : ℕ)*log M) - i

def charge (M i k : ℕ) : ℝ := (1+slope k/1000)*i*log M

def Step (E : ℕ → ℝ) (n m : ℕ) (c : ℝ) : Prop :=
  (2*(E (m+1)-E m)-c)*n ≤ E ((m+1)*n)-E (m*n)-E n

variable {M i j k n L : ℕ} {E : ℕ → ℝ} {c : ℝ}

lemma sum_steps (h₀ : E 0 = 0)
    (h : ∀ m : ℕ, m < L → Step E n m c) :
    (2*E L-L*c)*n ≤ E (L*n)-L*E n := by
  induction L with
  | zero => simp [h₀]
  | succ L ih =>
    have h₁ := h L (by omega)
    unfold Step at h₁
    rw [Nat.cast_succ]
    linarith only [ih (fun m hm => h m (by omega)),h₁]

lemma level_step (hM : 1 < M) (h₀ : E 0 = 0)
    (h : ∀ m : ℕ, m < M^i → Step E (M^(j*i)) m (charge M i k)) :
    level M E ((j+1)*i) ≥ level M E (j*i) + 2*level M E i - slope k*i/1000 := by
  have hm : 1 < (M:ℝ) := by exact_mod_cast hM
  have ht : 0 < log (M:ℝ) := log_pos hm
  have hu := sum_steps h₀ h
  unfold charge at hu
  unfold level
  rw [Nat.succ_mul, Nat.add_comm (j*i) i, pow_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  apply le_of_sub_nonneg
  field_simp
  linarith only [hu]

lemma init_sum (hE : 0 ≤ E n) (h : ∀ t : ℕ, n ≤ t → c ≤ E (t+1) - E t)
    (hL : n ≤ L) :
    ((L:ℝ)-n)*c ≤ E L := by
  induction L, hL using Nat.le_induction with
  | base => simpa
  | succ L hL ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h L hL]

lemma init_level (hn : 1 < n) (hl : 1000 ≤ log (n:ℝ)) (hE : 0 ≤ E n)
    (h : ∀ t : ℕ, n ≤ t → 1.3*log (n:ℝ) ≤ E (t+1) - E t) :
    1/32 ≤ level (100*n) E 1 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have h₁ := init_sum hE h (L := 100*n) (by omega)
  have h₂ : (1:ℝ) < ((100*n : ℕ) : ℝ) := by exact_mod_cast (show 1 < 100*n by omega)
  have h₃ : 0 < log ((100*n : ℕ) : ℝ) := log_pos h₂
  unfold level
  rw [pow_one, Nat.cast_one, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  push_cast at h₁ ⊢
  rw [log_mul (by norm_num) (by positivity)]
  have h₄ := log_le_sub_one_of_pos (show 0 < (100:ℝ) by norm_num)
  linarith only [hn',h₁,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

lemma slope_bound {R : ℝ} (hM : 1 < M) (hi : 1 ≤ i)
    (h₀ : E 0 = 0) (h : ∀ t : ℕ, t < M^i → E (t+1) - E t ≤ R*log ((M^i:ℕ):ℝ)) :
    level M E i < R*i := by
  have hE : E (M^i) ≤ ((M^i : ℕ) : ℝ) * (R * log ((M^i : ℕ) : ℝ)) := by
    suffices ∀ t : ℕ, t ≤ M^i → E t ≤ (t:ℝ)*(R*log ((M^i:ℕ):ℝ)) from this _ le_rfl
    intro t
    induction t with
    | zero => simp [h₀]
    | succ t ih =>
      intro ht
      rw [Nat.cast_succ]
      linarith only [ih (by omega),h t ht]
  have hm : 1 < (M:ℝ) := by exact_mod_cast hM
  have ht : 0 < log (M:ℝ) := log_pos hm
  have h₁ : 0 < (i:ℝ) := by exact_mod_cast hi
  rw [Nat.cast_pow, log_pow] at hE
  rw [level,Nat.cast_pow,sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
  linarith only [hE,mul_pos (mul_pos (pow_pos (zero_lt_one.trans hm) i) ht) h₁]

theorem failed_step {A N : ℕ} {R : ℝ}
    (hn : 1 < n) (hl : 1000 ≤ log (n:ℝ)) (h₀ : E 0 = 0) (hE : ∀ t, 0 ≤ E t)
    (h : ∀ t : ℕ, n ≤ t → 1.3*log (n:ℝ) ≤ E (t+1) - E t)
    (hR : 32*R ≤ slope N)
    (hu : ∀ t : ℕ, t < (100*n)^(jump A ^ N) →
      E (t+1) - E t ≤ R*log (((100*n)^(jump A ^ N) : ℕ):ℝ)) :
    ∃ k : ℕ, k < N ∧ ∃ j : ℕ, A ≤ j ∧ j < jump A ∧
      ∃ m : ℕ, m < (100*n)^(jump A ^ k) ∧
        ¬Step E ((100*n)^(j*jump A ^ k)) m (charge (100*n) (jump A ^ k) k) := by
  let M := 100*n
  have hM : 1 < M := by unfold M; omega
  have h₁ := init_level hn hl (hE n) h
  have h₂ : ∀ i : ℕ, i ≤ jump A ^ N → -(i:ℝ) ≤ level M E i := by
    intro i _
    have ht := log_pos (show 1 < (M:ℝ) by exact_mod_cast hM)
    rw [level,le_sub_iff_add_le,neg_add_cancel]
    exact div_nonneg (hE _) (by positivity)
  by_contra! hfail
  have h₃ : slope N * (jump A ^ N : ℕ) / 32 ≤ level M E (jump A ^ N) := by
    apply geometric h₁ h₂
    intro k hk j hj hj'
    exact level_step hM h₀ (hfail k hk j hj hj')
  have h₄ := slope_bound hM (i := jump A ^ N) (Nat.one_le_pow _ _ (jump_pos _)) h₀ hu
  change level M E (jump A ^ N) < R * (jump A ^ N : ℕ) at h₄
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) (jump A ^ N))]

end LogRank.TangentArity
end

-- LogRank.TangentArity.Deficit
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {μ : Law X}
  (a : Signal μ ι)

def E (t : ℕ) : ℝ := t * a.H - (a.copies t).H

lemma E_zero : E a 0 = 0 := by
  change (↑(0:ℕ):ℝ) * a.H - a.ensemble.H 0 = 0
  rw [a.ensemble.H_zero,Nat.cast_zero,zero_mul,sub_self]

lemma E_one : E a 1 = 0 := by
  change (↑(1:ℕ):ℝ) * a.H - a.ensemble.H 1 = 0
  rw [a.ensemble.H_one,Nat.cast_one,one_mul]
  exact sub_self _

lemma H_succ (t : ℕ) : (a.prod (a.copies t)).H = (a.copies (t+1)).H := by
  apply Signal.H_pull _ _ (peel t ι)
  exact fun x i => (tensorVec_cons (fun _ => a.v x) i.1 i.2).symm

lemma E_increment (t : ℕ) : E a (t+1) - E a t = a.II (a.copies t) := by
  rw [E,E,Nat.cast_succ,Signal.II,H_succ]
  ring

lemma E_nonneg (t : ℕ) : 0 ≤ E a t := by
  induction t with
  | zero => exact (E_zero a).ge
  | succ t ih =>
    have hv := a.nonneg (a.copies t)
    rw [← E_increment] at hv
    exact ih.trans (sub_nonneg.mp hv)

lemma E_mono : Monotone (fun t => E a (t+1) - E a t) := by
  apply monotone_nat_of_le_succ
  intro t
  change ((↑(t+1:ℕ):ℝ)*a.H-a.ensemble.H (t+1)) -
    ((t:ℝ)*a.H-a.ensemble.H t) ≤
    ((↑(t+2:ℕ):ℝ)*a.H-a.ensemble.H (t+2)) -
    ((↑(t+1:ℕ):ℝ)*a.H-a.ensemble.H (t+1))
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith only [diminishing a.ensemble t]

theorem signal_failure {n A N : ℕ} {R : ℝ}
    (hn : 1 < n) (hl : 1000 ≤ log (n:ℝ))
    (hi : 1.3*log (n:ℝ) ≤ a.II (a.copies (n-1)))
    (hR : 32*R ≤ slope N)
    (hu : ∀ t : ℕ, t < (100*n)^(jump A ^ N) →
      a.II (a.copies t) ≤ R*log (((100*n)^(jump A ^ N) : ℕ):ℝ)) :
    ∃ k : ℕ, k < N ∧ ∃ j : ℕ, A ≤ j ∧ j < jump A ∧
      ∃ m : ℕ, 0 < m ∧ m < (100*n)^(jump A ^ k) ∧
        ¬Step (E a) ((100*n)^(j*jump A ^ k)) m (charge (100*n) (jump A ^ k) k) := by
  have h₁ : ∀ t : ℕ, n ≤ t → 1.3*log (n:ℝ) ≤ E a (t+1) - E a t := by
    rw [← E_increment] at hi
    exact fun t ht => hi.trans (E_mono a (by omega : n-1 ≤ t))
  simp_rw [← E_increment] at hu
  obtain ⟨k,hk,j,hj,hj',m,hm,hfail⟩ := failed_step hn hl (E_zero a) (E_nonneg a) h₁ hR hu
  refine ⟨k,hk,j,hj,hj',m,?_,hm,hfail⟩
  by_contra! hz
  have he : m = 0 := by omega
  subst m
  apply hfail
  simp only [Step,zero_add,one_mul,zero_mul,E_zero,E_one,sub_zero,sub_self,mul_zero,zero_sub]
  have hs := slope_one k
  have ht := log_pos (show (1:ℝ) < ((100*n:ℕ):ℝ) by exact_mod_cast (by omega : 1 < 100*n))
  apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply neg_nonpos.mpr
  unfold charge
  positivity

end LogRank.TangentArity
end

-- LogRank.TangentArity.TensorStrip
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  {μ : Law X} {ν : Law Y}

def powerC (n : ℕ) (B : Matrix I I ℂ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun i j => ∏ t, B (i t) (j t)

lemma powerC_pw (n : ℕ) (B : Matrix I I ℂ) (v : I → ℂ) :
    powerC n B *ᵥ pw n v = pw n (B *ᵥ v) := by
  funext i
  simp only [powerC,pw,mulVec,dotProduct,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum fun t j => B (i t) j * v j).symm

omit [Fintype I] in
lemma OnStrip.power {B : ℂ → Matrix I I ℂ} (h : OnStrip B) (n : ℕ) :
    OnStrip (fun z => powerC n (B z)) :=
  fun i j => Strip.prod _ (fun t => h (i t) (j t)) univ

def repeatC {n : ℕ} (D : Mat (Fin n → I)) (B : Matrix I I ℂ) :=
  D.map Complex.ofReal * powerC n B

lemma repeat_action {n : ℕ} (D : Mat (Fin n → I)) (B : Matrix I I ℂ) (a : Signal μ I)
    (x : X) :
    repeatC D B *ᵥ lift ((a.copies n).v x) = opC D (pw n (B *ᵥ lift (a.v x))) := by
  change _ *ᵥ lift (powR n (a.v x)) = _
  rw [repeatC,← mulVec_mulVec,lift_pow,powerC_pw]
  rfl

lemma repeat_fixed {n : ℕ} (D : Mat (Fin n → I)) (B : Matrix I I ℂ) (a : Signal μ I)
    (x : X) (hx : Dᵀ *ᵥ (a.copies n).v x = (a.copies n).v x) :
    (repeatC D B)ᵀ *ᵥ lift ((a.copies n).v x) = pw n (Bᵀ *ᵥ lift (a.v x)) := by
  rw [repeatC,transpose_mul,← mulVec_mulVec]
  change powerC n Bᵀ *ᵥ opC Dᵀ (lift ((a.copies n).v x)) = _
  rw [opC_lift,hx]
  change _ *ᵥ lift (powR n (a.v x)) = _
  rw [lift_pow,powerC_pw]

variable [DecidableEq I]

omit [DecidableEq I] in
lemma repeat_derivative {n : ℕ} (D : Mat (Fin n → I)) (a : Signal μ I)
    (B : ℂ → Matrix I I ℂ) (h₀ : ∀ x, 0 < μ x → (B 0)ᵀ *ᵥ lift (a.v x) = lift (a.v x))
    (hf : ∀ x, 0 < μ x → Dᵀ *ᵥ (a.copies n).v x = (a.copies n).v x)
    (d : X → ℝ)
    (hd : ∀ x, 0 < μ x →
      HasDerivAt (fun z => lift (a.v x) ⬝ᵥ (B z *ᵥ lift (a.v x))) (d x:ℂ) 0) :
    HasDerivAt (fun z => meanC μ (fun x => lift ((a.copies n).v x) ⬝ᵥ
      (repeatC D (B z) *ᵥ lift ((a.copies n).v x)))) ((n * μ.E d:ℝ):ℂ) 0 := by
  rw [← Law.E_mul_left,← meanC_lift]
  refine derivative_meanC μ (fun x z => lift ((a.copies n).v x) ⬝ᵥ
    (repeatC D (B z) *ᵥ lift ((a.copies n).v x))) _ ?_
  intro x hx
  have hh (z : ℂ) : lift ((a.copies n).v x) ⬝ᵥ (repeatC D (B z) *ᵥ lift ((a.copies n).v x)) =
      (lift (a.v x) ⬝ᵥ B z *ᵥ lift (a.v x))^n := by
    rw [← dotProduct_transpose_mulVec,repeat_fixed _ _ _ _ (hf x hx)]
    change lift (powR n (a.v x)) ⬝ᵥ _ = _
    rw [lift_pow,dot_pw,dotProduct_transpose_mulVec]
  simp_rw [hh]
  have hf₀ : lift (a.v x) ⬝ᵥ (B 0 *ᵥ lift (a.v x)) = 1 := by
    rw [← dotProduct_transpose_mulVec,h₀ x hx,dot_lift,a.unit x hx,Complex.ofReal_one]
  have h := (hd x hx).pow n
  simp only [hf₀,one_pow,mul_one] at h
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  exact h

theorem tensor_strip {n : ℕ} (D : Mat (Fin n → I)) (a : Signal μ I) (b : Signal ν I)
    (hac : (a.copies n).ensemble.state.AC (b.copies n).ensemble.state)
    (hf : ∀ x, 0 < μ x → Dᵀ *ᵥ (a.copies n).v x = (a.copies n).v x)
    {B : ℂ → Matrix I I ℂ} (hB : OnStrip B)
    (h₀ : ∀ x, 0 < μ x → (B 0)ᵀ *ᵥ lift (a.v x) = lift (a.v x))
    (d : X → ℝ)
    (hd : ∀ x, 0 < μ x →
      HasDerivAt (fun z => lift (a.v x) ⬝ᵥ (B z *ᵥ lift (a.v x))) (d x:ℂ) 0)
    {c : ℝ}
    (hl : ∀ z : ℂ, z.re = 0 → ∀ x, 0 < μ x → cnorm ((B z)ᵀ *ᵥ lift (a.v x)) ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 →
      ν.E (fun y => cnorm (opC D (pw n (B z *ᵥ lift (b.v y))))^2) ≤ exp (2*c)) :
    2*(n * μ.E d) ≤ (a.copies n).ensemble.state.rel (b.copies n).ensemble.state + 2*c := by
  have he : OnStrip (fun z => repeatC D (B z)) :=
    (OnStrip.const _).mul (hB.power n)
  conv_lhs => rhs; rw [← Complex.ofReal_re (n * μ.E d)]
  refine matrix_strip _ _ hac he ?_ (repeat_derivative D a B h₀ hf d hd) ?_ ?_
  · intro x hx
    rw [repeat_fixed _ _ _ _ (hf x hx),h₀ x hx,← lift_pow]
    rfl
  · intro z hz x hx
    rw [repeat_fixed _ _ _ _ (hf x hx),cnorm_pw]
    exact pow_le_one₀ (cnorm_nn _) (hl z hz x hx)
  · intro z hz
    simp_rw [repeat_action]
    exact hr z hz

end LogRank.TangentArity
end

-- LogRank.TangentArity.CopyInformation
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open scoped Classical Matrix

def blocksEquiv (ι : Type) (m n : ℕ) :
    (Fin (m*n) → ι) ≃ (Fin n → Fin m → ι) :=
  let e := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm] :
    Fintype.card (Fin n × Fin m) = m*n)
  (e.symm.arrowCongr (Equiv.refl ι)).trans (Equiv.curry _ _ _)

lemma blocks_product {ι : Type} (m n : ℕ) (u : ι → ℝ) (v : Fin (m*n) → ι) :
    (∏ i, u (v i)) = ∏ j, ∏ k, u (blocksEquiv ι m n v j k) := by
  let e := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm] :
    Fintype.card (Fin n × Fin m) = m*n)
  have h := Equiv.prod_comp e (fun t => u (v t))
  rw [Fintype.prod_prod_type] at h
  exact h.symm

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {μ : Law X} (a : Signal μ ι) (b : Signal μ κ)

lemma copies_mul_H (m n : ℕ) :
    (a.copies (m*n)).H = ((a.copies m).copies n).H :=
  Signal.H_pull _ _ (blocksEquiv ι m n) fun x v => blocks_product m n (a.v x) v

def combineEquiv (ι : Type) (m n : ℕ) :
    ((Fin n → ι) × (Fin n → Fin m → ι)) ≃ (Fin n → Fin (m+1) → ι) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => Fin m → ι)).symm.trans
    ((Equiv.refl (Fin n)).arrowCongr (peel m ι))

lemma copies_prod_H (m n : ℕ) :
    ((a.copies n).prod ((a.copies m).copies n)).H = (a.copies ((m+1)*n)).H := by
  rw [copies_mul_H]
  apply Signal.H_pull _ _ (combineEquiv ι m n)
  intro x v
  change (∏ j, a.v x (v.1 j)) * (∏ j, (a.copies m).v x (v.2 j)) = _
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => (tensorVec_cons (fun _ => a.v x) _ _).symm

theorem divergence (m n : ℕ) :
    ((a.prod (a.copies m)).copies n).ensemble.state.rel
      ((a.independent (a.copies m)).copies n).ensemble.state =
      E a ((m+1)*n) - E a (m*n) - E a n := by
  change ((a.prod (a.copies m)).ensemble.copies (Fin n)).state.rel
    ((a.independent (a.copies m)).ensemble.copies (Fin n)).state = _
  rw [Signal.copies_pair,Signal.copies_independent,State.pull_rel,Signal.rel_eq,Signal.II,
    copies_prod_H,← copies_mul_H,E,E,E]
  push_cast
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem support_copies (n : ℕ) :
    ((a.prod b).copies n).ensemble.state.AC ((a.independent b).copies n).ensemble.state := by
  change ((a.prod b).ensemble.copies (Fin n)).state.AC
    ((a.independent b).ensemble.copies (Fin n)).state
  rw [Signal.copies_pair,Signal.copies_independent]
  exact State.pull_ac _ _ _ ((a.copies n).ac (b.copies n))

end LogRank.TangentArity
end

-- LogRank.TangentArity.Bridge
noncomputable section
namespace LogRank.TangentArity
open Real Finset ScaleTransfer ScaleTransfer.Coord
open Entropy PowersEntropy CubePower Matrix
open PowersBlocks PowersBlocks.Second
open scoped Classical Matrix

variable {X ι κ B : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype B]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
  {a : Signal μ ι} {b : Signal μ κ}
  {r k S C c : ℝ} {n m : ℕ}

def Moment (D : Mat (Fin n → ι)) (b : Signal μ ι) (A : ℂ → Matrix ι ι ℂ) (C : ℝ) :=
  ∀ z : ℂ, z.re = 1 →
    μ.E (fun x => cnorm (opC D (pw n (A z *ᵥ lift (b.v x))))^2) ≤ exp (2*C)

theorem counted_insertion (a : Signal μ ι) (b : Signal μ κ)
    {J : Type} [Fintype J]
    (D : Mat (Fin n → ι × κ)) (T : Mat (ι × κ))
    (F : Measurement J (ι × κ)) (G : Measurement B (ι × κ))
    (w : J → ℝ) (d : B → ℝ)
    (hf : ∀ x, 0 < μ x → Dᵀ *ᵥ ((a.prod b).copies n).v x = ((a.prod b).copies n).v x)
    (ht : ∀ x, 0 < μ x → Tᵀ *ᵥ (a.prod b).v x = (a.prod b).v x)
    (hr : Moment D (a.independent b) (insertMap T F G w d) C) :
    let R := (a.prod b).ensemble.state
    2*(n * ((F.law R).E w + (G.law R).E d)) ≤
      ((a.prod b).copies n).ensemble.state.rel ((a.independent b).copies n).ensemble.state + 2*C := by
  intro R
  have hh := tensor_strip D (a.prod b) (a.independent b) (support_copies a b n) hf
    (insert_strip T F G w d)
    (fun x hx => insert_zero _ _ _ _ _ _ (ht x hx))
    (fun x => alteration F w ((a.prod b).v x) + alteration G d ((a.prod b).v x))
    (fun x hx => insert_deriv _ _ _ _ _ _ (ht x hx))
    (fun _ hz x hx => insert_left _ _ _ _ _ _ ((a.prod b).unit x hx) (ht x hx) hz) hr
  rw [Law.E_add, mean_alteration F w (a.prod b), mean_alteration G d (a.prod b)] at hh
  exact hh

def pin (a : Signal μ ι) (m : ℕ) (r S : ℝ) :=
  meter (a.prod (a.copies m)).ensemble.state (bandWidth r S)

theorem Scope.step (h : Scope a r k S) (hm : (m:ℝ)+1 ≤ S) (hi : a.ensemble.Isotropic 2)
    (D : Mat (Fin n → ι × (Fin m → ι))) (T : Mat (ι × (Fin m → ι)))
    (G : Measurement B (ι × (Fin m → ι))) (d : B → ℝ)
    (hf : ∀ x, 0 < μ x →
      Dᵀ *ᵥ ((a.prod (a.copies m)).copies n).v x = ((a.prod (a.copies m)).copies n).v x)
    (ht : ∀ x, 0 < μ x → Tᵀ *ᵥ (a.prod (a.copies m)).v x = (a.prod (a.copies m)).v x)
    (hr : Moment D (a.independent (a.copies m)) (insertMap T (pin a m r S) G score d) C)
    (hd : -1 ≤ (G.law (a.prod (a.copies m)).ensemble.state).E d)
    (hc : 2*C + 2*n*(log (2*(meanLimit r S+1))+7) ≤ c*n) :
    Step (E a) n m c := by
  have hu := counted_insertion a (a.copies m) D T (pin a m r S) G score d hf ht hr
  dsimp only at hu
  rw [divergence] at hu
  have hp := h.price hm hi
  change a.II (a.copies m) ≤ ((pin a m r S).law _).E score + _ + _ at hp
  rw [Step,E_increment]
  linarith only [hu,hc,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

end LogRank.TangentArity
end

-- LogRank.TangentArity.Budget
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts

def CutBudget (I : Type) [Fintype I] (m j : ℕ) (S k q C P δ : ℝ) (L Lr : ℕ) :=
  let d := (Fintype.card I : ℝ)
  ∀ (W : Type) [Fintype W], Fintype.card W = Fintype.card I ^ j →
    ∃ (b c t r M D E R ε U : ℝ) (w : ℕ),
      ManyParams I j k D ε L ∧
      P^2 * (gain C D j / d^j) ≤ b/2 ∧ P^2 * (8*ε^2) ≤ δ^2/4 ∧
      0 ≤ b ∧ 0 < c ∧ 0 ≤ t ∧ b ≤ c*t ∧ d^j * P^2 ≤ r*d ∧
      LowParams (Fin m → I) (I × W) k P c r δ M E Lr m ∧
      (j = 1 → P^2 ≤ c*q^25) ∧
      PencilParams I W d k t D R L ∧
      (2*multiplier C D 1)^2 + d * exp (-(k^(1/2:ℝ))) ≤ S^(4*j) ∧
      d * (P^2*t) ≤ U^2 ∧ GramParams (Fin m → I) k U δ w

structure Budget (I : Type) [Fintype I] (m n p A m₀ : ℕ)
    (S k q C D Z : ℝ) (L Lr : ℕ) : Prop where
  base : 1000 ≤ S
  count : (m:ℝ)+1 ≤ S
  order : 2 ≤ p
  width : 0 ≤ bandWidth D S
  top : bandWidth D S / 8 ≤ log (S^p)
  cost : log (S^p) + 1 ≤ S
  levels : bandWidth D S / 8 + 1 ≤ Z
  terms : (p:ℝ) ≤ Z
  envelope : S^(2000*p) ≤ q
  room : Room k q
  dimension : q^50 ≤ (Fintype.card I:ℝ)
  long : (5000*S*S^1000)^10 ≤ (n:ℝ)
  short : (n:ℝ) ≤ q
  soft : ∀ j : ℕ, 2 ≤ j → j ≤ p → S^(100*j) ≤ Z * (m₀:ℝ)^(j^A)
  cuts : ∀ j : ℕ, 1 ≤ j → j ≤ 2*p →
    CutBudget I m j S k q C (S^p) (1/S^(1000*p)) L Lr

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Component
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {A X I : Type} [Fintype A] [DecidableEq A] [Fintype X] [Fintype I]
  [DecidableEq I] {μ : Law X} {u : Signal μ I} {m p : ℕ} {U P S : ℝ}
  {l : Outcome U} {F : Matrix (A → I) I ℝ} {M : Mat I}

def cutMatrix (F : Matrix (A → I) I ℝ) (s : Finset A) := push (cutWords I s) * F

def component (u : Signal μ I) (m : ℕ) (l : Outcome U) (x : X) (M : Mat I) :=
  response (push (pack I (Fin m)) * level (u.prod (u.copies m)).ensemble.state l)
    ((u.copies m).v x) * M

def Fits (F : Matrix (A → I) I ℝ) (S : ℝ) (p : ℕ) (s : Finset A) : Prop :=
  Approximable (cutMatrix F s) (S^(10*s.card)) (1/S^(1000*p)) ∧
    (s.card = 1 → LinearBound (cutMatrix F s))

def Ready (F : Matrix (A → I) I ℝ) (S : ℝ) (p : ℕ) : Prop :=
  Op F (S^p) ∧ ∀ s : Finset A, 1 ≤ s.card → s.card ≤ 2*p → Fits F S p s

omit [DecidableEq I] in
lemma cutMatrix_op (h : Op F P) (s : Finset A) : Op (cutMatrix F s) P :=
  (Op.push (cutWords I s).injective).on_left h

lemma component_op {x : X} (hx : 0 < μ x) (hm : Op M 1) (hl : exp (score l) ≤ P) :
    Op (component u m l x M) P :=
  (response_op ((Op.push (pack I (Fin m)).injective).on_left
    ((level_op _ _).mono hl)) _ (unit (u.copies m) x hx)).on_right hm

lemma component_cutMatrix (s : Finset (Option (Fin m))) (x : X) (M : Mat I) :
    cutMatrix (component u m l x M) s =
      response (restore (Fintype.card I) (program u s l)) ((u.copies m).v x) * M := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension u.ensemble.state)
  rw [cutMatrix,component,program,restore_view _ hd,← Matrix.mul_assoc]
  congr 1
  have he : push (splitAtSet I s) = push (cutWords I s) * push (pack I (Fin m)) :=
    (push_mul (pack I (Fin m)) (cutWords I s)).symm
  rw [he,Matrix.mul_assoc]
  ext i j
  simp only [push_mul_apply,response,of_apply]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Extract
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I J X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype X] {μ : Law X} {u : Signal μ I}
  {S : Finset A} {P R δ : ℝ} {F : Matrix (A → I) I ℝ}
  {g : Words I S → J} {y : Words I Sᶜ → ℝ}

def extract (F : Matrix (A → I) I ℝ) (S : Finset A)
    (g : Words I S → J) (y : Words I Sᶜ → ℝ) :=
  push g * (contractY (Words I S) y * cutMatrix F S)

lemma extract_op (h : Op F P) (hg : Function.Injective g) (hy : vnorm y ≤ 1) :
    Op (extract F S g y) P :=
  (Op.push hg).on_left ((contract_op _ hy).on_left (cutMatrix_op h _))

lemma extract_approx (h : Approximable (cutMatrix F S) R δ)
    (hg : Function.Injective g) (hy : vnorm y ≤ 1) :
    ∃ G : Matrix J I ℝ, Op G R ∧
      hs2 (extract F S g y - G) ≤ 12*Fintype.card I*δ^2 := by
  obtain ⟨G,hG,he⟩ := h _ hy
  refine ⟨push g * G,(Op.push hg).on_left hG,?_⟩
  rw [extract,← Matrix.mul_sub,hs2_left (push_gram hg)]
  exact he

lemma extract_pair (F : Matrix (A → I) I ℝ) (S : Finset A)
    (g : Words I S → J) (y : Words I Sᶜ → ℝ) (v : I → ℝ) (z : J → ℝ) :
    (extract F S g y *ᵥ v) ⬝ᵥ z =
      (F *ᵥ v) ⬝ᵥ (fun a => z (g ((cutWords I S a).1)) * y ((cutWords I S a).2)) := by
  rw [extract,cutMatrix,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_comm,mv_dot,push_tr,mv_dot,transpose_contract,mv_dot,
    push_tr,dotProduct_comm]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] in
lemma lifted_pair {v : J → ℝ} (z : J → ℂ) :
    lift v ⬝ᵥ z = ((v ⬝ᵥ Coord.reVec z:ℝ):ℂ) + Complex.I * ((v ⬝ᵥ Coord.imVec z:ℝ):ℂ) := by
  conv_lhs => rw [← Coord.lift_parts z]
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dot_lift,dot_lift]

lemma extract_complex (F : Matrix (A → I) I ℝ) (S : Finset A)
    (g : Words I S → J) (y : Words I Sᶜ → ℝ) (v : I → ℝ) (z : J → ℂ) :
    lift (extract F S g y *ᵥ v) ⬝ᵥ z =
      lift (F *ᵥ v) ⬝ᵥ (fun a => z (g ((cutWords I S a).1)) * (y ((cutWords I S a).2):ℂ)) := by
  rw [lifted_pair z,extract_pair,extract_pair,lifted_pair]
  simp only [dotProduct,Coord.reVec,Coord.imVec,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Safety
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I B X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype B] [Fintype X] {μ : Law X} {u : Signal μ I} {t : ℕ}
  {S : Finset A} {F : Matrix (A → I) I ℝ}
  {g : Words I S → Fin t → I × B} {y : Words I Sᶜ → ℝ}
  {i : Fin t} {j : A}

abbrev Rem (Y : Type) {D : Type} (i : D) := Rest i → Y

def record (S : Finset A) (g : Words I S → Fin t → I × B) (i : Fin t) (a : A → I) :
    B × Rem (I × B) i × Words I Sᶜ :=
  let x := (cutWords I S) a
  ((g x.1 i).2,(fun l => g x.1 l.val),x.2)

def Safe (S : Finset A) (g : Words I S → Fin t → I × B) (i : Fin t) (j : A) : Prop :=
  (∀ a, (g ((cutWords I S) a).1 i).1 = a j) ∧
    (∀ a b : A → I, (∀ l, l ≠ j → a l = b l) → record S g i a = record S g i b)

omit [Fintype I] [DecidableEq I] [Fintype B] in
lemma Safe.det (h : Safe S g i j) (hg : Function.Injective g)
    {a b : A → I} (he : a j = b j) (hr : record S g i a = record S g i b) : a = b := by
  apply (cutWords I S).injective
  refine Prod.ext (hg ?_) (congrArg (fun p => p.2.2) hr)
  funext l
  by_cases hl : l = i
  · subst l
    exact Prod.ext (by rw [h.1,h.1,he]) (congrArg Prod.fst hr)
  exact congrFun (congrArg (fun p => p.2.1) hr) ⟨l,hl⟩

omit [Fintype I] [DecidableEq I] [Fintype B] in
lemma Safe.rest (h : Safe S g i j) (hg : Function.Injective g) (u₀ : I) :
    ∃ r : Rem I j → B × Rem (I × B) i × Words I Sᶜ,
      Function.Injective r ∧ ∀ a : A → I, record S g i a = r (fun l => a l.val) := by
  let e := Equiv.piSplitAt j (fun _ => I)
  let w : Rem I j → A → I := fun x => e.symm (u₀,x)
  have hw (x : Rem I j) : e (w x) = (u₀,x) := e.apply_symm_apply _
  have he (x) : w x j = u₀ := congrArg Prod.fst (hw x)
  have hr (x) (l : Rest j) : w x l.val = x l := congrFun (congrArg Prod.snd (hw x)) l
  refine ⟨fun x => record S g i (w x),?_,fun a => h.2 _ _ fun l hl =>
    (hr (fun b => a b.val) ⟨l,hl⟩).symm⟩
  intro x y hxy
  have ht := h.det hg ((he x).trans (he y).symm) hxy
  exact Prod.mk.inj ((hw x).symm.trans ((congrArg e ht).trans (hw y))) |>.2

omit [DecidableEq I] in
lemma face_single (F : Matrix (A → I) I ℝ) (j : A) (x z : I → ℝ)
    (w : Rem I j → ℝ) :
    test (face F j) x z ⬝ᵥ w = (F *ᵥ x) ⬝ᵥ
      (fun a => z (a j) * w (fun i => a i.val)) := by
  rw [test_pair,face,← mulVec_mulVec,dotProduct_comm,mv_dot,push_tr,dotProduct_comm]
  rfl

lemma test_dual {Y : Type} [Fintype Y] (v : Y → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ w, vnorm w ≤ 1 → |v ⬝ᵥ w| ≤ R) : vnorm v ≤ R := by
  rcases (vnorm_nn v).eq_or_lt with hv|hv
  · rwa [← hv]
  have ht := h ((vnorm v)⁻¹ • v) (by
    rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hv.ne'])
  rwa [dotProduct_smul,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hv.ne',
    abs_of_pos hv] at ht

lemma Safe.bound (h : Safe S g i j) (hg : Function.Injective g)
    (u₀ : I) (hy : vnorm y ≤ 1)
    (F : Matrix (A → I) I ℝ) (x z : I → ℝ) {b : B → ℝ} (hb : vnorm b ≤ 1) :
    vnorm (test (face (extract F S g y) i) x (prodVec z b)) ≤
      vnorm (test (face F j) x z) := by
  obtain ⟨r,hr,he⟩ := h.rest hg u₀
  refine test_dual _ (vnorm_nn _) fun w hw => ?_
  let v := (push r)ᵀ *ᵥ prodVec b (prodVec w y)
  have hv : vnorm v ≤ 1 := by
    refine ((Op.push hr).transpose.apply _).trans ?_
    rw [one_mul,vnorm_prod,vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) ((mul_le_of_le_one_right
      (vnorm_nn _) hy).trans hw)).trans hb
  suffices test (face (extract F S g y) i) x (prodVec z b) ⬝ᵥ w =
      test (face F j) x z ⬝ᵥ v by
    rw [this]
    exact (dot_bound _ _).trans (mul_le_of_le_one_right (vnorm_nn _) hv)
  rw [test_pair,face,← mulVec_mulVec,dotProduct_comm,mv_dot,push_tr,dotProduct_comm,
    extract_pair,face_single]
  congr 1
  funext a
  have ha : v (fun b => a b.val) = prodVec b (prodVec w y) (record S g i a) := by
    rw [he]
    exact push_tr_apply _ _ _
  rw [ha]
  change (z (g ((cutWords I S a).1) i).1 * b (g ((cutWords I S a).1) i).2) *
    w (fun l => g ((cutWords I S a).1) l.val) * y ((cutWords I S a).2) = _
  rw [h.1]
  simp only [record,prodVec,mul_assoc]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Marginal
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I B X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype B] [Fintype X] {μ : Law X} {u : Signal μ I} {t : ℕ}
  {S : Finset A} {F : Matrix (A → I) I ℝ}
  {g : Words I S → Fin t → I × B} {y : Words I Sᶜ → ℝ}
  {i : Fin t} {j : A}
  {δ : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype B] in
lemma axis_pair (z : I → ℂ) (w : B → ℂ) (b : Bool) :
    axisPart (pair z w) b = prodVec (reVec z) (axisPart w b) +
      prodVec (imVec z) (if b then -imVec w else reVec w) := by
  cases b <;> ext i <;>
    simp [axisPart,reVec,imVec,pair,prodVec,Complex.mul_im,Complex.mul_re,sub_eq_add_neg]

lemma vnorm_add_sq {V : Type} [Fintype V] (v w : V → ℝ) :
    vnorm (v+w)^2 ≤ 2*(vnorm v^2+vnorm w^2) := by
  refine (pow_le_pow_left₀ (vnorm_nn _) (ScaleModel.vnorm_add v w) 2).trans ?_
  nlinarith only [sq_nonneg (vnorm v - vnorm w)]

lemma Safe.estimate (h : Safe S g i j) (hg : Function.Injective g)
    (u₀ : I) (hy : vnorm y ≤ 1) {z : I → ℂ} {w : B → ℂ}
    (hw : cnorm w ≤ 1) (x : I → ℝ) (b : Bool) :
    vnorm (test (face (extract F S g y) i) x (axisPart (pair z w) b))^2 ≤
      2*(vnorm (test (face F j) x (reVec z))^2 + vnorm (test (face F j) x (imVec z))^2) := by
  have hw' : vnorm (if b then -imVec w else reVec w) ≤ 1 := by
    split
    · rw [vnorm_neg]
      exact (imVec_norm _).trans hw
    exact (reVec_norm _).trans hw
  have hr := h.bound hg u₀ hy F x (reVec z) ((axisPart_norm w b).trans hw)
  have hi := h.bound hg u₀ hy F x (imVec z) hw'
  rw [axis_pair,test,mulVec_add]
  exact (vnorm_add_sq _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (vnorm_nn _) hr 2) (pow_le_pow_left₀ (vnorm_nn _) hi 2))
    (by norm_num))

def Diffuse (u : Signal μ I) (F : Matrix (A → I) I ℝ) (δ : ℝ) (z : I → ℂ) : Prop :=
  cnorm z ≤ 1 ∧ ∀ j b, quad (front u (face F j)) (axisPart z b) ≤ δ^2

lemma Safe.mean (h : Safe S g i j) (hg : Function.Injective g)
    (u₀ : I) (hy : vnorm y ≤ 1) {z : I → ℂ} {w : B → ℂ}
    (hz : Diffuse u F δ z) (hw : cnorm w ≤ 1) (b : Bool) :
    quad (front u (face (extract F S g y) i)) (axisPart (pair z w) b) ≤ 4*δ^2 := by
  have hr := hz.2 j true
  have hi := hz.2 j false
  simp only [axisPart,ite_true,Bool.false_eq_true,ite_false,front_quad] at hr hi
  rw [front_quad]
  refine (μ.E_mono (fun x _ => h.estimate (F:=F) (z:=z) hg u₀ hy hw (u.v x) b)).trans ?_
  rw [Law.E_mul_left,Law.E_add]
  unfold test
  linarith only [hr,hi]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Gather
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {A I X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype X] {μ : Law X} {u : Signal μ I} {T R : Finset A}
  {F : Matrix (A → I) I ℝ} {u₀ : I} {i₀ : Fin T.card}

def number (T : Finset A) : Fin T.card ≃ T :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm

def leftIndex (T R : Finset A) (i : Fin T.card) : ↥(T ∪ R) :=
  ⟨(number T i).val,mem_union_left _ (number T i).property⟩

def rightIndex (T R : Finset A) (i : R) : ↥(T ∪ R) :=
  ⟨i.val,mem_union_right _ i.property⟩

def gather (u₀ : I) (i₀ : Fin T.card) (R : Finset A)
    (a : Words I (T ∪ R)) (i : Fin T.card) : I × Words I R :=
  (a (leftIndex T R i),if i = i₀ then a ∘ rightIndex T R else fun _ => u₀)

omit [Fintype A] [Fintype I] [DecidableEq I] in
lemma gather_inj (u₀ : I) (i₀ : Fin T.card) (R : Finset A) :
    Function.Injective (gather (T:=T) u₀ i₀ R) := by
  intro a b h
  funext l
  rcases mem_union.mp l.property with ht|hr
  · obtain ⟨i,hi⟩ := (number T).surjective ⟨l.val,ht⟩
    have hi' : leftIndex T R i = l := Subtype.ext (congrArg (fun x : T => x.val) hi)
    rw [← hi']
    exact congrArg Prod.fst (congrFun h i)
  have he := congrArg Prod.snd (congrFun h i₀)
  simp only [gather,ite_true] at he
  exact congrFun he ⟨l.val,hr⟩

omit [Fintype I] [DecidableEq I] in
lemma gather_safe (h : Disjoint T R) (u₀ : I) (i₀ i : Fin T.card) :
    Safe (T ∪ R) (gather (T:=T) u₀ i₀ R) i (number T i).val := by
  refine ⟨fun _ => rfl,fun a b hab => ?_⟩
  have hr : (cutWords I (T∪R) a).1 ∘ rightIndex T R =
      (cutWords I (T∪R) b).1 ∘ rightIndex T R := by
    funext l
    exact hab l.val (fun he => disjoint_left.mp h (number T i).property (he ▸ l.property))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [record,gather,hr]
  · funext l
    refine Prod.ext ?_ ?_
    · exact hab (number T l.val).val (fun he => l.property
        ((number T).injective (Subtype.ext he)))
    simp only [record,gather,hr]
  funext l
  exact hab l.val (fun he => (mem_compl.mp l.property)
    (he.symm ▸ mem_union_left _ (number T i).property))

omit [DecidableEq I] in
lemma gather_card (h : Disjoint T R) (ht : 1 ≤ T.card) (hi : 0 < Fintype.card I) :
    Fintype.card (I × Words I R) ≤ Fintype.card I ^ Fintype.card A := by
  have he := card_le_univ (T ∪ R)
  rw [card_union_of_disjoint h] at he
  rw [Fintype.card_prod,word_card,← pow_succ']
  exact Nat.pow_le_pow_right hi (by omega)

def attach (u₀ : I) {t : ℕ} (i₀ : Fin t) (w : Words I R → ℂ) (i : Fin t) :
    Words I R → ℂ :=
  if i = i₀ then w else lift (axis (fun _ => u₀))

omit [Fintype A] in
lemma attach_unit (u₀ : I) {t : ℕ} (i₀ i : Fin t) {w : Words I R → ℂ} (hw : cnorm w ≤ 1) :
    cnorm (attach u₀ i₀ w i) ≤ 1 := by
  unfold attach
  split
  · exact hw
  rw [cnorm_lift,axis_unit]

omit [Fintype I] in
lemma gather_pair (u₀ : I) (i₀ : Fin T.card) (z : I → ℂ) (w : Words I R → ℂ)
    (a : A → I) :
    product (fun i => pair z (attach u₀ i₀ w i))
        (gather (T:=T) u₀ i₀ R ((cutWords I (T∪R) a).1)) =
      (∏ j ∈ T, z (a j)) * w (fun i => a i.val) := by
  rw [product]
  simp only [pair,gather,prod_mul_distrib]
  congr 1
  · refine Eq.trans (b:=∏ j : T, z (a j.val)) ?_ (prod_coe_sort T (fun j => z (a j)))
    exact Equiv.prod_comp (number T) (fun j : T => z (a j.val))
  rw [prod_eq_single i₀]
  · simp only [attach,ite_true]
    rfl
  · intro i _ hi
    simp [attach,hi,lift,axis]
  · simp

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Maximal
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open scoped Classical

variable {Ω : Type} [Fintype Ω]

structure Coupled (p q : Law Ω) (w : Law (Ω × Ω)) : Prop where
  left : ∀ f : Ω → ℝ, w.E (fun x => f x.1) = p.E f
  right : ∀ f : Ω → ℝ, w.E (fun x => f x.2) = q.E f
  same : ∀ x, min (p x) (q x) ≤ w (x,x)

theorem maximal (p q : Law Ω) : ∃ w : Law (Ω × Ω), Coupled p q w := by
  let s (x : Ω) := min (p x) (q x)
  let P (x : Ω) := p x - s x
  let Q (x : Ω) := q x - s x
  let t := 1-∑ x, s x
  have hp (x : Ω) : 0 ≤ P x := sub_nonneg.mpr (min_le_left _ _)
  have hq (x : Ω) : 0 ≤ Q x := sub_nonneg.mpr (min_le_right _ _)
  have hp' : ∑ x, P x = t := by simp only [P,sum_sub_distrib,p.total,t]
  have hq' : ∑ x, Q x = t := by simp only [Q,sum_sub_distrib,q.total,t]
  have ht : 0 ≤ t := (sum_nonneg (s := univ) (fun x _ => hp x)).trans_eq hp'
  let c (x y : Ω) := (if x = y then s x else 0) + P x * Q y / t
  have hc (x y : Ω) : 0 ≤ c x y := by
    refine add_nonneg ?_ (div_nonneg (mul_nonneg (hp _) (hq _)) ht)
    split
    · exact le_min (p.nn _) (q.nn _)
    · exact le_rfl
  have h₁ (x : Ω) : ∑ y, c x y = p x := by
    simp only [c,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_div,← mul_sum,hq']
    by_cases hz : t = 0
    · have h := (sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp (hp'.trans hz) x (mem_univ x)
      rw [h,zero_mul,zero_div,add_zero]
      exact (sub_eq_zero.mp h).symm
    rw [mul_div_cancel_right₀ _ hz]
    exact add_sub_cancel _ _
  have h₂ (y : Ω) : ∑ x, c x y = q y := by
    simp only [c,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_div,← sum_mul,hp']
    by_cases hz : t = 0
    · have h := (sum_eq_zero_iff_of_nonneg (fun y _ => hq y)).mp (hq'.trans hz) y (mem_univ y)
      rw [h,mul_zero,zero_div,add_zero]
      exact (sub_eq_zero.mp h).symm
    rw [mul_div_cancel_left₀ _ hz]
    exact add_sub_cancel _ _
  let w : Law (Ω × Ω) :=
    ⟨fun z => c z.1 z.2,fun z => hc _ _,by rw [Fintype.sum_prod_type]; simp only [h₁,p.total]⟩
  refine ⟨w,?_,?_,?_⟩
  · intro f
    rw [Law.E,Fintype.sum_prod_type]
    simp only [w,← sum_mul,h₁]
    rfl
  · intro f
    rw [Law.E,Fintype.sum_prod_type,sum_comm]
    simp only [w,← sum_mul,h₂]
    rfl
  · intro x
    change s x ≤ c x x
    simp only [c,ite_true]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hp _) (hq _)) ht)

variable {p q : Law Ω} {w : Law (Ω × Ω)}

lemma Coupled.mismatch (h : Coupled p q w) (hac : p.AC q) :
    w.prob (fun x => x.1 ≠ x.2) ≤ 2*√(p.KL q) := by
  have ht : w.prob (fun x => x.1 ≠ x.2) = 1-∑ x, w (x,x) := by
    rw [← w.total,Fintype.sum_prod_type,Law.prob,Fintype.sum_prod_type,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by
      have hx : w (x,x) = ∑ y, if x = y then w (x,y) else 0 := by simp
      rw [hx,← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by by_cases h : x = y <;> simp [h]
  rw [ht,← p.total,← sum_sub_distrib]
  have hs : (∑ x, |p x-q x|)^2 ≤ 4*p.KL q :=
    Heat.pinsker _ _ p.nn q.nn p.total q.total hac
  refine le_trans (b := ∑ x, |p x-q x|) ?_ (le_of_sq_le_sq ?_ (by positivity))
  · refine sum_le_sum fun x _ => ?_
    exact (sub_le_sub_left (h.same x) _).trans (by
      rcases le_total (p x) (q x) with hp|hq
      · rw [min_eq_left hp,sub_self]; exact abs_nonneg _
      rw [min_eq_right hq]; exact le_abs_self _)
  rw [mul_pow,sq_sqrt (KL_nonneg hac)]
  norm_num
  exact hs

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.SplitEntropy
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open scoped Classical

variable {Ω : Type} [Fintype Ω] {n : ℕ}
  (P : Law (Fin (n+1) → Ω)) (u : Law Ω)

def head : Law Ω where
  mass x := ∑ y : Fin n → Ω, P (Fin.cons x y)
  nn _ := sum_nonneg fun y _ => P.nn _
  total := by
    have hh := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) P
    rw [Fintype.sum_prod_type,P.total] at hh
    exact hh

def rest (x : Ω) : Law (Fin n → Ω) :=
  if h : 0 < head P x then
    ⟨fun y => P (Fin.cons x y) / head P x,fun _ => div_nonneg (P.nn _) h.le,by
      rw [← sum_div]; exact div_self h.ne'⟩
  else atom (fun _ => x)

lemma cons_mass (x : Ω) (y : Fin n → Ω) :
    P (Fin.cons x y) = head P x * rest P x y := by
  rcases ((head P).nn x).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun z _ => P.nn (Fin.cons x z))).mp h.symm y (mem_univ _)
  rw [rest,dite_eq_left h]
  exact (mul_div_cancel₀ _ h.ne').symm

lemma split_mean (f : (Fin (n+1) → Ω) → ℝ) :
    P.E f = (head P).E (fun x => (rest P x).E (fun y => f (Fin.cons x y))) := by
  rw [Law.E,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Ω))
    (fun z => P z * f z), Fintype.sum_prod_type]
  simp only [Law.E,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    show P (Fin.cons x y) * f (Fin.cons x y) = _ by rw [cons_mass,mul_assoc]

lemma full_samples (hu : ∀ x, 0 < u x) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → Ω) : 0 < u.samples I z :=
  prod_pos fun _ _ => hu _

theorem split_KL (hu : ∀ x, 0 < u x) :
    P.KL (u.samples (Fin (n+1))) = (head P).KL u +
      (head P).E (fun x => (rest P x).KL (u.samples (Fin n))) := by
  rw [KL,split_mean,KL,← E_add]
  refine E_congr _ fun x hx => ?_
  rw [KL,← (rest P x).E_const (log (head P x) - log (u x)), ← E_add]
  refine E_congr _ fun y hy => ?_
  rw [cons_mass, log_mul hx.ne' hy.ne', samples_apply,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change _ - log (u x * (u.samples (Fin n)) y) = _
  rw [log_mul (hu _).ne' (full_samples u hu y).ne']
  ring

lemma condition_KL (P : Law Ω) (S : Ω → Prop) (h : 0 < P.prob S) :
    (P.condition S).KL P = -log (P.prob S) := by
  rw [KL,← (P.condition S).E_const (-log (P.prob S))]
  refine E_congr _ fun x hx => ?_
  obtain ⟨hp,hs⟩ := (P.condition_pos_iff S h x).mp hx
  rw [condition_apply _ _ h,ite_eq_left hs,log_div hp.ne' h.ne']
  ring

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Drift
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I]

structure Site (Ω : Type) [Fintype Ω] where
  u : Law Ω
  v : Ω → ℂ
  full : ∀ x, 0 < u x
  unit : ∀ x, ‖v x‖ = 1
  center : meanC u v = 0
  mgf : ∀ z : ℂ, u.E (fun x => exp (2*(z * v x).re)) ≤ exp (‖z‖^2)

lemma meanC_re (p : Law Ω) (f : Ω → ℂ) :
    (meanC p f).re = p.E (fun x => (f x).re) := by
  simp only [meanC,Complex.re_sum,Complex.re_ofReal_mul,Law.E]

lemma meanC_mult (p : Law Ω) (f : Ω → ℂ) (c : ℂ) :
    p.E (fun x => (f x * c).re) = (meanC p f * c).re := by
  rw [← meanC_re]
  simp only [meanC,sum_mul,mul_assoc]

lemma meanC_sub (p : Law Ω) (f g : Ω → ℂ) :
    meanC p (fun x => f x - g x) = meanC p f - meanC p g := by
  simp only [meanC,mul_sub,sum_sub_distrib]

lemma meanC_const (p : Law Ω) (c : ℂ) : meanC p (fun _ => c) = c := by
  simp only [meanC,← sum_mul,← Complex.ofReal_sum,p.total,Complex.ofReal_one,one_mul]

lemma Site.drift (s : Site Ω) (p : Law Ω) :
    ‖meanC p s.v‖^2 ≤ p.KL s.u := by
  let z := star (meanC p s.v)
  let f (x : Ω) := 2*(s.v x * z).re
  have ht : s.u.E (fun x => exp (f x)) ≤ exp (‖meanC p s.v‖^2) := by
    have h := s.mgf z
    rw [show ‖z‖ = _ from norm_star _] at h
    unfold f
    simp_rw [mul_comm (s.v _) z]
    exact h
  have hs (x) : 0 < s.u x * exp (f x) := mul_pos (s.full _) (exp_pos _)
  have hh := p.log_sum (fun x => s.u x * exp (f x)) (fun x => (hs x).le) (fun x _ => hs x)
  have hp : 0 < s.u.E (fun x => exp (f x)) := by
    obtain ⟨x,hx⟩ := s.u.exists_pos
    exact s.u.E_single_pos (fun _ => (exp_pos _).le) hx (exp_pos _)
  have he := hh.trans (log_le_log hp ht)
  simp only [log_mul (s.full _).ne' (exp_pos _).ne',log_exp,E_sub,E_add] at he
  have hf : p.E f = 2*‖meanC p s.v‖^2 := by
    unfold f z
    rw [E_mul_left,meanC_mult,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [hf] at he
  rw [KL,E_sub]
  linarith only [he]

lemma zero_error (p : Law Ω) (f : Ω → ℂ) (hf : meanC p f = 0) (a b : I → ℂ) :
    p.E (fun x => cnorm (a + f x • b)^2) = cnorm a^2 +
      p.E (fun x => ‖f x‖^2) * cnorm b^2 := by
  simp_rw [add_comm a,cnorm_add_sq,cnorm_smul,mul_pow,smul_dotProduct,smul_eq_mul]
  rw [E_add,E_add,E_const,E_mul_right,E_mul_left,meanC_mult,hf]
  simp only [zero_mul,Complex.zero_re,mul_zero,zero_add,add_comm]

lemma remove_mean (p : Law Ω) (f : Ω → ℂ) :
    p.E (fun x => ‖f x - meanC p f‖^2) ≤ p.E (fun x => ‖f x‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  rw [E_sub,E_add,E_const,E_mul_left,meanC_mult,Complex.mul_conj,Complex.ofReal_re]
  linarith only [Complex.normSq_nonneg (meanC p f)]

lemma Coupled.mean {p q : Law Ω} {w : Law (Ω × Ω)} (h : Coupled p q w) (v : Ω → ℂ) :
    meanC w (fun x => v x.1 - v x.2) = meanC p v - meanC q v := by
  apply Complex.ext
  · simp only [Complex.sub_re,meanC_re,E_sub,h.left (fun x => (v x).re),
      h.right (fun x => (v x).re)]
  · have he {A : Type} [Fintype A] (p : Law A) (v : A → ℂ) :
        (meanC p v).im = p.E (fun x => (v x).im) := by
      simp only [meanC,Complex.im_sum,Complex.im_ofReal_mul,Law.E]
    simp only [Complex.sub_im,he,E_sub,h.left (fun x => (v x).im),
      h.right (fun x => (v x).im)]

lemma Coupled.energy {p : Law Ω} (s : Site Ω) {w : Law (Ω × Ω)} (h : Coupled p s.u w)
    (a b : I → ℂ) :
    w.E (fun x => cnorm (a + (s.v x.1 - s.v x.2 - meanC p s.v) • b)^2) ≤
      cnorm a^2 + 8*√(p.KL s.u)*cnorm b^2 := by
  let f (x : Ω × Ω) := s.v x.1 - s.v x.2
  have he : meanC w f = meanC p s.v := by
    unfold f
    rw [h.mean,s.center,sub_zero]
  have hz : meanC w (fun x => f x - meanC p s.v) = 0 := by
    rw [meanC_sub,meanC_const,he,sub_self]
  rw [zero_error w _ hz]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [← he]
  refine (remove_mean w f).trans ?_
  have hv : w.E (fun x => ‖f x‖^2) ≤ 4*w.prob (fun x => x.1 ≠ x.2) := by
    rw [prob_E,← E_mul_left]
    refine Law.E_mono _ fun x _ => ?_
    unfold f
    split
    · have hu := norm_sub_le (s.v x.1) (s.v x.2)
      rw [s.unit,s.unit] at hu
      nlinarith only [hu,norm_nonneg (s.v x.1 - s.v x.2)]
    · next h =>
      rw [not_ne_iff.mp h,sub_self,norm_zero]
      norm_num
  linarith only [hv,h.mismatch (fun x _ => s.full x)]

lemma energy_bound {x ε τ : ℝ} (hx : 0 ≤ x) (he : 0 < ε) :
    8*√x*τ ≤ ε^2*x + 16/ε^2*τ^2 := by
  have h := sq_nonneg (ε*√x - 4/ε*τ)
  rw [sub_sq,mul_pow,sq_sqrt hx,mul_pow,div_pow] at h
  have hh : 2 * (ε*√x) * (4/ε*τ) = 8*√x*τ := by field_simp; ring
  rw [hh] at h
  linarith only [h]

end LogRank.TangentArity.Transport
end
