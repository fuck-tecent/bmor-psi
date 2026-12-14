import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part054

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped Topology ContDiff ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
theorem joint_window_congr {τ : ℝ} (hτ : 0 < τ) (v : ℝ) (J M : Finset ℤ) (c d : ℤ → ℂ)
    (hJ : ∀ n ∈ J,0 < n) (hM : ∀ m ∈ M,m < 0) {F G : ℕ → ℕ → ℝ → ℂ}
    (eq : ∀ n ∈ J,∀ m ∈ M, F n.natAbs m.natAbs=G n.natAbs m.natAbs) :
    jointModulatedSum hτ v J M c d hJ hM F = jointModulatedSum hτ v J M c d hJ hM G := by
  unfold jointModulatedSum
  apply Finset.sum_congr rfl;intro m _
  apply congrArg (fun z : ℂ => conj (d m)*z)
  apply Finset.sum_congr rfl;intro n _
  rw [eq n n.2 m m.2]

set_option maxHeartbeats 650000 in
def arithmeticRectangle (W : ℝ → ℂ) (h g i : ℕ) (M R x : ℝ) (flip : Bool) (U B : Finset ℕ) :=
  ∑ u ∈ U,frequencyCoeff flip u * ∑ b ∈ B,∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    (radialWeight i a:ℂ)*modeAt W h g a (orientedK flip u) (orientedL flip b) R x

set_option maxHeartbeats 650000 in
theorem arithmetic_rectangle_smooth_spectral (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g i : ℕ)
    {M R x H K : ℝ} (hM : 0 < M) (hx : x ∈ Icc (M/2) (4*M)) (hR : 0 < R)
    (hH : 0 < H) (hK : 0 < K) (hg : 0 < g) (hd : 0 < h/g) (U B : Finset ℕ)
    (hu : ∀ u ∈ U,0 < u) (hb : ∀ b ∈ B,0 < b) (flip : Bool)
    (hU : ∀ u ∈ U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2)) (hB : ∀ b ∈ B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) :
    let d := h/g
    let τ := 2*Real.pi*Real.sqrt ((d:ℝ)*H*K)/(2:ℝ)^i
    let v := orientation flip *Real.sqrt (x/((g:ℝ)*d))
    let p := Real.sqrt (H*x/((g:ℝ)*K))/R
    let F := smoothBoxWindow W h g i R x p (v*τ/2)
    arithmeticRectangle W h g i M R x flip U B =
      jointModulatedSum (τ:=τ) (by dsimp [τ,d];positivity) v (transverseIndices B) (spectralIndices d U)
        (fun _ => 1) (fun m => conj (frequencyCoeff flip (m.natAbs/d))) (transverseIndices_pos hb) (spectralIndices_neg hd hu)
        (fun n m t => F ((n:ℝ)/K) ((m:ℝ)/((d:ℝ)*H)) (t/τ)) := by
  have eq := original_frequency_rectangle W hW h g i hM hx hR hH hK hg hd U B hu hb flip
    (fun u hu' => ⟨(hU u hu').1,by linarith [(hU u hu').2]⟩)
    (fun b hb' => ⟨(hB b hb').1,by linarith [(hB b hb').2]⟩)
  apply eq.trans
  apply joint_window_congr
  intro n hn m hm
  obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hm
  funext t
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,Nat.mul_div_cancel _ hd,Nat.cast_mul]
  have hd' : ((h/g:ℕ):ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (u:ℝ)*(h/g:ℕ)/(((h/g:ℕ):ℝ)*H) = (u:ℝ)/H by field_simp]
  exact (smoothBoxWindow_on_band W h g i u b (by linarith [hx.1] : 0 ≤ x) hH hK hg (hb b hb') (hU u hu') (hB b hb')).symm
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
noncomputable section

/-- A sub-band meeting the stationary set has a uniformly compact radial
parameter, even after extending the two normalized frequency coordinates. -/
theorem stationary_band_radius {M Δ T x H K : ℝ} {g i j : ℕ} {k l : ℤ}
    (hm : 0 < M) (hx : x ∈ Icc (M/2) (4*M)) (hg : 0 < g) (hH : 0 < H) (hK : 0 < K)
    (u₁ : H ≤ |(k:ℝ)|) (u₂ : |(k:ℝ)| ≤ 2*H) (b₁ : K ≤ |(l:ℝ)|) (b₂ : |(l:ℝ)| ≤ 2*K)
    (hs : retainedMode M Δ T g (i,j) k l) (α β : ℝ) :
    let p := Real.sqrt (H*x/((g:ℝ)*K))/(2:ℝ)^j
    p*Real.sqrt (boundedCoordinate β/boundedCoordinate α) ∈ Icc (1/32:ℝ) 32 := by
  let R := (2:ℝ)^j
  let p := Real.sqrt (H*x/((g:ℝ)*K))/R
  have hr : 0 < R := by dsimp only [R];positivity
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hx' : 0 < x := by linarith [hx.1]
  have h₁ : |(l:ℝ)| *g*R^2 ≤ 64*|(k:ℝ)| *M := (lt_of_not_ge (fun he => hs.1.2 (Or.inr (Or.inl he)))).le
  have h₂ : |(k:ℝ)| *M ≤ 18*|(l:ℝ)| *g*R^2 := (lt_of_not_ge (fun he => hs.1.2 (Or.inr (Or.inr he)))).le
  have hbnd : K*g*R^2 ≤ 256*(H*x) := by
    nlinarith only [h₁,mul_le_mul_of_nonneg_right b₁ (show 0 ≤ (g:ℝ)*R^2 by positivity),
      mul_le_mul_of_nonneg_right u₂ hm.le,mul_le_mul_of_nonneg_left hx.1 hH.le]
  have hubnd : H*x ≤ 144*(K*g*R^2) := by
    nlinarith only [h₂,mul_le_mul_of_nonneg_right u₁ hm.le,
      mul_le_mul_of_nonneg_right b₂ (show 0 ≤ (g:ℝ)*R^2 by positivity),mul_le_mul_of_nonneg_left hx.2 hH.le]
  have he : p^2*(K*g*R^2) = H*x := by
    dsimp only [p];rw [div_pow,Real.sq_sqrt (by positivity)];field_simp <;> ring
  have pp : 0 ≤ p := by dsimp only [p];positivity
  have pos : 0 < K*g*R^2 := by positivity
  have plo : 1/16 ≤ p := by
    apply le_of_sq_le_sq _ pp;apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [hbnd,he]
  have phi : p ≤ 12 := by
    apply le_of_sq_le_sq _ (by norm_num);apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [hubnd,he]
  have a := boundedCoordinate_range α
  have b := boundedCoordinate_range β
  have apos : 0 < boundedCoordinate α := by linarith [a.1]
  have ratioL : 1/2 ≤ Real.sqrt (boundedCoordinate β/boundedCoordinate α) := by
    apply Real.le_sqrt_of_sq_le;apply (le_div_iff₀ apos).mpr;linarith [a.2,b.1]
  have ratioU : Real.sqrt (boundedCoordinate β/boundedCoordinate α) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr;refine ⟨by norm_num,(div_le_iff₀ apos).mpr ?_⟩;linarith [a.1,b.2]
  refine ⟨?_,?_⟩
  · nlinarith only [mul_le_mul plo ratioL (by norm_num : (0:ℝ) ≤ 1/2) pp]
  · nlinarith only [mul_le_mul phi ratioU (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 12)]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Stationary
open Set Real MeasureTheory Complex Filter
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 600000 in
theorem wide_radius_edges {r₀ : ℝ} (hl : 1/64 ≤ r₀) (hh : r₀ ≤ 64) :
    radius r₀ (-31) < 1/2 ∧ 4 < radius r₀ 31 := by
  have ht := root_pos (-31)
  have h1 := root_quad (-31)
  have hm : root (-31) ≤ 1/31 := by nlinarith [sq_nonneg (root (-31))]
  have hp := root_pos 31
  have h2 := root_sub_inv 31
  have ht2 : 31 ≤ root 31 := by linarith [inv_pos.mpr hp]
  constructor
  · unfold radius
    have h := mul_le_mul_of_nonneg_right hh (sq_nonneg (root (-31)))
    nlinarith only [h, pow_le_pow_left₀ ht.le hm 2]
  · unfold radius
    have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (root 31))
    nlinarith only [h, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 31) ht2 2]

set_option maxHeartbeats 600000 in
theorem profile_extended_interval {r₀ a b : ℝ} (hl : 1/64 ≤ r₀) (hh : r₀ ≤ 64) (ha : a ≤ -31) (hb : 31 ≤ b)
    {w : ℝ → ℂ} (hw : Continuous w) (hs : ∀ r ∉ Ioo (1/2:ℝ) 4, w r = 0) (v : ℝ) :
    quadraticProfile w r₀ v = moment a b v 0 (chartWeight w r₀) := by
  let L := ordinate r₀ (1/2)
  let H := ordinate r₀ 4
  have hr : 0 < r₀ := by linarith
  have hm := radius_strict hr
  have hlr : radius r₀ L = 1/2 := radius_ordinate hr (by norm_num)
  have hhr : radius r₀ H = 4 := radius_ordinate hr (by norm_num)
  have he := wide_radius_edges hl hh
  have hL : a ≤ L := by
    have hh : -31 < L := hm.lt_iff_lt.mp (hlr ▸ he.1)
    linarith
  have hH : H ≤ b := by
    have hh : H < 31 := hm.lt_iff_lt.mp (hhr ▸ he.2)
    linarith
  let G (y : ℝ) := chartWeight w r₀ y * wave v y
  have hg : Continuous G := ((continuous_const.div rad_smooth.continuous fun y => (rad_pos y).ne').smul
    (hw.comp (radius_smooth r₀).continuous)).mul
    (continuous_iff_continuousAt.mpr fun y => (wave_hasDerivAt v y).continuousAt)
  have hleft : (∫ y in a..L, G y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    rw [uIoc_of_le hL] at hy
    have h := (hm.monotone hy.2).trans_eq hlr
    simp [G,chartWeight,hs _ (fun h' => not_lt_of_ge h h'.1)]
  have hright : (∫ y in H..b, G y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    rw [uIoc_of_le hH] at hy
    have h := hhr ▸ (hm.monotone hy.1.le)
    simp [G,chartWeight,hs _ (fun h' => not_lt_of_ge h h'.2)]
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hg.intervalIntegrable a L) (hg.intervalIntegrable L H)
  have hsum' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hg.intervalIntegrable a H) (hg.intervalIntegrable H b)
  rw [hleft,zero_add] at hsum
  rw [hright,add_zero] at hsum'
  simpa only [quadraticProfile,moment,Nat.mul_zero,pow_zero,one_mul,G,L,H,chartWeight,wave] using hsum.trans hsum'

set_option maxHeartbeats 600000 in
def scaledChart (w : ℝ → ℂ) (r c y : ℝ) : ℂ := ((c⁻¹:ℝ):ℂ)*chartWeight w r (y/c)

set_option maxHeartbeats 600000 in
/-- Rescaling the quadratic variable removes all spectral-time dependence
from the exponential before differentiating the amplitude. -/
theorem profile_constant_phase {w : ℝ → ℂ} (hw : Continuous w) (hs : ∀ t ∉ Ioo (1/2:ℝ) 4,w t=0)
    {r c : ℝ} (hr : r ∈ Icc (1/64:ℝ) 64) (hc : 0 < c) (hc' : c ≤ 4) (V : ℝ) :
    quadraticProfile w r (V*c^2) = moment (-128) 128 V 0 (scaledChart w r c) := by
  have hL : -128/c ≤ -31 := (div_le_iff₀ hc).mpr (by linarith)
  have hH : 31 ≤ 128/c := (le_div_iff₀ hc).mpr (by linarith)
  rw [profile_extended_interval hr.1 hr.2 hL hH hw hs]
  let G (y : ℝ) := scaledChart w r c y*wave V y
  have eq := intervalIntegral.smul_integral_comp_mul_left (f:=G) (a:=-128/c) (b:=128/c) c
  simp only [Complex.real_smul,show c*(-128/c)= -128 by field_simp,show c*(128/c)=128 by field_simp] at eq
  unfold moment
  simp only [Nat.mul_zero,pow_zero,one_mul]
  change _ = ∫ y in (-128:ℝ)..128,G y
  rw [← eq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro y _
  dsimp only [G,scaledChart,wave]
  rw [mul_div_cancel_left₀ y hc.ne',show V*c^2*y^2=V*(c*y)^2 by ring,Complex.ofReal_inv]
  field_simp [show (c:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hc.ne'] <;> ring
end
end DiAdditiveResearch.Stationary
end
