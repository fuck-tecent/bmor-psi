import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part013

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 650000 in
def radialDual (W : ℝ → ℂ) (h g a : ℕ) (k : ℤ) (R x : ℝ) : ℂ :=
  if ha : a = 0 then 0 else
  letI : NeZero a := ⟨ha⟩
  (((a:ℝ)⁻¹:ℝ):ℂ) * ∑' l : ℤ, conj (DiAdditiveResearch.Signed.signedKl a (k*((h/g:ℕ):ℤ)) l) *
    ∫ r in R/2..4*R, radialBoundary W h g a R x r *
      eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ))

set_option maxHeartbeats 650000 in
/-- Second Poisson summation on the original finite primitive radial range.
The hard upper divisor cutoff can be removed because the true arithmetic
weight and its derivative vanish past it. -/
theorem original_radial_completion {M R x : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hx : x ∈ Icc (M/2) (4*M)) (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W)
    (h g a : ℕ) (hg : 0 < g) (ha : 0 < a) (k : ℤ) :
    (∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
      eC (-(k:ℝ)*((h/g:ℕ):ℝ)*((r:ZMod a)⁻¹).val/a) *
      ((radialTest ((r:ℝ)/R) * deriv (weilAPKernel W 0 h g a r) x) *
      eC (-((k:ℝ)*x/weilAPModulus g a r)))) = radialDual W h g a k R x := by
  letI : NeZero a := ⟨ha.ne'⟩
  let I := (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a)
  let J := (Finset.Icc ⌈R/2⌉₊ ⌊4*R⌋₊).filter (fun r => r.Coprime a)
  let u := -(k:ℝ)*x/((g:ℝ)*a)
  let f (r : ℕ) := eC (((-k*((h/g:ℕ):ℤ):ℤ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/(a:ℝ)) *
    (radialBoundary W h g a R x r * eC (u/(r:ℝ)))
  have hmain := boundary_completion a (h/g) k u (lo:=R/2) (hi:=4*R) (by linarith) (by linarith)
    (radialBoundary W h g a R x) ((radialBoundary_smooth ..).of_le (by decide)) (fun r hr => radialBoundary_support W h g a hR hr)
  have swap : ∑ r ∈ I, f r = ∑ r ∈ J, f r := by
    calc _ = ∑ r ∈ I ∩ J, f r := by
             symm
             apply Finset.sum_subset Finset.inter_subset_left
             intro r hr hn
             have hc := (Finset.mem_filter.mp hr).2
             have hbad : (r:ℝ) ∉ Icc (R/2) (4*R) := by
               intro H
               exact hn (Finset.mem_inter.mpr ⟨hr,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                 ⟨Nat.ceil_le.mpr H.1,(Nat.le_floor_iff (by positivity : 0 ≤ 4*R)).mpr H.2⟩,hc⟩⟩)
             simp [f,radialBoundary_support W h g a hR hbad]
         _ = _ := by
             apply Finset.sum_subset Finset.inter_subset_right
             intro r hr hn
             obtain ⟨hr',hc⟩ := Finset.mem_filter.mp hr
             have hleft := Nat.ceil_le.mp (Finset.mem_Icc.mp hr').1
             have hrpos : 1 ≤ r := by
               by_contra! hb
               have he : r = 0 := by omega
               rw [he,Nat.cast_zero] at hleft
               linarith
             have hbad : weilDivisorLimit M h g < r := by
               by_contra! H
               exact hn (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrpos,H⟩,hc⟩,hr⟩)
             simp [f,radialBoundary_beyond_limit hM hR hx W hW h g a r hg ha hbad]
  have hd : ∑ r ∈ J, f r = radialDual W h g a k R x := by
    unfold radialDual
    rw [dif_neg ha.ne']
    exact hmain
  rw [← hd,← swap]
  apply Finset.sum_congr rfl
  intro r hr
  have hr0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hx0 : 0 < x := by linarith [hx.1]
  rw [radialBoundary_at_nat hR hx0 W hW h g a r hg ha hr0]
  have he : -((k:ℝ)*x/weilAPModulus g a r) = u/(r:ℝ) := by
    unfold u weilAPModulus
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [f,he,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 MeasureTheory DiAdditiveResearch
open scoped ContDiff Topology
noncomputable section

open private HeathBrown1979.wmKernel_smooth from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain in
set_option maxHeartbeats 800000 in
theorem integrated_radial_completion {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W)
    (hs : ∀ x ∉ Icc (M/2) (4*M), W x = 0) (hL : W (M/2) = 0) (hU : W (4*M) = 0)
    (h g a : ℕ) (hg : g ∣ h) (hg0 : 0 < g) (ha : 0 < a) (k : ℤ) (hk : k ≠ 0) :
    (∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
      radialTest ((r:ℝ)/R) * (((weilAPModulus g a r:ℂ)⁻¹) * weilAPFourierTerm h g a r M 0 W k)) =
      (2*(Real.pi:ℂ)*Complex.I*k)⁻¹ * ∫ x in (M/2)..(4*M), radialDual W h g a k R x := by
  let S := (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a)
  let E (r : ℕ) := eC (-(k:ℝ)*((h/g:ℕ):ℝ)*((r:ZMod a)⁻¹).val/a)
  let A (r : ℕ) (x : ℝ) := E r * ((radialTest ((r:ℝ)/R) * deriv (weilAPKernel W 0 h g a r) x) *
      eC (-((k:ℝ)*x/weilAPModulus g a r)))
  let D := 2*(Real.pi:ℂ)*Complex.I*k
  have hW1 := hW.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hA (r : ℕ) (hr : r ∈ S) : IntervalIntegrable (A r) volume (M/2) (4*M) := by
    have hr0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hK := (HeathBrown1979.wmKernel_smooth (h:=h) (γ:=0) hM hg0 ha hr0 hW hs).continuous_deriv (by norm_num)
    have he : Continuous (fun x : ℝ => eC (-((k:ℝ)*x/weilAPModulus g a r))) := by unfold eC; fun_prop
    exact (continuous_const.mul ((continuous_const.mul hK).mul he)).intervalIntegrable _ _
  have heq (r : ℕ) (hr : r ∈ S) :
      radialTest ((r:ℝ)/R)*(((weilAPModulus g a r:ℂ)⁻¹)*weilAPFourierTerm h g a r M 0 W k) =
      D⁻¹*∫ x in (M/2)..(4*M), A r x := by
    obtain ⟨hr',hc⟩ := Finset.mem_filter.mp hr
    have hr0 := (Finset.mem_Icc.mp hr').1
    rw [nonzero_progression_boundary hg hc hg0 ha hr0 hM 0 W hW hs hL hU k hk]
    have hI : (∫ x in (M/2)..(4*M), A r x) =
        (E r*radialTest ((r:ℝ)/R))*∫ x in (M/2)..(4*M), deriv (weilAPKernel W 0 h g a r) x *
          eC (-((k:ℝ)*x/weilAPModulus g a r)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [A]
      ring
    rw [hI]
    dsimp only [E,D]
    rw [div_eq_mul_inv]
    ring
  change (∑ r ∈ S, _) = _
  rw [Finset.sum_congr rfl heq,← Finset.mul_sum,← intervalIntegral.integral_finsetSum hA]
  apply congrArg (fun z : ℂ => D⁻¹*z)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith : M/2 ≤ 4*M)] at hx
  exact original_radial_completion hM hR hx W hW1 h g a hg0 ha k
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 MeasureTheory
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 700000 in
def boxFrequencies (H : ℝ) := (Finset.Icc (-⌊H⌋) ⌊H⌋).erase (0:ℤ)
set_option maxHeartbeats 700000 in
def dualBoxSum (h : ℕ) (M Δ η : ℝ) (W : ℝ → ℂ) : ℂ :=
  4 * ∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    (radialWeight s.1 a:ℂ) * ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
      (2*(Real.pi:ℂ)*Complex.I*k)⁻¹ * ∫ x in (M/2)..(4*M), radialDual W h g a k (2^s.2) x

set_option maxHeartbeats 700000 in
/-- Complete the second Poisson step in all arithmetic boxes of the original
shifted divisor correlation, using a cutoff independent of the running radius. -/
theorem smoothBoxSum_eq_dualBoxSum {M Δ η : ℝ} (hM : 0 < M) (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W)
    (hs : ∀ x ∉ Icc (M/2) (4*M), W x = 0) (hL : W (M/2) = 0) (hU : W (4*M) = 0) (h : ℕ) :
    smoothBoxSum h M Δ η W = dualBoxSum h M Δ η W := by
  unfold smoothBoxSum dualBoxSum
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a ha
  let R : ℝ := 2^s.2
  let S := (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a)
  let K := boxFrequencies (gridCutoff M Δ η g s)
  let F (r : ℕ) (k : ℤ) := radialTest ((r:ℝ)/R) *
    (((weilAPModulus g a r:ℂ)⁻¹)*weilAPFourierTerm h g a r M 0 W k)
  have hterm (r : ℕ) : (gridWeight s a r:ℂ)*finiteBoxMode h g a r M W (gridCutoff M Δ η g s) =
      (radialWeight s.1 a:ℂ)*∑ k ∈ K, F r k := by
    unfold finiteBoxMode gridWeight
    rw [Complex.ofReal_mul]
    dsimp only [F]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    change _ = (radialWeight s.1 a:ℂ)*((radialWeight s.2 r:ℂ) * ((weilAPModulus g a r:ℂ)⁻¹ * _))
    dsimp only [K,boxFrequencies]
    push_cast
    ring
  change (∑ r ∈ S, _) = _
  rw [Finset.sum_congr rfl (fun r _ => hterm r),← Finset.mul_sum]
  apply congrArg (fun z : ℂ => (radialWeight s.1 a:ℂ)*z)
  rw [Finset.sum_comm (s:=S) (t:=K)]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact integrated_radial_completion hM (by positivity : 0 < (2:ℝ)^s.2) W hW hs hL hU h g a
    (Nat.dvd_of_mem_divisors hg) (Nat.pos_of_mem_divisors hg) (Finset.mem_Icc.mp ha).1 k (Finset.mem_erase.mp hk).1
end
end DiAdditiveResearch.Arithmetic
end
