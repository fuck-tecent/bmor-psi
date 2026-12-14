import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KloostermanSum
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilBoxCore
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41

section
namespace DiAdditiveResearch.Signed

noncomputable def signedKl (c : ℕ) [NeZero c] (m n : ℤ) : ℂ :=
  ∑ u : (ZMod c)ˣ, DISoft.klPsi c
    (m * ((((u⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℤ) + n * (((u : ZMod c).val : ℕ) : ℤ))

end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex HeathBrown1979 Erdos287.KuznetsovRadial Erdos287.MaassPoincare
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 950000 in
theorem poisson_kl_signed (q : ℕ) [NeZero q] (A B : ℤ) :
    HeathBrown1979.kloostermanSum q A B = signedKl q B A := by
  unfold HeathBrown1979.kloostermanSum signedKl
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold eC DISoft.klPsi
  congr 1
  push_cast
  ring

set_option maxHeartbeats 950000 in
theorem conjugate_signedKl (q : ℕ) [NeZero q] (A B : ℤ) :
    conj (signedKl q A B) = signedKl q (-A) (-B) := by
  unfold signedKl
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he (j : ℤ) : conj (DISoft.klPsi q j) = DISoft.klPsi q (-j) := by
    unfold DISoft.klPsi
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul,map_ofNat,map_div₀,map_intCast,map_natCast,Complex.conj_ofReal,Complex.conj_I,Int.cast_neg]
    ring
  rw [he]
  congr 1
  ring

set_option maxHeartbeats 950000 in
theorem signedKl_swap (q : ℕ) [NeZero q] (A B : ℤ) :
    signedKl q A B = signedKl q B A := by
  unfold signedKl
  apply Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ)
  intro u
  simp [add_comm]

set_option maxHeartbeats 950000 in
/-- Before any absolute values, the Fourier term in the published double
Poisson formula carries precisely the conjugated signed sum in our sieve.
The fixed shift contributes the integer d=h/g to the inverse slot. -/
theorem poisson_term_signed (q d : ℕ) [NeZero q] (F : ℝ → ℝ → ℂ) (c P Q : ℝ)
    {k : ℤ} (hk : k ≠ 0) (l : ℤ) :
    weilBoxFourierTerm q d F c P Q (k,l) =
      conj (signedKl q (k*(d:ℤ)) l) * weilBoxKernel F c (P*k) (Q*l) := by
  simp only [weilBoxFourierTerm,hk,ite_false]
  rw [conjugate_signedKl,poisson_kl_signed,neg_mul]



set_option maxHeartbeats 950000 in
theorem fixed_shift_physical_phase {x : ℝ} (hx : 0 ≤ x) {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (q : Erdos287.MaassPoincare.Modulus 1) (k l : ℤ) :
    Real.sqrt (x/((g:ℝ)*d))*ordinaryPhysicalArgument l (k*(d:ℤ)) q =
      4*Real.pi*Real.sqrt ((k.natAbs:ℝ)*l.natAbs*x/g)/q.val := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  unfold ordinaryPhysicalArgument
  rw [Int.natAbs_mul]
  simp only [Int.natAbs_natCast,Nat.cast_mul]
  have hr : Real.sqrt (x/((g:ℝ)*d))*Real.sqrt ((l.natAbs:ℝ)*((k.natAbs:ℝ)*(d:ℝ))) =
      Real.sqrt ((k.natAbs:ℝ)*l.natAbs*x/g) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hd'.ne',show (g:ℝ) ≠ 0 by positivity]
  linear_combination (norm := ring_nf) ((4*Real.pi)/(q.val:ℝ))*hr
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Stationary
open Real
noncomputable section

def rad (y : ℝ) := Real.sqrt (y^2 + 4)
def root (y : ℝ) := (y + rad y)/2
def radius (r₀ y : ℝ) := r₀ * (root y)^2
def ordinate (r₀ r : ℝ) := Real.sqrt (r/r₀) - (Real.sqrt (r/r₀))⁻¹

theorem rad_pos (y : ℝ) : 0 < rad y := Real.sqrt_pos.mpr (by positivity)
theorem rad_sq (y : ℝ) : rad y ^ 2 = y^2 + 4 := Real.sq_sqrt (by positivity)
theorem root_pos (y : ℝ) : 0 < root y := by
  have hr := rad_pos y
  have he := rad_sq y
  have hh : -y < rad y := by nlinarith [sq_nonneg (rad y + y)]
  unfold root
  linarith
theorem root_quad (y : ℝ) : (root y)^2-y*root y=1 := by
  unfold root
  nlinarith only [rad_sq y]
theorem root_sub_inv (y : ℝ) : root y - (root y)⁻¹ = y := by
  field_simp [(root_pos y).ne']
  nlinarith only [root_quad y]
theorem radius_pos {r₀ : ℝ} (hr : 0 < r₀) (y : ℝ) : 0 < radius r₀ y := by
  exact mul_pos hr (sq_pos_of_pos (root_pos y))
theorem radius_ordinate {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    radius r₀ (ordinate r₀ r) = r := by
  let t := Real.sqrt (r/r₀)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hr hr₀)
  have ht2 : t^2 = r/r₀ := Real.sq_sqrt (div_pos hr hr₀).le
  have he : (t + t⁻¹)^2 = (t-t⁻¹)^2+4 := by field_simp [ht.ne']; ring
  have hs : rad (ordinate r₀ r) = t+t⁻¹ := by
    change Real.sqrt ((t-t⁻¹)^2+4) = _
    rw [← he,Real.sqrt_sq (by positivity)]
  have hh : root (ordinate r₀ r) = t := by
    unfold root; rw [hs]; change ((t-t⁻¹)+(t+t⁻¹))/2 = t; ring
  unfold radius
  rw [hh,ht2]
  field_simp

theorem rad_hasDerivAt (y : ℝ) : HasDerivAt rad (y/rad y) y := by
  have he := ((hasDerivAt_pow 2 y).add_const 4).sqrt (by positivity)
  change HasDerivAt rad _ y at he
  convert he using 1 <;> norm_num [rad] <;> field_simp <;> ring
theorem radius_hasDerivAt (r₀ y : ℝ) :
    HasDerivAt (radius r₀) (2 * radius r₀ y / rad y) y := by
  have ht : HasDerivAt root (root y/rad y) y := by
    have he := ((hasDerivAt_id y).add (rad_hasDerivAt y)).div_const 2
    change HasDerivAt root ((1 + y / rad y) / 2) y at he
    convert he using 1
    unfold root; field_simp [(rad_pos y).ne']; ring
  have he := (ht.pow 2).const_mul r₀
  change HasDerivAt (radius r₀) _ y at he
  convert he using 1 <;> norm_num [radius] <;> ring

/-- Exact real normal form for both signs of the reciprocal-linear phase.
The signed stationary scale is λ, and r₀ is its positive critical point. -/
theorem phase_in_chart {r₀ : ℝ} (hr : 0 < r₀) (lam y : ℝ) :
    (lam*r₀)/radius r₀ y + (lam/r₀)*radius r₀ y = 2*lam + lam*y^2 := by
  have he := congrArg (fun z : ℝ => z^2) (root_sub_inv y)
  change (root y - (root y)⁻¹)^2 = y^2 at he
  rw [← he]
  unfold radius
  field_simp [hr.ne',(root_pos y).ne']
  <;> ring

end
end DiAdditiveResearch.Stationary
end
