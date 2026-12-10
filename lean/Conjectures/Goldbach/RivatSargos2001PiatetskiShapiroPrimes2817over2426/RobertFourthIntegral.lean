import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertBoxEnergy

namespace RivatSargos2001
open Finset
noncomputable section

private theorem bin_dist_le_aux {u a b : ℕ} (hu : 0 < u) (hab : a ≤ b) :
    u*Nat.dist (a/u) (b/u) ≤ Nat.dist a b+u := by
  have h1 := Nat.mod_add_div a u
  have h2 := Nat.mod_add_div b u
  have ha := Nat.mod_lt a hu
  have hq : a/u ≤ b/u := Nat.div_le_div_right hab
  rw [Nat.dist_eq_sub_of_le hq,Nat.dist_eq_sub_of_le hab,Nat.mul_sub]
  have hm := Nat.mul_le_mul_left u hq
  omega

private theorem bin_dist_le {u : ℕ} (hu : 0 < u) (a b : ℕ) :
    u*Nat.dist (a/u) (b/u) ≤ Nat.dist a b+u := by
  rcases le_total a b with h | h
  · exact bin_dist_le_aux hu h
  · rw [Nat.dist_comm (a/u),Nat.dist_comm a]
    exact bin_dist_le_aux hu h

private theorem dist_real (a b : ℕ) : (Nat.dist a b:ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- Integrating one frequency over a width at least the inverse bin size
    gives an inverse-distance weight for the bins of its two endpoints. -/
theorem rs_kernel_cell_bound {L : ℝ} {u : ℕ} (hu : 0 < u) (hL : 0 < L) (hscale : 1 ≤ L*u)
    (a b : ℕ) : ‖quarticKernel L ((a:ℤ)-b)‖ ≤ 3*L*rsCellWeight (a/u) (b/u) := by
  let z := (a:ℤ)-b
  let V := ‖quarticKernel L z‖
  let k := Nat.dist a b
  let d := Nat.dist (a/u) (b/u)
  have hv := quarticKernel_norm_le hL.le z
  have hr : (k:ℝ) = |(z:ℝ)| := by dsimp [k,z]; push_cast; exact dist_real a b
  have hlen : V ≤ L := by
    dsimp only [V]
    apply hv.trans
    unfold quarticKernelBound
    split <;> simp
  have hfreq : V*(k:ℝ) ≤ 1 := by
    rw [hr]
    rcases eq_or_ne z 0 with h | h
    · simp [h]
    · have hz : 0 < |(z:ℝ)| := abs_pos.mpr (by exact_mod_cast h)
      have hk : V ≤ 1/(Real.pi*|(z:ℝ)|) := by
        exact hv.trans (by simp only [quarticKernelBound,h,ite_false]; exact min_le_right _ _)
      have hpi : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
      have hd := mul_le_mul_of_nonneg_right hpi hz.le
      have hrat : 1/(Real.pi*|(z:ℝ)|) ≤ 1/|(z:ℝ)| := by
        exact one_div_le_one_div_of_le hz (by simpa only [one_mul] using hd)
      exact (le_div_iff₀ hz).mp (hk.trans hrat)
  have hgap : (u:ℝ)*d ≤ (k:ℝ)+u := by exact_mod_cast bin_dist_le hu a b
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  change V ≤ 3*L*(1/((d:ℝ)+1))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hu').mp
  have h1 := mul_le_mul_of_nonneg_left hgap (norm_nonneg (quarticKernel L z))
  have h2 := mul_le_mul_of_nonneg_right hlen hu'.le
  change V*((u:ℝ)*d) ≤ V*((k:ℝ)+u) at h1
  nlinarith only [h1,h2,hfreq,hscale]

end
end RivatSargos2001

namespace RivatSargos2001
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

private theorem phase_sum₂ (x y : ℝ) : typeIPhase (x+y)=typeIPhase x*typeIPhase y := by
  unfold typeIPhase
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem phase_diff₂ (x y : ℝ) : typeIPhase x*conj (typeIPhase y)=typeIPhase (x-y) := by
  unfold typeIPhase
  rw [← Complex.exp_conj,← Complex.exp_add]; congr 1
  push_cast; simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]; ring

set_option maxHeartbeats 700000 in
/-- Integrate two independent Fourier coordinates on a nonperiodic rectangle.
    Each coordinate yields the exact integral kernel of its frequency difference. -/
theorem rs_two_frequency_energy {ι : Type*} (S : Finset ι) (a b : ι → ℕ) (z : ι → ℂ)
    (D L : ℝ) :
    ((∫ x : ℝ in 0..D, ∫ y : ℝ in 0..L,
      ‖∑ p ∈ S, z p*typeIPhase ((a p:ℝ)*x+(b p:ℝ)*y)‖^2 : ℝ):ℂ) =
    ∑ p ∈ S, ∑ q ∈ S, (z p*conj (z q))*
      quarticKernel D ((a p:ℤ)-a q)*quarticKernel L ((b p:ℤ)-b q) := by
  let T := S ×ˢ S
  let A (v : ι × ι) : ℤ := (a v.1:ℤ)-a v.2
  let B (v : ι × ι) : ℤ := (b v.1:ℤ)-b v.2
  let C (v : ι × ι) := z v.1*conj (z v.2)
  have hp (x y : ℝ) : ((‖∑ p ∈ S, z p*typeIPhase ((a p:ℝ)*x+(b p:ℝ)*y)‖^2:ℝ):ℂ) =
      ∑ v ∈ T, (C v*typeIPhase ((A v:ℝ)*x))*typeIPhase ((B v:ℝ)*y) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm,map_sum,sum_mul_sum]
    simp only [T,sum_product]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    dsimp only [A,B,C]
    simp only [map_mul]
    rw [show ∀ (u v r t : ℂ), u*v*(r*t)=(u*r)*(v*t) by intros; ring,
      phase_diff₂,mul_assoc (z p*conj (z q)),← phase_sum₂]
    congr 2
    push_cast
    ring
  have inner (x : ℝ) : (∫ y : ℝ in 0..L, ∑ v ∈ T, (C v*typeIPhase ((A v:ℝ)*x))*typeIPhase ((B v:ℝ)*y)) =
      ∑ v ∈ T, (C v*typeIPhase ((A v:ℝ)*x))*quarticKernel L (B v) := by
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun v _ => intervalIntegral.integral_const_mul _ _
    · intro v _; apply Continuous.intervalIntegrable; unfold typeIPhase; fun_prop
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [← intervalIntegral.integral_ofReal,hp,inner]
  have hc (v : ι × ι) : Continuous (fun x : ℝ =>
      (C v*typeIPhase ((A v:ℝ)*x))*quarticKernel L (B v)) := by unfold typeIPhase; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun v _ => (hc v).intervalIntegrable 0 D)]
  simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,T,sum_product]
  rfl

/-- Kernel decay together with the finite box interaction controls every
    rectangular second moment by the collision count in its two frequency bins. -/
theorem rs_two_frequency_bound {ι : Type*} (S : Finset ι) (a b : ι → ℕ) (z : ι → ℂ)
    (hz : ∀ p ∈ S, ‖z p‖ ≤ 1) {D L : ℝ} {u v J : ℕ} (hD : 0 < D) (hL : 0 < L)
    (hu : 0 < u) (hv : 0 < v) (hDu : 1 ≤ D*u) (hLv : 1 ≤ L*v)
    (hJ : ∀ p ∈ S, a p/u < J ∧ b p/v < J) :
    (∫ x : ℝ in 0..D, ∫ y : ℝ in 0..L, ‖∑ p ∈ S, z p*typeIPhase ((a p:ℝ)*x+(b p:ℝ)*y)‖^2) ≤
      9*D*L*(2*(1+Real.log J))^2*
      ∑ p ∈ S, (#(S.filter (fun q => (a q/u,b q/v)=(a p/u,b p/v))):ℝ) := by
  classical
  let box (p : ι) := (a p/u,b p/v)
  let T := range J ×ˢ range J
  let W (i j : ℕ × ℕ) := rsCellWeight i.1 j.1*rsCellWeight i.2 j.2
  have hw (i j : ℕ × ℕ) : 0 ≤ W i j := by dsimp [W,rsCellWeight]; positivity
  have hs (i j : ℕ × ℕ) : W i j = W j i := by dsimp [W,rsCellWeight]; rw [Nat.dist_comm i.1,Nat.dist_comm i.2]
  have hb (p : ι) (hp : p ∈ S) : box p ∈ T := mem_product.mpr
    ⟨mem_range.mpr (hJ p hp).1,mem_range.mpr (hJ p hp).2⟩
  have hh := rs_box_interaction S T box hb W hw hs (fun _ hi => rs_cell_weight_rectangle hi)
  let V := ∫ x : ℝ in 0..D, ∫ y : ℝ in 0..L, ‖∑ p ∈ S, z p*typeIPhase ((a p:ℝ)*x+(b p:ℝ)*y)‖^2
  have hpos : 0 ≤ V := intervalIntegral.integral_nonneg hD.le fun _ _ => intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have hn : V=‖(V:ℂ)‖ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
  change V ≤ _
  rw [hn,rs_two_frequency_energy]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ‖((z p*conj (z q))*quarticKernel D ((a p:ℤ)-a q))*quarticKernel L ((b p:ℤ)-b q)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, (9*D*L)*W (box p) (box q) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj]
      have hc : ‖z p‖*‖z q‖ ≤ 1 := (mul_le_mul_of_nonneg_right (hz p hp) (norm_nonneg _)).trans (by simpa using hz q hq)
      have h1 := rs_kernel_cell_bound hu hD hDu (a p) (a q)
      have h2 := rs_kernel_cell_bound hv hL hLv (b p) (b q)
      calc
        _ ≤ 1*(3*D*rsCellWeight (a p/u) (a q/u))*(3*L*rsCellWeight (b p/v) (b q/v)) := by gcongr; dsimp [rsCellWeight]; positivity
        _ = _ := by dsimp only [W,box]; ring
    _ = (9*D*L)*(∑ p ∈ S, ∑ q ∈ S, W (box p) (box q)) := by simp only [mul_sum]
    _ ≤ _ := by
      rw [mul_assoc (9*D*L)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

end
end RivatSargos2001
