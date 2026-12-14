import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle026
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle037
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle038

section
namespace SmoothPred.M3
open Finset Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

set_option maxHeartbeats 1000000 in
def freqMask (S : Finset J) (x : J → ℂ) (j : J) : ℂ := if j∈S then x j else 0



set_option maxHeartbeats 1000000 in
def TwoSidedSupport (S : Finset J) (A : Matrix J J ℂ) : Prop :=
  ∀ x y, x∉S ∨ y∉S → A x y=0

set_option maxHeartbeats 1000000 in
private theorem masked_action (S : Finset J) (A : Matrix J J ℂ) (hA : TwoSidedSupport S A)
    (v : J → ℂ) : A *ᵥ freqMask S v = A *ᵥ v := by
  funext x
  apply sum_congr rfl
  intro y _
  by_cases hy : y∈S
  · simp [freqMask,hy]
  · simp [freqMask,hy,hA x y (Or.inr hy)]

set_option maxHeartbeats 1000000 in
private theorem action_zero_outside {S : Finset J} {A : Matrix J J ℂ} (hA : TwoSidedSupport S A)
    (v : J → ℂ) {x : J} (hx : x∉S) : (A *ᵥ v) x=0 := by
  apply sum_eq_zero
  intro y _
  simp [hA x y (Or.inl hx)]



set_option maxHeartbeats 1000000 in
private theorem energy_separate (S : I → Finset J)
    (hs : ∀ i k, i≠k → Disjoint (S i) (S k))
    (u : I → J → ℂ) (hu : ∀ i j, j∉S i → u i j=0) :
    SmoothPred.V5.energy univ (fun j => ∑ i, u i j) =
      ∑ i, SmoothPred.V5.energy univ (u i) := by
  unfold SmoothPred.V5.energy
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  change ‖∑ i, u i j‖^2 = ∑ i, ‖u i j‖^2
  by_cases hj : ∃ i, j∈S i
  · obtain ⟨i,hi⟩ := hj
    have hk (k : I) (hk : k≠i) : u k j=0 :=
      hu k j (fun H => (Finset.disjoint_left.mp (hs k i hk)) H hi)
    rw [sum_eq_single i (fun k _ hk' => hk k hk') (by simp)]
    rw [sum_eq_single i]
    · intro k _ hk'
      simp [hk k hk']
    · simp
  · have hk (k : I) : u k j=0 := hu k j (fun h => hj ⟨k,h⟩)
    simp [hk]

set_option maxHeartbeats 1000000 in
private theorem mask_energy_sum (S : I → Finset J)
    (hs : ∀ i k, i≠k → Disjoint (S i) (S k)) (v : J → ℂ) :
    (∑ i, SmoothPred.V5.energy univ (freqMask (S i) v)) ≤
      SmoothPred.V5.energy univ v := by
  let F := fun j : J => ∑ i, freqMask (S i) v j
  rw [← energy_separate S hs (fun i => freqMask (S i) v)
    (fun i j h => by simp [freqMask,h])]
  apply sum_le_sum
  intro j _
  change ‖F j‖^2 ≤ _
  by_cases hj : ∃ i, j∈S i
  · obtain ⟨i,hi⟩ := hj
    have hk (k : I) (hk : k≠i) : j∉S k :=
      fun H => (Finset.disjoint_left.mp (hs k i hk)) H hi
    unfold F
    rw [sum_eq_single i]
    · simp [freqMask,hi]
    · intro k _ hk'
      simp [freqMask,hk k hk']
    · simp
  · have hk (k : I) : j∉S k := fun h => hj ⟨k,h⟩
    simp [F,freqMask,hk]

set_option maxHeartbeats 1000000 in
theorem grouped_energy (S : I → Finset J) (A : I → Matrix J J ℂ)
    (hdis : ∀ i k, i≠k → Disjoint (S i) (S k))
    (hS : ∀ i, TwoSidedSupport (S i) (A i))
    (ε : ℝ) (hε : ∀ i, ‖A i‖ ≤ ε) (v : J → ℂ) :
    SmoothPred.V5.energy univ ((∑ i, A i) *ᵥ v) ≤ ε^2 * SmoothPred.V5.energy univ v := by
  have he : (∑ i, A i) *ᵥ v = fun j => ∑ i, (A i *ᵥ v) j := by
    funext j
    simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,sum_mul]
    rw [sum_comm]
  rw [he,energy_separate S hdis _ (fun i j hj => action_zero_outside (hS i) v hj)]
  calc
    _ ≤ ∑ i, ε^2*SmoothPred.V5.energy univ (freqMask (S i) v) := by
      apply sum_le_sum
      intro i _
      rw [← masked_action (S i) (A i) (hS i) v]
      exact SmoothPred.V4.univ_energy_apply_matrix _ _ (hε i)
    _ = ε^2 * ∑ i, SmoothPred.V5.energy univ (freqMask (S i) v) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mask_energy_sum S hdis v) (sq_nonneg _)




set_option maxHeartbeats 1000000 in
theorem grouped_norm (S : I → Finset J) (A : I → Matrix J J ℂ)
    (hdis : ∀ i k, i≠k → Disjoint (S i) (S k))
    (hS : ∀ i, TwoSidedSupport (S i) (A i))
    (ε : ℝ) (hε0 : 0≤ε) (hε : ∀ i, ‖A i‖ ≤ ε) :
    ‖∑ i, A i‖ ≤ ε := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hε0
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε0 (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have he := grouped_energy S A hdis hS ε hε (fun j => v j)
  simpa only [SmoothPred.V5.energy,Matrix.ofLp_toEuclideanCLM] using he


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {N : ℕ} [NeZero N]


set_option maxHeartbeats 1000000 in
def scalarFourierKernel {V : Type*} (A : Matrix (V×ZMod N) (V×ZMod N) ℂ) :
    Matrix (V×ZMod N) (V×ZMod N) ℂ := fun x y =>
  (∑ b : ZMod N, ∑ a : ZMod N, wave (-x.2*b) * A (x.1,b) (y.1,a) * wave (y.2*a)) / (N:ℂ)

set_option maxHeartbeats 1000000 in
private theorem scalarFourier_mode {V : Type*} (C : V → V → ℂ) (h k : ZMod N)
    (x y : V×ZMod N) :
    scalarFourierKernel (fun u v => C u.1 v.1*wave (h*u.2+k*v.2)) x y =
      if x.2=h ∧ y.2= -k then (N:ℂ)*C x.1 y.1 else 0 := by
  unfold scalarFourierKernel
  simp only
  have he (b a : ZMod N) : wave (-x.2*b) * (C x.1 y.1*wave (h*b+k*a)) * wave (y.2*a) =
      C x.1 y.1 * (wave (b*(h-x.2))*wave (a*(k+y.2))) := by
    rw [show b*(h-x.2)= -x.2*b+h*b by ring,
      show a*(k+y.2)=k*a+y.2*a by ring, wave_add (h*b) (k*a),
      wave_add (-x.2*b) (h*b), wave_add (k*a) (y.2*a)]
    ring
  have H (b : ZMod N) :
      (∑ a : ZMod N, wave (-x.2*b) * (C x.1 y.1*wave (h*b+k*a)) * wave (y.2*a)) =
        (C x.1 y.1 * wave (b*(h-x.2)))*(∑ a : ZMod N, wave (a*(k+y.2))) := by
    rw [mul_sum]
    exact sum_congr rfl (fun a _ => (he b a).trans (by ring))
  simp_rw [H,← sum_mul,← mul_sum]
  rw [wave_sum_mul,wave_sum_mul]
  have h₁ : h-x.2=0 ↔ x.2=h := sub_eq_zero.trans eq_comm
  have h₂ : k+y.2=0 ↔ y.2= -k := by
    constructor
    · intro h; linear_combination h
    · intro h; rw [h,add_neg_cancel]
  simp only [h₁,h₂]
  by_cases hx : x.2=h <;> by_cases hy : y.2= -k <;> simp only [hx,hy,ite_true,ite_false,
    true_and,false_and,not_false_eq_true, mul_zero,zero_mul,zero_div]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
theorem scalarFourier_sum_modes {V E : Type*} (F : Finset E)
    (C : E → V → V → ℂ) (h k : E → ZMod N) (x y : V×ZMod N) :
    scalarFourierKernel (fun u v => ∑ e ∈ F, C e u.1 v.1*wave (h e*u.2+k e*v.2)) x y =
      ∑ e ∈ F, if x.2=h e ∧ y.2= -(k e) then (N:ℂ)*C e x.1 y.1 else 0 := by
  rw [← show (∑ e ∈ F, scalarFourierKernel (fun u v => C e u.1 v.1*wave (h e*u.2+k e*v.2)) x y)
      = (∑ e ∈ F, if x.2=h e ∧ y.2= -(k e) then (N:ℂ)*C e x.1 y.1 else 0) from
      sum_congr rfl (fun e _ => scalarFourier_mode (C e) (h e) (k e) x y)]
  unfold scalarFourierKernel
  simp only [mul_sum,sum_mul,div_eq_mul_inv]
  trans ∑ b : ZMod N, ∑ e ∈ F, ∑ a : ZMod N,
    wave (-x.2*b)*(C e x.1 y.1*wave (h e*b+k e*a))*wave (y.2*a)*(N:ℂ)⁻¹
  · exact sum_congr rfl (fun _ _ => sum_comm)
  · exact sum_comm





set_option maxHeartbeats 1000000 in
theorem major_group_support {V E : Type*} [Fintype V] (F : Finset E)
    (C : E → V → V → ℂ) (t a b j k : E → ZMod N) (S : Finset (ZMod N))
    (hLeft : ∀ e ∈ F, a e+j e-t e ∈ S)
    (hRight : ∀ e ∈ F, -(b e+k e+t e) ∈ S) :
    TwoSidedSupport ((univ:Finset V) ×ˢ S)
      (scalarFourierKernel (fun u v =>
        ∑ e ∈ F, C e u.1 v.1*wave ((a e+j e-t e)*u.2+(b e+k e+t e)*v.2))) := by
  intro x y hxy
  rw [scalarFourier_sum_modes]
  apply sum_eq_zero
  intro e he
  have hn : ¬ (x.2=a e+j e-t e ∧ y.2= -(b e+k e+t e)) := by
    rintro ⟨hx,hy⟩
    have hl : x ∈ ((univ:Finset V) ×ˢ S) := mem_product.mpr
      ⟨mem_univ _,hx ▸ hLeft e he⟩
    have hr : y ∈ ((univ:Finset V) ×ˢ S) := mem_product.mpr
      ⟨mem_univ _,hy ▸ hRight e he⟩
    exact hxy.elim (fun h => h hl) (fun h => h hr)
  rw [ite_eq_right hn]


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5 SmoothPred.M6Elimination
open scoped ENNReal BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 1000000 in
theorem sum_real_residue_wave (q : ℕ) [NeZero q] (n : ℤ) :
    (∑ k : ZMod q, e ((k.val:ℝ)*(n:ℝ)/q)) = if (q:ℤ) ∣ n then (q:ℂ) else 0 := by
  classical
  have h (k : ZMod q) : e ((k.val:ℝ)*(n:ℝ)/q) = wave (k*(n:ZMod q)) := by
    have hh : ((↑k.val*n:ℤ):ZMod q) = k*(n:ZMod q) := by
      rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [← hh,wave,ZMod.stdAddChar_coe]
    unfold e
    congr 1
    push_cast
    ring
  simp only [h,wave_sum_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]



set_option maxHeartbeats 1000000 in
theorem merge_group (q : ℕ) [NeZero q] (n : ℤ) (c P B : ℝ) :
    (∑ k : ZMod q, ∫ ξ in -P..P, e ((c+(k.val:ℝ)/q+ξ/B)*(n:ℝ))) =
      (if (q:ℤ) ∣ n then (q:ℂ) else 0)*e (c*(n:ℝ))*
      (∫ ξ in -P..P, e (ξ*((n:ℝ)/B))) := by
  classical
  have hh (k : ZMod q) (ξ : ℝ) :
      e ((c+(k.val:ℝ)/q+ξ/B)*(n:ℝ)) =
        (e ((k.val:ℝ)*(n:ℝ)/q)*e (c*(n:ℝ)))*e (ξ*((n:ℝ)/B)) := by
    rw [← e_add,← e_add]
    congr 1
    ring
  simp_rw [hh,intervalIntegral.integral_const_mul]
  rw [← sum_mul,← sum_mul,sum_real_residue_wave]



set_option maxHeartbeats 1000000 in
theorem group_center_sep {q m m' r r' : ℕ} (hq : 0<q) (hm : 0 < m) (hm' : 0 < m')
    (hr : r < m) (hr' : r' < m')
    (hne : (r:ℝ)/m ≠ (r':ℝ)/m') (k l j : ℤ) :
    1/((q:ℝ)*m*m') ≤
      |((r:ℝ)/(q*m)+(k:ℝ)/q)-((r':ℝ)/(q*m')+(l:ℝ)/q)-(j:ℝ)| := by
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hm'R : (0:ℝ) < m' := by exact_mod_cast hm'
  let K : ℤ := k-l-j*q
  let N : ℤ := (r:ℤ)*m'-(r':ℤ)*m+K*m*m'
  have heq : ((r:ℝ)/(q*m)+(k:ℝ)/q)-((r':ℝ)/(q*m')+(l:ℝ)/q)-(j:ℝ) =
      (N:ℝ)/((q:ℝ)*m*m') := by
    unfold N K
    push_cast
    field_simp
    ring
  have hzero : N ≠ 0 := by
    intro h
    have hN : (N:ℝ)=0 := by exact_mod_cast h
    have hh : (r:ℝ)/m-(r':ℝ)/m'+(K:ℝ)=0 := by
      have he : (N:ℝ)/((m:ℝ)*m')=(r:ℝ)/m-(r':ℝ)/m'+(K:ℝ) := by
        unfold N
        push_cast
        field_simp
      rw [← he,hN,zero_div]
    have ha : (r:ℝ)/m < 1 := (div_lt_one hmR).2 (by exact_mod_cast hr)
    have ha' : (r':ℝ)/m' < 1 := (div_lt_one hm'R).2 (by exact_mod_cast hr')
    have hlow : -(1:ℝ)<(K:ℝ) := by
      linarith only [hh,ha,show (0:ℝ)≤(r':ℝ)/m' by positivity]
    have hhi : (K:ℝ)<1 := by
      linarith only [hh,ha',show (0:ℝ)≤(r:ℝ)/m by positivity]
    have hlow' : (-1:ℤ)<K := by exact_mod_cast hlow
    have hhi' : K<1 := by exact_mod_cast hhi
    have hK : K=0 := by omega
    rw [hK,Int.cast_zero,add_zero,sub_eq_zero] at hh
    exact hne hh
  have hN : (1:ℝ) ≤ |(N:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |N| from (abs_pos.mpr hzero))
  rw [heq,abs_div,abs_of_pos (show (0:ℝ)<(q:ℝ)*m*m' by positivity)]
  exact div_le_div_of_nonneg_right hN (by positivity)



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real
open scoped BigOperators Classical
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1200000 in
def centre (q m r : ℕ) (k : ℤ) : ℝ := (r:ℝ)/((q:ℝ)*m)+(k:ℝ)/q

set_option maxHeartbeats 1200000 in
def nearGroup (q m r : ℕ) (D θ : ℝ) : Prop :=
  ∃ k : ℤ, |θ-centre q m r k|≤D

set_option maxHeartbeats 1200000 in
def groupMask (q m r : ℕ) (D : ℝ) : Finset (ZMod N) :=
  univ.filter fun k => nearGroup q m r D (-(k.valMinAbs:ℝ)/N)


set_option maxHeartbeats 1200000 in
theorem groupMask_disjoint {q m m' r r' : ℕ} (hq : 0<q) (hm : 0 < m) (hm' : 0 < m')
    (hr : r < m) (hr' : r' < m') (hne : (r:ℝ)/m ≠ (r':ℝ)/m') {D : ℝ}
    (hgap : 2*D < 1/((q:ℝ)*m*m')) :
    Disjoint (groupMask (N:=N) q m r D) (groupMask q m' r' D) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k,hk⟩ := (mem_filter.mp hx).2
  obtain ⟨j,hj⟩ := (mem_filter.mp hy).2
  have hsep := group_center_sep hq hm hm' hr hr' hne k j 0
  simp only [centre,Int.cast_zero,sub_zero] at hsep hk hj
  have hb : |((r:ℝ)/(q*m)+(k:ℝ)/q)-((r':ℝ)/(q*m')+(j:ℝ)/q)| ≤ 2*D := by
    have h := abs_sub_le ((r:ℝ)/(q*m)+(k:ℝ)/q) (-(x.valMinAbs:ℝ)/N)
      ((r':ℝ)/(q*m')+(j:ℝ)/q)
    rw [abs_sub_comm _ (-(x.valMinAbs:ℝ)/N)] at h
    exact h.trans ((add_le_add hk hj).trans_eq (by ring))
  exact (not_le_of_gt hgap) (hsep.trans hb)




set_option maxHeartbeats 1200000 in
theorem shifted_into_group_mask {q d m r : ℕ} (hq : 0<q) (hN : N=q*d)
    {D E : ℝ} (a t : ZMod N) (j : ℤ)
    (ht : nearGroup q m r D ((t.valMinAbs:ℝ)/N))
    (ha : |(a.valMinAbs:ℝ)/N| ≤ E) :
    a+(j*(d:ℤ):ℤ)-t ∈ groupMask (N:=N) q m r (D+E) := by
  obtain ⟨l,hl⟩ := ht
  let x : ZMod N := a+(j*(d:ℤ):ℤ)-t
  let z : ℤ := a.valMinAbs+j*(d:ℤ)-t.valMinAbs
  have hx : (x.valMinAbs:ZMod N) = (z:ZMod N) := by
    unfold z
    simp [x,Int.cast_sub,Int.cast_add]
  obtain ⟨s,hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.valMinAbs z N).mp hx
  have hR : (z:ℝ)-(x.valMinAbs:ℝ) = (N:ℝ)*(s:ℝ) := by exact_mod_cast hs
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hNR : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd : 0<d := by
    by_contra! h; have h0 : d=0 := by omega
    simp [h0,NeZero.ne N] at hN
  have hdR : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hRN : (N:ℝ)=(q:ℝ)*d := by exact_mod_cast hN
  have he :
      -(x.valMinAbs:ℝ)/N = (t.valMinAbs:ℝ)/N - (a.valMinAbs:ℝ)/N -
        (j:ℝ)/q+(s:ℝ) := by
    dsimp [z] at hR
    push_cast at hR
    rw [hRN] at hR ⊢
    field_simp
    linarith only [hR]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change nearGroup q m r (D+E) (-(x.valMinAbs:ℝ)/N)
  refine ⟨l-j+(q:ℤ)*s,?_⟩
  have hC : centre q m r (l-j+(q:ℤ)*s) =
      centre q m r l-(j:ℝ)/q+(s:ℝ) := by
    unfold centre
    push_cast
    have hz : (q:ℝ)≠0 := hqR.ne'
    field_simp [hz]
    ring
  rw [he,hC]
  rw [show ((t.valMinAbs:ℝ)/N-(a.valMinAbs:ℝ)/N-(j:ℝ)/q+(s:ℝ)) -
    (centre q m r l-(j:ℝ)/q+(s:ℝ)) = ((t.valMinAbs:ℝ)/N-centre q m r l)-(a.valMinAbs:ℝ)/N by ring]
  exact (abs_sub _ _).trans (add_le_add hl ha)



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.C4Cyclic
open scoped BigOperators Classical
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1000000 in
def nthDiff : ℕ → (ZMod N → ℂ) → (ZMod N → ℂ)
  | 0, w => w
  | n+1, w => diff (nthDiff n w)

set_option maxHeartbeats 1000000 in
theorem normalized_nthDiff (n : ℕ) (w : ZMod N → ℂ) (k : ZMod N) :
    normalized (nthDiff n w) k = (ZMod.stdAddChar k-1)^n*normalized w k := by
  induction n with
  | zero => simp [nthDiff]
  | succ n ih =>
    rw [nthDiff,normalized_diff,ih,pow_succ]
    ring




set_option maxHeartbeats 1000000 in
theorem arbitrary_order_tail {n T : ℕ} {E : ℝ} (hT : 0<T) (hE : 0≤E)
    (w : ZMod N → ℂ) (h : ∀ k, ‖nthDiff n w k‖≤E) :
    (∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs), ‖normalized w k‖) ≤
      (N:ℝ)*E / ((4*(T:ℝ)/(N:ℝ))^n) := by
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hP : 0<(4*(T:ℝ)/(N:ℝ))^n := by positivity
  let F := (univ : Finset (ZMod N)).filter (fun k => T<k.valMinAbs.natAbs)
  change (∑ k ∈ F, ‖normalized w k‖) ≤ _
  have hpoint (k : ZMod N) (hk : k∈F) : ‖normalized w k‖ ≤ E/((4*(T:ℝ)/(N:ℝ))^n) := by
    have ha := normalized_bound h k
    rw [normalized_nthDiff,norm_mul,norm_pow] at ha
    have hT' : (T:ℝ) ≤ (k.valMinAbs.natAbs:ℝ) := by exact_mod_cast ((mem_filter.mp hk).2).le
    have hlow : 4*(T:ℝ)/(N:ℝ) ≤ ‖ZMod.stdAddChar k-1‖ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT' (by norm_num)) hN.le).trans
        (char_sub_one_lower k)
    apply (le_div_iff₀ hP).2
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow n) (norm_nonneg _)).trans'
      (by rw [mul_comm ‖normalized w k‖]) |>.trans ha
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hf : (F.card:ℝ) ≤ N := by
    exact_mod_cast ((card_le_univ F).trans_eq (ZMod.card N))
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
def diffReal (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (x+h)-f x

set_option maxHeartbeats 1000000 in
def nthDiffReal (h : ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0,f => f
  | n+1,f => diffReal h (nthDiffReal h n f)

set_option maxHeartbeats 1000000 in
private theorem diffReal_deriv (h : ℝ) {f g : ℝ → ℂ}
    (H : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (diffReal h f) (diffReal h g x) x := by
  have ha : HasDerivAt (fun t : ℝ => t+h) 1 x := by simpa using ((hasDerivAt_id x).add_const h)
  have hh := (H (x+h)).scomp x ha
  have he : diffReal h f = (f ∘ (fun t : ℝ => t+h)) - f := by
    funext z
    simp [diffReal,Function.comp_def,Pi.sub_apply]
  rw [he]
  simpa only [diffReal,one_smul] using (hh.sub (H x))

set_option maxHeartbeats 1000000 in
theorem nthDiffReal_deriv (h : ℝ) (n : ℕ) {f g : ℝ → ℂ}
    (H : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (nthDiffReal h n f) (nthDiffReal h n g x) x := by
  induction n generalizing x with
  | zero => exact H x
  | succ n ih =>
    exact diffReal_deriv h (fun x => ih x) x



set_option maxHeartbeats 1000000 in
theorem nthDiffReal_bound (h : ℝ) (n : ℕ) (f : ℕ → ℝ → ℂ) {M : ℝ}
    (hM : 0≤M) (hf : ∀ k<n, ∀ x, HasDerivAt (f k) (f (k+1) x) x)
    (hb : ∀ x, ‖f n x‖≤M) (x : ℝ) :
    ‖nthDiffReal h n (f 0) x‖ ≤ M*|h| ^n := by
  induction n generalizing f x with
  | zero => simpa [nthDiffReal] using hb x
  | succ n ih =>
    let g : ℕ → ℝ → ℂ := fun k => f (k+1)
    have hderiv (y : ℝ) :
        HasDerivAt (nthDiffReal h n (f 0)) (nthDiffReal h n (g 0) y) y :=
      nthDiffReal_deriv h n (fun z => by simpa [g] using hf 0 (Nat.zero_lt_succ _) z) y
    have hbound (y : ℝ) : ‖nthDiffReal h n (g 0) y‖ ≤ M*|h| ^n := by
      exact ih g (fun k hk z => by
        simpa [g] using hf (k+1) (by omega) z) (fun y => hb y) y
    rw [nthDiffReal,diffReal,pow_succ,← mul_assoc]
    refine le_trans (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=nthDiffReal h n (f 0))
      (s:=Set.univ) (fun y _ => (hderiv y).hasDerivWithinAt)
      (fun y _ => hbound y) (convex_univ) (mem_univ x) (mem_univ (x+h))) ?_
    rw [add_sub_cancel_left,Real.norm_eq_abs]



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.C4Cyclic
open scoped BigOperators Classical
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1000000 in
def periodicSample (h : ℝ) (f : ℝ → ℂ) (k : ZMod N) : ℂ := f ((k.val:ℝ)*h)

set_option maxHeartbeats 1000000 in
private theorem periodicSample_cast (h : ℝ) (f : ℝ → ℂ)
    (hf : Function.Periodic f ((N:ℝ)*h)) (j : ℤ) :
    periodicSample h f (j:ZMod N) = f ((j:ℝ)*h) := by
  unfold periodicSample
  have hJ : (((j : ZMod N).val : ℕ) : ℤ)+(N:ℤ)*(j/(N:ℤ))=j := by
    rw [ZMod.val_intCast,Int.emod_add_mul_ediv]
  have hJR : (((j : ZMod N).val:ℕ):ℝ)+(N:ℝ)*((j/(N:ℤ):ℤ):ℝ)=(j:ℝ) := by
    exact_mod_cast hJ
  have he : (j:ℝ)*h = ((j : ZMod N).val:ℝ)*h+
      ((j/(N:ℤ):ℤ):ℝ)*((N:ℝ)*h) := by
    linear_combination -h*hJR
  rw [he]
  exact (hf.int_mul (j/(N:ℤ)) _).symm


set_option maxHeartbeats 1000000 in
theorem nthDiff_periodicSample_cast (h : ℝ) (n : ℕ) (f : ℝ → ℂ)
    (hf : Function.Periodic f ((N:ℝ)*h)) (j : ℤ) :
    nthDiff n (periodicSample h f) (j:ZMod N) = nthDiffReal h n f ((j:ℝ)*h) := by
  induction n generalizing j with
  | zero => exact periodicSample_cast h f hf j
  | succ n ih =>
    simp only [nthDiff,nthDiffReal,diff,diffReal,← Int.cast_one (R:=ZMod N)]
    rw [← Int.cast_add,ih (j+1),ih j,Int.cast_add,Int.cast_one]
    congr 2
    ring



set_option maxHeartbeats 1000000 in
theorem periodic_sampling_tail {n T : ℕ} {M h : ℝ} (hT : 0<T) (hM : 0≤M)
    (f : ℕ → ℝ → ℂ) (hper : Function.Periodic (f 0) ((N:ℝ)*h))
    (hder : ∀ k<n, ∀ x, HasDerivAt (f k) (f (k+1) x) x)
    (hmax : ∀ x, ‖f n x‖≤M) :
    (∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs),
      ‖normalized (periodicSample h (f 0)) k‖) ≤
      (N:ℝ)*(M*|h| ^ n)/((4*(T:ℝ)/(N:ℝ))^n) := by
  apply arbitrary_order_tail hT (by positivity)
  intro k
  have h := nthDiff_periodicSample_cast h n (f 0) hper (k.val:ℤ)
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [h]
  exact nthDiffReal_bound _ _ f hM hder hmax _


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.C4Cyclic
open scoped BigOperators Classical
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1000000 in
def lowFreq (N T : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter fun k => k.valMinAbs.natAbs≤T

set_option maxHeartbeats 1000000 in
def lowProject (T : ℕ) (w : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ k ∈ lowFreq N T, normalized w k*ZMod.stdAddChar (k*x)

set_option maxHeartbeats 1000000 in
theorem lowProject_error {T : ℕ} (w : ZMod N → ℂ) (x : ZMod N) :
    ‖w x-lowProject T w x‖ ≤
      ∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs), ‖normalized w k‖ := by
  nth_rw 1 [← normalized_inversion w x]
  unfold lowProject lowFreq
  rw [← sum_filter_add_sum_filter_not
    (p := fun k : ZMod N => k.valMinAbs.natAbs≤T),
    (add_sub_cancel_left)]
  simp only [not_le]
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro k _
  have hk : ‖ZMod.stdAddChar (k*x)‖=1 := SmoothPred.M6Elimination.norm_wave _
  rw [norm_mul,hk,mul_one]

set_option maxHeartbeats 1000000 in
private theorem lowProject_sub (T : ℕ) (w w' : ZMod N → ℂ) (x : ZMod N) :
    lowProject T (fun b => w b-w' b) x = lowProject T w x-lowProject T w' x := by
  simp only [lowProject,normalized,sub_mul,sum_sub_distrib,sub_div]

set_option maxHeartbeats 1000000 in
private theorem lowProject_norm (T : ℕ) {w : ZMod N → ℂ} {E : ℝ}
    (hE : 0≤E) (h : ∀ x,‖w x‖≤E) (x : ZMod N) : ‖lowProject T w x‖≤(N:ℝ)*E := by
  refine (norm_sum_le _ _).trans ?_
  have he (k : ZMod N) : ‖normalized w k*ZMod.stdAddChar (k*x)‖ ≤ E := by
    have hk : ‖ZMod.stdAddChar (k*x)‖=1 := SmoothPred.M6Elimination.norm_wave _
    rw [norm_mul,hk,mul_one]
    exact normalized_bound h k
  refine (sum_le_sum (fun k _ => he k)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hE
  exact_mod_cast ((card_le_univ (lowFreq N T)).trans_eq (ZMod.card N))

set_option maxHeartbeats 1000000 in
def coeff2 (W : ZMod N → ZMod N → ℂ) (a b : ZMod N) : ℂ :=
  normalized (fun y => normalized (fun x => W x y) a) b




set_option maxHeartbeats 1000000 in
def cutBoth (T : ℕ) (W : ZMod N → ZMod N → ℂ) (x y : ZMod N) : ℂ :=
  ∑ a ∈ lowFreq N T, ∑ b ∈ lowFreq N T,
    coeff2 W a b*ZMod.stdAddChar (a*x+b*y)

set_option maxHeartbeats 1000000 in
theorem cutBoth_eq_iterated (T : ℕ) (W : ZMod N → ZMod N → ℂ) (x y : ZMod N) :
    cutBoth T W x y =
      lowProject T (fun u => lowProject T (W u) y) x := by
  unfold cutBoth coeff2 lowProject normalized
  symm
  apply sum_congr rfl
  intro a _
  simp only [sum_mul,mul_sum,AddChar.map_add_eq_mul,div_eq_mul_inv]

  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  ring




set_option maxHeartbeats 1000000 in
theorem cutBoth_error (T : ℕ) (W : ZMod N → ZMod N → ℂ)
    {E₁ E₂ : ℝ} (h₂ : 0≤E₂)
    (hleft : ∀ y, (∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs),
      ‖normalized (fun x => W x y) k‖)≤E₁)
    (hright : ∀ x, (∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs),
      ‖normalized (W x) k‖)≤E₂)
    (x y : ZMod N) :
    ‖W x y-cutBoth T W x y‖≤E₁+(N:ℝ)*E₂ := by
  rw [cutBoth_eq_iterated]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (lowProject T (fun u => W u y) x) _).trans
  apply add_le_add ((lowProject_error (T:=T) (fun u => W u y) x).trans (hleft y))
  rw [← lowProject_sub]
  exact lowProject_norm T h₂ (fun u => (lowProject_error (T:=T) (W u) y).trans (hright u)) x



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination SmoothPred.C4Cyclic
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 2000000 in
theorem coeff2_inversion (W : ZMod q → ZMod q → ℂ) (x y : ZMod q) :
    (∑ a : ZMod q, ∑ b : ZMod q, coeff2 W a b*wave (a*x+b*y))=W x y := by
  rw [← normalized_inversion (fun u => W u y) x]
  apply sum_congr rfl
  intro a _
  simp only [coeff2,wave_add,← mul_assoc]
  calc
    _ = (∑ b : ZMod q,
      normalized (fun z => normalized (fun u => W u z) a) b*
        ZMod.stdAddChar (b*y))*ZMod.stdAddChar (a*x) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      unfold wave
      ring
    _ = _ := by rw [normalized_inversion]

set_option maxHeartbeats 2000000 in
abbrev FormIndex (N q : ℕ) := ZMod N × ZMod N × ZMod N × ZMod q × ZMod q

set_option maxHeartbeats 2000000 in
def formIndices (F : Finset (ZMod N)) (T : ℕ) : Finset (FormIndex N q) :=
  F ×ˢ lowFreq N T ×ˢ lowFreq N T ×ˢ (univ : Finset (ZMod q)) ×ˢ (univ : Finset (ZMod q))

set_option maxHeartbeats 2000000 in
def formLeft (d : ℕ) (e : FormIndex N q) : ZMod N :=
  e.2.1+((d*e.2.2.2.1.val:ℕ):ZMod N)-e.1

set_option maxHeartbeats 2000000 in
def formRight (d : ℕ) (e : FormIndex N q) : ZMod N :=
  e.2.2.1+((d*e.2.2.2.2.val:ℕ):ZMod N)+e.1



set_option maxHeartbeats 2000000 in
def arcPolynomial {V : Type*} (d : ℕ) (F : Finset (ZMod N)) (T : ℕ)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (G : V → V → ZMod q → ZMod q → ℂ)
    (phase : ZMod N → V → V → ℂ) : Matrix (V×ZMod N) (V×ZMod N) ℂ :=
  fun x y => ∑ e ∈ formIndices (q:=q) F T,
    (phase e.1 x.1 y.1*coeff2 (W x.1 y.1) e.2.1 e.2.2.1*
      coeff2 (G x.1 y.1) e.2.2.2.1 e.2.2.2.2)*
    wave (formLeft d e*x.2+formRight d e*y.2)

set_option maxHeartbeats 2000000 in
private theorem nested_mul_sums {I J K : Type*} (F : Finset I) (S : Finset J) (R : Finset K)
    (f : I → ℂ) (g : J → J → ℂ) (h : K → K → ℂ) :
    (∑ t ∈ F,f t)*(∑ a ∈ S,∑ b ∈ S,g a b)*(∑ j ∈ R,∑ k ∈ R,h j k) =
      ∑ t ∈ F,∑ a ∈ S,∑ b ∈ S,∑ j ∈ R,∑ k ∈ R,f t*g a b*h j k := by
  rw [mul_assoc,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]



set_option maxHeartbeats 2000000 in
theorem arcPolynomial_eq {V : Type*} {d : ℕ} (hN : N=q*d)
    (F : Finset (ZMod N)) (T : ℕ)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (G : V → V → ZMod q → ZMod q → ℂ)
    (phase : ZMod N → V → V → ℂ) (x y : V×ZMod N) :
    arcPolynomial d F T W G phase x y =
      (∑ t ∈ F, phase t x.1 y.1*wave (-t*x.2+t*y.2))*
      cutBoth T (W x.1 y.1) x.2 y.2*G x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) := by
  rw [← coeff2_inversion (G x.1 y.1)]
  simp only [arcPolynomial,formIndices,cutBoth,formLeft,formRight,Finset.sum_product]
  rw [nested_mul_sums F (lowFreq N T) (univ : Finset (ZMod q))]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have h x y : wave (j*(ZMod.cast x : ZMod q)+k*(ZMod.cast y : ZMod q)) =
      wave ((↑(d*j.val):ZMod N)*x+(↑(d*k.val):ZMod N)*y) := by
    rw [wave_add,wave_add,wave_cast_product hN,wave_cast_product hN]
  rw [h]
  rw [show ZMod.stdAddChar (a*x.2+b*y.2) = wave (a*x.2+b*y.2) from rfl]
  rw [show (a+((d*j.val:ℕ):ZMod N)-t)*x.2+(b+((d*k.val:ℕ):ZMod N)+t)*y.2 =
      ((-t*x.2+t*y.2)+(a*x.2+b*y.2))+
        ((d*j.val:ℕ):ZMod N)*x.2+((d*k.val:ℕ):ZMod N)*y.2 by ring]
  rw [show ((-t*x.2+t*y.2)+(a*x.2+b*y.2))+
        ((d*j.val:ℕ):ZMod N)*x.2+((d*k.val:ℕ):ZMod N)*y.2 =
      ((-t*x.2+t*y.2)+(a*x.2+b*y.2))+
        (((d*j.val:ℕ):ZMod N)*x.2+((d*k.val:ℕ):ZMod N)*y.2) by ring]
  rw [wave_add,wave_add (-t*x.2+t*y.2)]
  ring

set_option maxHeartbeats 2000000 in
theorem arcPolynomial_support {V : Type*} [Fintype V] {d m r : ℕ} {D E : ℝ}
    (hN : N=q*d) (F : Finset (ZMod N)) (T : ℕ)
    (hcut : (T:ℝ)/(N:ℝ)≤E)
    (hF : ∀ t ∈ F, nearGroup q m r D ((t.valMinAbs:ℝ)/N))
    (W : V → V → ZMod N → ZMod N → ℂ)
    (G : V → V → ZMod q → ZMod q → ℂ)
    (phase : ZMod N → V → V → ℂ) :
    TwoSidedSupport ((univ:Finset V) ×ˢ groupMask (N:=N) q m r (D+E))
      (scalarFourierKernel (arcPolynomial d F T W G phase)) := by
  have hN0 : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlow (a : ZMod N) (ha : a∈lowFreq N T) : |(a.valMinAbs:ℝ)/N|≤E := by
    rw [abs_div,abs_of_pos hN0,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact (div_le_div_of_nonneg_right
      (by exact_mod_cast (mem_filter.mp ha).2) hN0.le).trans hcut
  have hleft (e : FormIndex N q) (he : e∈formIndices F T) :
      formLeft d e ∈ groupMask (N:=N) q m r (D+E) := by
    have h := shifted_into_group_mask (NeZero.pos q) hN e.2.1 e.1 (e.2.2.2.1.val:ℤ)
      (hF e.1 (mem_product.mp he).1) (hlow _ (mem_product.mp (mem_product.mp he).2).1)
    simpa [formLeft,mul_comm] using h
  have hright (e : FormIndex N q) (he : e∈formIndices F T) :
      -(formRight d e) ∈ groupMask (N:=N) q m r (D+E) := by
    have hb := (mem_product.mp (mem_product.mp (mem_product.mp he).2).2).1
    have hneg : -e.2.2.1∈lowFreq N T := by
      simpa [lowFreq,ZMod.natAbs_valMinAbs_neg] using hb
    have hh := shifted_into_group_mask (NeZero.pos q) hN (-e.2.2.1) e.1 (-(e.2.2.2.2.val:ℤ))
      (hF e.1 (mem_product.mp he).1) (hlow _ hneg)
    convert hh using 1
    simp only [formRight,Int.neg_mul,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    ring
  intro x y hxy
  let C (e : FormIndex N q) (u v : V) :=
    phase e.1 u v*coeff2 (W u v) e.2.1 e.2.2.1*coeff2 (G u v) e.2.2.2.1 e.2.2.2.2
  have hEq := scalarFourier_sum_modes (formIndices (q:=q) F T) C (formLeft d) (formRight d) x y
  change scalarFourierKernel (fun u v => ∑ e ∈ formIndices (q:=q) F T,
    C e u.1 v.1*wave (formLeft d e*u.2+formRight d e*v.2)) x y =0
  rw [hEq]
  apply sum_eq_zero
  intro e he
  by_cases h : x.2=formLeft d e ∧ y.2= -(formRight d e)
  · have hx := mem_product.mpr ⟨mem_univ x.1,h.1 ▸ hleft e he⟩
    have hy := mem_product.mpr ⟨mem_univ y.1,h.2 ▸ hright e he⟩
    exact (hxy.elim (fun h => h hx) (fun h => h hy)).elim
  · rw [ite_eq_right h]



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open scoped ENNReal BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 1000000 in
private theorem norm_interval_const {f : ℝ → ℂ} {a b M : ℝ}
    (ha : ∀ t∈uIoc a b, ‖f t‖≤M) :
    ‖∫ t in a..b, f t‖ ≤ M*|b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const ha



set_option maxHeartbeats 1000000 in
theorem move_interval_bound (f : ℝ → ℂ) (hf : Continuous f)
    (a b a' b' M : ℝ) (hM : ∀ x,‖f x‖≤M) :
    ‖(∫ x in a..b, f x)-(∫ x in a'..b', f x)‖ ≤ M*(|a-a'|+|b-b'|) := by
  have he : (∫ x in a..b,f x)-(∫ x in a'..b',f x) =
      (∫ x in a..a',f x)+(∫ x in b'..b,f x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ:=volume) a a') (hf.intervalIntegrable (μ:=volume) a' b')
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ:=volume) a b') (hf.intervalIntegrable (μ:=volume) b' b)
    rw [← h2,← h1]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_interval_const (fun x _ => hM x)) (norm_interval_const (fun x _ => hM x))).trans_eq ?_)
  rw [abs_sub_comm a' a]
  ring

set_option maxHeartbeats 1000000 in
def rightGrid (f : ℝ → ℂ) (s h : ℝ) (n : ℕ) : ℂ :=
  (h:ℂ)*∑ i ∈ range n, f (s+((i:ℝ)+1)*h)



set_option maxHeartbeats 1000000 in
theorem rightGrid_error (f : ℝ → ℂ) (hf : Continuous f) (s h : ℝ) (n : ℕ)
    (hh : 0≤h) {L : ℝ} (hL : 0≤L) (hLip : ∀ a b,‖f a-f b‖≤L*|a-b|) :
    ‖(∫ t in s..s+(n:ℝ)*h, f t)-rightGrid f s h n‖ ≤ (n:ℝ)*L*h^2 := by
  let g (i : ℕ) := s+(i:ℝ)*h
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (n:=n) (a:=g)
    (fun k _ => hf.intervalIntegrable (μ:=volume) (g k) (g (k+1)))
  have he : (∫ t in s..s+(n:ℝ)*h,f t)-rightGrid f s h n =
      ∑ i ∈ range n, ∫ t in g i..g (i+1), f t-f (g (i+1)) := by
    have hInt (i : ℕ) : (∫ t in g i..g (i+1), f t-f (g (i+1))) =
        (∫ t in g i..g (i+1), f t)-(h:ℂ)*f (g (i+1)) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable (μ:=volume) (g i) (g (i+1)))
        intervalIntegrable_const,intervalIntegral.integral_const,Complex.real_smul,
        show g (i+1)-g i=h by simp only [g,Nat.cast_add,Nat.cast_one]; ring]
    simp_rw [hInt,sum_sub_distrib,← mul_sum,hsum]
    simp [rightGrid,g]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hc (i : ℕ) : ‖∫ t in g i..g (i+1), f t-f (g (i+1))‖ ≤ L*h^2 := by
    have he : g (i+1)-g i=h := by simp only [g,Nat.cast_add,Nat.cast_one]; ring
    have hle : g i≤g (i+1) := by linarith
    have hb (x : ℝ) (hx : x∈uIoc (g i) (g (i+1))) :
        ‖f x-f (g (i+1))‖≤L*h := by
      rw [uIoc_of_le hle] at hx
      refine (hLip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2)]
      linarith [hx.1]
    refine (norm_interval_const hb).trans_eq ?_
    rw [he,abs_of_nonneg hh]
    ring
  refine (sum_le_sum (fun i _ => hc i)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring



set_option maxHeartbeats 1000000 in
theorem wave_riemann_error (N : ℕ) (hN : 0<N) (j : ℤ) (a b : ℝ)
    (s : ℝ) (n : ℕ)
    (ha : |a-s| ≤ 1/(N:ℝ)) (hb : |b-(s+(n:ℝ)/(N:ℝ))| ≤ 1/(N:ℝ)) :
    ‖(∫ t in a..b,SmoothPred.D5.e ((j:ℝ)*t))-
      rightGrid (fun t => SmoothPred.D5.e ((j:ℝ)*t)) s (1/(N:ℝ)) n‖ ≤
      2/(N:ℝ)+(n:ℝ)*(2*Real.pi*|(j:ℝ)|)/(N:ℝ)^2 := by
  let f := fun t : ℝ => SmoothPred.D5.e ((j:ℝ)*t)
  have hf : Continuous f := by unfold f SmoothPred.D5.e; fun_prop
  have hLip (x y : ℝ) : ‖f x-f y‖≤(2*Real.pi*|(j:ℝ)|)*|x-y| := by
    unfold f
    refine (wave_lipschitz _ _).trans_eq ?_
    rw [← mul_sub,abs_mul,mul_assoc]
    ring
  have hMove := move_interval_bound f hf a b s (s+(n:ℝ)*(1/(N:ℝ))) 1
    (fun x => (SmoothPred.D5.e_norm _).le)
  have hh : ‖(∫ t in a..b,f t)-(∫ t in s..s+(n:ℝ)*(1/(N:ℝ)),f t)‖ ≤ 2/(N:ℝ) := by
    refine hMove.trans ?_
    rw [one_mul,show (n:ℝ)*(1/(N:ℝ))=(n:ℝ)/(N:ℝ) by ring]
    exact (add_le_add ha hb).trans_eq (by ring)
  have hR := rightGrid_error f hf s (1/(N:ℝ)) n (by positivity) (by positivity) hLip
  let FA := ∫ t in a..b,f t
  let FB := ∫ t in s..s+(n:ℝ)*(1/(N:ℝ)),f t
  let FC := rightGrid f s (1/(N:ℝ)) n
  change ‖FA-FC‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub FA FB FC).trans ((add_le_add hh hR).trans_eq ?_)
  ring



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.M6Elimination SmoothPred.D5
open scoped ENNReal BigOperators Interval Classical
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1000000 in
def arcFloor (N : ℕ) (s : ℝ) : ℤ := ⌊(N:ℝ)*s⌋
set_option maxHeartbeats 1000000 in
def arcCount (N : ℕ) (u v : ℝ) : ℕ := (arcFloor N v-arcFloor N u).toNat
set_option maxHeartbeats 1000000 in
def arcLabel (N : ℕ) (u : ℝ) (i : ℕ) : ℤ := arcFloor N u + (i:ℤ)+1
set_option maxHeartbeats 1000000 in
def sampledArc (N : ℕ) (u v : ℝ) : Finset (ZMod N) :=
  (range (arcCount N u v)).image fun i => (arcLabel N u i:ZMod N)

set_option maxHeartbeats 1000000 in
private theorem floor_div_step (N : ℕ) (hN : 0<N) (u : ℝ) :
    |u-(arcFloor N u:ℝ)/(N:ℝ)|≤1/(N:ℝ) := by
  have hp : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hl : (arcFloor N u:ℝ)≤(N:ℝ)*u := Int.floor_le _
  have hu : (N:ℝ)*u<(arcFloor N u:ℝ)+1 := Int.lt_floor_add_one _
  have hn : (arcFloor N u:ℝ)/(N:ℝ)≤u := (div_le_iff₀ hp).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hn),le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hu]

set_option maxHeartbeats 1000000 in
private theorem arcFloor_mono (N : ℕ) (u v : ℝ) (huv : u≤v) :
    arcFloor N u ≤ arcFloor N v :=
  Int.floor_mono (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg _))

set_option maxHeartbeats 1000000 in
private theorem arcCount_cast (N : ℕ) (u v : ℝ) (huv : u≤v) :
    (arcCount N u v:ℤ) = arcFloor N v-arcFloor N u := Int.toNat_of_nonneg
  (sub_nonneg.mpr (arcFloor_mono N u v huv))



set_option maxHeartbeats 1000000 in
theorem arcLabel_mem {u v : ℝ} (huv : u≤v) {i : ℕ} (hi : i<arcCount N u v) :
    (arcLabel N u i:ℝ)/(N:ℝ)∈Ioc u v := by
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  have hi' : (arcLabel N u i:ℤ)≤arcFloor N v := by
    have h := (Int.ofNat_lt.mpr hi)
    rw [arcCount_cast N u v huv] at h
    unfold arcLabel
    omega
  have hiR : (arcLabel N u i:ℝ)≤(arcFloor N v:ℝ) := by exact_mod_cast hi'
  have hl : (N:ℝ)*u < (arcFloor N u:ℝ)+1 := Int.lt_floor_add_one _
  have hv : (arcFloor N v:ℝ)≤(N:ℝ)*v := Int.floor_le _
  refine ⟨(lt_div_iff₀ hN).mpr ?_,(div_le_iff₀ hN).mpr ?_⟩
  · unfold arcLabel
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  · linarith only [hiR,hv]

set_option maxHeartbeats 1000000 in
theorem arcLabel_inj_mod {u v : ℝ} (huv : u≤v) (hlen : v-u<1) :
    Set.InjOn (fun i : ℕ => (arcLabel N u i:ZMod N)) ↑(range (arcCount N u v)) := by
  intro i hi j hj hij
  have hi' := arcLabel_mem (N:=N) huv (mem_range.mp hi)
  have hj' := arcLabel_mem (N:=N) huv (mem_range.mp hj)
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (arcLabel N u i) (arcLabel N u j) N).mp hij
  have he : (arcLabel N u j:ℝ)/(N:ℝ)-(arcLabel N u i:ℝ)/(N:ℝ) = (k:ℝ) := by
    have h : (arcLabel N u j:ℝ)-(arcLabel N u i:ℝ) = (N:ℝ)*(k:ℝ) := by exact_mod_cast hk
    rw [← sub_div,h,mul_comm, mul_div_cancel_right₀ _ hN.ne']
  have H₁ : (-1:ℝ)<(k:ℝ) := by linarith only [he,hi'.1,hi'.2,hj'.1,hj'.2,hlen]
  have H₂ : (k:ℝ)<1 := by linarith only [he,hi'.1,hi'.2,hj'.1,hj'.2,hlen]
  have H₁' : (-1:ℤ)<k := by exact_mod_cast H₁
  have H₂' : k<1 := by exact_mod_cast H₂
  have hzero : k=0 := by omega
  rw [hzero,mul_zero,sub_eq_zero] at hk
  unfold arcLabel at hk
  omega

set_option maxHeartbeats 1000000 in
theorem wave_arc_sampled {u v : ℝ} (huv : u≤v) (hlen : v-u<1) (j : ℤ) :
    ‖(∫ t in u..v,e ((j:ℝ)*t))-
      ((N:ℂ)⁻¹*∑ t ∈ sampledArc N u v,wave ((j:ZMod N)*t))‖≤
      2/(N:ℝ)+(arcCount N u v:ℝ)*(2*Real.pi*|(j:ℝ)|)/(N:ℝ)^2 := by
  let n := arcCount N u v
  let s := (arcFloor N u:ℝ)/(N:ℝ)
  have hN : 0<N := NeZero.pos N
  have hh : |v-(s+(n:ℝ)/(N:ℝ))|≤1/(N:ℝ) := by
    have he : s+(n:ℝ)/(N:ℝ)=(arcFloor N v:ℝ)/(N:ℝ) := by
      unfold s n
      rw [← add_div]
      exact congrArg (fun t : ℝ => t/(N:ℝ)) (by
        have h : (arcCount N u v:ℝ)=(arcFloor N v:ℝ)-(arcFloor N u:ℝ) := by
          exact_mod_cast arcCount_cast N u v huv
        linarith)
    rw [he]
    exact floor_div_step N hN v
  have h := wave_riemann_error N hN j u v s n (floor_div_step N hN u) hh
  have he : rightGrid (fun t => e ((j:ℝ)*t)) s (1/(N:ℝ)) n =
      (N:ℂ)⁻¹*∑ t ∈ sampledArc N u v,wave ((j:ZMod N)*t) := by
    rw [sampledArc,sum_image (arcLabel_inj_mod huv hlen)]
    unfold rightGrid
    simp only [one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
    congr 1
    apply sum_congr rfl
    intro i _
    have hh : (j:ZMod N)*(arcLabel N u i:ZMod N) = ((j*arcLabel N u i:ℤ):ZMod N) := by
      rw [Int.cast_mul]
    rw [hh,wave,ZMod.stdAddChar_coe]
    unfold e
    congr 1
    push_cast
    unfold s arcLabel
    push_cast
    ring
  rwa [he] at h



set_option maxHeartbeats 1000000 in
theorem sampledArc_nearGroup {q m r : ℕ} {D : ℝ} (k : ℤ) (hq : 0<q) (hD : 0≤D)
    (t : ZMod N)
    (ht : t∈sampledArc N (centre q m r k-D) (centre q m r k+D)) :
    nearGroup q m r D ((t.valMinAbs:ℝ)/N) := by
  obtain ⟨i,hi,hEq⟩ := mem_image.mp ht
  have hI := arcLabel_mem (N:=N) (show centre q m r k-D ≤ centre q m r k+D by linarith)
    (mem_range.mp hi)
  have hEq' : (t.valMinAbs:ZMod N) = (arcLabel N (centre q m r k-D) i:ZMod N) := by
    simpa using hEq.symm
  obtain ⟨w,hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub t.valMinAbs _ N).mp hEq'
  have he : (t.valMinAbs:ℝ)/N =
      (arcLabel N (centre q m r k-D) i:ℝ)/N-(w:ℝ) := by
    have h : ((arcLabel N (centre q m r k-D) i):ℝ)-(t.valMinAbs:ℝ) = (N:ℝ)*(w:ℝ) := by exact_mod_cast hw
    have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp
    linarith only [h]
  let k' := k-(q:ℤ)*w
  use k'
  have hc : centre q m r k'=centre q m r k-(w:ℝ) := by
    unfold centre k'
    push_cast
    have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    field_simp
    ring
  rw [he,hc,sub_sub_sub_cancel_right]
  exact abs_le.mpr ⟨by linarith [hI.1],by linarith [hI.2]⟩



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.M6Elimination SmoothPred.D5
open scoped ENNReal BigOperators Interval Classical
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 1000000 in
def sampledGroup (N q m r : ℕ) (D : ℝ) : Finset (ZMod N) :=
  (range q).biUnion (fun k => sampledArc N (centre q m r k-D) (centre q m r k+D))

set_option maxHeartbeats 1000000 in
theorem sampledGroup_near {q m r : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D) {t : ZMod N}
    (ht : t ∈ sampledGroup N q m r D) : nearGroup q m r D ((t.valMinAbs:ℝ)/N) := by
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp ht
  exact sampledArc_nearGroup k hq hD t hk

set_option maxHeartbeats 1000000 in
private theorem translated_arc_disjoint {q m r : ℕ} (hq : 0<q) {D : ℝ} (hD : 0≤D)
    (hsep : 2*(q:ℝ)*D<1) {k l : ℕ} (hk : k<q) (hl : l<q) (hne : k≠l) :
    Disjoint (sampledArc N (centre q m r k-D) (centre q m r k+D))
      (sampledArc N (centre q m r l-D) (centre q m r l+D)) := by
  refine Finset.disjoint_left.mpr ?_
  intro t h₁ h₂
  obtain ⟨i,hi,heq⟩ := mem_image.mp h₁
  obtain ⟨j,hj,heq'⟩ := mem_image.mp h₂
  let a := arcLabel N (centre q m r k-D) i
  let b := arcLabel N (centre q m r l-D) j
  have hIa := arcLabel_mem (N:=N) (show centre q m r k-D ≤ centre q m r k+D by linarith)
    (mem_range.mp hi)
  have hIb := arcLabel_mem (N:=N) (show centre q m r l-D ≤ centre q m r l+D by linarith)
    (mem_range.mp hj)
  obtain ⟨w,hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp (heq.trans heq'.symm)
  have hNR : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  have hqR : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hw' : (b:ℝ)/(N:ℝ)-(a:ℝ)/(N:ℝ)=(w:ℝ) := by
    have h : (b:ℝ)-(a:ℝ)=(N:ℝ)*(w:ℝ) := by exact_mod_cast hw
    rw [← sub_div,h,mul_comm,mul_div_cancel_right₀ _ hNR.ne']
  have hc : centre q m r l-centre q m r k = ((l:ℝ)-(k:ℝ))/(q:ℝ) := by
    unfold centre
    push_cast
    ring
  change (a:ℝ)/(N:ℝ) ∈ Ioc (centre q m r k-D) (centre q m r k+D) at hIa
  change (b:ℝ)/(N:ℝ) ∈ Ioc (centre q m r l-D) (centre q m r l+D) at hIb
  have hdelta : |centre q m r l-centre q m r k-(w:ℝ)|≤2*D := by
    rw [abs_le]
    constructor <;> linarith only [hw',hIa.1,hIa.2,hIb.1,hIb.2]
  have d : ((l:ℝ)-(k:ℝ))/(q:ℝ)-(w:ℝ) = ((l:ℝ)-(k:ℝ)-(w:ℝ)*(q:ℝ))/(q:ℝ) := by
    field_simp <;> ring
  rw [hc,d,abs_div,abs_of_pos hqR,div_le_iff₀ hqR] at hdelta
  have ht : |(l:ℝ)-(k:ℝ)-(w:ℝ)*(q:ℝ)|<1 := hdelta.trans_lt (by linarith only [hsep])
  have ht' : |(l:ℤ)-(k:ℤ)-w*(q:ℤ)|<1 := by rw [← Int.cast_lt (R:=ℝ)]; push_cast; exact ht
  have hz : (l:ℤ)-(k:ℤ)=w*(q:ℤ) := by
    have := abs_lt.mp ht'
    omega
  have hmod : (l:ZMod q)=(k:ZMod q) := by
    have h : ((k:ℤ):ZMod q)=((l:ℤ):ZMod q) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (k:ℤ) (l:ℤ) q).2 ⟨w,hz.trans (mul_comm _ _)⟩
    simpa only [Int.cast_natCast] using h.symm
  have he := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hl,ZMod.val_natCast_of_lt hk] at he
  exact hne he.symm

set_option maxHeartbeats 1000000 in
private theorem arcCount_le (u v : ℝ) (huv : u≤v) (hlen : v-u<1) :
    arcCount N u v≤N := by
  have h := card_image_of_injOn (arcLabel_inj_mod (N:=N) huv hlen)
  rw [card_range] at h
  rw [← h]
  exact (card_le_univ _).trans_eq (ZMod.card N)



set_option maxHeartbeats 1000000 in
theorem group_riemann_error {q m r : ℕ} (hq : 0<q) {D : ℝ} (hD : 0≤D)
    (hsep : 2*(q:ℝ)*D<1) (j : ℤ) :
    ‖(∑ k ∈ range q, ∫ t in centre q m r k-D..centre q m r k+D,e ((j:ℝ)*t))-
      ((N:ℂ)⁻¹*∑ t ∈ sampledGroup N q m r D,wave ((j:ZMod N)*t))‖≤
      (q:ℝ)*(2+2*Real.pi*|(j:ℝ)|)/(N:ℝ) := by
  unfold sampledGroup
  rw [sum_biUnion (fun k hk l hl hkl =>
    translated_arc_disjoint hq hD hsep (mem_range.mp hk) (mem_range.mp hl) hkl),mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hlen : 2*D<1 := by nlinarith only [hsep,mul_le_mul_of_nonneg_right hq1 hD]
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  have h (k : ℕ) :
      ‖(∫ t in centre q m r k-D..centre q m r k+D,e ((j:ℝ)*t))-
        (N:ℂ)⁻¹*∑ t ∈ sampledArc N (centre q m r k-D) (centre q m r k+D),
          wave ((j:ZMod N)*t)‖≤(2+2*Real.pi*|(j:ℝ)|)/(N:ℝ) := by
    have hab : centre q m r k-D ≤ centre q m r k+D := by linarith
    have hlen' : (centre q m r k+D)-(centre q m r k-D)<1 := by linarith only [hlen]
    refine (wave_arc_sampled hab hlen' j).trans ?_
    have h := arcCount_le (N:=N) _ _ hab hlen'
    have h' : (arcCount N (centre q m r k-D) (centre q m r k+D):ℝ)≤N := by exact_mod_cast h
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h' (by positivity)) (by positivity))).trans_eq ?_
    field_simp
  refine (sum_le_sum (fun k _ => h k)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 1000000 in
theorem scalarFourierKernel_sum {I V : Type*} [Fintype I]
    (A : I → Matrix (V×ZMod N) (V×ZMod N) ℂ) :
    scalarFourierKernel (∑ i, A i)=∑ i, scalarFourierKernel (A i) := by
  ext x y
  simp only [scalarFourierKernel,Matrix.sum_apply,mul_sum,sum_mul,div_eq_mul_inv]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_comm




set_option maxHeartbeats 1000000 in
theorem sampled_groups_norm {I V : Type*} [Fintype I] [Fintype V]
    {d : ℕ} (hN : N=q*d) (m r : I → ℕ)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, r i < m i)
    (hdistinct : ∀ i j, i≠j → (r i:ℝ)/m i ≠ (r j:ℝ)/m j)
    {D E : ℝ} (hD : 0≤D)
    (hgap : ∀ i j, i≠j → 2*(D+E)<1/((q:ℝ)*m i*m j))
    (T : ℕ) (hcut : (T:ℝ)/(N:ℝ)≤E)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (G : V → V → ZMod q → ZMod q → ℂ)
    (phase : ZMod N → V → V → ℂ)
    (ε : ℝ) (h0 : 0≤ε)
    (hε : ∀ i, ‖scalarFourierKernel (arcPolynomial d (sampledGroup N q (m i) (r i) D) T W G phase)‖≤ε) :
    ‖scalarFourierKernel (∑ i, arcPolynomial d (sampledGroup N q (m i) (r i) D) T W G phase)‖≤ε := by
  let S (i : I) := (univ:Finset V) ×ˢ groupMask (N:=N) q (m i) (r i) (D+E)
  have hdis : ∀ i j, i≠j → Disjoint (S i) (S j) := by
    intro i j hij
    have hd := groupMask_disjoint (N:=N) (NeZero.pos q) (hm i) (hm j) (hr i) (hr j)
      (hdistinct i j hij) (hgap i j hij)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (mem_product.mp hx).2 (mem_product.mp hy).2
  rw [scalarFourierKernel_sum]
  exact grouped_norm S _ hdis
    (fun i => arcPolynomial_support hN _ T hcut (fun _ ht => sampledGroup_near (NeZero.pos q) hD ht) W G phase)
    ε h0 hε



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5 SmoothPred.M6Elimination
open scoped BigOperators Interval ENNReal Matrix Classical
noncomputable section

variable {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 1400000 in
def realGroup (q m r : ℕ) (D : ℝ) (j : ℤ) : ℂ :=
  ∑ k ∈ range q, ∫ t in centre q m r k-D..centre q m r k+D,e ((j:ℝ)*t)

set_option maxHeartbeats 1400000 in
theorem realGroup_eq {m r : ℕ} {B : ℝ} (hB : 0<B) (P : ℝ) (j : ℤ) :
    realGroup q m r (P/B) j =
      (B:ℂ)⁻¹*(if (q:ℤ)∣j then (q:ℂ) else 0)*e (((r:ℝ)/(q*m))*(j:ℝ))*
        (∫ ξ in -P..P,e (ξ*((j:ℝ)/B))) := by
  unfold realGroup
  have he (k : ℕ) :
      (∫ t in centre q m r k-P/B..centre q m r k+P/B,e ((j:ℝ)*t)) =
      (B:ℂ)⁻¹*∫ ξ in -P..P,e (((r:ℝ)/(q*m)+(k:ℝ)/q+ξ/B)*(j:ℝ)) := by
    have h := intervalIntegral.integral_comp_add_div (a:=-P) (b:=P)
      (fun t : ℝ => e ((j:ℝ)*t)) hB.ne' (centre q m r k)
    simp only [neg_div,← sub_eq_add_neg,Complex.real_smul] at h
    have h' :
      (∫ ξ in -P..P,e (((r:ℝ)/(q*m)+(k:ℝ)/q+ξ/B)*(j:ℝ))) =
      (B:ℂ)*(∫ t in centre q m r k-P/B..centre q m r k+P/B,e ((j:ℝ)*t)) := by
      simpa only [centre,Int.cast_natCast,mul_comm (j:ℝ)] using h
    rw [h',← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hB.ne'),one_mul]
  simp_rw [he,← mul_sum]
  have hc :
      (∑ k ∈ range q,∫ ξ in -P..P,e (((r:ℝ)/(q*m)+(k:ℝ)/q+ξ/B)*(j:ℝ))) =
      ∑ k : ZMod q,∫ ξ in -P..P,e (((r:ℝ)/(q*m)+(k.val:ℝ)/q+ξ/B)*(j:ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
    intro k
    have hval (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n).toEquiv a).val=a.val := by
      cases n with
      | zero => exact a.elim0
      | succ n => rfl
    rw [hval]
  rw [hc,merge_group]
  ring



set_option maxHeartbeats 1400000 in
theorem sampledGroup_phase {V : Type*} (F : Finset (ZMod N)) (U : V → V → ℤ)
    (x y : V×ZMod N) (a b : ℤ) (ha : (a:ZMod N)=x.2) (hb : (b:ZMod N)=y.2) :
    (∑ t ∈ F, ((N:ℂ)⁻¹*wave (t*(U x.1 y.1:ZMod N))) * wave (-t*x.2+t*y.2)) =
      (N:ℂ)⁻¹*∑ t ∈ F, wave (((U x.1 y.1-a+b:ℤ):ZMod N)*t) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_assoc,← wave_add,Int.cast_add,Int.cast_sub,ha,hb]
  congr 2
  ring



set_option maxHeartbeats 1400000 in
theorem uncut_group_error {m r : ℕ} {D : ℝ} (hD : 0≤D) (hsep : 2*(q:ℝ)*D<1)
    (j : ℤ) (W G : ℂ) :
    ‖W*G*realGroup q m r D j-
      W*G*((N:ℂ)⁻¹*∑ t ∈ sampledGroup N q m r D, wave ((j:ZMod N)*t))‖ ≤
    ‖W‖*‖G‖*((q:ℝ)*(2+2*Real.pi*|(j:ℝ)|)/(N:ℝ)) := by
  rw [← mul_sub,norm_mul,norm_mul W G]
  exact mul_le_mul_of_nonneg_left (group_riemann_error (NeZero.pos q) hD hsep j) (by positivity)




end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination SmoothPred.C4Cyclic
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 1500000 in
theorem sampled_wave_bound (F : Finset (ZMod N)) (j : ZMod N) :
    ‖(N:ℂ)⁻¹*∑ t ∈ F, wave (j*t)‖≤1 := by
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have h : ‖∑ t ∈ F, wave (j*t)‖≤(N:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_wave,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast ((card_le_univ F).trans_eq (ZMod.card N))
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel₀ hN.ne')




set_option maxHeartbeats 1500000 in
theorem arc_trunc_entry_error {V : Type*} {d : ℕ} (hN : N=q*d)
    (F : Finset (ZMod N)) (T : ℕ)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (G : V → V → ZMod q → ZMod q → ℂ)
    (U : V → V → ℤ) (x y : V×ZMod N) {E : ℝ}
    (hW : ‖W x.1 y.1 x.2 y.2 - cutBoth T (W x.1 y.1) x.2 y.2‖≤E) :
    ‖((N:ℂ)⁻¹*∑ t ∈ F,wave (((U x.1 y.1:ZMod N)-x.2+y.2)*t)) *
        W x.1 y.1 x.2 y.2 * G x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) -
      arcPolynomial d F T W G (fun t u v => (N:ℂ)⁻¹*wave (t*(U u v:ZMod N))) x y‖ ≤
      E*‖G x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)‖ := by
  rw [arcPolynomial_eq hN]
  have h := sampledGroup_phase F U x y x.2.valMinAbs y.2.valMinAbs
    (ZMod.coe_valMinAbs x.2) (ZMod.coe_valMinAbs y.2)
  rw [Int.cast_add,Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs] at h
  rw [h]
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
  have hn := sampled_wave_bound F ((U x.1 y.1:ZMod N)-x.2+y.2)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul hn hW (norm_nonneg _) zero_le_one).trans_eq (one_mul _)



set_option maxHeartbeats 1500000 in
theorem two_axis_periodic_cutoff {T n : ℕ} (hT : 0<T) {h M : ℝ} (hM : 0≤M)
    (W : ZMod N → ZMod N → ℂ)
    (F G : ZMod N → ℕ → ℝ → ℂ)
    (hf : ∀ y, (fun x => W x y)=periodicSample h (F y 0))
    (hg : ∀ x, W x=periodicSample h (G x 0))
    (hfp : ∀ y, Function.Periodic (F y 0) ((N:ℝ)*h))
    (hgp : ∀ x, Function.Periodic (G x 0) ((N:ℝ)*h))
    (hfd : ∀ y k, k<n → ∀ t, HasDerivAt (F y k) (F y (k+1) t) t)
    (hgd : ∀ x k, k<n → ∀ t, HasDerivAt (G x k) (G x (k+1) t) t)
    (hfM : ∀ y t, ‖F y n t‖≤M) (hgM : ∀ x t, ‖G x n t‖≤M)
    (x y : ZMod N) :
    ‖W x y-cutBoth T W x y‖≤
      ((N:ℝ)+(N:ℝ)^2)*(M*|h|^n)/(4*(T:ℝ)/(N:ℝ))^n := by
  let U := (N:ℝ)*(M*|h|^n)/(4*(T:ℝ)/(N:ℝ))^n
  have h1 (y : ZMod N) : (∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs),
      ‖normalized (fun x => W x y) k‖)≤U := by
    rw [hf y]
    exact periodic_sampling_tail hT hM (F y) (hfp y) (hfd y) (hfM y)
  have h2 (x : ZMod N) : (∑ k ∈ univ.filter (fun k : ZMod N => T<k.valMinAbs.natAbs),
      ‖normalized (W x) k‖)≤U := by
    rw [hg x]
    exact periodic_sampling_tail hT hM (G x) (hgp x) (hgd x) (hgM x)
  refine (cutBoth_error T W (E₁:=U) (E₂:=U) (by dsimp [U]; positivity) h1 h2 x y).trans_eq ?_
  dsimp [U]
  ring



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5 SmoothPred.M6Elimination
open SmoothPred.M2DetBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open scoped BigOperators Interval ENNReal Matrix Classical
noncomputable section

variable {q R : ℕ} [NeZero q] [NeZero R]

set_option maxHeartbeats 1800000 in
abbrev markGap (x y : Pos3) : ℤ :=
  det (x.1,x.2.1) (y.1,y.2.1)-x.2.2+y.2.2

set_option maxHeartbeats 1800000 in
def physicalResidue (c : ZMod q) (u v : Vec q) (x y : Pos3) : ℂ :=
  determinantWeight c
    (lin u v (x.1:ZMod q) (x.2.1:ZMod q),(x.2.2:ZMod q))
    (lin u v (y.1:ZMod q) (y.2.1:ZMod q),(y.2.2:ZMod q))

set_option maxHeartbeats 1800000 in
theorem gap_residue (x y : Pos3) :
    (markGap x y:ZMod R)=det (ringRow R x).1 (ringRow R y).1-(ringRow R x).2+(ringRow R y).2 := by
  simp only [det,ringRow,Int.cast_add,Int.cast_sub,Int.cast_mul]

set_option maxHeartbeats 1800000 in
theorem correlate_anchor {A C B : ℝ} (hA : 0<A) (hC : 0<C) (hB : A*C=B)
    (x y : Pos3) : correlArg (anchor A C B x) (anchor A C B y) = (markGap x y:ℝ)/B := by
  rw [← hB]
  unfold correlArg anchor markGap det
  push_cast
  field_simp <;> ring

set_option maxHeartbeats 1800000 in
theorem centre_wave {m : ℕ} (hR : R=q*m) (r : ℕ) (j : ℤ) :
    e (((r:ℝ)/((q:ℝ)*m))*(j:ℝ)) = wave ((r:ZMod R)*(j:ZMod R)) := by
  have hj : ((((r:ℤ)*j):ℤ):ZMod R)=(r:ZMod R)*(j:ZMod R) := by rw [Int.cast_mul,Int.cast_natCast]
  rw [← hj,wave,ZMod.stdAddChar_coe]
  have hR' : (R:ℂ)=(q:ℂ)*m := by exact_mod_cast hR
  unfold e
  push_cast
  rw [hR']
  congr 1
  ring

set_option maxHeartbeats 1800000 in
theorem weight_zero_without_gate (c : ZMod q) (u v : Vec q) (hUV : det u v=1)
    (x y : Pos3) (hj : ¬(q:ℤ)∣markGap x y) : physicalResidue c u v x y=0 := by
  unfold physicalResidue determinantWeight
  split
  next hx =>
    exfalso
    apply hj
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hh := hx.1
    simp only [det_lin_pair,hUV,mul_one] at hh
    rw [gap_residue]
    change det ((x.1:ZMod q),(x.2.1:ZMod q)) ((y.1:ZMod q),(y.2.1:ZMod q)) -
      (x.2.2:ZMod q)+(y.2.2:ZMod q)=0
    unfold det
    linear_combination hh
  next _ => rfl



set_option maxHeartbeats 1800000 in
theorem real_group_eq_m2_window {m : ℕ} (hR : R=q*m) (r : ℕ)
    (c : ZMod q) (u v : Vec q) (hUV : det u v=1)
    (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR]
    (A C B P : ℝ) (hA : 0<A) (hC : 0<C) (hB : A*C=B)
    (W : Real3 → Real3 → ℂ) (x y : Pos3) :
    (if keepL (ringRow R x) ∧ keepR (ringRow R y) then
        (B:ℂ)⁻¹*W (anchor A C B x) (anchor A C B y)*
          physicalResidue c u v x y*realGroup q m r (P/B) (markGap x y)
      else 0) =
      ((1:ℂ)/(B:ℂ)^2)*rawRotated c (r:ZMod R) u v keepL keepR (ringRow R x) (ringRow R y)*
        realWindow P W (anchor A C B x) (anchor A C B y) := by
  have hpos : 0<B := hB ▸ mul_pos hA hC
  have hqR : q ∣ R := ⟨m,hR⟩
  rw [rawRotated_spell,realWindow,correlate_anchor hA hC hB]
  split_ifs with hkeep
  · rw [realGroup_eq hpos,centre_wave hR,gap_residue]
    have hWeight (z : Pos3) :
        (lin u v (red (q:=q) (ringRow R z).1).1 (red (q:=q) (ringRow R z).1).2,
           ZMod.cast (ringRow R z).2)=
        (lin u v (z.1:ZMod q) (z.2.1:ZMod q),(z.2.2:ZMod q)) := by
      simp only [red,ringRow,ZMod.cast_intCast hqR]
    rw [hWeight,hWeight]
    change _ = ((1:ℂ)/(B:ℂ)^2)*((q:ℂ)*physicalResidue c u v x y*_)*
      (W (anchor A C B x) (anchor A C B y)*_)
    by_cases hd : (q:ℤ)∣markGap x y
    · rw [ite_eq_left hd]
      ring
    · rw [ite_eq_right hd,weight_zero_without_gate c u v hUV x y hd]
      ring
  · ring





end
end SmoothPred.M3

end


section
open Finset Set Real
open scoped Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

theorem ChartEnvelope.markGap_bound (u v : ↥(S∪T)) :
    |(markGap (C.sample u) (C.sample v):ℝ)| ≤ (500000000000:ℝ)*m.B := by
  obtain ⟨_,hx,hy,hb,hb'⟩ := C.sample_domain u
  obtain ⟨_,hx',hy',ha,ha'⟩ := C.sample_domain v
  have hB : (0:ℝ) < m.B := by exact_mod_cast (Nat.zero_lt_one.trans m.hB)
  have h1 : 0≤C.A₁ := (rpow_nonneg hB.le _).trans C.scale₁
  have h2 : 0≤C.A₂ := (rpow_nonneg hB.le _).trans C.scale₂
  have hb₂ : |((C.sample u).2.2:ℝ)|≤2*(m.B:ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast (Int.natCast_nonneg m.B).trans hb)]
    exact_mod_cast hb'.le
  have ha₂ : |((C.sample v).2.2:ℝ)|≤2*(m.B:ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast (Int.natCast_nonneg m.B).trans ha)]
    exact_mod_cast ha'.le
  have hdet : |((C.sample u).1:ℝ)*((C.sample v).2.1:ℝ)-((C.sample u).2.1:ℝ)*((C.sample v).1:ℝ)| ≤
      (24*132096^2 : ℝ)*m.B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,←C.area]
    calc
      _ ≤ ((6*132096)*C.A₁)*((2*132096)*C.A₂)+((2*132096)*C.A₂)*((6*132096)*C.A₁) :=
        (add_le_add) (mul_le_mul hx hy' (abs_nonneg _) (by positivity))
          (mul_le_mul hy hx' (abs_nonneg _) (by positivity))
      _ = _ := by ring
  unfold markGap SmoothPred.M2DetBridge.det
  push_cast
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub (((C.sample u).1:ℝ)*((C.sample v).2.1:ℝ)-((C.sample u).2.1:ℝ)*((C.sample v).1:ℝ)) ((C.sample u).2.2:ℝ)) le_rfl).trans ?_
  calc
    _ ≤ (24*132096^2:ℝ)*m.B+2*(m.B:ℝ)+2*(m.B:ℝ) :=
      (add_le_add) (add_le_add hdet hb₂) ha₂
    _ ≤ _ := by nlinarith

theorem ChartEnvelope.markGap_cast_zero_iff (u v : ↥(S∪T)) {N : ℕ}
    (hN : (500000000000:ℝ)*m.B<N) :
    (markGap (C.sample u) (C.sample v):ZMod N)=0 ↔ markGap (C.sample u) (C.sample v)=0 := by
  constructor
  · intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    by_contra hn
    have hm := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)
    have hm' : (N:ℝ) ≤ |(markGap (C.sample u) (C.sample v):ℝ)| := by
      rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
      simpa only [Int.natAbs_natCast] using (Nat.cast_le (α:=ℝ)).mpr hm
    exact (not_le_of_gt (lt_of_le_of_lt (C.markGap_bound u v) hN)) hm'
  · intro h
    rw [h,Int.cast_zero]

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M1Fibre

open SmoothPred.M2DetBridge

noncomputable section

abbrev Vec := ℝ × ℝ

def fibre (h k : Vec) (y y' z : ℝ) : Vec :=
  lin h k (-(y'-z)/det h k) ((y-z)/det h k)

theorem fibre_constraints (h k : Vec) (y y' z : ℝ) (hΔ : det h k ≠ 0) :
    det h (fibre h k y y' z) = y-z ∧ det k (fibre h k y y' z) = y'-z := by
  unfold fibre
  constructor
  · rw [det_right_lin]
    exact div_mul_cancel₀ _ hΔ
  · have he : det k (lin h k (-(y'-z)/det h k) ((y-z)/det h k)) =
        (- (-(y'-z)/det h k))*det h k := by unfold det lin; ring
    rw [he,neg_div,neg_neg]
    exact div_mul_cancel₀ _ hΔ

theorem fibre_unique (h k j : Vec) (y y' z : ℝ) (hΔ : det h k ≠ 0)
    (hy : det h j = y-z) (hy' : det k j = y'-z) :
    j = fibre h k y y' z := by
  rcases fibre_constraints h k y y' z hΔ with ⟨hf,hf'⟩
  have h₁ : det h j = det h (fibre h k y y' z) := hy.trans hf.symm
  have h₂ : det k j = det k (fibre h k y y' z) := hy'.trans hf'.symm
  have hA : det h k*(j.1-(fibre h k y y' z).1)=0 := by
    unfold det at *
    linear_combination k.1*h₁ - h.1*h₂
  have hB : det h k*(j.2-(fibre h k y y' z).2)=0 := by
    unfold det at *
    linear_combination k.2*h₁ - h.2*h₂
  exact Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hΔ))
    (sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hΔ))


theorem fibre_jacobian (h k : Vec) : det (-h.2,h.1) (-k.2,k.1) = det h k := by
  unfold det
  ring

def dot (p x : Vec) : ℝ := p.1*x.1+p.2*x.2

def c0 (h k p : Vec) (y y' : ℝ) : ℝ := (dot p k*y-dot p h*y')/det h k

def c1 (h k p : Vec) : ℝ := (dot p h-dot p k)/det h k

theorem fibre_affine (h k p : Vec) (y y' z : ℝ) :
    dot p (fibre h k y y' z) = c0 h k p y y' + c1 h k p*z := by
  simp only [fibre,c0,c1,lin,dot,div_eq_mul_inv]
  ring

def phase (h k p : Vec) (y y' τ z : ℝ) : ℝ :=
  τ * dot p (fibre h k y y' z) *
    (dot p h/y-dot p k/y'-(dot p h-dot p k)/z)

def phaseLinear (h k p : Vec) (y y' τ : ℝ) : ℝ :=
  τ*c1 h k p*(dot p h/y-dot p k/y')

def phaseConstant (h k p : Vec) (y y' τ : ℝ) : ℝ :=
  τ*(c0 h k p y y'*(dot p h/y-dot p k/y')-c1 h k p*(dot p h-dot p k))

def phaseInverse (h k p : Vec) (y y' τ : ℝ) : ℝ :=
  -τ*c0 h k p y y'*(dot p h-dot p k)

theorem phase_normal_form (h k p : Vec) (y y' τ z : ℝ) (hz : z ≠ 0) :
    phase h k p y y' τ z =
      phaseLinear h k p y y' τ*z+phaseConstant h k p y y' τ+
      phaseInverse h k p y y' τ*z⁻¹ := by
  unfold phase
  rw [fibre_affine]
  unfold phaseLinear phaseConstant phaseInverse
  field_simp [hz]
  ring


def normalPhase (A B C z : ℝ) : ℝ := A*z+B+C*z⁻¹

def normalDeriv (A C z : ℝ) : ℝ := A-C/z^2

def normalSecond (C z : ℝ) : ℝ := 2*C/z^3

theorem normalPhase_hasDeriv (A B C z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (normalPhase A B C) (normalDeriv A C z) z := by
  have h1 := ((hasDerivAt_id z).const_mul A).add_const B
  have h2 := (hasDerivAt_inv hz).const_mul C
  have hd : HasDerivAt (normalPhase A B C) (A*1+C*(-(z^2)⁻¹)) z := HasDerivAt.add h1 h2
  rw [show A*1+C*(-(z^2)⁻¹) = normalDeriv A C z by
    unfold normalDeriv; rw [div_eq_mul_inv]; ring] at hd
  exact hd

theorem normalDeriv_hasDeriv (A C z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (normalDeriv A C) (normalSecond C z) z := by
  have hd := ((hasDerivAt_pow 2 z).inv (pow_ne_zero _ hz)).const_mul C
  have he : HasDerivAt (fun x : ℝ => A-C*(x^2)⁻¹)
      (0-C*(-((2 : ℝ)*z^(2-1 : ℕ))/(z^2)^2)) z := HasDerivAt.sub (hasDerivAt_const z A) hd
  have hfun : (fun x : ℝ => A-C*(x^2)⁻¹) = normalDeriv A C := by
    funext x
    rw [normalDeriv,div_eq_mul_inv]
  have hd' : 0-C*(-((2 : ℝ)*z^(2-1 : ℕ))/(z^2)^2) = normalSecond C z := by
    unfold normalSecond
    norm_num
    field_simp [hz]
  rwa [hfun,hd'] at he

theorem phase_hasDeriv (h k p : Vec) (y y' τ z : ℝ) (hz : z ≠ 0) :
    HasDerivAt (phase h k p y y' τ)
      (normalDeriv (phaseLinear h k p y y' τ) (phaseInverse h k p y y' τ) z) z := by
  have he : phase h k p y y' τ =ᶠ[nhds z]
      normalPhase (phaseLinear h k p y y' τ) (phaseConstant h k p y y' τ)
        (phaseInverse h k p y y' τ) := by
    have h₀ : ∀ᶠ w in nhds z, w ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds (by simpa)
    filter_upwards [h₀] with w hw
    exact phase_normal_form h k p y y' τ w hw
  exact (normalPhase_hasDeriv _ _ _ z hz).congr_of_eventuallyEq he

theorem phase_deriv_on_positive (h k p : Vec) (y y' τ z : ℝ) (hz : 0<z) :
    deriv (phase h k p y y' τ) z =
      normalDeriv (phaseLinear h k p y y' τ) (phaseInverse h k p y y' τ) z :=
  (phase_hasDeriv h k p y y' τ z hz.ne').deriv

theorem phase_second_on_positive (h k p : Vec) (y y' τ z : ℝ) (hz : 0<z) :
    deriv (deriv (phase h k p y y' τ)) z =
      normalSecond (phaseInverse h k p y y' τ) z := by
  have he : deriv (phase h k p y y' τ) =ᶠ[nhds z]
      normalDeriv (phaseLinear h k p y y' τ) (phaseInverse h k p y y' τ) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact phase_deriv_on_positive h k p y y' τ w hw
  exact ((normalDeriv_hasDeriv _ _ z hz.ne').congr_of_eventuallyEq he).deriv



theorem phase_second_lower (h k p : Vec) (y y' τ z ε B Z : ℝ)
    (hz : 0<z) (hZ : z ≤ Z) (hΔ : det h k ≠ 0) (hB : |det h k| ≤ B)
    (hε : 0≤ε) (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|)
    (h₂ : ε ≤ |dot p h-dot p k|) :
    2*|τ| *ε^3/(B*Z^3) ≤ |deriv (deriv (phase h k p y y' τ)) z| := by
  rw [phase_second_on_positive h k p y y' τ z hz,normalSecond,phaseInverse,c0]
  have hΔp : 0 < |det h k| := abs_pos.mpr hΔ
  have hBp : 0 < B := hΔp.trans_le hB
  have hZp : 0<Z := hz.trans_le hZ
  have hratio : (ε^2)/B ≤ |dot p k*y-dot p h*y'|/|det h k| :=
    (div_le_div_of_nonneg_right h₁ hBp.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hΔp hB)
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_neg,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (pow_nonneg hz.le _)]
  calc
    _ = (2*|τ| *(ε^2/B)*ε)/Z^3 := by
      have hBn := hBp.ne'
      have hZn := hZp.ne'
      field_simp [hBn,hZn]
    _ ≤ (2*|τ| *(|dot p k*y-dot p h*y'|/|det h k|)*|dot p h-dot p k|)/Z^3 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hZp.le _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) h₂ hε (by positivity)
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity)
      (pow_pos hz _) (pow_le_pow_left₀ hz.le hZ _)).trans_eq (by ring)




end
end SmoothPred.M1Fibre

end


section
namespace SmoothPred.M1BadTubes

open MeasureTheory Set SmoothPred.M1Fibre SmoothPred.M2DetBridge
open scoped ENNReal

noncomputable section

theorem line_strip_volume (A B δ : ℝ) (hA : A ≠ 0) :
    volume {x : ℝ | |A*x+B|<δ} ≤ ENNReal.ofReal (2*δ/|A|) := by
  have pos_case (a b : ℝ) (hp : 0<a) :
      volume {x : ℝ | |a*x+b|<δ} ≤ ENNReal.ofReal (2*δ/a) := by
    have hsub : {x : ℝ | |a*x+b|<δ} ⊆ Icc ((-δ-b)/a) ((δ-b)/a) := by
      intro x hx
      change |a*x+b|<δ at hx
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
      constructor
      · apply (div_le_iff₀ hp).mpr
        linarith
      · apply (le_div_iff₀ hp).mpr
        linarith
    apply (measure_mono hsub).trans
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_div]
    ring_nf
    rfl
  by_cases hAp : 0<A
  · simpa only [abs_of_pos hAp] using pos_case A B hAp
  · have hAn : A<0 := lt_of_le_of_ne (le_of_not_gt hAp) hA
    have he : {x : ℝ | |A*x+B|<δ} = {x : ℝ | |(-A)*x+(-B)|<δ} := by
      ext x
      simp only [mem_ofPred_eq,neg_mul,← neg_add,abs_neg]
    rw [he,abs_of_neg hAn]
    exact pos_case (-A) (-B) (neg_pos.mpr hAn)

def box (R : ℝ) : Set Vec := Icc (-R) R ×ˢ Icc (-R) R

theorem box_measurable (R : ℝ) : MeasurableSet (box R) := measurableSet_Icc.prod measurableSet_Icc

theorem box_volume (R : ℝ) (hR : 0≤R) : volume (box R) = ENNReal.ofReal ((2*R)^2) := by
  unfold box
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

def planeStrip (R A B C δ : ℝ) : Set Vec :=
  {x | x ∈ box R ∧ |A*x.1+B*x.2+C|<δ}

theorem planeStrip_measurable (R A B C δ : ℝ) : MeasurableSet (planeStrip R A B C δ) := by
  change MeasurableSet (box R ∩ {x : Vec | |A*x.1+B*x.2+C|<δ})
  apply (box_measurable R).inter
  apply measurableSet_lt _ measurable_const
  fun_prop

private theorem section_bound {F : Set Vec} (R D : ℝ) (hR : 0≤R)
    (hF : MeasurableSet F) (hL : ∀ x : ℝ, x ∉ Icc (-R) R → (Prod.mk x ⁻¹' F)=∅)
    (hIn : ∀ x ∈ Icc (-R) R, volume (Prod.mk x ⁻¹' F) ≤ ENNReal.ofReal D) :
    volume F ≤ ENNReal.ofReal ((2*R)*D) := by
  classical
  rw [Measure.volume_eq_prod,Measure.prod_apply hF,ENNReal.ofReal_mul (by positivity : 0≤2*R)]
  have hle : (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' F)) ≤
      ∫⁻ x : ℝ, (Icc (-R) R).indicator (fun _ => ENNReal.ofReal D) x := by
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hx]
      exact hIn x hx
    · rw [Set.indicator_of_notMem hx]
      change volume (Prod.mk x ⁻¹' F) ≤ 0
      rw [hL x hx,measure_empty]
  refine hle.trans_eq ?_
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Icc,mul_comm,show R- -R = 2*R by ring]

theorem plane_strip_bound (R A B C δ κ : ℝ) (hR : 0≤R) (hδ : 0≤δ)
    (hκ : 0<κ) (hcoef : κ ≤ max |A| |B|) :
    volume (planeStrip R A B C δ) ≤ ENNReal.ofReal ((2*R)*(2*δ/κ)) := by
  classical
  by_cases hB : κ ≤ |B|
  · apply section_bound R (2*δ/κ) hR (planeStrip_measurable R A B C δ)
    · intro x hx
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx hy.1.1
    · intro x _
      have hs : (Prod.mk x ⁻¹' planeStrip R A B C δ) ⊆ {z : ℝ | |B*z+(A*x+C)|<δ} := by
        intro z hz
        change (x,z) ∈ box R ∧ |A*x+B*z+C| < δ at hz
        change |B*z+(A*x+C)| < δ
        convert hz.2 using 2
        ring
      exact (measure_mono hs).trans ((line_strip_volume B (A*x+C) δ
        (abs_pos.mp (hκ.trans_le hB))).trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left (by positivity) hκ hB)))
  · have hA : κ ≤ |A| := by
      by_contra! hn
      exact (not_le_of_gt (max_lt hn (lt_of_not_ge hB))) hcoef
    have hEq : Prod.swap ⁻¹' planeStrip R A B C δ = planeStrip R B A C δ := by
      ext x
      change ((x.2,x.1) ∈ box R ∧ |A*x.2+B*x.1+C|<δ) ↔
        (x ∈ box R ∧ |B*x.1+A*x.2+C|<δ)
      rw [add_comm (A*x.2) (B*x.1)]
      unfold box
      simp only [mem_prod]
      tauto
    have hMeas : volume (planeStrip R A B C δ) = volume (planeStrip R B A C δ) := by
      rw [← hEq]
      exact (Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).measure_preimage
        (planeStrip_measurable R A B C δ).nullMeasurableSet |>.symm
    rw [hMeas]
    apply section_bound R (2*δ/κ) hR (planeStrip_measurable R B A C δ)
    · intro x hx
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx hy.1.1
    · intro x _
      have hs : (Prod.mk x ⁻¹' planeStrip R B A C δ) ⊆ {z : ℝ | |A*z+(B*x+C)|<δ} := by
        intro z hz
        change (x,z) ∈ box R ∧ |B*x+A*z+C| < δ at hz
        change |A*z+(B*x+C)| < δ
        convert hz.2 using 2
        ring
      exact (measure_mono hs).trans ((line_strip_volume A (B*x+C) δ
        (abs_pos.mp (hκ.trans_le hA))).trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left (by positivity) hκ hA)))

theorem dot_abs_le_norm (p x : Vec) : |dot p x| ≤ 2*‖p‖*‖x‖ := by
  have h₁ : |p.1*x.1| ≤ ‖p‖*‖x‖ := by
    rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (norm_nonneg _)
    · rw [← Real.norm_eq_abs,Prod.norm_def]
      exact le_max_left ..
    · rw [← Real.norm_eq_abs,Prod.norm_def]
      exact le_max_left ..
  have h₂ : |p.2*x.2| ≤ ‖p‖*‖x‖ := by
    rw [abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (norm_nonneg _)
    · rw [← Real.norm_eq_abs,Prod.norm_def]
      exact le_max_right ..
    · rw [← Real.norm_eq_abs,Prod.norm_def]
      exact le_max_right ..
  unfold dot
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def biasAngle (h k p : Vec) (y : ℝ) (j : Vec) : ℝ :=
  dot p k*y-dot p h*(y+det k j-det h j)

def rowBad (R ε : ℝ) (h p : Vec) (y : ℝ) : Set (Vec×Vec) :=
  {x | x.1 ∈ box R ∧ x.2 ∈ box R ∧
    (|det h x.1|<ε ∨ |dot p h-dot p x.1|<ε ∨ |biasAngle h x.1 p y x.2|<ε^2)}





theorem row_bad_measure (R P η ε : ℝ) (h p : Vec) (y : ℝ)
    (hR : 0<R) (hP : 0<P) (hη : 0<η) (hε : 0<ε)
    (hh : ‖h‖≤R) (hp : ‖p‖≤P) (hu : η≤ |dot p h|) :
    volume (rowBad R ε h p y) ≤
      volume (box R) * ENNReal.ofReal ((2*R)*(2*ε/(η/(2*P)))) +
      volume (box R) * ENNReal.ofReal ((2*R)*(2*ε/(η/(2*R)))) +
      volume (box R) * ENNReal.ofReal ((2*R)*(2*ε^2/(η*(ε/(2*P))))) := by
  let B := box R
  let A₁ := planeStrip R (-h.2) h.1 0 ε
  let A₂ := planeStrip R (-p.1) (-p.2) (dot p h) ε
  let S₁ := A₁ ×ˢ B
  let S₂ := A₂ ×ˢ B
  let S₃ : Set (Vec×Vec) := {x | x.1 ∈ B ∧ x.2 ∈ B ∧
      ε≤ |dot p h-dot p x.1| ∧ |biasAngle h x.1 p y x.2|<ε^2}
  have ηh : η/(2*P) ≤ ‖h‖ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<2*P)).mpr
    exact (hu.trans ((dot_abs_le_norm p h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (norm_nonneg _)))).trans_eq
        (by ring)
  have ηp : η/(2*R) ≤ ‖p‖ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<2*R)).mpr
    exact (hu.trans ((dot_abs_le_norm p h).trans
      (mul_le_mul_of_nonneg_left hh (by positivity)))).trans_eq (by ring)
  have e₁ (x : Vec) : |(-h.2)*x.1+h.1*x.2+0| = |det h x| := by
    congr 1
    unfold det
    ring
  have e₂ (x : Vec) : |(-p.1)*x.1+(-p.2)*x.2+dot p h| = |dot p h-dot p x| := by
    congr 1
    unfold dot
    ring
  have hsub : rowBad R ε h p y ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro x hx
    obtain ⟨h1,h2,hbad⟩ := hx
    by_cases hgap : |dot p h-dot p x.1|<ε
    · exact Or.inl (Or.inr ⟨⟨h1,(e₂ x.1).symm ▸ hgap⟩,h2⟩)
    · rcases hbad with hdet | h' | h''
      · exact Or.inl (Or.inl ⟨⟨h1,(e₁ x.1).symm ▸ hdet⟩,h2⟩)
      · exact (hgap h').elim
      · exact Or.inr ⟨h1,h2,le_of_not_gt hgap,h''⟩
  have hS₁ : volume S₁ ≤ volume B * ENNReal.ofReal ((2*R)*(2*ε/(η/(2*P)))) := by
    rw [show volume S₁ = volume A₁ * volume B from Measure.prod_prod A₁ B, mul_comm (volume A₁)]
    gcongr
    apply plane_strip_bound _ _ _ _ _ _ hR.le hε.le (by positivity)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at ηh
    simpa only [abs_neg,max_comm |h.2| |h.1|] using ηh
  have hS₂ : volume S₂ ≤ volume B * ENNReal.ofReal ((2*R)*(2*ε/(η/(2*R)))) := by
    rw [show volume S₂ = volume A₂ * volume B from Measure.prod_prod A₂ B, mul_comm (volume A₂)]
    gcongr
    apply plane_strip_bound _ _ _ _ _ _ hR.le hε.le (by positivity)
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at ηp
    simpa only [abs_neg] using ηp
  have hS3m : MeasurableSet S₃ := by
    change MeasurableSet (Prod.fst ⁻¹' B ∩ (Prod.snd ⁻¹' B ∩
      ({x : Vec×Vec | ε≤ |dot p h-dot p x.1|} ∩ {x : Vec×Vec | |biasAngle h x.1 p y x.2|<ε^2})))
    refine ((box_measurable R).preimage measurable_fst).inter
      (((box_measurable R).preimage measurable_snd).inter
        ((measurableSet_le (by fun_prop) ?_).inter (measurableSet_lt ?_ (by fun_prop))))
    · unfold dot
      fun_prop
    · unfold biasAngle dot det
      fun_prop
  have hS₃ : volume S₃ ≤ volume B * ENNReal.ofReal ((2*R)*(2*ε^2/(η*(ε/(2*P))))) := by
    classical
    let W := (2*R)*(2*ε^2/(η*(ε/(2*P))))
    rw [Measure.volume_eq_prod,Measure.prod_apply hS3m]
    have hle : (∫⁻ k : Vec, volume (Prod.mk k ⁻¹' S₃)) ≤
        ∫⁻ k : Vec, B.indicator (fun _ => ENNReal.ofReal W) k := by
      apply lintegral_mono
      intro k
      by_cases hk : k ∈ B
      · rw [Set.indicator_of_mem hk]
        change volume (Prod.mk k ⁻¹' S₃) ≤ ENNReal.ofReal W
        by_cases hgap : ε≤ |dot p h-dot p k|
        · have hgap' : ε/ (2*P) ≤ ‖h-k‖ := by
            apply (div_le_iff₀ (by positivity : (0 : ℝ)<2*P)).mpr
            have hpull : dot p h-dot p k = dot p (h-k) := by unfold dot; simp only [Prod.fst_sub,Prod.snd_sub]; ring
            rw [hpull] at hgap
            exact (hgap.trans ((dot_abs_le_norm p (h-k)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
                (norm_nonneg _)))).trans_eq (by ring)
          let a := dot p h*(k.2-h.2)
          let b := -(dot p h*(k.1-h.1))
          let c := (dot p k-dot p h)*y
          have hcoef : η*(ε/(2*P)) ≤ max |a| |b| := by
            have hmax : max |a| |b| = |dot p h| *‖h-k‖ := by
              unfold a b
              rw [abs_neg,abs_mul,abs_mul,← mul_max_of_nonneg _ _ (abs_nonneg _),Prod.norm_def]
              simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
              rw [abs_sub_comm k.2 h.2,abs_sub_comm k.1 h.1,max_comm]
            rw [hmax]
            exact mul_le_mul hu hgap' (by positivity) (abs_nonneg _)
          have hhSect : (Prod.mk k ⁻¹' S₃) ⊆ planeStrip R a b c (ε^2) := by
            intro j hj
            have hhj : |biasAngle h k p y j| < ε^2 := hj.2.2.2
            refine ⟨hj.2.1,?_⟩
            have he : a*j.1+b*j.2+c = biasAngle h k p y j := by
              unfold a b c biasAngle det
              ring
            rwa [he]
          exact (measure_mono hhSect).trans
            (plane_strip_bound R a b c (ε^2) (η*(ε/(2*P))) hR.le (sq_nonneg _) (by positivity) hcoef)
        · have hEmpty : (Prod.mk k ⁻¹' S₃) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro j hj
            exact hgap hj.2.2.1
          rw [hEmpty,measure_empty]
          exact zero_le
      · rw [Set.indicator_of_notMem hk]
        change volume (Prod.mk k ⁻¹' S₃) ≤ 0
        have hEmpty : (Prod.mk k ⁻¹' S₃) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro j hj
          exact hk hj.1
        rw [hEmpty,measure_empty]
    refine hle.trans_eq ?_
    rw [lintegral_indicator (box_measurable R),lintegral_const,Measure.restrict_apply_univ,
      mul_comm]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hS₁ hS₂)) hS₃))

theorem row_bad_symmetric (R ε : ℝ) (h k p j : Vec) (y : ℝ)
    (hh : h ∈ box R) (hk : k ∈ box R) :
    (k,j) ∈ rowBad R ε h p y ↔
      (h,j) ∈ rowBad R ε k p (y+det k j-det h j) := by
  have hd : |det h k| = |det k h| := by
    rw [show det k h = -det h k by unfold det; ring,abs_neg]
  have hu : |dot p h-dot p k| = |dot p k-dot p h| := abs_sub_comm _ _
  have hb : |biasAngle h k p y j| = |biasAngle k h p (y+det k j-det h j) j| := by
    rw [show biasAngle k h p (y+det k j-det h j) j = -biasAngle h k p y j by
      unfold biasAngle; ring,abs_neg]
  unfold rowBad
  simp only [mem_ofPred_eq,hk,hh,true_and,hd,hu,hb]




end
end SmoothPred.M1BadTubes

end


section
namespace SmoothPred.M1MeasureFibre

open MeasureTheory Set SmoothPred.M1Fibre SmoothPred.M2DetBridge
open scoped ENNReal

noncomputable section

def outputPair (h k : Vec) (y : ℝ) (j : Vec) : Vec :=
  (y-det h j, y-det h j+det k j)

def planeMat (h k : Vec) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h.2,-h.1; h.2-k.2,k.1-h.1]

theorem planeMat_det (h k : Vec) : (planeMat h k).det = -det h k := by
  rw [Matrix.det_fin_two]
  unfold planeMat
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold det
  ring

private theorem outputPair_coords (h k : Vec) (y : ℝ) (j : Fin 2 → ℝ) :
    outputPair h k y (MeasurableEquiv.finTwoArrow j) =
      MeasurableEquiv.finTwoArrow ((planeMat h k).toLin' j + fun _ => y) := by
  simp only [MeasurableEquiv.finTwoArrow_apply, outputPair, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct,Fin.sum_univ_two,Pi.add_apply,planeMat,det,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply Prod.ext <;> ring

theorem outputPair_inv (h k : Vec) (y : ℝ) (j : Vec) (hΔ : det h k≠0) :
    fibre h k y (outputPair h k y j).2 (outputPair h k y j).1 = j := by
  symm
  apply fibre_unique h k j y _ _ hΔ
  · unfold outputPair; ring
  · unfold outputPair; ring




theorem outputPair_integral (h k : Vec) (y : ℝ) (hΔ : det h k ≠ 0)
    (F : Vec → ℂ) (hF : Measurable F) :
    (∫ j : Vec, F (outputPair h k y j)) =
      (|det h k|)⁻¹ • (∫ z : Vec, F z) := by
  let E : (Fin 2 → ℝ) ≃ᵐ Vec := MeasurableEquiv.finTwoArrow
  let L := (planeMat h k).toLin'
  let S (j : Fin 2 → ℝ) : Fin 2 → ℝ := j + fun _ => y
  let F' (j : Fin 2 → ℝ) := F (E (S j))
  have hM : (planeMat h k).det ≠ 0 := by rw [planeMat_det]; exact neg_ne_zero.mpr hΔ
  have hF' : Measurable F' := by
    have hS : Measurable S := measurable_id.add measurable_const
    exact hF.comp (E.measurable.comp hS)
  have hL : Measurable L := LinearMap.continuous_on_pi L |>.measurable
  have hTrans :
      (∫ j : Fin 2 → ℝ, F' j) = ∫ j : Fin 2 → ℝ, F (E j) := by
    unfold F' S
    exact integral_add_right_eq_self (μ:=volume) (fun j : Fin 2 → ℝ => F (E j)) (fun _ => y)
  calc
    _ = ∫ j : Fin 2 → ℝ, F (outputPair h k y (E j)) :=
      ((volume_preserving_finTwoArrow ℝ).integral_comp' (fun j => F (outputPair h k y j))).symm
    _ = ∫ j : Fin 2 → ℝ, F' (L j) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun j => congrArg F (outputPair_coords h k y j))
    _ = ∫ j : Fin 2 → ℝ, F' j ∂Measure.map L volume :=
      (integral_map hL.aemeasurable hF'.aestronglyMeasurable).symm
    _ = _ := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM,integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _),hTrans,
        (volume_preserving_finTwoArrow ℝ).integral_comp' F,
        planeMat_det,inv_neg,abs_neg,abs_inv]




theorem determinant_fibre_change (h k : Vec) (y : ℝ) (hΔ : det h k≠0)
    (A : Vec → ℝ → ℝ → ℂ)
    (hA : Measurable (fun z : Vec => A (fibre h k y z.2 z.1) z.1 z.2)) :
    (∫ j : Vec, A j (outputPair h k y j).1 (outputPair h k y j).2) =
    (|det h k|)⁻¹ • (∫ z : Vec, A (fibre h k y z.2 z.1) z.1 z.2) := by
  rw [← outputPair_integral h k y hΔ _ hA]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun j =>
    congrArg (fun l => A l (outputPair h k y j).1 (outputPair h k y j).2)
      (outputPair_inv h k y j hΔ).symm)



theorem determinant_fibre_change_iterated (h k : Vec) (y : ℝ) (hΔ : det h k≠0)
    (A : Vec → ℝ → ℝ → ℂ)
    (hA : Measurable (fun z : Vec => A (fibre h k y z.2 z.1) z.1 z.2))
    (hI : Integrable (fun z : Vec => A (fibre h k y z.2 z.1) z.1 z.2) volume) :
    (∫ j : Vec, A j (outputPair h k y j).1 (outputPair h k y j).2) =
    (|det h k|)⁻¹ • (∫ y' : ℝ, ∫ z : ℝ, A (fibre h k y y' z) z y') := by
  rw [determinant_fibre_change h k y hΔ A hA]
  congr 1
  exact integral_prod_symm _ hI



end
end SmoothPred.M1MeasureFibre

end
