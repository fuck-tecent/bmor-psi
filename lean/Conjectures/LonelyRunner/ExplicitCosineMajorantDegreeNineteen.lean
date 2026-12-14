import Mathlib

namespace LR19

open Finset Real

noncomputable def F (t : ℝ) := (2 * (∑ k ∈ range 20, (1-(k:ℝ)/20)*cos (2*k*t)) - 1) / 20

noncomputable def D (t : ℝ) := ∑ k ∈ range 20, sin (2*k*t)

private lemma weighted (t : ℝ) (n : ℕ) :
    40 * sin t ^ 2 * (∑ k ∈ range n, (1 - (k : ℝ)/20) * cos (2*k*t)) =
      20 * sin t ^ 2 + (20 - (n : ℝ)) * sin t * sin (2*n*t - t) +
      (1 - cos (2*n*t))/2 := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ,
      show 2 * ((n : ℝ) + 1) * t - t = 2*n*t + t by ring,
      show 2 * ((n : ℝ) + 1) * t = 2*n*t + 2*t by ring,
      sin_sub, sin_add, cos_add, cos_two_mul_eq_one_sub t, sin_two_mul t]
    ring

private lemma unweighted (t : ℝ) (n : ℕ) :
    2 * sin t * (∑ k ∈ range n, sin (2*k*t)) =
      cos t - cos (2*n*t - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ,
      show 2 * ((n : ℝ) + 1) * t - t = 2*n*t + t by ring,
      cos_sub, cos_add]
    ring

lemma Fformula (t : ℝ) (ht : sin t ≠ 0) :
    F t = (sin (20*t)/sin t)^2 / 400 := by
  have h := weighted t 20
  rw [show ((20 : ℕ) : ℝ) = 20 by norm_num, sub_self, zero_mul, zero_mul, add_zero,
    show (2:ℝ) * 20 * t = 2 * (20*t) by ring, cos_two_mul_eq_one_sub (20*t)] at h
  apply mul_left_cancel₀ (show 400 * sin t ^ 2 ≠ 0 by positivity)
  calc
    _ = 40 * sin t ^ 2 * (∑ k ∈ range 20, (1 - (k : ℝ)/20) * cos (2*k*t)) -
        20 * sin t ^ 2 := by unfold F; ring
    _ = sin (20*t)^2 := by rw [h]; ring
    _ = _ := by field_simp

lemma Dformula (t : ℝ) (ht : sin t ≠ 0) :
    D t = sin (20*t)^2*(cos t / sin t) - sin (20*t)*cos (20*t) := by
  apply mul_left_cancel₀ (show 2 * sin t ≠ 0 by positivity)
  rw [D, unweighted, show ((20 : ℕ) : ℝ) = 20 by norm_num,
    show (2:ℝ) * 20 * t = 2 * (20*t) by ring,
    cos_sub, cos_two_mul_eq_one_sub, sin_two_mul]
  field_simp
  ring

lemma FatZero : F 0 = 1 := by
  norm_num [F, sum_range_succ]

end LR19

namespace LR19
open Finset Real

private lemma gridCos (t : ℝ) (k : ℕ) (hk : k < 20) (hk0 : k ≠ 0) :
    (∑ j ∈ range 20, cos (2 * (k : ℝ) * (t + j * (π / 20)))) = 0 := by
  let h : ℝ := k * (π / 20)
  have hk' : (k : ℝ) < 20 := by exact_mod_cast hk
  have hk0' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hs : 0 < sin h := by
    apply sin_pos_of_pos_of_lt_pi
    · unfold h
      positivity
    · unfold h
      nlinarith [mul_lt_mul_of_pos_right hk' Real.pi_pos]
  let g : ℕ → ℝ := fun j => sin (2 * (k : ℝ) * (t + j * (π / 20)) - h)
  have step (j : ℕ) :
      2 * sin h * cos (2 * (k : ℝ) * (t + j * (π / 20))) = g (j+1) - g j := by
    unfold g
    rw [show 2 * (k : ℝ) * (t + ((j+1 : ℕ) : ℝ) * (π / 20)) - h =
      2 * (k : ℝ) * (t + j * (π / 20)) + h by
        rw [Nat.cast_add, Nat.cast_one]
        unfold h
        ring, Real.sin_add, Real.sin_sub]
    ring
  have endpt : g 20 = g 0 := by
    unfold g
    rw [show 2 * (k : ℝ) * (t + ((20 : ℕ) : ℝ) * (π / 20)) - h =
      (2 * (k : ℝ) * (t + ((0 : ℕ) : ℝ) * (π / 20)) - h) + k * (2 * π) by
        push_cast
        ring, Real.sin_add_nat_mul_two_pi]
  apply mul_left_cancel₀ (show 2 * sin h ≠ 0 from by positivity)
  rw [Finset.mul_sum, mul_zero]
  simp_rw [step]
  rw [Finset.sum_range_sub, endpt, sub_self]

lemma Fgrid (t : ℝ) : (∑ j ∈ range 20, F (t + j * (π / 20))) = 1 := by
  have hsum :
      (∑ j ∈ range 20, ∑ k ∈ range 20,
        (1 - (k : ℝ) / 20) * cos (2 * k * (t + j * (π / 20)))) = 20 := by
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (by simp)]
    · norm_num
    · intro k hk hk0
      rw [← Finset.mul_sum, gridCos t k (Finset.mem_range.mp hk) hk0, mul_zero]
  unfold F
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  norm_num

end LR19

namespace LR19
open Finset Real

noncomputable def P (t : ℝ) := F (t - π/20) + F t + F (t + π/20) +
  (D (t + π/20) - D (t - π/20))/(20*π)

lemma Fshift (t : ℝ) (n : ℤ) : F (t + n*π) = F t := by
  have h (k : ℕ) : cos (2*(k:ℝ)*(t+n*π)) = cos (2*k*t) := by
    rw [show 2*(k:ℝ)*(t+n*π) = 2*k*t + ((k*n:ℤ):ℝ)*(2*π) by push_cast; ring,
        cos_add_int_mul_two_pi]
  simp only [F, h]

lemma Dshift (t : ℝ) (n : ℤ) : D (t + n*π) = D t := by
  have h (k : ℕ) : sin (2*(k:ℝ)*(t+n*π)) = sin (2*k*t) := by
    rw [show 2*(k:ℝ)*(t+n*π) = 2*k*t + ((k*n:ℤ):ℝ)*(2*π) by push_cast; ring,
        sin_add_int_mul_two_pi]
  simp only [D, h]

lemma Pshift (t : ℝ) (n : ℤ) : P (t + n*π) = P t := by
  unfold P
  rw [show t+n*π-π/20 = t-π/20+n*π by ring,
      show t+n*π+π/20 = t+π/20+n*π by ring, Fshift, Fshift, Fshift, Dshift, Dshift]

lemma Flb (t : ℝ) : (sin (20*t) / sin t)^2 / 400 ≤ F t := by
  by_cases ht : sin t = 0
  · obtain ⟨n,rfl⟩ := sin_eq_zero_iff.mp ht
    have e : F (n*π) = 1 := by simpa [FatZero] using Fshift 0 n
    rw [e, ht]
    norm_num
  exact (Fformula t ht).symm.le

lemma Dfull (t : ℝ) : D t =
    sin (20*t)^2*(cos t/sin t)-sin (20*t)*cos (20*t) := by
  by_cases ht : sin t = 0
  · obtain ⟨n,rfl⟩ := sin_eq_zero_iff.mp ht
    have e : D (n*π) = 0 := by simpa [D] using Dshift 0 n
    have d : sin (20*(n*π)) = 0 := by
      rw [show 20*((n:ℝ)*π) = ((20*n:ℤ):ℝ)*π by push_cast; ring, sin_int_mul_pi]
    rw [e, d]
    ring
  exact Dformula t ht

lemma Ddiff (t : ℝ) :
    D (t + π/20) - D (t - π/20) =
    sin (20*t)^2 * (cos (t + π/20) / sin (t + π/20) -
                     cos (t - π/20) / sin (t - π/20)) := by
  rw [Dfull, Dfull, show 20*(t+π/20) = 20*t+π by ring,
      show 20*(t-π/20) = 20*t-π by ring,
      sin_add_pi, cos_add_pi, sin_sub_pi, cos_sub_pi]
  ring

lemma Dcross (t : ℝ) :
    D (t + π/20) - D (t - π/20) =
    -(sin (20*t)/sin (t - π/20)) * (sin (20*t)/sin (t + π/20)) * sin (π/10) := by
  rw [Ddiff]
  by_cases a : sin (t-π/20) = 0
  · have h := sin_eq_zero_iff.mp a
    obtain ⟨n,hn⟩ := h
    have d : sin (20*t) = 0 := by
      rw [show 20*t = ((20*n+1:ℤ):ℝ)*π by push_cast; rw [add_mul, mul_assoc, hn]; ring, sin_int_mul_pi]
    simp [d]
  by_cases b : sin (t+π/20) = 0
  · obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp b
    have d : sin (20*t) = 0 := by
      rw [show 20*t = ((20*n-1:ℤ):ℝ)*π by push_cast; rw [sub_mul, mul_assoc, hn]; ring, sin_int_mul_pi]
    simp [d]
  rw [show π/10 = (t+π/20)-(t-π/20) by ring, sin_sub (t+π/20) (t-π/20)]
  rw [div_sub_div _ _ b a]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma Pnonneg (t : ℝ) : 0 ≤ P t := by
  have h₀ : 0 ≤ F t := le_trans (by positivity) (Flb t)
  have h₁ : (sin (20*t)/sin (t-π/20))^2 / 400 ≤ F (t-π/20) := by
    simpa only [show 20*(t-π/20) = 20*t-π by ring, sin_sub_pi, neg_div, neg_sq]
      using Flb (t-π/20)
  have h₂ : (sin (20*t)/sin (t+π/20))^2 / 400 ≤ F (t+π/20) := by
    simpa only [show 20*(t+π/20) = 20*t+π by ring, sin_add_pi, neg_div, neg_sq]
      using Flb (t+π/20)
  have aux (x y : ℝ) : 0 ≤ x^2/400 + y^2/400 + (-x*y*sin (π/10))/(20*π) := by
    have a := sin_pos_of_pos_of_lt_pi (show 0 < π/10 by positivity) (by linarith [pi_pos])
    have b := sin_le (show 0 ≤ π/10 by positivity)
    rw [← neg_neg ((-x*y*sin (π/10))/(20*π)), ← sub_eq_add_neg, sub_nonneg, ← neg_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_nonneg a.le (sq_nonneg (x-y)),
      mul_nonneg (sub_nonneg.mpr b) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  unfold P
  rw [Dcross]
  linarith only [h₀,h₁,h₂,aux (sin (20*t)/sin (t-π/20)) (sin (20*t)/sin (t+π/20))]

lemma Dmono (u : ℝ) (hu : 0 < sin u) (hv : 0 < sin (u+π/20)) :
    D (u+π/20) ≤ D u := by
  have h : 0 < sin ((u+π/20)-u) := by
    rw [show u+π/20-u = π/20 by ring]
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  rw [sin_sub] at h
  have e : cos (u+π/20) / sin (u+π/20) ≤ cos u / sin u :=
    (div_le_div_iff₀ hv hu).mpr (by linarith)
  rw [Dfull,Dfull, show 20*(u+π/20) = 20*u+π by ring, sin_add_pi, cos_add_pi,
      neg_sq, neg_mul_neg]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (sin (20*u)))]

lemma Dstep (u : ℝ) (hu : 0 < sin u) (ha : 0 < sin (u-π/20))
    (hb : 0 < sin (u+π/20)) :
    40*π*F u ≤ D (u-π/20) - D (u+π/20) := by
  have hc : 0 < cos (π/20) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have ht := lt_tan (show 0 < π/20 by positivity) (by linarith [pi_pos])
  rw [tan_eq_sin_div_cos] at ht
  have hs : sin (u-π/20)*sin (u+π/20) ≤ sin u^2*cos (π/20)^2 := by
    rw [sin_sub,sin_add]
    linarith only [sq_nonneg (cos u*sin (π/20))]
  have hw : (π/10)/(sin u)^2 ≤ sin (π/10)/(sin (u-π/20)*sin (u+π/20)) := by
    apply (div_le_div_iff₀ (pow_pos hu 2) (mul_pos ha hb)).mpr
    rw [show π/10 = 2*(π/20) by ring, sin_two_mul]
    linarith only [mul_le_mul_of_nonneg_left hs pi_pos.le,
      mul_le_mul_of_nonneg_left ((lt_div_iff₀ hc).mp ht).le
        (mul_nonneg (sq_nonneg (sin u)) hc.le)]
  calc
    _ = sin (20*u)^2 * ((π/10)/(sin u)^2) := by
      rw [Fformula u hu.ne', div_pow]
      ring
    _ ≤ sin (20*u)^2 * (sin (π/10)/(sin (u-π/20)*sin (u+π/20))) :=
      mul_le_mul_of_nonneg_left hw (sq_nonneg _)
    _ = _ := by
      rw [← neg_sub (D (u+π/20)), Dcross]
      field_simp

lemma Pinterior (t : ℝ) (ht : -(π/20) < t) (ht' : t < π/20) :
    1 ≤ P t := by
  let a (j : ℕ) := t + j*(π/20)
  let f (j : ℕ) := F (a j)
  let g (j : ℕ) := D (a (j+1)) + D (a (j+2))
  have a_pos (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 19) : 0 < sin (a i) := by
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (i:ℝ) ≤ 19 := by exact_mod_cast hj
    apply sin_pos_of_pos_of_lt_pi <;> unfold a <;>
      linarith only [ht,ht',mul_le_mul_of_nonneg_right hi' pi_pos.le,
        mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have an (j : ℕ) : a (j+1) = a j + π/20 := by
    unfold a
    push_cast
    ring
  have hsum :
      (∑ j ∈ range 17, 40*π*f (2+j)) ≤ ∑ j ∈ range 17, (g j - g (j+1)) := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have am : a (2+j) - π/20 = a (j+1) := by
      rw [show 2+j = (j+1)+1 by omega, an (j+1), add_sub_cancel_right]
    have ap : a (2+j) + π/20 = a (j+1+2) := by
      rw [← an, show 2+j+1 = j+1+2 by omega]
    have e := Dstep (a (2+j)) (a_pos _ (by omega) (by omega))
      (by rw [am]; exact a_pos _ (by omega) (by omega))
      (by rw [ap]; exact a_pos _ (by omega) (by omega))
    rw [am,ap] at e
    unfold f g
    rw [show j+1+1 = j+2 by omega]
    linarith only [e]
  rw [← mul_sum, sum_range_sub'] at hsum
  have mon (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 18) :
      D (a (i+1)) ≤ D (a i) := by
    rw [an]
    apply Dmono _ (a_pos i hi (by omega))
    rw [← an]
    exact a_pos _ (by omega) (by omega)
  have cut : 40*π*(∑ j ∈ range 17, f (2+j)) ≤ 2 * (D (a 1)-D (a 19)) := by
    change 40*π*(∑ j ∈ range 17, f (2+j)) ≤
      D (a 1)+D (a 2)-(D (a 18)+D (a 19)) at hsum
    have e := mon 1 (by decide) (by decide)
    have e' := mon 18 (by decide) (by decide)
    change D (a 2) ≤ D (a 1) at e
    change D (a 19) ≤ D (a 18) at e'
    linarith only [hsum,e,e']
  have gr : (∑ i ∈ range (2+17+1), f i) = 1 := Fgrid t
  rw [sum_range_succ f (2+17), sum_range_add f 2 17, sum_range_succ f 1,
    sum_range_one] at gr
  have bnd : (∑ j ∈ range 17, f (2+j)) ≤ (D (a 1)-D (a 19))/(20*π) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [cut]
  have q : 1 ≤ f 19 + f 0 + f 1 + (D (a 1)-D (a 19))/(20*π) := by
    change f 0 + f 1 + (∑ j ∈ range 17, f (2+j)) + f 19 = 1 at gr
    linarith only [gr,bnd]
  have a0 : a 0 = t := by simp [a]
  have a1 : a 1 = t + π/20 := by simp [a]
  have a19 : a 19 = t - π/20 + (1:ℤ)*π := by unfold a; push_cast; ring
  unfold f at q
  rw [a0,a1,a19,Fshift,Dshift] at q
  exact q

lemma Pclosed (t : ℝ) (ht : -(π/20) ≤ t) (ht' : t ≤ π/20) :
    1 ≤ P t := by
  have hc : Continuous P := by
    unfold P F D
    fun_prop
  have e : Set.Ioo (-(π/20)) (π/20) ⊆ {x | 1 ≤ P x} :=
    fun x hx => Pinterior x hx.1 hx.2
  have q := closure_minimal e (isClosed_le continuous_const hc)
  rw [closure_Ioo (by linarith [pi_pos])] at q
  exact q ⟨ht,ht'⟩


lemma halves (e : ℕ → ℝ) :
    (∑ i ∈ Icc (-19:ℤ) 19, e i.natAbs) = 2 * (∑ i ∈ range 20, e i) - e 0 := by
  have hp : (∑ i ∈ Icc (0:ℤ) 19, e i.natAbs) = ∑ i ∈ range 20, e i := by
    symm
    refine sum_bij (fun i _ => (i:ℤ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Icc]
      omega
    · intro i _ j _ hij
      omega
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨i.natAbs, mem_range.mpr (by omega), by omega⟩
    · intro i _
      simp
  have hn : (∑ i ∈ Icc (-19:ℤ) (-1), e i.natAbs) =
      ∑ i ∈ range 19, e (i+1) := by
    symm
    refine sum_bij (fun i _ => -((i+1:ℕ):ℤ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Icc]
      omega
    · intro i _ j _ hij
      omega
    · intro i hi
      rw [mem_Icc] at hi
      exact ⟨i.natAbs - 1, mem_range.mpr (by omega), by omega⟩
    · intro i _
      apply congrArg e
      omega
  have he : Icc (-19:ℤ) 19 = Icc (-19:ℤ) (-1) ∪ Icc (0:ℤ) 19 := by
    ext
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc (-19:ℤ) (-1)) (Icc (0:ℤ) 19) := by
    rw [disjoint_left]
    simp only [mem_Icc]
    omega
  rw [he, sum_union hd, hn, hp, sum_range_succ' e 19]
  ring

lemma rhs (x : ℝ) :
    let c : ℕ → ℝ := fun k =>
      if k = 0 then 3 / 20 else
        ((1 - (k : ℝ) / 20) * (1 + 2 * Real.cos (Real.pi * (k : ℝ) / 10)) +
          Real.sin (Real.pi * (k : ℝ) / 10) / Real.pi) / 20
    ∑ k ∈ Finset.Icc (-19 : ℤ) 19, c k.natAbs * Real.cos (2 * Real.pi * (k : ℝ) * x) =
      P (Real.pi * x) := by
  classical
  let c : ℕ → ℝ := fun k =>
    if k = 0 then 3 / 20 else
      ((1 - (k : ℝ) / 20) * (1 + 2 * Real.cos (Real.pi * (k : ℝ) / 10)) +
        Real.sin (Real.pi * (k : ℝ) / 10) / Real.pi) / 20
  change (∑ k ∈ Finset.Icc (-19 : ℤ) 19, c k.natAbs * Real.cos (2 * Real.pi * (k : ℝ) * x)) =
      P (Real.pi * x)
  let h := Real.pi / 20
  let t := Real.pi * x
  let A : ℕ → ℝ := fun k => 1 - (k : ℝ) / 20
  let B : ℕ → ℝ := fun k => Real.cos (2 * (k : ℝ) * t)
  let C : ℕ → ℝ := fun k => Real.cos (Real.pi * (k : ℝ) / 10)
  let S : ℕ → ℝ := fun k => Real.sin (Real.pi * (k : ℝ) / 10)
  have he (k : ℤ) : Real.cos (2 * Real.pi * (k : ℝ) * x) = B k.natAbs := by
    change Real.cos (2 * Real.pi * (k : ℝ) * x) =
      Real.cos (2 * (k.natAbs : ℝ) * (Real.pi * x))
    have hk : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast (R:=ℝ), Int.natCast_natAbs, Int.cast_abs]
    rw [hk]
    rcases le_total 0 k with hn | hp
    · rw [abs_of_nonneg (by exact_mod_cast hn)]
      congr 1
      ring
    · rw [abs_of_nonpos (by exact_mod_cast hp)]
      rw [show 2 * -(k : ℝ) * (Real.pi * x) = -(2 * Real.pi * (k : ℝ) * x) by ring,
        Real.cos_neg]
  have hcos (k : ℕ) :
      Real.cos (2 * (k : ℝ) * (t - h)) + Real.cos (2 * (k : ℝ) * (t + h)) =
        2 * B k * C k := by
    have e₁ : 2 * (k : ℝ) * (t - h) = 2 * (k : ℝ) * t - Real.pi * (k : ℝ) / 10 := by
      dsimp [h]; ring
    have e₂ : 2 * (k : ℝ) * (t + h) = 2 * (k : ℝ) * t + Real.pi * (k : ℝ) / 10 := by
      dsimp [h]; ring
    rw [e₁, e₂, Real.cos_sub, Real.cos_add]
    dsimp [B,C]
    ring
  have hsin (k : ℕ) :
      Real.sin (2 * (k : ℝ) * (t + h)) - Real.sin (2 * (k : ℝ) * (t - h)) =
        2 * B k * S k := by
    have e₁ : 2 * (k : ℝ) * (t - h) = 2 * (k : ℝ) * t - Real.pi * (k : ℝ) / 10 := by
      dsimp [h]; ring
    have e₂ : 2 * (k : ℝ) * (t + h) = 2 * (k : ℝ) * t + Real.pi * (k : ℝ) / 10 := by
      dsimp [h]; ring
    rw [e₁, e₂, Real.sin_add, Real.sin_sub]
    dsimp [B,S]
    ring
  have hs :
      (∑ k ∈ Finset.Icc (-19 : ℤ) 19, c k.natAbs * Real.cos (2 * Real.pi * (k : ℝ) * x)) =
        2 * (∑ k ∈ Finset.range 20, c k * B k) - c 0 * B 0 := by
    simp only [he]
    exact halves (fun i => c i * B i)
  have hf :
      (∑ k ∈ Finset.range 20, A k * Real.cos (2 * (k : ℝ) * (t - h))) +
        (∑ k ∈ Finset.range 20, A k * Real.cos (2 * (k : ℝ) * (t + h))) =
        ∑ k ∈ Finset.range 20, A k * (2 * B k * C k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_add, hcos]
  have hd :
      (∑ k ∈ Finset.range 20, Real.sin (2 * (k : ℝ) * (t + h))) -
        (∑ k ∈ Finset.range 20, Real.sin (2 * (k : ℝ) * (t - h))) =
        ∑ k ∈ Finset.range 20, 2 * B k * S k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => hsin k
  let E : ℕ → ℝ := fun k => (A k * (1 + 2 * C k) + S k / Real.pi) / 20
  have hec (k : ℕ) : c k = E k := by
    by_cases hk : k = 0
    · subst k
      norm_num [c, E, A, C, S]
    · simp [c, E, A, C, S, hk]
  have ha :
      (∑ k ∈ Finset.range 20, E k * B k) =
        ((∑ k ∈ Finset.range 20, A k * (2 * B k * C k)) +
          (∑ k ∈ Finset.range 20, A k * B k) +
          (∑ k ∈ Finset.range 20, 2 * B k * S k) / (2 * Real.pi)) / 20 := by
    calc
      _ = ∑ k ∈ Finset.range 20,
          (A k * (2 * B k * C k) + A k * B k + (2 * B k * S k) / (2 * Real.pi)) / 20 := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [E]
        field_simp [Real.pi_ne_zero]
        ring
      _ = _ := by simp only [← Finset.sum_div, Finset.sum_add_distrib]
  change _ = P t
  rw [hs, show c 0 * B 0 = (3 : ℝ) / 20 by norm_num [c,B], funext hec, ha]
  unfold P F D
  change _ =
    (2 * (∑ k ∈ Finset.range 20, A k * Real.cos (2 * (k : ℝ) * (t - h))) - 1) / 20 +
    (2 * (∑ k ∈ Finset.range 20, A k * B k) - 1) / 20 +
    (2 * (∑ k ∈ Finset.range 20, A k * Real.cos (2 * (k : ℝ) * (t + h))) - 1) / 20 +
    ((∑ k ∈ Finset.range 20, Real.sin (2 * (k : ℝ) * (t + h))) -
      (∑ k ∈ Finset.range 20, Real.sin (2 * (k : ℝ) * (t - h)))) / (20 * Real.pi)
  rw [hd, ← hf]
  have finish (a b d e : ℝ) :
      2 * ((a + d + b + e / (2*π)) / 20) - 3 / 20 =
        (2*a-1)/20 + (2*b-1)/20 + (2*d-1)/20 + e/(20*π) := by
    field_simp
    ring
  exact finish _ _ _ _

end LR19


theorem Conjectures.LonelyRunner.ExplicitCosineMajorantDegreeNineteen : (
by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let c : ℕ → ℝ := fun k =>
      if k = 0 then 3 / 20 else
        ((1 - (k : ℝ) / 20) * (1 + 2 * Real.cos (Real.pi * (k : ℝ) / 10)) +
          Real.sin (Real.pi * (k : ℝ) / 10) / Real.pi) / 20
    ∀ x : ℝ, (if ρ x ≤ 1 / 20 then (1 : ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc (-19 : ℤ) 19, c k.natAbs * Real.cos (2 * Real.pi * (k : ℝ) * x)
) := by
  intro ρ c x
  unfold ρ c
  rw [LR19.rhs x]
  split_ifs with h
  · have hc : Real.pi * x = Real.pi * Int.fract x + ⌊x⌋*Real.pi := by
      unfold Int.fract
      ring
    rw [hc, LR19.Pshift]
    rcases min_le_iff.mp h with hx|hx
    · apply LR19.Pclosed
      · linarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le (Int.fract_nonneg x)]
      · linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
    · rw [show Real.pi * Int.fract x =
          Real.pi * (Int.fract x-1) + (1:ℤ)*Real.pi by push_cast; ring, LR19.Pshift]
      apply LR19.Pclosed
      · linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
      · linarith only [Real.pi_pos,
          mul_lt_mul_of_pos_left (Int.fract_lt_one x) Real.pi_pos]
  · exact LR19.Pnonneg _
