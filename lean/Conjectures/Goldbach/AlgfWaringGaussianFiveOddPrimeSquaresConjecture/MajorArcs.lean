import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.FiniteFourier
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Residues
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations

section

namespace GaussianFive
open Finset Real
open scoped Classical
noncomputable section

def mainCoef (κ : ℝ) (q : GaussianInt) [NeZero q] (a : Residue q) : ℂ :=
  (κ:ℂ) * gaussMean q a

def coeffTerm (q : GaussianInt) (a : Residue q) (p : GaussianInt) : ℂ :=
  (log (‖(p:ℂ)‖^2):ℂ) * phase (center q a) (p^2)

def discrepancy (κ : ℝ) (q : GaussianInt) [NeZero q] (a : Residue q) (p : GaussianInt) : ℂ :=
  (if Prime p ∧ Odd (p.re + p.im) then coeffTerm q a p else 0) - mainCoef κ q a

theorem split_units (q : GaussianInt) [NeZero q] (s : Finset GaussianInt) (w : GaussianInt → ℂ) :
    (∑ p ∈ s with IsUnit (proj q p), w p) =
      ∑ r : (Residue q)ˣ, ∑ p ∈ s with proj q p = r.val, w p := by
  simp only [sum_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_units_eq_sum_ite (fun u : Residue q => if proj q p = u then w p else 0)]
  rw [sum_eq_single (proj q p)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem omit_nonunits {X : ℕ} {Q : ℝ} (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ log X) (hQ : 1 ≤ Q)
    (q : GaussianInt) [NeZero q] (hq : ‖(q:ℂ)‖ ≤ Q) (a : Residue q)
    {s : Finset GaussianInt} (hs : s ⊆ primeBox X) :
    ‖∑ p ∈ s with ¬IsUnit (proj q p), coeffTerm q a p‖ ≤ 36 * Q^2 * log X := by
  let u := s.filter fun p => ¬IsUnit (proj q p)
  have hu : (u.card:ℝ) ≤ 9 * Q^2 := by
    apply normSet_upper hQ
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    have hf := (mem_filter.mp (hs hp)).2.1
    have hd : p ∣ q := by_contra fun h => hc (isUnit_proj_iff.mpr (hf.coprime_iff_not_dvd.mpr h))
    exact (dvd_norm_le (NeZero.ne q) hd).trans hq
  apply (norm_sum_le_of_le u (n := fun _ => 4 * log X) ?_).trans
  · rw [sum_const, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 4 * log X)).trans_eq
    ring
  · intro p hp
    rw [coeffTerm, norm_mul, phase_norm, mul_one]
    exact log_weight hX hL le_rfl (hs (mem_filter.mp hp).1)

theorem rect_group (X : ℕ) (q : GaussianInt) [NeZero q] (a : Residue q)
    (i j k l : ℤ) (r : (Residue q)ˣ) :
    (∑ p ∈ (primeBox X).filter (inRect i j k l) with proj q p = r.val, coeffTerm q a p) =
      phase (center q a) ((liftRep q r.val)^2) * (primeRectLog X q r i j k l:ℂ) := by
  rw [filter_filter, primeRectLog, Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  have h : proj q p = r.val := (mem_filter.mp hp).2.2
  rw [coeffTerm, ← resPhase_center, ← resPhase_center, map_pow, map_pow, proj_liftRep, h, mul_comm]

theorem rect_rescale (κ : ℝ) (X : ℕ) (q : GaussianInt) [NeZero q] (a : Residue q)
    (i j k l : ℤ) :
    (∑ r : (Residue q)ˣ, phase (center q a) ((liftRep q r.val)^2) *
      ((κ * rectCount X i j k l / unitCount q:ℝ):ℂ)) =
      (rectCount X i j k l:ℂ) * mainCoef κ q a := by
  rw [← sum_mul, mainCoef, gaussMean_eq]
  push_cast
  ring

theorem rect_units_bound (κ : ℝ) (X : ℕ) (q : GaussianInt) [NeZero q] (a : Residue q)
    (i j k l : ℤ) (E : ℝ)
    (hr : ∀ r : (Residue q)ˣ,
        |primeRectLog X q r i j k l - κ * rectCount X i j k l / unitCount q| ≤ E) :
    ‖(∑ p ∈ (primeBox X).filter (inRect i j k l) with IsUnit (proj q p), coeffTerm q a p) -
      (rectCount X i j k l:ℂ) * mainCoef κ q a‖ ≤ (unitCount q:ℝ) * E := by
  rw [split_units, ← rect_rescale, ← sum_sub_distrib]
  apply (norm_sum_le_of_le _ (n := fun _ => E) ?_).trans_eq
  · rw [sum_const, card_univ, card_units, nsmul_eq_mul]
  · intro r _
    rw [rect_group, ← mul_sub, norm_mul, phase_norm, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hr r

theorem rect_discrepancy {X : ℕ} {Q : ℝ} (hX : 1 ≤ (X:ℝ)) (hL : 1 ≤ log X)
    (hQ : 1 ≤ Q) (κ : ℝ) (q : GaussianInt) [NeZero q] (hq : ‖(q:ℂ)‖ ≤ Q)
    (a : Residue q) (E : ℝ) (hE : 0 ≤ E)
    (hr : ∀ r : (Residue q)ˣ, ∀ i j k l : ℤ,
        |primeRectLog X q r i j k l - κ * rectCount X i j k l / unitCount q| ≤ E)
    (i j k l : ℤ) :
    ‖∑ z ∈ (box X).filter (inRect i j k l), discrepancy κ q a z‖ ≤
      Q^2 * E + 36 * Q^2 * log X := by
  let s := (primeBox X).filter (inRect i j k l)
  have he : (∑ z ∈ (box X).filter (inRect i j k l), discrepancy κ q a z) =
      (∑ z ∈ s, coeffTerm q a z) - (rectCount X i j k l:ℂ) * mainCoef κ q a := by
    unfold discrepancy
    rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    unfold s primeBox rectCount
    rw [filter_filter, filter_filter]
    congr 2
    ext z
    simp only [mem_filter]
    tauto
  rw [he, ← sum_filter_add_sum_filter_not s (fun p => IsUnit (proj q p)), add_sub_right_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (omit_nonunits hX hL hQ q hq a (filter_subset _ _))
  exact (rect_units_bound κ X q a i j k l E (fun r => hr r i j k l)).trans
    (mul_le_mul_of_nonneg_right ((unitCount_bound _).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)) hE)

end
end GaussianFive

end

section

namespace GaussianFive.Abel
open Finset
open scoped Classical
noncomputable section

def diff (N : ℤ) (g : ℤ → ℂ) (i : ℤ) := if i = N then g i else g i - g (i+1)

def diff₂ (N : ℤ) (F : ℤ → ℤ → ℂ) (i j : ℤ) := diff N (fun y => diff N (fun x => F x y) i) j

theorem telescope (g : ℤ → ℂ) {a N : ℤ} (ha : a ≤ N) :
    ∑ i ∈ Icc a N, diff N g i = g a := by
  have hs : (∑ i ∈ Ico a N, g (i+1)) = ∑ i ∈ Ioc a N, g i := by
    refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
    · intro i h
      rw [mem_Ico] at h
      rw [mem_Ioc]
      omega
    · intro i h
      rw [mem_Ioc] at h
      rw [mem_Ico]
      omega
    · intros
      omega
    · intros
      omega
    · intros
      rfl
  have he : ∑ i ∈ Ico a N, diff N g i = ∑ i ∈ Ico a N, (g i - g (i+1)) := by
    exact sum_congr rfl fun i hi => ite_eq_right (mem_Ico.mp hi).2.ne
  have hf : (∑ i ∈ Icc a N, g i) = g a + ∑ i ∈ Ioc a N, g i := by
    rw [← insert_left_Ioc ha, sum_insert (by simp)]
  rw [sum_Icc_eq_sum_Ico_add _ ha] at hf ⊢
  rw [he, sum_sub_distrib, hs, diff, ite_eq_left rfl]
  linear_combination hf

theorem recover {N : ℤ} (F : ℤ → ℤ → ℂ) (a b : ℤ)
    (ha : -N ≤ a ∧ a ≤ N) (hb : -N ≤ b ∧ b ≤ N) :
    ∑ i ∈ Icc (-N) N, ∑ j ∈ Icc (-N) N,
      (if a ≤ i ∧ b ≤ j then diff₂ N F i j else 0) = F a b := by
  have hf (x : ℤ) (h : -N ≤ x) : (Icc (-N) N).filter (x ≤ ·) = Icc x N := by
    ext y
    simp only [mem_filter, mem_Icc]
    omega
  have ht (i : ℤ) : (∑ j ∈ Icc (-N) N,
      (if a ≤ i ∧ b ≤ j then diff₂ N F i j else 0)) =
        if a ≤ i then diff N (fun x => F x b) i else 0 := by
    by_cases hi : a ≤ i
    · simp only [hi, true_and, ite_true]
      rw [← sum_filter, hf _ hb.1]
      exact telescope _ hb.2
    · simp [hi]
  simp_rw [ht]
  rw [← sum_filter, hf _ ha.1]
  exact telescope _ ha.2

theorem sum_parts (X : ℕ) (w : GaussianInt → ℂ) (F : ℤ → ℤ → ℂ) :
    ∑ z ∈ box X, w z * F z.re z.im =
      ∑ i ∈ Icc (-(X:ℤ)) X, ∑ j ∈ Icc (-(X:ℤ)) X, diff₂ X F i j *
        (∑ z ∈ (box X).filter (inRect (-(X:ℤ)) i (-(X:ℤ)) j), w z) := by
  let S := Icc (-(X:ℤ)) (X:ℤ)
  let G (z : GaussianInt) (i j : ℤ) :=
    diff₂ X F i j * (if inRect (-(X:ℤ)) i (-(X:ℤ)) j z then w z else 0)
  have he (z : GaussianInt) (hz : z ∈ box X) :
      w z * F z.re z.im = ∑ i ∈ S, ∑ j ∈ S, G z i j := by
    rw [mem_box] at hz
    have ha : -(X:ℤ) ≤ z.re ∧ z.re ≤ X := by omega
    have hb : -(X:ℤ) ≤ z.im ∧ z.im ≤ X := by omega
    rw [← recover F z.re z.im ha hb, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [G, inRect, ha.1, hb.1, true_and]
    split_ifs <;> ring
  rw [sum_congr rfl he, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_filter, mul_sum]

theorem sum_parts_le (X : ℕ) (w : GaussianInt → ℂ) (F : ℤ → ℤ → ℂ)
    (v : ℤ → ℝ) (E : ℝ)
    (hB : ∀ a b c d : ℤ, ‖∑ z ∈ (box X).filter (inRect a b c d), w z‖ ≤ E)
    (hF : ∀ i ∈ Icc (-(X:ℤ)) X, ∀ j ∈ Icc (-(X:ℤ)) X,
          ‖diff₂ X F i j‖ ≤ v i * v j) :
    ‖∑ z ∈ box X, w z * F z.re z.im‖ ≤ (∑ i ∈ Icc (-(X:ℤ)) X, v i)^2 * E := by
  rw [sum_parts, sq, sum_mul_sum, sum_mul]
  apply norm_sum_le_of_le
  intro i hi
  rw [sum_mul]
  apply norm_sum_le_of_le
  intro j hj
  rw [norm_mul]
  exact mul_le_mul (hF i hi j hj) (hB _ _ _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (hF i hi j hj))

end
end GaussianFive.Abel

end

section

namespace GaussianFive.Abel
open Finset Real
open scoped Classical
noncomputable section

def qF (β : ℂ) (z : GaussianInt) : ℂ := phase β (z^2)

def inc (z d : GaussianInt) : GaussianInt := (2*z + d)*d

theorem shift (β : ℂ) (z d : GaussianInt) : qF β (z+d) = qF β z * phase β (inc z d) := by
  rw [qF, qF, ← phase_add, inc]
  congr 1
  ring

theorem shift₂ (β : ℂ) (z d e : GaussianInt) :
    qF β z - qF β (z+d) - (qF β (z+e) - qF β (z+d+e)) =
      qF β z * (phase β (inc z d) - 1) * (phase β (inc z e) - 1) +
      qF β (z+d) * phase β (inc z e) * (phase β (2*d*e) - 1) := by
  rw [shift β (z+d) e, shift β z d, shift β z e,
      show inc (z+d) e = inc z e + 2*d*e by unfold inc; ring, phase_add]
  ring

variable {β : ℂ} {X Q : ℝ} {z d e : GaussianInt}

theorem inc_bound (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hb : ‖β‖ ≤ Q / X^2)
    (hz : ‖(z:ℂ)‖ ≤ 2*X) (hd : ‖(d:ℂ)‖ = 1) :
    ‖phase β (inc z d) - 1‖ ≤ 40 * Q / X := by
  have hx : 0 < X := by linarith
  have hq : 0 < Q := by linarith
  have h : ‖(inc z d:ℂ)‖ ≤ 5 * X := by
    rw [inc, GaussianInt.toComplex_mul, norm_mul, hd, mul_one, GaussianInt.toComplex_add]
    apply (norm_add_le _ _).trans
    rw [GaussianInt.toComplex_mul, norm_mul, map_ofNat, Complex.norm_ofNat, hd]
    linarith
  apply (phase_close _ _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)) h
    (by positivity) (by positivity)).trans_eq
  field_simp
  norm_num

theorem first_bound (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hb : ‖β‖ ≤ Q / X^2)
    (hz : ‖(z:ℂ)‖ ≤ 2*X) (hd : ‖(d:ℂ)‖ = 1) :
    ‖qF β z - qF β (z+d)‖ ≤ 64 * Q / X := by
  rw [norm_sub_rev, shift, ← mul_sub_one, norm_mul, qF, phase_norm, one_mul]
  apply (inc_bound hX hQ hb hz hd).trans
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem second_bound (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hb : ‖β‖ ≤ Q / X^2)
    (hz : ‖(z:ℂ)‖ ≤ 2*X) (hd : ‖(d:ℂ)‖ = 1) (he : ‖(e:ℂ)‖ = 1) :
    ‖qF β z - qF β (z+d) - (qF β (z+e) - qF β (z+d+e))‖ ≤ (64 * Q / X)^2 := by
  have hx : 0 < X := by linarith
  have hq : 0 < Q := by linarith
  have h2 := phase_close β (2*d*e)
  rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul, map_ofNat, norm_mul, norm_mul,
      Complex.norm_ofNat, hd, he, mul_one, mul_one] at h2
  rw [shift₂]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, norm_mul, qF, qF, phase_norm, phase_norm, phase_norm,
    one_mul, one_mul, one_mul]
  apply (add_le_add (mul_le_mul (inc_bound hX hQ hb hz hd) (inc_bound hX hQ hb hz he)
    (by positivity) (by positivity)) (h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)) (by norm_num)))).trans
  field_simp
  nlinarith

theorem gi_norm : ‖(gi:ℂ)‖ = 1 := by
  rw [gi, GaussianInt.toComplex_def']
  simp

end
end GaussianFive.Abel

end

section

namespace GaussianFive.Abel
open Finset Real
open scoped Classical
noncomputable section

def v (X : ℕ) (Q : ℝ) (i : ℤ) : ℝ := if i = X then 1 else 64 * Q / X
def quad (β : ℂ) (i j : ℤ) : ℂ := qF β ⟨i,j⟩

theorem variation {X : ℕ} {Q : ℝ} (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ Q) :
    ∑ i ∈ Icc (-(X:ℤ)) X, v X Q i ≤ 129 * Q := by
  have ht : ∑ i ∈ Ico (-(X:ℤ)) X, v X Q i =
      ∑ _i ∈ Ico (-(X:ℤ)) X, (64 * Q / X) :=
    sum_congr rfl fun _ hi => ite_eq_right (mem_Ico.mp hi).2.ne
  have hx : 0 < (X:ℝ) := by linarith
  rw [sum_Icc_eq_sum_Ico_add _ (by omega), ht, sum_const, nsmul_eq_mul, Int.card_Ico,
    show ((X:ℤ) - -(X:ℤ)).toNat = 2 * X by omega]
  rw [v, ite_eq_left rfl]
  push_cast
  have he : 2 * (X:ℝ) * (64 * Q / X) = 128 * Q := by field_simp; ring
  linarith

theorem diff₂_le {β : ℂ} {X : ℕ} {Q : ℝ} (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ Q)
    (hb : ‖β‖ ≤ Q / (X:ℝ)^2) (i : ℤ) (hi : i ∈ Icc (-(X:ℤ)) X)
    (j : ℤ) (hj : j ∈ Icc (-(X:ℤ)) X) :
    ‖diff₂ X (quad β) i j‖ ≤ v X Q i * v X Q j := by
  let z : GaussianInt := ⟨i,j⟩
  have hz : ‖(z:ℂ)‖ ≤ 2 * (X:ℝ) := by
    apply box_norm
    rw [mem_box]
    rw [mem_Icc] at hi hj
    change i.natAbs ≤ X ∧ j.natAbs ≤ X
    omega
  have hd : ‖((1 : GaussianInt):ℂ)‖ = 1 := by simp
  have ha : (⟨i+1,j⟩ : GaussianInt) = z+1 := by ext <;> simp [z]
  have hb' : (⟨i,j+1⟩ : GaussianInt) = z+gi := by ext <;> simp [z,gi]
  have hc : (⟨i+1,j+1⟩ : GaussianInt) = z+1+gi := by ext <;> simp [z,gi]
  by_cases h : i = (X:ℤ)
  · by_cases k : j = (X:ℤ)
    · simp only [diff₂, diff, v, ite_eq_left h, ite_eq_left k, one_mul, quad, qF, phase_norm, le_refl]
    · simp only [diff₂, diff, v, ite_eq_left h, ite_eq_right k, one_mul, quad, hb']
      exact first_bound hX hQ hb hz gi_norm
  · by_cases k : j = (X:ℤ)
    · simp only [diff₂, diff, v, ite_eq_right h, ite_eq_left k, mul_one, quad, ha]
      exact first_bound hX hQ hb hz hd
    · simp only [diff₂, diff, v, ite_eq_right h, ite_eq_right k, quad, ha, hb', hc]
      exact (second_bound hX hQ hb hz hd gi_norm).trans_eq (sq _)

theorem twist {β : ℂ} {X : ℕ} {Q : ℝ} (hX : 1 ≤ (X:ℝ)) (hQ : 1 ≤ Q)
    (hb : ‖β‖ ≤ Q / (X:ℝ)^2)
    (w : GaussianInt → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hB : ∀ a b c d : ℤ, ‖∑ z ∈ (box X).filter (inRect a b c d), w z‖ ≤ E) :
    ‖∑ z ∈ box X, w z * phase β (z^2)‖ ≤ (129*Q)^2 * E := by
  apply (sum_parts_le X w (quad β) (v X Q) E hB (diff₂_le hX hQ hb)).trans
  have hnon : 0 ≤ ∑ i ∈ Icc (-(X:ℤ)) X, v X Q i := by
    apply sum_nonneg
    intro i _
    unfold v
    split_ifs <;> positivity
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnon (variation hX hQ) 2) hE

end
end GaussianFive.Abel

end

section

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

theorem exact_discrepancy (κ : ℝ) (X : ℕ) (q : GaussianInt) [NeZero q] (a : Residue q)
    (β : ℂ) :
    primeSum X (center q a + β) - mainCoef κ q a * plainSum X β =
      ∑ z ∈ box X, discrepancy κ q a z * phase β (z^2) := by
  rw [primeSum, primeBox, plainSum, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [discrepancy, sub_mul, phase_add_left, coeffTerm]
  split_ifs <;> ring

theorem major_numeric {X L Q : ℝ} {B : ℕ} (hx : 1 ≤ X) (hl : 33282 ≤ L)
    (hq : 1 ≤ Q) (h : 36 * (Q^4 * L^B * L * L) ≤ X) :
    (129*Q)^2 * (Q^2 * (X^2 / (Q^4 * L^B * L)) + 36 * Q^2 * L) ≤ X^2 / L^B := by
  have ht : 0 < L := by linarith
  have hu : 0 < Q := by linarith
  have hb : 36 * L ≤ X^2 / (Q^4 * L^B * L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hm : 36 * Q^2 * L ≤ Q^2 * (X^2 / (Q^4 * L^B * L)) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hb (sq_nonneg Q)
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (sq_nonneg (129*Q))).trans
  field_simp
  nlinarith

def MajorEstimate (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ q : GaussianInt, ∀ [NeZero q],
    ‖(q:ℂ)‖ ≤ log X^A → ∀ a : Residue q, ∀ β : ℂ, ‖β‖ ≤ log X^A / (X:ℝ)^2 →
      ‖primeSum X (center q a + β) - mainCoef κ q a * plainSum X β‖ ≤
        (X:ℝ)^2 / log X^B

theorem major_estimate {κ : ℝ} (hr : RectSW κ) : MajorEstimate κ := by
  intro A B
  let J := A*4 + B + 1
  filter_upwards [hr A J, log_power_small 36 (J+1), log_large 33282,
      eventually_ge_atTop (1:ℕ)] with X hSW hp hL hx
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hl : 1 ≤ log X := by linarith
  have hq : 1 ≤ log X ^ A := one_le_pow₀ hl
  intro q inst hm a β hb
  rw [exact_discrepancy]
  have he := rect_discrepancy hx' hl hq κ q hm a ((X:ℝ)^2 / log X^J) (by positivity)
    (hSW q (NeZero.ne q) hm)
  apply (Abel.twist hx' hq hb (discrepancy κ q a) _ (by positivity) he).trans
  have hj : log X ^ J = (log X ^ A)^4 * log X^B * log X := by
    unfold J
    rw [pow_succ, pow_add, pow_mul]
  rw [pow_succ, hj] at hp
  rw [hj]
  exact major_numeric hx' hL hq hp

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

theorem major_other {κ : ℝ} (hm : MajorEstimate κ) (A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : GaussianInt, ∀ [NeZero q], ‖(q:ℂ)‖ ≤ log X^A →
      ∀ a : Residue q, ∀ β : ℂ, ‖β‖ ≤ log X^A / (X:ℝ)^2 →
      ‖primeSum (smallX X) (center q a + β) - mainCoef κ q a * plainSum (smallX X) β‖ ≤
        (X:ℝ)^2 / log X^B := by
  filter_upwards [smallX_grows.eventually (hm (2*A) (2*B)), smallX_props, log_large 1]
    with X hh hp hL
  obtain ⟨hY,hYX,_,_,hlog⟩ := hp
  have hl (k : ℕ) : log X^k ≤ log (smallX X)^(2*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hlog _
  have hy : (smallX X:ℝ)^2 ≤ (X:ℝ)^2 := pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hYX) _
  intro q inst hq a β hb
  apply (hh q (hq.trans (hl A)) a β (hb.trans ?_)).trans
  · exact div_le_div₀ (by positivity) hy (by positivity) (hl B)
  · exact div_le_div₀ ((by positivity : 0 ≤ log X^A).trans (hl A)) (hl A) (by positivity) hy

theorem plainSum_le {X Y : ℕ} (hX : 1 ≤ (X:ℝ)) (h : Y ≤ X) (β : ℂ) :
    ‖plainSum Y β‖ ≤ 9 * (X:ℝ)^2 := by
  rw [plainSum]
  apply (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) (fun _ _ => (phase_norm _ _).le)).trans
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact (Nat.cast_le.mpr (card_le_card (box_mono h))).trans (box_card_le hX)

theorem near_bounds {κ : ℝ} {X Y : ℕ} {B : ℕ} {q : GaussianInt} [NeZero q]
    {a : Residue q} {β : ℂ} (hκ : 0 < κ) (hX : 1 ≤ (X:ℝ)) (hYX : Y ≤ X)
    (hL : 9 * κ + 1 ≤ log X)
    (h : ‖primeSum Y (center q a + β) - mainCoef κ q a * plainSum Y β‖ ≤
          (X:ℝ)^2 / log X^B) :
    ‖primeSum Y (center q a + β)‖ ≤ log X * (X:ℝ)^2 ∧
      ‖mainCoef κ q a * plainSum Y β‖ ≤ log X * (X:ℝ)^2 := by
  have he : ‖mainCoef κ q a * plainSum Y β‖ ≤ κ * (9 * (X:ℝ)^2) := by
    rw [mainCoef, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
    exact mul_le_mul (mul_le_of_le_one_right hκ.le (gaussMean_norm_le q a))
      (plainSum_le hX hYX β) (norm_nonneg _) hκ.le
  have hu := mul_le_mul_of_nonneg_right hL (sq_nonneg (X:ℝ))
  refine ⟨?_,by linarith [sq_nonneg (X:ℝ)]⟩
  apply (norm_le_norm_add_norm_sub' _ (mainCoef κ q a * plainSum Y β)).trans
  have hd := div_le_self (sq_nonneg (X:ℝ)) (one_le_pow₀ (show 1 ≤ log X by linarith) (n := B))
  linarith

theorem power4_close {x y : ℂ} {M E : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (he : ‖x-y‖ ≤ E) : ‖x^4 - y^4‖ ≤ 4 * M^3 * E := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have hE : 0 ≤ E := (norm_nonneg _).trans he
  rw [show x^4-y^4 = (x-y)*(x+y)*(x^2+y^2) by ring, norm_mul, norm_mul]
  have h1 : ‖x+y‖ ≤ M+M := (norm_add_le _ _).trans (add_le_add hx hy)
  have h2 : ‖x^2+y^2‖ ≤ M^2+M^2 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  apply (mul_le_mul (mul_le_mul he h1 (norm_nonneg _) hE) h2 (norm_nonneg _) (by positivity)).trans_eq
  ring

theorem product_close {x y u v : ℂ} {M E : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hu : ‖u‖ ≤ M) (he : ‖x-y‖ ≤ E) (hf : ‖u-v‖ ≤ E) :
    ‖x^4 * u - y^4 * v‖ ≤ 5 * M^4 * E := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have hE : 0 ≤ E := (norm_nonneg _).trans he
  rw [show x^4*u-y^4*v=(x^4-y^4)*u+y^4*(u-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow]
  apply (add_le_add (mul_le_mul (power4_close hx hy he) hu (norm_nonneg _) (by positivity))
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy 4) hf (norm_nonneg _) (by positivity))).trans_eq
  ring

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

def archPiece (X Y : ℕ) (z : GaussianInt) (β : ℂ) :=
  plainSum X β^4 * plainSum Y β * phase β (-z)

def fracPiece {Q : ℝ} (z : GaussianInt) (r : Frac Q) :=
  singularTerm z r.q r.snd.val

def approxTerm {Q : ℝ} (κ : ℝ) (X Y : ℕ) (z : GaussianInt) (r : Frac Q) (β : ℂ) :=
  (κ:ℂ)^5 * fracPiece z r * archPiece X Y z β

def truncSeries (z : GaussianInt) (Q : ℝ) := ∑ d ∈ denomSet Q, assocCoeff z d

def centralSum (X Y : ℕ) (z W : GaussianInt) (δ : ℝ) :=
  ∑ h ∈ disc (δ*‖(W:ℂ)‖), archPiece X Y z (offset W h)

def modelSum (κ : ℝ) (X Y : ℕ) (z W : GaussianInt) (Q δ : ℝ) :=
  (κ:ℂ)^5 * truncSeries z Q * centralSum X Y z W δ

theorem sum_fracPiece (z : GaussianInt) (Q : ℝ) :
    ∑ r : Frac Q, fracPiece z r = truncSeries z Q := by
  rw [Fintype.sum_sigma, truncSeries, ← sum_coe_sort (denomSet Q) (assocCoeff z)]
  apply sum_congr rfl
  intro d _
  rw [assocCoeff_eq]
  rfl

theorem sum_approx (κ : ℝ) (X Y : ℕ) (z W : GaussianInt) (Q δ : ℝ) :
    (∑ p : ArcIndex W Q δ, approxTerm κ X Y z p.1 (offset W p.2.val)) =
      modelSum κ X Y z W Q δ := by
  rw [Fintype.sum_prod_type, modelSum, ← sum_fracPiece, mul_sum, sum_mul]
  apply sum_congr rfl
  intro r _
  rw [centralSum, ← sum_coe_sort (disc (δ*‖(W:ℂ)‖)) (fun h => archPiece X Y z (offset W h)), mul_sum]
  rfl

theorem approx_split {Q : ℝ} (κ : ℝ) (X Y : ℕ) (z : GaussianInt) (r : Frac Q) (β : ℂ) :
    approxTerm κ X Y z r β =
      (mainCoef κ r.q r.snd.val * plainSum X β)^4 *
      (mainCoef κ r.q r.snd.val * plainSum Y β) * phase (r.point+β) (-z) := by
  rw [approxTerm, fracPiece, archPiece, singularTerm_eq, mainCoef, Frac.point_eq, phase_add_left]
  ring

theorem approx_error {κ : ℝ} (hκ : 0 < κ) (hm : MajorEstimate κ) (A B : ℕ) (z : GaussianInt) :
    ∀ᶠ X : ℕ in atTop, ∀ r : Frac (log X ^ A), ∀ β : ℂ, ‖β‖ ≤ log X^A / (X:ℝ)^2 →
      ‖integrand X (smallX X) z (r.point + β) - approxTerm κ X (smallX X) z r β‖ ≤
        5 * (log X * (X:ℝ)^2)^4 * ((X:ℝ)^2 / log X^B) := by
  filter_upwards [hm A B, major_other hm A B, smallX_props, log_large (9*κ+1),
      eventually_ge_atTop (1:ℕ)] with X hx hy hp hL x
  intro r β hb
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast x
  have he := hx r.q r.bound r.snd.val β hb
  have hf := hy r.q r.bound r.snd.val β hb
  obtain ⟨hu,hv⟩ := near_bounds hκ hX le_rfl hL he
  have hw := (near_bounds hκ hX hp.2.1 hL hf).1
  rw [integrand, approx_split, ← sub_mul, norm_mul, phase_norm, mul_one, Frac.point_eq]
  exact product_close hu hv hw he hf

theorem arc_card {Q δ : ℝ} {W : GaussianInt} (hQ : 1 ≤ Q)
    (hδ : 1 ≤ δ*‖(W:ℂ)‖) :
    (Fintype.card (ArcIndex W Q δ):ℝ) ≤ 81 * Q^4 * (δ*‖(W:ℂ)‖)^2 := by
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  apply (mul_le_mul (frac_card hQ) (disc_upper hδ) (by positivity) (by positivity)).trans_eq
  ring

end
end GaussianFive

end

section

namespace GaussianFive
open Finset Real Filter
open scoped Classical
noncomputable section

def majorGrid (W : GaussianInt) [NeZero W] (Q δ : ℝ) : Finset (Residue W) :=
  (univ : Finset (ArcIndex W Q δ)).image addrMap

theorem sum_major {W : GaussianInt} [NeZero W] {Q δ : ℝ} (hc : Covers Q W) (hQ : 0 ≤ Q)
    (hδ : 2 * δ * Q^2 < 1) (X Y : ℕ) (z : GaussianInt) :
    (∑ a ∈ majorGrid W Q δ, integrand X Y z (center W a)) =
      ∑ p : ArcIndex W Q δ, integrand X Y z (arcPoint W p.1 p.2.val) := by
  rw [majorGrid, sum_image (addrMap_inj hc hQ hδ).injOn]
  exact sum_congr rfl fun p _ => value_on_grid hc p X Y z

theorem numeric_arc {L X W : ℝ} (hL : 0 < L) (hX : 0 < X) (A : ℕ) :
    81 * (L^A)^4 * (L^A / X^2 * W)^2 * (5 * (L * X^2)^4 * (X^2 / L^(A*6+37))) =
      405 * W^2 * X^6 / L^33 := by
  rw [pow_add, pow_mul]
  field_simp
  ring

def FullGrid (W : GaussianInt) [NeZero W] (X : ℕ) (z : GaussianInt) : ℂ :=
  ∑ a : Residue W, integrand X (smallX X) z (center W a)

theorem arc_parameters {W : GaussianInt} {X : ℕ} {Q : ℝ} (hX : 2 ≤ (X:ℝ))
    (hQ : 1 ≤ Q) (hs : 2 * Q^3 ≤ X) (hW : 16 * (X:ℝ)^2 < ‖(W:ℂ)‖) :
    2 * (Q / (X:ℝ)^2) * Q^2 < 1 ∧ 1 ≤ Q / (X:ℝ)^2 * ‖(W:ℂ)‖ := by
  have hx : 0 < (X:ℝ) := by linarith
  constructor
  · field_simp
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    have h := le_mul_of_one_le_left (norm_nonneg (W:ℂ)) hQ
    nlinarith

theorem grid_err {X Y : ℕ} {κ Q δ E : ℝ} {W z : GaussianInt} [NeZero W]
    (hc : Covers Q W) (hQ : 1 ≤ Q) (hδ : 2 * δ * Q^2 < 1)
    (hr : 1 ≤ δ * ‖(W:ℂ)‖) (hE : 0 ≤ E)
    (he : ∀ r : Frac Q, ∀ β : ℂ, ‖β‖ ≤ δ →
      ‖integrand X Y z (r.point + β) - approxTerm κ X Y z r β‖ ≤ E) :
    ‖(∑ a ∈ majorGrid W Q δ, integrand X Y z (center W a)) - modelSum κ X Y z W Q δ‖ ≤
      81 * Q^4 * (δ * ‖(W:ℂ)‖)^2 * E := by
  rw [sum_major hc (by linarith) hδ, ← sum_approx, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _p : ArcIndex W Q δ, E := by
      apply norm_sum_le_of_le
      intro p _
      exact he p.1 (offset W p.2.val) (offset_small p.2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right (arc_card hQ hr) hE


theorem integrated_major {κ : ℝ} (hκ : 0 < κ) (hm : MajorEstimate κ) (A : ℕ) (z : GaussianInt) :
    ∀ᶠ X : ℕ in atTop, ∀ W : GaussianInt, ∀ [NeZero W],
    Covers (log X ^ A) W → 16 * (X:ℝ)^2 < ‖(W:ℂ)‖ →
      ‖(∑ a ∈ majorGrid W (log X^A) (log X^A / (X:ℝ)^2),
          integrand X (smallX X) z (center W a)) -
        modelSum κ X (smallX X) z W (log X^A) (log X^A / (X:ℝ)^2)‖ ≤
          405 * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / log X^33 := by
  filter_upwards [approx_error hκ hm A (A*6+37) z, log_large 1,
    log_power_small 2 (A*3), eventually_ge_atTop (2:ℕ)] with X he hL hq hx
  intro W inst hc hW
  have hX : 2 ≤ (X:ℝ) := by exact_mod_cast hx
  have hQ : 1 ≤ log X^A := one_le_pow₀ hL
  rw [pow_mul] at hq
  obtain ⟨hδ,hr⟩ := arc_parameters hX hQ hq hW
  exact (grid_err hc hQ hδ hr (by positivity) he).trans_eq
    (numeric_arc (by positivity) (by positivity) A)

theorem approximation {κ K : ℝ} {A : ℕ} (hκ : 0 < κ) (hm : MajorEstimate κ)
    (hK : 0 < K) (hn : MinorEstimate A K) (z : GaussianInt) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ W : GaussianInt, ∀ [NeZero W],
      Covers (log X ^ A) W → 16 * (X:ℝ)^2 < ‖(W:ℂ)‖ →
      ‖FullGrid W X z - modelSum κ X (smallX X) z W (log X^A) (log X^A / (X:ℝ)^2)‖ ≤
        C * ‖(W:ℂ)‖^2 * (X:ℝ)^6 / log X^33 := by
  obtain ⟨C,hC,hs⟩ := integrated_minor hK hn
  refine ⟨C+405, by positivity, ?_⟩
  filter_upwards [hs, integrated_major hκ hm A z, smallX_props, log_large 1,
    eventually_ge_atTop (1:ℕ)] with X hs' ht hY hL hx
  intro W inst hc hW
  let s := majorGrid W (log X^A) (log X^A / (X:ℝ)^2)
  have hsub := subset_univ s
  have he (a : Residue W) (ha : a ∈ univ \ s) : ¬ NearRational X A (center W a) := by
    intro h
    obtain ⟨p,hp⟩ := near_included hc h
    exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨p,mem_univ _,hp⟩)
  have hu := hs' (by exact_mod_cast hx) hL _ hY.2.1 W hW z _ he
  rw [FullGrid, ← sum_sdiff hsub, add_sub_assoc]
  apply (norm_add_le _ _).trans
  apply (add_le_add hu (ht W hc hW)).trans_eq
  ring

end
end GaussianFive

end
