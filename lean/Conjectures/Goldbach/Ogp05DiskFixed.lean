import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll

open Real GaussDisk

namespace Conjectures.Goldbach.Ogp05DiskFixed_aux

lemma small_bound {X : ℝ} {f g : Fn} (hf : B f) (hg : B g) (hX : 3 ≤ X) (η q β : G) :
    ‖corr X f g η q β‖ / (π * X) ≤ 47 := by
  classical
  have hx : 0 < X := by linarith
  have hd := disk_le (show 1 ≤ X by linarith)
  have hc : ((coset X q β).card : ℝ) ≤ 47*X :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hd
  rw [div_le_iff₀ (by positivity)]
  refine ((corr_le hf hg X η q β).trans hc).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx.le
    (by linarith only [Real.pi_gt_three])) (by norm_num)

lemma weaken {L l d : ℝ} (hl : 0 < l)
    (he : L = min (l^(1/200000 : ℝ)) (Real.exp (d/40))) :
    L^(-b/2) ≤ Real.exp (-b*d/80) + l^(-b/400000) := by
  have hp := Real.exp_pos (-b*d/80)
  have hq := Real.rpow_pos_of_pos hl (-b/400000)
  rcases le_total (l^(1/200000 : ℝ)) (Real.exp (d/40)) with h|h
  · rw [he,min_eq_left h,← Real.rpow_mul hl.le,
      show (1/200000:ℝ)*(-b/2) = -b/400000 by ring]
    exact le_add_of_nonneg_left hp.le
  · rw [he,min_eq_right h,← Real.exp_mul,show d/40 * (-b/2) = -b*d/80 by ring]
    exact le_add_of_nonneg_right hq.le

lemma absorb {K R L A : ℝ} (hK : 0 < K) (hr : R ≤ 47)
    (ha : 1 ≤ A) (hl : 0 < L) (h : A ≤ L → R ≤ K * L^(-b)) :
    R ≤ (K + 47 * A^b) * L^(-b) ∧ R ≤ (K + 47 * A^b) * L^(-b/2) := by
  have hb := b_pos
  have ha0 : 0 < A := by linarith
  have hk : K ≤ K + 47 * A^b := le_add_of_nonneg_right (by positivity)
  have hmain : R ≤ (K + 47 * A^b) * L^(-b) := by
    by_cases ht : A ≤ L
    · exact (h ht).trans (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul hr (Real.rpow_le_rpow hl.le (le_of_not_ge ht) hb.le)
      (by positivity) (by norm_num)).trans (le_add_of_nonneg_left hK.le)
  refine ⟨hmain,?_⟩
  rcases le_total 1 L with h1|h1
  · exact hmain.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity))
  have h47 : 47 ≤ K + 47 * A^b := by
    linarith only [hK, Real.one_le_rpow ha hb.le]
  exact (hr.trans h47).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl h1 (by linarith)))

end Conjectures.Goldbach.Ogp05DiskFixed_aux

open Conjectures.Goldbach.Ogp05DiskFixed_aux

theorem Conjectures.Goldbach.Ogp05DiskFixed : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ η q : GaussianInt, η ≠ 0 → q ≠ 0 → ∃ C : ℝ, 0 < C ∧ ∀ (X Q M T : ℝ) (f g : GaussianInt → ℂ) (j : ℕ) (β : GaussianInt),
    3 ≤ X → B f → B g → J f j →
    let l := Real.log X
    let b := 1/(200*1000*Real.exp 1000)
    let d := D X Q M T f j
    let L := min (l^(1/200000 : ℝ)) (Real.exp (d/40))
    l^(4/200000 : ℝ) ≤ Q → 4*l^(30/200000 : ℝ)*Real.sqrt X + 20*l ≤ min M T →

    let R := ‖∑' z : GaussianInt, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(Real.pi*X)
    R ≤ C*L^(-b) ∧ N q * R ≤ C*(Real.exp (-b*d/80)+l^(-b/400000))) := by
  classical
  intro normG inc mult units dist η q hη hq
  obtain ⟨K,hK,h⟩ := Conjectures.Goldbach.Ogp05DiskAll
  let A := N η ^ (100:ℝ)
  have hA : 1 ≤ A := Real.one_le_rpow (N_ge hη) (by norm_num)
  let C := K + 47 * A^b
  have hC : 0 < C := by
    unfold C
    have : 0 < A := by linarith
    positivity
  have hqn := N_ge hq
  refine ⟨N q * C, mul_pos (N_pos hq) hC, ?_⟩
  intro X Q M T f g j β hX hf hg hu l b' d L hQ hMT R
  have hl : 0 < l := Real.log_pos (by linarith : 1 < X)
  have hL : 0 < L := lt_min (Real.rpow_pos_of_pos hl _) (Real.exp_pos _)
  have hr : R ≤ 47 := by
    change ‖∑' z : G, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(π*X) ≤ 47
    rw [corr_sum]
    exact small_bound hf hg hX η q β
  have hlarge : A ≤ L → R ≤ K * L^(-b) := by
    intro ht
    have hη' : N η ≤ L^(1/100:ℝ) := by
      have ht' := Real.rpow_le_rpow (by unfold A; have := N_nn η; positivity) ht
        (show (0:ℝ) ≤ 1/100 by norm_num)
      rw [show A = N η ^ (100:ℝ) from rfl, ← Real.rpow_mul (N_nn η),
        show (100:ℝ) * (1/100) = 1 by norm_num, Real.rpow_one] at ht'
      exact ht'
    exact h X Q M T f g j β hX hf hg hu hQ hMT η q (N_ge hη) hη' hq
  obtain ⟨h1,h2⟩ := absorb hK hr hA hL hlarge
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC.le hqn)
      (Real.rpow_pos_of_pos hL _).le)
  · change N q * R ≤ N q * C * (Real.exp (-b*d/80) + l^(-b/400000))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left (weaken (L:=L) (d:=d) hl rfl) hC.le)) (N_nn q)
