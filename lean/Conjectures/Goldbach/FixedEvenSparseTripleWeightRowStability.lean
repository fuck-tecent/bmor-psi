import Mathlib
open Finset

private lemma rowSq {t : ℕ} (w x : Fin t → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j, w j * x j)^2 ≤ (∑ j, w j) * ∑ j, w j * (x j)^2 := by
  let R := ∑ j, w j
  let T := ∑ j, w j * x j
  by_cases h : 0 < R
  · apply le_of_mul_le_mul_left _ h
    have hp : 0 ≤ ∑ j, w j * (R * x j - T)^2 :=
      sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    have eq : (∑ j, w j * (R * x j - T)^2) =
        R^2 * (∑ j, w j * (x j)^2) - 2*R*T * T + T^2 * R := by
      conv_rhs =>
        arg 1
        arg 2
        arg 2
        unfold T
      conv_rhs =>
        arg 2
        arg 2
        unfold R
      conv_rhs =>
        arg 2
        rw [mul_sum]
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    rw [eq] at hp
    change R * T^2 ≤ R * (R * _)
    nlinarith only [hp]
  · have he : ∀ j, w j = 0 := fun j => le_antisymm
      ((single_le_sum (f:=w) (fun i _ => hw i) (mem_univ j)).trans (le_of_not_gt h)) (hw j)
    simp [he]

private lemma tripleAux {x y z d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hx : |x-1| ≤ d) (hy : |y-1| ≤ d) (hz : |z-1| ≤ d) :
    (x*y*z-1)^2 ≤ ((1+d)^3-1)^2 := by
  rw [abs_le] at hx hy hz
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have hz' : 0 ≤ z := by linarith
  have h₁ : (1-d)^3 ≤ x*y*z := by
    rw [pow_succ,sq]; gcongr <;> linarith
  have h₂ : x*y*z ≤ (1+d)^3 := by
    rw [pow_succ,sq]; gcongr <;> linarith
  apply sq_le_sq.mpr
  exact le_trans (abs_le.mpr ⟨by nlinarith [sq_nonneg d],by linarith⟩) (le_abs_self ((1+d)^3-1))


theorem Conjectures.Goldbach.FixedEvenSparseTripleWeightRowStability : (by
  classical
  exact ∀ (m n t : ℕ) (w : Fin m → Fin t → ℝ)
    (a b c : Fin m → Fin t → Fin n) (E : Finset (Fin n))
    (u : Fin n → ℝ) (δ : ℝ),
    (∀ i j, 0 ≤ w i j) → 0 ≤ δ → δ ≤ 1 →
    (∀ v, 0 ≤ u v ∧ u v ≤ 2) →
    (∀ v, v ∉ E → |u v - 1| ≤ δ) →
    let R := fun i => ∑ j, w i j
    let T := fun i => ∑ j, w i j * u (a i j) * u (b i j) * u (c i j)
    let D := fun v => ∑ i, R i *
      (∑ j, if a i j = v ∨ b i j = v ∨ c i j = v then w i j else 0)
    let C := ((1 + δ)^3 - 1)^2
    (∑ i, (T i - R i)^2) ≤
      C * (∑ i, (R i)^2) + (49 - C) * (∑ v ∈ E, D v)) := by
  classical
  intro m n t w a b c E u δ hw hd hd' hu he R T D C
  let X := fun i j => u (a i j) * u (b i j) * u (c i j) - 1
  let V := fun i j v => if a i j = v ∨ b i j = v ∨ c i j = v then w i j else 0
  have hC : C ≤ 49 := by
    have h : (1+δ)^3 ≤ (2:ℝ)^3 := by gcongr; linarith
    have h' : 0 ≤ (1+δ)^3 := by positivity
    unfold C; norm_num at h; nlinarith
  have hn : ∀ i j v, 0 ≤ V i j v := by
    intro i j v; unfold V; split <;> simp [hw]
  have step (i j) : w i j * X i j ^ 2 ≤
      C * w i j + (49-C)*(∑ v ∈ E, V i j v) := by
    by_cases h : a i j ∈ E ∨ b i j ∈ E ∨ c i j ∈ E
    · have hl : w i j ≤ ∑ v ∈ E, V i j v := by
        rcases h with h|h|h
        · simpa [V] using single_le_sum (f:=V i j) (fun v _ => hn i j v) h
        · simpa [V] using single_le_sum (f:=V i j) (fun v _ => hn i j v) h
        · simpa [V] using single_le_sum (f:=V i j) (fun v _ => hn i j v) h
      have h0 := (hu (a i j)).1
      have h1 := (hu (b i j)).1
      have h2 := (hu (c i j)).1
      have hp : u (a i j)*u (b i j)*u (c i j) ≤ 2*2*2 := by
        gcongr <;> exact (hu _).2
      have hX : X i j ^ 2 ≤ 49 := by
        unfold X
        nlinarith [mul_nonneg (mul_nonneg h0 h1) h2]
      nlinarith only [mul_le_mul_of_nonneg_left hX (hw i j),
        mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hC)]
    · push Not at h
      have hX : X i j ^ 2 ≤ C := tripleAux hd hd' (he _ h.1) (he _ h.2.1) (he _ h.2.2)
      exact (mul_le_mul_of_nonneg_left hX (hw i j)).trans (by
        rw [mul_comm (w i j)]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hC)
          (sum_nonneg (fun v _ => hn i j v))))
  have hD : (∑ v ∈ E, D v) = ∑ i, R i * ∑ j, ∑ v ∈ E, V i j v := by
    unfold D
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sum_comm]
  rw [hD,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have heq : T i - R i = ∑ j, w i j * X i j := by
    unfold T R
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by unfold X; ring)
  rw [heq]
  have h := sum_le_sum (s:=univ) (fun j _ => step i j)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have hR : 0 ≤ R i := sum_nonneg (fun j _ => hw i j)
  refine (rowSq _ _ (hw i)).trans ((mul_le_mul_of_nonneg_left h hR).trans_eq ?_)
  unfold R
  ring
