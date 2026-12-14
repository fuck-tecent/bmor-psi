import Mathlib

namespace Conjectures.Goldbach.FixedEvenTensorCornerCancellation_aux

theorem triple {n : ℕ} (f : (Fin 3 → Fin n) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, f ![a,b,c] := by
  let e : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun y => ![y.1,y.2.1,y.2.2]
      left_inv := by intro x; funext r; fin_cases r <;> rfl
      right_inv := by intro y; rfl }
  rw [Fintype.sum_equiv e f (fun y => f (e.symm y)) (by simp)]
  simp only [Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 1000000 in
theorem mass {n : ℕ} (p : Fin 3 → Fin n → ℝ) (u : Fin 3 → ℝ)
    (hp : ∀ r j, 0 ≤ p r j) (hu : ∀ r j, p r j ≤ u r)
    (hs : ∀ r, ∑ j, p r j = 1) (hn : ∀ r, 0 ≤ u r)
    (g : (Fin 3 → Fin n) → ℝ)
    (hg : ∀ x, 0 ≤ g x)
    (he : ∀ x, Function.Injective x → g x = ∏ r, p r (x r)) :
    1 - (∑ r, u r) ≤ ∑ x, g x := by
  let T := fun a b c => p 0 a * p 1 b * p 2 c
  let B := fun a b c => (if b = a then p 0 a * u 1 else 0) * p 2 c
  let C := fun a b c => if c = b then p 0 a * p 1 b * u 2 else 0
  let D := fun a b c => if c = a then u 0 * p 1 b * p 2 a else 0
  have hT : ∑ a, ∑ b, ∑ c, T a b c = 1 := by
    simp [T, ← Finset.mul_sum, hs]
  have hB : ∑ a, ∑ b, ∑ c, B a b c = u 1 := by
    simp [B, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  have hC : ∑ a, ∑ b, ∑ c, C a b c = u 2 := by
    simp [C, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  have hD : ∑ a, ∑ b, ∑ c, D a b c = u 0 := by
    simp [D, ← Finset.mul_sum, ← Finset.sum_mul, hs]
  have point (a b c : Fin n) :
      T a b c ≤ g ![a,b,c] + B a b c + C a b c + D a b c := by
    have hb : 0 ≤ B a b c := by
      unfold B
      exact mul_nonneg (ite_nonneg (mul_nonneg (hp _ _) (hn _)) le_rfl) (hp _ _)
    have hc : 0 ≤ C a b c := by
      exact ite_nonneg (mul_nonneg (mul_nonneg (hp _ _) (hp _ _)) (hn _)) le_rfl
    have hd : 0 ≤ D a b c := by
      exact ite_nonneg (mul_nonneg (mul_nonneg (hn _) (hp _ _)) (hp _ _)) le_rfl
    have h := hg ![a,b,c]
    by_cases h1 : b = a
    · have hh : T a b c ≤ B a b c := by
        unfold T B
        rw [ite_eq_left h1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu _ _) (hp _ _)) (hp _ _)
      linarith
    by_cases h2 : c = b
    · have hh : T a b c ≤ C a b c := by
        unfold T C
        rw [ite_eq_left h2]
        exact mul_le_mul_of_nonneg_left (hu _ _) (mul_nonneg (hp _ _) (hp _ _))
      linarith
    by_cases h3 : c = a
    · have hh : T a b c ≤ D a b c := by
        unfold T D
        rw [ite_eq_left h3, h3]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu _ _) (hp _ _)) (hp _ _)
      linarith
    have hi : Function.Injective (![a,b,c] : Fin 3 → Fin n) := by
      intro j k
      fin_cases j <;> fin_cases k <;> simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]
    have hh : g ![a,b,c] = T a b c := by
      rw [he _ hi, Fin.prod_univ_three]
      rfl
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      Finset.sum_le_sum (s := Finset.univ) fun c _ => point a b c
  simp only [Finset.sum_add_distrib, hT, hB, hC, hD] at hh
  rw [triple, Fin.sum_univ_three]
  linarith

theorem corners (f : Finset (Fin 3) → ℝ) :
    ∑ D, f D = f ∅ + (f {0} + (f {1} + (f {2} + (f {0,1} + (f {0,2} +
      (f {1,2} + f {0,1,2})))))) := by
  rw [show (Finset.univ : Finset (Finset (Fin 3))) =
    {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

theorem eight (a b c d e f g h : ℂ) :
    ‖a - (b + (c + (d - (e + (f + (g - h))))))‖ ≤
    ‖a‖ + (‖b‖ + (‖c‖ + (‖d‖ + (‖e‖ + (‖f‖ + (‖g‖ + ‖h‖)))))) := by
  repeat' first | exact le_rfl | refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
                | refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)

end Conjectures.Goldbach.FixedEvenTensorCornerCancellation_aux

open Conjectures.Goldbach.FixedEvenTensorCornerCancellation_aux

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.FixedEvenTensorCornerCancellation : (by
  classical
  exact ∀ (n : ℕ) (a : Fin 3 → Fin n → ℕ) (A : Finset (Fin n)),
    let S := fun (i : Fin n) (r : Fin 3) =>
      Finset.univ.filter (fun j => a r j = a r i ∧ j ≠ i)
    (∀ i ∈ A, ∀ r, 6 ≤ (S i r).card) →
    let u := fun i r => 1 / ((S i r).card : ℝ)
    let b := fun i => ∑ r, u i r
    let p := fun i r j => if j ∈ S i r then u i r else 0
    let w := fun i (x : Fin 3 → Fin n) => ∏ r, p i r (x r)
    let g := fun i (x : Fin 3 → Fin n) => if Function.Injective x then w i x else 0
    let M := fun i => ∑ x : Fin 3 → Fin n, g i x
    let z := fun i (D : Finset (Fin 3)) (x : Fin 3 → Fin n) (r : Fin 3) =>
      if r ∈ D then x r else i
    ∀ (d : Fin n → ℂ) (κ : ℕ)
    (F : ℕ → Fin n → Fin n → ℂ) (H : Fin n → ℕ → Fin n → ℂ)
    (K : Fin n → Fin n → ℕ → ℂ) (G : (Fin 3 → Fin n) → ℤ), 1 ≤ κ →
    let lattice := fun v : ℤ => (2 : ℂ)^κ * (v : ℂ)
    let E := fun x : Fin 3 → Fin n =>
      (if x 0 = x 1 ∧ x 1 = x 2 then d (x 0) else 0) -
      (F (a 0 (x 0)) (x 1) (x 2) + H (x 0) (a 1 (x 1)) (x 2) +
       K (x 0) (x 1) (a 2 (x 2))) - lattice (G x)
    ∀ i ∈ A, 1 - b i ≤ M i ∧ 1 / 2 ≤ M i ∧
      (∀ x, g i x / M i ≤ 2 * w i x) ∧
      (∀ (D : Finset (Fin 3)) (y : Fin 3 → Fin n),
        (∑ x, if z i D x = y then g i x / M i else 0) ≤
          2 * (∑ x, if z i D x = y then w i x else 0)) ∧
      (∀ x, 0 < g i x →
        Metric.infDist (d i) (Set.range lattice) ≤
          ∑ D : Finset (Fin 3), ‖E (z i D x)‖)) := by
  classical
  intro n a A S hS u b p w g M z d κ F H K G _ lattice E i hi
  have hs (r : Fin 3) : (6 : ℝ) ≤ (S i r).card := by exact_mod_cast hS i hi r
  have hn (r : Fin 3) : 0 ≤ u i r := by unfold u; positivity
  have hu (r : Fin 3) : u i r ≤ 1 / 6 := by
    exact one_div_le_one_div_of_le (by norm_num) (hs r)
  have hp (r : Fin 3) (j : Fin n) : 0 ≤ p i r j :=
    ite_nonneg (hn r) le_rfl
  have hpu (r : Fin 3) (j : Fin n) : p i r j ≤ u i r := by
    unfold p
    split
    · exact le_rfl
    · exact hn r
  have hps (r : Fin 3) : ∑ j, p i r j = 1 := by
    have hne : ((S i r).card : ℝ) ≠ 0 := by linarith [hs r]
    simp [p, Finset.sum_ite_mem, u, hne]
  have hw (x : Fin 3 → Fin n) : 0 ≤ w i x := Finset.prod_nonneg fun r _ => hp r _
  have hg (x : Fin 3 → Fin n) : 0 ≤ g i x := ite_nonneg (hw x) le_rfl
  have hM : 1 - b i ≤ M i := by
    apply mass (p i) (u i) hp hpu hps hn (g i) hg
    intro x hx
    exact ite_eq_left hx
  have hhalf : 1 / 2 ≤ M i := by
    unfold b at hM
    rw [Fin.sum_univ_three] at hM
    linarith [hu 0, hu 1, hu 2]
  have hpoint (x : Fin 3 → Fin n) : g i x / M i ≤ 2 * w i x := by
    have hle : g i x ≤ w i x := by
      unfold g
      split
      · exact le_rfl
      · exact hw x
    apply (div_le_iff₀ (by linarith : 0 < M i)).mpr
    exact hle.trans (by nlinarith [mul_nonneg (hw x) (sub_nonneg.mpr hhalf)])
  refine ⟨hM, hhalf, hpoint, ?_, ?_⟩
  · intro D y
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases he : z i D x = y
    · simpa only [he, ↓reduceIte] using hpoint x
    · simp [he]
  intro x hx
  have hix : Function.Injective x := by
    by_contra h
    simp [g,h] at hx
  have hwx : w i x ≠ 0 := by simpa [g,hix] using hx.ne'
  have mem (r : Fin 3) : a r (x r) = a r i ∧ x r ≠ i := by
    have hm : x r ∈ S i r := by
      by_contra h
      apply hwx
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [p,h])
    exact (Finset.mem_filter.mp hm).2
  have h01 : x 0 ≠ x 1 := hix.ne (by decide)
  have h12 : x 1 ≠ x 2 := hix.ne (by decide)
  let t := fun D => G (z i D x)
  let v : ℤ := t ∅ - (t {0} + (t {1} + (t {2} - (t {0,1} +
    (t {0,2} + (t {1,2} - t {0,1,2}))))))
  refine (Metric.infDist_le_dist_of_mem (s := Set.range lattice) (x := d i) (y := lattice v) ⟨v,rfl⟩).trans ?_
  rw [dist_eq_norm, corners]
  let q := fun D => E (z i D x)
  have hid : d i - lattice v = q ∅ - (q {0} + (q {1} + (q {2} - (q {0,1} +
      (q {0,2} + (q {1,2} - q {0,1,2})))))) := by
    simp [q,E,lattice,v,t,z,(mem 0).1,(mem 1).1,(mem 2).1,
      (mem 0).2,(mem 1).2,Ne.symm (mem 1).2,Ne.symm (mem 2).2,h01,h12]
    ring
  rw [hid]
  exact eight _ _ _ _ _ _ _ _
