import Mathlib

open Finset
namespace SevenCorner179
variable {n : ℕ}

theorem avoid (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hu : ∀ j, p j ≤ 1/6)
    (hs : ∑ j, p j = 1) (a b : Fin n) :
    1 - 2/6 ≤ ∑ j, if j ≠ a ∧ j ≠ b then p j else 0 := by
  have h := sum_le_sum (s := univ) (fun j _ =>
    show p j ≤ (if j ≠ a ∧ j ≠ b then p j else 0) +
      (if j = a then p j else 0) + (if j = b then p j else 0) by
        split_ifs <;> grind)
  simp only [sum_add_distrib, hs, sum_ite_eq', mem_univ, ite_true] at h
  linarith [hu a, hu b]

set_option maxHeartbeats 800000 in
theorem mass (p : Fin 3 → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (hu : ∀ r j, p r j ≤ 1/6) (hs : ∀ r, ∑ j, p r j = 1) :
    1/2 ≤ ∑ x : Fin 3 → Fin n, if Function.Injective x then
      (∏ r, p r (x r)) else 0 := by
  classical
  let e : (Fin n × Fin n × Fin n) ≃ (Fin 3 → Fin n) :=
    { toFun := fun t => ![t.1,t.2.1,t.2.2]
      invFun := fun x => (x 0,x 1,x 2)
      left_inv := fun _ => rfl
      right_inv := fun x => by funext r; fin_cases r <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  calc
    1/2 ≤ ∑ i, p 0 i * (5/6 * (1 - 2/6)) := by rw [← sum_mul, hs]; norm_num
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.sum_prod_type]
      have h : 5/6 ≤ ∑ j, if j ≠ i then p 1 j else 0 := by
        have t := sum_add_distrib (s := univ)
          (f := fun j => if j ≠ i then p 1 j else 0)
          (g := fun j => if j = i then p 1 j else 0)
        have u : ∀ j, (if j ≠ i then p 1 j else 0) + (if j = i then p 1 j else 0) = p 1 j :=
          fun j => by by_cases hj : j = i <;> simp [hj]
        simp only [u, hs, sum_ite_eq', mem_univ, ite_true] at t
        linarith [hu 1 i]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
        (by norm_num : (0:ℝ) ≤ 1 - 2/6)) (hp 0 i)).trans ?_
      rw [sum_mul, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (avoid (p 2) (hp 2) (hu 2) (hs 2) i j)
        (mul_nonneg (hp 0 i) (by split <;> simp [hp]))).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have hn : 0 ≤ ∏ r, p r (e (i,j,k) r) := prod_nonneg fun r _ => hp _ _
      by_cases hji : j ≠ i
      · by_cases hk : k ≠ i ∧ k ≠ j
        · have inj : Function.Injective (e (i,j,k)) := by
            intro r s hrs
            change ![i,j,k] r = ![i,j,k] s at hrs
            fin_cases r <;> fin_cases s <;> simp at hrs ⊢ <;> grind
          rw [ite_eq_left hji, ite_eq_left hk, ite_eq_left inj, Fin.prod_univ_three]
          exact le_rfl
        · rw [ite_eq_right hk, mul_zero]; split <;> simp [hn]
      · rw [ite_eq_right hji, mul_zero, zero_mul]; split <;> simp [hn]

theorem energy {X : Type} [Fintype X] (A : Finset (Fin n)) (η B : Fin n → ℝ)
    (m q : Fin n → X → ℝ) (he : ∀ i ∈ A, 0 ≤ η i)
    (hm : ∀ i ∈ A, ∀ x, 0 ≤ m i x) (hq : ∀ i ∈ A, ∀ x, 0 ≤ q i x)
    (hB : ∀ i ∈ A, 0 ≤ B i) (hs : ∀ i ∈ A, ∑ x, m i x = 1)
    (hc : ∀ x, ∑ i ∈ A, q i x ≤ 1) (hd : ∀ i ∈ A, ∀ x, m i x ≤ q i x * B i) :
    ∑ x, (∑ i ∈ A, η i * m i x)^2 ≤ ∑ i ∈ A, (η i)^2 * B i := by
  let v := fun i x => (η i)^2 * B i * m i x
  have hv : ∀ i ∈ A, ∀ x, 0 ≤ v i x :=
    fun i hi x => mul_nonneg (mul_nonneg (sq_nonneg _) (hB i hi)) (hm i hi x)
  calc
    _ ≤ ∑ x, ∑ i ∈ A, v i x := by
      refine sum_le_sum fun x _ => ?_
      have h : (∑ i ∈ A, η i * m i x) ≤
          ∑ i ∈ A, Real.sqrt (q i x) * Real.sqrt (v i x) := by
        refine sum_le_sum fun i hi => ?_
        rw [← Real.sqrt_mul (hq i hi x), Real.le_sqrt (mul_nonneg (he i hi) (hm i hi x))
          (mul_nonneg (hq i hi x) (hv i hi x))]
        calc
          _ = (η i)^2 * m i x * m i x := by ring
          _ ≤ (η i)^2 * m i x * (q i x * B i) :=
            mul_le_mul_of_nonneg_left (hd i hi x) (mul_nonneg (sq_nonneg _) (hm i hi x))
          _ = _ := by dsimp [v]; ring
      refine (pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (he i hi) (hm i hi x))
        h 2).trans ((sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (q i x))
          (fun i => Real.sqrt (v i x))).trans ?_)
      rw [sum_congr (s₁ := A) rfl (fun i hi => Real.sq_sqrt (hq i hi x)),
          sum_congr (s₁ := A) rfl (fun i hi => Real.sq_sqrt (hv i hi x))]
      exact mul_le_of_le_one_left (sum_nonneg fun i hi => hv i hi x) (hc x)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      dsimp [v]
      rw [← mul_sum, hs i hi, mul_one]

end SevenCorner179
open SevenCorner179

set_option maxHeartbeats 2200000 in
theorem Conjectures.Goldbach.FixedEvenTensorSevenCornerCost : (by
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
    ∀ η : Fin n → ℝ, (∀ i ∈ A, 0 ≤ η i) →
    let c := fun (D : Finset (Fin 3)) (y : Fin 3 → Fin n) =>
      ∑ i ∈ A, η i * (∑ x, if z i D x = y then g i x / M i else 0)
    let U := (Finset.univ : Finset (Finset (Fin 3))).erase ∅
    (∀ D ∈ U, D ≠ Finset.univ →
      (∑ y, (c D y)^2) ≤ 2 * (∑ i ∈ A, (η i)^2 * ∏ r ∈ D, u i r)) ∧
      (∑ y, (∑ D ∈ U, c D y)^2) ≤ 35 * (∑ i ∈ A, (η i)^2 * b i)) := by
  classical
  intro n a A S hS u b p w g M z η hη c U
  have hu : ∀ i r, 0 ≤ u i r := by intros; unfold u; positivity
  have h6 : ∀ i ∈ A, ∀ r, u i r ≤ 1/6 := by
    intro i hi r
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hS i hi r)
  have hp : ∀ i r j, 0 ≤ p i r j := by
    intro i r j; unfold p; split <;> simp [hu]
  have hpu : ∀ i r j, p i r j ≤ u i r := by
    intro i r j; unfold p; split <;> simp [hu]
  have row : ∀ i r, ∑ j, p i r j = ((S i r).card : ℝ) * u i r := by
    intro i r
    simp [p]
  have hr : ∀ i ∈ A, ∀ r, ∑ j, p i r j = 1 := by
    intro i hi r
    have t : (0 : ℝ) < (S i r).card := by exact_mod_cast (show 0 < (S i r).card from by have := hS i hi r; omega)
    rw [row]
    simp [u, t.ne']
  have col : ∀ j, ∑ i ∈ A, p i 0 j ≤ 1 := by
    intro j
    have sym : ∀ i, p i 0 j = p j 0 i := by
      intro i
      have mem : j ∈ S i 0 ↔ i ∈ S j 0 := by simp [S, eq_comm]
      unfold p
      simp only [mem]
      split
      · rename_i hij
        have he := (mem_filter.mp hij).2.1
        have hc : ∀ k, (S k 0).card + 1 =
            (univ.filter (fun t => a 0 t = a 0 k)).card := by
          intro k
          rw [← card_insert_of_notMem (show k ∉ S k 0 by simp [S])]
          congr 1
          ext t
          simp [S]
          grind
        unfold u
        have eq : (S i 0).card = (S j 0).card := by
          suffices H : (S i 0).card + 1 = (S j 0).card + 1 by omega
          rw [hc, hc, he]
        rw [eq]
      · rfl
    simp_rw [sym]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => hp j 0 i)).trans ?_
    rw [row]
    by_cases hz : (S j 0).card = 0
    · simp [hz]
    · simp [u, hz]
  have hM : ∀ i ∈ A, 1/2 ≤ M i := by
    intro i hi
    exact mass (p i) (hp i) (fun r j => (hpu i r j).trans (h6 i hi r)) (hr i hi)
  have hg : ∀ i x, 0 ≤ g i x := by
    intro i x; unfold g; split
    · exact prod_nonneg fun r _ => hp i r _
    · exact le_rfl
  have hw : ∀ i x, g i x ≤ w i x := by
    intro i x; unfold g; split
    · exact le_rfl
    · exact prod_nonneg fun r _ => hp i r _
  let m := fun i x => g i x / M i
  have hm : ∀ i ∈ A, ∀ x, 0 ≤ m i x := fun i hi x =>
    div_nonneg (hg i x) (by linarith [hM i hi])
  have hs : ∀ i ∈ A, ∑ x, m i x = 1 := by
    intro i hi; dsimp [m]; rw [← sum_div]
    exact div_self (show M i ≠ 0 by linarith [hM i hi])
  have hd : ∀ i ∈ A, ∀ x, m i x ≤ 2 * w i x := by
    intro i hi x
    calc
      _ ≤ g i x / (1/2) := div_le_div_of_nonneg_left (hg i x) (by norm_num) (hM i hi)
      _ ≤ _ := by linarith [hw i x]
  have full : (∑ x, (∑ i ∈ A, η i * m i x)^2) ≤
      ∑ i ∈ A, (η i)^2 * (2 * u i 1 * u i 2) := by
    refine energy A η _ m (fun i x => p i 0 (x 0)) hη hm
      (fun i _ x => hp i 0 _) (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hu i 1)) (hu i 2))
      hs (fun x => col (x 0)) ?_
    intro i hi x
    refine (hd i hi x).trans ?_
    unfold w
    rw [Fin.prod_univ_three]
    calc
      _ ≤ 2 * (p i 0 (x 0) * u i 1 * u i 2) := by
        gcongr
        all_goals exact hpu _ _ _
      _ = _ := by ring
  have proper : ∀ D ∈ U, D ≠ univ →
      (∑ y, (c D y)^2) ≤ 2 * (∑ i ∈ A, (η i)^2 * ∏ r ∈ D, u i r) := by
    intro D _ hD
    obtain ⟨r,hrD⟩ : ∃ r, r ∉ D := by
      by_contra! h
      exact hD (eq_univ_of_forall h)
    let f := fun i y => ∑ x, if z i D x = y then m i x else 0
    let q := fun (i : Fin n) (y : Fin 3 → Fin n) => if i = y r then (1:ℝ) else 0
    let B := fun i => 2 * ∏ j ∈ D, u i j
    have hB : ∀ i, 0 ≤ B i := fun i =>
      mul_nonneg (by norm_num) (prod_nonneg fun j _ => hu i j)
    have hq : ∀ i y, 0 ≤ q i y := by intros; unfold q; split <;> norm_num
    have hf : ∀ i ∈ A, ∀ y, 0 ≤ f i y := by
      intro i hi y
      refine sum_nonneg fun x _ => ?_
      split <;> simp [hm i hi]
    have tf : ∀ i ∈ A, ∑ y, f i y = 1 := by
      intro i hi
      unfold f
      rw [sum_comm]
      simpa using hs i hi
    have tq : ∀ y, ∑ i ∈ A, q i y ≤ 1 := by
      intro y; simp only [q, sum_ite_eq']; split <;> norm_num
    have dom : ∀ i ∈ A, ∀ y, f i y ≤ q i y * B i := by
      intro i hi y
      unfold q
      split
      · rw [one_mul]
        let t := fun j k => if j ∈ D then (if k = y j then p i j k else 0) else p i j k
        have ht : ∀ j k, 0 ≤ t j k := by
          intros; unfold t; split_ifs <;> simp [hp]
        calc
          _ ≤ ∑ x : Fin 3 → Fin n, 2 * ∏ j, t j (x j) := by
            refine sum_le_sum fun x _ => ?_
            split
            · rename_i hz
              refine (hd i hi x).trans_eq ?_
              congr 1
              refine prod_congr rfl fun j _ => ?_
              by_cases hj : j ∈ D
              · have he : x j = y j := by simpa [z, hj] using congrFun hz j
                simp [t, hj, he]
              · simp [t, hj]
            · exact mul_nonneg (by norm_num) (prod_nonneg fun j _ => ht _ _)
          _ ≤ B i := by
            rw [← mul_sum, ← Fintype.prod_sum t]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hD' : D = univ.filter (fun j => j ∈ D) := by ext; simp
            conv_rhs => rw [hD', prod_filter]
            refine prod_le_prod₀ (fun j _ => sum_nonneg fun k _ => ht j k) fun j _ => ?_
            by_cases hj : j ∈ D
            · simpa [t, hj] using hpu i j (y j)
            · simp [t, hj, hr i hi]
      · rename_i hne
        rw [zero_mul]
        refine sum_nonpos fun x _ => ?_
        have hxy : z i D x ≠ y := fun h => hne (by simpa [z, hrD] using congrFun h r)
        simp [hxy]
    refine (energy A η B f q hη hf (fun i _ => hq i) (fun i _ => hB i) tf tq dom).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold B; ring
  refine ⟨proper, ?_⟩
  have all : (∑ y, (c univ y)^2) ≤ ∑ i ∈ A, (η i)^2 * (2 * u i 1 * u i 2) := by
    have hz : ∀ i x, z i univ x = x := by intros; funext r; simp [z]
    simpa only [c, hz, sum_ite_eq', mem_univ, ite_true, m] using full
  have hcard : U.card = 7 := by decide
  have enum : U = {{0},{1},{2},{0,1},{0,2},{1,2},univ} := by decide
  let K := fun i (D : Finset (Fin 3)) =>
    if D = univ then 2 * u i 1 * u i 2 else 2 * ∏ r ∈ D, u i r
  have HK : ∀ D ∈ U, (∑ y, (c D y)^2) ≤ ∑ i ∈ A, (η i)^2 * K i D := by
    intro D hD
    by_cases h : D = univ
    · subst D; simpa [K] using all
    · refine (proper D hD h).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [K, h, ite_false]
      ring
  have cost : ∀ i ∈ A, ∑ D ∈ U, K i D ≤ 5 * b i := by
    intro i hi
    rw [enum, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [K, show ({0} : Finset (Fin 3)) ≠ univ by decide,
      show ({1} : Finset (Fin 3)) ≠ univ by decide,
      show ({2} : Finset (Fin 3)) ≠ univ by decide,
      show ({0,1} : Finset (Fin 3)) ≠ univ by decide,
      show ({0,2} : Finset (Fin 3)) ≠ univ by decide,
      show ({1,2} : Finset (Fin 3)) ≠ univ by decide, ite_false, ite_true,
      prod_singleton, b, Fin.sum_univ_three]
    rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide)]
    simp only [prod_singleton]
    have pair : ∀ r s, u i r * u i s ≤ u i r * (1/6) :=
      fun r s => mul_le_mul_of_nonneg_left (h6 i hi s) (hu i r)
    linarith only [pair 0 1, pair 0 2, pair 1 2, hu i 0, hu i 1, hu i 2]
  calc
    _ ≤ ∑ y, 7 * ∑ D ∈ U, (c D y)^2 := by
      refine sum_le_sum fun y _ => ?_
      simpa [hcard] using sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun D => c D y)
    _ = 7 * ∑ D ∈ U, ∑ y, (c D y)^2 := by rw [← mul_sum, sum_comm]
    _ ≤ 7 * ∑ D ∈ U, ∑ i ∈ A, (η i)^2 * K i D :=
      mul_le_mul_of_nonneg_left (sum_le_sum HK) (by norm_num)
    _ ≤ _ := by
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      calc
        _ ≤ 7 * (η i ^ 2 * (5 * b i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cost i hi) (sq_nonneg _)) (by norm_num)
        _ = _ := by ring
