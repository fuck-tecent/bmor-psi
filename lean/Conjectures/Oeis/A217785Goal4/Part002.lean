import Conjectures.Oeis.A217785Goal4.Part001

section
open NumberField
open scoped nonZeroDivisors
namespace OeisA217785Conjecture4R1H2Proof
open Polynomial Finset

set_option maxRecDepth 4000 in
lemma polyS_mul_X_sub_one_sq (n : ℕ) :
    (X - 1) ^ 2 * OeisA217785.polyS n =
      C ((n : ℤ) + 1) * X ^ (n + 2) - C ((n : ℤ) + 2) * X ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    simp [OeisA217785.polyS]
    ring
  | succ m ih =>
    have hstep : OeisA217785.polyS (m + 1) =
        OeisA217785.polyS m + C ((m : ℤ) + 2) * X ^ (m + 1) := by
      unfold OeisA217785.polyS
      rw [Finset.sum_range_succ]
      congr 1
    rw [hstep, mul_add, ih]
    push_cast
    simp only [map_add, map_one, map_ofNat]
    ring

set_option maxRecDepth 4000 in
lemma coeff_polyS (n j : ℕ) :
    (OeisA217785.polyS n).coeff j = if j ≤ n then (j : ℤ) + 1 else 0 := by
  unfold OeisA217785.polyS
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < n + 1 := Finset.mem_range.mp hb
    rw [if_neg (by omega)]

set_option maxRecDepth 4000 in
lemma eval_one_polyS (n : ℕ) :
    2 * (OeisA217785.polyS n).eval 1 = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero =>
    simp [OeisA217785.polyS]
  | succ m ih =>
    have hstep : OeisA217785.polyS (m + 1) =
        OeisA217785.polyS m + C ((m : ℤ) + 2) * X ^ (m + 1) := by
      unfold OeisA217785.polyS
      rw [Finset.sum_range_succ]
      congr 1
    rw [hstep, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_add, ih]
    push_cast
    ring

set_option maxRecDepth 4000 in
lemma eval_zero_polyS (n : ℕ) : (OeisA217785.polyS n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyS]
  simp

set_option maxRecDepth 4000 in
lemma not_irreducible_of_root_of_one_lt_natDegree {F : Type*} [Field F]
    {f : F[X]} (hdeg : 1 < f.natDegree) (hroot : f.eval 1 = 0) : ¬ Irreducible f := by
  intro hirr
  have hdvd : (X - 1 : F[X]) ∣ f := by
    rw [show (1 : F[X]) = C (1 : F) by simp, dvd_iff_isRoot]
    exact hroot
  obtain ⟨q, hq⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have hdeg1 : (X - 1 : F[X]).natDegree = 1 := natDegree_X_sub_C 1
    have hdeg0 : (X - 1 : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hne1 : (X - 1 : F[X]) ≠ 0 := X_sub_C_ne_zero 1
    have hneq : q ≠ 0 := hu.ne_zero
    have hdegf : f.natDegree = (X - 1 : F[X]).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hne1 hneq]
    have hdeg1 : (X - 1 : F[X]).natDegree = 1 := natDegree_X_sub_C 1
    omega

set_option maxRecDepth 4000 in
lemma case_p_eq_two (k : ℕ) (hk : 0 < k) :
    let n := 8 * k * (k + 1)
    ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod 2)) (OeisA217785.polyS n)) := by
  intro n
  set m := 4 * k * (k + 1)
  have hn : n = 2 * m := by dsimp [n, m]; ring
  set q : (ZMod 2)[X] := ∑ j ∈ range (m + 1), X ^ j
  have hsq : Polynomial.map (Int.castRingHom (ZMod 2)) (OeisA217785.polyS n) = q * q := by
    have hq2 : q * q = ∑ j ∈ range (m + 1), (X : (ZMod 2)[X]) ^ (2 * j) := by
      rw [← sq]
      dsimp only [q]
      have h2zero : (2 : (ZMod 2)[X]) = 0 := by
        rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      have hsq_sum : ∀ r : ℕ, (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j) ^ 2 =
          ∑ j ∈ range r, (X : (ZMod 2)[X]) ^ (2 * j) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          calc (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j + X ^ r) ^ 2
              = (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j) ^ 2 + (X ^ r) ^ 2 +
                  2 * ((∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j) * X ^ r) := by ring
            _ = (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ (2 * j)) + X ^ (2 * r) := by
                rw [ih, h2zero, zero_mul, add_zero, ← pow_mul, mul_comm]
      exact hsq_sum (m + 1)
    rw [hq2]
    ext r
    rw [coeff_map, coeff_polyS, finsetSum_coeff]
    simp only [coeff_X_pow]
    by_cases hle : r ≤ 2 * m
    · rw [if_pos (by omega)]
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have ht : t ∈ range (m + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single t]
        · have h1 : t + t = 2 * t := by omega
          rw [if_pos h1]
          have h2 : (((t + t : ℕ) : ℤ) + 1 : ℤ) = 2 * (t : ℤ) + 1 := by push_cast; ring
          rw [show (Int.castRingHom (ZMod 2)) (((t + t : ℕ) : ℤ) + 1) =
            ((2 * (t : ℤ) + 1 : ℤ) : ZMod 2) by rw [h2]; rfl]
          push_cast
          have hchar2 : (2 : ZMod 2) = 0 := by decide
          rw [hchar2, zero_mul, zero_add]
        · intro b _ hb
          rw [if_neg (by omega)]
        · intro hnot; exact absurd ht hnot
      · have hsum0 : ∑ b ∈ range (m + 1), (if 2 * t + 1 = 2 * b then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => if_neg (by omega)
        rw [hsum0]
        have h2 : (((2 * t + 1 : ℕ) : ℤ) + 1 : ℤ) = 2 * ((t : ℤ) + 1) := by push_cast; ring
        rw [show (Int.castRingHom (ZMod 2)) (((2 * t + 1 : ℕ) : ℤ) + 1) =
          ((2 * ((t : ℤ) + 1) : ℤ) : ZMod 2) by rw [h2]; rfl]
        push_cast
        have hchar2 : (2 : ZMod 2) = 0 := by decide
        rw [hchar2, zero_mul]
    · rw [if_neg (by omega), map_zero]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      have := Finset.mem_range.mp hb
      rw [if_neg (by omega)]
  intro hirr
  rw [hsq] at hirr
  have hunit : IsUnit q := by
    rcases hirr.isUnit_or_isUnit rfl with h | h <;> exact h
  have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hcoeffm : q.coeff m = 1 := by
    dsimp only [q]
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; rw [if_neg hb.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hge : m ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffm]; decide)
  have hm : 8 ≤ m := by dsimp [m]; nlinarith
  omega

set_option maxRecDepth 4000 in
lemma prod_sub_pairs_sq {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      (-1 : K) ^ (n * (n - 1) / 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) ^ 2 := by

  let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let P_gt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact lt_asymm h1 h2
  have hunion : P_lt ∪ P_gt = Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext ⟨i, j⟩
    simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_iff_lt_or_gt]
  have hlhs : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      ∏ p ∈ P_lt ∪ P_gt, (a p.1 - a p.2) := by
    rw [hunion]
    rw [show Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) =
        (Finset.univ.sigma (fun i : Fin n => Finset.univ.erase i)).map
          ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ by
      ext ⟨i, j⟩
      simp [ne_comm]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨a, b, h, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩]
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  have hlt_eq : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) =
      ∏ p ∈ P_lt, (a p.1 - a p.2) := by
    rw [show P_lt = (Finset.univ.sigma (fun i : Fin n => Finset.univ.filter (fun j : Fin n => i < j))).map
        ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ by
      ext ⟨i, j⟩
      simp [P_lt]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨a, b, h, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩]
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  have hgt_eq : ∏ p ∈ P_gt, (a p.1 - a p.2) =
      (-1 : K) ^ P_lt.card * ∏ p ∈ P_lt, (a p.1 - a p.2) := by
    have hbij : ∏ p ∈ P_gt, (a p.1 - a p.2) = ∏ p ∈ P_lt, (-(a p.1 - a p.2)) := by
      refine Finset.prod_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_coe, P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _
        simp [Prod.swap]
    rw [hbij, Finset.prod_neg]
  have hcard : P_lt.card = n * (n - 1) / 2 := by
    have h2card : P_lt.card + P_gt.card = n * n - n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hne_card : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card =
          (Finset.univ : Finset (Fin n × Fin n)).card -
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 = p.2)
        simp only [← ne_eq] at hsum
        omega
      rw [hne_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
        have : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) =
            Finset.univ.image (fun i : Fin n => (i, i)) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro rfl; exact ⟨i, rfl, rfl⟩
          · rintro ⟨k, rfl, rfl⟩; rfl
        rw [this, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag]
    have heq_card : P_lt.card = P_gt.card := by
      refine Finset.card_nbij Prod.swap ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_coe, P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [hlhs, Finset.prod_union hdisj, hgt_eq, hlt_eq, hcard]
  ring

set_option maxRecDepth 4000 in
lemma frobenius_delta_sign {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n)
    (φ : K →+* K) (a : Fin n → K)
    (hshift : ∀ j : Fin n, φ (a j) = a ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩) :
    φ (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) =
      (-1 : K) ^ (n - 1) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) := by
  let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hlt_eq : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) =
      ∏ p ∈ P_lt, (a p.1 - a p.2) := by
    rw [show P_lt = (Finset.univ.sigma (fun i : Fin n => Finset.univ.filter (fun j : Fin n => i < j))).map
        ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ by
      ext ⟨i, j⟩
      simp [P_lt]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨a, b, h, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩]
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  rw [hlt_eq, map_prod]
  let P1 : Finset (Fin n × Fin n) := P_lt.filter (fun p => p.2.val + 1 < n)
  let P2 : Finset (Fin n × Fin n) := P_lt.filter (fun p => ¬ p.2.val + 1 < n)
  let Q1 : Finset (Fin n × Fin n) := P_lt.filter (fun p => 0 < p.1.val)
  let Q2 : Finset (Fin n × Fin n) := P_lt.filter (fun p => ¬ 0 < p.1.val)
  have hP_split : ∏ p ∈ P_lt, φ (a p.1 - a p.2) =
      (∏ p ∈ P1, φ (a p.1 - a p.2)) * (∏ p ∈ P2, φ (a p.1 - a p.2)) :=
    (Finset.prod_filter_mul_prod_filter_not P_lt (fun p => p.2.val + 1 < n) _).symm
  have hQ_split : ∏ p ∈ P_lt, (a p.1 - a p.2) =
      (∏ p ∈ Q1, (a p.1 - a p.2)) * (∏ p ∈ Q2, (a p.1 - a p.2)) :=
    (Finset.prod_filter_mul_prod_filter_not P_lt (fun p => 0 < p.1.val) _).symm
  have h1 : ∏ p ∈ P1, φ (a p.1 - a p.2) = ∏ q ∈ Q1, (a q.1 - a q.2) := by
    refine Finset.prod_nbij
      (fun p => (⟨(p.1.val + 1) % n, Nat.mod_lt _ hn⟩, ⟨(p.2.val + 1) % n, Nat.mod_lt _ hn⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P1, P_lt, Q1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hlt : p.1.val < p.2.val := hp.1
      have h1lt : p.1.val + 1 < n := by omega
      have h2lt : p.2.val + 1 < n := hp.2
      exact ⟨by change (p.1.val + 1) % n < (p.2.val + 1) % n
                rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt]; omega,
             by rw [Nat.mod_eq_of_lt h1lt]; omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, P1, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hlt1 : p₁.1.val < p₁.2.val := hp₁.1
      have hlt2 : p₂.1.val < p₂.2.val := hp₂.1
      have h1a : p₁.1.val + 1 < n := by omega
      have h1b : p₁.2.val + 1 < n := hp₁.2
      have h2a : p₂.1.val + 1 < n := by omega
      have h2b : p₂.2.val + 1 < n := hp₂.2
      simp only [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2a,
        Nat.mod_eq_of_lt h2b, Prod.mk.injEq, Fin.mk.injEq] at heq
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_coe, Q1, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hlt : q.1.val < q.2.val := hq.1
      have hq1 : 0 < q.1.val := hq.2
      refine ⟨(⟨q.1.val - 1, by omega⟩, ⟨q.2.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, P1, P_lt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by change q.1.val - 1 < q.2.val - 1; omega, by omega⟩
      · ext
        · dsimp only; rw [show q.1.val - 1 + 1 = q.1.val by omega, Nat.mod_eq_of_lt q.1.isLt]
        · dsimp only; rw [show q.2.val - 1 + 1 = q.2.val by omega, Nat.mod_eq_of_lt q.2.isLt]
    · intro p _
      rw [map_sub, hshift, hshift]
  have h2 : ∏ p ∈ P2, φ (a p.1 - a p.2) = (-1 : K) ^ Q2.card * ∏ q ∈ Q2, (a q.1 - a q.2) := by
    have hbij : ∏ p ∈ P2, φ (a p.1 - a p.2) = ∏ q ∈ Q2, (-(a q.1 - a q.2)) := by
      refine Finset.prod_nbij
        (fun p => (⟨0, hn⟩, ⟨(p.1.val + 1) % n, Nat.mod_lt _ hn⟩))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P2, P_lt, Q2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hlt : p.1.val < p.2.val := hp.1
        have hp2 : p.2.val = n - 1 := by omega
        have hp1 : p.1.val + 1 < n := by omega
        exact ⟨by change 0 < (p.1.val + 1) % n; rw [Nat.mod_eq_of_lt hp1]; omega,
               by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, P2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hlt1 : p₁.1.val < p₁.2.val := hp₁.1
        have hlt2 : p₂.1.val < p₂.2.val := hp₂.1
        have h1 : p₁.1.val + 1 < n := by omega
        have h2' : p₂.1.val + 1 < n := by omega
        simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2', Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_coe, Q2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.val = 0 := by omega
        have hq2 : 0 < q.2.val := by have : q.1.val < q.2.val := hq.1; omega
        refine ⟨(⟨q.2.val - 1, by omega⟩, ⟨n - 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_coe, P2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by change q.2.val - 1 < n - 1; omega, by omega⟩
        · ext
          · exact hq1.symm
          · dsimp only; rw [show q.2.val - 1 + 1 = q.2.val by omega, Nat.mod_eq_of_lt q.2.isLt]
      · intro p hp
        simp only [P2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2.val + 1 = n := by omega
        rw [map_sub, hshift, hshift]
        have hmod : (p.2.val + 1) % n = 0 := by rw [hp2, Nat.mod_self]
        have hfin : (⟨(p.2.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hmod
        rw [hfin]
        ring
    rw [hbij, Finset.prod_neg]
  have hQ2_card : Q2.card = n - 1 := by
    have hbij : Q2 = (Finset.univ.filter (fun j : Fin n => 0 < j.val)).image (fun j => (⟨0, hn⟩, j)) := by
      ext ⟨i, j⟩
      simp only [Q2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hij, hi0⟩
        have hi : i = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨j, by change i.val < j.val at hij; omega, hi.symm, rfl⟩
      · rintro ⟨j', hj', rfl, rfl⟩
        exact ⟨by change 0 < j'.val; exact hj', by dsimp only; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
    have hcompl : (Finset.univ.filter (fun j : Fin n => 0 < j.val)) = Finset.univ.erase ⟨0, hn⟩ := by
      ext j
      simp [Fin.ext_iff]
      omega
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hP_split, h1, h2, hQ2_card, hQ_split]
  ring

set_option maxRecDepth 4000 in
lemma case_odd_coprime (k p : ℕ) (hk : 0 < k) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn1 : ((8 * k * (k + 1) + 1 : ℤ) : ZMod p) ≠ 0)
    (hk1 : ((2 * k + 1 : ℤ) : ZMod p) ≠ 0) :
    let n := 8 * k * (k + 1)
    ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (OeisA217785.polyS n)) := by
  intro n hirr
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  set f : (ZMod p)[X] := Polynomial.map (Int.castRingHom (ZMod p)) (OeisA217785.polyS n)
  set a : ZMod p := (((n : ℤ) + 1 : ℤ) : ZMod p)
  have ha : a ≠ 0 := by
    dsimp [a, n]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
  have hf_deg : f.natDegree = n := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [coeff_map, coeff_polyS, if_neg (by omega), map_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_map, coeff_polyS, if_pos le_rfl]
      exact ha
  have hf_lc : f.leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hf_deg, coeff_map, coeff_polyS, if_pos le_rfl]
    rfl
  set g : (ZMod p)[X] := C a⁻¹ * f
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_lc,
      inv_mul_cancel₀ ha]
  have hg_deg : g.natDegree = n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero ha), hf_deg]
  have hg_irr : Irreducible g := by
    have hunit : IsUnit (C a⁻¹ : (ZMod p)[X]) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha))
    exact (associated_unit_mul_left f _ hunit).irreducible_iff.mpr hirr
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let emb : ZMod p →+* K := AdjoinRoot.of g
  have hn_pos : 0 < n := by dsimp [n]; nlinarith

  let hpb := AdjoinRoot.powerBasis hg_irr.ne_zero
  have : Fintype K := Fintype.ofEquiv (Fin hpb.dim → ZMod p) hpb.basis.equivFun.toEquiv.symm
  have hcardK : Fintype.card K = p ^ n := by
    rw [Fintype.card_congr hpb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card p,
      Fintype.card_fin, AdjoinRoot.powerBasis_dim, hg_deg]
  have : CharP K p := charP_of_injective_ringHom emb.injective p
  let α : K := AdjoinRoot.root g
  let φ : K →+* K := frobenius K p
  let roots : Fin n → K := fun j => (φ^[j.val]) α
  have hφ_emb : ∀ c : ZMod p, φ (emb c) = emb c := fun c => by
    change (emb c) ^ p = emb c
    rw [← map_pow, ZMod.pow_card]
  have hφ_aeval : ∀ (h : (ZMod p)[X]) (x : K), φ (Polynomial.aeval x h) = Polynomial.aeval (φ x) h := by
    intro h x
    induction h using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [ih1, ih2]
    | monomial d c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow]
      have : (algebraMap (ZMod p) K) c = emb c := rfl
      rw [this, hφ_emb]
  have hφ_iter_aeval : ∀ (m : ℕ) (h : (ZMod p)[X]) (x : K),
      (φ^[m]) (Polynomial.aeval x h) = Polynomial.aeval ((φ^[m]) x) h := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro h x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hφ_aeval]
  have hroot_g : ∀ j : Fin n, Polynomial.aeval (roots j) g = 0 := fun j => by
    dsimp only [roots]
    rw [← hφ_iter_aeval]
    have h0 : Polynomial.aeval α g = 0 := AdjoinRoot.eval₂_root g
    have hzero : ∀ m : ℕ, (φ^[m]) 0 = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0, hzero]
  have hφ_iter_pow : ∀ (m : ℕ) (x : K), (φ^[m]) x = x ^ (p ^ m) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      change (x ^ p ^ m) ^ p = x ^ p ^ (m + 1)
      rw [← pow_mul, pow_succ]

  have hroots_inj : Function.Injective roots := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hφ_inj : Function.Injective φ := φ.injective
    have hiter_inj : Function.Injective (φ^[i.val]) := hφ_inj.iterate i.val
    have hfix_α : (φ^[j.val - i.val]) α = α := by
      apply hiter_inj
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
      exact hij.symm
    have hfix_all : ∀ x : K, x ^ (p ^ (j.val - i.val)) = x := by
      intro x
      obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
      have hmk : AdjoinRoot.mk g h = Polynomial.aeval α h := by
        rw [← AdjoinRoot.aeval_eq]
      rw [hmk, ← hφ_iter_pow, hφ_iter_aeval, hfix_α]
    set d := j.val - i.val
    have hd_lt : d < n := by omega
    have hpoly_ne : (X ^ (p ^ d) - X : K[X]) ≠ 0 := by
      intro h0
      have h1 : (X ^ (p ^ d) - X : K[X]).coeff (p ^ d) = 0 := by rw [h0]; simp
      have hp_gt : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega)
      rw [coeff_sub, coeff_X_pow_self, coeff_X, if_neg (by omega), sub_zero] at h1
      exact one_ne_zero h1
    have hcard_le : Fintype.card K ≤ (X ^ (p ^ d) - X : K[X]).natDegree := by
      have hsub : (Finset.univ : Finset K).val ⊆ (X ^ (p ^ d) - X : K[X]).roots := by
        intro x _
        rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, eval_sub, eval_pow, eval_X,
          hfix_all x, sub_self]
      have hle1 : (Finset.univ : Finset K).card ≤ (X ^ (p ^ d) - X : K[X]).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset K).nodup).mpr hsub)
      exact hle1.trans (Polynomial.card_roots' _)
    have hdeg_le : (X ^ (p ^ d) - X : K[X]).natDegree ≤ p ^ d := by
      refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le _
      · exact Polynomial.natDegree_X_le.trans (Nat.one_le_pow _ _ hp.pos)
    have hlt_pow : p ^ d < p ^ n := Nat.pow_lt_pow_right hp.one_lt hd_lt
    omega

  have hg_fac : g.map emb = ∏ j : Fin n, (X - C (roots j)) := by
    have hdvd : (∏ j : Fin n, (X - C (roots j))) ∣ g.map emb := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        have hne : roots i ≠ roots j := fun h => hij (hroots_inj h)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        exact hroot_g j
    have hmon_prod : (∏ j : Fin n, (X - C (roots j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
    have hmon_g : (g.map emb).Monic := hg_monic.map emb
    have hdeg_prod : (∏ j : Fin n, (X - C (roots j))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdeg_g : (g.map emb).natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective emb.injective, hg_deg]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_g hdvd (by omega)

  have hshift : ∀ j : Fin n, φ (roots j) = roots ⟨(j.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := fun j => by
    dsimp only [roots]
    by_cases hlt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, ← Function.iterate_succ_apply' φ j.val α]
    · have hj : j.val + 1 = n := by omega
      rw [hj, Nat.mod_self, Function.iterate_zero_apply, ← Function.iterate_succ_apply' φ j.val α,
        Nat.succ_eq_add_one, hj, hφ_iter_pow, ← hcardK, FiniteField.pow_card]

  set Δ : K := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (roots i - roots j)
  have hΔ_ne : Δ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact sub_ne_zero.mpr (fun h => ne_of_lt hij (hroots_inj h))
  have hφΔ : φ Δ = -Δ := by
    have h := frobenius_delta_sign hn_pos φ roots hshift
    have hodd : Odd (n - 1) := by
      refine ⟨4 * k * (k + 1) - 1, ?_⟩
      have h1 : 1 ≤ 4 * k * (k + 1) := by nlinarith
      have h2 : n = 2 * (4 * k * (k + 1)) := by dsimp [n]; ring
      omega
    rw [hodd.neg_one_pow, neg_one_mul] at h
    exact h
  have hΔ_not_sq : ∀ c : ZMod p, emb c ^ 2 ≠ Δ ^ 2 := by
    intro c hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc.symm with h | h
    · have h1 : φ Δ = Δ := by rw [h, hφ_emb]
      rw [hφΔ] at h1
      have h2Δ : (2 : K) * Δ = 0 := by linear_combination -h1
      have h2K : (2 : K) ≠ 0 := by
        intro h20
        have : emb (2 : ZMod p) = 0 := by rw [map_ofNat]; exact h20
        exact h2ne (emb.injective (by rw [this, map_zero]))
      exact hΔ_ne ((mul_eq_zero.mp h2Δ).resolve_left h2K)
    · have h1 : φ Δ = Δ := by rw [h, map_neg, hφ_emb]
      rw [hφΔ] at h1
      have h2Δ : (2 : K) * Δ = 0 := by linear_combination -h1
      have h2K : (2 : K) ≠ 0 := by
        intro h20
        have : emb (2 : ZMod p) = 0 := by rw [map_ofNat]; exact h20
        exact h2ne (emb.injective (by rw [this, map_zero]))
      exact hΔ_ne ((mul_eq_zero.mp h2Δ).resolve_left h2K)

  have hderiv_at : ∀ i : Fin n, (g.map emb).derivative.eval (roots i) =
      ∏ j ∈ Finset.univ.erase i, (roots i - roots j) := fun i => by
    rw [hg_fac, ← Finset.mul_prod_erase Finset.univ (fun j => X - C (roots j)) (Finset.mem_univ i),
      Polynomial.derivative_mul]
    simp [Polynomial.eval_prod]
  have hprod_deriv : ∏ i : Fin n, (g.map emb).derivative.eval (roots i) = Δ ^ 2 := by
    simp_rw [hderiv_at]
    rw [prod_sub_pairs_sq roots]
    have heven : Even (n * (n - 1) / 2) := by
      refine ⟨2 * k * (k + 1) * (n - 1), ?_⟩
      have : n * (n - 1) = 2 * (4 * k * (k + 1) * (n - 1)) := by dsimp [n]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
      ring
    rw [heven.neg_one_pow, one_mul]

  have hf_id : (X - 1 : (ZMod p)[X]) ^ 2 * f =
      C a * X ^ (n + 2) - C ((n : ZMod p) + 2) * X ^ (n + 1) + 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (polyS_mul_X_sub_one_sq n)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C] at h
    simpa [f, a] using h
  have hg_id : (X - 1 : (ZMod p)[X]) ^ 2 * g =
      X ^ (n + 2) - C (a⁻¹ * ((n : ZMod p) + 2)) * X ^ (n + 1) + C a⁻¹ := by
    dsimp only [g]
    have h1 : (X - 1 : (ZMod p)[X]) ^ 2 * (C a⁻¹ * f) = C a⁻¹ * ((X - 1 : (ZMod p)[X]) ^ 2 * f) := by
      ring
    rw [h1, hf_id]
    simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul, mul_one]
  have hg_idK : (X - 1 : K[X]) ^ 2 * (g.map emb) =
      X ^ (n + 2) - C (emb (a⁻¹ * ((n : ZMod p) + 2))) * X ^ (n + 1) + C (emb a⁻¹) := by
    have h := congrArg (Polynomial.map emb) hg_id
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C] using h
  have hg_deriv_idK :
      2 * (X - 1 : K[X]) * (g.map emb) + (X - 1 : K[X]) ^ 2 * (g.map emb).derivative =
        C ((n + 2 : ℕ) : K) * X ^ (n + 1) -
        C (emb (a⁻¹ * ((n : ZMod p) + 2)) * ((n + 1 : ℕ) : K)) * X ^ n := by
    have h := congrArg Polynomial.derivative hg_idK
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero, sub_zero, mul_one,
      Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, show (2 : ℕ) - 1 = 1 by rfl,
      pow_one, Nat.cast_ofNat] at h
    convert h using 1
    · simp only [map_ofNat]
    · simp only [C_mul, C_eq_natCast]
      ring
  have heval1_g : g.eval 1 = ((2 * k + 1 : ℤ) : ZMod p) ^ 2 := by
    have h1 := congrArg (Int.castRingHom (ZMod p)) (eval_one_polyS n)
    have hf1 : f.eval 1 = (Int.castRingHom (ZMod p)) ((OeisA217785.polyS n).eval 1) := by
      rw [Polynomial.eval_map, ← map_one (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]
    have hn2 : ((n : ℤ) + 2 : ℤ) = 2 * ((2 * (k : ℤ) + 1) ^ 2) := by dsimp [n]; ring
    have h2eq : (2 : ZMod p) * f.eval 1 = a * (2 * ((2 * k + 1 : ℤ) : ZMod p) ^ 2) := by
      rw [hf1]
      have h1' : (2 : ZMod p) * (((OeisA217785.polyS n).eval 1 : ℤ) : ZMod p) =
          (((n : ℤ) + 1 : ℤ) : ZMod p) * (((n : ℤ) + 2 : ℤ) : ZMod p) := by
        simpa using h1
      rw [hn2] at h1'
      simpa [a] using h1'
    have hf1_eq : f.eval 1 = a * ((2 * k + 1 : ℤ) : ZMod p) ^ 2 := by
      apply mul_left_cancel₀ h2ne
      linear_combination h2eq
    dsimp only [g]
    rw [eval_mul, eval_C, hf1_eq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have heval0_g : g.eval 0 = a⁻¹ := by
    have hf0 : f.eval 0 = 1 := by
      rw [Polynomial.eval_map, ← map_zero (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]
      simpa using congrArg (Int.castRingHom (ZMod p)) (eval_zero_polyS n)
    dsimp only [g]
    rw [eval_mul, eval_C, hf0, mul_one]
  have hroot_ne_one : ∀ i : Fin n, roots i ≠ 1 := fun i hi => by
    have h0 : g.eval 1 = 0 := by
      have h1 : emb (g.eval 1) = 0 := by
        have := hroot_g i
        rw [hi, Polynomial.aeval_def] at this
        have h1' : Polynomial.eval₂ emb (emb 1) g = 0 := by simpa using this
        rwa [Polynomial.eval₂_at_apply] at h1'
      exact emb.injective (by rw [h1, map_zero])
    rw [heval1_g] at h0
    exact hk1 (sq_eq_zero_iff.mp h0)
  have hstep_i : ∀ i : Fin n, (roots i - 1) * (g.map emb).derivative.eval (roots i) =
      emb ((n : ZMod p) + 2) * (roots i) ^ n := fun i => by
    have h := congrArg (Polynomial.eval (roots i)) hg_deriv_idK
    have hg0 : (g.map emb).eval (roots i) = 0 := by
      rw [Polynomial.eval_map]; exact hroot_g i
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C, hg0, mul_zero,
      zero_add] at h
    have hn1_emb : ((n + 1 : ℕ) : K) = emb a := by
      dsimp [a]; simp
    have hn2_emb : ((n + 2 : ℕ) : K) = emb ((n : ZMod p) + 2) := by
      simp [map_ofNat]
    rw [hn1_emb, hn2_emb] at h
    have hsimp : emb (a⁻¹ * ((n : ZMod p) + 2)) * emb a = emb ((n : ZMod p) + 2) := by
      rw [← map_mul, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rw [hsimp] at h
    have hfac : (roots i - 1) * ((roots i - 1) * (g.map emb).derivative.eval (roots i)) =
        (roots i - 1) * (emb ((n : ZMod p) + 2) * roots i ^ n) := by
      calc (roots i - 1) * ((roots i - 1) * (g.map emb).derivative.eval (roots i))
          = (roots i - 1) ^ 2 * (g.map emb).derivative.eval (roots i) := by ring
        _ = emb ((n : ZMod p) + 2) * roots i ^ (n + 1) -
            emb ((n : ZMod p) + 2) * roots i ^ n := h
        _ = (roots i - 1) * (emb ((n : ZMod p) + 2) * roots i ^ n) := by
            rw [pow_succ]; ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hroot_ne_one i)) hfac
  have hprod_id : (∏ i : Fin n, (roots i - 1)) * Δ ^ 2 =
      emb ((n : ZMod p) + 2) ^ n * (∏ i : Fin n, roots i) ^ n := by
    rw [← hprod_deriv, ← Finset.prod_mul_distrib]
    simp_rw [hstep_i]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
  have hneven : Even n := ⟨4 * k * (k + 1), by dsimp [n]; ring⟩
  have hprod_sub1 : ∏ i : Fin n, (roots i - 1) = emb (((2 * k + 1 : ℤ) : ZMod p) ^ 2) := by
    have h1 := congrArg (Polynomial.eval (1 : K)) hg_fac
    rw [Polynomial.eval_map, ← map_one emb, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C, map_one] at h1
    have hsign : ∏ i : Fin n, (1 - roots i) = (-1 : K) ^ n * ∏ i : Fin n, (roots i - 1) := by
      rw [show (∏ i : Fin n, (1 - roots i)) = ∏ i : Fin n, (-(roots i - 1)) from
        Finset.prod_congr rfl fun i _ => by ring, Finset.prod_neg]
      simp
    rw [hsign, hneven.neg_one_pow, one_mul] at h1
    rw [← h1, heval1_g]
  have hprod_0 : ∏ i : Fin n, roots i = emb a⁻¹ := by
    have h0 := congrArg (Polynomial.eval (0 : K)) hg_fac
    rw [Polynomial.eval_map, ← map_zero emb, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at h0
    simp only [eval_sub, eval_X, eval_C, map_zero, zero_sub] at h0
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hneven.neg_one_pow, one_mul] at h0
    rw [← h0, heval0_g]
  rw [hprod_sub1, hprod_0] at hprod_id
  set m := 4 * k * (k + 1)
  have hnm : n = 2 * m := by dsimp [n, m]; ring
  let c : ZMod p := (((n : ZMod p) + 2) ^ m * (a⁻¹) ^ m) / ((2 * k + 1 : ℤ) : ZMod p)
  apply hΔ_not_sq c
  have h2k_ne : emb ((2 * k + 1 : ℤ) : ZMod p) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    intro h0
    exact hk1 (emb.injective (by rw [h0, map_zero]))
  apply mul_left_cancel₀ h2k_ne
  rw [← map_pow, hprod_id]
  simp only [← map_pow, ← map_mul]
  congr 1
  dsimp only [c]
  rw [hnm]
  have h2k_ne' : ((2 * k + 1 : ℤ) : ZMod p) ≠ 0 := hk1
  field_simp [h2k_ne']
  ring
end OeisA217785Conjecture4R1H2Proof

set_option maxRecDepth 4000 in
theorem SunFamilies.exceptional :
    ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
      ∀ p : ℕ, p.Prime → ¬ Irreducible
        ((OeisA217785.polyS n).map (Int.castRingHom (ZMod p))) := by
  intro n _ ⟨k, hk, hneq⟩ p hp
  subst hneq
  by_cases hp2 : p = 2
  · subst hp2
    exact OeisA217785Conjecture4R1H2Proof.case_p_eq_two k hk
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  set m := 8 * k * (k + 1)
  have hm16 : 16 ≤ m := by dsimp [m]; nlinarith
  set f : Polynomial (ZMod p) := Polynomial.map (Int.castRingHom (ZMod p)) (OeisA217785.polyS m)
  by_cases hn1 : ((8 * k * (k + 1) + 1 : ℤ) : ZMod p) = 0
  · apply OeisA217785Conjecture4R1H2Proof.not_irreducible_of_root_of_one_lt_natDegree
    · have hcoeff : f.coeff (m - 1) ≠ 0 := by
        rw [Polynomial.coeff_map, OeisA217785Conjecture4R1H2Proof.coeff_polyS, if_pos (by omega)]
        have h1 : (((m - 1 : ℕ) : ℤ) + 1 : ℤ) = (m : ℤ) := by omega
        rw [show (Int.castRingHom (ZMod p)) (((m - 1 : ℕ) : ℤ) + 1) = ((m : ℤ) : ZMod p) by
          rw [h1]; rfl]
        have hm0 : ((m : ℤ) : ZMod p) = -1 := by
          have : ((m : ℤ) : ZMod p) + 1 = 0 := by
            dsimp [m]; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
          linear_combination this
        rw [hm0]; exact neg_ne_zero.mpr one_ne_zero
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff
      omega
    · have h1 := congrArg (Int.castRingHom (ZMod p))
        (OeisA217785Conjecture4R1H2Proof.eval_one_polyS m)
      have hf1 : f.eval 1 = (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) := by
        rw [Polynomial.eval_map, ← map_one (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]; rfl
      have h2f : (2 : ZMod p) * f.eval 1 = 0 := by
        rw [hf1]
        have h1' : (2 : ZMod p) * (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) =
            (((m : ℤ) + 1 : ℤ) : ZMod p) * (((m : ℤ) + 2 : ℤ) : ZMod p) := by
          simpa using h1
        have hm1 : (((m : ℤ) + 1 : ℤ) : ZMod p) = 0 := by
          dsimp [m]; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
        rw [h1', hm1, zero_mul]
      exact (mul_eq_zero.mp h2f).resolve_left h2ne
  by_cases hk1 : ((2 * k + 1 : ℤ) : ZMod p) = 0
  · apply OeisA217785Conjecture4R1H2Proof.not_irreducible_of_root_of_one_lt_natDegree
    · have hcoeff : f.coeff m ≠ 0 := by
        rw [Polynomial.coeff_map, OeisA217785Conjecture4R1H2Proof.coeff_polyS, if_pos le_rfl]
        dsimp [m]
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff
      omega
    · have h1 := congrArg (Int.castRingHom (ZMod p))
        (OeisA217785Conjecture4R1H2Proof.eval_one_polyS m)
      have hf1 : f.eval 1 = (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) := by
        rw [Polynomial.eval_map, ← map_one (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]; rfl
      have hn2 : ((m : ℤ) + 2 : ℤ) = 2 * ((2 * (k : ℤ) + 1) ^ 2) := by dsimp [m]; ring
      have h2f : (2 : ZMod p) * f.eval 1 = 0 := by
        rw [hf1]
        have h1' : (2 : ZMod p) * (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) =
            (((m : ℤ) + 1 : ℤ) : ZMod p) * (((m : ℤ) + 2 : ℤ) : ZMod p) := by
          simpa using h1
        rw [hn2] at h1'
        have hk1' : (2 : ZMod p) * (k : ZMod p) + 1 = 0 := by simpa using hk1
        rw [h1']
        push_cast
        rw [hk1']
        ring
      exact (mul_eq_zero.mp h2f).resolve_left h2ne
  exact OeisA217785Conjecture4R1H2Proof.case_odd_coprime k p hk hp hp2 hn1 hk1
namespace SunFamilies
open Polynomial OeisA217785
end SunFamilies
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

set_option maxRecDepth 4000 in
def Exact (P : Ideal R) (x : R) (m : ℕ) : Prop := x ∈ P^m ∧ x ∉ P^(m+1)

set_option maxRecDepth 4000 in
noncomputable def ord (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})

omit hp in
set_option maxRecDepth 4000 in
lemma Exact.eq (h : Exact P x m) : ord P x = m := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.1
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.2

set_option maxRecDepth 4000 in
lemma exact_ord (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : Exact P x (ord P x) := by
  classical
  have h : ∃ n : ℕ, x ∉ P^n := by
    by_contra! he
    have ht : x ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr he
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP.isPrime.ne_top,Ideal.mem_bot] at ht
    exact hx ht
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := fun hh => h1 (by simp [hh])
  have he : Exact P x (Nat.find h - 1) := by
    refine ⟨by_contradiction (Nat.find_min h (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  rwa [he.eq]

omit hp in
set_option maxRecDepth 4000 in
lemma Exact.unique (h : Exact P x m) (g : Exact P x n) : m = n := h.eq.symm.trans g.eq

omit hp in
set_option maxRecDepth 4000 in
lemma Exact.emul (h : Exact P x m) : emultiplicity P (Ideal.span {x}) = ↑m := by
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact h

set_option maxRecDepth 4000 in
lemma Exact.mul (h : Exact P x m) (g : Exact P y n) (h0 : P ≠ ⊥) : Exact P (x*y) (m+n) := by
  have ht : emultiplicity P (Ideal.span {x*y}) = ↑(m+n) := by
    rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime h0 hp.isPrime),
      h.emul,g.emul,Nat.cast_add]
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem] at ht
  exact ht

omit [IsDedekindDomain R] hp in
set_option maxRecDepth 4000 in
lemma unit (hx : x ∉ P) : Exact P x 0 := ⟨by simp,by simpa using hx⟩

set_option maxRecDepth 4000 in
lemma Exact.pow (h : Exact P x m) (h0 : P ≠ ⊥) (k : ℕ) : Exact P (x^k) (k*m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact unit (fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h h0

omit [IsDedekindDomain R] hp in
set_option maxRecDepth 4000 in
lemma Exact.pos (h : Exact P x m) : 0 < m ↔ x ∈ P := by
  constructor
  · exact fun he => Ideal.pow_le_self he.ne' h.1
  · intro he
    by_contra! hn
    exact h.2 (by simpa [show m = 0 by omega] using he)

omit [IsDedekindDomain R] hp in
set_option maxRecDepth 4000 in
lemma Exact.nz (h : Exact P x m) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Ideal.zero_mem _)

omit [IsDedekindDomain R] hp in
set_option maxRecDepth 4000 in
lemma Exact.lower (h : Exact P x m) (hn : n ≤ m) : x ∈ P^n := Ideal.pow_le_pow_right hn h.1

omit [IsDedekindDomain R] hp in
set_option maxRecDepth 4000 in
lemma Exact.add_hi (h : Exact P x m) (hy : y ∈ P^(m+1)) : Exact P (x+y) m := by
  refine ⟨(P^m).add_mem h.1 (Ideal.pow_le_pow_right (by omega : m ≤ m+1) hy),fun he => h.2 ?_⟩
  simpa using (P^(m+1)).sub_mem he hy

set_option maxRecDepth 4000 in
lemma Exact.div (h : Exact P (x*y) n) (g : Exact P x m) (h0 : P ≠ ⊥) :
    m ≤ n ∧ Exact P y (n-m) := by
  have hy := exact_ord P (right_ne_zero_of_mul h.nz)
  rw [h.unique (g.mul hy h0),Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,hy⟩
end SunNewton
namespace SunNewton
variable {p a M k i : ℕ}

set_option maxRecDepth 4000 in
lemma double_choose (hM : 2 ≤ M) (hk : 2 ≤ k) :
    M.choose k * (k*(k-1)) = M*(M-1)*(M-2).choose (k-2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  rw [hu,hv,add_comm 2 u,add_comm 2 v,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [show v+2-1 = v+1 by omega,show u+2-1 = u+1 by omega]
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq (u+1) (v+1),mul_assoc,
    ← Nat.add_one_mul_choose_eq, mul_assoc]

set_option maxRecDepth 4000 in
lemma choose_prev (hp : p.Prime) (hd : p^i ∣ M) (hk : k < p^i) (hm : 0 < M) :
    ¬ p ∣ (M-1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have hv : p ∣ M.choose (k+1) := by
      have h1 : p^i ∣ M.choose (k+1) * (k+1) := by
        have hh := Nat.add_one_mul_choose_eq (M-1) k
        rw [Nat.sub_add_cancel hm] at hh
        rw [← hh]
        exact dvd_mul_of_dvd_left hd _
      by_contra hn
      have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow_left i
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk (hcop.dvd_of_dvd_mul_left h1)
    have h2 := Nat.choose_succ_succ (M-1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at h2
    rw [h2] at hv
    exact fun h => ih (by omega) ((Nat.dvd_add_left h).mp hv)

set_option maxRecDepth 4000 in
lemma choose_power (hp : p.Prime) (hd : p^i ∣ M) (hm : 0 < M) :
    (M.choose (p^i)).factorization p + i = M.factorization p := by
  have ht : 0 < p^i := pow_pos hp.pos _
  have he := Nat.add_one_mul_choose_eq (M-1) (p^i-1)
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel ht] at he
  have h1 := choose_prev hp hd (by omega : p^i-1 < p^i) hm
  have h2 := Nat.le_of_dvd hm hd
  have h3 := congrArg (fun z : ℕ => z.factorization p) he

  rw [Nat.factorization_mul hm.ne' (Nat.choose_pos (by omega)).ne',
    Nat.factorization_mul (Nat.choose_pos h2).ne' ht.ne', Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow, Finsupp.smul_apply,
    hp.factorization_self, smul_eq_mul, mul_one,add_zero] at h3
  exact h3.symm

set_option maxRecDepth 4000 in
lemma choose_node (hp : p.Prime) (hi : 1 ≤ i) (hM : 2 ≤ M)
    (hd : p^i ∣ M ∨ p^i ∣ M-1) :
    (M.choose (p^i)).factorization p + i = (M*(M-1)).factorization p := by
  have ht := pow_dvd_pow p hi
  rw [pow_one] at ht
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hd with h|h
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub (ht.trans h) hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
    exact choose_power hp h (by omega)
  · have hn : ¬p ∣ M := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub hh (ht.trans h))
    have hlt := Nat.le_of_dvd (by omega : 0 < M-1) h
    have hn' : ¬p ∣ M-p^i := fun hh => hn (by
      simpa [Nat.sub_add_cancel (by omega : p^i ≤ M)] using dvd_add hh ht)
    have he := Nat.choose_mul_succ_eq (M-1) (p^i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at he
    have hf := congrArg (fun z : ℕ => z.factorization p) he

    rw [Nat.factorization_mul (Nat.choose_pos hlt).ne' (by omega),
      Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (by omega),Finsupp.add_apply,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hn',add_zero,add_zero] at hf
    rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,← hf]
    exact choose_power hp h (by omega)
end SunNewton
namespace SunNewton
variable {p a M i k : ℕ}

set_option maxRecDepth 4000 in
lemma split_pow (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    p^i ∣ M ∨ p^i ∣ M-1 := by
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hi
  by_cases h : p ∣ M
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub h hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hi
    exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)
  · rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add] at hi
    exact Or.inr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)

set_option maxRecDepth 4000 in
lemma split_bound (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : p^i ≤ M := by
  rcases split_pow hp hM hi with h|h
  · exact Nat.le_of_dvd (by omega) h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)

set_option maxRecDepth 4000 in
lemma choose_lower (_hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    (M*(M-1)).factorization p ≤ (M.choose k).factorization p + (k*(k-1)).factorization p := by
  have hv := congrArg (fun z : ℕ => z.factorization p) (double_choose (by omega : 2 ≤ M) hk)
  rw [Nat.factorization_mul (Nat.choose_pos hk').ne' (Nat.mul_pos (by omega) (by omega)).ne',
    Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply,Finsupp.add_apply] at hv
  omega

set_option maxRecDepth 4000 in
def node (p i : ℕ) := if i = 0 then 2 else p^i

set_option maxRecDepth 4000 in
lemma node_pos (hp : 2 < p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

set_option maxRecDepth 4000 in
lemma node_le (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : node p i ≤ M := by
  unfold node
  split
  · exact hM
  · exact split_bound hp hM hi

set_option maxRecDepth 4000 in
lemma node_eq (hp : p.Prime) (hp2 : 2 < p) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  by_cases h : i = 0
  · subst i
    have he := double_choose hM (show 2 ≤ 2 from le_rfl)
    have he' : M.choose 2 * 2 = M*(M-1) := by simpa using he
    have hv := congrArg (fun z : ℕ => z.factorization p) he'
    rw [Nat.factorization_mul (Nat.choose_pos hM).ne' (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)] at hv
    exact hv
  rw [node,if_neg h]
  exact choose_node hp (by omega) hM (split_pow hp hM hi)

set_option maxRecDepth 4000 in
lemma dominates (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ∃ i ≤ (M*(M-1)).factorization p, node p i ≤ k ∧
      (M*(M-1)).factorization p - i ≤ (M.choose k).factorization p := by
  have := choose_lower hp hk hk'
  let i := (M*(M-1)).factorization p - (M.choose k).factorization p
  refine ⟨i, Nat.sub_le _ _,?_,by unfold i; omega⟩
  unfold node
  split
  · exact hk
  · exact split_bound hp hk (by unfold i; omega)
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [NumberField L] hp in
set_option maxRecDepth 4000 in
lemma under_nat (P : Ideal (𝓞 L)) [P.LiesOver (Ideal.span {(p : ℤ)})] {n : ℕ} :
    (n : 𝓞 L) ∈ P ↔ p ∣ n := by
  have h := Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (n : ℤ)
  rw [Ideal.mem_span_singleton, map_natCast] at h
  exact h.symm.trans (by exact_mod_cast Iff.rfl)

set_option maxRecDepth 4000 in
lemma ram_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Exact P (p : 𝓞 L) (P.ramificationIdx ℤ) := by
  have he := exact_ord P (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  let J := Ideal.span {(p : ℤ)}
  have hJ : J ≠ ⊥ := by simpa [J] using hp.out.ne_zero
  have hmap : J.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx J P hJ]
  rwa [Ideal.ramificationIdx'_spec (n := ord P p)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.1)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.2)]

set_option maxRecDepth 4000 in
lemma over_ne (p : ℕ) [h : Fact p.Prime] (P : Ideal (𝓞 L))
    [P.LiesOver (Ideal.span {(p : ℤ)})] : P ≠ ⊥ := by
  have hh := (under_nat (p := p) P).mpr (dvd_refl p)
  intro he
  rw [he,Ideal.mem_bot] at hh
  exact h.out.ne_zero (by exact_mod_cast hh)

set_option maxRecDepth 4000 in
lemma nat_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {n : ℕ} (hn : n ≠ 0) :
    Exact P (n : 𝓞 L) (n.factorization p * P.ramificationIdx ℤ) := by
  let m := n / p^(n.factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have he : p^(n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have h := ((ram_exact (p := p) P).pow (over_ne p P) (n.factorization p)).mul
    (unit (mt (under_nat (p := p) P).mp hm)) (over_ne p P)
  rwa [← Nat.cast_pow,← Nat.cast_mul,he,add_zero] at h

omit hP in
set_option maxRecDepth 4000 in
lemma exact_smul (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : Exact P x m) :
    Exact P (σ.val • x) m := by
  refine ⟨SunLift.preserves σ _ hx.1,fun h => hx.2 ?_⟩
  simpa using SunLift.preserves σ⁻¹ _ h
end SunNewton
namespace SunNewton
variable {p a e d i j w : ℕ}

set_option maxRecDepth 4000 in
def width (p i : ℕ) := if i = 0 then p-2 else p^i*(p-1)

set_option maxRecDepth 4000 in
def weight (p a e d i : ℕ) := (a-i)*e + node p i*d

set_option maxRecDepth 4000 in
def Low (p a e d i : ℕ) := i ≤ a ∧ ∀ j ≤ a, weight p a e d i ≤ weight p a e d j

set_option maxRecDepth 4000 in
lemma node_step (hp : 2 < p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

set_option maxRecDepth 4000 in
lemma width_mono (hp : 2 < p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

set_option maxRecDepth 4000 in
lemma weight_step (hp : 2 < p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

set_option maxRecDepth 4000 in
lemma two_low (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

set_option maxRecDepth 4000 in
lemma low_exists (p a e d : ℕ) : ∃ i, Low p a e d i := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range (a+1)) (weight p a e d)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj => h j (Finset.mem_range.mpr (by omega))⟩

set_option maxRecDepth 4000 in
lemma two_slopes (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩

set_option maxRecDepth 4000 in
lemma first_low (hp : 2 < p) (h : e ≤ (p-2)*d) : Low p a e d 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have he := weight_step (e := e) (d := d) hp (show j < a by omega)
    have hm := Nat.mul_le_mul_right d (width_mono hp (Nat.zero_le j))
    rw [show width p 0 = p-2 from rfl] at hm
    exact (ih (by omega)).trans (by omega)

set_option maxRecDepth 4000 in
lemma low_derivative (hp : 2 < p) (ha : 1 ≤ a) (he : 0 < e)
    (hw : (p-2)*w < e) (hi : Low p a e d i)
    (ht : weight p a e d i = a*e+w+d) :
    (p-1)*d = e+w := by
  have h1 := hi.2 1 ha
  have hu : weight p a e d 1 + e = a*e + p*d := by
    unfold weight
    rw [show node p 1 = p by simp [node],add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel ha]
  have hd : e+w ≤ (p-1)*d := by rw [Nat.sub_mul,one_mul]; omega
  have hdp : w < d := by
    by_contra! h
    have hn := Nat.mul_le_mul_left (p-1) h
    rw [Nat.sub_mul,one_mul] at hd
    simp only [Nat.sub_mul,one_mul] at hn
    rw [Nat.sub_mul,two_mul] at hw
    omega
  rcases i with _|i
  · rw [weight,show node p 0 = 2 from rfl,Nat.sub_zero,two_mul] at ht
    omega
  rcases i with _|i
  · change weight p a e d 1 = a*e+w+d at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hv := hi.2 (i+1) (by have := hi.1; omega)
  have hs := weight_step (e := e) (d := d) hp (show i+1 < a from hi.1)
  have hh : p^(i+1) ≥ 2 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  rw [width,if_neg (by omega : i+1 ≠ 0), mul_assoc (p^(i+1))] at hs
  have hm := Nat.mul_le_mul hh hd
  omega
end SunNewton
namespace SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

set_option maxRecDepth 4000 in
lemma term_le (_hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

set_option maxRecDepth 4000 in
lemma term_exact (hx : x ∉ P) (ht : Exact P t d) (hk : k ≤ M) :
    Exact P (t^k*x^(M-k)*(M.choose k : 𝓞 L))
      ((M.choose k).factorization p * P.ramificationIdx ℤ + k*d) := by
  have h0 := over_ne p P
  have h := ((ht.pow h0 k).mul ((unit hx).pow h0 (M-k)) h0).mul
    (nat_exact (p := p) P (Nat.choose_pos hk).ne') h0
  rwa [mul_zero,add_zero,add_comm] at h

set_option maxRecDepth 4000 in
lemma taylor {R : Type} [CommRing R] (x t : R) {M : ℕ} (hM : 2 ≤ M) :
    (∑ k ∈ Icc 2 M, t^k*x^(M-k)*(M.choose k : R)) =
      (x+t)^M - x^M - M*x^(M-1)*t := by
  let f := fun k => t^k*x^(M-k)*(M.choose k : R)
  have h : range (M+1) = insert 0 (insert 1 (Icc 2 M)) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [add_comm x t,add_pow,h,sum_insert (by simp),sum_insert (by simp)]
  simp only [pow_zero,pow_one,one_mul, Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,mul_one]
  ring

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
lemma minimum_terms (hp2 : 2 < p) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have heq := node_eq hp.out hp2 hM hi'
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))
end SunNewton
namespace SunNewton
open Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] {e u : ℕ}

set_option maxRecDepth 4000 in
lemma scaled_cost [DecidableEq A] (w : A → ℕ) (s : Finset A) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e =
      ∑ i : A, if i ∈ s then u*w i else e := by
  rw [← sum_add_sum_compl s, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => (if_pos hi).symm
  · rw [← card_compl,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => (if_neg (mem_compl.mp hi)).symm

set_option maxRecDepth 4000 in
lemma cost_bound (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_le_sum
  intro i _
  split_ifs with h h' h''
  · exact le_rfl
  · exact ((hs i).mp h).le
  · exact le_of_not_gt (mt (hs i).mpr h)
  · exact le_rfl

set_option maxRecDepth 4000 in
lemma cost_strict (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) (ht : ¬ s ⊆ t) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e <
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_lt_sum
  · intro i _
    split_ifs with h h' h''
    · exact le_rfl
    · exact ((hs i).mp h).le
    · exact le_of_not_gt (mt (hs i).mpr h)
    · exact le_rfl
  · obtain ⟨i,h,h'⟩ := not_subset.mp ht
    exact ⟨i, mem_univ i, by rw [if_pos h,if_neg h']; exact (hs i).mp h⟩

omit [Fintype A] in
set_option maxRecDepth 4000 in
lemma exact_prod (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) : Exact P (∏ i ∈ s, x i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hw i).mul ih h0

set_option maxRecDepth 4000 in
lemma threshold_exact (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    Exact P ((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) (∑ i ∈ s, w i) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_univ];omega),card_univ,
    Nat.sub_sub_self (card_le_univ s)]
  have hmem : s ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [← add_sum_erase _ _ hmem]
  apply (exact_prod h0 x w hw s).add_hi
  apply Ideal.sum_mem
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have he := (mem_powersetCard.mp ht').2
  have hlt := cost_strict w s t hs (fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  rw [he] at hlt
  apply (exact_prod h0 x w hw t).lower
  by_contra! hn
  have := Nat.mul_le_mul_left u (show (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i by omega)
  omega

set_option maxRecDepth 4000 in
lemma threshold_bound (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) {k v : ℕ} (hk : k ≤ Fintype.card A)
    (hv : Exact P ((∏ i, (X + C (x i))).coeff k) v) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤ u*v + k*e ∧
    (Fintype.card A - s.card < k → u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e < u*v + k*e) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rwa [card_univ]),card_univ] at hv
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ univ.powersetCard (Fintype.card A - k), (∑ i ∈ t, w i) ≤ v := by
    by_contra! hn
    exact hv.2 (Ideal.sum_mem _ fun t ht => (exact_prod h0 x w hw t).lower (hn t ht))
  have he := (mem_powersetCard.mp ht).2
  have he' : Fintype.card A - t.card = k := by omega
  have hm := Nat.mul_le_mul_left u hle
  constructor
  · have h := cost_bound w s t hs
    rw [he'] at h
    exact h.trans (Nat.add_le_add_right hm _)
  · intro hlt
    have h := cost_strict w s t hs (fun h => by have := card_le_card h; omega)
    rw [he'] at h
    exact h.trans_le (Nat.add_le_add_right hm _)
end SunNewton
namespace SunNewton
variable {p a M j i k : ℕ}

set_option maxRecDepth 4000 in
lemma width_strict (hp : 2 < p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

set_option maxRecDepth 4000 in
lemma node_mono (hp : 2 < p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

set_option maxRecDepth 4000 in
lemma last_vertex (hp : 2 < p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

set_option maxRecDepth 4000 in
lemma last_coeff (hp : p.Prime) (hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp hp2 (by omega : 2 ≤ M) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunNewton
namespace SunNewton
open Finset Polynomial NumberField
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}

set_option maxRecDepth 4000 in
lemma binomial_coeff (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (k : ℕ) :
    (∏ i, (X + C (1-x i))).coeff k = ((n+2).choose (k+2) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + 1)) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,add_sub_cancel_right,pow_comp,
    (add_comp)] at h
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [← coeff_mul_X_pow _ 2 k,h,coeff_add,coeff_X_add_one_pow]
  rw [coeff_sub,coeff_C,if_neg (by omega),coeff_C_mul,coeff_add,coeff_X,coeff_one]
  simp

set_option maxRecDepth 4000 in
lemma count_at_vertex {b e u : ℕ} (he : 0 < e)
    (f : ℕ → ℕ) (hb : 2 ≤ b) (_hb' : b ≤ n+2)
    (h : ∀ k, 2 ≤ k → k ≤ n+2 → f b*u+b ≤ f k*u+k ∧ (b < k → f b*u+b < f k*u+k))
    {r : ℕ} (hr : r ≤ n)
    (hw : u*(f (r+2)*e) + r*e ≤ u*(f b*e) + (b-2)*e)
    (ht : r < b-2 → u*(f (r+2)*e) + r*e < u*(f b*e) + (b-2)*e) :
    r+2 = b := by
  obtain ⟨hle,hlt⟩ := h (r+2) (by omega) (by omega)
  have eq : u*(f b*e) + (b-2)*e + 2*e = (f b*u+b)*e := by
    rw [add_assoc,← add_mul,Nat.sub_add_cancel hb]; ring
  have eq' : u*(f (r+2)*e) + r*e + 2*e = (f (r+2)*u+(r+2))*e := by ring
  rcases lt_trichotomy (r+2) b with h'|h'|h'
  · have := Nat.mul_le_mul_right e hle
    have := ht (by omega)
    omega
  · exact h'
  · have := Nat.mul_lt_mul_of_pos_right (hlt h') he
    omega
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxRecDepth 4000 in
lemma count_layers (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunNewton
namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

set_option maxRecDepth 4000 in
lemma root_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring

set_option maxRecDepth 4000 in
lemma derivative_order (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d) :
    Exact P ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) (a*e+w+d) := by
  have h₀ := over_ne p P
  have h := nat_exact (p := p) P (Nat.mul_ne_zero (by omega) (by omega) : (n+2)*(n+2-1) ≠ 0)
  rw [ha,he] at h
  have h' := (h.mul hw h₀).mul hd h₀
  have heq : (((n+2)*(n+2-1) : ℕ) : 𝓞 L)*(1-x)*(y-x) =
      x * ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) := by
    rw [add_sub_cancel,hy,hr,mul_sub x,show x*(((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) =
      ((n+2 : ℕ) : 𝓞 L)*x^(n+2)*(y-x) by rw [show n+2-1 = n+1 by omega,pow_succ' x (n+1)]; ring,hr]
    rw [show n+2-1 = n+1 by omega]
    push_cast
    ring
  rw [heq] at h'
  exact (h'.div (unit hx) h₀).2

set_option maxRecDepth 4000 in
lemma pair_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d)
    (hw' : (p-2)*w < e) (hd' : 0 < d) :
    (p-1)*d = e+w ∨ ∃ r < a, 1 ≤ r ∧ width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  obtain ⟨hmem,h⟩ := minimum_terms hp2 (by omega : 2 ≤ n+2) hx ha he hd hd' hi
  have hder := derivative_order ha he hx hr hy hw hd
  rcases h with h|⟨r,hra,h⟩
  · exact Or.inl (low_derivative hp2 ha' (by omega) hw' hi (h.unique hder))
  by_cases hr0 : r = 0
  · subst r
    rw [show width p 0 = p-2 from rfl] at h
    have hz := first_low (a := a) hp2 h.ge
    have hv := hz.2 i hi.1
    change a*e+2*d ≤ weight p a e d i at hv
    rw [two_mul] at hv
    have hwd : w < d := lt_of_not_ge fun hn => by
      have := Nat.mul_le_mul_left (p-2) hn
      omega
    exact (hder.2 (Ideal.pow_le_pow_right (by omega : a*e+w+d+1 ≤ weight p a e d i) hmem)).elim
  exact Or.inr ⟨r,hra,by omega,h⟩
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {k : ℕ}

set_option maxRecDepth 4000 in
lemma fraction (hx : Exact P x k) (hy : Exact P y k) (h0 : P ≠ ⊥) :
    ∃ a b : R, a ∉ P ∧ b ∉ P ∧ x*a = y*b := by
  obtain ⟨J,hJ⟩ : P^k ∣ Ideal.span {y} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact hy.1
  have hnp : ¬ J ≤ P := by
    intro h
    apply hy.2
    rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_succ]
    exact Ideal.mul_mono le_rfl h
  obtain ⟨a,ha,hap⟩ := SetLike.not_le_iff_exists.mp hnp
  have hh := Ideal.mul_mem_mul hx.1 ha
  rw [← hJ,Ideal.mem_span_singleton] at hh
  obtain ⟨b,hb⟩ := hh
  refine ⟨a,b,hap,fun h => ?_,hb⟩
  have hh := Ideal.mul_mem_mul hy.1 h
  rw [← pow_succ,← hb] at hh
  exact (hx.mul (unit hap) h0).2 hh
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxRecDepth 4000 in
lemma order_fixed (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∀ (z : 𝓞 M) (d : ℕ), Exact Q (algebraMap (𝓞 M) (𝓞 L) z) d →
      Q.ramificationIdx ℤ ∣ d := by
  intro M z d hz
  let J := Q.under (𝓞 M)
  let : J.IsMaximal := Ideal.IsMaximal.under _ Q
  have hpQ := (under_nat (p := p) Q).mpr (dvd_refl p)
  have h1 : (p : 𝓞 M) ∈ J := (Ideal.mem_under _ _).mpr (by simpa using hpQ)
  have h0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at h1
    exact hp.out.ne_zero (by exact_mod_cast h1)
  have ht : Exact J (p : 𝓞 M) 1 := ⟨by simpa using h1,SunTame.unramified (p := p) Q⟩
  have hz0 : z ≠ 0 := fun h => hz.nz (by rw [h,map_zero])
  let m := ord J z
  have hm := ht.pow h0 m
  rw [mul_one] at hm
  obtain ⟨a,b,ha,hb,he⟩ := fraction (exact_ord J hz0) hm h0
  let f := algebraMap (𝓞 M) (𝓞 L)
  have ha' : f a ∉ Q := mt (Ideal.mem_under _ _).mpr ha
  have hb' : f b ∉ Q := mt (Ideal.mem_under _ _).mpr hb
  have he' := congrArg f he
  rw [map_mul,map_mul,map_pow,map_natCast] at he'
  have h := hz.mul (unit ha') (over_ne p Q)
  rw [show algebraMap (𝓞 M) (𝓞 L) z * f a = _ from he'] at h
  have ht' := ((ram_exact (p := p) Q).pow (over_ne p Q) m).mul (unit hb') (over_ne p Q)
  exact ⟨m, (h.unique ht').trans (mul_comm _ _)⟩

set_option maxRecDepth 4000 in
lemma orbit_order {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (i : A) {d : ℕ} (hd : Exact Q (x i) d) :
    Q.ramificationIdx ℤ ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard * d := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let s := (orbit I i).toFinset
  have hi (σ : Gal(L/ℚ)) (hσ : σ ∈ I) (j : A) : σ • j ∈ s ↔ j ∈ s := by
    let u : I := ⟨σ,hσ⟩
    change u • j ∈ (orbit I i).toFinset ↔ j ∈ (orbit I i).toFinset
    simp only [Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  obtain ⟨z,hz⟩ := SunBlocks.fixed_product Q x he s hi
  apply order_fixed p Q z
  rw [hz,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
  have ht : ∀ j ∈ s, Exact Q (x j) d := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact exact_smul σ hd
  change Exact Q (∏ j ∈ s, x j) (∑ _j ∈ s, d)
  suffices h : ∀ t ⊆ s, Exact Q (∏ j ∈ t, x j) (∑ _j ∈ t, d) from h _ (subset_refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty,sum_empty]
    exact unit (fun he => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he))
  | @insert j t hj ih =>
    intro h
    rw [prod_insert hj,sum_insert hj]
    exact (ht j (h (mem_insert_self _ _))).mul (ih (fun _ hu => h (mem_insert_of_mem hu))) (over_ne p Q)
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {d k : ℕ}

set_option maxRecDepth 4000 in
lemma expand (hx : Exact P x d) (hy : y ∈ P^d) (h0 : P ≠ ⊥) :
    ∃ c : R, y-c*x ∈ P^(d+1) := by
  have he := Ideal.irreducible_pow_sup_of_ge (Ideal.prime_of_isPrime h0 hP.isPrime).irreducible
    (d+1) (by rw [hx.emul]; exact_mod_cast Nat.le_succ d)
  rw [show multiplicity P (Ideal.span {x}) = d from hx.eq] at he
  rw [← he,Submodule.mem_sup] at hy
  obtain ⟨z,hz,w,hw,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨c,by simpa using hz⟩

omit [IsDedekindDomain R] hP in
set_option maxRecDepth 4000 in
lemma pow_error (hx : x ∈ P^d) (hy : y ∈ P^d) (h : x-y ∈ P^(d+1)) (k : ℕ) :
    x^k-y^k ∈ P^(k*d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Ideal.mul_mem_mul ih hx
    have hv := Ideal.mul_mem_mul (Ideal.pow_mem_pow hy k) h
    rw [← pow_mul,mul_comm d k,← pow_add] at hv
    rw [← pow_add] at hh
    rw [pow_succ x,pow_succ y,Nat.succ_mul,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by ring]
    exact Ideal.add_mem _ (by rwa [show k*d+d+1=k*d+1+d by omega]) (by rwa [add_assoc])
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))

omit hQ in
set_option maxRecDepth 4000 in
lemma action_iter {z c : 𝓞 L} (hz : z ∈ Q^d) (h : σ.val • z-c*z ∈ Q^(d+1)) (k : ℕ) :
    (σ^k).val • z-c^k*z ∈ Q^(d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := SunLift.preserves σ (d+1) ih
    rw [smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
    have hu := Ideal.mul_mem_mul (σ.prop (c^k)) hz
    rw [← pow_succ'] at hu
    have hs := (Q^(d+1)).add_mem ht ((Q^(d+1)).add_mem (Ideal.mul_mem_left _ (σ.val • c^k) h)
      (Ideal.mul_mem_left _ c hu))
    rw [pow_succ c]
    convert hs using 1
    ring

set_option maxRecDepth 4000 in
lemma fixed_order {z t : 𝓞 L} (h0 : Q ≠ ⊥) (ht : Exact Q t d)
    (hz : z ∈ Q^d) (hf : σ.val • t = t) :
    σ.val • z - z ∈ Q^(d+1) := by
  obtain ⟨b,hb⟩ := expand ht hz h0
  have hu := SunLift.preserves σ (d+1) hb
  rw [smul_sub,smul_mul',hf] at hu
  have hv := Ideal.mul_mem_mul (σ.prop b) ht.1
  rw [← pow_succ'] at hv
  have hs := (Q^(d+1)).add_mem ((Q^(d+1)).sub_mem hu hb) hv
  convert hs using 1
  ring

set_option maxRecDepth 4000 in
lemma denominator {z t : 𝓞 L} (h0 : Q ≠ ⊥) (hz : Exact Q z d)
    (ht : Exact Q t (k*d)) (hf : σ.val • t = t) :
    (σ^k).val • z-z ∈ Q^(d+1) := by
  obtain ⟨c,hc⟩ := expand hz (SunLift.preserves σ d hz.1) h0
  have hpow := pow_error (SunLift.preserves σ d hz.1) (Ideal.mul_mem_left _ _ hz.1) hc k
  rw [← smul_pow',mul_pow] at hpow
  have hpow' := hz.pow h0 k
  have hu := (Q^(k*d+1)).sub_mem (fixed_order σ h0 ht hpow'.1 hf) hpow
  have h1 : c^k-1 ∈ Q := by
    by_contra hn
    apply ((unit hn).mul hpow' h0).2
    rw [zero_add]
    convert hu using 1
    ring
  have hv := Ideal.mul_mem_mul h1 hz.1
  rw [← pow_succ'] at hv
  have hw := (Q^(d+1)).add_mem (action_iter σ hz.1 hc k) hv
  convert hw using 1
  ring
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction

set_option maxRecDepth 4000 in
lemma remove_primes {G : Type} [Group G] [Finite G] (m : ℕ) (g : G) (r : ℕ)
    (hr : orderOf g ≤ r) : m.Coprime (orderOf (g^(m^r))) := by
  induction r generalizing g with
  | zero => have := orderOf_pos g; omega
  | succ r ih =>
    by_cases hc : (orderOf g).Coprime m
    · exact hc.symm.coprime_dvd_right (orderOf_pow_dvd _)
    rw [pow_succ' m, pow_mul]
    apply ih
    rw [orderOf_pow]
    have hh := Nat.gcd_pos_of_pos_left m (orderOf_pos g)
    have ht : 1 < (orderOf g).gcd m := lt_of_le_of_ne hh (Ne.symm hc)
    exact Nat.le_of_lt_succ ((Nat.div_lt_self (orderOf_pos g) ht).trans_le hr)
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
  {d k l w a n : ℕ} {x : 𝓞 L} (σ : Q.inertia Gal(L/ℚ))

set_option maxRecDepth 4000 in
lemma moved (h0 : Q ≠ ⊥) (hd : Exact Q (σ.val • x-x) d)
    (hm : (orderOf σ : 𝓞 L) ∉ Q) (hs : σ.val • (σ.val • x-x)-(σ.val • x-x) ∈ Q^(d+1)) :
    False := by
  let z := σ.val • x-x
  have hh (j : ℕ) : (σ^j).val • x - x - j*z ∈ Q^(d+1) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have ht := SunLift.preserves σ (d+1) hj
      rw [smul_sub,smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
      have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
        (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
      rw [hn] at ht
      have ht' := (Q^(d+1)).add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) hs)
      convert ht' using 1
      unfold z
      push_cast
      ring
  have h := hh (orderOf σ)
  rw [pow_orderOf_eq_one,Subgroup.coe_one,one_smul,sub_self,zero_sub] at h
  apply ((unit hm).mul hd h0).2
  rw [zero_add]
  simpa [z] using (Q^(d+1)).neg_mem h

set_option maxRecDepth 4000 in
lemma cannot_move (hd : Exact Q (σ.val • x-x) d)
    (hc : p.Coprime (orderOf σ)) (hk : k.Coprime (orderOf σ))
    (he : k*d = l*Q.ramificationIdx ℤ) : False := by
  have h0 := over_ne p Q
  have ht := (ram_exact (p := p) Q).pow h0 l
  rw [← he] at ht
  have hf : σ.val • (p : 𝓞 L)^l = (p : 𝓞 L)^l := by
    rw [smul_pow',show σ.val • (p : 𝓞 L) = (p : 𝓞 L) from map_natCast
      (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) p]
  have hu := denominator σ h0 hd ht hf
  have hm : (orderOf σ : 𝓞 L) ∉ Q :=
    mt (under_nat (p := p) Q).mp (hp.out.coprime_iff_not_dvd.mp hc)
  apply moved σ h0 hd hm
  obtain ⟨m,he'⟩ := exists_pow_eq_self_of_coprime hk
  have h : (σ^k).val • (σ.val • x-x) - 1*(σ.val • x-x) ∈ Q^(d+1) := by rwa [one_mul]
  have hh := action_iter (σ^k) hd.1 h m
  rwa [he',one_pow,one_mul] at hh

set_option maxRecDepth 4000 in
lemma ordinary_fixed (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (hx : x ∉ Q)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact Q (1-x) w) (hw' : (p-2)*w < Q.ramificationIdx ℤ)
    (hc : (p*(p-1)).Coprime (orderOf σ)) : σ.val • x = x := by
  by_contra h
  have hd := exact_ord Q (sub_ne_zero.mpr h)
  have hd' := hd.pos.mpr (σ.prop x)
  have hy := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at hy
  obtain ⟨hp',hp1⟩ := Nat.coprime_mul_iff_left.mp hc
  rcases pair_order (y := σ.val • x) hp2 ha ha' rfl hx hr hy hw hd hw' hd' with hδ|⟨r,_,hr',hδ⟩
  · by_cases h0 : w = 0
    · exact cannot_move σ hd hp' hp1 (l := 1) (by rw [one_mul,hδ,h0,add_zero])
    obtain ⟨r,_,hwid⟩ := root_order hp2 ha rfl hr hw (by omega)
    have hr0 : r ≠ 0 := by rintro rfl; exact hw'.ne hwid
    rw [width,if_neg hr0] at hwid
    apply cannot_move σ hd hp' (((hp'.pow_left r).mul_left hp1).mul_left hp1)
      (l := p^r*(p-1)+1)
    rw [mul_assoc (p^r*(p-1)),hδ,mul_add,hwid,add_mul,one_mul]
  · rw [width,if_neg (by omega : r ≠ 0)] at hδ
    exact cannot_move σ hd hp' ((hp'.pow_left r).mul_left hp1) (l := 1) (by rw [one_mul];exact hδ)
end SunNewton
namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

set_option maxRecDepth 4000 in
lemma level_count (hp : 2 < p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

set_option maxRecDepth 4000 in
lemma level_orbit (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => width p j*w i = e
  have hcard : S.card = width p j := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ width p r*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < width p j := by
    unfold width
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (hw _).unique
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ width p j*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunNewton
namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open SunBasic
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma zero_fixed {Q : Ideal (𝓞 L)} [Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∈ Q) : σ.val • x = x := by
  have hy : σ.val • x ∈ Q := by simpa using Q.add_mem (σ.prop x) hx
  have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have hh := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hx)
      (Ideal.pow_mem_of_mem _ hx (n+2) (by omega))
    rw [hr,sub_sub_cancel] at hh
    exact hh
  apply SunBlocks.unique_zero Q (Nat.succ_pos n) hn _ _ hy hx _ hr
  have h := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at h
  exact h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma isolate (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (ha : ((n+2)*(n+2-1)).factorization p = a) (ha' : 1 ≤ a)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show width p 0 = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : ord Q (1-x i) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := SunLift.isolate_long b (by omega) (hb.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hb)⟩

set_option maxRecDepth 4000 in
theorem neighbor_cycle (hp : p.Prime) (hl : 3 < p) (hN : p ∣ n+1 ∨ p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h1 : 1 ≤ ((n+2)*(n+2-1)).factorization p := by
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨σ,hσ,hk⟩ := isolate hp hl rfl h1 Q hc x hx hu he hr
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hk
end SunNewton
namespace SunNewton
open Finset NumberField
variable {R : Type} [CommRing R] {p : ℕ}

set_option maxRecDepth 4000 in
lemma expansion_p (hp : p.Prime) (t : R) :
    ∃ c : R, (t+1)^p - 1 = t^p + p*t*(1+t*c) := by
  let b (k : ℕ) := p.choose (k+2) / p
  have hb (k : ℕ) (hk : k < p-2) : p * b k = p.choose (k+2) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let c := ∑ k ∈ range (p-2), t^k * (b k : R)
  have ht : (p : R)*(t^2*c) = ∑ k ∈ range (p-2), t^(k+2) * (p.choose (k+2) : R) := by
    unfold c
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk),Nat.cast_mul,pow_add];ring
  refine ⟨c,?_⟩
  have hp2 := hp.two_le
  rw [add_pow,sum_range_succ,show p = p-2+1+1 by omega]
  rw [sum_range_succ',sum_range_succ',show p-2+1+1=p by omega]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right,Nat.cast_one,
    pow_zero,zero_add,pow_one,Nat.choose_one_right,← ht]
  ring
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L} {d d' e : ℕ}

set_option maxRecDepth 4000 in
lemma raise_step (he : Q.ramificationIdx ℤ = e)
    (hx : Exact Q (x-1) d) (ht : 0 < d) (hy : Exact Q (x^p-1) d') :
    (p*d < d+e ∧ d' = p*d) ∨ (p*d = d+e ∧ d+e ≤ d') ∨ (d+e < p*d ∧ d' = d+e) := by
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  have hu : 1+(x-1)*c ∉ Q := by
    intro h
    have hh := Q.sub_mem h (Ideal.mul_mem_right c Q (hx.pos.mp ht))
    rw [add_sub_cancel_right] at hh
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
  have h0 := over_ne p Q
  have h1 := hx.pow h0 p
  have h2 := ((ram_exact (p := p) Q).mul hx h0).mul (unit hu) h0
  rw [add_zero,he,add_comm e d] at h2
  rw [hc] at hy
  rcases lt_trichotomy (p*d) (d+e) with h|h|h
  · exact Or.inl ⟨h,hy.unique (h1.add_hi (h2.lower h))⟩
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_contra! hl
    exact hy.2 (Ideal.add_mem _ (h1.lower (by omega)) (h2.lower hl))
  · rw [add_comm] at hy
    exact Or.inr (Or.inr ⟨h,hy.unique (h2.add_hi (h1.lower h))⟩)
end SunNewton
namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x : 𝓞 L} {a d e k : ℕ}

set_option maxRecDepth 4000 in
lemma power_order (he : Q.ramificationIdx ℤ = e) (he' : 0 < e)
    (hx : Exact Q (x-1) d) (ht : 0 < d)
    (hy : Exact Q (x^(p^a)-1) ((a+k)*e)) :
    d = k*e ∨ (0 < k ∧ (p-1)*d = e) ∨ ∃ m, p ∣ m ∧ m*d = e := by
  induction a generalizing k x d with
  | zero =>
    rw [pow_zero,pow_one,zero_add] at hy
    exact Or.inl (hx.unique hy)
  | succ a ih =>
    rw [pow_succ' p,pow_mul,show a+1+k = a+(k+1) by omega] at hy
    have h0 : x^p - 1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
    have hw := exact_ord Q h0
    let b := ord Q (x^p-1)
    have hs := raise_step he hx ht hw
    have hb : 0 < b := by
      change 0 < ord Q (x^p-1)
      have := Nat.mul_pos hp.out.pos ht
      rcases hs with h|h|h <;> omega
    have hlarge (h : (p-1)*d ≤ e) : d ≤ e :=
      (Nat.le_mul_of_pos_left d (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    have ht' : (p-1)*d + d = p*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.out.pos]
    have hm (h : (p-1)*b ≤ e) : b ≤ e :=
      (Nat.le_mul_of_pos_left b (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    rcases ih hw hb hy with hj|hj|⟨m,hpm,hm'⟩
    · rw [Nat.succ_mul] at hj
      rcases hs with ⟨hs,hts⟩|⟨hs,hts⟩|⟨hs,hts⟩
      · have := hlarge (by omega)
        have hh : k = 0 := by
          by_contra hn
          have := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hn)
          omega
        rw [hh,zero_mul] at hj
        exact Or.inr (Or.inr ⟨p,dvd_refl _,by omega⟩)
      · refine Or.inr (Or.inl ⟨?_,by omega⟩)
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hj
        omega
      · exact Or.inl (by omega)
    · have hle := hm hj.2.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨(p-1)*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hj.2⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm';omega)
      have hle := (Nat.le_mul_of_pos_left b hmpos).trans hm'.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨m*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hm'⟩)
end SunNewton

end
