import Mathlib

open Polynomial Finset

private lemma lagrange_coeff_eq {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (m : ℕ) (hS : S.card = m + 1) (f : K[X]) (hf : f.natDegree ≤ m) :
    f.coeff m = ∑ x ∈ S, f.eval x * (∏ x' ∈ S.erase x, (x - x'))⁻¹ := by
  let w : K → K := fun x => (∏ x' ∈ S.erase x, (x - x'))⁻¹
  let q : K → K[X] := fun x => ∏ x' ∈ S.erase x, (X - C x')
  let Q : K[X] := ∑ x ∈ S, C (f.eval x * w x) * q x
  have hq_monic : ∀ x ∈ S, (q x).Monic := fun x _ =>
    monic_prod_of_monic _ _ fun x' _ => monic_X_sub_C x'
  have hq_deg : ∀ x ∈ S, (q x).natDegree = m := by
    intro x hx
    have h1 : (q x).natDegree = ∑ x' ∈ S.erase x, (X - C x').natDegree :=
      natDegree_prod_of_monic _ _ fun x' _ => monic_X_sub_C x'
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at h1
    rw [h1, card_erase_of_mem hx, hS]
    omega
  have hQ_deg : Q.natDegree ≤ m := by
    refine natDegree_sum_le_of_forall_le S _ fun x hx => ?_
    exact (natDegree_C_mul_le _ _).trans (le_of_eq (hq_deg x hx))
  have hQ_eval : ∀ a ∈ S, Q.eval a = f.eval a := by
    intro a ha
    have hev : Q.eval a = ∑ x ∈ S, (f.eval x * w x) * (q x).eval a := by
      change (evalRingHom a) Q = _
      simp only [Q, map_sum, map_mul, coe_evalRingHom, eval_C]
    rw [hev, sum_eq_single a]
    · have hne : (∏ x' ∈ S.erase a, (a - x')) ≠ 0 :=
        prod_ne_zero_iff.mpr fun x' hx' => sub_ne_zero.mpr (ne_of_mem_erase hx').symm
      have hqa : (q a).eval a = ∏ x' ∈ S.erase a, (a - x') := by
        simp [q, eval_prod]
      rw [hqa, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · intro x hx hxa
      have hqa : (q x).eval a = 0 := by
        simp only [q, eval_prod, eval_sub, eval_X, eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨hxa.symm, ha⟩) (sub_self a)
      rw [hqa, mul_zero]
    · intro h; exact absurd ha h
  have hfQ : f = Q := by
    by_contra hne
    have hsub : f - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (f - Q).natDegree ≤ m := by
      simpa using natDegree_sub_le_of_le hf hQ_deg
    have hcard : S.card ≤ (f - Q).roots.toFinset.card := by
      refine card_le_card fun a ha => ?_
      rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, hQ_eval a ha, sub_self]
    have hle : (f - Q).roots.toFinset.card ≤ (f - Q).roots.card :=
      Multiset.toFinset_card_le _
    have hroots : (f - Q).roots.card ≤ (f - Q).natDegree := card_roots' _
    omega
  have hQ_coeff : Q.coeff m = ∑ x ∈ S, (f.eval x * w x) * (q x).coeff m := by
    have h1 : Q.coeff m = (lcoeff K m) Q := rfl
    rw [h1]
    simp only [Q, map_sum, lcoeff_apply, coeff_C_mul]
  rw [hfQ, hQ_coeff]
  refine sum_congr rfl fun x hx => ?_
  have hlead : (q x).coeff m = 1 := by
    rw [← hq_deg x hx, ← leadingCoeff, (hq_monic x hx).leadingCoeff]
  rw [hlead, mul_one, hQ_eval x hx]

private noncomputable def gPoly {K : Type*} [CommRing K] : ℕ → K[X]
  | 0 => X
  | k + 1 => gPoly k ^ 2 - C 2

private lemma gPoly_eval {K : Type*} [CommRing K] (k : ℕ) (z : K) :
    (gPoly k).eval z = (fun t : K => t ^ 2 - 2)^[k] z := by
  induction k with
  | zero => simp [gPoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp [gPoly, ih]

private lemma gPoly_monic_deg {K : Type*} [Field K] (k : ℕ) :
    (gPoly k : K[X]).Monic ∧ (gPoly k : K[X]).natDegree = 2 ^ k := by
  induction k with
  | zero => simp [gPoly]
  | succ k ih =>
    obtain ⟨hm, hd⟩ := ih
    have hsq_m : (gPoly k ^ 2 : K[X]).Monic := hm.pow 2
    have hsq_d : (gPoly k ^ 2 : K[X]).natDegree = 2 ^ (k + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ, mul_comm]
    have hlt : (C 2 : K[X]).degree < (gPoly k ^ 2 : K[X]).degree := by
      rw [Polynomial.degree_eq_natDegree hsq_m.ne_zero, hsq_d]
      refine lt_of_le_of_lt degree_C_le ?_
      have hpos : (0 : ℕ) < 2 ^ (k + 1) := by positivity
      exact_mod_cast hpos
    refine ⟨?_, ?_⟩
    · exact hsq_m.sub_of_left hlt
    · rw [gPoly, natDegree_sub_eq_left_of_natDegree_lt]
      · exact hsq_d
      · rw [natDegree_C, hsq_d]
        positivity

theorem Conjectures.PrimeCertificates.LucasAdditiveGrid : (by
  classical
  exact
    ∀ (p l : ℕ) [Fact (Nat.Prime p)], 1 ≤ l → 2 ^ l < p →
      let g := fun z : ZMod p => z ^ 2 - 2
      ∀ (X Y : Finset (ZMod p)) (u v : ZMod p → ZMod p),
        2 ≤ X.card → 2 ≤ Y.card →
        (∀ x ∈ X, ∀ y ∈ Y, g^[l] (x + y) = u x + v y) →
        X.card + Y.card ≤ 2 ^ l + 1) := by
  classical
  intro p l hp hl hlt g X Y u v hX hY huv
  by_contra hbig
  set d : ℕ := 2 ^ l
  have hd2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hl
    simpa [d] using this
  set a : ℕ := min (X.card - 1) (d - 1)
  set b : ℕ := d - a
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b = d := by omega
  have haX : a + 1 ≤ X.card := by omega
  have hbY : b + 1 ≤ Y.card := by omega
  obtain ⟨X', hX'sub, hX'card⟩ := exists_subset_card_eq haX
  obtain ⟨Y', hY'sub, hY'card⟩ := exists_subset_card_eq hbY
  let wX : ZMod p → ZMod p := fun x => (∏ x' ∈ X'.erase x, (x - x'))⁻¹
  let wY : ZMod p → ZMod p := fun y => (∏ y' ∈ Y'.erase y, (y - y'))⁻¹
  have hLX_pow : ∀ i ≤ a, (∑ x ∈ X', x ^ i * wX x) = if i = a then 1 else 0 := by
    intro i hi
    have hdeg : ((Polynomial.X : (ZMod p)[X]) ^ i).natDegree ≤ a := by
      rw [natDegree_X_pow]
      exact hi
    have h := lagrange_coeff_eq X' a hX'card ((Polynomial.X : (ZMod p)[X]) ^ i) hdeg
    simp only [eval_pow, eval_X, coeff_X_pow] at h
    rw [← h]
    by_cases hia : i = a
    · simp [hia]
    · have hia' : a ≠ i := Ne.symm hia
      simp [hia, hia']
  have hLY_pow : ∀ j ≤ b, (∑ y ∈ Y', y ^ j * wY y) = if j = b then 1 else 0 := by
    intro j hj
    have hdeg : ((Polynomial.X : (ZMod p)[X]) ^ j).natDegree ≤ b := by
      rw [natDegree_X_pow]
      exact hj
    have h := lagrange_coeff_eq Y' b hY'card ((Polynomial.X : (ZMod p)[X]) ^ j) hdeg
    simp only [eval_pow, eval_X, coeff_X_pow] at h
    rw [← h]
    by_cases hjb : j = b
    · simp [hjb]
    · have hjb' : b ≠ j := Ne.symm hjb
      simp [hjb, hjb']
  have hsumX0 : ∑ x ∈ X', wX x = 0 := by
    have h := hLX_pow 0 (by omega)
    simpa [show (0 : ℕ) ≠ a by omega] using h
  have hsumY0 : ∑ y ∈ Y', wY y = 0 := by
    have h := hLY_pow 0 (by omega)
    simpa [show (0 : ℕ) ≠ b by omega] using h
  have hLHS : ∑ x ∈ X', ∑ y ∈ Y', wX x * wY y * g^[l] (x + y) = 0 := by
    calc
      ∑ x ∈ X', ∑ y ∈ Y', wX x * wY y * g^[l] (x + y)
          = ∑ x ∈ X', ∑ y ∈ Y', ((wX x * u x) * wY y + wX x * (wY y * v y)) := by
            refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
            rw [huv x (hX'sub hx) y (hY'sub hy)]
            ring
      _ = (∑ x ∈ X', ∑ y ∈ Y', (wX x * u x) * wY y) +
            (∑ x ∈ X', ∑ y ∈ Y', wX x * (wY y * v y)) := by
            simp only [sum_add_distrib]
      _ = (∑ x ∈ X', (wX x * u x) * (∑ y ∈ Y', wY y)) +
            (∑ x ∈ X', wX x * (∑ y ∈ Y', wY y * v y)) := by
            simp only [← mul_sum]
      _ = 0 := by
            rw [hsumY0]
            simp only [mul_zero, sum_const_zero, zero_add]
            rw [← sum_mul, hsumX0, zero_mul]
  set P : (ZMod p)[X] := gPoly l
  obtain ⟨hPm, hPd⟩ := gPoly_monic_deg (K := ZMod p) l
  have hRHS : ∑ x ∈ X', ∑ y ∈ Y', wX x * wY y * g^[l] (x + y) = (Nat.choose d a : ZMod p) := by
    have hPeval : ∀ x y : ZMod p,
        g^[l] (x + y) = ∑ k ∈ range (d + 1), P.coeff k * (x + y) ^ k := by
      intro x y
      rw [← gPoly_eval]
      change P.eval (x + y) = _
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hPd))]
    have hstep1 :
        ∑ x ∈ X', ∑ y ∈ Y', wX x * wY y * g^[l] (x + y) =
          ∑ k ∈ range (d + 1), P.coeff k *
            ∑ i ∈ range (k + 1), (Nat.choose k i : ZMod p) *
              ((∑ x ∈ X', x ^ i * wX x) * (∑ y ∈ Y', y ^ (k - i) * wY y)) := by
      simp_rw [hPeval, add_pow]
      calc
        ∑ x ∈ X', ∑ y ∈ Y', wX x * wY y *
            ∑ k ∈ range (d + 1), P.coeff k *
              ∑ i ∈ range (k + 1), x ^ i * y ^ (k - i) * (Nat.choose k i : ZMod p)
            = ∑ x ∈ X', ∑ y ∈ Y', ∑ k ∈ range (d + 1), ∑ i ∈ range (k + 1),
                P.coeff k * (Nat.choose k i : ZMod p) *
                  ((x ^ i * wX x) * (y ^ (k - i) * wY y)) := by
              refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
              simp only [mul_sum]
              refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
        _ = ∑ k ∈ range (d + 1), ∑ x ∈ X', ∑ y ∈ Y', ∑ i ∈ range (k + 1),
                P.coeff k * (Nat.choose k i : ZMod p) *
                  ((x ^ i * wX x) * (y ^ (k - i) * wY y)) := by
              trans (∑ x ∈ X', ∑ k ∈ range (d + 1), ∑ y ∈ Y', ∑ i ∈ range (k + 1),
                P.coeff k * (Nat.choose k i : ZMod p) *
                  ((x ^ i * wX x) * (y ^ (k - i) * wY y)))
              · exact sum_congr rfl fun x _ => sum_comm
              · exact sum_comm
        _ = ∑ k ∈ range (d + 1), ∑ i ∈ range (k + 1),
              ∑ x ∈ X', ∑ y ∈ Y',
                P.coeff k * (Nat.choose k i : ZMod p) *
                  ((x ^ i * wX x) * (y ^ (k - i) * wY y)) := by
              refine sum_congr rfl fun k _ => ?_
              trans (∑ x ∈ X', ∑ i ∈ range (k + 1), ∑ y ∈ Y',
                P.coeff k * (Nat.choose k i : ZMod p) *
                  ((x ^ i * wX x) * (y ^ (k - i) * wY y)))
              · exact sum_congr rfl fun x _ => sum_comm
              · exact sum_comm
        _ = ∑ k ∈ range (d + 1), P.coeff k *
              ∑ i ∈ range (k + 1), (Nat.choose k i : ZMod p) *
                ((∑ x ∈ X', x ^ i * wX x) * (∑ y ∈ Y', y ^ (k - i) * wY y)) := by
              refine sum_congr rfl fun k _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [sum_mul]
              simp only [mul_sum]
              refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hstep1]
    have hinner : ∀ k ∈ range (d + 1), ∀ i ∈ range (k + 1),
        (∑ x ∈ X', x ^ i * wX x) * (∑ y ∈ Y', y ^ (k - i) * wY y) =
          if k = d ∧ i = a then 1 else 0 := by
      intro k hk i hi
      rw [mem_range] at hk hi
      by_cases hka : k = d ∧ i = a
      · rcases hka with ⟨rfl, rfl⟩
        have hba : d - a = b := by omega
        rw [hba, hLX_pow a le_rfl, hLY_pow b le_rfl]
        simp
      · rw [ite_eq_right hka]
        by_cases hia : i < a
        · rw [hLX_pow i hia.le, ite_eq_right hia.ne, zero_mul]
        · have hjb : k - i < b := by omega
          rw [hLY_pow (k - i) hjb.le, ite_eq_right hjb.ne, mul_zero]
    rw [sum_eq_single d]
    · rw [sum_eq_single a]
      · rw [hinner d (mem_range.mpr (Nat.lt_succ_self d)) a (mem_range.mpr (by omega))]
        have hlead : P.coeff d = 1 := by
          change P.coeff (2 ^ l) = 1
          rw [← hPd, ← leadingCoeff, hPm.leadingCoeff]
        simp [hlead]
      · intro i hi hia
        rw [hinner d (mem_range.mpr (Nat.lt_succ_self d)) i hi]
        simp [hia]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · intro k hk hkd
      have hz : ∀ i ∈ range (k + 1),
          (Nat.choose k i : ZMod p) *
            ((∑ x ∈ X', x ^ i * wX x) * (∑ y ∈ Y', y ^ (k - i) * wY y)) = 0 := by
        intro i hi
        rw [hinner k hk i hi]
        simp [hkd]
      rw [sum_eq_zero hz, mul_zero]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) h
  have hch0 : (Nat.choose d a : ZMod p) = 0 := hRHS.symm.trans hLHS
  have hdvd : p ∣ Nat.choose d a := (ZMod.natCast_eq_zero_iff _ _).mp hch0
  have hfac : p ∣ d.factorial := by
    have hmul : Nat.choose d a * (a.factorial * (d - a).factorial) = d.factorial := by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ d)]
    rw [← hmul]
    exact dvd_mul_of_dvd_left hdvd _
  have hle : p ≤ d := (hp.out.dvd_factorial).mp hfac
  omega
