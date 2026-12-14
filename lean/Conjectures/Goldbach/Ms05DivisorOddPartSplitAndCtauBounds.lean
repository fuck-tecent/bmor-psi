import Mathlib

theorem Conjectures.Goldbach.Ms05DivisorOddPartSplitAndCtauBounds : (letI := Classical.propDecidable;
let b_exp : ℕ → ℕ := fun h => (h + 1).factorization 2
let o_part : ℕ → ℕ := fun h => (h + 1) / (2 ^ ((h + 1).factorization 2))
(∀ h : ℕ, Odd (o_part h) ∧ (2 ^ (b_exp h)) * o_part h = h + 1) ∧
(∀ (r : ℕ) (v w : Fin r → ℕ),
  ((Finset.univ : Finset (Fin r)).prod (fun i => v i + 1) =
   (Finset.univ : Finset (Fin r)).prod (fun i => w i + 1)) ↔
  ((Finset.univ : Finset (Fin r)).sum (fun i => b_exp (v i)) =
   (Finset.univ : Finset (Fin r)).sum (fun i => b_exp (w i)) ∧
   (Finset.univ : Finset (Fin r)).prod (fun i => o_part (v i)) =
   (Finset.univ : Finset (Fin r)).prod (fun i => o_part (w i)))) ∧
(∀ (M H : ℕ) (P : Fin M → ℕ) (hM : 0 < M),
  2 ≤ H → P ⟨0, hM⟩ = 2 →
  (∀ i : Fin M, 1 ≤ i.val → 5 ≤ P i) →
  let q_loc : ℕ → (Fin (H + 1) × Fin (H + 1)) → ℝ := fun Pv jk =>
    if jk.1.val = 0 ∧ jk.2.val = 0 then 1 - 2 / (Pv : ℝ)
    else if jk.2.val = 0 ∧ jk.1.val < H then
      (1 - 1 / (Pv : ℝ)) * ((Pv : ℝ) ^ (- (jk.1.val : ℤ)))
    else if jk.1.val = 0 ∧ jk.2.val < H then
      (1 - 1 / (Pv : ℝ)) * ((Pv : ℝ) ^ (- (jk.2.val : ℤ)))
    else if (jk.1.val = H ∧ jk.2.val = 0) ∨ (jk.1.val = 0 ∧ jk.2.val = H) then
      (Pv : ℝ) ^ (- (H : ℤ))
    else 0
  let c_M : ℝ :=
    ((Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))).filter (fun v =>
      (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).1.val) =
      (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).2.val))).sum
      (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i)))
  (Finset.univ : Finset (Fin M)).prod (fun i => 1 - 2 / ((P i : ℝ) ^ 2)) ≤ c_M ∧
  c_M ≤ 1 - (1 / 8 : ℝ) *
    (((Finset.univ : Finset (Fin M)).filter (fun i => 1 ≤ i.val)).prod
      (fun i => 1 - 2 / ((P i : ℝ) ^ 2))))) := by
  intro b_exp o_part
  have h1 : ∀ h : ℕ, Odd (o_part h) ∧ (2 ^ (b_exp h)) * o_part h = h + 1 := by
    intro h
    refine ⟨?_, Nat.ordProj_mul_ordCompl_eq_self (h+1) 2⟩
    exact Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero h))
  refine ⟨h1, ?_, ?_⟩
  · intro r v w
    have hdec : ∀ x : Fin r → ℕ, (Finset.univ : Finset (Fin r)).prod (fun i => x i + 1) =
        2 ^ ((Finset.univ : Finset (Fin r)).sum (fun i => b_exp (x i))) *
          (Finset.univ : Finset (Fin r)).prod (fun i => o_part (x i)) := by
      intro x
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (h1 (x i)).2.symm
    have hodd : ∀ x : Fin r → ℕ, Odd ((Finset.univ : Finset (Fin r)).prod (fun i => o_part (x i))) :=
      fun x => Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
        (fun i _ => (h1 (x i)).1)
    have key : ∀ a b x y : ℕ, Odd x → Odd y → 2 ^ a * x = 2 ^ b * y → a ≤ b → a = b ∧ x = y := by
      intro a b x y hx hy h hle
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [pow_add, mul_assoc] at h
      have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
      cases c with
      | zero => simp at h2; exact ⟨rfl, h2⟩
      | succ c =>
        exfalso
        rw [h2] at hx
        have := (Nat.odd_mul.1 hx).1
        rw [pow_succ] at this
        have h4 := (Nat.odd_mul.1 this).2
        exact absurd h4 (by decide)
    rw [hdec v, hdec w]
    constructor
    · intro h
      rcases le_total ((Finset.univ : Finset (Fin r)).sum (fun i => b_exp (v i)))
        ((Finset.univ : Finset (Fin r)).sum (fun i => b_exp (w i))) with hl | hl
      · exact key _ _ _ _ (hodd v) (hodd w) h hl
      · obtain ⟨e1, e2⟩ := key _ _ _ _ (hodd w) (hodd v) h.symm hl
        exact ⟨e1.symm, e2.symm⟩
    · rintro ⟨e1, e2⟩
      rw [e1, e2]
  · intro M H P hM hH hP0 hP q_loc c_M
    have hTot : ∀ Pv : ℕ, 2 ≤ Pv → (Finset.univ : Finset (Fin (H + 1) × Fin (H + 1))).sum (q_loc Pv) = 1 := by
      intro Pv hPv
      have hx : (2:ℝ) ≤ Pv := by exact_mod_cast hPv
      have hx0 : (Pv:ℝ) ≠ 0 := by positivity
      let u : Fin (H + 1) → ℝ := fun j => if j.val < H then (1 - 1 / (Pv:ℝ)) * (Pv:ℝ) ^ (-(j.val:ℤ))
        else (Pv:ℝ) ^ (-(H:ℤ))
      have hpt : ∀ j k : Fin (H + 1), q_loc Pv (j, k) = (if k = 0 then u j else 0) + (if j = 0 then u k else 0)
          - (if j = 0 ∧ k = 0 then 1 else 0) := by
        intro j k
        have hj := j.isLt
        have hk := k.isLt
        have ej : j = 0 ↔ j.val = 0 := by rw [Fin.ext_iff, Fin.val_zero]
        have ek : k = 0 ↔ k.val = 0 := by rw [Fin.ext_iff, Fin.val_zero]
        simp only [q_loc, u, ej, ek]
        by_cases h1 : j.val = 0 <;> by_cases h2 : k.val = 0
        · simp only [h1, h2, true_and, and_self, if_true, Nat.cast_zero, neg_zero, zpow_zero,
            show (0:ℕ) < H by omega]
          ring
        · simp only [h1, h2, true_and, false_and, and_false, if_false, if_true, zero_add, sub_zero,
            false_or]
          by_cases h3 : k.val < H
          · simp [h3]
          · have : k.val = H := by omega
            simp [h3, this]
        · simp only [h1, h2, true_and, false_and, and_false, if_false, if_true, add_zero, sub_zero,
            or_false]
          by_cases h3 : j.val < H
          · simp [h3]
          · have : j.val = H := by omega
            simp [h3, this]
        · simp [h1, h2]
      have hu1 : (Finset.univ : Finset (Fin (H + 1))).sum u = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [u, Fin.val_castSucc, Fin.val_last, Fin.is_lt, if_true, lt_irrefl, if_false]
        have hp : ∀ i : ℕ, (Pv:ℝ) ^ (-(i:ℤ)) = (1 / (Pv:ℝ)) ^ i := by
          intro i; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        simp only [hp]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (1 / (Pv:ℝ)) ^ i) H]
        have hg := geom_sum_mul (1 / (Pv:ℝ)) H
        linear_combination (-1) * hg
      calc (Finset.univ : Finset (Fin (H + 1) × Fin (H + 1))).sum (q_loc Pv)
          = (Finset.univ : Finset (Fin (H + 1) × Fin (H + 1))).sum (fun jk =>
              (if jk.2 = 0 then u jk.1 else 0) + (if jk.1 = 0 then u jk.2 else 0)
                - (if jk.1 = 0 ∧ jk.2 = 0 then (1:ℝ) else 0)) :=
            Finset.sum_congr rfl (fun jk _ => hpt jk.1 jk.2)
        _ = 2 * (Finset.univ : Finset (Fin (H + 1))).sum u - 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have s1 : (Finset.univ : Finset (Fin (H + 1) × Fin (H + 1))).sum
                (fun jk => if jk.2 = 0 then u jk.1 else 0) = (Finset.univ : Finset (Fin (H + 1))).sum u := by
              rw [Fintype.sum_prod_type]; simp
            have s2 : (Finset.univ : Finset (Fin (H + 1) × Fin (H + 1))).sum
                (fun jk => if jk.1 = 0 then u jk.2 else 0) = (Finset.univ : Finset (Fin (H + 1))).sum u := by
              rw [Fintype.sum_prod_type]; simp
            have h3 : ∀ jk : Fin (H + 1) × Fin (H + 1), (jk.1 = 0 ∧ jk.2 = 0) ↔ jk = (0, 0) :=
              fun jk => by rw [Prod.ext_iff]
            have s3 : (Finset.univ : Finset (Fin (H + 1) × Fin (H + 1))).sum
                (fun jk => if jk.1 = 0 ∧ jk.2 = 0 then (1:ℝ) else 0) = 1 := by
              simp_rw [h3]; simp
            rw [s1, s2, s3]; ring
        _ = 1 := by rw [hu1]; ring
    have hPge : ∀ i, 2 ≤ P i := fun i => by
      by_cases h : i.val = 0
      · have : i = ⟨0, hM⟩ := Fin.ext h
        rw [this, hP0]
      · exact le_trans (by norm_num) (hP i (by omega))
    have hq0 : ∀ Pv : ℕ, 2 ≤ Pv → ∀ jk, 0 ≤ q_loc Pv jk := by
      intro Pv hPv jk
      have hx : (2:ℝ) ≤ Pv := by exact_mod_cast hPv
      have h1 : 0 ≤ 1 - 2 / (Pv:ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hx
      have h2 : 0 ≤ 1 - 1 / (Pv:ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have h3 : ∀ z : ℤ, 0 ≤ (Pv:ℝ) ^ z := fun z => zpow_nonneg (by linarith) z
      simp only [q_loc]
      split_ifs
      · exact h1
      · exact mul_nonneg h2 (h3 _)
      · exact mul_nonneg h2 (h3 _)
      · exact h3 _
      · exact le_refl _
    let e00 : Fin (H+1) × Fin (H+1) := (0, 0)
    let e10 : Fin (H+1) × Fin (H+1) := (⟨1, by omega⟩, 0)
    let e01 : Fin (H+1) × Fin (H+1) := (0, ⟨1, by omega⟩)
    let e20 : Fin (H+1) × Fin (H+1) := (⟨2, by omega⟩, 0)
    let A : Finset (Fin (H+1) × Fin (H+1)) := {e00, e10, e01}
    have ho0 : o_part 0 = 1 := by simp [o_part]
    have ho1 : o_part 1 = 1 := by simp [o_part, Nat.Prime.factorization_self Nat.prime_two]
    have ho2 : o_part 2 = 3 := by
      simp [o_part, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]
    have hA_o : ∀ jk ∈ A, o_part jk.1.val = 1 ∧ o_part jk.2.val = 1 := by
      intro jk hjk
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hjk
      rcases hjk with rfl | rfl | rfl <;> simp [e00, e10, e01, ho0, ho1]
    have hA_sum : ∀ Pv : ℕ, 2 ≤ Pv → A.sum (q_loc Pv) = 1 - 2 / ((Pv:ℝ)^2) := by
      intro Pv hPv
      have hx : (2:ℝ) ≤ Pv := by exact_mod_cast hPv
      have hx0 : (Pv:ℝ) ≠ 0 := by positivity
      have n1 : e00 ∉ ({e10, e01} : Finset _) := by simp [e00, e10, e01, Prod.ext_iff, Fin.ext_iff]
      have n2 : e10 ∉ ({e01} : Finset _) := by simp [e10, e01, Prod.ext_iff, Fin.ext_iff]
      rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
      have : (1:ℕ) < H := by omega
      simp [q_loc, e00, e10, e01, this]
      field_simp
      ring
    have hc : c_M = ((Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))).filter (fun v =>
        (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).1.val) =
        (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).2.val))).sum
        (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i))) := by
      simp only [c_M]
      convert rfl
    have hfnn : ∀ v : Fin M → Fin (H + 1) × Fin (H + 1),
        0 ≤ (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i)) :=
      fun v => Finset.prod_nonneg fun i _ => hq0 _ (hPge i) _
    rw [hc]
    constructor
    · have hsub : Fintype.piFinset (fun _ : Fin M => A) ⊆
          (Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))).filter (fun v =>
          (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).1.val) =
          (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).2.val)) := by
        intro v hv
        rw [Fintype.mem_piFinset] at hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.prod_eq_one (fun i _ => (hA_o _ (hv i)).1),
          Finset.prod_eq_one (fun i _ => (hA_o _ (hv i)).2)]
      calc (Finset.univ : Finset (Fin M)).prod (fun i => 1 - 2 / ((P i : ℝ) ^ 2))
          = (Finset.univ : Finset (Fin M)).prod (fun i => A.sum (q_loc (P i))) :=
            Finset.prod_congr rfl (fun i _ => (hA_sum _ (hPge i)).symm)
        _ = (Fintype.piFinset (fun _ : Fin M => A)).sum
            (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i))) :=
            Finset.prod_univ_sum _ _
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hfnn v)
    · set i0 : Fin M := ⟨0, hM⟩ with hi0
      let B : Fin M → Finset (Fin (H+1) × Fin (H+1)) := fun i => if i = i0 then {e20} else A
      have htot : (Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))).sum
          (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i))) = 1 := by
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
        exact Finset.prod_eq_one fun i _ => hTot _ (hPge i)
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))) (fun v =>
          (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).1.val) =
          (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).2.val))
        (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i)))
      rw [htot] at hsplit
      have hsubB : Fintype.piFinset B ⊆
          (Finset.univ : Finset (Fin M → Fin (H + 1) × Fin (H + 1))).filter (fun v =>
          ¬ (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).1.val) =
          (Finset.univ : Finset (Fin M)).prod (fun i => o_part (v i).2.val)) := by
        intro v hv
        rw [Fintype.mem_piFinset] at hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : ∀ i, o_part (v i).1.val = if i = i0 then 3 else 1 := by
          intro i
          by_cases hi : i = i0
          · have := hv i
            simp only [B, if_pos hi] at this
            rw [Finset.mem_singleton.1 this, if_pos hi]
            simp [e20, ho2]
          · have := hv i
            simp only [B, if_neg hi] at this
            rw [if_neg hi]
            exact (hA_o _ this).1
        have h2 : ∀ i, o_part (v i).2.val = 1 := by
          intro i
          by_cases hi : i = i0
          · have := hv i
            simp only [B, if_pos hi] at this
            rw [Finset.mem_singleton.1 this]
            simp [e20, ho0]
          · have := hv i
            simp only [B, if_neg hi] at this
            exact (hA_o _ this).2
        rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_congr rfl (fun i _ => h2 i)]
        simp
      have hfe : (Finset.univ : Finset (Fin M)).filter (fun i => 1 ≤ i.val) =
          (Finset.univ : Finset (Fin M)).erase i0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, hi0,
          ne_eq, Fin.ext_iff]
        omega
      have hB : (Fintype.piFinset B).sum
          (fun v => (Finset.univ : Finset (Fin M)).prod (fun i => q_loc (P i) (v i))) =
          q_loc 2 e20 * ((Finset.univ : Finset (Fin M)).filter (fun i => 1 ≤ i.val)).prod
            (fun i => 1 - 2 / ((P i : ℝ) ^ 2)) := by
        rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), hfe]
        congr 1
        · simp only [B, if_pos rfl, Finset.sum_singleton]
          rw [hP0]
        · apply Finset.prod_congr rfl
          intro i hi
          have : i ≠ i0 := Finset.ne_of_mem_erase hi
          simp only [B, if_neg this]
          exact hA_sum _ (hPge i)
      have hqe : (1 / 8 : ℝ) ≤ q_loc 2 e20 := by
        by_cases h : 2 < H
        · simp [q_loc, e20, h]
          norm_num
        · have hH2 : H = 2 := by omega
          have h3 : ¬ (2 < H) := h
          simp [q_loc, e20, h3, hH2]
          norm_num
      have hPi : 0 ≤ ((Finset.univ : Finset (Fin M)).filter (fun i => 1 ≤ i.val)).prod
            (fun i => 1 - 2 / ((P i : ℝ) ^ 2)) := by
        apply Finset.prod_nonneg
        intro i _
        have hx : (2:ℝ) ≤ P i := by exact_mod_cast hPge i
        rw [sub_nonneg, div_le_one (by positivity)]
        nlinarith
      have hviol := Finset.sum_le_sum_of_subset_of_nonneg hsubB (fun v _ _ => hfnn v)
      rw [hB] at hviol
      have hm := mul_le_mul_of_nonneg_right hqe hPi
      have e : ∀ X Y Z : ℝ, X + Y = 1 → Z ≤ Y → X ≤ 1 - Z := fun X Y Z h1 h2 => by linarith
      convert e _ _ _ hsplit (hm.trans hviol) using 1
      congr!
