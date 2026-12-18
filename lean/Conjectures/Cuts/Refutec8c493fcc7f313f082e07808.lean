import Mathlib

open Real Finset Filter

private lemma diagonalLower {M : ℕ} (A : Fin M → Fin M → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) :
    (∑ i, (∑ j, A i j)^2) ≤
    (∑ t ∈ Finset.univ.filter (fun t : Fin M × Fin M × Fin M × Fin M =>
        ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M)).card ≤ 3),
      |A t.1 t.2.1 * A t.2.2.1 t.2.2.2 * (if t.1 = t.2.2.1 then 1 else 0)|) := by
  let f : Fin M × Fin M × Fin M → Fin M × Fin M × Fin M × Fin M :=
    fun p => (p.1,p.2.1,p.1,p.2.2)
  let s := univ.filter (fun t : Fin M × Fin M × Fin M × Fin M =>
        ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M)).card ≤ 3)
  have hi : Function.Injective f := by
    rintro ⟨i,j,k⟩ ⟨a,b,c⟩ h
    simp [f] at h ⊢
    tauto
  have hs : univ.image f ⊆ s := by
    intro t ht
    obtain ⟨⟨i,j,k⟩,_,rfl⟩ := mem_image.mp ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change ({i,j,i,k} : Finset (Fin M)).card ≤ 3
    have he : ({i,j,i,k} : Finset (Fin M)) = {i,j,k} := by ext; simp; tauto
    rw [he]
    have h := card_insert_le j ({k} : Finset (Fin M))
    rw [card_singleton] at h
    exact (card_insert_le i _).trans (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
  rw [sum_image hi.injOn, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [sq,sum_mul,Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  simp [f,abs_of_nonneg (ha _ _)]

theorem Conjectures.Cuts.Refutec8c493fcc7f313f082e07808 : ¬ (∃ C : ℝ, 0 < C ∧
  ∀ (M : ℕ) (L CA : ℝ) (A : Fin M → Fin M → ℝ)
    (cov4 : Fin M → Fin M → Fin M → Fin M → ℝ) (K : Fin M → Fin M → ℂ),
    2 ≤ L → 0 ≤ CA →
    let γ : Fin M → ℝ := fun i => 10 + 2 * Real.pi * (i.1 : ℝ) / L
    (∀ i j : Fin M, A i j = A j i ∧ |A i j| ≤ CA * Real.rpow (γ i + γ j) (-(3 / 2 : ℝ))) →
    (∀ i j k l : Fin M, |cov4 i j k l| ≤ 1) →
    (∀ k : Fin M, (∑ i : Fin M, ‖K i k‖ ^ 2) ≤ 1) →
    (∀ i k l : Fin M, i ≠ k → i ≠ l → k ≠ l →
      |cov4 i i k l| ≤ ‖K i k‖ ^ 2 + ‖K i l‖ ^ 2 ∧
      |cov4 k l i i| ≤ ‖K i k‖ ^ 2 + ‖K i l‖ ^ 2) →
    (∑ t ∈ Finset.univ.filter (fun t : Fin M × Fin M × Fin M × Fin M =>
        ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M)).card ≤ 3),
      |A t.1 t.2.1 * A t.2.2.1 t.2.2.2 * cov4 t.1 t.2.1 t.2.2.1 t.2.2.2|)
      ≤ C * CA ^ 2 * L ^ 4) := by

  rintro ⟨C,_,h⟩
  obtain ⟨M,hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (8000*C*2^4))).exists
  let G := fun i : Fin M => 10 + 2*π*(i.val:ℝ)/2
  let A := fun i j => (G i + G j)^(-(3/2:ℝ))
  have gp (i) : 0 < G i := by unfold G; positivity
  have ha (i j) : 0 ≤ A i j := Real.rpow_nonneg (add_pos (gp i) (gp j)).le _
  have he := h M 2 1 A (fun i _ k _ => if i = k then 1 else 0) (fun _ _ => 0)
    le_rfl zero_le_one (by
      intro i j
      constructor
      · unfold A
        rw [add_comm]
      · rw [abs_of_nonneg (ha _ _),one_mul]
        exact le_rfl)
    (fun _ _ _ _ => by split <;> norm_num) (by simp)
    (fun i k l hik _ _ => by simp [hik,hik.symm])
  have hd := (diagonalLower A ha).trans he
  have hl (i : Fin M) : 1/((i.val:ℝ)+1) ≤ 8000 * (∑ j, A i j)^2 := by
    let x := (i.val:ℝ)+1
    have xp : 0 < x := by unfold x; positivity
    have hh : x*(20*x)^(-(3/2:ℝ)) ≤ ∑ j, A i j := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (Iic i))
        (fun j _ _ => ha i j))
      have hx : x = ((Iic i).card : ℝ) := by simp [Fin.card_Iic,x]
      rw [hx,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun j hj => ?_
      unfold A
      apply rpow_le_rpow_of_nonpos (add_pos (gp _) (gp _)) _ (by norm_num)
      rw [← hx]
      have hj' : (j.val:ℝ) ≤ i.val := by exact_mod_cast (show j.val ≤ i.val from (show j ≤ i from mem_Iic.mp hj))
      unfold G x
      nlinarith [pi_le_four,Nat.cast_nonneg (α := ℝ) j.val]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
      (by norm_num : (0:ℝ) ≤ 8000))
    change 1/x ≤ 8000*(x*(20*x)^(-(3/2:ℝ)))^2
    rw [mul_pow, ← rpow_mul_natCast (by positivity), show -(3/2:ℝ)*((2:ℕ):ℝ) = -((3:ℕ):ℝ)
      by norm_num, rpow_neg (by positivity), rpow_natCast]
    exact le_of_eq (by field_simp; ring)
  have hc := sum_le_sum (s := univ) (fun i _ => hl i)
  rw [Fin.sum_univ_eq_sum_range (fun j => 1/((j:ℝ)+1)),← mul_sum] at hc
  linarith