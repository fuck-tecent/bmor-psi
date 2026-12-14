import Mathlib

theorem Conjectures.Goldbach.Ms05HighRankMinorCauchySchwarzElimination : (letI := Classical.propDecidable;
∀ (r0 Mc My dM : ℕ)
  (B1 : Matrix (Fin r0) (Fin r0) ℂ)
  (mu_c : Fin r0 → Fin Mc → ℝ) (mu_y : Fin r0 → Fin My → ℝ)
  (val_y : Fin My → ℂ) (f_off : (Fin r0 → Fin Mc) → Fin r0 → ℂ)
  (dvd_rel : Fin Mc → ℂ → Prop) (alpha : ℝ),
  1 ≤ r0 → 0 < alpha → B1.det ≠ 0 → Function.Injective val_y →
  (∀ i : Fin r0, (∀ a : Fin Mc, 0 ≤ mu_c i a ∧ mu_c i a ≤ alpha) ∧
    (Finset.univ : Finset (Fin Mc)).sum (mu_c i) = 1) →
  (∀ i : Fin r0, (∀ b : Fin My, 0 ≤ mu_y i b ∧ mu_y i b ≤ alpha) ∧
    (Finset.univ : Finset (Fin My)).sum (mu_y i) = 1) →
  (∀ a : Fin Mc, dvd_rel a 0) →
  (∀ (a : Fin Mc) (u v : ℂ), dvd_rel a u → dvd_rel a v → dvd_rel a (u - v)) →
  (∀ (y y' : Fin r0 → Fin My) (i : Fin r0),
    let diff_i : ℂ := (B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i
    diff_i ≠ 0 →
    (((Finset.univ : Finset (Fin Mc)).filter (fun a => dvd_rel a diff_i)).card ≤ dM)) →
  let p0 : ℝ :=
    (Finset.univ : Finset (Fin r0 → Fin Mc)).sum (fun c =>
      ((Finset.univ : Finset (Fin r0)).prod (fun i => mu_c i (c i))) *
        ((Finset.univ : Finset (Fin r0 → Fin My)).sum (fun y =>
          if ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j))) i + f_off c i) then
            (Finset.univ : Finset (Fin r0)).prod (fun i => mu_y i (y i))
          else 0)))
  p0 ^ 2 ≤ (alpha * (1 + (dM : ℝ))) ^ r0) := by
  have ms05_cs {ι : Type} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
      (h1 : ∑ i ∈ s, w i = 1) : (∑ i ∈ s, w i * f i) ^ 2 ≤ ∑ i ∈ s, w i * f i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * f i)
    have e1 : ∀ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * f i) = w i * f i := by
      intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    have e2 : ∀ i ∈ s, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
    have e3 : ∀ i ∈ s, (Real.sqrt (w i) * f i) ^ 2 = w i * f i ^ 2 := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, h1, one_mul] at h
    exact h

  have ms05_psum (r M : ℕ) (mu : Fin r → Fin M → ℝ) (h : ∀ i, ∑ b, mu i b = 1) :
      ∑ y : Fin r → Fin M, ∏ i, mu i (y i) = 1 := by
    rw [← Fintype.prod_sum]
    simp [h]

  have ms05_cfactor (r M : ℕ) (mu : Fin r → Fin M → ℝ) (P : Fin r → Fin M → Prop)
      [∀ i a, Decidable (P i a)] :
      ∑ c : Fin r → Fin M, (∏ i, mu i (c i)) * (if ∀ i, P i (c i) then 1 else 0) =
        ∏ i, ∑ a, mu i a * (if P i a then 1 else 0) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    by_cases h : ∀ i, P i (c i) <;> simp [h]

  have ms05_count (r M : ℕ) (mu : Fin r → Fin M → ℝ) (a : ℝ) (ha : 0 ≤ a)
      (hmu : ∀ i b, 0 ≤ mu i b ∧ mu i b ≤ a) (hsum : ∀ i, ∑ b, mu i b = 1)
      (J : Finset (Fin r)) (y' : Fin r → Fin M) (E : (Fin r → Fin M) → Prop) [DecidablePred E]
      (hE : ∀ y1 y2, E y1 → E y2 → (∀ j ∉ J, y1 j = y2 j) → y1 = y2) :
      ∑ y : Fin r → Fin M, (∏ i, mu i (y i)) * (if E y then 1 else 0) ≤ a ^ J.card := by
    let φ : (Fin r → Fin M) → (Fin r → Fin M) := fun y j => if j ∈ J then y' j else y j
    let w : (Fin r → Fin M) → ℝ := fun z =>
      ∏ j, (if j ∈ J then (if z j = y' j then a else 0) else mu j (z j))
    have hw0 : ∀ z, 0 ≤ w z := by
      intro z
      refine Finset.prod_nonneg fun j _ => ?_
      split_ifs
      · exact ha
      · exact le_refl _
      · exact (hmu j (z j)).1
    have hwsum : ∑ z, w z = a ^ J.card := by
      simp only [w]
      refine Eq.trans (Fintype.prod_sum (κ := fun _ => Fin M)
        (fun j b => if j ∈ J then (if b = y' j then a else 0) else mu j b)).symm ?_
      have : ∀ j, ∑ b, (if j ∈ J then (if b = y' j then a else 0) else mu j b) =
          if j ∈ J then a else 1 := by
        intro j
        by_cases hj : j ∈ J
        · simp [hj]
        · simp [hj, hsum]
      rw [Finset.prod_congr rfl (fun j _ => this j), Fintype.prod_ite_mem, Finset.prod_const]
    have hle : ∀ y, (∏ i, mu i (y i)) ≤ w (φ y) := by
      intro y
      refine Finset.prod_le_prod₀ (fun i _ => (hmu i (y i)).1) fun j _ => ?_
      by_cases hj : j ∈ J
      · simp only [φ, hj, ite_true]; exact (hmu j (y j)).2
      · simp only [φ, hj, ite_false]; exact le_refl _
    have hinj : Set.InjOn φ ↑(Finset.univ.filter E) := by
      intro y1 hy1 y2 hy2 he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy1 hy2
      refine hE y1 y2 hy1 hy2 fun j hj => ?_
      have := congrFun he j
      simpa only [φ, hj, ite_false] using this
    calc ∑ y : Fin r → Fin M, (∏ i, mu i (y i)) * (if E y then 1 else 0)
        = ∑ y ∈ Finset.univ.filter E, ∏ i, mu i (y i) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      _ ≤ ∑ y ∈ Finset.univ.filter E, w (φ y) := Finset.sum_le_sum fun y _ => hle y
      _ = ∑ z ∈ (Finset.univ.filter E).image φ, w z := (Finset.sum_image hinj).symm
      _ ≤ ∑ z, w z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun z _ _ => hw0 z
      _ = a ^ J.card := hwsum

  have ms05_la (r : ℕ) (B : Matrix (Fin r) (Fin r) ℂ) (hB : B.det ≠ 0) (T : Finset (Fin r)) :
      ∃ J : Finset (Fin r), T.card ≤ J.card ∧
        ∀ x : Fin r → ℂ, (∀ i ∈ T, (B.mulVec x) i = 0) → (∀ j ∉ J, x j = 0) → x = 0 := by
    classical
    let u : Fin r → (T → ℂ) := fun j => fun i => B i j
    obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℂ) (v := u)
      (s := (∅ : Set (Fin r))) (t := Set.univ) (linearIndepOn_empty ℂ u) (Set.empty_subset _)
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    refine ⟨b.toFinset, ?_, ?_⟩
    · have htop : Submodule.span ℂ (u '' b) = ⊤ := by
        rw [eq_top_iff]
        rintro w -
        have hrange : w ∈ Submodule.span ℂ (Set.range u) := by
          rw [Submodule.mem_span_range_iff_exists_fun]
          let w' : Fin r → ℂ := fun i => if h : i ∈ T then w ⟨i, h⟩ else 0
          refine ⟨B⁻¹.mulVec w', ?_⟩
          have hx : B.mulVec (B⁻¹.mulVec w') = w' := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBu, Matrix.one_mulVec]
          funext i
          have := congrFun hx i
          simp only [Matrix.mulVec, dotProduct] at this
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u]
          rw [show w i = w' i by simp [w']]
          rw [← this]
          refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.mulVec, dotProduct]; ring
        have hsub : Set.range u ⊆ ↑(Submodule.span ℂ (u '' b)) := by
          rw [← Set.image_univ]; exact hspan
        exact Submodule.span_le.mpr hsub hrange
      have h1 : Set.finrank ℂ (u '' b) = T.card := by
        rw [Set.finrank, htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
      have h2 : Set.finrank ℂ (((b.toFinset.image u : Finset (T → ℂ))) : Set (T → ℂ)) ≤
          (b.toFinset.image u).card := finrank_span_finset_le_card _
      rw [Finset.coe_image, Set.coe_toFinset, h1] at h2
      exact h2.trans Finset.card_image_le
    · intro x hx hJ
      have hli' : LinearIndependent ℂ (fun j : b => u j) := hli
      rw [Fintype.linearIndependent_iff] at hli'
      have key : ∑ j : b, x j • u j = 0 := by
        funext i
        have h := hx i i.2
        simp only [Matrix.mulVec, dotProduct] at h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u, Pi.zero_apply]
        rw [← h]
        rw [← Finset.sum_subtype (b.toFinset) (p := fun j => j ∈ b) (fun j => by simp)
          (fun j => x j * B i j)]
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · exact Finset.sum_congr rfl fun j _ => by ring
        · intro j _ hj
          rw [hJ j hj, zero_mul]
      funext j
      by_cases hj : j ∈ b.toFinset
      · exact hli' (fun j => x j) key ⟨j, by simpa using hj⟩
      · exact hJ j hj

  have ms05_kl (r M : ℕ) (B : Matrix (Fin r) (Fin r) ℂ) (hB : B.det ≠ 0) (mu : Fin r → Fin M → ℝ)
      (val : Fin M → ℂ) (hinj : Function.Injective val) (alpha : ℝ) (ha : 0 < alpha)
      (hmu : ∀ i b, 0 ≤ mu i b ∧ mu i b ≤ alpha) (hsum : ∀ i, ∑ b, mu i b = 1)
      (T : Finset (Fin r)) (y' : Fin r → Fin M) :
      ∑ y : Fin r → Fin M, (∏ i, mu i (y i)) *
        (if ∀ i ∈ T, (B.mulVec (fun j => val (y j) - val (y' j))) i = 0 then 1 else 0)
        ≤ alpha ^ T.card := by
    by_cases h1 : 1 ≤ alpha
    · calc _ ≤ ∑ y : Fin r → Fin M, ∏ i, mu i (y i) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have : 0 ≤ ∏ i, mu i (y i) := Finset.prod_nonneg fun i _ => (hmu i (y i)).1
            split_ifs <;> simp [this]
        _ = 1 := ms05_psum r M mu hsum
        _ ≤ alpha ^ T.card := one_le_pow₀ h1
    · push Not at h1
      obtain ⟨J, hJT, hJ⟩ := ms05_la r B hB T
      refine (ms05_count r M mu alpha ha.le hmu hsum J y' _ ?_).trans
        (pow_le_pow_of_le_one ha.le h1.le hJT)
      intro y1 y2 hy1 hy2 hoff
      have hx : (fun j => val (y1 j) - val (y2 j)) = 0 := by
        apply hJ
        · intro i hi
          have e : (fun j => val (y1 j) - val (y2 j)) =
              (fun j => val (y1 j) - val (y' j)) - (fun j => val (y2 j) - val (y' j)) := by
            funext j; simp
          rw [e, Matrix.mulVec_sub, Pi.sub_apply, hy1 i hi, hy2 i hi, sub_zero]
        · intro j hj; simp [hoff j hj]
      funext j; exact hinj (sub_eq_zero.mp (congrFun hx j))

  have ms05_step3 (r M : ℕ) (mu : Fin r → Fin M → ℝ) (alpha ad : ℝ) (had : 0 ≤ ad)
      (hmu : ∀ i b, 0 ≤ mu i b) (hsum : ∀ i, ∑ b, mu i b = 1)
      (D : (Fin r → Fin M) → (Fin r → Fin M) → Fin r → ℂ)
      (hKL : ∀ (T : Finset (Fin r)) (y' : Fin r → Fin M), ∑ y : Fin r → Fin M, (∏ i, mu i (y i)) *
        (if ∀ i ∈ T, D y y' i = 0 then 1 else 0) ≤ alpha ^ T.card) :
      ∑ y : Fin r → Fin M, ∑ y' : Fin r → Fin M, (∏ i, mu i (y i)) * (∏ i, mu i (y' i)) *
        ∏ i, (if D y y' i = 0 then 1 else ad) ≤ (alpha + ad) ^ r := by
    have hP0 : ∀ y : Fin r → Fin M, 0 ≤ ∏ i, mu i (y i) := fun y =>
      Finset.prod_nonneg fun i _ => hmu i (y i)
    have hG : ∀ y y', ∏ i, (if D y y' i = 0 then (1:ℝ) else ad) ≤
        ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
          (if ∀ i ∈ T, D y y' i = 0 then 1 else 0) * ad ^ (r - T.card) := by
      intro y y'
      calc _ ≤ ∏ i, ((if D y y' i = 0 then (1:ℝ) else 0) + ad) :=
            Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> simp [had])
              (fun i _ => by split_ifs <;> simp [had])
        _ = ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
              (∏ i ∈ T, if D y y' i = 0 then (1:ℝ) else 0) * ∏ i ∈ Finset.univ \ T, ad :=
            Finset.prod_add _ _ _
        _ = _ := Finset.sum_congr rfl fun T _ => by
            rw [Finset.prod_boole, Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin]
            by_cases h : ∀ i ∈ T, D y y' i = 0 <;> simp [h]
    calc _ ≤ ∑ y : Fin r → Fin M, ∑ y' : Fin r → Fin M, (∏ i, mu i (y i)) * (∏ i, mu i (y' i)) *
          ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
            (if ∀ i ∈ T, D y y' i = 0 then 1 else 0) * ad ^ (r - T.card) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_left (hG y y') (mul_nonneg (hP0 y) (hP0 y'))
      _ = ∑ y' : Fin r → Fin M, ∑ y : Fin r → Fin M, ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ i, mu i (y i)) * (∏ i, mu i (y' i)) *
            ((if ∀ i ∈ T, D y y' i = 0 then 1 else 0) * ad ^ (r - T.card)) := by
          rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ y' : Fin r → Fin M,
            ∑ y : Fin r → Fin M, (∏ i, mu i (y i)) * (∏ i, mu i (y' i)) *
            ((if ∀ i ∈ T, D y y' i = 0 then 1 else 0) * ad ^ (r - T.card)) := by
          exact (Finset.sum_congr rfl fun y' _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ad ^ (r - T.card) * ∑ y' : Fin r → Fin M,
            (∏ i, mu i (y' i)) * ∑ y : Fin r → Fin M, (∏ i, mu i (y i)) *
              (if ∀ i ∈ T, D y y' i = 0 then 1 else 0) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, ad ^ (r - T.card) *
            ∑ y' : Fin r → Fin M, (∏ i, mu i (y' i)) * alpha ^ T.card :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hKL T y') (hP0 y'))
            (pow_nonneg had _)
      _ = ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, alpha ^ T.card * ad ^ (r - T.card) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_mul, ms05_psum r M mu hsum]; ring
      _ = (alpha + ad) ^ r := by
          have := Finset.sum_pow_mul_eq_add_pow alpha ad (Finset.univ : Finset (Fin r))
          simpa using this

  have ms05_factor (M : ℕ) (mu : Fin M → ℝ) (alpha : ℝ) (dM : ℕ) (ha : 0 < alpha)
      (hmu : ∀ a, 0 ≤ mu a ∧ mu a ≤ alpha) (hsum : ∑ a, mu a = 1)
      (Q : Fin M → ℂ → Prop) [∀ a z, Decidable (Q a z)] (z : ℂ)
      (hc : z ≠ 0 → ((Finset.univ : Finset (Fin M)).filter (fun a => Q a z)).card ≤ dM) :
      ∑ a, mu a * (if Q a z then 1 else 0) ≤ if z = 0 then 1 else alpha * dM := by
    split_ifs with hz
    · refine (Finset.sum_le_sum fun a _ => ?_).trans hsum.le
      split_ifs <;> simp [(hmu a).1]
    · have e : ∑ a, mu a * (if Q a z then 1 else 0) =
          ∑ a ∈ (Finset.univ : Finset (Fin M)).filter (fun a => Q a z), mu a := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [e]
      refine (Finset.sum_le_card_nsmul _ _ alpha fun a _ => (hmu a).2).trans ?_
      rw [nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc hz) ha.le

  have ms05_clean (r0 Mc My dM : ℕ)
    (B1 : Matrix (Fin r0) (Fin r0) ℂ)
    (mu_c : Fin r0 → Fin Mc → ℝ) (mu_y : Fin r0 → Fin My → ℝ)
    (val_y : Fin My → ℂ) (f_off : (Fin r0 → Fin Mc) → Fin r0 → ℂ)
    (dvd_rel : Fin Mc → ℂ → Prop) [hdec : ∀ a z, Decidable (dvd_rel a z)] (alpha : ℝ)
    (ha : 0 < alpha) (hdet : B1.det ≠ 0) (hinj : Function.Injective val_y)
    (hmc : ∀ i : Fin r0, (∀ a : Fin Mc, 0 ≤ mu_c i a ∧ mu_c i a ≤ alpha) ∧
      (Finset.univ : Finset (Fin Mc)).sum (mu_c i) = 1)
    (hmy : ∀ i : Fin r0, (∀ b : Fin My, 0 ≤ mu_y i b ∧ mu_y i b ≤ alpha) ∧
      (Finset.univ : Finset (Fin My)).sum (mu_y i) = 1)
    (hsub : ∀ (a : Fin Mc) (u v : ℂ), dvd_rel a u → dvd_rel a v → dvd_rel a (u - v))
    (hcard : ∀ (y y' : Fin r0 → Fin My) (i : Fin r0),
      (B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i ≠ 0 →
      (((Finset.univ : Finset (Fin Mc)).filter
        (fun a => dvd_rel a ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i))).card ≤ dM)) :
    ((Finset.univ : Finset (Fin r0 → Fin Mc)).sum (fun c =>
        ((Finset.univ : Finset (Fin r0)).prod (fun i => mu_c i (c i))) *
          ((Finset.univ : Finset (Fin r0 → Fin My)).sum (fun y =>
            if ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j))) i + f_off c i) then
              (Finset.univ : Finset (Fin r0)).prod (fun i => mu_y i (y i))
            else 0)))) ^ 2 ≤ (alpha * (1 + (dM : ℝ))) ^ r0 := by
    have hPc0 : ∀ c : Fin r0 → Fin Mc, 0 ≤ ∏ i, mu_c i (c i) := fun c =>
      Finset.prod_nonneg fun i _ => ((hmc i).1 (c i)).1
    have hPy0 : ∀ y : Fin r0 → Fin My, 0 ≤ ∏ i, mu_y i (y i) := fun y =>
      Finset.prod_nonneg fun i _ => ((hmy i).1 (y i)).1
    have hPc1 := ms05_psum r0 Mc mu_c (fun i => (hmc i).2)
    refine (ms05_cs Finset.univ (fun c => ∏ i, mu_c i (c i)) (fun c => ∑ y : Fin r0 → Fin My,
        if ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j))) i + f_off c i) then
              ∏ i, mu_y i (y i) else 0) (fun c _ => hPc0 c) hPc1).trans ?_
    have hpt : ∀ (c : Fin r0 → Fin Mc) (y y' : Fin r0 → Fin My),
        (if ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j))) i + f_off c i) then
              ∏ i, mu_y i (y i) else 0) *
        (if ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y' j))) i + f_off c i) then
              ∏ i, mu_y i (y' i) else 0) ≤
        (∏ i, mu_y i (y i)) * (∏ i, mu_y i (y' i)) *
          (if ∀ i, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i) then 1 else 0) := by
      intro c y y'
      by_cases h1 : ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j))) i + f_off c i)
      · by_cases h2 : ∀ i : Fin r0, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y' j))) i + f_off c i)
        · have h3 : ∀ i, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i) := by
            intro i
            have e : (B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i =
                ((B1.mulVec (fun j => val_y (y j))) i + f_off c i) -
                  ((B1.mulVec (fun j => val_y (y' j))) i + f_off c i) := by
              rw [show (fun j => val_y (y j) - val_y (y' j)) =
                (fun j => val_y (y j)) - (fun j => val_y (y' j)) from rfl, Matrix.mulVec_sub,
                Pi.sub_apply]
              ring
            rw [e]; exact hsub _ _ _ (h1 i) (h2 i)
          rw [if_pos h1, if_pos h2, if_pos h3, mul_one]
        · rw [if_neg h2, mul_zero]
          exact mul_nonneg (mul_nonneg (hPy0 y) (hPy0 y')) (by split_ifs <;> norm_num)
      · rw [if_neg h1, zero_mul]
        exact mul_nonneg (mul_nonneg (hPy0 y) (hPy0 y')) (by split_ifs <;> norm_num)
    have hKL := fun T y' => ms05_kl r0 My B1 hdet mu_y val_y hinj alpha ha (fun i b => (hmy i).1 b)
      (fun i => (hmy i).2) T y'
    have h3 := ms05_step3 r0 My mu_y alpha (alpha * dM) (by positivity) (fun i b => ((hmy i).1 b).1)
      (fun i => (hmy i).2) (fun y y' => B1.mulVec (fun j => val_y (y j) - val_y (y' j))) hKL
    calc _ ≤ ∑ c : Fin r0 → Fin Mc, (∏ i, mu_c i (c i)) * ∑ y : Fin r0 → Fin My,
          ∑ y' : Fin r0 → Fin My, (∏ i, mu_y i (y i)) * (∏ i, mu_y i (y' i)) *
          (if ∀ i, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i) then 1 else 0) := by
          refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hPc0 c)
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hpt c y y'
      _ = ∑ y : Fin r0 → Fin My, ∑ y' : Fin r0 → Fin My,
          (∏ i, mu_y i (y i)) * (∏ i, mu_y i (y' i)) * ∑ c : Fin r0 → Fin Mc, (∏ i, mu_c i (c i)) *
          (if ∀ i, dvd_rel (c i) ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i) then 1 else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
      _ = ∑ y : Fin r0 → Fin My, ∑ y' : Fin r0 → Fin My,
          (∏ i, mu_y i (y i)) * (∏ i, mu_y i (y' i)) * ∏ i, ∑ a, mu_c i a *
          (if dvd_rel a ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i) then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          rw [ms05_cfactor r0 Mc mu_c
            (fun i a => dvd_rel a ((B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i))]
      _ ≤ ∑ y : Fin r0 → Fin My, ∑ y' : Fin r0 → Fin My,
          (∏ i, mu_y i (y i)) * (∏ i, mu_y i (y' i)) *
          ∏ i, (if (B1.mulVec (fun j => val_y (y j) - val_y (y' j))) i = 0 then 1 else alpha * dM) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hPy0 y) (hPy0 y'))
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ =>
            mul_nonneg ((hmc i).1 a).1 (by split_ifs <;> norm_num)) fun i _ => ?_
          exact ms05_factor Mc (mu_c i) alpha dM ha (hmc i).1 (hmc i).2 dvd_rel _ (hcard y y' i)
      _ ≤ (alpha + alpha * dM) ^ r0 := h3
      _ = (alpha * (1 + (dM : ℝ))) ^ r0 := by ring
  intro r0 Mc My dM B1 mu_c mu_y val_y f_off dvd_rel alpha _ ha hdet hinj hmc hmy _ hsub hcard p0
  classical
  convert ms05_clean r0 Mc My dM B1 mu_c mu_y val_y f_off dvd_rel alpha ha (by convert hdet) hinj hmc hmy hsub
    (fun y y' i h => by convert hcard y y' i (by convert h))
