import Mathlib

namespace Er3Aux

lemma esc (c z : ℂ) (k : ℕ)
    (hni : ¬ Function.Injective (fun k : ℕ => ((fun w : ℂ => w ^ 2 + c)^[k]) z)) :
    ‖((fun w : ℂ => w ^ 2 + c)^[k]) z‖ ≤ 2 * max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ)) := by
  by_contra hlt
  rw [not_le] at hlt
  apply hni
  have hm1 : (1:ℝ) ≤ max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ)) := le_max_left _ _
  have hm2 : ‖c‖ ^ (1 / 2 : ℝ) ≤ max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ)) := le_max_right _ _
  have hsq : (‖c‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖c‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg c)]
  have hs0 : 0 ≤ ‖c‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg c) _
  generalize hR : 2 * max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ)) = R at hlt
  have hR2 : 2 ≤ R := by rw [← hR]; linarith
  have hcR : ‖c‖ ≤ R ^ 2 / 4 := by
    rw [← hR]; nlinarith [mul_self_le_mul_self hs0 hm2]
  have step : ∀ w : ℂ, R < ‖w‖ → ‖w‖ < ‖w ^ 2 + c‖ := by
    intro w hw
    have h1 : ‖w ^ 2‖ ≤ ‖w ^ 2 + c‖ + ‖c‖ := by
      have := norm_sub_le (w ^ 2 + c) c
      rwa [add_sub_cancel_right] at this
    rw [norm_pow] at h1
    have h2 : R ^ 2 < ‖w‖ ^ 2 := by nlinarith
    have h3 : 2 * ‖w‖ < ‖w‖ ^ 2 := by nlinarith
    linarith
  have hall : ∀ n : ℕ, R < ‖((fun w : ℂ => w ^ 2 + c)^[k + n]) z‖ := by
    intro n
    induction n with
    | zero => exact hlt
    | succ n ih =>
      show R < ‖((fun w : ℂ => w ^ 2 + c)^[(k + n) + 1]) z‖
      rw [Function.iterate_succ_apply']
      exact lt_trans ih (step _ ih)
  have hmono : StrictMono (fun n : ℕ => ‖((fun w : ℂ => w ^ 2 + c)^[k + n]) z‖) := by
    apply strictMono_nat_of_lt_succ
    intro n
    show ‖((fun w : ℂ => w ^ 2 + c)^[k + n]) z‖ < ‖((fun w : ℂ => w ^ 2 + c)^[(k + n) + 1]) z‖
    rw [Function.iterate_succ_apply']
    exact step _ (hall n)
  intro i j hij
  have hij' : ((fun w : ℂ => w ^ 2 + c)^[i]) z = ((fun w : ℂ => w ^ 2 + c)^[j]) z := hij
  apply hmono.injective
  show ‖((fun w : ℂ => w ^ 2 + c)^[k + i]) z‖ = ‖((fun w : ℂ => w ^ 2 + c)^[k + j]) z‖
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hij']

lemma horner (e : ℕ) (a : ℕ → ℤ) (theta : ℂ)
    (h : (Finset.range (e + 1)).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (e - s)) = 0)
    (k : ℕ) (hk : k < e) :
    IsIntegral ℤ ((Finset.range k).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (k - s))) := by
  have hmem : ∀ m, m < e → theta ^ m ∈
      Submodule.span ℤ ((fun j : ℕ => theta ^ j) '' (Set.Iio e)) :=
    fun m hm => Submodule.subset_span ⟨m, hm, rfl⟩
  have hint : ∀ (b : ℤ) (m : ℕ), m < e → (b : ℂ) * theta ^ m ∈
      Submodule.span ℤ ((fun j : ℕ => theta ^ j) '' (Set.Iio e)) := by
    intro b m hm
    rw [← zsmul_eq_mul]
    exact Submodule.smul_mem _ b (hmem m hm)
  refine isIntegral_of_smul_mem_submodule
    (Submodule.span ℤ ((fun j : ℕ => theta ^ j) '' (Set.Iio e))) ?_
    (Submodule.fg_span ((Set.finite_Iio e).image _)) _ ?_
  · intro hbot
    have h1 : (1:ℂ) ∈ Submodule.span ℤ ((fun j : ℕ => theta ^ j) '' (Set.Iio e)) := by
      simpa using hmem 0 (by omega)
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hj' : j < e := hj
      show (∑ s ∈ Finset.range k, ((a s : ℤ) : ℂ) * theta ^ (k - s)) * theta ^ j ∈ _
      by_cases hjk : j + k < e
      · rw [Finset.sum_mul]
        apply Submodule.sum_mem
        intro s hs
        have := Finset.mem_range.mp hs
        rw [mul_assoc, ← pow_add]
        exact hint _ _ (by omega)
      · have hsplit := Finset.sum_range_add_sum_Ico
          (fun s => ((a s : ℤ) : ℂ) * theta ^ (e - s)) (show k ≤ e + 1 by omega)
        rw [h] at hsplit
        have e2 : (∑ s ∈ Finset.range k, ((a s : ℤ) : ℂ) * theta ^ (k - s)) * theta ^ j
            = (∑ s ∈ Finset.range k, ((a s : ℤ) : ℂ) * theta ^ (e - s)) * theta ^ (j + k - e) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s hs
          have := Finset.mem_range.mp hs
          rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
          congr 2
          omega
        rw [e2, eq_neg_of_add_eq_zero_left hsplit, neg_mul, Finset.sum_mul]
        apply Submodule.neg_mem
        apply Submodule.sum_mem
        intro s hs
        have := Finset.mem_Ico.mp hs
        rw [mul_assoc, ← pow_add]
        exact hint _ _ (by omega)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

lemma vdm (e : ℕ) (a : ℕ → ℂ) (vartheta : Fin e → ℂ) (he : 2 ≤ e) :
    Matrix.det (Matrix.of (fun r i : Fin e => (if i.val = 0 then (1:ℂ)
      else (Finset.range i.val).sum (fun s => a s * (vartheta r) ^ (i.val - s))))) =
    ((a 0) ^ (e - 1)) * Matrix.det (Matrix.vandermonde vartheta) := by
  let c : ℕ → ℕ → ℂ := fun j i =>
    if i = 0 then (if j = 0 then 1 else 0) else if (1 ≤ j ∧ j ≤ i) then a (i - j) else 0
  have key : ∀ (x : ℂ) (i : ℕ), i < e →
      (if i = 0 then (1:ℂ) else (Finset.range i).sum (fun s => a s * x ^ (i - s)))
        = ∑ j : Fin e, x ^ (j:ℕ) * c j i := by
    intro x i hi
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun j => x ^ j * c j i) e).symm
    by_cases h0 : i = 0
    · subst h0
      rw [if_pos rfl, Finset.sum_eq_single 0]
      · simp [c]
      · intro b _ hb
        simp [c, hb]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg h0]
      have hc : ∀ j ∈ Finset.range e, x ^ j * c j i =
          if (1 ≤ j ∧ j ≤ i) then x ^ j * a (i - j) else 0 := by
        intro j _
        simp only [c, if_neg h0]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter]
      symm
      refine Finset.sum_nbij' (fun j => i - j) (fun s => i - s) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        show i - (i - j) = j
        omega
      · intro s hs
        simp only [Finset.mem_range] at hs
        show i - (i - s) = s
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        show x ^ j * a (i - j) = a (i - j) * x ^ (i - (i - j))
        have : i - (i - j) = j := by omega
        rw [this, mul_comm]
  have hM : (Matrix.of (fun r i : Fin e => (if i.val = 0 then (1:ℂ)
      else (Finset.range i.val).sum (fun s => a s * (vartheta r) ^ (i.val - s)))))
      = Matrix.vandermonde vartheta * Matrix.of (fun j i : Fin e => c j i) := by
    ext r i
    have := key (vartheta r) i i.isLt
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.vandermonde_apply]
    exact this
  rw [hM, Matrix.det_mul, mul_comm]
  congr 1
  rw [Matrix.det_of_isUpperTriangular]
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Fin.prod_univ_succ]
    simp [c]
  · intro r q hqr
    have hlt : (q:ℕ) < r := hqr
    show c r q = 0
    simp only [c]
    split_ifs with h1 h2 h3
    · exfalso; omega
    · rfl
    · exfalso; omega
    · rfl

lemma slopeLB (base : ℕ → ℝ) (slope : ℕ → ℕ → ℝ) (n : ℕ)
    (h0 : slope 0 n = base n) (h1 : slope 1 n = base n)
    (hs : ∀ m : ℕ, 1 ≤ m → slope m n + 1 / 2 ≤ slope (m + 1) n) (m : ℕ) :
    base n + 1 / 2 * max 0 ((m : ℝ) - 1) ≤ slope m n := by
  have aux : ∀ m : ℕ, base n + 1 / 2 * (m : ℝ) ≤ slope (m + 1) n := by
    intro m
    induction m with
    | zero =>
      show base n + 1 / 2 * ((0:ℕ):ℝ) ≤ slope 1 n
      rw [h1]; simp
    | succ m ih =>
      have := hs (m + 1) (by omega)
      push_cast
      linarith
  rcases m with _ | m
  · have hmax : max (0:ℝ) (((0:ℕ):ℝ) - 1) = 0 := by norm_num
    rw [hmax, h0]; simp
  · have hmax : max (0:ℝ) (((m + 1 : ℕ):ℝ) - 1) = m := by
      have : (((m + 1 : ℕ):ℝ) - 1) = m := by push_cast; ring
      rw [this]; exact max_eq_right (Nat.cast_nonneg m)
    rw [hmax]
    exact aux m

end Er3Aux

theorem Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic : ((∀ (c z : ℂ),
  (¬ Function.Injective (fun k : ℕ => ((fun w : ℂ => w ^ 2 + c)^[k]) z)) →
  ‖z‖ ≤ 2 * max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ)) ∧
  ‖z ^ 2 + c‖ ≤ 2 * max (1 : ℝ) (‖c‖ ^ (1 / 2 : ℝ))) ∧
(∀ (e : ℕ) (a : ℕ → ℤ) (theta : ℂ),
  2 ≤ e → a 0 ≠ 0 →
  (Finset.range (e + 1)).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (e - s)) = 0 →
  let u : Fin e → ℂ := fun i =>
    if i.val = 0 then 1
    else (Finset.range i.val).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (i.val - s))
  ∀ i : Fin e, IsIntegral ℤ (u i)) ∧
(∀ (e : ℕ) (a : ℕ → ℂ) (vartheta : Fin e → ℂ),
  2 ≤ e →
  let u_poly : Fin e → ℂ → ℂ := fun i x =>
    if i.val = 0 then 1
    else (Finset.range i.val).sum (fun s => a s * x ^ (i.val - s))
  Matrix.det (Matrix.of (fun r i : Fin e => u_poly i (vartheta r))) =
    ((a 0) ^ (e - 1)) * Matrix.det (Matrix.vandermonde vartheta)) ∧
(∀ (α : Type) (D : ℕ) (portrait : ℕ → ℕ → Set α) (disc hc : α → ℝ)
   (base : ℕ → ℝ) (slope : ℕ → ℕ → ℝ),
  1 ≤ D →
  (∃ L : ℝ, 0 ≤ L ∧ ∀ m n : ℕ, 1 ≤ n → ∀ x ∈ portrait m n, ∃ t : ℝ,
    t ≤ hc x / 2 + L ∧ disc x ≤ ((D : ℝ) - 1) * (2 * t + Real.log 2)) →
  (∀ n : ℕ, 1 ≤ n → slope 0 n = base n ∧ slope 1 n = base n ∧
    ∀ m : ℕ, 1 ≤ m → slope m n + 1 / 2 ≤ slope (m + 1) n) →
  (∀ m n : ℕ, 1 ≤ n → ∀ s : ℝ, 0 < s → s < slope m n →
    ∃ (C : ℝ) (E : Set α), E.Finite ∧ ∀ x ∈ portrait m n, x ∉ E →
      s * hc x ≤ disc x + C) →
  (∀ m n : ℕ, 1 ≤ n → ∀ L : ℝ, {x ∈ portrait m n | hc x ≤ L}.Finite) →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, 1 ≤ n →
    (∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) ∧
    base n + 1 / 2 * max 0 ((m : ℝ) - 1) ≤ slope m n ∧
    ((∀ x ∈ portrait m n, disc x ≤ ((D : ℝ) - 1) * hc x + C) →
      (D : ℝ) - 1 < slope m n → (portrait m n).Finite))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c z h
    exact ⟨Er3Aux.esc c z 0 h, Er3Aux.esc c z 1 h⟩
  · intro e a theta he ha0 h u i
    by_cases hi : i.val = 0
    · have hu : u i = 1 := if_pos hi
      rw [hu]; exact isIntegral_one
    · have hu : u i = (Finset.range i.val).sum (fun s => ((a s : ℤ) : ℂ) * theta ^ (i.val - s)) :=
        if_neg hi
      rw [hu]; exact Er3Aux.horner e a theta h i.val i.isLt
  · intro e a vartheta he u_poly
    exact Er3Aux.vdm e a vartheta he
  · intro α D portrait disc hc base slope hD hL hslope hdisc hfin
    obtain ⟨L, hL0, hL⟩ := hL
    have hD' : (0:ℝ) ≤ (D:ℝ) - 1 := by
      have : (1:ℝ) ≤ D := by exact_mod_cast hD
      linarith
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbound : ∀ m n : ℕ, 1 ≤ n → ∀ x ∈ portrait m n,
        disc x ≤ ((D : ℝ) - 1) * hc x + ((D:ℝ) - 1) * (2 * L + Real.log 2) := by
      intro m n hn x hx
      obtain ⟨t, ht1, ht2⟩ := hL m n hn x hx
      have : ((D:ℝ) - 1) * (2 * t + Real.log 2) ≤ ((D:ℝ) - 1) * (hc x + 2 * L + Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hD'
      linarith
    refine ⟨((D:ℝ) - 1) * (2 * L + Real.log 2), mul_nonneg hD' (by linarith), ?_⟩
    intro m n hn
    refine ⟨hbound m n hn, ?_, ?_⟩
    · obtain ⟨h0, h1, hs⟩ := hslope n hn
      exact Er3Aux.slopeLB base slope n h0 h1 hs m
    · intro hb hlt
      obtain ⟨s, hs1, hs2⟩ : ∃ s, (D:ℝ) - 1 < s ∧ s < slope m n := exists_between hlt
      obtain ⟨C', E, hE, hC'⟩ := hdisc m n hn s (by linarith) hs2
      refine (hE.union (hfin m n hn
        ((((D:ℝ) - 1) * (2 * L + Real.log 2) + C') / (s - ((D:ℝ) - 1))))).subset ?_
      intro x hx
      by_cases hxE : x ∈ E
      · exact Or.inl hxE
      · right
        refine ⟨hx, ?_⟩
        have h1 := hC' x hx hxE
        have h2 := hb x hx
        rw [le_div_iff₀ (by linarith)]
        linarith
