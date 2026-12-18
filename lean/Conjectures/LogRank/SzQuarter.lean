import Mathlib
import Conjectures.LogRank.SzQuarter.Part41

/- Adapted from Sarim Sarfraz and GPT-6.3 Astra,
Breaking the Polynomial Barrier for the Log-Rank Conjecture,
https://github.com/sarimsarfraz/log-rank at b237825eaf188a7d6307686c26705a9b7a9623ff.
Apache-2.0, see LICENSE. The auxiliary files combine the rectangle argument,
with changes to scopes, instances and proofs. The final span calculation
follows Conjectures.LogRank.SzBaseline in this repository.

Apply the sign rectangle theorem at degree four. The factor two in the
scale covers the extra constant column direction at every positive rank. -/

private theorem baseline_zero_weights {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (_p : Fin m → ℝ) (q : Fin n → ℝ)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (a : ℝ) (x : Fin m)
    (hx : x ∈ A) (hM : ∀ i ∈ A, ∀ j ∈ B, M i j = a) :
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∑ i ∈ Finset.range D, μ i = 0 := by
  classical
  dsimp only
  let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
  let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
  let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
  let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
  change ∑ i ∈ Finset.range (Module.finrank ℝ V), μ i = 0
  have hz (v : V) {j : Fin n} (hj : j ∈ B) : v.val j = 0 := by
    refine Submodule.span_induction (p := fun w _ => w j = 0) ?_ ?_ ?_ ?_ v.property
    · rintro _ ⟨i, hi, rfl⟩
      exact sub_eq_zero.mpr ((hM i hi j hj).trans (hM x hx j hj).symm)
    · rfl
    · intro u w _ _ hu hw
      change u j + w j = 0
      simp [hu, hw]
    · intro c u _ hu
      change c * u j = 0
      simp [hu]
  have hh (v : V) : h v = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact False.elim ((Finset.mem_filter.mp hj).2 (hz v (Finset.mem_filter.mp hj).1))
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : {t : ℝ | i < R t} = Set.Ici 0 := by
    ext t
    change i < R t ↔ 0 ≤ t
    by_cases ht : 0 ≤ t
    · have hs : {v : V | h v ≤ t} = Set.univ := by
        ext v
        simp [hh v, ht]
      unfold R
      rw [hs, Submodule.span_univ, finrank_top]
      exact iff_of_true hi' ht
    · have hs : {v : V | h v ≤ t} = ∅ := by
        ext v
        simp [hh v, ht]
      unfold R
      rw [hs, Submodule.span_empty, finrank_bot]
      simp [ht]
  simp [μ, he, csInf_Ici]

open Real Matrix Module Finset LogRank LogRank.Entropy

private lemma signRankBound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.of fun i j => 2 * M i j - 1).rank ≤ M.rank + 1 := by
  classical
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  let U := Submodule.span ℝ (Set.range M.col)
  let W := Submodule.span ℝ ({1} : Set (Fin m → ℝ))
  have hw : finrank ℝ W ≤ 1 := by
    simpa using (finrank_span_le_card (R := ℝ) ({1} : Set (Fin m → ℝ)))
  refine le_trans (Submodule.finrank_mono (show _ ≤ U ⊔ W from ?_)) ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hu : M.col j ∈ U := Submodule.subset_span (Set.mem_range_self j)
    have hv : (1 : Fin m → ℝ) ∈ W := Submodule.subset_span (Set.mem_singleton _)
    exact (U ⊔ W).sub_mem ((U ⊔ W).smul_mem (2:ℝ) (Submodule.mem_sup_left hu))
      (Submodule.mem_sup_right hv)
  · have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    change finrank ℝ (↥(U ⊔ W : Submodule ℝ (Fin m → ℝ))) ≤ finrank ℝ U + 1
    omega

private lemma quarterCost (N : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    let a := 2 * exp ((2 + ((4:ℕ):ℝ))^N)
    let K := a * r ^ (1/4:ℝ)
    2 ≤ K ∧ (2 + ((4:ℕ):ℝ))^N ≤ log K ∧ 2*r ≤ K^4 ∧
    2 * (ScaleBalance.charge K (2*r) + 4) ≤
      1024 * a * r ^ (1/4:ℝ) * log (2*r)^7 := by
  intro a K
  have hp : 0 < r := by linarith
  have ha : 2 ≤ a := by
    unfold a
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity))
  have hk : a ≤ K := le_mul_of_one_le_right (by linarith) (one_le_rpow hr (by norm_num))
  have hk2 := ha.trans hk
  refine ⟨hk2, ?_, ?_, ?_⟩
  · apply Real.le_log_iff_exp_le (by linarith : 0 < K) |>.mpr
    exact le_trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)) hk
  · unfold K
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
    norm_num
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha 4]) hp.le
  · have hl : 1 ≤ 2 * log (2*r) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*r by linarith)]
    have ht : 2 * log (2*r) ≤ (2 * log (2*r))^7 := le_self_pow₀ hl (by decide)
    unfold ScaleBalance.charge
    rw [mul_assoc (1024:ℝ) a]
    change _ ≤ 1024 * K * log (2*r)^7
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ K by linarith),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ K by linarith)]

theorem Conjectures.LogRank.SzQuarter : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/4 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ x ∈ A,
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    2*(∑ i ∈ Finset.range D, μ i) ≤ ∑ j ∈ B, q j) := by
  classical
  obtain ⟨N,hN⟩ := TangentRun.rectangles TangentCoarse.search
  refine ⟨1024 * (2 * exp ((2 + ((4:ℕ):ℝ))^N)), by positivity, ?_⟩
  intro m n M _ _ hM hr p q hp hq hp' hq'
  let S := Matrix.of fun i j => 2 * M i j - 1
  have hs : ∀ i j, (S i j)^2 = 1 := by
    intro i j
    rcases hM i j with h|h <;> norm_num [S,h]
  have hr' : (S.rank : ℝ) ≤ 2 * M.rank := by
    exact_mod_cast (show S.rank ≤ 2 * M.rank from by have := signRankBound M; unfold S; omega)
  obtain ⟨hk,hl,hd,hcost⟩ := quarterCost N M.rank (by exact_mod_cast hr)
  obtain ⟨P,Q,s,hs',ha,hb⟩ := hN hk (by decide : 2 ≤ (4:ℕ)) hl hd hs hr'
    ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
  let A := univ.filter P
  let B := univ.filter Q
  have hAB : exp (-(1024 * (2 * exp ((2 + ((4:ℕ):ℝ))^N)) *
      (M.rank:ℝ)^(1/4:ℝ) * log (2*M.rank)^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) := by
    have h := mul_le_mul ha hb (exp_pos _).le ((exp_pos _).le.trans ha)
    rw [← exp_add] at h
    rw [← neg_add, ← two_mul] at h
    refine (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans ?_
    simpa only [A,B,sum_filter,Law.prob,Law.mass] using h
  have hA : A.Nonempty := by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, sum_empty, zero_mul] at hAB
    exact (not_le_of_gt (exp_pos _)) hAB
  obtain ⟨x,hx⟩ := hA
  refine ⟨A,B,hAB,x,hx,?_⟩
  suffices he : ∀ i ∈ A, ∀ j ∈ B, M i j = (s+1)/2 by
    dsimp only
    rw [baseline_zero_weights M p q A B _ x hx he, mul_zero]
    exact Finset.sum_nonneg (fun j _ => hq j)
  intro i hi j hj
  have hh := hs' i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  change 2 * M i j - 1 = s at hh
  linarith
