import Conjectures.LogRank.SzQuarter.Part41
import Conjectures.LogRank.TangentScale
import Mathlib.Analysis.Complex.ExponentialBounds

/- Uses the rectangle theorem of Sarim Sarfraz and GPT-6.3 Astra
   (sarimsarfraz/log-rank, b237825eaf188a7d6307686c26705a9b7a9623ff,
   Apache-2.0) as verified in SzQuarter.Part41. The zero-cost span lemma,
   sign rank estimate and rectangle transfer are adapted from the Goldbach
   contributors' SzQuarter at 9bc781dad681b87468fa7bd5a5274ad27ec41ef2.
   TangentScale supplies a variable degree. We decrease the exponent
   parameter if necessary to absorb the factor log (2*r). -/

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

private theorem tangentChargeCost (C c r K : ℝ)
    (hC : 0 < C) (hr : 1 ≤ r) (hk : 2 ≤ K)
    (hub : K ≤ exp (C * Real.rpow (log (2+r)) (1-c))) :
    2 * (ScaleBalance.charge K (2*r) + 4) ≤
      exp ((C+6) * Real.rpow (log (2+r)) (1-min c (1/2))) := by
  let L := log (2+r)
  let v : ℝ := L ^ (1-min c (1/2))
  have hrp : 0 < 2+r := by linarith
  have hl : 1 ≤ L := (Real.le_log_iff_exp_le hrp).mpr (by linarith [Real.exp_one_lt_d9])
  have he : (1:ℝ)/2 ≤ 1-min c (1/2) := by linarith [min_le_right c ((1:ℝ)/2)]
  have hv : 1 ≤ v := Real.one_le_rpow hl (by linarith)
  have hL : L ≤ v^2 := by
    unfold v
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]
    exact (Real.rpow_one L).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith))
  have hlog : log (2*r) ≤ 2*v^2 := by
    have h := Real.log_le_log (by linarith : 0 < 2*r)
      (show 2*r ≤ (2+r)*(2+r) by nlinarith)
    rw [Real.log_mul hrp.ne' hrp.ne'] at h
    exact h.trans (show L + L ≤ 2*v^2 by linarith)
  have hk' : K ≤ exp (C*v) := hub.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (sub_le_sub_left (min_le_left c (1/2)) 1)) hC.le))
  have hv' : v ≤ exp v := by linarith [Real.add_one_le_exp v]
  have ht : 16 ≤ exp (4*v) := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp v by linarith [Real.add_one_le_exp v]) 4
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, show (2:ℝ)^4 = 16 by norm_num] using h4
  calc
    2 * (ScaleBalance.charge K (2*r) + 4) ≤ 16 * K * v^2 := by
      unfold ScaleBalance.charge
      have hs : 1 ≤ v^2 := one_le_pow₀ hv
      nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ K)]
    _ ≤ exp (4*v) * exp (C*v) * exp v ^ 2 := by
      exact mul_le_mul (mul_le_mul ht hk' (by linarith) (exp_pos _).le)
        (pow_le_pow_left₀ (by linarith) hv' _) (sq_nonneg _) (by positivity)
    _ = exp ((C+6) * v) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

theorem Conjectures.LogRank.TangentBudget : (by
  classical
  exact
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(Real.exp (C * Real.rpow (Real.log (2 + (M.rank : ℝ))) (1-c)))) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ x ∈ A,
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    2*(∑ i ∈ Finset.range D, μ i) ≤ ∑ j ∈ B, q j) := by
  classical
  obtain ⟨N,hN⟩ := TangentRun.rectangles TangentCoarse.search
  obtain ⟨C,c,hC,hc,hlt,hscale⟩ := Conjectures.LogRank.TangentScale N
  refine ⟨C+6, min c (1/2), by linarith, lt_min hc (by norm_num),
    lt_of_le_of_lt (min_le_left _ _) hlt, ?_⟩
  intro m n M _ _ hM hr p q hp hq hp' hq'
  let S := Matrix.of fun i j => 2 * M i j - 1
  have hs : ∀ i j, (S i j)^2 = 1 := by
    intro i j
    rcases hM i j with h|h <;> norm_num [S,h]
  have hr' : (S.rank : ℝ) ≤ 2 * M.rank := by
    exact_mod_cast (show S.rank ≤ 2 * M.rank from by have := signRankBound M; unfold S; omega)
  obtain ⟨d,K,hd,hk,hl,hcov,hub⟩ := hscale M.rank (by exact_mod_cast hr)
  have hcost := tangentChargeCost C c M.rank K hC (by exact_mod_cast hr) hk hub
  obtain ⟨P,Q,s,hs',ha,hb⟩ := hN hk hd hl hcov hs hr' ⟨p,hp,hp'⟩ ⟨q,hq,hq'⟩
  let A := univ.filter P
  let B := univ.filter Q
  have hAB : exp (-(exp ((C+6) * Real.rpow (log (2+(M.rank:ℝ))) (1-min c (1/2))))) ≤
      (∑ i ∈ A, p i) * (∑ j ∈ B, q j) := by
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
