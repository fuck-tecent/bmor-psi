import Mathlib

namespace MLI
open Finset

private lemma half_fiber {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ S : Finset (Fin n), n ≤ S.card * 2 ∧ ∃ c : ℝ, ∀ i ∈ S, f i = c := by
  classical
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => f i = 0)
  rw [card_univ, Fintype.card_fin] at hs
  by_cases h : n ≤ (univ.filter (fun i => f i = 0)).card * 2
  · exact ⟨_, h, 0, fun _ hi => (mem_filter.mp hi).2⟩
  · refine ⟨univ.filter (fun i => ¬ f i = 0), by omega, 1, ?_⟩
    exact fun i hi => (hf i).resolve_left (mem_filter.mp hi).2

lemma base {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hr : M.rank < 2) :
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*4 ∧
      ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v := by
  classical
  by_cases hp : ∃ a b, M a b = 1
  · obtain ⟨a, b, hab⟩ := hp
    have hfac (i : Fin m) (j : Fin n) : M i j = M i b * M a j := by
      have hd : (M.submatrix ![i,a] ![j,b]).det = 0 := by
        by_contra h
        have he := M.rank_submatrix_le ![i,a] ![j,b]
        rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at he
        exact (not_le_of_gt hr) he
      rw [Matrix.det_fin_two] at hd
      change M i j * M a b - M i b * M a j = 0 at hd
      rw [hab, mul_one] at hd
      exact sub_eq_zero.mp hd
    obtain ⟨A, hA, r, ha⟩ := half_fiber (fun i => M i b) (fun i => hM i b)
    obtain ⟨B, hB, s, hb⟩ := half_fiber (fun j => M a j) (hM a)
    refine ⟨A, B, ?_, r*s, ?_⟩
    · calc
        m*n ≤ (A.card*2)*(B.card*2) := Nat.mul_le_mul hA hB
        _ = A.card*B.card*4 := by ring
    · intro i hi j hj
      exact (hfac i j).trans (congrArg₂ (· * ·) (ha i hi) (hb j hj))
  · refine ⟨univ, univ, ?_, 0, ?_⟩
    · simp only [card_univ, Fintype.card_fin]
      have hpos := Nat.mul_pos hm hn
      omega
    · exact fun i _ j _ => (hM i j).resolve_right (fun h => hp ⟨i,j,h⟩)

end MLI

namespace MLI

noncomputable def slice {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    Matrix (Fin A.card) (Fin B.card) ℝ :=
  (M.submatrix (fun i : ↥A => i.val) (fun j : ↥B => j.val)).submatrix
    A.equivFin.symm B.equivFin.symm

lemma slice_zero_one {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Finset (Fin m)) (B : Finset (Fin n))
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∀ i j, slice M A B i j = 0 ∨ slice M A B i j = 1 :=
  fun i j => hM (A.equivFin.symm i).val (B.equivFin.symm j).val

lemma slice_rank {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    (slice M A B).rank ≤ (M.submatrix (fun i : ↥A => i.val) (fun j : ↥B => j.val)).rank :=
  Matrix.rank_submatrix_le (M.submatrix (fun i : ↥A => i.val) (fun j : ↥B => j.val))
    A.equivFin.symm B.equivFin.symm

lemma lift {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (c : ℕ)
    (h : ∃ (S : Finset (Fin A.card)) (T : Finset (Fin B.card)),
      A.card * B.card ≤ S.card * T.card * c ∧
      ∃ v : ℝ, ∀ i ∈ S, ∀ j ∈ T, slice M A B i j = v) :
    ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
      A.card * B.card ≤ S.card * T.card * c ∧
      ∃ v : ℝ, ∀ i ∈ S, ∀ j ∈ T, M i j = v := by
  obtain ⟨S, T, hcard, v, hv⟩ := h
  let row : Fin A.card ↪ Fin m :=
    A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  let col : Fin B.card ↪ Fin n :=
    B.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  refine ⟨S.map row, T.map col, ?_, v, ?_⟩
  · simpa only [Finset.card_map] using hcard
  · intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    exact hv i' hi' j' hj'

end MLI

theorem Conjectures.LogRank.MuIterate : (by
  classical
  exact
    (∃ C d : ℕ, 0 < C ∧ 0 < d ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    2 ≤ M.rank → ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
    (M.submatrix (fun i : ↥A => i.val) (fun j : ↥B => j.val)).rank ≤ M.rank / 2)
    → (∃ C d : ℕ, 0 < C ∧ 0 < d ∧
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) ∧
    ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v)) := by
  classical
  rintro ⟨C,d,hC,hd,hhalf⟩
  refine ⟨C+2,d+1,by omega,by omega,?_⟩
  let cost := fun k : ℕ => (C+2)*(1+k)^(d+1)
  have hlo (k : ℕ) : 4 ≤ 2^(cost k) := by
    have h : 2 ≤ cost k := by
      have hpow : 1 ≤ (1+k)^(d+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact (show 2 ≤ C+2 by omega).trans (Nat.le_mul_of_pos_right _ hpow)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hcost {k r : ℕ} (hr : r ≤ k+1) : cost k + C*(1+r)^d ≤ cost (k+1) := by
    have p : (1+k)^d ≤ (1+(k+1))^d := Nat.pow_le_pow_left (by omega) _
    have q : (1+r)^d ≤ (1+(k+1))^d := Nat.pow_le_pow_left (by omega) _
    unfold cost
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (C+2)*((1+(k+1))^d * (1+k)) + (C+2)*(1+(k+1))^d := by gcongr; omega
      _ = _ := by ring
  have work (k : ℕ) : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) → Nat.log 2 M.rank ≤ k →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), m*n ≤ A.card*B.card*2^(cost k) ∧
        ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m n M hm hn hM hlog
      by_cases small : M.rank < 2
      · obtain ⟨A,B,hs,hv⟩ := MLI.base M hm hn hM small
        exact ⟨A,B,hs.trans (Nat.mul_le_mul_left _ (hlo k)),hv⟩
      have hr : 2 ≤ M.rank := by omega
      have hpos := Nat.log_pos (by decide : 1 < 2) hr
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      obtain ⟨A,B,hsize,hrank⟩ := hhalf m n M hm hn hM hr
      have hab : 0 < A.card*B.card*2^(C*(1+Nat.log 2 M.rank)^d) :=
        (Nat.mul_pos hm hn).trans_le hsize
      have hA : 0 < A.card := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hab
      have hB : 0 < B.card := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hab
      have hl : Nat.log 2 (MLI.slice M A B).rank ≤ l := by
        refine (Nat.log_mono_right ((MLI.slice_rank M A B).trans hrank)).trans ?_
        rw [Nat.log_div_base]
        omega
      obtain ⟨S,T,hs,hv⟩ := MLI.lift M A B (2^(cost l))
        (ih l (by omega) _ _ _ hA hB (MLI.slice_zero_one M A B hM) hl)
      refine ⟨S,T,hsize.trans ?_,hv⟩
      refine (Nat.mul_le_mul_right _ hs).trans ?_
      rw [Nat.mul_assoc (S.card*T.card), ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hcost hlog))
  exact fun m n M hm hn hM => work _ m n M hm hn hM le_rfl
