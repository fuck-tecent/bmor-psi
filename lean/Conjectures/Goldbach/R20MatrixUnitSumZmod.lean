import Mathlib

namespace Conjectures.Goldbach.R20MatrixUnitSumZmodAux

open Matrix

private lemma det_liftBlock {F : Type} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    (Matrix.of fun i j : Fin (n + 1) =>
      Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : F) (fun j' => M i' j') j) i).det = M.det := by
  let e : Fin 1 ⊕ Fin n ≃ Fin (1 + n) := finSumFinEquiv
  let e' : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := e.trans (finCongr (Nat.add_comm 1 n))
  have h0 : e'.symm 0 = Sum.inl 0 :=
    e'.symm_apply_eq.mpr (by ext; simp [e', e])
  have hs : ∀ k : Fin n, e'.symm k.succ = Sum.inr k := fun k =>
    e'.symm_apply_eq.mpr (by ext; simp [e', e])
  have hEq :
      (Matrix.of fun i j : Fin (n + 1) =>
        Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
          (fun i' => Fin.cases (0 : F) (fun j' => M i' j') j) i) =
      Matrix.reindex e' e' (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) 0 0 M) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp [h0]
      · intro j'
        simp [h0, hs]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · simp [h0, hs]
      · intro j'
        simp [hs]
  rw [hEq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma exists_rank_normal_form {F : Type} [Field F] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
      ∃ (P Q : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
        IsUnit P.det ∧ IsUnit Q.det ∧ (∀ i, d i = 0 ∨ d i = 1) ∧
        A = P * Matrix.diagonal d * Q := by
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨1, 1, fun _ => 0, by simp, by simp, fun i => Fin.elim0 i, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro A
    by_cases hA : A = 0
    · refine ⟨1, 1, fun _ => 0, by simp, by simp, fun _ => Or.inl rfl, ?_⟩
      subst hA
      simp
    · have hex : ∃ i₀ j₀ : Fin (n + 1), A i₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hA
        ext i j
        exact h i j
      rcases hex with ⟨i₀, j₀, hij⟩
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
      let Pswap : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) σ id
      let Qswap : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) id τ
      have hPswap_det : IsUnit Pswap.det := by
        have hdet : Pswap.det = (Equiv.Perm.sign σ : F) := by
          simpa [Pswap] using Matrix.det_permute σ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        rw [hdet]
        exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom F)
      have hQswap_det : IsUnit Qswap.det := by
        have hdet : Qswap.det = (Equiv.Perm.sign τ : F) := by
          have hT : Qswap = (Matrix.submatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) τ id)ᵀ := by
            ext i j
            simp [Qswap, Matrix.one_apply, eq_comm]
          rw [hT, Matrix.det_transpose]
          simpa using Matrix.det_permute τ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
        rw [hdet]
        exact (Equiv.Perm.sign τ).isUnit.map (Int.castRingHom F)
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) F := A.submatrix σ τ
      have hAB : A = Pswap * B * Qswap := by
        ext i j
        simp only [Matrix.mul_apply, Pswap, Qswap, B, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply]
        have h1 : ∀ k, (∑ x : Fin (n + 1), (if σ i = x then (1 : F) else 0) * A (σ x) (τ k)) =
            A i (τ k) := by
          intro k
          rw [Finset.sum_eq_single (σ i)]
          · simp [σ]
          · intro b _ hb
            simp [hb.symm]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        simp_rw [h1]
        rw [Finset.sum_eq_single (τ j)]
        · simp [τ]
        · intro b _ hb
          simp [hb]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      set a : F := B 0 0
      have ha : a ≠ 0 := by
        simpa [a, B, σ, τ] using hij
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else B i 0 * a⁻¹)
          else (if i = j then 1 else 0)
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then a else B 0 j)
          else (if i = j then 1 else 0)
      have hL_tri : L.IsLowerTriangular := by
        intro i j hij'
        have hj0 : j ≠ 0 := by
          intro h
          subst h
          exact Fin.not_lt_zero i hij'
        have hij_ne : i ≠ j := ne_of_lt hij'
        simp [L, hj0, hij_ne]
      have hL_det : IsUnit L.det := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]
        have hprod : (∏ i : Fin (n + 1), L i i) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          by_cases hi : i = 0 <;> simp [L, hi]
        rw [hprod]
        exact isUnit_one
      have hU_tri : U.IsUpperTriangular := by
        intro i j hij'
        have hi0 : i ≠ 0 := by
          intro h
          subst h
          exact Fin.not_lt_zero j hij'
        have hij_ne : i ≠ j := ne_of_gt hij'
        simp [U, hi0, hij_ne]
      have hU_det : IsUnit U.det := by
        rw [Matrix.det_of_isUpperTriangular hU_tri]
        rw [Fin.prod_univ_succ]
        have h0 : U 0 0 = a := by simp [U]
        have hrest : (∏ i : Fin n, U i.succ i.succ) = 1 := by
          apply Finset.prod_eq_one
          intro i _
          simp [U, Fin.succ_ne_zero]
        rw [h0, hrest, mul_one]
        exact ha.isUnit
      let C : Matrix (Fin n) (Fin n) F :=
        Matrix.of fun i j => B i.succ j.succ - B i.succ 0 * a⁻¹ * B 0 j.succ
      rcases ih C with ⟨P', Q', d', hP', hQ', hd', hC⟩
      let Plift : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : F) (fun j' => P' i' j') j) i
      let Qlift : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : F) (fun j' => Q' i' j') j) i
      let Clift : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases (1 : F) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : F) (fun j' => C i' j') j) i
      let d : Fin (n + 1) → F := Fin.cases 1 d'
      have hPlift_det : IsUnit Plift.det := by
        simpa [Plift, det_liftBlock] using hP'
      have hQlift_det : IsUnit Qlift.det := by
        simpa [Qlift, det_liftBlock] using hQ'
      have hClift_eq : Clift = Plift * Matrix.diagonal d * Qlift := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · rw [Fin.sum_univ_succ]
            simp [Clift, Plift, Qlift, d]
          · intro j'
            rw [Fin.sum_univ_succ]
            simp [Clift, Plift, Qlift, d]
        · intro i'
          refine Fin.cases ?_ ?_ j
          · rw [Fin.sum_univ_succ]
            simp [Clift, Plift, Qlift, d]
          · intro j'
            rw [Fin.sum_univ_succ]
            have hCij := congr_fun (congr_fun hC i') j'
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero] at hCij
            simpa [Clift, Plift, Qlift, d] using hCij
      have hB_eq : B = L * Clift * U := by
        ext i j
        have hLM : ∀ k, (L * Clift) i k =
            Fin.cases (if i = 0 then (1 : F) else B i 0 * a⁻¹)
              (fun k' => Fin.cases (0 : F) (fun i' => C i' k') i) k := by
          intro k
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ k
          · simp [L, Clift]
          · intro k'
            simp only [Clift]
            refine Fin.cases ?_ ?_ i
            · simp [L, Fin.succ_ne_zero, eq_comm]
            · intro i'
              simp only [Fin.cases_succ, L, Fin.succ_ne_zero, ↓reduceIte]
              rw [Finset.sum_eq_single i']
              · simp
              · intro b _ hb
                simp [hb.symm]
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp_rw [hLM]
        refine Fin.cases ?_ ?_ j
        · simp only [U, Fin.cases_zero]
          by_cases hi : i = 0
          · subst hi
            simp [a]
          · simp [hi, ha]
        · intro j'
          simp only [U, Fin.cases_zero, Fin.cases_succ]
          refine Fin.cases ?_ ?_ i
          · simp
          · intro i'
            rw [Finset.sum_eq_single j']
            · simp [C, Fin.succ_ne_zero]
            · intro b _ hb
              simp [hb]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
      refine ⟨Pswap * L * Plift, Qlift * U * Qswap, d, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact (hPswap_det.mul hL_det).mul hPlift_det
      · rw [Matrix.det_mul, Matrix.det_mul]
        exact (hQlift_det.mul hU_det).mul hQswap_det
      · intro i
        refine Fin.cases (Or.inr rfl) hd' i
      · rw [hAB, hB_eq, hClift_eq]
        simp only [Matrix.mul_assoc]

private lemma diag_decomp_two {F : Type} [Field F] (d : Fin 2 → F)
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) F,
      IsUnit X.det ∧ IsUnit Y.det ∧ Matrix.diagonal d = X + Y := by
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1
  · refine ⟨!![1, 0; 0, 1], !![-1, 0; 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · refine ⟨!![0, 1; 1, 1], !![0, -1; -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · refine ⟨!![1, 1; 1, 0], !![0, -1; -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · refine ⟨!![1, 1; 1, 0], !![0, -1; -1, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]

private lemma diag_decomp_three {F : Type} [Field F] (d : Fin 3 → F)
    (hd : ∀ i, d i = 0 ∨ d i = 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) F,
      IsUnit X.det ∧ IsUnit Y.det ∧ Matrix.diagonal d = X + Y := by
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1 <;> rcases hd 2 with h2 | h2
  · refine ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![-1, 0, 0; 0, -1, 0; 0, 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 1], !![-1, 0, 0; 0, 0, -1; 0, -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 0; 0, 1, 1; 0, 1, 0], !![-1, 0, 0; 0, 0, -1; 0, -1, 0], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 0; 0, 1, 1; 0, 1, 0], !![-1, 0, 0; 0, 0, -1; 0, -1, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 1, 0; 1, 0, 0; 0, 0, 1], !![0, -1, 0; -1, 0, 0; 0, 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, -1; 0, -1, 0; -1, 0, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 1, 0; 1, 0, 0; 0, 0, 1], !![0, -1, 0; -1, 1, 0; 0, 0, -1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
  · refine ⟨!![1, 1, 0; 0, 1, 1; 1, 0, 0], !![0, -1, 0; 0, 0, -1; -1, 0, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three]
    · simp [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

private lemma diag_decomp {F : Type} [Field F] :
    ∀ (n : ℕ), 2 ≤ n → ∀ d : Fin n → F, (∀ i, d i = 0 ∨ d i = 1) →
      ∃ X Y : Matrix (Fin n) (Fin n) F,
        IsUnit X.det ∧ IsUnit Y.det ∧ Matrix.diagonal d = X + Y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn d hd
    by_cases h2 : n = 2
    · subst h2
      exact diag_decomp_two d hd
    · by_cases h3 : n = 3
      · subst h3
        exact diag_decomp_three d hd
      · have hm : 2 ≤ n - 2 := by omega
        have hlt : n - 2 < n := by omega
        have hsum : 2 + (n - 2) = n := by omega
        let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
        let d₁ : Fin 2 → F := fun i => d (e (Sum.inl i))
        let d₂ : Fin (n - 2) → F := fun i => d (e (Sum.inr i))
        rcases diag_decomp_two d₁ (fun i => hd _) with ⟨X₁, Y₁, hX₁, hY₁, hXY₁⟩
        rcases ih (n - 2) hlt hm d₂ (fun i => hd _) with ⟨X₂, Y₂, hX₂, hY₂, hXY₂⟩
        let X : Matrix (Fin n) (Fin n) F := Matrix.reindex e e (Matrix.fromBlocks X₁ 0 0 X₂)
        let Y : Matrix (Fin n) (Fin n) F := Matrix.reindex e e (Matrix.fromBlocks Y₁ 0 0 Y₂)
        refine ⟨X, Y, ?_, ?_, ?_⟩
        · simp only [X, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
          exact hX₁.mul hX₂
        · simp only [Y, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
          exact hY₁.mul hY₂
        · ext i j
          have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
          have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
          rw [hi, hj]
          cases hsi : e.symm i with
          | inl i₁ =>
            cases hsj : e.symm j with
            | inl j₁ =>
              have h1 := congr_fun (congr_fun hXY₁ i₁) j₁
              simp only [Matrix.add_apply, Matrix.diagonal_apply] at h1
              simp only [X, Y, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.diagonal_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
                EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
              simpa [d₁] using h1
            | inr j₂ =>
              simp [X, Y, Matrix.reindex_apply]
          | inr i₂ =>
            cases hsj : e.symm j with
            | inl j₁ =>
              simp [X, Y, Matrix.reindex_apply]
            | inr j₂ =>
              have h2' := congr_fun (congr_fun hXY₂ i₂) j₂
              simp only [Matrix.add_apply, Matrix.diagonal_apply] at h2'
              simp only [X, Y, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
                Matrix.diagonal_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂,
                EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
              simpa [d₂] using h2'

private lemma matrix_unit_sum_field (F : Type) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) :
    ∃ X Y : Matrix (Fin n) (Fin n) F,
      IsUnit X.det ∧ IsUnit Y.det ∧ A = X + Y := by
  rcases exists_rank_normal_form n A with ⟨P, Q, d, hP, hQ, hd, hA⟩
  rcases diag_decomp n hn d hd with ⟨X₀, Y₀, hX₀, hY₀, hD⟩
  refine ⟨P * X₀ * Q, P * Y₀ * Q, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hP.mul hX₀).mul hQ
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hP.mul hY₀).mul hQ
  · rw [hA, hD, Matrix.mul_add, Matrix.add_mul]

private lemma isUnit_of_castHom_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) (hx : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  rw [Nat.coprime_pow_right_iff (by omega : 0 < k)]
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  apply hx
  have hcast : (x.val : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
  rw [← hcast, map_natCast]
  exact (ZMod.natCast_eq_zero_iff x.val p).mpr hdvd

private lemma matrix_unit_sum_prime_pow {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :
    ∃ X Y : Matrix (Fin n) (Fin n) (ZMod (p ^ k)),
      IsUnit X.det ∧ IsUnit Y.det ∧ A = X + Y := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let hdvd : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  rcases matrix_unit_sum_field (ZMod p) n hn (A.map π) with ⟨X₀, Y₀, hX₀, hY₀, hA₀⟩
  let X : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := Matrix.of fun i j => ((X₀ i j).val : ZMod (p ^ k))
  let Y : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := A - X
  have hXmap : X.map π = X₀ := by
    ext i j
    simp only [Matrix.map_apply, X, Matrix.of_apply, map_natCast, ZMod.natCast_zmod_val]
  have hYmap : Y.map π = Y₀ := by
    ext i j
    have hij := congr_fun (congr_fun hA₀ i) j
    have hxij := congr_fun (congr_fun hXmap i) j
    simp only [Matrix.map_apply, Matrix.add_apply] at hij hxij
    simp only [Y, Matrix.map_apply, Matrix.sub_apply, map_sub, hij, hxij, add_sub_cancel_left]
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · apply isUnit_of_castHom_ne_zero hp hk
    change π X.det ≠ 0
    rw [RingHom.map_det]
    change (X.map π).det ≠ 0
    rw [hXmap]
    exact hX₀.ne_zero
  · apply isUnit_of_castHom_ne_zero hp hk
    change π Y.det ≠ 0
    rw [RingHom.map_det]
    change (Y.map π).det ≠ 0
    rw [hYmap]
    exact hY₀.ne_zero
  · simp [Y]

private lemma matrix_unit_sum_zmod_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ (m : ℕ), 2 ≤ m → ∀ A : Matrix (Fin n) (Fin n) (ZMod m),
      ∃ X Y : Matrix (Fin n) (Fin n) (ZMod m),
        IsUnit X.det ∧ IsUnit Y.det ∧ A = X + Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm A
    let p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    let k : ℕ := m.factorization p
    have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
    let a : ℕ := p ^ k
    let b : ℕ := m / a
    have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
    have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
    have ha_ge : 2 ≤ a := by
      have hp2 : 2 ≤ p := hp.two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    by_cases hb1 : b = 1
    · have hma : m = p ^ k := by
        calc m = a * b := hab.symm
          _ = p ^ k * 1 := by rw [hb1]
          _ = p ^ k := mul_one _
      let e : ZMod m ≃+* ZMod (p ^ k) := ZMod.ringEquivCongr hma
      rcases matrix_unit_sum_prime_pow hp hk hn (A.map e.toRingHom) with ⟨X₁, Y₁, hX₁, hY₁, hA₁⟩
      refine ⟨X₁.map e.symm.toRingHom, Y₁.map e.symm.toRingHom, ?_, ?_, ?_⟩
      · have hd : (X₁.map e.symm.toRingHom).det = e.symm X₁.det := by
          simpa using (RingHom.map_det e.symm.toRingHom X₁).symm
        rw [hd]
        exact hX₁.map e.symm.toMonoidHom
      · have hd : (Y₁.map e.symm.toRingHom).det = e.symm Y₁.det := by
          simpa using (RingHom.map_det e.symm.toRingHom Y₁).symm
        rw [hd]
        exact hY₁.map e.symm.toMonoidHom
      · ext i j
        apply e.injective
        have h1 := congr_fun (congr_fun hA₁ i) j
        simp only [Matrix.map_apply, Matrix.add_apply] at h1 ⊢
        simpa [map_add] using h1
    · have hb0 : b ≠ 0 := by
        intro h
        rw [h, mul_zero] at hab
        omega
      have hb_ge : 2 ≤ b :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hb0) (Ne.symm hb1))
      have hb_lt : b < m := by
        calc b = 1 * b := (one_mul b).symm
          _ < 2 * b := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pos_of_ne_zero hb0)
          _ ≤ a * b := Nat.mul_le_mul_right b ha_ge
          _ = m := hab
      have hcop : Nat.Coprime a b := by
        rw [Nat.coprime_pow_left_iff (by omega : 0 < k), hp.coprime_iff_not_dvd]
        intro hpb
        have hpow_dvd : p ^ (k + 1) ∣ m := by
          rw [pow_succ, ← hab]
          exact Nat.mul_dvd_mul_left a hpb
        exact Nat.pow_succ_factorization_not_dvd (by omega) hp hpow_dvd
      let e : ZMod m ≃+* ZMod a × ZMod b :=
        (ZMod.ringEquivCongr hab.symm).trans (ZMod.chineseRemainder hcop)
      let e₁ : ZMod m →+* ZMod a := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
      let e₂ : ZMod m →+* ZMod b := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
      rcases matrix_unit_sum_prime_pow hp hk hn (A.map e₁) with ⟨X₁, Y₁, hX₁, hY₁, hA₁⟩
      rcases ih b hb_lt hb_ge (A.map e₂) with ⟨X₂, Y₂, hX₂, hY₂, hA₂⟩
      let X : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.of fun i j => e.symm (X₁ i j, X₂ i j)
      let Y : Matrix (Fin n) (Fin n) (ZMod m) := Matrix.of fun i j => e.symm (Y₁ i j, Y₂ i j)
      have hXmap₁ : X.map e₁ = X₁ := by
        ext i j
        simp [X, e₁]
      have hXmap₂ : X.map e₂ = X₂ := by
        ext i j
        simp [X, e₂]
      have hYmap₁ : Y.map e₁ = Y₁ := by
        ext i j
        simp [Y, e₁]
      have hYmap₂ : Y.map e₂ = Y₂ := by
        ext i j
        simp [Y, e₂]
      refine ⟨X, Y, ?_, ?_, ?_⟩
      · have hdet_prod : IsUnit (e X.det) := by
          have heq : e X.det = (e₁ X.det, e₂ X.det) := rfl
          rw [heq, RingHom.map_det, RingHom.map_det]
          change IsUnit ((X.map e₁).det, (X.map e₂).det)
          rw [hXmap₁, hXmap₂]
          exact Prod.isUnit_iff.mpr ⟨hX₁, hX₂⟩
        simpa using hdet_prod.map e.symm.toMonoidHom
      · have hdet_prod : IsUnit (e Y.det) := by
          have heq : e Y.det = (e₁ Y.det, e₂ Y.det) := rfl
          rw [heq, RingHom.map_det, RingHom.map_det]
          change IsUnit ((Y.map e₁).det, (Y.map e₂).det)
          rw [hYmap₁, hYmap₂]
          exact Prod.isUnit_iff.mpr ⟨hY₁, hY₂⟩
        simpa using hdet_prod.map e.symm.toMonoidHom
      · ext i j
        apply e.injective
        have h1 := congr_fun (congr_fun hA₁ i) j
        have h2 := congr_fun (congr_fun hA₂ i) j
        simp only [Matrix.map_apply, Matrix.add_apply] at h1 h2
        apply Prod.ext
        · change e₁ (A i j) = (e ((X + Y) i j)).1
          rw [Matrix.add_apply, map_add]
          simpa [X, Y, e₁] using h1
        · change e₂ (A i j) = (e ((X + Y) i j)).2
          rw [Matrix.add_apply, map_add]
          simpa [X, Y, e₂] using h2

end Conjectures.Goldbach.R20MatrixUnitSumZmodAux

theorem Conjectures.Goldbach.R20MatrixUnitSumZmod : (by
    classical
    exact ∀ (m n : ℕ) [NeZero m], 2 ≤ m → 2 ≤ n →
      ∀ A : Matrix (Fin n) (Fin n) (ZMod m),
        ∃ X Y : Matrix (Fin n) (Fin n) (ZMod m),
          IsUnit X.det ∧ IsUnit Y.det ∧ A = X + Y) := by
  classical
  intro m n _ hm hn A
  exact Conjectures.Goldbach.R20MatrixUnitSumZmodAux.matrix_unit_sum_zmod_aux n hn m hm A
