import Mathlib

theorem Conjectures.Goldbach.StaircaseBilinearTransfer : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ L m n : ℕ, 1 ≤ L →
    ∀ A : Fin m → Fin n → ℂ, ∀ M : ℝ, 0 ≤ M →
      (∀ b : Fin m → ℂ, ∀ d : Fin n → ℂ,
        (∀ i, ‖b i‖ ≤ 1) → (∀ j, ‖d j‖ ≤ 1) →
        ‖∑ i, ∑ j, A i j * b i * d j‖ ≤ M) →
      ∀ u : Fin m → Fin L, ∀ v : Fin n → Fin L,
      ∀ b : Fin m → ℂ, ∀ d : Fin n → ℂ, (∀ i, ‖b i‖ ≤ 1) → (∀ j, ‖d j‖ ≤ 1) →
        ‖∑ i, ∑ j ∈ Finset.univ.filter (fun j => u i ≤ v j), A i j * b i * d j‖ ≤
          C * Real.log (2*(L:ℝ)) * M) := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 2,by positivity,?_⟩
  intro L m n hL A M hM hbd u v b d hb hd
  have diag : ∀ U : Fin m → ℕ, ∀ V : Fin n → ℕ,
      ∀ B : Fin m → ℂ, ∀ D : Fin n → ℂ, (∀ i, ‖B i‖ ≤ 1) → (∀ j, ‖D j‖ ≤ 1) →
      ‖∑ i, ∑ j, if U i = V j then A i j * B i * D j else 0‖ ≤ M := by
    intro U V
    let F := fun (q : ℕ) (B : Fin m → ℂ) (D : Fin n → ℂ) =>
      ∑ i, ∑ j, if min q (U i) = min q (V j) then A i j * B i * D j else 0
    have hh : ∀ q B D, (∀ i, ‖B i‖ ≤ 1) → (∀ j, ‖D j‖ ≤ 1) → ‖F q B D‖ ≤ M := by
      intro q
      induction q with
      | zero =>
        intro B D hB hD
        simpa [F] using hbd B D hB hD
      | succ q ih =>
        intro B D hB hD
        let B' := fun i => if U i = q then -B i else B i
        let D' := fun j => if V j = q then -D j else D j
        have h1 := ih B D hB hD
        have h2 := ih B' D' (fun i => by unfold B';split <;> simpa using hB i)
          (fun j => by unfold D';split <;> simpa using hD j)
        have he : F (q+1) B D + F (q+1) B D = F q B D + F q B' D' := by
          unfold F
          rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          unfold B' D'
          split_ifs <;> first | omega | ring
        have hint := (norm_add_le (F q B D) (F q B' D')).trans (add_le_add h1 h2)
        rw [← he,← two_mul,norm_mul] at hint
        norm_num at hint
        linarith
    let q := Finset.univ.sup U + Finset.univ.sup V
    have hu : ∀ i, min q (U i) = U i := fun i => min_eq_right
      (le_trans (Finset.le_sup (f:=U) (Finset.mem_univ i)) (Nat.le_add_right _ _))
    have hv : ∀ j, min q (V j) = V j := fun j => min_eq_right
      (le_trans (Finset.le_sup (f:=V) (Finset.mem_univ j)) (Nat.le_add_left _ _))
    simpa only [F,hu,hv] using hh q
  let T := fun (U : Fin m → ℕ) (V : Fin n → ℕ) =>
    ∑ i, ∑ j, if U i ≤ V j then A i j*b i*d j else 0
  have main : ∀ k : ℕ, ∀ U V, (∀ i, U i < 2^k) → (∀ j, V j < 2^k) →
      ‖T U V‖ ≤ ((k:ℝ)+1)*M := by
    intro k
    induction k with
    | zero =>
      intro U V hu hv
      have he : ∀ i j, U i ≤ V j := by intro i j;have := hu i; simp at this;omega
      simpa [T,he] using hbd b d hb hd
    | succ k ih =>
      intro U V hu hv
      let P := fun i => U i / 2
      let Q := fun j => V j / 2
      let B := fun i => if U i % 2 = 1 then b i else 0
      let D := fun j => if V j % 2 = 0 then d j else 0
      have h1 := ih P Q (fun i => by have hi := hu i;rw [pow_succ] at hi;unfold P;omega)
        (fun j => by have hj := hv j;rw [pow_succ] at hj;unfold Q;omega)
      have h2 := diag P Q B D (fun i => by unfold B;split;exact hb i;simp)
        (fun j => by unfold D;split;exact hd j;simp)
      have he : T U V = T P Q - ∑ i, ∑ j, if P i = Q j then A i j*B i*D j else 0 := by
        unfold T
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold B D P Q
        split_ifs <;> first | omega | ring
      rw [he]
      apply (norm_sub_le _ _).trans
      push_cast
      linarith
  let k := Nat.log 2 L
  have hk : L < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlow : (2:ℝ)^k ≤ L := by exact_mod_cast Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
  have ht := main (k+1) (fun i => (u i).val) (fun j => (v j).val)
    (fun i => (u i).isLt.trans hk) (fun j => (v j).isLt.trans hk)
  simp only [Finset.sum_filter]
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ hM
  rw [div_mul_eq_mul_div,le_div_iff₀ hlog,Real.log_mul (by norm_num) (by positivity)]
  have h := Real.log_le_log (by positivity) hlow
  rw [Real.log_pow] at h
  push_cast
  nlinarith
