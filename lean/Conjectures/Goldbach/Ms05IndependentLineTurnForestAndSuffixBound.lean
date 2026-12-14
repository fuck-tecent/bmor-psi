import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace WitnessForest

theorem noPolygon :
(∀ (d m r : ℕ) (p_base dir : Fin m → Fin d → ℂ)
   (L_idx : Fin r → Fin m) (P_pt : Fin r → Fin d → ℂ)
   (hr : 0 < r),
  2 ≤ r →
  LinearIndependent ℂ dir →
  Function.Injective L_idx →
  (∀ s : Fin r,
    let s_prev : Fin r := ⟨(s.val + r - 1) % r, Nat.mod_lt _ hr⟩
    P_pt s ≠ P_pt s_prev ∧
    (∃ t1 : ℂ, P_pt s_prev = p_base (L_idx s) + t1 • dir (L_idx s)) ∧
    (∃ t2 : ℂ, P_pt s = p_base (L_idx s) + t2 • dir (L_idx s))) →
  False) := by
  intro d m r p_base dir L_idx P_pt hr _ hDir hIdx h
  let : NeZero r := ⟨hr.ne'⟩
  let prev : Fin r ≃ Fin r := Equiv.addRight (⟨r - 1, by omega⟩ : Fin r)
  have he (s : Fin r) : prev s = ⟨(s.val + r - 1) % r, Nat.mod_lt _ hr⟩ := by
    apply Fin.ext
    change (s.val + (r - 1)) % r = (s.val + r - 1) % r
    rw [Nat.add_sub_assoc hr]
  have hstep (s : Fin r) : ∃ c : ℂ, c ≠ 0 ∧
      c • dir (L_idx s) = P_pt s - P_pt (prev s) := by
    rw [he]
    obtain ⟨hne, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := h s
    refine ⟨t₂ - t₁, sub_ne_zero.mpr (fun e => hne ?_), ?_⟩
    · exact ht₂.trans (e ▸ ht₁.symm)
    · rw [ht₂, ht₁, sub_smul, add_sub_add_left_eq_sub]
  choose c hc hdiff using hstep
  have hsum : ∑ s, c s • (dir ∘ L_idx) s = 0 := by
    simp only [Function.comp_apply, hdiff, Finset.sum_sub_distrib, prev.sum_comp P_pt, sub_self]
  exact hc ⟨0, hr⟩ ((Fintype.linearIndependent_iff.mp (hDir.comp L_idx hIdx)) c hsum ⟨0, hr⟩)

end WitnessForest

namespace WitnessForest

variable {Q : ℕ}

private noncomputable def pathWeight (step : ℕ → Fin Q → ℕ) (W : ℕ → Fin Q → ℝ)
    (n : ℕ) {m : ℕ} (w : Fin m → Fin Q) : ℝ :=
  ∏ t : Fin m, W (((List.finRange m).take t.val).foldl (fun s i => step s (w i)) n) (w t)

private theorem path_cons (step : ℕ → Fin Q → ℕ) (W : ℕ → Fin Q → ℝ)
    (n : ℕ) {m : ℕ} (q : Fin Q) (w : Fin m → Fin Q) :
    pathWeight step W n (Fin.cons q w : Fin (m+1) → Fin Q) =
      W n q * pathWeight step W (step n q) w := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, List.take_zero, List.foldl_nil, Fin.cons_zero,
    Fin.val_succ, List.finRange_succ, List.take_succ_cons, List.foldl_cons, ← List.map_take,
    List.foldl_map, Fin.cons_succ]

theorem pathBound (Q m n : ℕ) (step : ℕ → Fin Q → ℕ) (W : ℕ → Fin Q → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hW : ∀ s q, 0 ≤ W s q) (hs : ∀ s, ∑ q, W s q ≤ K) :
    (∑ w : Fin m → Fin Q, pathWeight step W n w) ≤ K^m := by
  induction m generalizing n with
  | zero => simp [pathWeight]
  | succ m ih =>
    let e := Fin.consEquiv (n := m) (fun _ => Fin Q)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    change (∑ q : Fin Q, ∑ w : Fin m → Fin Q,
      pathWeight step W n (Fin.cons q w : Fin (m+1) → Fin Q)) ≤ _
    simp_rw [path_cons, ← Finset.mul_sum]
    calc
      _ ≤ ∑ q : Fin Q, W n q * K^m :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ih (step n q)) (hW n q)
      _ = (∑ q, W n q) * K^m := by rw [Finset.sum_mul]
      _ ≤ K * K^m := mul_le_mul_of_nonneg_right (hs n) (pow_nonneg hK _)
      _ = K^(m+1) := (pow_succ' K m).symm

theorem pathBoundAny (Q m n : ℕ) (step : ℕ → Fin Q → ℕ) (W : ℕ → Fin Q → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hW : ∀ s q, 0 ≤ W s q) (hs : ∀ s, ∑ q, W s q ≤ K)
    : ∀ ft : Fintype (Fin m → Fin Q),
    (@Finset.univ (Fin m → Fin Q) ft).sum (pathWeight step W n) ≤ K^m := by
  let std : Fintype (Fin m → Fin Q) := inferInstance
  intro ft
  rw [Subsingleton.elim ft std]
  exact pathBound Q m n step W K hK hW hs

end WitnessForest

theorem Conjectures.Goldbach.Ms05IndependentLineTurnForestAndSuffixBound : (letI := Classical.propDecidable;
(∀ (d m r : ℕ) (p_base dir : Fin m → Fin d → ℂ)
   (L_idx : Fin r → Fin m) (P_pt : Fin r → Fin d → ℂ)
   (hr : 0 < r),
  2 ≤ r →
  LinearIndependent ℂ dir →
  Function.Injective L_idx →
  (∀ s : Fin r,
    let s_prev : Fin r := ⟨(s.val + r - 1) % r, Nat.mod_lt _ hr⟩
    P_pt s ≠ P_pt s_prev ∧
    (∃ t1 : ℂ, P_pt s_prev = p_base (L_idx s) + t1 • dir (L_idx s)) ∧
    (∃ t2 : ℂ, P_pt s = p_base (L_idx s) + t2 • dir (L_idx s))) →
  False) ∧
(∀ (Q_card m n0 : ℕ) (step : ℕ → Fin Q_card → ℕ)
   (W : ℕ → Fin Q_card → ℝ) (K : ℝ),
  0 ≤ K →
  (∀ (n : ℕ) (q : Fin Q_card), 0 ≤ W n q) →
  (∀ n : ℕ, (Finset.univ : Finset (Fin Q_card)).sum (fun q => W n q) ≤ K) →
  ((Finset.univ : Finset (Fin m → Fin Q_card)).sum (fun w =>
    let st : ℕ → ℕ := fun t =>
      ((List.finRange m).take t).foldl (fun s idx => step s (w idx)) n0
    (Finset.univ : Finset (Fin m)).prod (fun t => W (st t.val) (w t)))) ≤ K ^ m)) := by
  refine ⟨WitnessForest.noPolygon, ?_⟩
  intro Q m n step W K hK hW hs
  exact WitnessForest.pathBoundAny Q m n step W K hK hW hs _
