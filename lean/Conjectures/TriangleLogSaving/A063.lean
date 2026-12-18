import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace A063Aux

lemma abel_Icc (N : ℕ) (w a : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, w k * a k =
      (if N = 0 then 0 else w N * (∑ j ∈ Finset.Ioc 0 N, a j)) -
        ∑ k ∈ Finset.Icc 1 (N - 1), (w (k + 1) - w k) * (∑ j ∈ Finset.Ioc 0 k, a j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hne_n : n ≠ 0 := hn.ne'
      have hne_s : n + 1 ≠ 0 := Nat.succ_ne_zero n
      have hIcc_s : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_s : n + 1 ∉ Finset.Icc 1 n := by simp
      have hIcc_prev : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_prev : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
      have hIoc_s : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot_Ioc : n + 1 ∉ Finset.Ioc 0 n := by simp
      rw [hIcc_s, Finset.sum_insert hnot_s, ih]
      simp only [hne_n, hne_s, ↓reduceIte, Nat.add_sub_cancel]
      rw [hIcc_prev, Finset.sum_insert hnot_prev, hIoc_s, Finset.sum_insert hnot_Ioc]
      ring

lemma cauchy_schwarz_fin (M : ℕ) (u v : Fin M → ℝ) :
    (∑ i : Fin M, u i * v i) ^ 2 ≤ (∑ i : Fin M, u i ^ 2) * (∑ i : Fin M, v i ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i : Fin M, ∑ j : Fin M, (u i * v j - u j * v i) ^ 2) =
      2 * ((∑ i : Fin M, u i ^ 2) * (∑ j : Fin M, v j ^ 2) - (∑ i : Fin M, u i * v i) ^ 2) := by
    have h1 : (∑ i : Fin M, ∑ j : Fin M, (u i * v j - u j * v i) ^ 2) =
        (∑ i : Fin M, ∑ j : Fin M, u i ^ 2 * v j ^ 2) -
        2 * (∑ i : Fin M, ∑ j : Fin M, (u i * v i) * (u j * v j)) +
        (∑ i : Fin M, ∑ j : Fin M, u j ^ 2 * v i ^ 2) := by
      have h2 : (∑ i : Fin M, ∑ j : Fin M, (u i * v j - u j * v i) ^ 2) =
          ∑ i : Fin M, ∑ j : Fin M, (u i ^ 2 * v j ^ 2 - 2 * ((u i * v i) * (u j * v j)) + u j ^ 2 * v i ^ 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ha : (∑ i : Fin M, ∑ j : Fin M, u i ^ 2 * v j ^ 2) =
        (∑ i : Fin M, u i ^ 2) * (∑ j : Fin M, v j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have hb : (∑ i : Fin M, ∑ j : Fin M, u j ^ 2 * v i ^ 2) =
        (∑ i : Fin M, u i ^ 2) * (∑ j : Fin M, v j ^ 2) := by
      rw [Finset.sum_comm, ha]
    have hc : (∑ i : Fin M, ∑ j : Fin M, (u i * v i) * (u j * v j)) =
        (∑ i : Fin M, u i * v i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [h1, ha, hb, hc]
    ring
  linarith

def tentVal (h t : ℕ) : ℕ :=
  if t < h then t + 1 else if t < 2 * h then 2 * h - 1 - t else 0

lemma tentVal_le (h t : ℕ) : tentVal h t ≤ h := by
  unfold tentVal
  by_cases h1 : t < h
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t < 2 * h
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega

lemma tentVal_diff (h t : ℕ) : |(tentVal h t : ℝ) - (tentVal h (t + 1) : ℝ)| ≤ 1 := by
  have hbound : ∀ a b : ℕ, a ≤ b + 1 → b ≤ a + 1 → |(a : ℝ) - (b : ℝ)| ≤ 1 := by
    intro a b h1 h2
    have h1' : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast h1
    have h2' : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  apply hbound
  · unfold tentVal
    by_cases h1 : t < h <;> by_cases h2 : t + 1 < h <;>
      by_cases h3 : t < 2 * h <;> by_cases h4 : t + 1 < 2 * h <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega
  · unfold tentVal
    by_cases h1 : t < h <;> by_cases h2 : t + 1 < h <;>
      by_cases h3 : t < 2 * h <;> by_cases h4 : t + 1 < 2 * h <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega

lemma tent_card (N h k : ℕ) (hk : k ≤ N) :
    ((Finset.range h ×ˢ Finset.range h).filter (fun p => p.1 + p.2 + k = N)).card =
      tentVal h (N - k) := by
  unfold tentVal
  by_cases h1 : N - k < h
  · simp only [h1, ↓reduceIte]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_ |>.trans (Finset.card_range _)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
      exact Prod.ext heq (by omega)
    · intro a ha
      simp only [Finset.mem_range] at ha
      refine ⟨(a, N - k - a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : N - k < 2 * h
    · simp only [h2, ↓reduceIte]
      have hcard : (Finset.Ico (N - k + 1 - h) h).card = 2 * h - 1 - (N - k) := by
        rw [Nat.card_Ico]; omega
      refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).trans hcard
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        exact Prod.ext heq (by omega)
      · intro a ha
        simp only [Finset.mem_Ico] at ha
        refine ⟨(a, N - k - a), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · simp only [h2, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      omega

end A063Aux

theorem Conjectures.TriangleLogSaving.A063 : (∀ (C0 : ℝ), 0 < C0 →
  (∀ (N h : ℕ) (sing : ℕ → ℝ),
    2 ≤ N → 1 ≤ h → 2 * h ≤ N →
    (∀ a b : ℕ, a ≤ b → b ≤ N →
      |∑ k ∈ Finset.Ioc a b, (sing k - 1)| ≤ C0 * Real.log (2 * (N : ℝ))) →
    let gh : ℕ → ℝ := fun k =>
      (((Finset.range h ×ˢ Finset.range h).filter (fun p => p.1 + p.2 + k = N)).card : ℝ) / (2 * (h : ℝ))
    |∑ k ∈ Finset.Icc 1 N, gh k * ((k : ℝ) - 1) * (sing k - 1)|
      ≤ 4 * C0 * (N : ℝ) * Real.log (2 * (N : ℝ))) ∧
  (∀ (M : ℕ) (D : Fin M → ℂ) (B : ℝ), 0 ≤ B →
    (Real.sqrt (∑ i : Fin M, ‖D i‖ ^ 2) ≤ B ↔
      ∀ b : Fin M → ℂ, (∑ i : Fin M, ‖b i‖ ^ 2) ≤ 1 →
        ‖∑ i : Fin M, b i * D i‖ ≤ B))) := by
  intro C0 hC0
  constructor
  · intro N h sing hN hh h2h hsing gh
    let c : ℕ → ℕ := fun k =>
      ((Finset.range h ×ˢ Finset.range h).filter (fun p => p.1 + p.2 + k = N)).card
    have hc_le : ∀ k : ℕ, k ≤ N → c k ≤ h := by
      intro k hk
      dsimp only [c]
      rw [A063Aux.tent_card N h k hk]
      exact A063Aux.tentVal_le h (N - k)
    have hc_diff : ∀ k : ℕ, k + 1 ≤ N → |((c (k + 1) : ℝ)) - (c k : ℝ)| ≤ 1 := by
      intro k hk
      dsimp only [c]
      rw [A063Aux.tent_card N h (k + 1) hk, A063Aux.tent_card N h k (by omega)]
      have ht : N - k = (N - (k + 1)) + 1 := by omega
      rw [ht]
      exact A063Aux.tentVal_diff h (N - (k + 1))
    have hc_zero : ∀ k : ℕ, k + 2 * h ≤ N → c k = 0 := by
      intro k hk
      dsimp only [c]
      rw [A063Aux.tent_card N h k (by omega)]
      unfold A063Aux.tentVal
      have h1 : ¬ (N - k < h) := by omega
      have h2 : ¬ (N - k < 2 * h) := by omega
      simp only [h1, h2, ↓reduceIte]
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hgh_nn : ∀ k : ℕ, 0 ≤ gh k := fun k => by dsimp only [gh]; positivity
    have hgh_le : ∀ k : ℕ, k ≤ N → gh k ≤ 1 / 2 := by
      intro k hk
      dsimp only [gh]
      have hck : (c k : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr (hc_le k hk)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hgh_diff : ∀ k : ℕ, k + 1 ≤ N → |gh (k + 1) - gh k| ≤ 1 / (2 * (h : ℝ)) := by
      intro k hk
      dsimp only [gh]
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (h : ℝ))]
      exact div_le_div_of_nonneg_right (hc_diff k hk) (by positivity)
    let w : ℕ → ℝ := fun k => gh k * ((k : ℝ) - 1)
    let S : ℕ → ℝ := fun m => ∑ j ∈ Finset.Ioc 0 m, (sing j - 1)
    let L : ℝ := C0 * Real.log (2 * (N : ℝ))
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hL_nn : 0 ≤ L := by positivity
    have hS_bd : ∀ k : ℕ, k ≤ N → |S k| ≤ L := fun k hk => hsing 0 k (Nat.zero_le k) hk
    have habel := A063Aux.abel_Icc N w (fun k => sing k - 1)
    have hN_ne : N ≠ 0 := by omega
    simp only [hN_ne, ↓reduceIte] at habel
    have hsum_eq : (∑ k ∈ Finset.Icc 1 N, gh k * ((k : ℝ) - 1) * (sing k - 1)) =
        w N * S N - ∑ k ∈ Finset.Icc 1 (N - 1), (w (k + 1) - w k) * S k := habel
    rw [hsum_eq]
    have hstep1 : |w N * S N - ∑ k ∈ Finset.Icc 1 (N - 1), (w (k + 1) - w k) * S k| ≤
        (|w N| + ∑ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k|) * L := by
      calc |w N * S N - ∑ k ∈ Finset.Icc 1 (N - 1), (w (k + 1) - w k) * S k|
          ≤ |w N * S N| + |∑ k ∈ Finset.Icc 1 (N - 1), (w (k + 1) - w k) * S k| :=
            abs_sub _ _
        _ ≤ |w N| * |S N| + ∑ k ∈ Finset.Icc 1 (N - 1), |(w (k + 1) - w k) * S k| := by
            rw [abs_mul]
            exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ |w N| * L + ∑ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k| * L := by
            refine add_le_add (mul_le_mul_of_nonneg_left (hS_bd N le_rfl) (abs_nonneg _))
              (Finset.sum_le_sum fun k hk => ?_)
            rw [abs_mul]
            have hkN : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
            exact mul_le_mul_of_nonneg_left (hS_bd k hkN) (abs_nonneg _)
        _ = (|w N| + ∑ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k|) * L := by
            rw [← Finset.sum_mul]; ring
    have hwN : |w N| ≤ (N : ℝ) / 2 := by
      have h1 : 0 ≤ w N := by
        dsimp only [w]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        exact mul_nonneg (hgh_nn N) (by linarith)
      rw [abs_of_nonneg h1]
      dsimp only [w]
      have h2 := hgh_le N le_rfl
      have h3 : (N : ℝ) - 1 ≤ (N : ℝ) := by linarith
      have h4 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      nlinarith
    let Ihi := Finset.Icc (N + 1 - 2 * h) (N - 1)
    have hdiff_zero : ∀ k ∈ Finset.Icc 1 (N - 1), k ∉ Ihi → |w (k + 1) - w k| = 0 := by
      intro k hk hnot
      simp only [Finset.mem_Icc, Ihi] at hk hnot
      have hk1 : k + 2 * h ≤ N := by omega
      have hck : c k = 0 := hc_zero k hk1
      have hck1 : c (k + 1) = 0 := by
        by_cases hlt : k + 1 + 2 * h ≤ N
        · exact hc_zero (k + 1) hlt
        · dsimp only [c]
          rw [A063Aux.tent_card N h (k + 1) (by omega)]
          unfold A063Aux.tentVal
          by_cases h1 : N - (k + 1) < h
          · simp only [h1, ↓reduceIte]; omega
          · simp only [h1, ↓reduceIte]
            by_cases h2 : N - (k + 1) < 2 * h
            · simp only [h2, ↓reduceIte]; omega
            · simp only [h2, ↓reduceIte]
      have hgk : gh k = 0 := by dsimp only [gh]; change (c k : ℝ) / _ = 0; rw [hck]; simp
      have hgk1 : gh (k + 1) = 0 := by dsimp only [gh]; change (c (k + 1) : ℝ) / _ = 0; rw [hck1]; simp
      dsimp only [w]
      rw [hgk, hgk1]; simp
    have hdiff_pt : ∀ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k| ≤ (N : ℝ) / (2 * (h : ℝ)) + 1 / 2 := by
      intro k hk
      have hk_le : k + 1 ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
      have hrew : w (k + 1) - w k = (gh (k + 1) - gh k) * (k : ℝ) + gh k := by
        dsimp only [w]; push_cast; ring
      rw [hrew]
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k ≤ N)
      have h1 : |(gh (k + 1) - gh k) * (k : ℝ)| ≤ (N : ℝ) / (2 * (h : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (a := (k : ℝ)) (Nat.cast_nonneg k)]
        calc |gh (k + 1) - gh k| * (k : ℝ)
            ≤ (1 / (2 * (h : ℝ))) * (N : ℝ) :=
              mul_le_mul (hgh_diff k hk_le) hkN (Nat.cast_nonneg k) (by positivity)
          _ = (N : ℝ) / (2 * (h : ℝ)) := by ring
      have h2 : |gh k| ≤ 1 / 2 := by
        rw [abs_of_nonneg (hgh_nn k)]; exact hgh_le k (by omega)
      calc |(gh (k + 1) - gh k) * (k : ℝ) + gh k|
          ≤ |(gh (k + 1) - gh k) * (k : ℝ)| + |gh k| := abs_add_le _ _
        _ ≤ (N : ℝ) / (2 * (h : ℝ)) + 1 / 2 := add_le_add h1 h2
    have hsum_tv : (∑ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k|) ≤ 2 * (N : ℝ) := by
      have hsplit : (∑ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k|) =
          ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi), |w (k + 1) - w k| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases hm : k ∈ Ihi
        · simp [hm]
        · simp [hm, hdiff_zero k hk hm]
      rw [hsplit]
      have hcard : (((Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi)).card : ℝ) ≤ 2 * (h : ℝ) := by
        have hsub : (Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi) ⊆ Ihi := by
          intro x hx; exact (Finset.mem_filter.mp hx).2
        have hc : ((Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi)).card ≤ 2 * h := by
          calc ((Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi)).card
              ≤ Ihi.card := Finset.card_le_card hsub
            _ = (N - 1) + 1 - (N + 1 - 2 * h) := Nat.card_Icc _ _
            _ ≤ 2 * h := by omega
        exact_mod_cast hc
      calc ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi), |w (k + 1) - w k|
          ≤ ∑ _k ∈ (Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi), ((N : ℝ) / (2 * (h : ℝ)) + 1 / 2) :=
            Finset.sum_le_sum fun k hk => hdiff_pt k (Finset.mem_filter.mp hk).1
        _ = (((Finset.Icc 1 (N - 1)).filter (fun k => k ∈ Ihi)).card : ℝ) * ((N : ℝ) / (2 * (h : ℝ)) + 1 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (h : ℝ)) * ((N : ℝ) / (2 * (h : ℝ)) + 1 / 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N : ℝ) + (h : ℝ) := by field_simp [hh_pos.ne']
        _ ≤ 2 * (N : ℝ) := by
            have : (2 * (h : ℝ)) ≤ (N : ℝ) := by exact_mod_cast h2h
            linarith
    calc |w N * S N - ∑ k ∈ Finset.Icc 1 (N - 1), (w (k + 1) - w k) * S k|
        ≤ (|w N| + ∑ k ∈ Finset.Icc 1 (N - 1), |w (k + 1) - w k|) * L := hstep1
      _ ≤ (4 * (N : ℝ)) * L := by
          apply mul_le_mul_of_nonneg_right _ hL_nn
          linarith
      _ = 4 * C0 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by dsimp only [L]; ring
  · intro M D B hB
    constructor
    · intro hD b hb
      have hcs := A063Aux.cauchy_schwarz_fin M (fun i => ‖b i‖) (fun i => ‖D i‖)
      have hS_nn : 0 ≤ ∑ i : Fin M, ‖D i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have htri : ‖∑ i : Fin M, b i * D i‖ ≤ ∑ i : Fin M, ‖b i‖ * ‖D i‖ := by
        calc ‖∑ i : Fin M, b i * D i‖
            ≤ ∑ i : Fin M, ‖b i * D i‖ := norm_sum_le _ _
          _ = ∑ i : Fin M, ‖b i‖ * ‖D i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
      have hsq : (∑ i : Fin M, ‖b i‖ * ‖D i‖) ^ 2 ≤ B ^ 2 := by
        have h1 : (∑ i : Fin M, ‖b i‖ ^ 2) * (∑ i : Fin M, ‖D i‖ ^ 2) ≤ ∑ i : Fin M, ‖D i‖ ^ 2 := by
          nlinarith
        have h2 : ∑ i : Fin M, ‖D i‖ ^ 2 ≤ B ^ 2 := by
          calc ∑ i : Fin M, ‖D i‖ ^ 2 = (Real.sqrt (∑ i : Fin M, ‖D i‖ ^ 2)) ^ 2 :=
                (Real.sq_sqrt hS_nn).symm
            _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hD 2
        linarith
      have hsum_nn : 0 ≤ ∑ i : Fin M, ‖b i‖ * ‖D i‖ :=
        Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hle : ∑ i : Fin M, ‖b i‖ * ‖D i‖ ≤ B := by nlinarith
      linarith
    · intro hall
      let S : ℝ := ∑ i : Fin M, ‖D i‖ ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
      let r : ℝ := Real.sqrt S
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg S
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · change r ≤ B; rw [← hr0]; exact hB
      · have hS_eq : r ^ 2 = S := Real.sq_sqrt hS_nn
        let b : Fin M → ℂ := fun i => starRingEnd ℂ (D i) / (r : ℂ)
        have hb : (∑ i : Fin M, ‖b i‖ ^ 2) ≤ 1 := by
          have heq : (∑ i : Fin M, ‖b i‖ ^ 2) = S / r ^ 2 := by
            have h1 : (∑ i : Fin M, ‖b i‖ ^ 2) = ∑ i : Fin M, ‖D i‖ ^ 2 / r ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [b]
              rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hr_pos, div_pow]
            rw [h1]
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
            rfl
          rw [heq, hS_eq, div_self (by rw [← hS_eq]; exact pow_ne_zero 2 hr_pos.ne')]
        have hval : (∑ i : Fin M, b i * D i) = (r : ℂ) := by
          have h1 : (∑ i : Fin M, b i * D i) =
              (∑ i : Fin M, ((‖D i‖ ^ 2 : ℝ) : ℂ)) / (r : ℂ) := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [b]
            rw [div_eq_mul_inv, mul_right_comm, Complex.conj_mul', Complex.ofReal_pow]
          rw [h1, ← Complex.ofReal_sum]
          have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          rw [div_eq_iff hr_ne, ← Complex.ofReal_mul, ← sq, hS_eq]
        have hle := hall b hb
        rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hle
        exact hle
