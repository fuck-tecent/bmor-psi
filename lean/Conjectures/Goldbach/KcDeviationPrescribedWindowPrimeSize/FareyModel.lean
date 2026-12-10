import Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize.DlpKernel

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcPWPS

-- =========================================================================
-- Section 3: Farey models M1, M1Low, M1Hi and L^1 / local 1/H bounds
-- =========================================================================

def M1Base (X Q : ℕ) (pred : ℕ → Bool) (α : ℝ) : ℂ :=
  ((fareyArcs Q).map fun t =>
    if pred t.2.1 then
      (Set.Ico t.2.2.1 t.2.2.2).indicator
        (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
          vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) α
    else 0).sum

def M1Per (X Q : ℕ) (pred : ℕ → Bool) (α : ℝ) : ℂ :=
  M1Base X Q pred (α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ))

def M1 (X Q : ℕ) (α : ℝ) : ℂ := M1Per X Q (fun _ => true) α
def M1Low (X Q Q0 : ℕ) (α : ℝ) : ℂ := M1Per X Q (fun r => decide (r ≤ Q0)) α
def M1Hi (X Q Q0 : ℕ) (α : ℝ) : ℂ := M1Per X Q (fun r => decide (Q0 < r)) α

lemma M1_eq_low_add_hi (X Q Q0 : ℕ) (α : ℝ) :
    M1 X Q α = M1Low X Q Q0 α + M1Hi X Q Q0 α := by
  unfold M1 M1Low M1Hi M1Per M1Base
  set x : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
  have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
      (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum =
      (L.map fun t => if decide (t.2.1 ≤ Q0) then (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x else 0).sum +
      (L.map fun t => if decide (Q0 < t.2.1) then (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hle : t.2.1 ≤ Q0
      · have hgt : ¬ (Q0 < t.2.1) := by omega
        simp [hle, hgt]; ring
      · have hgt : Q0 < t.2.1 := by omega
        simp [hle, hgt]; ring
  simpa using haux (fareyArcs Q)

lemma M1Per_periodic (X Q : ℕ) (pred : ℕ → Bool) : Function.Periodic (M1Per X Q pred) 1 := by
  intro α
  unfold M1Per
  have hfl : ⌊α + 1 + 1 / ((Q : ℝ) + 1)⌋ = ⌊α + 1 / ((Q : ℝ) + 1)⌋ + 1 := by
    rw [show α + 1 + 1 / ((Q : ℝ) + 1) = (α + 1 / ((Q : ℝ) + 1)) + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]
  rw [hfl]; push_cast; ring_nf

lemma M1Per_eq_base {X Q : ℕ} (pred : ℕ → Bool) {α : ℝ}
    (hlo : -(1 / ((Q : ℝ) + 1)) ≤ α) (hhi : α < 1 - 1 / ((Q : ℝ) + 1)) :
    M1Per X Q pred α = M1Base X Q pred α := by
  unfold M1Per
  have hfl : ⌊α + 1 / ((Q : ℝ) + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp

lemma measurable_M1Per (X Q : ℕ) (pred : ℕ → Bool) : Measurable (M1Per X Q pred) := by
  unfold M1Per M1Base
  have hbase : Measurable (fun x : ℝ => ((fareyArcs Q).map fun t =>
      if pred t.2.1 then (Set.Ico t.2.2.1 t.2.2.2).indicator
        (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
          vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x else 0).sum) := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), Measurable (fun x : ℝ => (L.map fun t =>
        if pred t.2.1 then (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x else 0).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Measurable.add ?_ ih
        cases h : pred t.2.1
        · simp
        · simp only [↓reduceIte]
          exact ((continuous_const.mul ((continuous_vSum X).comp (continuous_id.sub continuous_const))).measurable.indicator
            measurableSet_Ico)
    exact haux (fareyArcs Q)
  have harg : Measurable (fun α : ℝ => α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)) :=
    measurable_id.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp (measurable_id.add_const _)))
  exact hbase.comp harg

lemma M1Base_eq_on_arc {X Q : ℕ} (hQ : 1 ≤ Q) (pred : ℕ → Bool)
    {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q) {α : ℝ} (hα : α ∈ Set.Ico t.2.2.1 t.2.2.2) :
    M1Base X Q pred α =
      if pred t.2.1 then
        (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
          vSum X (α - (t.1 : ℝ) / (t.2.1 : ℝ))
      else 0 := by
  have hp := fareyArcs_props hQ
  have hord : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
      L.IsChain (fun a b => a.2.2.2 = b.2.2.1) →
      (∀ u ∈ L, u.2.2.1 < u.2.2.2) →
      ∀ u ∈ L, α ∈ Set.Ico u.2.2.1 u.2.2.2 →
      (L.map fun s => if pred s.2.1 then (Set.Ico s.2.2.1 s.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius s.2.1 : ℝ) / (Nat.totient s.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (s.1 : ℝ) / (s.2.1 : ℝ))) α else 0).sum =
      if pred u.2.1 then
        (((ArithmeticFunction.moebius u.2.1 : ℝ) / (Nat.totient u.2.1 : ℝ) : ℝ) : ℂ) *
          vSum X (α - (u.1 : ℝ) / (u.2.1 : ℝ))
      else 0 := by
    intro L
    induction L with
    | nil => intro _ _ _ hu; simp at hu
    | cons a as ih =>
      intro hch hlt u hu hαu
      have hpw : (a :: as).Pairwise (fun x y => x.2.2.2 ≤ y.2.2.1) := by
        have hchain_pw : ∀ M : List (ℕ × ℕ × ℝ × ℝ),
            M.IsChain (fun x y => x.2.2.2 ≤ y.2.2.1) →
            (∀ u ∈ M, u.2.2.1 ≤ u.2.2.2) →
            M.Pairwise (fun x y => x.2.2.2 ≤ y.2.2.1) := by
          intro M
          induction M with
          | nil => intro _ _; simp
          | cons x xs ihxs =>
            intro hc hl
            cases xs with
            | nil => simp
            | cons y ys =>
              have h1 := List.isChain_cons_cons.mp hc
              have hpw_tail := ihxs h1.2 (fun z hz => hl z (List.mem_cons_of_mem _ hz))
              rw [List.pairwise_cons] at hpw_tail ⊢
              refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw_tail⟩
              rcases List.mem_cons.mp hz with rfl | hzy
              · exact h1.1
              · exact h1.1.trans ((hl y (List.mem_cons_of_mem _ List.mem_cons_self)).trans (hpw_tail.1 z hzy))
        exact hchain_pw (a :: as) (hch.imp fun _ _ h => le_of_eq h) (fun w hw => (hlt w hw).le)
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | hu_as
      · have hrest : (as.map fun s => if pred s.2.1 then (Set.Ico s.2.2.1 s.2.2.2).indicator
            (fun y => (((ArithmeticFunction.moebius s.2.1 : ℝ) / (Nat.totient s.2.1 : ℝ) : ℝ) : ℂ) *
              vSum X (y - (s.1 : ℝ) / (s.2.1 : ℝ))) α else 0).sum = 0 := by
          have hall : ∀ s ∈ as, α ∉ Set.Ico s.2.2.1 s.2.2.2 := fun s hs hm => by
            have hle := (List.pairwise_cons.mp hpw).1 s hs
            linarith [hαu.2, hm.1]
          have hzero_list : ∀ bs : List (ℕ × ℕ × ℝ × ℝ), (∀ s ∈ bs, α ∉ Set.Ico s.2.2.1 s.2.2.2) →
              (bs.map fun s => if pred s.2.1 then (Set.Ico s.2.2.1 s.2.2.2).indicator
                (fun y => (((ArithmeticFunction.moebius s.2.1 : ℝ) / (Nat.totient s.2.1 : ℝ) : ℝ) : ℂ) *
                  vSum X (y - (s.1 : ℝ) / (s.2.1 : ℝ))) α else 0).sum = 0 := by
            intro bs
            induction bs with
            | nil => intro _; simp
            | cons s ss ihs =>
              intro hb
              simp only [List.map_cons, List.sum_cons]
              have h0 : (if pred s.2.1 then (Set.Ico s.2.2.1 s.2.2.2).indicator
                  (fun y => (((ArithmeticFunction.moebius s.2.1 : ℝ) / (Nat.totient s.2.1 : ℝ) : ℝ) : ℂ) *
                    vSum X (y - (s.1 : ℝ) / (s.2.1 : ℝ))) α else 0) = 0 := by
                split_ifs
                · exact Set.indicator_of_notMem (hb s List.mem_cons_self) _
                · rfl
              rw [h0, zero_add, ihs (fun w hw => hb w (List.mem_cons_of_mem _ hw))]
          exact hzero_list as hall
        rw [hrest, add_zero]
        split_ifs
        · exact Set.indicator_of_mem hαu _
        · rfl
      · have hna : α ∉ Set.Ico a.2.2.1 a.2.2.2 := fun hm => by
          have hle := (List.pairwise_cons.mp hpw).1 u hu_as
          linarith [hm.2, hαu.1]
        have ha0 : (if pred a.2.1 then (Set.Ico a.2.2.1 a.2.2.2).indicator
            (fun y => (((ArithmeticFunction.moebius a.2.1 : ℝ) / (Nat.totient a.2.1 : ℝ) : ℝ) : ℂ) *
              vSum X (y - (a.1 : ℝ) / (a.2.1 : ℝ))) α else 0) = 0 := by
          split_ifs
          · exact Set.indicator_of_notMem hna _
          · rfl
        have hch_as : as.IsChain (fun x y => x.2.2.2 = y.2.2.1) := by
          cases as with
          | nil => simp
          | cons b bs => exact (List.isChain_cons_cons.mp hch).2
        rw [ha0, zero_add]
        exact ih hch_as (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) u hu_as hαu
  refine hord (fareyArcs Q) hp.chain (fun u hu => ?_) t ht hα
  have hv := hp.valid u hu
  have hrpos : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hv.1
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have h1 : (0 : ℝ) < 1 / (2 * (u.2.1 : ℝ) * (Q : ℝ)) := by positivity
  linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]

lemma norm_M1Per_le_const (X Q : ℕ) (pred : ℕ → Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖M1Per X Q pred α‖ ≤ B := by
  refine ⟨((fareyArcs Q).length : ℝ) * (X : ℝ), by positivity, fun α => ?_⟩
  unfold M1Per M1Base
  set x : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
  have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
      ‖(L.map fun t => if pred t.2.1 then (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x else 0).sum‖ ≤ (L.length : ℝ) * (X : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ht_le : ‖if pred t.2.1 then (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x else 0‖ ≤ (X : ℝ) := by
        split_ifs
        · by_cases hx : x ∈ Set.Ico t.2.2.1 t.2.2.2
          · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
            have hμ : |(ArithmeticFunction.moebius t.2.1 : ℝ)| ≤ 1 := by
              by_cases hsq : Squarefree t.2.1
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
                rw [abs_pow, abs_neg, abs_one, one_pow]
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
            have hdiv : |(ArithmeticFunction.moebius t.2.1 : ℝ)| / |(Nat.totient t.2.1 : ℝ)| ≤ 1 := by
              by_cases h0 : t.2.1 = 0
              · simp [h0]
              · have htot1 : (1 : ℝ) ≤ (Nat.totient t.2.1 : ℝ) := by
                  exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero h0)
                rw [abs_of_pos (by linarith : (0 : ℝ) < (Nat.totient t.2.1 : ℝ)), div_le_one (by linarith)]
                linarith
            calc _ ≤ 1 * (X : ℝ) := mul_le_mul hdiv (norm_vSum_le_X X _) (norm_nonneg _) zero_le_one
              _ = (X : ℝ) := one_mul _
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg X
        · rw [norm_zero]; exact Nat.cast_nonneg X
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ (X : ℝ) + (ts.length : ℝ) * (X : ℝ) := by linarith
        _ = ((ts.length : ℝ) + 1) * (X : ℝ) := by ring
  exact haux (fareyArcs Q)

lemma P_L2_le {X : ℕ} (hX : 2 ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖P X α‖ ^ 2 ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hparseval : ∫ α in (0 : ℝ)..1, ‖P X α‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n) ^ 2 := by
    have hC : (((∫ α in (0 : ℝ)..1, ‖P X α‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 X, (((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      have hpt : ∀ α : ℝ, ((‖P X α‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
            (((tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁) *
              (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) : ℝ) : ℂ) *
              e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := by
        intro α
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        unfold P
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← e_neg]
        have hex : e ((n₁ : ℝ) * α) * e (-((n₂ : ℝ) * α)) = e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := by
          rw [← e_add]; congr 1; push_cast; ring
        simp only [Complex.ofReal_mul]
        rw [← hex]; ring
      simp_rw [hpt]
      have hint2 : ∀ n₁ n₂ : ℕ, IntervalIntegrable
          (fun α : ℝ => (((tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁) *
            (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) : ℝ) : ℂ) *
            e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α)) volume 0 1 := fun _ _ =>
        (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ =>
        intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint2 n₁ n₂]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint2 n₁ n₂]
      simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
      rw [Finset.sum_eq_single n₁]
      · simp [sq]
      · intro n₂ _ hne; rw [if_neg (by omega), mul_zero]
      · intro hnot; exact absurd hn₁ hnot
    have hre := congrArg Complex.re hC
    simpa [Complex.re_sum, ← Complex.ofReal_mul, ← Complex.ofReal_pow] using hre
  rw [hparseval]
  calc ∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := Finset.mem_Icc.mp hn
        have hLnn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have htw : tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n :=
          (mul_le_mul_of_nonneg_right (tentW_le_one _) hLnn).trans_eq (one_mul _)
        have hLle : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
          (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
            (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2))
        rw [sq]
        exact mul_le_mul htw (htw.trans hLle) (mul_nonneg (tentW_nonneg _) hLnn) hLnn
    _ = (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) * Real.log (X : ℝ) := (Finset.sum_mul ..).symm
    _ ≤ (6 * (X : ℝ)) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right (chebyshev_psi_le X) hlogX_nn
    _ = 6 * (X : ℝ) * Real.log (X : ℝ) := by ring

lemma M1Per_L2_le {X Q : ℕ} (hQ : 2 ≤ Q) (pred : ℕ → Bool) :
    ∫ α in (0 : ℝ)..1, ‖M1Per X Q pred α‖ ^ 2 ≤ 12 * (X : ℝ) * Real.log (Q : ℝ) := by
  have hQ1 : 1 ≤ Q := by omega
  have hp := fareyArcs_props hQ1
  obtain ⟨BM, hBM_nn, hBM⟩ := norm_M1Per_le_const X Q pred
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun α => ‖M1Per X Q pred α‖ ^ 2) volume a b := fun a b =>
    (intervalIntegrable_const (c := BM ^ 2)).mono_fun'
      ((measurable_M1Per X Q pred).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBM α) 2)
  have hper : Function.Periodic (fun α : ℝ => ‖M1Per X Q pred α‖ ^ 2) 1 := fun α => by
    dsimp only; rw [M1Per_periodic]
  have hsh : ∫ α in (0 : ℝ)..1, ‖M1Per X Q pred α‖ ^ 2 =
      ∫ α in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖M1Per X Q pred α‖ ^ 2 := by
    have h1 := hper.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
    have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
    rw [zero_add, htop] at h1; exact h1
  rw [hsh, integral_eq_list_sum_of_chain (fun α => ‖M1Per X Q pred α‖ ^ 2) (fareyArcs Q)
    (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1)) (fun t _ => hint_all _ _)
    hp.nonempty hp.head_left hp.last_right hp.chain]
  have harc_le : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖M1Per X Q pred α‖ ^ 2 ≤
        ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ) := by
    intro t ht
    have htv := hp.valid t ht
    have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    have hle : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by positivity
      linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]
    have hcongr : ∫ α in t.2.2.1..t.2.2.2, ‖M1Per X Q pred α‖ ^ 2 =
        ∫ α in t.2.2.1..t.2.2.2,
          ‖if pred t.2.1 then (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (α - (t.1 : ℝ) / (t.2.1 : ℝ)) else 0‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
      filter_upwards [hne] with α hne' hα
      rw [Set.uIoc_of_le hle] at hα
      have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
      have hbig1 : -(1 / ((Q : ℝ) + 1)) ≤ α := htv.2.2.2.2.2.2.2.2.1.trans hmem.1
      have hbig2 : α < 1 - 1 / ((Q : ℝ) + 1) := lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2
      rw [M1Per_eq_base pred hbig1 hbig2, M1Base_eq_on_arc hQ1 pred ht hmem]
    rw [hcongr]
    cases hpr : pred t.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero]
      positivity
    · simp only [↓reduceIte]
      have hnorm : ∀ α : ℝ,
          ‖(((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2 =
          ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            ‖vSum X (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2 := fun α => by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      simp_rw [hnorm, intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [intervalIntegral.integral_comp_sub_right (f := fun θ => ‖vSum X θ‖ ^ 2) (d := (t.1 : ℝ) / (t.2.1 : ℝ))]
      have hlen : t.2.2.2 - t.2.2.1 ≤ 1 := by linarith [htv.2.2.2.2.2.2.2.2.1, htv.2.2.2.2.2.2.2.2.2]
      have hsub : t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) + 1 := by linarith
      have hv_cont : Continuous (fun θ : ℝ => ‖vSum X θ‖ ^ 2) := (continuous_vSum X).norm.pow 2
      have hmono := intervalIntegral.integral_mono_interval (μ := volume)
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ))
        (c := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (d := (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) + 1)
        le_rfl (by linarith [hle]) hsub
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hv_cont.intervalIntegrable (μ := volume) _ _)
      have hv_per : Function.Periodic (fun θ : ℝ => ‖vSum X θ‖ ^ 2) 1 := fun θ => by
        dsimp only; unfold vSum
        have heq : ∀ n ∈ Finset.Icc 1 X, e ((n : ℝ) * (θ + 1)) = e ((n : ℝ) * θ) := fun n _ => by
          rw [mul_add, mul_one, ← Int.cast_natCast n, e_periodic]
        rw [Finset.sum_congr rfl fun n hn => by rw [heq n hn]]
      rw [hv_per.intervalIntegral_add_eq (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) 0, zero_add] at hmono
      exact hmono.trans (integral_vSum_sq_le X)
  -- Sum over fareyArcs Q via nodup_cr and mem_cr
  have hlist_le :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, ‖M1Per X Q pred α‖ ^ 2).sum ≤
      ((fareyArcs Q).map fun t =>
        ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ)).sum := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ t ∈ L, ∫ α in t.2.2.1..t.2.2.2, ‖M1Per X Q pred α‖ ^ 2 ≤
          ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ)) →
        (L.map fun t => ∫ α in t.2.2.1..t.2.2.2, ‖M1Per X Q pred α‖ ^ 2).sum ≤
        (L.map fun t =>
          ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ)).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t ts ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        have h1 := h t List.mem_cons_self
        have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
        linarith
    exact haux (fareyArcs Q) harc_le
  have hlist_eq :
      ((fareyArcs Q).map fun t =>
        ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ)).sum =
      (X : ℝ) * ∑ r ∈ Finset.Icc 1 Q,
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ) := by
    have h1 : ((fareyArcs Q).map fun t =>
          ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ)).sum =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p =>
          ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) * (X : ℝ)).sum := by
      rw [List.map_map]; rfl
    rw [h1]
    have htoF : (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p =>
          ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) * (X : ℝ)).sum =
        ∑ p ∈ ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset,
          ((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) * (X : ℝ) := by
      rw [List.sum_toFinset _ hp.nodup_cr]
    rw [htoF]
    have hset : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset =
        ((Finset.Icc 1 Q).sigma (fun r => (Finset.range r).filter (fun c => Nat.Coprime c r))).image
          (fun s => (s.2, s.1)) := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, hp.mem_cr, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨r, c⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl⟩
      · rintro ⟨⟨r', c'⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
    rw [hset, Finset.sum_image (fun a _ b _ hab => by
      have hp' := Prod.mk.inj hab; exact Sigma.ext hp'.2 (heq_of_eq hp'.1)), Finset.sum_sigma]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have htot_card : ((Finset.range r).filter (fun c => Nat.Coprime c r)).card = Nat.totient r := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext c; simp [Nat.coprime_comm]
    have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
    dsimp only
    rw [Finset.sum_const, htot_card, nsmul_eq_mul]
    field_simp [htot_ne]
  calc _ ≤ (X : ℝ) * ∑ r ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ) :=
        hlist_le.trans_eq hlist_eq
    _ ≤ (X : ℝ) * (12 * Real.log (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_mu_sq_div_totient_le hQ) (Nat.cast_nonneg X)
    _ = 12 * (X : ℝ) * Real.log (Q : ℝ) := by ring

lemma E1_L1_le {X Q : ℕ} (hQ : 2 ≤ Q) (hQX : Q ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖P X α - M1 X Q α‖ ^ 2 ≤ 36 * (X : ℝ) * Real.log (X : ℝ) := by
  have hX2 : 2 ≤ X := hQ.trans hQX
  obtain ⟨BM, _, hBM⟩ := norm_M1Per_le_const X Q (fun _ => true)
  have hP_cont := continuous_P X
  have hP_bd : ∃ BP : ℝ, ∀ α : ℝ, ‖P X α‖ ≤ BP := ⟨∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n, fun α => by
    unfold P
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
    exact (mul_le_mul_of_nonneg_right (tentW_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)⟩
  obtain ⟨BP, hBP⟩ := hP_bd
  have hiE : IntervalIntegrable (fun α => ‖P X α - M1 X Q α‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_const (c := (BP + BM) ^ 2)).mono_fun'
      ((hP_cont.measurable.sub (measurable_M1Per X Q _)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hBP α) (hBM α))) 2)
  have hiP : IntervalIntegrable (fun α => ‖P X α‖ ^ 2) volume 0 1 := (hP_cont.norm.pow 2).intervalIntegrable 0 1
  have hiM : IntervalIntegrable (fun α => ‖M1 X Q α‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_const (c := BM ^ 2)).mono_fun'
      ((measurable_M1Per X Q _).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBM α) 2)
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖P X α - M1 X Q α‖ ^ 2 ≤ 2 * ‖P X α‖ ^ 2 + 2 * ‖M1 X Q α‖ ^ 2 := fun α _ => by
    have h1 : ‖P X α - M1 X Q α‖ ≤ ‖P X α‖ + ‖M1 X Q α‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖P X α‖ - ‖M1 X Q α‖), norm_nonneg (P X α - M1 X Q α)]
  have hm := intervalIntegral.integral_mono_on zero_le_one hiE ((hiP.const_mul 2).add (hiM.const_mul 2)) hpt
  rw [intervalIntegral.integral_add (hiP.const_mul 2) (hiM.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have h1 := P_L2_le hX2
  have h2 : ∫ α in (0 : ℝ)..1, ‖M1 X Q α‖ ^ 2 ≤ 12 * (X : ℝ) * Real.log (Q : ℝ) :=
    M1Per_L2_le (X := X) hQ (fun _ => true)
  have hlog_le : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) (by exact_mod_cast hQX)
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have h2' : 12 * (X : ℝ) * Real.log (Q : ℝ) ≤ 12 * (X : ℝ) * Real.log (X : ℝ) := by nlinarith
  linarith [hm, h1, h2, h2']

/-- Generic local `1/H`-interval bound for any 1-periodic nonnegative function `f` whose integral over
each active Farey arc intersection `[v₁, v₂] ⊆ [t.2.2.1, t.2.2.2]` of length `≤ 1/H` is `≤ E_arc`. -/
lemma local_farey_bound {H Q : ℕ} (hH : 400 ≤ H) (hQ_def : Q = ⌊Real.sqrt (H : ℝ) / 4⌋₊)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    {E_arc : ℝ} (hE_nn : 0 ≤ E_arc)
    (harc : ∀ t ∈ fareyArcs Q, ∀ v₁ v₂ : ℝ, v₁ ≤ v₂ → t.2.2.1 ≤ v₁ → v₂ ≤ t.2.2.2 →
      v₂ - v₁ ≤ 1 / (H : ℝ) → ∫ θ in v₁..v₂, f θ ≤ E_arc)
    {a b : ℝ} (hab : 0 ≤ b - a) (hlen : b - a ≤ 1 / (H : ℝ)) :
    ∫ θ in a..b, f θ ≤ 4 * E_arc := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ5 : 5 ≤ Q := by rw [hQ_def]; exact Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := by rw [hQ_def]; exact Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hp := fareyArcs_props hQ1
  -- Step 1: Bound ∫_{u₁}^{u₂} f ≤ 2 * E_arc for ANY [u₁, u₂] ⊆ [-1/(Q+1), 1 - 1/(Q+1)] of length ≤ 1/H
  have hsub_bd : ∀ u₁ u₂ : ℝ, -(1 / ((Q : ℝ) + 1)) ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 - 1 / ((Q : ℝ) + 1) →
      u₂ - u₁ ≤ 1 / (H : ℝ) → ∫ θ in u₁..u₂, f θ ≤ 2 * E_arc := by
    intro u₁ u₂ hu1 hle hu2 hlen'
    have hpart : ∫ θ in u₁..u₂, f θ =
        ((fareyArcs Q).map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum := by
      have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (x₀ y₀ : ℝ),
          L ≠ [] → (∀ t, L.head? = some t → t.2.2.1 = x₀) → (∀ t, L.getLast? = some t → t.2.2.2 = y₀) →
          L.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) →
          ∫ θ in (min (max x₀ u₁) u₂)..(min (max y₀ u₁) u₂), f θ =
          (L.map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum := by
        intro L
        induction L with
        | nil => intro _ _ hne; exact absurd rfl hne
        | cons t ts ih =>
          intro x₀ y₀ _ hh hl hc
          have hx : t.2.2.1 = x₀ := hh t rfl
          cases ts with
          | nil => have hy : t.2.2.2 = y₀ := hl t rfl; simp [hx, hy]
          | cons t' rest =>
            have hrel := List.isChain_cons_cons.mp hc
            have hrec := ih t.2.2.2 y₀ (List.cons_ne_nil _ _)
              (fun u hu => by simp at hu; subst hu; exact hrel.1.symm)
              (fun u hu => hl u (by rwa [List.getLast?_cons_cons])) hrel.2
            rw [List.map_cons, List.sum_cons, ← hrec, ← hx]
            exact (intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)).symm
      have h := haux (fareyArcs Q) (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1))
        hp.nonempty hp.head_left hp.last_right hp.chain
      rwa [max_eq_right hu1, min_eq_left hle, max_eq_left (hle.trans hu2), min_eq_right hu2] at h
    let active := (fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))
    have hfilt_eq : ((fareyArcs Q).map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum =
        (active.map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum := by
      have hall_le : ∀ t ∈ fareyArcs Q, t.2.2.1 ≤ t.2.2.2 := fun t ht => by
        have htv := hp.valid t ht
        have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by positivity
        linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
          (L.map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum =
          ((L.filter fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂)).map fun t =>
            ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hL
          have hle_t : t.2.2.1 ≤ t.2.2.2 := hL t List.mem_cons_self
          have iht := ih (fun w hw => hL w (List.mem_cons_of_mem _ hw))
          by_cases hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂
          · simp [List.filter_cons, hact, iht]
          · simp only [List.filter_cons, hact, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, iht]
            have h0 : ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ = 0 := by
              have hnot : t.2.2.2 ≤ u₁ ∨ u₂ ≤ t.2.2.1 := by
                by_contra h; push_neg at h; exact hact h
              rcases hnot with h1 | h2
              · rw [max_eq_right (hle_t.trans h1), min_eq_left hle, max_eq_right h1, min_eq_left hle,
                  intervalIntegral.integral_same]
              · rw [max_eq_left (hle.trans h2), min_eq_right h2, max_eq_left (hle.trans (h2.trans hle_t)),
                  min_eq_right (h2.trans hle_t), intervalIntegral.integral_same]
            rw [h0, zero_add]
      exact haux (fareyArcs Q) hall_le
    -- At most 2 active arcs: any middle arc b has width ≥ 1/(b.2.1 * Q) ≥ 16/H > 1/H ≥ u₂ - u₁!
    have hact_pw : active.Pairwise (fun t₁ t₂ => t₁.2.2.2 ≤ t₂.2.2.1) := by
      have hall_pw : (fareyArcs Q).Pairwise (fun t₁ t₂ => t₁.2.2.2 ≤ t₂.2.2.1) := by
        have hall_le : ∀ t ∈ fareyArcs Q, t.2.2.1 ≤ t.2.2.2 := fun t ht => by
          have htv := hp.valid t ht
          have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
          have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by positivity
          linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]
        have hchain_pw : ∀ M : List (ℕ × ℕ × ℝ × ℝ),
            M.IsChain (fun x y => x.2.2.2 ≤ y.2.2.1) →
            (∀ u ∈ M, u.2.2.1 ≤ u.2.2.2) →
            M.Pairwise (fun x y => x.2.2.2 ≤ y.2.2.1) := by
          intro M
          induction M with
          | nil => intro _ _; simp
          | cons x xs ih =>
            intro hc hl
            cases xs with
            | nil => simp
            | cons y ys =>
              have hrel := List.isChain_cons_cons.mp hc
              have htail := ih hrel.2 (fun w hw => hl w (List.mem_cons_of_mem _ hw))
              rw [List.pairwise_cons] at htail ⊢
              refine ⟨fun z hz => ?_, List.pairwise_cons.mpr htail⟩
              rcases List.mem_cons.mp hz with rfl | hzy
              · exact hrel.1
              · exact hrel.1.trans ((hl y (List.mem_cons_of_mem _ List.mem_cons_self)).trans (htail.1 z hzy))
        exact hchain_pw (fareyArcs Q) (hp.chain.imp fun _ _ h => le_of_eq h) hall_le
      exact hall_pw.filter _
    have hact_len : active.length ≤ 2 := by
      cases hL : active with
      | nil => simp
      | cons a₁ l1 =>
        cases l1 with
        | nil => simp
        | cons b₁ l2 =>
          cases l2 with
          | nil => simp
          | cons c₁ l3 =>
            exfalso
            rw [hL] at hact_pw
            have ha_mem : a₁ ∈ active := by rw [hL]; simp
            have hb_mem : b₁ ∈ active := by rw [hL]; simp
            have hc_mem : c₁ ∈ active := by rw [hL]; simp
            have ha_act : u₁ < a₁.2.2.2 ∧ a₁.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp ha_mem).2
            have hc_act : u₁ < c₁.2.2.2 ∧ c₁.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp hc_mem).2
            have hab_le : a₁.2.2.2 ≤ b₁.2.2.1 := (List.pairwise_cons.mp hact_pw).1 b₁ (by simp)
            have hbc_le : b₁.2.2.2 ≤ c₁.2.2.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hact_pw).2).1 c₁ (by simp)
            have hbv := hp.valid b₁ (List.mem_filter.mp hb_mem).1
            have hb_width : 1 / ((b₁.2.1 : ℝ) * (Q : ℝ)) ≤ b₁.2.2.2 - b₁.2.2.1 := by
              have h3 : 1 / (2 * (b₁.2.1 : ℝ) * (Q : ℝ)) + 1 / (2 * (b₁.2.1 : ℝ) * (Q : ℝ)) =
                  1 / ((b₁.2.1 : ℝ) * (Q : ℝ)) := by ring
              linarith [hbv.2.2.2.2.1, hbv.2.2.2.2.2.2.1]
            have hinv_ge : 16 / (H : ℝ) ≤ 1 / ((b₁.2.1 : ℝ) * (Q : ℝ)) := by
              have hbr : (b₁.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hbv.2.1
              have hbr_pos : (0 : ℝ) < (b₁.2.1 : ℝ) := by exact_mod_cast hbv.1
              rw [div_le_div_iff₀ hHpos (by positivity)]
              nlinarith only [hbr, hQsq_le, hQpos]
            linarith only [ha_act.1, hc_act.2, hab_le, hbc_le, hb_width, hinv_ge, hlen',
              show 16 / (H : ℝ) = 16 * (1 / (H : ℝ)) by ring, show (0 : ℝ) < 1 / (H : ℝ) by positivity]
    have hterm_le : ∀ t ∈ active,
        ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ ≤ E_arc := by
      intro t ht
      have htf := List.mem_filter.mp ht
      have htv := hp.valid t htf.1
      have hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂ := of_decide_eq_true htf.2
      set v₁ : ℝ := min (max t.2.2.1 u₁) u₂
      set v₂ : ℝ := min (max t.2.2.2 u₁) u₂
      have hv1_eq : v₁ = max t.2.2.1 u₁ := min_eq_left (max_le hact.2.le hle)
      have hv2_eq : v₂ = min t.2.2.2 u₂ := by dsimp only [v₂]; rw [max_eq_left hact.1.le]
      have hv_le : v₁ ≤ v₂ := by
        rw [hv1_eq, hv2_eq]
        refine le_min (max_le ?_ hact.1.le) (max_le hact.2.le hle)
        have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by positivity
        linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]
      have hvL : t.2.2.1 ≤ v₁ := by rw [hv1_eq]; exact le_max_left _ _
      have hvR : v₂ ≤ t.2.2.2 := by rw [hv2_eq]; exact min_le_left _ _
      have hv_len : v₂ - v₁ ≤ 1 / (H : ℝ) := by
        have h1 : u₁ ≤ v₁ := by rw [hv1_eq]; exact le_max_right _ _
        have h2 : v₂ ≤ u₂ := by rw [hv2_eq]; exact min_le_right _ _
        linarith
      exact harc t htf.1 v₁ v₂ hv_le hvL hvR hv_len
    rw [hpart, hfilt_eq]
    have hsum_le : (active.map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum ≤
        (active.length : ℝ) * E_arc := by
      have hlist_bd : ∀ bs : List (ℕ × ℕ × ℝ × ℝ),
          (∀ t ∈ bs, ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ ≤ E_arc) →
          (bs.map fun t => ∫ θ in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), f θ).sum ≤
            (bs.length : ℝ) * E_arc := by
        intro bs
        induction bs with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hb
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hb t List.mem_cons_self
          have h2 := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
          linarith
      exact hlist_bd active hterm_le
    have hlenR : (active.length : ℝ) ≤ 2 := by exact_mod_cast hact_len
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlenR hE_nn)
  -- Step 2: Shift [a, b] by an integer so a₀ ∈ [-1/(Q+1), 1 - 1/(Q+1)) and split into ≤ 2 pieces
  set k : ℤ := ⌊a + 1 / ((Q : ℝ) + 1)⌋
  set a₀ : ℝ := a - (k : ℝ)
  set b₀ : ℝ := b - (k : ℝ)
  set L₀ : ℝ := -(1 / ((Q : ℝ) + 1))
  set R₀ : ℝ := 1 - 1 / ((Q : ℝ) + 1)
  have ha₀_lo : L₀ ≤ a₀ := by dsimp only [a₀, k, L₀]; linarith [Int.floor_le (a + 1 / ((Q : ℝ) + 1))]
  have ha₀_hi : a₀ < R₀ := by dsimp only [a₀, k, R₀]; linarith [Int.lt_floor_add_one (a + 1 / ((Q : ℝ) + 1))]
  have hsh_ab : ∫ θ in a..b, f θ = ∫ θ in a₀..b₀, f θ := by
    have hc := intervalIntegral.integral_comp_add_right (f := f) (d := (k : ℝ)) (a := a₀) (b := b₀)
    have hfn : ∀ θ : ℝ, f (θ + (k : ℝ)) = f θ := fun θ => by
      simpa [mul_one] using (hf_per.int_mul k) θ
    simp_rw [hfn] at hc
    have h1 : a₀ + (k : ℝ) = a := by dsimp only [a₀]; ring
    have h2 : b₀ + (k : ℝ) = b := by dsimp only [b₀]; ring
    rw [h1, h2] at hc; exact hc.symm
  rw [hsh_ab]
  have h1H_lt1 : 1 / (H : ℝ) < 1 := by
    rw [div_lt_one hHpos]
    have : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  by_cases hwrap : R₀ < b₀
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int a₀ R₀) (hf_int R₀ b₀)]
    have hsh2 : ∫ θ in R₀..b₀, f θ = ∫ θ in L₀..(b₀ - 1), f θ := by
      have hc := intervalIntegral.integral_comp_add_right (f := f) (d := (1 : ℝ)) (a := L₀) (b := b₀ - 1)
      have hfn : ∀ θ : ℝ, f (θ + 1) = f θ := hf_per
      simp_rw [hfn] at hc
      have hLR : L₀ + 1 = R₀ := by dsimp only [L₀, R₀]; ring
      rw [hLR, sub_add_cancel] at hc; exact hc.symm
    rw [hsh2]
    have hb1 := hsub_bd a₀ R₀ ha₀_lo ha₀_hi.le le_rfl (by dsimp only [a₀, b₀] at *; linarith)
    have hb2 := hsub_bd L₀ (b₀ - 1) le_rfl (by dsimp only [L₀, R₀] at *; linarith)
      (by dsimp only [L₀, R₀, a₀, b₀] at *; linarith) (by dsimp only [L₀, R₀, a₀, b₀] at *; linarith)
    linarith
  · push_neg at hwrap
    have hb1 := hsub_bd a₀ b₀ ha₀_lo (by dsimp only [a₀, b₀]; linarith) hwrap (by dsimp only [a₀, b₀]; linarith)
    linarith

lemma E1_local_le (hGRH : GRHProp) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ (X H : ℕ) (a b : ℝ),
      400 ≤ H → 2000 * H ≤ X → 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ∫ θ in a..b, ‖P X θ - M1 X Q θ‖ ^ 2 ≤
        C_E * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q : ℝ) := by
  obtain ⟨C_G, hCG_pos, hCG⟩ := comb_delta_L2_bound hGRH
  refine ⟨4 * C_G, by positivity, ?_⟩
  intro X H a b hH h2000 hab hlen Q
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ5 : 5 ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hp := fareyArcs_props hQ1
  obtain ⟨BM, _, hBM⟩ := norm_M1Per_le_const X Q (fun _ => true)
  obtain ⟨BP, hBP⟩ : ∃ BP : ℝ, ∀ α : ℝ, ‖P X α‖ ≤ BP :=
    ⟨∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n, fun α => by
      unfold P; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
      exact (mul_le_mul_of_nonneg_right (tentW_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)⟩
  have hf_per : Function.Periodic (fun θ : ℝ => ‖P X θ - M1 X Q θ‖ ^ 2) 1 := fun θ => by
    dsimp only; unfold M1
    rw [show P X (θ + 1) = P X θ from by simpa using P_periodic X θ 1, M1Per_periodic]
  have hf_int : ∀ x y : ℝ, IntervalIntegrable (fun θ => ‖P X θ - M1 X Q θ‖ ^ 2) volume x y := fun x y =>
    (intervalIntegrable_const (c := (BP + BM) ^ 2)).mono_fun'
      (((continuous_P X).measurable.sub (measurable_M1Per X Q _)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hBP θ) (hBM θ))) 2)
  have hE_nn : 0 ≤ C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q : ℝ) := by positivity
  have hloc := local_farey_bound hH rfl hf_per (fun _ => sq_nonneg _) hf_int hE_nn (fun t ht v₁ v₂ hv_le hvL hvR _ => by
    have htv := hp.valid t ht
    have hr1 : 1 ≤ t.2.1 := htv.1
    have hrQ : t.2.1 ≤ Q := htv.2.1
    have hcop : Nat.Coprime t.1 t.2.1 := htv.2.2.2.1
    have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hr1
    set Δ : ℝ := 1 / ((t.2.1 : ℝ) * (Q : ℝ))
    have hΔpos : 0 < Δ := by positivity
    have hcongr : ∫ θ in v₁..v₂, ‖P X θ - M1 X Q θ‖ ^ 2 =
        ∫ θ in v₁..v₂, ‖P X θ - (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
          vSum X (θ - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ θ ∂volume, θ ≠ t.2.2.2 := by rw [ae_iff]; simp
      filter_upwards [hne] with θ hne' hθ
      rw [Set.uIoc_of_le hv_le] at hθ
      have hmem : θ ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hvL.trans hθ.1.le, lt_of_le_of_ne (hθ.2.trans hvR) hne'⟩
      have hbig1 : -(1 / ((Q : ℝ) + 1)) ≤ θ := htv.2.2.2.2.2.2.2.2.1.trans hmem.1
      have hbig2 : θ < 1 - 1 / ((Q : ℝ) + 1) := lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2
      unfold M1; rw [M1Per_eq_base _ hbig1 hbig2, M1Base_eq_on_arc hQ1 _ ht hmem]; simp
    rw [hcongr]
    have hsh := intervalIntegral.integral_comp_add_left
      (f := fun y => ‖P X y - (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
        vSum X (y - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2)
      (d := (t.1 : ℝ) / (t.2.1 : ℝ)) (a := v₁ - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := v₂ - (t.1 : ℝ) / (t.2.1 : ℝ))
    simp only [add_sub_cancel, add_sub_cancel_left] at hsh
    rw [← hsh]
    have ha_ge : -Δ ≤ v₁ - (t.1 : ℝ) / (t.2.1 : ℝ) := by linarith [htv.2.2.2.2.2.1]
    have hb_le : v₂ - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ Δ := by linarith [htv.2.2.2.2.2.2.2.1]
    have hcont : Continuous (fun η : ℝ => ‖P X ((t.1 : ℝ) / (t.2.1 : ℝ) + η) -
        (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) * vSum X η‖ ^ 2) :=
      (((continuous_P X).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul (continuous_vSum X))).norm.pow 2
    have hmono := intervalIntegral.integral_mono_interval (μ := volume) ha_ge (by linarith) hb_le
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable (μ := volume) (-Δ) Δ)
    have h12Δ : 1 / (2 * Δ) = (t.2.1 : ℝ) * (Q : ℝ) / 2 := by dsimp only [Δ]; field_simp [hrpos.ne', hQpos.ne']
    have hh1 : 1 ≤ 1 / (2 * Δ) := by
      rw [h12Δ]; have h1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hr1
      have h5 : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ5
      nlinarith
    have hhX : 1 / (2 * Δ) ≤ (X : ℝ) / 100 := by
      rw [h12Δ]
      have hrQ' : (t.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hX2 : 2000 * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
      nlinarith [hQsq_le, hQpos]
    have hrX : 1 * t.2.1 ≤ X := by
      have hrQ' : (t.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hX2 : 2000 * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
      have hlt : (t.2.1 : ℝ) ≤ (X : ℝ) := by nlinarith [hQsq_le, hQpos]
      simpa using (Nat.cast_le (α := ℝ)).mp hlt
    have hcomb := hCG X 1 t.2.1 t.1 Δ (by omega) le_rfl hr1 hrX hΔpos hhX hh1
    simp only [Finset.range_one, Finset.sum_singleton, mul_zero, add_zero, one_mul,
      Nat.gcd_comm t.1 t.2.1, hcop.symm.gcd_eq_one, Nat.div_one, Nat.cast_one, mul_one,
      ← Complex.ofReal_div] at hcomb
    have hcancel : C_G * (t.2.1 : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
        C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q : ℝ) := by
      dsimp only [Δ]; field_simp [hrpos.ne', hQpos.ne']
    exact hmono.trans (hcomb.trans_eq hcancel)) hab hlen
  exact hloc.trans_eq (by ring)

lemma M1Hi_local_le {X H Q0 : ℕ} (hH : 400 ≤ H) (hQ0 : 2 ≤ Q0)
    {a b : ℝ} (hab : 0 ≤ b - a) (hlen : b - a ≤ 1 / (H : ℝ)) :
    let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
    ∫ θ in a..b, ‖M1Hi X Q Q0 θ‖ ^ 2 ≤
      4 * (X : ℝ) * (2 * Real.log (Q : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2 := by
  intro Q
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ5 : 5 ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (show 0 < Q0 by omega)
  have hp := fareyArcs_props hQ1
  obtain ⟨BM, _, hBM⟩ := norm_M1Per_le_const X Q (fun r => decide (Q0 < r))
  have hf_per : Function.Periodic (fun θ : ℝ => ‖M1Hi X Q Q0 θ‖ ^ 2) 1 := fun θ => by
    dsimp only; unfold M1Hi; rw [M1Per_periodic]
  have hf_int : ∀ x y : ℝ, IntervalIntegrable (fun θ => ‖M1Hi X Q Q0 θ‖ ^ 2) volume x y := fun x y =>
    (intervalIntegrable_const (c := BM ^ 2)).mono_fun'
      ((measurable_M1Per X Q _).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBM θ) 2)
  have hE_nn : 0 ≤ (X : ℝ) * (2 * Real.log (Q : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2 := by positivity
  have hloc := local_farey_bound hH rfl hf_per (fun _ => sq_nonneg _) hf_int hE_nn (fun t ht v₁ v₂ hv_le hvL hvR _ => by
    have htv := hp.valid t ht
    have hr1 : 1 ≤ t.2.1 := htv.1
    have hrQ : t.2.1 ≤ Q := htv.2.1
    have hcongr : ∫ θ in v₁..v₂, ‖M1Hi X Q Q0 θ‖ ^ 2 =
        ∫ θ in v₁..v₂, ‖if Q0 < t.2.1 then
          (((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (θ - (t.1 : ℝ) / (t.2.1 : ℝ)) else 0‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ θ ∂volume, θ ≠ t.2.2.2 := by rw [ae_iff]; simp
      filter_upwards [hne] with θ hne' hθ
      rw [Set.uIoc_of_le hv_le] at hθ
      have hmem : θ ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hvL.trans hθ.1.le, lt_of_le_of_ne (hθ.2.trans hvR) hne'⟩
      have hbig1 : -(1 / ((Q : ℝ) + 1)) ≤ θ := htv.2.2.2.2.2.2.2.2.1.trans hmem.1
      have hbig2 : θ < 1 - 1 / ((Q : ℝ) + 1) := lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2
      unfold M1Hi; rw [M1Per_eq_base _ hbig1 hbig2, M1Base_eq_on_arc hQ1 _ ht hmem]; simp
    rw [hcongr]
    by_cases hgt : Q0 < t.2.1
    · simp only [hgt, ↓reduceIte]
      have hnorm : ∀ θ : ℝ,
          ‖(((ArithmeticFunction.moebius t.2.1 : ℝ) / (Nat.totient t.2.1 : ℝ) : ℝ) : ℂ) *
            vSum X (θ - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2 ≤
          (1 / (Nat.totient t.2.1 : ℝ) ^ 2) * ‖vSum X (θ - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2 := fun θ => by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
        have hμ : (ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 ≤ 1 := by
          by_cases hsq : Squarefree t.2.1
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ (sq_nonneg _)) (sq_nonneg _)
      have hv_cont : Continuous (fun θ : ℝ => ‖vSum X (θ - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2) :=
        ((continuous_vSum X).comp (continuous_id.sub continuous_const)).norm.pow 2
      have hm := intervalIntegral.integral_mono_on (μ := volume) hv_le
        (((continuous_const.mul ((continuous_vSum X).comp (continuous_id.sub continuous_const))).norm.pow 2).intervalIntegrable (μ := volume) v₁ v₂)
        ((hv_cont.intervalIntegrable (μ := volume) v₁ v₂).const_mul (1 / (Nat.totient t.2.1 : ℝ) ^ 2)) (fun θ _ => hnorm θ)
      rw [intervalIntegral.integral_const_mul] at hm
      have hv_leX : ∫ θ in v₁..v₂, ‖vSum X (θ - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ^ 2 ≤ (X : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_right (f := fun η => ‖vSum X η‖ ^ 2) (d := (t.1 : ℝ) / (t.2.1 : ℝ))]
        have hlen1 : v₂ - v₁ ≤ 1 := by
          have : t.2.2.2 - t.2.2.1 ≤ 1 := by linarith [htv.2.2.2.2.2.2.2.2.1, htv.2.2.2.2.2.2.2.2.2]
          linarith
        have hmono := intervalIntegral.integral_mono_interval (μ := volume)
          (a := v₁ - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := v₂ - (t.1 : ℝ) / (t.2.1 : ℝ))
          (c := v₁ - (t.1 : ℝ) / (t.2.1 : ℝ)) (d := (v₁ - (t.1 : ℝ) / (t.2.1 : ℝ)) + 1)
          le_rfl (by linarith [hv_le])
          (show v₂ - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ (v₁ - (t.1 : ℝ) / (t.2.1 : ℝ)) + 1 by linarith)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (((continuous_vSum X).norm.pow 2).intervalIntegrable (μ := volume) _ _)
        have hv_per : Function.Periodic (fun η : ℝ => ‖vSum X η‖ ^ 2) 1 := fun η => by
          dsimp only; unfold vSum
          refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
          rw [mul_add, mul_one, ← Int.cast_natCast n, e_periodic]
        rw [hv_per.intervalIntegral_add_eq (v₁ - (t.1 : ℝ) / (t.2.1 : ℝ)) 0, zero_add] at hmono
        exact hmono.trans (integral_vSum_sq_le X)
      have htot_lo : (Q0 : ℝ) / (2 * Real.log (Q : ℝ) + 1) ≤ (Nat.totient t.2.1 : ℝ) := by
        have h1 := totient_ge_div_log hr1
        have hlog_le : Real.log (t.2.1 : ℝ) ≤ Real.log (Q : ℝ) :=
          Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast hrQ)
        have hlog_nn : 0 ≤ Real.log (t.2.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
        have hQ0_le : (Q0 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hgt.le
        calc (Q0 : ℝ) / (2 * Real.log (Q : ℝ) + 1)
            ≤ (t.2.1 : ℝ) / (2 * Real.log (Q : ℝ) + 1) :=
              div_le_div_of_nonneg_right hQ0_le (by linarith)
          _ ≤ (t.2.1 : ℝ) / (2 * Real.log (t.2.1 : ℝ) + 1) :=
              div_le_div_of_nonneg_left (by exact_mod_cast (show 0 ≤ t.2.1 by omega)) (by linarith) (by linarith)
          _ ≤ (Nat.totient t.2.1 : ℝ) := h1
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
      have hinv_sq : 1 / (Nat.totient t.2.1 : ℝ) ^ 2 ≤ (2 * Real.log (Q : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) htot_lo 2
        rw [div_pow] at hsq
        have htot_pos : (0 : ℝ) < (Nat.totient t.2.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
        rw [div_le_div_iff₀ (pow_pos htot_pos 2) (pow_pos hQ0pos 2), one_mul]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * Real.log (Q : ℝ) + 1) ^ 2)).mp hsq
        linarith
      calc _ ≤ (1 / (Nat.totient t.2.1 : ℝ) ^ 2) * (X : ℝ) :=
            hm.trans (mul_le_mul_of_nonneg_left hv_leX (by positivity))
        _ ≤ ((2 * Real.log (Q : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2) * (X : ℝ) :=
            mul_le_mul_of_nonneg_right hinv_sq (Nat.cast_nonneg X)
        _ = (X : ℝ) * (2 * Real.log (Q : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2 := by ring
    · simp only [hgt, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero]
      exact hE_nn) hab hlen
  exact hloc.trans_eq (by ring)




end KcPWPS

end
