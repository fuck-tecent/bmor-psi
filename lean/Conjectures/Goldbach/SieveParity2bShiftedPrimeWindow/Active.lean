import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Patterns

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

set_option maxHeartbeats 4000000 in
lemma sum_inv_sq_tail_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / (K : ℝ) := by
  have hle : ∑ n ∈ Finset.Icc (K + 1) M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' : K + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpos0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hpos1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hdiff : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) =
        (1 : ℝ) / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      have h0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := hpos0.ne'
      have h1 : (n : ℝ) ≠ 0 := hpos1.ne'
      field_simp [h0, h1]
      linarith
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hpos0 hpos1) ?_
    rw [sq, hsub]
    nlinarith
  have hclosed : ∀ t, K ≤ t →
      ∑ n ∈ Finset.Icc (K + 1) t, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (t : ℝ) := by
    intro t ht
    induction t with
    | zero => omega
    | succ u ihu =>
      by_cases hu : u < K
      · have heq : u + 1 = K := by omega
        rw [heq]
        have hemp : Finset.Icc (K + 1) K = ∅ := by ext x; simp
        rw [hemp, Finset.sum_empty, sub_self]
      · have hKu : K ≤ u := by omega
        have hIcc' : Finset.Icc (K + 1) (u + 1) = insert (u + 1) (Finset.Icc (K + 1) u) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc', Finset.sum_insert (by simp), ihu hKu]
        simp only [Nat.add_sub_cancel]; ring
  by_cases hM : K ≤ M
  · refine hle.trans ?_
    rw [hclosed M hM]
    have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (K + 1) M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity

set_option maxHeartbeats 4000000 in
lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    exact le_trans hunion (add_le_add le_rfl ih)

set_option maxHeartbeats 4000000 in
lemma exists_rpow_le_exp_rpow {α P : ℝ} (hα : 0 < α) (hP : 0 ≤ P) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, L ^ P ≤ Real.exp (L ^ α) := by
  let Q : ℝ := P / α + 1
  have hQ0 : 0 ≤ Q := by simp only [Q]; positivity
  let M : ℝ := ((Nat.ceil Q).factorial : ℝ) + 1
  have hMpos : 0 < M := by simp only [M]; positivity
  refine ⟨max 1 (M ^ (1 / α)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hLpos α
  have hLα_ge : M ≤ L ^ α := by
    have h1 : M ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL
    have h2 : (M ^ (1 / α)) ^ α ≤ L ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
    rwa [← Real.rpow_mul hMpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (L ^ α) := Real.one_le_exp hLα_pos.le
  have hfac := rpow_le_const_mul_exp (x := L ^ α) (p := Q) hLα_pos.le hQ0
  have hmul : (L ^ α) ^ Q = L ^ P * L ^ α := by
    rw [← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    simp only [Q]
    field_simp [hα.ne']
  have hstep : M * L ^ P ≤ M * Real.exp (L ^ α) := by
    calc
      M * L ^ P ≤ L ^ α * L ^ P := mul_le_mul_of_nonneg_right hLα_ge (Real.rpow_pos_of_pos hLpos P).le
      _ = (L ^ α) ^ Q := by rw [hmul, mul_comm]
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + 1 := hfac
      _ ≤ ((Nat.ceil Q).factorial : ℝ) * Real.exp (L ^ α) + Real.exp (L ^ α) := by linarith
      _ = M * Real.exp (L ^ α) := by simp only [M]; ring
  exact le_of_mul_le_mul_left hstep hMpos

set_option maxHeartbeats 4000000 in
lemma exists_smooth_psi :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
      (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) := by
  let bψ : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
  refine ⟨bψ, bψ.contDiff, ?_, ?_, fun u => bψ.neg u, fun u => ⟨bψ.nonneg, bψ.le_one⟩⟩
  · intro u hu
    exact bψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hu)
  · intro u hu
    exact bψ.zero_of_le_dist (by simpa [Real.dist_eq] using hu)

set_option maxHeartbeats 4000000 in
lemma exists_smooth_eta :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1) ∧
      (∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
        ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1) := by
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun x => if x ≤ 0 then 0 else b₀ (Real.log x / Real.log 2 - 1)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    simp only [g]; split_ifs
    · exact le_rfl
    · exact b₀.nonneg
  have hg_zero : ∀ x, x ≤ 1 ∨ 4 ≤ x → g x = 0 := by
    intro x hx
    simp only [g]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have hxpos : 0 < x := lt_of_not_ge hx0
      apply b₀.zero_of_le_dist
      simp only [Real.dist_eq, sub_zero, b₀]
      rcases hx with hle1 | hge4
      · have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hle1
        have hdiv : Real.log x / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hlog2.le
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hlog : 2 * Real.log 2 ≤ Real.log x := by
          have h1 : Real.log (4 : ℝ) ≤ Real.log x := Real.log_le_log (by norm_num) hge4
          have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have hdiv : 2 ≤ Real.log x / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
        rw [abs_of_nonneg (by linarith)]
        linarith
  have hg_one : ∀ x, 0 < x → 1 / 2 ≤ Real.log x / Real.log 2 → Real.log x / Real.log 2 ≤ 3 / 2 →
      g x = 1 := by
    intro x hx hlo hhi
    simp only [g, not_le.mpr hx, ↓reduceIte]
    apply b₀.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, b₀, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hg_contDiff : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hev : g =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact hg_zero y (Or.inl hy.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < x := by linarith
      have hev : g =ᶠ[nhds x] fun y => b₀ (Real.log y / Real.log 2 - 1) := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [g, not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte]
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => b₀ (Real.log y / Real.log 2 - 1)) x := by
        have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Real.log y / Real.log 2 - 1) x :=
          ((Real.contDiffAt_log.mpr hxpos.ne').div_const (Real.log 2)).sub contDiffAt_const
        exact b₀.contDiff.contDiffAt.comp x hinner
      exact hcd.congr_of_eventuallyEq hev
  have hlog_zpow : ∀ {x : ℝ} (hx : 0 < x) (k : ℤ),
      Real.log (x / (2 : ℝ) ^ k) / Real.log 2 = Real.log x / Real.log 2 - (k : ℝ) := by
    intro x hx k
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    rw [Real.log_div hx.ne' h2k.ne', Real.log_zpow]
    have hne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hne]
  have hg_supp_k : ∀ {x : ℝ} (hx : 0 < x) (k : ℤ), g (x / (2 : ℝ) ^ k) ≠ 0 →
      ⌊Real.log x / Real.log 2⌋ - 1 ≤ k ∧ k ≤ ⌊Real.log x / Real.log 2⌋ := by
    intro x hx k hne
    have h1 : ¬ (x / (2 : ℝ) ^ k ≤ 1 ∨ 4 ≤ x / (2 : ℝ) ^ k) := fun h => hne (hg_zero _ h)
    push Not at h1
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hpos : 0 < x / (2 : ℝ) ^ k := div_pos hx h2k
    have hlo : 0 < Real.log (x / (2 : ℝ) ^ k) / Real.log 2 :=
      div_pos (Real.log_pos h1.1) hlog2
    have hhi : Real.log (x / (2 : ℝ) ^ k) / Real.log 2 < 2 := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; ring
      have hlt := Real.log_lt_log hpos h1.2
      rw [hlog4] at hlt
      exact (div_lt_iff₀ hlog2).mpr hlt
    rw [hlog_zpow hx k] at hlo hhi
    set t := Real.log x / Real.log 2
    have hm_le : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hm_gt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have hk1 : (⌊t⌋ - 2 : ℤ) < k := by
      have : ((⌊t⌋ - 2 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hk2 : k < ⌊t⌋ + 1 := by
      have : (k : ℝ) < ((⌊t⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let S : ℝ → ℝ := fun x =>
    if x ≤ 0 then 1 else
      ∑ k ∈ Finset.Icc (⌊Real.log x / Real.log 2⌋ - 2) (⌊Real.log x / Real.log 2⌋ + 2),
        g (x / (2 : ℝ) ^ k)
  have hS_ge_one : ∀ x, 1 ≤ S x := by
    intro x
    simp only [S]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · simp only [hx0, ↓reduceIte]
      have hx : 0 < x := lt_of_not_ge hx0
      set t := Real.log x / Real.log 2
      set m : ℤ := ⌊t⌋
      have hm_le : (m : ℝ) ≤ t := Int.floor_le t
      have hm_gt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
      by_cases hhalf : 1 / 2 ≤ t - (m : ℝ)
      · have hmem : m ∈ Finset.Icc (m - 2) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgm : g (x / (2 : ℝ) ^ m) = 1 := by
          apply hg_one _ (div_pos hx (zpow_pos (by norm_num) m))
          · rw [hlog_zpow hx m]; linarith
          · rw [hlog_zpow hx m]; linarith
        calc (1 : ℝ) = g (x / (2 : ℝ) ^ m) := hgm.symm
          _ ≤ ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) :=
              Finset.single_le_sum (fun k _ => hg_nonneg _) hmem
      · have hmem : m - 1 ∈ Finset.Icc (m - 2) (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgm : g (x / (2 : ℝ) ^ (m - 1)) = 1 := by
          apply hg_one _ (div_pos hx (zpow_pos (by norm_num) (m - 1)))
          · rw [hlog_zpow hx (m - 1)]; push_cast; linarith
          · rw [hlog_zpow hx (m - 1)]; push_cast; linarith
        calc (1 : ℝ) = g (x / (2 : ℝ) ^ (m - 1)) := hgm.symm
          _ ≤ ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) :=
              Finset.single_le_sum (fun k _ => hg_nonneg _) hmem
  have hS_eq_of_superset : ∀ {x : ℝ} (hx : 0 < x) (T : Finset ℤ),
      Finset.Icc (⌊Real.log x / Real.log 2⌋ - 1) ⌊Real.log x / Real.log 2⌋ ⊆ T →
      S x = ∑ k ∈ T, g (x / (2 : ℝ) ^ k) := by
    intro x hx T hT
    simp only [S, not_le.mpr hx, ↓reduceIte]
    set m := ⌊Real.log x / Real.log 2⌋
    have h1 : ∑ k ∈ Finset.Icc (m - 2) (m + 2), g (x / (2 : ℝ) ^ k) =
        ∑ k ∈ Finset.Icc (m - 1) m, g (x / (2 : ℝ) ^ k) := by
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩) ?_
      intro k _ hk
      by_contra hne
      have hsup := hg_supp_k hx k hne
      exact hk (Finset.mem_Icc.mpr hsup)
    have h2 : ∑ k ∈ T, g (x / (2 : ℝ) ^ k) = ∑ k ∈ Finset.Icc (m - 1) m, g (x / (2 : ℝ) ^ k) := by
      symm
      refine Finset.sum_subset hT ?_
      intro k _ hk
      by_contra hne
      have hsup := hg_supp_k hx k hne
      exact hk (Finset.mem_Icc.mpr hsup)
    rw [h1, h2]
  have hS_shift : ∀ {x : ℝ} (hx : 0 < x) (j : ℕ), S (x / (2 : ℝ) ^ j) = S x := by
    intro x hx j
    have hxj : 0 < x / (2 : ℝ) ^ j := div_pos hx (by positivity)
    set m := ⌊Real.log x / Real.log 2⌋
    have hlog_eq : Real.log (x / (2 : ℝ) ^ j) / Real.log 2 = Real.log x / Real.log 2 - (j : ℤ) := by
      have := hlog_zpow hx (j : ℤ)
      simpa using this
    have hfl : ⌊Real.log (x / (2 : ℝ) ^ j) / Real.log 2⌋ = m - (j : ℤ) := by
      rw [hlog_eq, Int.floor_sub_intCast]
    rw [hS_eq_of_superset hxj (Finset.Icc (m - (j : ℤ) - 1) (m - (j : ℤ))) (by rw [hfl]),
      hS_eq_of_superset hx (Finset.Icc (m - 1) m) Finset.Subset.rfl]
    refine Finset.sum_bij (fun k _ => k + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk; refine ⟨k - (j : ℤ), Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, by omega⟩
    · intro k _
      congr 1
      rw [div_div, ← zpow_natCast (2 : ℝ) j, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
  have hS_contDiffAt : ∀ {x₀ : ℝ}, 0 < x₀ → ContDiffAt ℝ (⊤ : ℕ∞) S x₀ := by
    intro x₀ hx₀
    set m₀ := ⌊Real.log x₀ / Real.log 2⌋
    have hmem : Set.Ioo (x₀ / 2) (2 * x₀) ∈ nhds x₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hev : S =ᶠ[nhds x₀] fun y => ∑ k ∈ Finset.Icc (m₀ - 2) (m₀ + 1), g (y / (2 : ℝ) ^ k) := by
      filter_upwards [hmem] with y hy
      have hypos : 0 < y := by linarith [hy.1]
      apply hS_eq_of_superset hypos
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hlog_lo : Real.log x₀ / Real.log 2 - 1 < Real.log y / Real.log 2 := by
        have h1 := Real.log_lt_log (by linarith) hy.1
        rw [Real.log_div hx₀.ne' (by norm_num)] at h1
        have hdiv : (Real.log x₀ - Real.log 2) / Real.log 2 < Real.log y / Real.log 2 :=
          div_lt_div_of_pos_right h1 hlog2
        have : (Real.log x₀ - Real.log 2) / Real.log 2 = Real.log x₀ / Real.log 2 - 1 := by
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]
        linarith
      have hlog_hi : Real.log y / Real.log 2 < Real.log x₀ / Real.log 2 + 1 := by
        have h1 := Real.log_lt_log hypos hy.2
        rw [Real.log_mul (by norm_num) hx₀.ne'] at h1
        have hdiv : Real.log y / Real.log 2 < (Real.log 2 + Real.log x₀) / Real.log 2 :=
          div_lt_div_of_pos_right h1 hlog2
        have : (Real.log 2 + Real.log x₀) / Real.log 2 = Real.log x₀ / Real.log 2 + 1 := by
          have hne : Real.log 2 ≠ 0 := hlog2.ne'
          field_simp [hne]; ring
        linarith
      have hmy_lo : m₀ - 1 ≤ ⌊Real.log y / Real.log 2⌋ := by
        have h1 : ((m₀ - 1 : ℤ) : ℝ) < Real.log y / Real.log 2 := by
          have := Int.floor_le (Real.log x₀ / Real.log 2)
          push_cast; linarith
        exact Int.le_floor.mpr h1.le
      have hmy_hi : ⌊Real.log y / Real.log 2⌋ ≤ m₀ + 1 := by
        have h1 : (⌊Real.log y / Real.log 2⌋ : ℝ) < ((m₀ + 2 : ℤ) : ℝ) := by
          have := Int.floor_le (Real.log y / Real.log 2)
          have := Int.lt_floor_add_one (Real.log x₀ / Real.log 2)
          push_cast; linarith
        have h2 : ⌊Real.log y / Real.log 2⌋ < m₀ + 2 := by exact_mod_cast h1
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => ∑ k ∈ Finset.Icc (m₀ - 2) (m₀ + 1), g (y / (2 : ℝ) ^ k)) x₀ := by
      refine ContDiffAt.sum fun k _ => ?_
      exact hg_contDiff.contDiffAt.comp x₀ (contDiffAt_id.div_const ((2 : ℝ) ^ k))
    exact hcd.congr_of_eventuallyEq hev
  let η : ℝ → ℝ := fun x => if x ≤ 0 then 0 else g x / S x
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < 1
    · have hev : η =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp only [η]
        split_ifs
        · rfl
        · rw [hg_zero y (Or.inl hy.le), zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxpos : 0 < x := by linarith
      have hev : η =ᶠ[nhds x] fun y => g y / S y := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [η, not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte]
      have hS_ne : S x ≠ 0 := by linarith [hS_ge_one x]
      exact (hg_contDiff.contDiffAt.div (hS_contDiffAt hxpos) hS_ne).congr_of_eventuallyEq hev
  · intro u hu
    simp only [η]
    split_ifs
    · rfl
    · rw [hg_zero u hu, zero_div]
  · intro u
    simp only [η]
    split_ifs with hu0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hupos : 0 < u := lt_of_not_ge hu0
      have hSpos : 0 < S u := by linarith [hS_ge_one u]
      refine ⟨div_nonneg (hg_nonneg u) hSpos.le, (div_le_one hSpos).mpr ?_⟩
      by_cases hgu : g u = 0
      · linarith [hS_ge_one u]
      · have hsup := hg_supp_k hupos 0 (by simpa using hgu)
        have h0mem : (0 : ℤ) ∈ Finset.Icc (⌊Real.log u / Real.log 2⌋ - 2) (⌊Real.log u / Real.log 2⌋ + 2) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hterm : g u = g (u / (2 : ℝ) ^ (0 : ℤ)) := by simp
        rw [hterm]
        simp only [S, hu0, ↓reduceIte]
        exact Finset.single_le_sum (fun k _ => hg_nonneg _) h0mem
  · intro x hx2 N hxlt
    have hxpos : 0 < x := by linarith
    have hSpos : 0 < S x := by linarith [hS_ge_one x]
    have hsum_eq : ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) =
        (∑ j ∈ Finset.range (N + 1), g (x / (2 : ℝ) ^ j)) / S x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hxj : 0 < x / (2 : ℝ) ^ j := div_pos hxpos (by positivity)
      simp only [η, not_le.mpr hxj, ↓reduceIte, hS_shift hxpos j]
    rw [hsum_eq, div_eq_one_iff_eq hSpos.ne']
    have hm0 : 0 ≤ ⌊Real.log x / Real.log 2⌋ - 1 := by
      have h1 : 1 ≤ Real.log x / Real.log 2 := by
        rw [one_le_div hlog2]; exact Real.log_le_log (by norm_num) hx2
      have hfl : (1 : ℤ) ≤ ⌊Real.log x / Real.log 2⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      omega
    have hmN : ⌊Real.log x / Real.log 2⌋ ≤ (N : ℤ) := by
      have h1 : Real.log x / Real.log 2 < (N + 1 : ℕ) := by
        rw [div_lt_iff₀ hlog2]
        have hlt := Real.log_lt_log hxpos hxlt
        rwa [Real.log_pow] at hlt
      have h2 : (⌊Real.log x / Real.log 2⌋ : ℝ) < ((N + 1 : ℤ) : ℝ) := by
        have := Int.floor_le (Real.log x / Real.log 2)
        push_cast at h1 ⊢; linarith
      have h3 : ⌊Real.log x / Real.log 2⌋ < (N : ℤ) + 1 := by exact_mod_cast h2
      omega
    have hTsub : Finset.Icc (⌊Real.log x / Real.log 2⌋ - 1) ⌊Real.log x / Real.log 2⌋ ⊆
        (Finset.range (N + 1)).image (fun j : ℕ => (j : ℤ)) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      refine Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · omega
    rw [hS_eq_of_superset hxpos _ hTsub, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    refine Finset.sum_congr rfl fun j _ => by simp

/- Keeping every third hit separates the prime intervals used in the
determinant estimate. Later a single coordinate supplies the required smaller subset. -/
set_option maxHeartbeats 4000000 in
lemma extract_3spaced_subset {B k : ℕ} {J : Finset ℕ}
    (hJ : J ∈ (Finset.range B).powersetCard (3 * k)) :
    ∃ Jp ∈ (Finset.range B).powersetCard k,
      Jp ⊆ J ∧ (∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂) := by
  classical
  rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
  let e : Fin (3 * k) ↪o ℕ := J.orderEmbOfFin hJcard
  let f : Fin k → ℕ := fun i => e ⟨3 * i.1, by omega⟩
  have hf_strict : StrictMono f := fun a b hab => by
    have hlt : (⟨3 * a.1, by omega⟩ : Fin (3 * k)) < ⟨3 * b.1, by omega⟩ := by
      change 3 * a.1 < 3 * b.1; exact Nat.mul_lt_mul_of_pos_left hab (by decide)
    exact e.strictMono hlt
  set Jp := Finset.univ.image f
  have hJp_sub_J : Jp ⊆ J := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact J.orderEmbOfFin_mem hJcard _
  have hJp_card : Jp.card = k := by
    rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]
  have hspaced : ∀ j₁ ∈ Jp, ∀ j₂ ∈ Jp, j₁ < j₂ → j₁ + 3 ≤ j₂ := by
    intro j₁ hj₁ j₂ hj₂ hlt
    rcases Finset.mem_image.mp hj₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨i₂, _, rfl⟩
    have hi : i₁ < i₂ := hf_strict.lt_iff_lt.mp hlt
    have hstep : 3 * i₁.1 + 3 ≤ 3 * i₂.1 := by omega
    have hmono : ∀ a b : Fin (3 * k), a.1 ≤ b.1 → e a + (b.1 - a.1) ≤ e b := by
      intro a b hab
      have hdiff : ∀ d (u : ℕ) (hu : u + d < 3 * k),
          e ⟨u, by omega⟩ + d ≤ e ⟨u + d, hu⟩ := by
        intro d
        induction d with
        | zero => intro u _; simp
        | succ d ih =>
          intro u hu
          have h1 := ih u (by omega)
          have h2 : e ⟨u + d, by omega⟩ < e ⟨u + d + 1, by omega⟩ :=
            e.strictMono (show (⟨u + d, by omega⟩ : Fin (3 * k)) < ⟨u + d + 1, by omega⟩ by
              change u + d < u + d + 1; omega)
          have hfin : (⟨u + d + 1, by omega⟩ : Fin (3 * k)) = ⟨u + (d + 1), hu⟩ :=
            Fin.ext (show u + d + 1 = u + (d + 1) by omega)
          rw [hfin] at h2
          omega
      have heq : a.1 + (b.1 - a.1) = b.1 := by omega
      have hres := hdiff (b.1 - a.1) a.1 (by omega)
      have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (3 * k)) = b := Fin.ext heq
      rw [hb_eq] at hres
      exact hres
    have hres := hmono ⟨3 * i₁.1, by omega⟩ ⟨3 * i₂.1, by omega⟩ (show 3 * i₁.1 ≤ 3 * i₂.1 by omega)
    dsimp only [f] at hres ⊢
    omega
  exact ⟨Jp, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hJp_sub_J hJsub, hJp_card⟩,
    hJp_sub_J, hspaced⟩

set_option maxHeartbeats 4000000 in
lemma sum_tauK_sq_le (m N : ℕ) (hm : 1 ≤ m) :
    ∑ v ∈ Finset.Icc 1 N, (tauK m v : ℝ) ^ 2 ≤
      (N : ℝ) * (Real.log (max (N : ℝ) 1) + 1) ^ (m ^ 2 - 1) := by
  have hterm : ∀ v ∈ Finset.Icc 1 N, (tauK m v : ℝ) ^ 2 ≤ (tauK (m ^ 2) v : ℝ) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
    exact_mod_cast tauK_pow_le m 2 v hv1
  calc ∑ v ∈ Finset.Icc 1 N, (tauK m v : ℝ) ^ 2
      ≤ ∑ v ∈ Finset.Icc 1 N, (tauK (m ^ 2) v : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (N : ℝ) * (Real.log (max (N : ℝ) 1) + 1) ^ (m ^ 2 - 1) :=
        sum_tauK_le (m ^ 2) N (one_le_pow₀ hm)

set_option maxHeartbeats 4000000 in
lemma inInt_disjoint {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    {j₁ j₂ p : ℕ} (hne : j₁ ≠ j₂)
    (h1 : Real.exp ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8))))
    (h2 : Real.exp ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)))) :
    False := by
  have hLpos : 0 < Real.log (H : ℝ) := by linarith [one_lt_log_of_four_le hH]
  have hLeps : 0 < (Real.log (H : ℝ)) ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := by
      have : j₁ + 1 ≤ j₂ := hlt
      calc (2 : ℝ) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ (j₁ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps.le
      linarith
    linarith [h1.2, h2.1, hexp]
  · have hpow : (2 : ℝ) * (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ j₁ := by
      have : j₂ + 1 ≤ j₁ := hgt
      calc (2 : ℝ) * (2 : ℝ) ^ j₂ = (2 : ℝ) ^ (j₂ + 1) := by rw [pow_succ, mul_comm]
        _ ≤ (2 : ℝ) ^ j₁ := pow_le_pow_right₀ (by norm_num) this
    have hexp : Real.exp (2 * ((2 : ℝ) ^ j₂ * (Real.log (H : ℝ)) ^ (ε / 8))) ≤
        Real.exp ((2 : ℝ) ^ j₁ * (Real.log (H : ℝ)) ^ (ε / 8)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hpow hLeps.le
      linarith
    linarith [h2.2, h1.1, hexp]

set_option maxHeartbeats 4000000 in
lemma squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f ∧
      ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [ArithmeticFunction.cardFactors_one]
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) := hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s, hcf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa s f hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert, Finset.card_insert_of_notMem ha]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_, ?_⟩
    · rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
      ext x; simp
    · rw [ArithmeticFunction.cardFactors_mul hpa.ne_zero hprod_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime hpa, hcf_s, add_comm]

/- An active product chooses one prime from each selected block. Disjoint
prime intervals make the choices recoverable from the product. -/
set_option maxHeartbeats 4000000 in
lemma activeProd_props {H K : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK : 1 ≤ K) {Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {a : ℕ} :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    (∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j) →
    Squarefree a ∧
      ArithmeticFunction.cardFactors a = K ∧
      (∀ k_div : ℕ, tauK k_div a = k_div ^ K) ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp (L ^ (ε / 8)) < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
  classical
  intro L inInt ⟨f, hf, ha_eq⟩
  rcases Finset.mem_powersetCard.mp hJp with ⟨hJp_sub, hJp_card⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLeps : (0 : ℝ) < L ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact inInt_disjoint hH hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, hpf, hcf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hpf hcf
  have ha0 : a ≠ 0 := hsq.ne_zero
  refine ⟨hsq, by rw [hcf, hJp_card], ?_, ?_, ?_, ?_⟩
  · intro k_div
    have ha_img : a = ∏ p ∈ Jp.image f, p := by
      rw [Finset.prod_image hinj, ha_eq]
    rw [ha_img, tauK_prod_distinct_primes k_div (Jp.image f) (by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact (hf j hj).1), Finset.card_image_of_injOn hinj, hJp_card]
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    rw [hpf] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hf j hj⟩
  · have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hfj₀ : Real.exp (L ^ (ε / 8)) < (f j₀ : ℝ) := by
      have h1 := (hf j₀ hj₀).2.2.1
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j₀ := one_le_pow₀ (by norm_num)
      have hexp : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j₀ * L ^ (ε / 8)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right h2j hLeps.le
        linarith
      linarith
    have hle_a : f j₀ ≤ a := by
      rw [ha_eq]
      exact Nat.le_of_dvd (Finset.prod_pos fun j hj => (hf j hj).1.pos)
        (Finset.dvd_prod_of_mem f hj₀)
    have hle_r : (f j₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_a
    linarith
  · set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    have hprod_le : (a : ℝ) ≤ Real.exp ((∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)) := by
      rw [ha_eq, Nat.cast_prod]
      calc
        ∏ j ∈ Jp, (f j : ℝ)
            ≤ ∏ j ∈ Jp, Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
              prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hf j hj).2.2.2)
        _ = Real.exp (∑ j ∈ Jp, 2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) := (Real.exp_sum _ _).symm
        _ = Real.exp ((∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)) := by
              congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_le : ∑ j ∈ Jp, 2 * (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ B := by
      have hsub : ∑ j ∈ Jp, (2 : ℝ) ^ j ≤ ∑ j ∈ Finset.range B, (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJp_sub fun _ _ _ => by positivity
      have hgeom : ∑ j ∈ Finset.range B, (2 : ℝ) ^ j = (2 : ℝ) ^ B - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      rw [← Finset.mul_sum]
      linarith
    have h2B : (2 : ℝ) ^ B ≤ L ^ (1 / 2 - ε / 4) := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
      have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
      have hB : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 := Nat.floor_le (by positivity)
      have hlog : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := (le_div_iff₀ hlog2).mp hB
      calc (2 : ℝ) ^ B = Real.exp ((B : ℝ) * Real.log 2) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        _ ≤ Real.exp ((1 / 2 - ε / 4) * Real.log L) := Real.exp_le_exp.mpr hlog
        _ = L ^ (1 / 2 - ε / 4) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
    refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
    calc
      (∑ j ∈ Jp, 2 * (2 : ℝ) ^ j) * L ^ (ε / 8)
          ≤ (2 * (2 : ℝ) ^ B) * L ^ (ε / 8) := mul_le_mul_of_nonneg_right hsum_le hLeps.le
      _ ≤ (2 * L ^ (1 / 2 - ε / 4)) * L ^ (ε / 8) := by gcongr
      _ = 2 * (L ^ (1 / 2 - ε / 4) * L ^ (ε / 8)) := by ring
      _ = 2 * L ^ (1 / 2 - ε / 8) := by rw [← Real.rpow_add hLpos]; congr 2; ring

open Classical in
set_option maxHeartbeats 4000000 in
lemma activeProd_div_card_eq_prod {H : ℕ} {ε : ℝ} (hH : 4 ≤ H)
    (T : Finset ℕ) {u : ℕ} (hu : 1 ≤ u) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isAct : Finset ℕ → ℕ → Prop := fun S a =>
      ∃ f : ℕ → ℕ, (∀ j ∈ S, inInt j (f j)) ∧ a = ∏ j ∈ S, f j
    (u.divisors.filter (isAct T)).card =
      ∏ j ∈ T, (u.primeFactors.filter (fun p => inInt j p)).card := by
  classical
  intro L inInt isAct
  induction T using Finset.induction with
  | empty =>
    have heq : u.divisors.filter (isAct ∅) = {1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors, isAct]
      constructor
      · rintro ⟨_, f, _, rfl⟩; simp
      · rintro rfl; exact ⟨⟨one_dvd u, by omega⟩, fun _ => 1, by simp, by simp⟩
    rw [heq, Finset.card_singleton, Finset.prod_empty]
  | @insert j₀ T hj₀ ih =>
    rw [Finset.prod_insert hj₀, ← ih, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
    · intro ⟨p, a'⟩ hpa'
      rcases Finset.mem_product.mp hpa' with ⟨hp, ha'⟩
      rcases Finset.mem_filter.mp hp with ⟨hpu, hpin⟩
      rcases Finset.mem_filter.mp ha' with ⟨ha'u, f, hf, rfl⟩
      have hnotdvd : ¬ p ∣ ∏ j ∈ T, f j := by
        intro hdvd
        obtain ⟨j, hj, hpj⟩ := prime_dvd_finset_prod hpin.1 T f hdvd
        have heq : p = f j := (Nat.prime_dvd_prime_iff_eq hpin.1 (hf j hj).1).mp hpj
        have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
        exact inInt_disjoint hH hjne ⟨hpin.2.2.1, hpin.2.2.2⟩
          (heq ▸ ⟨(hf j hj).2.2.1, (hf j hj).2.2.2⟩)
      have hcop : Nat.Coprime p (∏ j ∈ T, f j) := hpin.1.coprime_iff_not_dvd.mpr hnotdvd
      have hmul_dvd : p * ∏ j ∈ T, f j ∣ u :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpu) (Nat.dvd_of_mem_divisors ha'u)
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmul_dvd, by omega⟩,
        Function.update f j₀ p, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjT
        · simpa using hpin
        · have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hjT)
          simpa [Function.update_of_ne hne] using hf j hjT
      · rw [Finset.prod_insert hj₀, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        exact (Function.update_of_ne (fun h : j = j₀ => hj₀ (h ▸ hj)) p f).symm
    · intro ⟨p₁, a₁⟩ h1 ⟨p₂, a₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hp1, ha1⟩
      rcases Finset.mem_product.mp h2 with ⟨hp2, ha2⟩
      dsimp only at hp1 ha1 hp2 ha2 heq
      rcases Finset.mem_filter.mp hp1 with ⟨_, hpin1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, hpin2⟩
      rcases Finset.mem_filter.mp ha2 with ⟨_, f₂, hf₂, ha2_eq⟩
      have hp1_dvd : p₁ ∣ p₂ * a₂ := ⟨a₁, heq.symm⟩
      rcases hpin1.1.dvd_mul.mp hp1_dvd with hp12 | hp1a2
      · have hpeq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hpin1.1 hpin2.1).mp hp12
        subst hpeq
        have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left hpin1.1.pos heq
        subst haeq; rfl
      · exfalso
        rw [ha2_eq] at hp1a2
        obtain ⟨j, hj, hjd⟩ := prime_dvd_finset_prod hpin1.1 T f₂ hp1a2
        have hpeq : p₁ = f₂ j := (Nat.prime_dvd_prime_iff_eq hpin1.1 (hf₂ j hj).1).mp hjd
        have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hj)
        exact inInt_disjoint hH hjne ⟨hpin1.2.2.1, hpin1.2.2.2⟩
          (hpeq ▸ ⟨(hf₂ j hj).2.2.1, (hf₂ j hj).2.2.2⟩)
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hau, f, hf, rfl⟩
      have hdvd_u := Nat.dvd_of_mem_divisors hau
      rw [Finset.prod_insert hj₀] at hdvd_u ⊢
      have hpf0 : f j₀ ∈ u.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(hf j₀ (Finset.mem_insert_self j₀ T)).1,
          dvd_trans (dvd_mul_right _ _) hdvd_u, by omega⟩
      have ha'u : ∏ j ∈ T, f j ∈ u.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left _ _) hdvd_u, by omega⟩
      exact ⟨(f j₀, ∏ j ∈ T, f j),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpf0, hf j₀ (Finset.mem_insert_self j₀ T)⟩,
          Finset.mem_filter.mpr ⟨ha'u, f, fun j hj => hf j (Finset.mem_insert_of_mem hj), rfl⟩⟩, rfl⟩

open Classical in
set_option maxHeartbeats 4000000 in
lemma active_prime_square_tail_gk {m_div H : ℕ} (hm : 1 ≤ m_div) (hH : 4 ≤ H)
    {P₀ : ℝ} (hP₀ : 2 ≤ P₀) :
    let L := Real.log (H : ℝ)
    ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ P₀ < (p : ℝ) ∧ p ^ 2 ∣ u),
      (tauK m_div u : ℝ) * ((H - u).divisors.card : ℝ) ≤
      (m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2) / Real.sqrt (⌊P₀⌋₊ : ℝ) := by
  classical
  intro L
  set E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ P₀ < (p : ℝ) ∧ p ^ 2 ∣ u)
  set K := ⌊P₀⌋₊
  have hK1 : 1 ≤ K := Nat.le_floor (by norm_num; linarith)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK1
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq E
    (fun u => (tauK m_div u : ℝ)) (fun u => ((H - u).divisors.card : ℝ))
  have hF1 : ∑ u ∈ E, (tauK m_div u : ℝ) ^ 2 ≤
      (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ) := by
    have hcover : E ⊆ ((Finset.Icc (K + 1) H).filter Nat.Prime).biUnion
        (fun p => (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, p, hp, hpP₀, hp2⟩
      rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
      have hpK : K + 1 ≤ p := by
        have := (Nat.floor_lt (by linarith : 0 ≤ P₀)).mpr hpP₀; omega
      have hpH : p ≤ H := le_trans (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) p)
        (Nat.le_of_dvd hu0 hp2)) huH.le
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpK, hpH⟩, hp⟩,
        Finset.mem_filter.mpr ⟨huI, hp2⟩⟩
    have hper_p : ∀ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (tauK m_div u : ℝ) ^ 2 ≤
          (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2pos : 0 < p ^ 2 := pow_pos hpr.pos 2
      have hsub : ((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)).image (· / p ^ 2) ⊆
          Finset.Icc 1 (H / p ^ 2) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huI, hdvd⟩
        rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu0 hdvd) hp2pos,
          Nat.div_le_div_right huH.le⟩
      have hinj : Set.InjOn (· / p ^ 2) (((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        calc a = p ^ 2 * (a / p ^ 2) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
          _ = p ^ 2 * (b / p ^ 2) := by rw [hab]
          _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      have hterm : ∀ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
          (tauK m_div u : ℝ) ^ 2 ≤ (m_div : ℝ) ^ 4 * (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := by
        intro u hu
        have hdvd := (Finset.mem_filter.mp hu).2
        have hle_nat : tauK m_div u ≤ m_div ^ 2 * tauK m_div (u / p ^ 2) := by
          have hp2_le : tauK m_div (p ^ 2) ≤ m_div ^ 2 := by
            calc tauK m_div (p ^ 2) = tauK m_div (p * p) := by rw [sq]
              _ ≤ tauK m_div p * tauK m_div p := tauK_mul_le m_div p p
              _ = m_div ^ 2 := by rw [tauK_prime m_div p hpr, sq]
          calc tauK m_div u = tauK m_div (p ^ 2 * (u / p ^ 2)) := by rw [Nat.mul_div_cancel' hdvd]
            _ ≤ tauK m_div (p ^ 2) * tauK m_div (u / p ^ 2) := tauK_mul_le m_div _ _
            _ ≤ m_div ^ 2 * tauK m_div (u / p ^ 2) := Nat.mul_le_mul_right _ hp2_le
        have hle_r : (tauK m_div u : ℝ) ≤ (m_div : ℝ) ^ 2 * (tauK m_div (u / p ^ 2) : ℝ) := by
          exact_mod_cast hle_nat
        have hsq := pow_le_pow_left₀ (by positivity) hle_r 2
        calc (tauK m_div u : ℝ) ^ 2
            ≤ ((m_div : ℝ) ^ 2 * (tauK m_div (u / p ^ 2) : ℝ)) ^ 2 := hsq
          _ = (m_div : ℝ) ^ 4 * (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := by ring
      have htau := sum_tauK_sq_le m_div (H / p ^ 2) hm
      have hlog_le : Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) ≤ L := by
        apply Real.log_le_log (by positivity)
        apply max_le
        · exact_mod_cast Nat.div_le_self H (p ^ 2)
        · exact_mod_cast (by omega : 1 ≤ H)
      have hpow_le : (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ (m_div ^ 2 - 1) ≤
          (L + 1) ^ (m_div ^ 2) := by
        have h1 : (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ (m_div ^ 2 - 1) ≤
            (L + 1) ^ (m_div ^ 2 - 1) :=
          pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right ((H / p ^ 2 : ℕ) : ℝ) 1); linarith)
            (by linarith) _
        have h2 : (L + 1) ^ (m_div ^ 2 - 1) ≤ (L + 1) ^ (m_div ^ 2) :=
          pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
        exact le_trans h1 h2
      have hdiv_le : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / ((p : ℝ) ^ 2) := by
        have := (Nat.cast_div_le (m := H) (n := p ^ 2) (α := ℝ))
        simpa [Nat.cast_pow] using this
      calc
        ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (tauK m_div u : ℝ) ^ 2
            ≤ ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
                (m_div : ℝ) ^ 4 * (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = (m_div : ℝ) ^ 4 * ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u),
              (tauK m_div (u / p ^ 2) : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (m_div : ℝ) ^ 4 * ∑ v ∈ ((Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)).image (· / p ^ 2),
              (tauK m_div v : ℝ) ^ 2 := by
              congr 1
              exact (Finset.sum_image (f := fun v : ℕ => (tauK m_div v : ℝ) ^ 2)
                (g := (· / p ^ 2)) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ (m_div : ℝ) ^ 4 * ∑ v ∈ Finset.Icc 1 (H / p ^ 2), (tauK m_div v : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
        _ ≤ (m_div : ℝ) ^ 4 * (((H / p ^ 2 : ℕ) : ℝ) *
              (Real.log (max ((H / p ^ 2 : ℕ) : ℝ) 1) + 1) ^ (m_div ^ 2 - 1)) :=
              mul_le_mul_of_nonneg_left htau (by positivity)
        _ ≤ (m_div : ℝ) ^ 4 * (((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hdiv_le hpow_le
                (pow_nonneg (by have := Real.log_nonneg (le_max_right ((H / p ^ 2 : ℕ) : ℝ) 1); linarith) _)
                (by positivity)) (by positivity)
        _ = (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) := by ring
    calc
      ∑ u ∈ E, (tauK m_div u : ℝ) ^ 2
          ≤ ∑ u ∈ ((Finset.Icc (K + 1) H).filter Nat.Prime).biUnion
              (fun p => (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u)), (tauK m_div u : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
            ∑ u ∈ (Finset.Ioo 0 H).filter (fun u => p ^ 2 ∣ u), (tauK m_div u : ℝ) ^ 2 :=
            sum_biUnion_le_nonneg _ _ _ fun _ => by positivity
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) H).filter Nat.Prime,
            (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) :=
            Finset.sum_le_sum hper_p
      _ ≤ ∑ p ∈ Finset.Icc (K + 1) H,
            (m_div : ℝ) ^ 4 * ((H : ℝ) / ((p : ℝ) ^ 2)) * (L + 1) ^ (m_div ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) *
            ∑ p ∈ Finset.Icc (K + 1) H, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) * ((1 : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K H hK1) (by positivity)
      _ = (m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ) := by ring
  have hF2 : ∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 4 := by
    have hsub : E.image (fun u => H - u) ⊆ Finset.Icc 1 H := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1 with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun u => H - u) (E : Set ℕ) := by
      intro a ha b hb hab
      have haH := (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
      have hbH := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1).2
      dsimp only at hab; omega
    have htau2 : ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) ≤ (H : ℝ) * (L + 1) ^ 4 := by
      have h1 := sum_tauK_sq_le 2 H (by norm_num)
      rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at h1
      have h2 : ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) =
          ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun v _ => by rw [tauK_two]
      rw [h2]
      calc ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2
          ≤ (H : ℝ) * (L + 1) ^ (2 ^ 2 - 1) := h1
        _ ≤ (H : ℝ) * (L + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
    calc
      ∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2
          = ∑ v ∈ E.image (fun u => H - u), ((v.divisors.card : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun v : ℕ => (v.divisors.card : ℝ) ^ 2)
              (g := fun u => H - u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (H : ℝ) * (L + 1) ^ 4 := htau2
  have hsq : (∑ u ∈ E, (tauK m_div u : ℝ) * ((H - u).divisors.card : ℝ)) ^ 2 ≤
      ((m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2) / Real.sqrt (K : ℝ)) ^ 2 := by
    have hprod : (∑ u ∈ E, (tauK m_div u : ℝ) ^ 2) * (∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2) ≤
        ((m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ)) * ((H : ℝ) * (L + 1) ^ 4) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hpow_le : (L + 1) ^ (m_div ^ 2 + 4) ≤ (L + 1) ^ (2 * m_div ^ 2 + 4) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hrhs : ((m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2) / Real.sqrt (K : ℝ)) ^ 2 =
        (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (2 * m_div ^ 2 + 4) / (K : ℝ) := by
      rw [div_pow, Real.sq_sqrt hKpos.le]
      have hring : ((m_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (m_div ^ 2 + 2)) ^ 2 =
          (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * ((L + 1) ^ (m_div ^ 2 + 2)) ^ 2 := by ring
      rw [hring, ← pow_mul, show (m_div ^ 2 + 2) * 2 = 2 * m_div ^ 2 + 4 by ring]
    have hmid : ((m_div : ℝ) ^ 4 * (H : ℝ) * (L + 1) ^ (m_div ^ 2) / (K : ℝ)) *
          ((H : ℝ) * (L + 1) ^ 4) =
        (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (m_div ^ 2 + 4) / (K : ℝ) := by
      rw [pow_add]; ring
    rw [hrhs]
    calc (∑ u ∈ E, (tauK m_div u : ℝ) * ((H - u).divisors.card : ℝ)) ^ 2
        ≤ (∑ u ∈ E, (tauK m_div u : ℝ) ^ 2) * (∑ u ∈ E, ((H - u).divisors.card : ℝ) ^ 2) := hCS
      _ ≤ (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (m_div ^ 2 + 4) / (K : ℝ) := hprod.trans_eq hmid
      _ ≤ (m_div : ℝ) ^ 4 * (H : ℝ) ^ 2 * (L + 1) ^ (2 * m_div ^ 2 + 4) / (K : ℝ) := by
            gcongr
  exact le_of_sq_le_sq hsq (by positivity)

/- The count of possible extractions supplies the denominator in Ramaré’s
identity. Excluding an active prime square makes the extracted factors coprime
to the residual Möbius argument. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma ramare_active_core {H K : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hK : 1 ≤ K) {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {a q : ℕ} (hq : 1 ≤ q) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let pat_q := fun m : ℕ =>
      let S := (Finset.range B).filter (fun j => hitBlock ε H j m ∨ j ∈ Jp)
      S.filter (fun j => (S.filter (· < j)).card < J.card) = J
    let isActiveProd := fun x : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ x = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    isActiveProd a → noActiveSq (a * q) →
      Nat.Coprime a q ∧
      ((a * q).divisors.filter isActiveProd).card =
        ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1) ∧
      (patBlock ε H J (a * q) ↔ pat_q q) ∧
      (ArithmeticFunction.moebius (a * q) : ℝ) = (-1 : ℝ) ^ K * (ArithmeticFunction.moebius q : ℝ) := by
  classical
  intro L B inInt pat_q isActiveProd noActiveSq ha hnosq
  obtain ⟨f, hf, ha_eq⟩ := ha
  obtain ⟨hsq_a, hcf_a, _, hpa, _, _⟩ := activeProd_props hH hε0 hε1 hK hJp ⟨f, hf, ha_eq⟩
  have ha0 : a ≠ 0 := hsq_a.ne_zero
  have haq_pos : 1 ≤ a * q := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
  have hLpos : 0 < L := by linarith [one_lt_log_of_four_le hH]
  have hLeps : 0 < L ^ (ε / 8) := Real.rpow_pos_of_pos hLpos _
  have hcop : Nat.Coprime a q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd a q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpa' : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpq' : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    obtain ⟨j, hj, hpin⟩ := hpa p hp hpa'
    have hpgt : Real.exp (L ^ (ε / 8)) < (p : ℝ) := by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hexp : Real.exp (L ^ (ε / 8)) ≤ Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) :=
        Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_right h2j hLeps.le; linarith)
      linarith [hpin.2.2.1]
    have hp2 : p ^ 2 ∣ a * q := by rw [sq]; exact mul_dvd_mul hpa' hpq'
    exact hnosq p hp hpgt hp2
  have hcard_eq : ((a * q).divisors.filter isActiveProd).card =
      ∏ j ∈ Jp, ((q.primeFactors.filter (fun p => inInt j p)).card + 1) := by
    rw [activeProd_div_card_eq_prod (ε := ε) hH Jp haq_pos]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hpf : (a * q).primeFactors = a.primeFactors ∪ q.primeFactors :=
      Nat.primeFactors_mul ha0 (by omega)
    have hdisj : Disjoint (a.primeFactors.filter (fun p => inInt j p))
        (q.primeFactors.filter (fun p => inInt j p)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcop.disjoint_primeFactors
    have haf_eq : a.primeFactors.filter (fun p => inInt j p) = {f j} := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hp, hpda, _⟩, hpin⟩
        obtain ⟨j', hj', hpin'⟩ := hpa p hp hpda
        have hjj' : j = j' := by
          by_contra hne
          exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
        subst hjj'
        rw [ha_eq] at hpda
        obtain ⟨j₂, hj₂, hpj₂⟩ := prime_dvd_finset_prod hp Jp f hpda
        have hpeq : p = f j₂ := (Nat.prime_dvd_prime_iff_eq hp (hf j₂ hj₂).1).mp hpj₂
        have hjj₂ : j = j₂ := by
          by_contra hne
          exact inInt_disjoint hH hne ⟨hpin.2.2.1, hpin.2.2.2⟩
            (hpeq ▸ ⟨(hf j₂ hj₂).2.2.1, (hf j₂ hj₂).2.2.2⟩)
        subst hjj₂; exact hpeq
      · rintro rfl
        refine ⟨⟨(hf j hj).1, ?_, ha0⟩, hf j hj⟩
        rw [ha_eq]; exact Finset.dvd_prod_of_mem f hj
    rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint hdisj, haf_eq, Finset.card_singleton, add_comm]
  have hpat_iff : patBlock ε H J (a * q) ↔ pat_q q := by
    have hSeq : (Finset.range B).filter (fun j => hitBlock ε H j (a * q)) =
        (Finset.range B).filter (fun j => hitBlock ε H j q ∨ j ∈ Jp) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨p, hpr, hpH, hlo, hhi, hpaq⟩
        rcases hpr.dvd_mul.mp hpaq with hpda | hpdq
        · right
          obtain ⟨j', hj', hpin'⟩ := hpa p hpr hpda
          have hjj' : j = j' := by
            by_contra hne
            exact inInt_disjoint hH hne ⟨hlo, hhi⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
          exact hjj' ▸ hj'
        · left; exact ⟨p, hpr, hpH, hlo, hhi, hpdq⟩
      · rintro (⟨p, hpr, hpH, hlo, hhi, hpdq⟩ | hjJp)
        · exact ⟨p, hpr, hpH, hlo, hhi, dvd_mul_of_dvd_right hpdq a⟩
        · have hfj := hf j hjJp
          exact ⟨f j, hfj.1, hfj.2.1, hfj.2.2.1, hfj.2.2.2,
            dvd_mul_of_dvd_left (ha_eq ▸ Finset.dvd_prod_of_mem f hjJp) q⟩
    unfold patBlock
    simp only [pat_q, B, L]
    rw [hSeq]
  have hmu_eq : (ArithmeticFunction.moebius (a * q) : ℝ) =
      (-1 : ℝ) ^ K * (ArithmeticFunction.moebius q : ℝ) := by
    have h1 : ArithmeticFunction.moebius (a * q) =
        ArithmeticFunction.moebius a * ArithmeticFunction.moebius q :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have h2 : ArithmeticFunction.moebius a = (-1 : ℤ) ^ K := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_a, hcf_a]
    rw [h1, h2]; push_cast; rfl
  exact ⟨hcop, hcard_eq, hpat_iff, hmu_eq⟩

open Classical in
set_option maxHeartbeats 4000000 in
lemma ramare_drop_noActiveSq_err_gk {k_div H M₁ M₂ N₁ N₂ Y : ℕ} {ε C_β F_max : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hM2N2 : M₂ * N₂ < H) (hFmax : 0 ≤ F_max)
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    {I_M I_N A_Y : Finset ℕ}
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    {η : ℝ → ℝ} (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    {b f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf_q : ∀ q, |f_q q| ≤ F_max * (tauK k_div q : ℝ)) :
    let L := Real.log (H : ℝ)
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    |(∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) -
     (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0)| ≤
      L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
        Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
  classical
  intro L noActiveSq
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hsub_eq :
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) -
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) =
      ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ ¬ noActiveSq (H - m * n) then
          -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
        else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun a _ => by
        by_cases h1 : a ∣ H - m * n <;> by_cases h2 : noActiveSq (H - m * n) <;> simp [h1, h2]
  rw [hsub_eq]
  set E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ∣ u)
  have hstep1 :
      |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) ∧ ¬ noActiveSq (H - m * n) then
          -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
        else 0| ≤
      L ^ C_β * F_max * ∑ m ∈ I_M, ∑ n ∈ I_N,
        if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0 := by
    calc
      |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _|
          ≤ ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, |_| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ =>
                Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ m ∈ I_M, ∑ n ∈ I_N,
            (L ^ C_β * F_max) *
              (if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
            have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
              (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
            have hu1 : 1 ≤ H - m * n := by omega
            by_cases hnsq : noActiveSq (H - m * n)
            · simp [hnsq]
            · simp only [hnsq, not_false_eq_true, and_true, ↓reduceIte]
              have hsubD : A_Y.filter (fun a => a ∣ H - m * n) ⊆ (H - m * n).divisors := fun a ha =>
                Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, by omega⟩
              have heq_f :
                  ∑ a ∈ A_Y, |if a ∣ H - m * n then
                      -(f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n))
                      else 0| =
                    ∑ a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                      |f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)| := by
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
              rw [heq_f]
              have htau_prod : ((H - m * n).divisors.card : ℝ) * (tauK k_div (H - m * n) : ℝ) ≤
                  (tauK (2 * k_div) (H - m * n) : ℝ) := by
                rw [← tauK_two]
                exact_mod_cast tauK_mul_tauK_le 2 k_div (H - m * n)
              calc
                ∑ a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                    |f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)|
                    ≤ ∑ _a ∈ A_Y.filter (fun a => a ∣ H - m * n),
                        (L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ)) := by
                      refine Finset.sum_le_sum fun a ha => ?_
                      have hadvd : a ∣ H - m * n := (Finset.mem_filter.mp ha).2
                      have htau_div : (tauK k_div ((H - m * n) / a) : ℝ) ≤ (tauK k_div (H - m * n) : ℝ) := by
                        exact_mod_cast tauK_le_of_dvd hkd (Nat.div_dvd_of_dvd hadvd) hu1
                      rw [abs_mul, abs_mul, abs_mul]
                      have h1 : |f_q ((H - m * n) / a)| ≤ F_max * (tauK k_div (H - m * n) : ℝ) :=
                        (hf_q _).trans (mul_le_mul_of_nonneg_left htau_div hFmax)
                      have h2 : |η ((a : ℝ) / (Y : ℝ))| ≤ 1 := by
                        rw [abs_of_nonneg (hη_range _).1]; exact (hη_range _).2
                      have h3 := abs_moebius_real_le_one m
                      have h23 : |η ((a : ℝ) / (Y : ℝ))| * |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 :=
                        (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                      have h23b : |η ((a : ℝ) / (Y : ℝ))| * |(ArithmeticFunction.moebius m : ℝ)| * |b n| ≤
                          L ^ C_β :=
                        le_trans (mul_le_of_le_one_left (abs_nonneg _) h23) (hb n)
                      calc |f_q ((H - m * n) / a)| *
                            (|η ((a : ℝ) / (Y : ℝ))| * |(ArithmeticFunction.moebius m : ℝ)| * |b n|)
                          ≤ (F_max * (tauK k_div (H - m * n) : ℝ)) * L ^ C_β :=
                            mul_le_mul h1 h23b (by positivity) (by positivity)
                        _ = L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ) := by ring
                _ = ((A_Y.filter (fun a => a ∣ H - m * n)).card : ℝ) *
                      (L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((H - m * n).divisors.card : ℝ) *
                      (L ^ C_β * F_max * (tauK k_div (H - m * n) : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubD) (by positivity)
                _ = (L ^ C_β * F_max) * (((H - m * n).divisors.card : ℝ) * (tauK k_div (H - m * n) : ℝ)) := by
                      ring
                _ ≤ (L ^ C_β * F_max) * (tauK (2 * k_div) (H - m * n) : ℝ) :=
                      mul_le_mul_of_nonneg_left htau_prod (by positivity)
      _ = L ^ C_β * F_max * ∑ m ∈ I_M, ∑ n ∈ I_N,
            if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  have hstep2 :
      ∑ m ∈ I_M, ∑ n ∈ I_N,
        (if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0) ≤
      ∑ u ∈ E, (tauK (2 * k_div) u : ℝ) * ((H - u).divisors.card : ℝ) := by
    set P_bad := (I_M ×ˢ I_N).filter (fun p => ¬ noActiveSq (H - p.1 * p.2))
    have hPeq : ∑ m ∈ I_M, ∑ n ∈ I_N,
          (if ¬ noActiveSq (H - m * n) then (tauK (2 * k_div) (H - m * n) : ℝ) else 0) =
        ∑ p ∈ P_bad, (tauK (2 * k_div) (H - p.1 * p.2) : ℝ) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    rw [hPeq]
    have hmaps : ∀ p ∈ P_bad, H - p.1 * p.2 ∈ E := by
      intro ⟨m, n⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hnsq⟩
      dsimp only at hprod hnsq ⊢
      rcases Finset.mem_product.mp hprod with ⟨hm, hn⟩
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (hIM_sub hm)).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (hIN_sub hn)).1; omega
      have hmn_pos : 0 < m * n := Nat.mul_pos hm1 hn1
      have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
        (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
      simp only [noActiveSq] at hnsq
      push Not at hnsq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hnsq⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    have hfib : ∑ p ∈ P_bad.filter (fun p => H - p.1 * p.2 = u), (tauK (2 * k_div) (H - p.1 * p.2) : ℝ) =
        ((P_bad.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK (2 * k_div) u : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have huH : u < H := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1).2
    have hcard : (P_bad.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      have hsub : (P_bad.filter (fun p => H - p.1 * p.2 = u)).image Prod.fst ⊆ (H - u).divisors := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨⟨m', n'⟩, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpP, hueq⟩
        dsimp only at hpP hueq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hpP).1 with ⟨hm', hn'⟩
        have hmn_lt : m' * n' < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm')).2 (Finset.mem_Ioc.mp (hIN_sub hn')).2) hM2N2
        have hmneq : m' * n' = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨n', hmneq.symm⟩, by omega⟩
      have hinj : Set.InjOn Prod.fst ((P_bad.filter (fun p => H - p.1 * p.2 = u)) : Set (ℕ × ℕ)) := by
        intro ⟨m₁, n₁⟩ h1 ⟨m₂, n₂⟩ h2 heq
        dsimp only at heq
        subst heq
        rcases Finset.mem_filter.mp h1 with ⟨hp1, hu1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hp2, hu2⟩
        dsimp only at hp1 hu1 hp2 hu2
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp1).1 with ⟨hm1, hn1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨hm2, hn2⟩
        have hm1_pos : 0 < m₁ := by have := (Finset.mem_Ioc.mp (hIM_sub hm1)).1; omega
        have hmn1_lt : m₁ * n₁ < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm1)).2 (Finset.mem_Ioc.mp (hIN_sub hn1)).2) hM2N2
        have hmn2_lt : m₁ * n₂ < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm2)).2 (Finset.mem_Ioc.mp (hIN_sub hn2)).2) hM2N2
        have hmul_eq : m₁ * n₁ = m₁ * n₂ := by omega
        have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hm1_pos hmul_eq
        subst hn_eq; rfl
      calc (P_bad.filter (fun p => H - p.1 * p.2 = u)).card
          = ((P_bad.filter (fun p => H - p.1 * p.2 = u)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H - u).divisors.card := Finset.card_le_card hsub
    exact_mod_cast hcard
  have htail := active_prime_square_tail_gk (m_div := 2 * k_div) (by omega) hH hexp_ge2
  calc
    |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _|
        ≤ L ^ C_β * F_max * ∑ u ∈ E, (tauK (2 * k_div) u : ℝ) * ((H - u).divisors.card : ℝ) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ L ^ C_β * F_max * (((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
    _ = L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ ((2 * k_div) ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by ring

/- The k least indices give a deterministic choice when more than k blocks
are available. This choice is used again after a factor is extracted. -/
def smallestK (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun j => (S.filter (· < j)).card < k)

set_option maxHeartbeats 4000000 in
lemma smallestK_subset (k : ℕ) (S : Finset ℕ) : smallestK k S ⊆ S :=
  Finset.filter_subset _ _

set_option maxHeartbeats 4000000 in
lemma smallestK_card (k : ℕ) (S : Finset ℕ) (hk : k ≤ S.card) :
    (smallestK k S).card = k := by
  induction hn : S.card generalizing S with
  | zero =>
    have : k = 0 := by omega
    subst this
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS; simp [smallestK]
  | succ n ih =>
    by_cases hkeq : k = n + 1
    · subst hkeq
      have heq : smallestK (n + 1) S = S := by
        ext j; simp only [smallestK, Finset.mem_filter, and_iff_left_iff_imp]
        intro hj
        have hss : S.filter (· < j) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
          have : j ∈ S.filter (· < j) := he.symm ▸ hj
          exact lt_irrefl j (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hss
        omega
      rw [heq, hn]
    · have hk_le : k ≤ n := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hSne
      have hmS : m ∈ S := Finset.max'_mem S hSne
      set S' := S.erase m
      have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hmS, hn]; omega
      have hlt_m : ∀ j ∈ S', j < m := fun j hj => by
        rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
        exact lt_of_le_of_ne (Finset.le_max' S j hjS) hne
      have heq : smallestK k S = smallestK k S' := by
        ext j
        simp only [smallestK, Finset.mem_filter]
        constructor
        · rintro ⟨hjS, hcard⟩
          have hne : j ≠ m := by
            intro hjm
            subst hjm
            have hfm : S.filter (· < m) = S' := by
              ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hxS, hxm⟩; exact ⟨ne_of_lt hxm, hxS⟩
              · rintro ⟨hne, hxS⟩; exact ⟨hxS, lt_of_le_of_ne (Finset.le_max' S x hxS) hne⟩
            rw [hfm, hS'card] at hcard
            omega
          have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hne, hjS⟩
          have hfeq : S'.filter (· < j) = S.filter (· < j) := by
            ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hxS⟩, hxj⟩; exact ⟨hxS, hxj⟩
            · rintro ⟨hxS, hxj⟩
              have hxm : x ≠ m := ne_of_lt (lt_trans hxj (hlt_m j hjS'))
              exact ⟨⟨hxm, hxS⟩, hxj⟩
          rw [hfeq]; exact ⟨hjS', hcard⟩
        · rintro ⟨hjS', hcard⟩
          have hjS : j ∈ S := Finset.mem_of_mem_erase hjS'
          have hfeq : S.filter (· < j) = S'.filter (· < j) := by
            ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hxS, hxj⟩
              have hxm : x ≠ m := ne_of_lt (lt_trans hxj (hlt_m j hjS'))
              exact ⟨⟨hxm, hxS⟩, hxj⟩
            · rintro ⟨⟨_, hxS⟩, hxj⟩; exact ⟨hxS, hxj⟩
          rw [hfeq]; exact ⟨hjS, hcard⟩
      rw [heq]
      exact ih S' (hS'card.symm ▸ hk_le) hS'card

set_option maxHeartbeats 4000000 in
lemma u_slice_partition_Ioc {H Y_u K_U : ℕ} (hH : 4 ≤ H) (hYu : Y_u ≤ H - 1) (hKU : 1 ≤ K_U)
    (f : ℕ → ℝ) :
    let step_U := H / K_U + 1
    let U_pt := fun i : ℕ => min (H - 1) (Y_u + i * step_U)
    ∑ u ∈ Finset.Ioc Y_u (H - 1), f u =
      ∑ i ∈ Finset.range K_U, ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)), f u := by
  intro step_U U_pt
  have hprefix : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, ∑ u ∈ Finset.Ioc (U_pt i) (U_pt (i + 1)), f u =
        ∑ u ∈ Finset.Ioc Y_u (U_pt n), f u := by
    intro n
    induction n with
    | zero =>
      have h0 : U_pt 0 = Y_u := by simp only [U_pt, zero_mul, add_zero]; omega
      rw [Finset.range_zero, Finset.sum_empty, h0, Finset.Ioc_self, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hm_ge : Y_u ≤ U_pt m := le_min hYu (Nat.le_add_right Y_u _)
      have hm_le : U_pt m ≤ U_pt (m + 1) :=
        min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right step_U (Nat.le_succ m)) Y_u)
      have hunion : Finset.Ioc Y_u (U_pt (m + 1)) = Finset.Ioc Y_u (U_pt m) ∪ Finset.Ioc (U_pt m) (U_pt (m + 1)) := by
        ext u; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc Y_u (U_pt m)) (Finset.Ioc (U_pt m) (U_pt (m + 1))) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hunion, Finset.sum_union hdisj]
  rw [hprefix K_U]
  have htop : U_pt K_U = H - 1 := by
    simp only [U_pt, step_U]
    have hmul : H ≤ K_U * (H / K_U + 1) := by
      have hdm := Nat.div_add_mod H K_U
      have hmod : H % K_U < K_U := Nat.mod_lt H (by omega)
      nlinarith
    omega
  rw [htop]

open Classical in
noncomputable def B_hit (ε : ℝ) (H : ℕ) (J' : Finset ℕ) (n : ℕ) : Finset ℕ :=
  J'.filter (fun j => hitBlock ε H j n)

open Classical in
set_option maxHeartbeats 4000000 in
lemma B_hit_subset (ε : ℝ) (H : ℕ) (J' : Finset ℕ) (n : ℕ) :
    B_hit ε H J' n ⊆ J' :=
  Finset.filter_subset _ _

open Classical in
set_option maxHeartbeats 4000000 in
lemma hitBlock_of_patBlock {ε : ℝ} {H : ℕ} {J : Finset ℕ} {u j : ℕ}
    (hpat : patBlock ε H J u) (hj : j ∈ J) : hitBlock ε H j u := by
  unfold patBlock at hpat
  dsimp only at hpat
  set B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  have hsub : ((Finset.range B).filter (fun j' => hitBlock ε H j' u)).filter
      (fun j' => (((Finset.range B).filter (fun j' => hitBlock ε H j' u)).filter (· < j')).card < J.card) ⊆
      (Finset.range B).filter (fun j' => hitBlock ε H j' u) := Finset.filter_subset _ _
  exact (Finset.mem_filter.mp (hsub (by rwa [hpat]))).2

open Classical in
set_option maxHeartbeats 4000000 in
lemma B_hit_mul_activeProd {H K₀ : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 1 ≤ K₀) {J' J₀ : Finset ℕ}
    (hJ₀ : J₀ ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K₀)
    (hJ₀sub : J₀ ⊆ J') {a m : ℕ} :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun x : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ J₀, inInt j (f j)) ∧ x = ∏ j ∈ J₀, f j
    isActiveProd a →
      B_hit ε H J' (a * m) = J₀ ∪ B_hit ε H J' m := by
  classical
  intro L inInt isActiveProd ha
  obtain ⟨f, hf, ha_eq⟩ := ha
  obtain ⟨_, _, _, hpa, _, _⟩ := activeProd_props hH hε0 hε1 hK₀ hJ₀ ⟨f, hf, ha_eq⟩
  ext j
  simp only [B_hit, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hjJ', p, hpr, hpH, hlo, hhi, hpam⟩
    rcases hpr.dvd_mul.mp hpam with hpa' | hpm
    · left
      obtain ⟨j', hj', hpin'⟩ := hpa p hpr hpa'
      have hjj' : j = j' := by
        by_contra hne
        exact inInt_disjoint hH hne ⟨hlo, hhi⟩ ⟨hpin'.2.2.1, hpin'.2.2.2⟩
      exact hjj' ▸ hj'
    · exact Or.inr ⟨hjJ', p, hpr, hpH, hlo, hhi, hpm⟩
  · rintro (hj₀ | ⟨hjJ', p, hpr, hpH, hlo, hhi, hpm⟩)
    · have hfj := hf j hj₀
      refine ⟨hJ₀sub hj₀, f j, hfj.1, hfj.2.1, hfj.2.2.1, hfj.2.2.2, ?_⟩
      exact dvd_mul_of_dvd_left (ha_eq ▸ Finset.dvd_prod_of_mem f hj₀) m
    · exact ⟨hjJ', p, hpr, hpH, hlo, hhi, dvd_mul_of_dvd_right hpm a⟩

end ShiftedPrimeWindow
