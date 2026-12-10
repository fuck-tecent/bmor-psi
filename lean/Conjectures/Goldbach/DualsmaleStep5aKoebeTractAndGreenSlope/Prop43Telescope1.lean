import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.CoalescencePhases2

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

structure SideSchedule (z₀ : ℂ) (r₀ R_end c_min : ℝ) where
  W : Fin 3 → ℂ → ℝ
  Rad : Fin 3 → ℝ
  E : Fin 3 → ℝ
  active : Fin 3 → Bool
  a : Fin 3 → ℝ
  b : Fin 3 → ℝ
  gap1 : ℝ × ℝ
  gap2 : ℝ × ℝ
  hphase : ∀ j, active j = true → IsSubharmonicPhase (W j) z₀ (Rad j)
  hrad : ∀ j, active j = true → b j < Rad j
  horder : ∀ j, active j = true → r₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ R_end
  hE_lo : ∀ j, active j = true → c_min ≤ dirichletEnergy (W j) z₀ (a j)
  hE_hi : ∀ j, active j = true → dirichletEnergy (W j) z₀ (b j) ≤ E j
  hE_pos : ∀ j, 0 < E j
  hgap1_ok : 0 < gap1.1 ∧ gap1.1 ≤ gap1.2 ∧ gap1.2 ≤ 18 * gap1.1
  hgap2_ok : 0 < gap2.1 ∧ gap2.1 ≤ gap2.2 ∧ gap2.2 ≤ 18 * gap2.1
  hcover : ∀ x ∈ Set.Ioo r₀ R_end,
    x ∈ Set.Icc gap1.1 gap1.2 ∨ x ∈ Set.Icc gap2.1 gap2.2 ∨
    ∃ j : Fin 3, active j = true ∧ x ∈ Set.Ioo (a j) (b j)

set_option maxHeartbeats 800000 in

theorem three_phase_switching_telescope
    {r₀ R_end c_P E_P c_min : ℝ} (hr₀ : 0 < r₀) (hR_gt : r₀ < R_end)
    (hcP : 0 < c_P) (hEP : 0 < E_P) (hcmin : 0 < c_min)
    {P_ph : ℂ → ℝ} (hP : IsSubharmonicPhase P_ph 0 (2 * R_end))
    (hP_lo : c_P ≤ dirichletEnergy P_ph 0 r₀)
    (hP_hi : dirichletEnergy P_ph 0 R_end ≤ E_P)
    (S₁ S₂ : SideSchedule 0 r₀ R_end c_min)
    (hdisj_P1 : ∀ j, S₁.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S₁.Rad j), P_ph z * S₁.W j z = 0)
    (hdisj_P2 : ∀ j, S₂.active j = true → ∀ z ∈ Metric.ball (0 : ℂ) (S₂.Rad j), P_ph z * S₂.W j z = 0)
    (hdisj_12 : ∀ j₁ j₂, S₁.active j₁ = true → S₂.active j₂ = true →
      ∀ z ∈ Metric.ball (0 : ℂ) (min (S₁.Rad j₁) (S₂.Rad j₂)), S₁.W j₁ z * S₂.W j₂ z = 0) :
    (R_end / ((18 : ℝ) ^ 4 * r₀)) ^ 9 ≤
      (E_P / c_P) *
        (∏ j : Fin 3, max 1 (S₁.E j / c_min)) *
        (∏ j : Fin 3, max 1 (S₂.E j / c_min)) := by

  let clip : ℝ → ℝ := fun x => max r₀ (min R_end x)
  let rawPts : Finset ℝ :=
    {r₀, R_end,
     clip S₁.gap1.1, clip S₁.gap1.2, clip S₁.gap2.1, clip S₁.gap2.2,
     clip S₂.gap1.1, clip S₂.gap1.2, clip S₂.gap2.1, clip S₂.gap2.2,
     clip (S₁.a 0), clip (S₁.b 0), clip (S₁.a 1), clip (S₁.b 1), clip (S₁.a 2), clip (S₁.b 2),
     clip (S₂.a 0), clip (S₂.b 0), clip (S₂.a 1), clip (S₂.b 1), clip (S₂.a 2), clip (S₂.b 2)}
  have hraw_sub : ∀ x ∈ rawPts, x ∈ Set.Icc r₀ R_end := by
    intro x hx
    have hclip : ∀ y, clip y ∈ Set.Icc r₀ R_end := fun y =>
      ⟨le_max_left _ _, max_le hR_gt.le (min_le_left _ _)⟩
    simp only [rawPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, hR_gt.le⟩
    · exact ⟨hR_gt.le, le_rfl⟩
    all_goals exact hclip _
  let pts : List ℝ := rawPts.sort (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· < ·) := by
    have h1 := rawPts.pairwise_sort (· ≤ ·)
    have hnd := rawPts.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
        (fun heq => (Nat.ne_of_lt hij) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))))
  have hpts_len : 2 ≤ pts.length := by
    have hr0_mem : r₀ ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    have hR_mem : R_end ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    have hne : r₀ ≠ R_end := hR_gt.ne
    rcases pts with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · simp at hr0_mem
    · simp at hr0_mem hR_mem; exact (hne (hr0_mem.trans hR_mem.symm)).elim
    · simp
  let m : ℕ := pts.length - 1
  have hm_pos : 1 ≤ m := by omega
  let x : Fin (m + 1) → ℝ := fun i => pts[i.1]'(by omega)
  have hx_strict : StrictMono x := fun i j hij =>
    List.pairwise_iff_getElem.mp hpts_sorted i.1 j.1 (by omega) (by omega) hij
  have hx0 : x ⟨0, by omega⟩ = r₀ := by
    have hmem : r₀ ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    have hge : r₀ ≤ x ⟨0, by omega⟩ := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hle : x ⟨0, by omega⟩ ≤ r₀ := by
      conv_rhs => rw [← hkeq]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_rfl
      · exact (hx_strict (show (⟨0, by omega⟩ : Fin (m + 1)) < ⟨k, by omega⟩ from hkpos)).le
    exact le_antisymm hle hge
  have hxm : x ⟨m, by omega⟩ = R_end := by
    have hmem : R_end ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr (by simp [rawPts])
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    have hle : x ⟨m, by omega⟩ ≤ R_end := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    have hge : R_end ≤ x ⟨m, by omega⟩ := by
      conv_lhs => rw [← hkeq]
      rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hklt
      · exact le_rfl
      · exact (hx_strict (show (⟨k, by omega⟩ : Fin (m + 1)) < ⟨m, by omega⟩ from hklt)).le
    exact le_antisymm hle hge
  have hx_pos : ∀ i : Fin (m + 1), 0 < x i := fun i =>
    lt_of_lt_of_le hr₀ ((hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1)

  let u : Fin m → ℝ := fun k => x ⟨k.1, by omega⟩
  let v : Fin m → ℝ := fun k => x ⟨k.1 + 1, by omega⟩
  have huv_lt : ∀ k : Fin m, u k < v k := fun k => hx_strict (show (⟨k.1, by omega⟩ : Fin (m + 1)) < ⟨k.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hu_pos : ∀ k : Fin m, 0 < u k := fun k => hx_pos ⟨k.1, by omega⟩
  have hv_pos : ∀ k : Fin m, 0 < v k := fun k => hx_pos ⟨k.1 + 1, by omega⟩
  have hprod_all : (∏ k : Fin m, v k / u k) = R_end / r₀ := by
    let term : ℕ → ℝ := fun k => if h : k < m then x ⟨k + 1, by omega⟩ / x ⟨k, by omega⟩ else 1
    have hind : ∀ n (hn : n ≤ m), (∏ k ∈ Finset.range n, term k) =
        x ⟨n, by omega⟩ / x ⟨0, by omega⟩ := by
      intro n hn
      induction n with
      | zero => simp; exact (div_self (hx_pos ⟨0, by omega⟩).ne').symm
      | succ n' ih =>
        rw [Finset.prod_range_succ, ih (by omega)]
        have hterm : term n' = x ⟨n' + 1, by omega⟩ / x ⟨n', by omega⟩ := dif_pos (by omega)
        rw [hterm]
        have hne : x ⟨n', by omega⟩ ≠ 0 := (hx_pos ⟨n', by omega⟩).ne'
        field_simp [hne, (hx_pos ⟨0, by omega⟩).ne']
    have h1 := hind m le_rfl
    rw [hxm, hx0] at h1
    rw [← h1, ← Fin.prod_univ_eq_prod_range term m]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [term, v, u]; rw [dif_pos k.2]

  let mid : Fin m → ℝ := fun k => (u k + v k) / 2
  have hmid_mem : ∀ k : Fin m, mid k ∈ Set.Ioo (u k) (v k) := fun k =>
    ⟨by dsimp [mid]; linarith [huv_lt k], by dsimp [mid]; linarith [huv_lt k]⟩
  have hno_pt_inside : ∀ (k : Fin m) (y : ℝ), y ∈ rawPts → ¬ (u k < y ∧ y < v k) := by
    intro k y hy ⟨h1, h2⟩
    obtain ⟨idx, hidx, hyeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
    have hidx' : idx < pts.length := hidx
    have hlt1 : k.1 < idx := by
      by_contra hle; push_neg at hle
      have : x ⟨idx, by omega⟩ ≤ u k := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hx_strict (show (⟨idx, by omega⟩ : Fin (m + 1)) < ⟨k.1, by omega⟩ from hlt)).le
      dsimp [x] at this; rw [hyeq] at this; linarith
    have hlt2 : idx < k.1 + 1 := by
      by_contra hle; push_neg at hle
      have : v k ≤ x ⟨idx, by omega⟩ := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (hx_strict (show (⟨k.1 + 1, by omega⟩ : Fin (m + 1)) < ⟨idx, by omega⟩ from hlt)).le
      dsimp [x] at this; rw [hyeq] at this; linarith
    omega

  have hinterval_sub : ∀ (k : Fin m) (p q : ℝ), clip p ∈ rawPts → clip q ∈ rawPts →
      p ≤ mid k → mid k ≤ q → p ≤ u k ∧ v k ≤ q := by
    intro k p q hp hq hpm hmq
    have hu_r0 : r₀ ≤ u k := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
    have hv_R : v k ≤ R_end := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
    constructor
    · by_contra hgt; push_neg at hgt
      have hclip_eq : clip p = p := by
        dsimp [clip]; rw [min_eq_right (by linarith [hmid_mem k |>.2]), max_eq_right (by linarith)]
      exact hno_pt_inside k p (hclip_eq ▸ hp) ⟨hgt, lt_of_le_of_lt hpm (hmid_mem k).2⟩
    · by_contra hlt; push_neg at hlt
      have hclip_eq : clip q = q := by
        dsimp [clip]; rw [min_eq_right (by linarith), max_eq_right (by linarith [(hmid_mem k).1])]
      exact hno_pt_inside k q (hclip_eq ▸ hq) ⟨lt_of_lt_of_le (hmid_mem k).1 hmq, hlt⟩

  let G11 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₁.gap1.1 S₁.gap1.2
  let G12 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₁.gap2.1 S₁.gap2.2
  let G21 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₂.gap1.1 S₂.gap1.2
  let G22 : Finset (Fin m) := Finset.univ.filter fun k => mid k ∈ Set.Icc S₂.gap2.1 S₂.gap2.2
  let Gap : Finset (Fin m) := G11 ∪ G12 ∪ G21 ∪ G22
  let Act : Finset (Fin m) := Finset.univ \ Gap

  have hgap_prod : ∀ (G : Finset (Fin m)) (p q : ℝ), 0 < p → q ≤ 18 * p →
      (∀ k ∈ G, p ≤ u k ∧ v k ≤ q) → (∏ k ∈ G, v k / u k) ≤ 18 := by
    intro G p q hp hq hsub

    have htele : ∀ (n : ℕ) (S : Finset (Fin m)), (∀ k ∈ S, k.1 < n) → (∀ k ∈ S, p ≤ u k) →
        (∏ k ∈ S, v k / u k) ≤ (if hne : S.Nonempty then v (S.max' hne) else p) / p := by
      intro n
      induction n with
      | zero =>
        intro S hlt _
        have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => Nat.not_lt_zero k.1 (hlt k hk)
        simp [hS0, div_self hp.ne']
      | succ n' ih =>
        intro S hlt hlo
        by_cases hne : S.Nonempty
        · set kM := S.max' hne
          have hkM_mem : kM ∈ S := Finset.max'_mem S hne
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hlt kM hkM_mem)) with hEq | hLt
          · let S' := S.erase kM
            have hS'_lt : ∀ k ∈ S', k.1 < n' := fun k hk => by
              have hle : k ≤ kM := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
              have hne' : k ≠ kM := Finset.ne_of_mem_erase hk
              have : k.1 < kM.1 := lt_of_le_of_ne hle (fun h => hne' (Fin.ext h))
              omega
            have hih := ih S' hS'_lt (fun k hk => hlo k (Finset.mem_of_mem_erase hk))
            rw [← Finset.mul_prod_erase S _ hkM_mem, dif_pos hne]
            by_cases hS'ne : S'.Nonempty
            · rw [dif_pos hS'ne] at hih
              have hk'lt : (S'.max' hS'ne).1 < kM.1 := by
                have := hS'_lt _ (Finset.max'_mem S' hS'ne); omega
              have hv_le_u : v (S'.max' hS'ne) ≤ u kM := by
                have hle_idx : (S'.max' hS'ne).1 + 1 ≤ kM.1 := hk'lt
                rcases eq_or_lt_of_le hle_idx with h1 | h1
                · have hfin : (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) = ⟨kM.1, by omega⟩ := Fin.ext h1
                  exact (congrArg x hfin).le
                · exact (hx_strict (show (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) < ⟨kM.1, by omega⟩ from h1)).le
              have h1 : (v kM / u kM) * (v (S'.max' hS'ne) / p) ≤ v kM / p := by
                have hpos1 : 0 < u kM := hu_pos kM
                have hpos2 : 0 < v kM := hv_pos kM
                have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv_le_u hp.le) (div_pos hpos2 hpos1).le
                have hsimp : (v kM / u kM) * (u kM / p) = v kM / p := by field_simp [hpos1.ne', hp.ne']
                linarith
              exact (mul_le_mul_of_nonneg_left hih (div_pos (hv_pos kM) (hu_pos kM)).le).trans h1
            · rw [dif_neg hS'ne, div_self hp.ne'] at hih
              have h1 : v kM / u kM ≤ v kM / p := div_le_div_of_nonneg_left (hv_pos kM).le hp (hlo kM hkM_mem)
              calc (v kM / u kM) * (∏ k ∈ S', v k / u k) ≤ (v kM / u kM) * 1 :=
                    mul_le_mul_of_nonneg_left hih (div_pos (hv_pos kM) (hu_pos kM)).le
                _ = v kM / u kM := mul_one _
                _ ≤ v kM / p := h1
          · exact ih S (fun k hk => lt_of_le_of_lt (Finset.le_max' S k hk) hLt) hlo
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne, div_self hp.ne']
    have h1 := htele m G (fun k _ => k.2) (fun k hk => (hsub k hk).1)
    by_cases hne : G.Nonempty
    · rw [dif_pos hne] at h1
      have h2 : v (G.max' hne) / p ≤ 18 := (div_le_iff₀ hp).mpr ((hsub _ (Finset.max'_mem G hne)).2.trans hq)
      exact h1.trans h2
    · rw [dif_neg hne, div_self hp.ne'] at h1; linarith
  have hGap_prod_le : (∏ k ∈ Gap, v k / u k) ≤ (18 : ℝ) ^ 4 := by
    have hterm_ge1 : ∀ k : Fin m, 1 ≤ v k / u k := fun k => (one_le_div (hu_pos k)).mpr (huv_lt k).le
    have hnn : ∀ S : Finset (Fin m), 0 ≤ ∏ k ∈ S, v k / u k := fun S =>
      Finset.prod_nonneg fun k _ => (div_pos (hv_pos k) (hu_pos k)).le
    have hone_le : ∀ S : Finset (Fin m), 1 ≤ ∏ k ∈ S, v k / u k := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.prod_insert ha]; nlinarith [hterm_ge1 a]
    have hsub_prod : ∀ A B : Finset (Fin m), (∏ k ∈ A ∪ B, v k / u k) ≤ (∏ k ∈ A, v k / u k) * (∏ k ∈ B, v k / u k) := fun A B => by
      rw [← Finset.prod_union_inter]
      have hge1 : 1 ≤ ∏ k ∈ A ∩ B, v k / u k := hone_le (A ∩ B)
      have hnnU : 0 ≤ ∏ k ∈ A ∪ B, v k / u k := hnn (A ∪ B)
      nlinarith
    have hG11 : (∏ k ∈ G11, v k / u k) ≤ 18 := hgap_prod G11 S₁.gap1.1 S₁.gap1.2 S₁.hgap1_ok.1 S₁.hgap1_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hG12 : (∏ k ∈ G12, v k / u k) ≤ 18 := hgap_prod G12 S₁.gap2.1 S₁.gap2.2 S₁.hgap2_ok.1 S₁.hgap2_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hG21 : (∏ k ∈ G21, v k / u k) ≤ 18 := hgap_prod G21 S₂.gap1.1 S₂.gap1.2 S₂.hgap1_ok.1 S₂.hgap1_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hG22 : (∏ k ∈ G22, v k / u k) ≤ 18 := hgap_prod G22 S₂.gap2.1 S₂.gap2.2 S₂.hgap2_ok.1 S₂.hgap2_ok.2.2
      fun k hk => hinterval_sub k _ _
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (by dsimp [rawPts]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
    have hp1 := hsub_prod (G11 ∪ G12 ∪ G21) G22
    have hp2 := hsub_prod (G11 ∪ G12) G21
    have hp3 := hsub_prod G11 G12
    calc (∏ k ∈ Gap, v k / u k)
        ≤ (∏ k ∈ G11 ∪ G12 ∪ G21, v k / u k) * (∏ k ∈ G22, v k / u k) := hp1
      _ ≤ ((∏ k ∈ G11 ∪ G12, v k / u k) * (∏ k ∈ G21, v k / u k)) * 18 :=
          mul_le_mul hp2 hG22 (hnn _) (mul_nonneg (hnn _) (hnn _))
      _ ≤ (((∏ k ∈ G11, v k / u k) * (∏ k ∈ G12, v k / u k)) * 18) * 18 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp3 hG21 (hnn _) (mul_nonneg (hnn _) (hnn _))) (by norm_num)
      _ ≤ ((18 * 18) * 18) * 18 := by
          have := mul_le_mul hG11 hG12 (hnn _) (by norm_num); nlinarith
      _ = (18 : ℝ) ^ 4 := by norm_num

  have hAct_prod_ge : R_end / ((18 : ℝ) ^ 4 * r₀) ≤ ∏ k ∈ Act, v k / u k := by
    have hsplit : (∏ k ∈ Act, v k / u k) * (∏ k ∈ Gap, v k / u k) = R_end / r₀ := by
      rw [← Finset.prod_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ Gap), hprod_all]
    have hGap_pos : 0 < ∏ k ∈ Gap, v k / u k := Finset.prod_pos fun k _ => div_pos (hv_pos k) (hu_pos k)
    rw [div_le_iff₀ (by positivity)]
    have h1 : R_end / r₀ ≤ (∏ k ∈ Act, v k / u k) * (18 : ℝ) ^ 4 := by
      rw [← hsplit]; exact mul_le_mul_of_nonneg_left hGap_prod_le (Finset.prod_nonneg fun k _ => (div_pos (hv_pos k) (hu_pos k)).le)
    have h2 := (div_le_iff₀ hr₀).mp h1
    nlinarith

  have hAct_cov : ∀ k ∈ Act,
      (∃ j₁ : Fin 3, S₁.active j₁ = true ∧ S₁.a j₁ ≤ u k ∧ v k ≤ S₁.b j₁) ∧
      (∃ j₂ : Fin 3, S₂.active j₂ = true ∧ S₂.a j₂ ≤ u k ∧ v k ≤ S₂.b j₂) := by
    intro k hk
    have hnotGap : k ∉ Gap := (Finset.mem_sdiff.mp hk).2
    have hmid_in : mid k ∈ Set.Ioo r₀ R_end :=
      ⟨lt_of_le_of_lt (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1 (hmid_mem k).1,
       lt_of_lt_of_le (hmid_mem k).2 (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2⟩
    constructor
    · rcases S₁.hcover (mid k) hmid_in with h1 | h2 | ⟨j₁, hj₁a, hj₁m⟩
      · exfalso; apply hnotGap
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩)))
      · exfalso; apply hnotGap
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩)))
      · have hpa : clip (S₁.a j₁) ∈ rawPts := by
          fin_cases j₁ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        have hpb : clip (S₁.b j₁) ∈ rawPts := by
          fin_cases j₁ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        obtain ⟨hlo, hhi⟩ := hinterval_sub k _ _ hpa hpb hj₁m.1.le hj₁m.2.le
        exact ⟨j₁, hj₁a, hlo, hhi⟩
    · rcases S₂.hcover (mid k) hmid_in with h1 | h2 | ⟨j₂, hj₂a, hj₂m⟩
      · exfalso; apply hnotGap
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
      · exfalso; apply hnotGap
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h2⟩)
      · have hpa : clip (S₂.a j₂) ∈ rawPts := by
          fin_cases j₂ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        have hpb : clip (S₂.b j₂) ∈ rawPts := by
          fin_cases j₂ <;> dsimp [rawPts] <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        obtain ⟨hlo, hhi⟩ := hinterval_sub k _ _ hpa hpb hj₂m.1.le hj₂m.2.le
        exact ⟨j₂, hj₂a, hlo, hhi⟩

  let c₁ : Fin m → Fin 3 := fun k => if hk : k ∈ Act then (hAct_cov k hk).1.choose else 0
  let c₂ : Fin m → Fin 3 := fun k => if hk : k ∈ Act then (hAct_cov k hk).2.choose else 0
  have hstep_k : ∀ k ∈ Act,
      (v k / u k) ^ 9 ≤
        (dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) *
        (dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) *
        (dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) := by
    intro k hk
    have hc1 : S₁.active (c₁ k) = true ∧ S₁.a (c₁ k) ≤ u k ∧ v k ≤ S₁.b (c₁ k) := by
      dsimp [c₁]; rw [dif_pos hk]; exact (hAct_cov k hk).1.choose_spec
    have hc2 : S₂.active (c₂ k) = true ∧ S₂.a (c₂ k) ≤ u k ∧ v k ≤ S₂.b (c₂ k) := by
      dsimp [c₂]; rw [dif_pos hk]; exact (hAct_cov k hk).2.choose_spec
    let Rk : ℝ := min (2 * R_end) (min (S₁.Rad (c₁ k)) (S₂.Rad (c₂ k)))
    have hvk_Rk : v k < Rk := by
      dsimp [Rk]
      have hv_R : v k ≤ R_end := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2
      exact lt_min (by linarith) (lt_min (lt_of_le_of_lt hc1.2.2 (S₁.hrad _ hc1.1))
        (lt_of_le_of_lt hc2.2.2 (S₂.hrad _ hc2.1)))
    let w3 : Fin 3 → ℂ → ℝ := fun i =>
      if i = 0 then P_ph else if i = 1 then S₁.W (c₁ k) else S₂.W (c₂ k)
    have hw3 : ∀ i : Fin 3, IsSubharmonicPhase (w3 i) 0 Rk := fun i => by
      fin_cases i
      · exact hP.mono_radius (min_le_left _ _)
      · exact (S₁.hphase _ hc1.1).mono_radius ((min_le_right _ _).trans (min_le_left _ _))
      · exact (S₂.hphase _ hc2.1).mono_radius ((min_le_right _ _).trans (min_le_right _ _))
    have hdisj3 : ∀ i j : Fin 3, i ≠ j → ∀ z ∈ Metric.ball (0 : ℂ) Rk, w3 i z * w3 j z = 0 := by
      intro i j hij z hz
      have hz1 : z ∈ Metric.ball (0 : ℂ) (S₁.Rad (c₁ k)) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz
      have hz2 : z ∈ Metric.ball (0 : ℂ) (S₂.Rad (c₂ k)) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz
      have hz12 : z ∈ Metric.ball (0 : ℂ) (min (S₁.Rad (c₁ k)) (S₂.Rad (c₂ k))) :=
        Metric.ball_subset_ball (min_le_right _ _) hz
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · dsimp [w3]; exact hdisj_P1 _ hc1.1 z hz1
      · dsimp [w3]; exact hdisj_P2 _ hc2.1 z hz2
      · dsimp [w3]; rw [mul_comm]; exact hdisj_P1 _ hc1.1 z hz1
      · exact absurd rfl hij
      · dsimp [w3]; exact hdisj_12 _ _ hc1.1 hc2.1 z hz12
      · dsimp [w3]; rw [mul_comm]; exact hdisj_P2 _ hc2.1 z hz2
      · dsimp [w3]; rw [mul_comm]; exact hdisj_12 _ _ hc1.1 hc2.1 z hz12
      · exact absurd rfl hij
    have hIpos3 : ∀ i : Fin 3, 0 < dirichletEnergy (w3 i) 0 (u k) := fun i => by
      fin_cases i
      · dsimp [w3]
        have hu_r0 : r₀ ≤ u k := (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1
        have hu_lt : u k < 2 * R_end := lt_of_lt_of_le (lt_of_lt_of_le (huv_lt k) (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2) (by linarith)
        exact lt_of_lt_of_le hcP (hP_lo.trans (hP.dirichletEnergy_mono hr₀ hu_r0 hu_lt))
      · dsimp [w3]
        have h1 := S₁.hE_lo (c₁ k) hc1.1
        have ha_pos : 0 < S₁.a (c₁ k) := lt_of_lt_of_le hr₀ (S₁.horder _ hc1.1).1
        have hu_lt : u k < S₁.Rad (c₁ k) := lt_trans (huv_lt k) (lt_of_le_of_lt hc1.2.2 (S₁.hrad _ hc1.1))
        exact lt_of_lt_of_le hcmin (h1.trans ((S₁.hphase _ hc1.1).dirichletEnergy_mono ha_pos hc1.2.1 hu_lt))
      · dsimp [w3]
        have h1 := S₂.hE_lo (c₂ k) hc2.1
        have ha_pos : 0 < S₂.a (c₂ k) := lt_of_lt_of_le hr₀ (S₂.horder _ hc2.1).1
        have hu_lt : u k < S₂.Rad (c₂ k) := lt_trans (huv_lt k) (lt_of_le_of_lt hc2.2.2 (S₂.hrad _ hc2.1))
        exact lt_of_lt_of_le hcmin (h1.trans ((S₂.hphase _ hc2.1).dirichletEnergy_mono ha_pos hc2.2.1 hu_lt))
    have hmg := lemma_4_1_b_multiphase_growth (k := 3) (by norm_num) hw3 hdisj3 (hu_pos k) (huv_lt k).le hvk_Rk hIpos3
    simp only [Fin.prod_univ_three, w3] at hmg
    norm_num at hmg
    linarith

  have hmono_tele : ∀ (T : Finset (Fin m)) (w : ℂ → ℝ) (Rad a₀ b₀ cL cH : ℝ),
      IsSubharmonicPhase w 0 Rad → 0 < a₀ → b₀ < Rad → 0 < cL →
      cL ≤ dirichletEnergy w 0 a₀ → dirichletEnergy w 0 b₀ ≤ cH →
      (∀ k ∈ T, a₀ ≤ u k ∧ v k ≤ b₀) →
      (∏ k ∈ T, dirichletEnergy w 0 (v k) / dirichletEnergy w 0 (u k)) ≤ max 1 (cH / cL) := by
    intro T w Rad a₀ b₀ cL cH hw ha₀ hb₀ hcL hlo hhi hsub
    have hind : ∀ (n : ℕ) (S : Finset (Fin m)), (∀ k ∈ S, k.1 < n) → (∀ k ∈ S, a₀ ≤ u k ∧ v k ≤ b₀) →
        (∏ k ∈ S, dirichletEnergy w 0 (v k) / dirichletEnergy w 0 (u k)) ≤
          if hne : S.Nonempty then dirichletEnergy w 0 (v (S.max' hne)) / cL else 1 := by
      intro n; induction n with
      | zero =>
        intro S hlt _
        have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => Nat.not_lt_zero k.1 (hlt k hk)
        simp [hS0]
      | succ n' ih =>
        intro S hlt hSsub
        by_cases hne : S.Nonempty
        · set kM := S.max' hne
          have hkM_mem : kM ∈ S := Finset.max'_mem S hne
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hlt kM hkM_mem)) with hEq | hLt
          · let S' := S.erase kM
            have hS'_lt : ∀ k ∈ S', k.1 < n' := fun k hk => by
              have hle : k ≤ kM := Finset.le_max' S k (Finset.mem_of_mem_erase hk)
              have hne' : k ≠ kM := Finset.ne_of_mem_erase hk
              have : k.1 < kM.1 := lt_of_le_of_ne hle (fun h => hne' (Fin.ext h))
              omega
            have hih := ih S' hS'_lt (fun k hk => hSsub k (Finset.mem_of_mem_erase hk))
            rw [← Finset.mul_prod_erase S _ hkM_mem, dif_pos hne]
            have huM_pos : 0 < dirichletEnergy w 0 (u kM) :=
              lt_of_lt_of_le hcL (hlo.trans (hw.dirichletEnergy_mono ha₀ (hSsub kM hkM_mem).1 (lt_trans (huv_lt kM) ((hSsub kM hkM_mem).2.trans_lt hb₀))))
            have hvM_nn : 0 ≤ dirichletEnergy w 0 (v kM) := hw.dirichletEnergy_nonneg (hv_pos kM).le
            by_cases hS'ne : S'.Nonempty
            · rw [dif_pos hS'ne] at hih
              have hk'lt : (S'.max' hS'ne).1 < kM.1 := by
                have := hS'_lt _ (Finset.max'_mem S' hS'ne); omega
              have hv_le_u : v (S'.max' hS'ne) ≤ u kM := by
                have hle_idx : (S'.max' hS'ne).1 + 1 ≤ kM.1 := hk'lt
                rcases eq_or_lt_of_le hle_idx with h1 | h1
                · have hfin : (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) = ⟨kM.1, by omega⟩ := Fin.ext h1
                  exact (congrArg x hfin).le
                · exact (hx_strict (show (⟨(S'.max' hS'ne).1 + 1, by omega⟩ : Fin (m + 1)) < ⟨kM.1, by omega⟩ from h1)).le
              have hIv_le_Iu : dirichletEnergy w 0 (v (S'.max' hS'ne)) ≤ dirichletEnergy w 0 (u kM) :=
                hw.dirichletEnergy_mono (hv_pos _) hv_le_u (lt_trans (huv_lt kM) ((hSsub kM hkM_mem).2.trans_lt hb₀))
              have h1 : (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) *
                  (dirichletEnergy w 0 (v (S'.max' hS'ne)) / cL) ≤ dirichletEnergy w 0 (v kM) / cL := by
                have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hIv_le_Iu hcL.le) (div_nonneg hvM_nn huM_pos.le)
                have hsimp : (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) *
                    (dirichletEnergy w 0 (u kM) / cL) = dirichletEnergy w 0 (v kM) / cL := by
                  field_simp [huM_pos.ne', hcL.ne']
                linarith
              exact (mul_le_mul_of_nonneg_left hih (div_nonneg hvM_nn huM_pos.le)).trans h1
            · rw [dif_neg hS'ne] at hih
              have hIu_ge : cL ≤ dirichletEnergy w 0 (u kM) :=
                hlo.trans (hw.dirichletEnergy_mono ha₀ (hSsub kM hkM_mem).1 (lt_trans (huv_lt kM) ((hSsub kM hkM_mem).2.trans_lt hb₀)))
              calc (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) *
                    (∏ k ∈ S', dirichletEnergy w 0 (v k) / dirichletEnergy w 0 (u k))
                  ≤ (dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM)) * 1 :=
                    mul_le_mul_of_nonneg_left hih (div_nonneg hvM_nn huM_pos.le)
                _ = dirichletEnergy w 0 (v kM) / dirichletEnergy w 0 (u kM) := mul_one _
                _ ≤ dirichletEnergy w 0 (v kM) / cL := div_le_div_of_nonneg_left hvM_nn hcL hIu_ge
          · exact ih S (fun k hk => lt_of_le_of_lt (Finset.le_max' S k hk) hLt) hSsub
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have h1 := hind m T (fun k _ => k.2) hsub
    by_cases hne : T.Nonempty
    · rw [dif_pos hne] at h1
      have hIv_le : dirichletEnergy w 0 (v (T.max' hne)) ≤ cH :=
        (hw.dirichletEnergy_mono (hv_pos _) (hsub _ (Finset.max'_mem T hne)).2 hb₀).trans hhi
      exact h1.trans ((div_le_div_of_nonneg_right hIv_le hcL.le).trans (le_max_right _ _))
    · rw [dif_neg hne] at h1; exact h1.trans (le_max_left _ _)
  have hprod_le_nonneg : ∀ {ι : Type} (s : Finset ι) (f g : ι → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro ι s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

  have hprod_Act : (∏ k ∈ Act, v k / u k) ^ 9 ≤
      (∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) *
      (∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) *
      (∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact hprod_le_nonneg Act _ _ (fun k _ => pow_nonneg (div_pos (hv_pos k) (hu_pos k)).le 9) hstep_k

  have hcP_le_EP : c_P ≤ E_P := (hP_lo.trans (hP.dirichletEnergy_mono hr₀ hR_gt.le (by linarith))).trans hP_hi
  have hP_prod : (∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) ≤ E_P / c_P := by
    have h1 := hmono_tele Act P_ph (2 * R_end) r₀ R_end c_P E_P hP hr₀ (by linarith) hcP hP_lo hP_hi
      (fun k _ => ⟨(hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).1,
        (hraw_sub _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))).2⟩)
    rwa [max_eq_right ((one_le_div hcP).mpr hcP_le_EP)] at h1

  have hS1_prod : (∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) ≤
      ∏ j : Fin 3, max 1 (S₁.E j / c_min) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := c₁) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine hprod_le_nonneg Finset.univ _ _
      (fun j _ => Finset.prod_nonneg fun k hk => by
        have hkA : k ∈ Act := (Finset.mem_filter.mp hk).1
        exact div_nonneg
          ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hkA]; exact (hAct_cov k hkA).1.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
          ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hkA]; exact (hAct_cov k hkA).1.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le))
      fun j _ => ?_
    by_cases hne : (Act.filter fun k => c₁ k = j).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀A : k₀ ∈ Act := (Finset.mem_filter.mp hk₀).1
      have hc1_eq : c₁ k₀ = j := (Finset.mem_filter.mp hk₀).2
      have hj_act : S₁.active j = true := by
        rw [← hc1_eq]; dsimp [c₁]; rw [dif_pos hk₀A]; exact (hAct_cov k₀ hk₀A).1.choose_spec.1
      have hcongr : (∏ k ∈ Act.filter fun k => c₁ k = j,
          dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) =
          ∏ k ∈ Act.filter fun k => c₁ k = j,
          dirichletEnergy (S₁.W j) 0 (v k) / dirichletEnergy (S₁.W j) 0 (u k) :=
        Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr]
      exact hmono_tele _ (S₁.W j) (S₁.Rad j) (S₁.a j) (S₁.b j) c_min (S₁.E j)
        (S₁.hphase j hj_act) (lt_of_lt_of_le hr₀ (S₁.horder j hj_act).1) (S₁.hrad j hj_act)
        hcmin (S₁.hE_lo j hj_act) (S₁.hE_hi j hj_act) (fun k hk => by
          have hkA := (Finset.mem_filter.mp hk).1
          have hkj := (Finset.mem_filter.mp hk).2
          rw [← hkj]; dsimp [c₁]; rw [dif_pos hkA]; exact (hAct_cov k hkA).1.choose_spec.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact le_max_left _ _
  have hS2_prod : (∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) ≤
      ∏ j : Fin 3, max 1 (S₂.E j / c_min) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := c₂) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine hprod_le_nonneg Finset.univ _ _
      (fun j _ => Finset.prod_nonneg fun k hk => by
        have hkA : k ∈ Act := (Finset.mem_filter.mp hk).1
        exact div_nonneg
          ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hkA]; exact (hAct_cov k hkA).2.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
          ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hkA]; exact (hAct_cov k hkA).2.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le))
      fun j _ => ?_
    by_cases hne : (Act.filter fun k => c₂ k = j).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀A : k₀ ∈ Act := (Finset.mem_filter.mp hk₀).1
      have hc2_eq : c₂ k₀ = j := (Finset.mem_filter.mp hk₀).2
      have hj_act : S₂.active j = true := by
        rw [← hc2_eq]; dsimp [c₂]; rw [dif_pos hk₀A]; exact (hAct_cov k₀ hk₀A).2.choose_spec.1
      have hcongr : (∏ k ∈ Act.filter fun k => c₂ k = j,
          dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) =
          ∏ k ∈ Act.filter fun k => c₂ k = j,
          dirichletEnergy (S₂.W j) 0 (v k) / dirichletEnergy (S₂.W j) 0 (u k) :=
        Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr]
      exact hmono_tele _ (S₂.W j) (S₂.Rad j) (S₂.a j) (S₂.b j) c_min (S₂.E j)
        (S₂.hphase j hj_act) (lt_of_lt_of_le hr₀ (S₂.horder j hj_act).1) (S₂.hrad j hj_act)
        hcmin (S₂.hE_lo j hj_act) (S₂.hE_hi j hj_act) (fun k hk => by
          have hkA := (Finset.mem_filter.mp hk).1
          have hkj := (Finset.mem_filter.mp hk).2
          rw [← hkj]; dsimp [c₂]; rw [dif_pos hkA]; exact (hAct_cov k hkA).2.choose_spec.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact le_max_left _ _
  have h1 : (R_end / ((18 : ℝ) ^ 4 * r₀)) ^ 9 ≤ (∏ k ∈ Act, v k / u k) ^ 9 :=
    pow_le_pow_left₀ (div_pos (lt_trans hr₀ hR_gt) (by positivity)).le hAct_prod_ge 9
  have hnn1 : 0 ≤ ∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k) :=
    Finset.prod_nonneg fun k _ => div_nonneg (hP.dirichletEnergy_nonneg (hv_pos k).le) (hP.dirichletEnergy_nonneg (hu_pos k).le)
  have hnn2 : 0 ≤ ∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k) :=
    Finset.prod_nonneg fun k hk => div_nonneg
      ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hk]; exact (hAct_cov k hk).1.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
      ((S₁.hphase _ (by dsimp [c₁]; rw [dif_pos hk]; exact (hAct_cov k hk).1.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le)
  have hnn3 : 0 ≤ ∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k) :=
    Finset.prod_nonneg fun k hk => div_nonneg
      ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hk]; exact (hAct_cov k hk).2.choose_spec.1)).dirichletEnergy_nonneg (hv_pos k).le)
      ((S₂.hphase _ (by dsimp [c₂]; rw [dif_pos hk]; exact (hAct_cov k hk).2.choose_spec.1)).dirichletEnergy_nonneg (hu_pos k).le)
  calc (R_end / ((18 : ℝ) ^ 4 * r₀)) ^ 9
      ≤ (∏ k ∈ Act, v k / u k) ^ 9 := h1
    _ ≤ (∏ k ∈ Act, dirichletEnergy P_ph 0 (v k) / dirichletEnergy P_ph 0 (u k)) *
        (∏ k ∈ Act, dirichletEnergy (S₁.W (c₁ k)) 0 (v k) / dirichletEnergy (S₁.W (c₁ k)) 0 (u k)) *
        (∏ k ∈ Act, dirichletEnergy (S₂.W (c₂ k)) 0 (v k) / dirichletEnergy (S₂.W (c₂ k)) 0 (u k)) := hprod_Act
    _ ≤ (E_P / c_P) * (∏ j : Fin 3, max 1 (S₁.E j / c_min)) * (∏ j : Fin 3, max 1 (S₂.E j / c_min)) :=
        mul_le_mul (mul_le_mul hP_prod hS1_prod hnn2 (by positivity)) hS2_prod hnn3
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)))

lemma discAvgSq_le_sq_of_bound {w : ℂ → ℝ} {z₀ : ℂ} {R r M : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) (hM : 0 ≤ M)
    (hbd : ∀ z ∈ Metric.ball z₀ r, w z ≤ M) :
    discAvgSq w z₀ r ≤ M ^ 2 := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcm : ∀ ρ ∈ Set.Icc (0 : ℝ) r, circleMeanSq w z₀ ρ ≤ 2 * Real.pi * M ^ 2 := by
    intro ρ hρ
    unfold circleMeanSq
    by_cases hρr : ρ < r
    · have hmaps : MapsTo (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ r) := fun θ _ => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρr
      have hint : IntervalIntegrable (fun θ => w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        ((hw.continuousOn.comp (by fun_prop) (hmaps.mono_right (Metric.ball_subset_ball hrR.le))).pow 2).intervalIntegrable_of_Icc h2pi_nn
      have hmono := intervalIntegral.integral_mono_on h2pi_nn hint (intervalIntegrable_const (μ := volume)) (fun θ hθ =>
        pow_le_pow_left₀ (hw.nonneg _ (Metric.ball_subset_ball hrR.le (hmaps hθ))) (hbd _ (hmaps hθ)) 2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    · have hρeq : ρ = r := le_antisymm hρ.2 (not_lt.mp hρr)
      subst ρ

      have hbd_cb : ∀ z ∈ Metric.closedBall z₀ r, w z ≤ M := fun z hz => by
        have hlim : Tendsto (fun t : ℝ => w (z₀ + (t : ℂ) * (z - z₀))) (𝓝[<] 1) (𝓝 (w z)) := by
          have hc : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) := by fun_prop
          have ht1 : Tendsto (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) (𝓝[<] (1 : ℝ)) (𝓝 (z₀ + ((1 : ℝ) : ℂ) * (z - z₀))) :=
            (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
          have h1 : z₀ + ((1 : ℝ) : ℂ) * (z - z₀) = z := by simp
          rw [h1] at ht1
          exact (hw.continuousOn.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hz))).tendsto.comp ht1
        exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht =>
          hbd _ (by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ht.1.le]
            have hz_le : ‖z - z₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
            calc t * ‖z - z₀‖ ≤ t * r := mul_le_mul_of_nonneg_left hz_le ht.1.le
              _ < 1 * r := mul_lt_mul_of_pos_right ht.2 hr0
              _ = r := one_mul r))
      have hmaps : MapsTo (fun θ : ℝ => z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.closedBall z₀ r) := fun θ _ => by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hint : IntervalIntegrable (fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        ((hw.continuousOn.comp (by fun_prop) (hmaps.mono_right (closedBall_subset_ball hrR))).pow 2).intervalIntegrable_of_Icc h2pi_nn
      have hmono := intervalIntegral.integral_mono_on h2pi_nn hint (intervalIntegrable_const (μ := volume)) (fun θ hθ =>
        pow_le_pow_left₀ (hw.nonneg _ (closedBall_subset_ball hrR (hmaps hθ))) (hbd_cb _ (hmaps hθ)) 2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hint_ρ : IntervalIntegrable (fun ρ => ρ * circleMeanSq w z₀ ρ) volume 0 r := by
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt h2 hrR
    have hint_p : Integrable (fun p : ℝ × ℝ =>
        p.1 * w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        ((volume.restrict (Set.Ioc 0 r)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_fst.continuousOn.mul ((hw.continuousOn.comp (by fun_prop) hmaps).pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
    unfold circleMeanSq; rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
  have hmono := intervalIntegral.integral_mono_on hr0.le hint_ρ
    ((continuous_id.intervalIntegrable 0 r).mul_const (2 * Real.pi * M ^ 2))
    (fun ρ hρ => mul_le_mul_of_nonneg_left (hcm ρ hρ) hρ.1)
  rw [intervalIntegral.integral_mul_const] at hmono
  have hint_id : (∫ ρ in (0 : ℝ)..r, ρ) = r ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
      (continuous_id.intervalIntegrable 0 r)
    rw [hftc]; ring
  dsimp only [id] at hmono
  rw [hint_id] at hmono
  unfold discAvgSq
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < Real.pi * r ^ 2)]
  nlinarith [Real.pi_pos]

lemma discAvgSq_eq_setIntegral {w : ℂ → ℝ} {R r : ℝ}
    (hw : IsSubharmonicPhase w 0 R) (hr0 : 0 < r) (hrR : r < R) :
    discAvgSq w 0 r = (Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (w z) ^ 2 := by
  unfold discAvgSq
  congr 1
  have hcont : ContinuousOn (fun z => (w z) ^ 2) (Metric.closedBall 0 r) :=
    (hw.continuousOn.mono (closedBall_subset_ball hrR)).pow 2
  have hpol := integral_ball_eq_polar (0 : ℂ) hr0 hcont
  simpa [circleMeanSq, zero_add] using hpol.symm

end DualSmale.Step5a
end
