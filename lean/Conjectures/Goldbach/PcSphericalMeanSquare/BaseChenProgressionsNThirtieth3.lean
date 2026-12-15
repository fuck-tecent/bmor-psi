import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth2
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SphMS
/-!
# Finite Telescoping Abel Summation Comparison (Nathanson Lemma 9.8 / BJS Lemma 10)

Proves `sum_filter_ge_mul_sieveV_eq` and `abel_summation_bjs` via discrete summation by parts
and integral comparison for antitone nonnegative functions `φ` on `[1, ∞)`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 2. Finite Telescoping Abel Summation Comparison (Nathanson Lemma 9.8 / BJS Lemma 10) -/

/-- Exact telescoping identity `∑_{p ∈ P, u ≤ p} g(p) V(P_{< p}) = V(P_{< u}) - V(P)`. -/
theorem sum_filter_ge_mul_sieveV_eq (g : ℕ → ℝ) (P : Finset ℕ) (u : ℝ) :
    ∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), g p * sieveV g (P.filter (· < p)) =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < u)) - sieveV g P := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hP : P = ∅
    · subst hP; simp [sieveV]
    · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
      have hcard_pos : 0 < P.card := Finset.card_pos.mpr hPne
      set p := P.max' hPne
      set P' := P.erase p
      have hpP : p ∈ P := Finset.max'_mem P hPne
      have hP'card : P'.card < m := by rw [← hn, Finset.card_erase_of_mem hpP]; omega
      have hlt_eq : P.filter (· < p) = P' := by
        ext q
        simp only [P', Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hqP, hqp⟩ => ⟨ne_of_lt hqp, hqP⟩,
          fun ⟨hqne, hqP⟩ => ⟨hqP, lt_of_le_of_ne (Finset.le_max' P q hqP) hqne⟩⟩
      have hV_split : sieveV g P = sieveV g P' - g p * sieveV g P' := by
        have hins : insert p P' = P := Finset.insert_erase hpP
        have hnp : p ∉ P' := Finset.notMem_erase p P
        calc sieveV g P
            = ∏ q ∈ insert p P', (1 - g q) := by rw [sieveV, hins]
          _ = (1 - g p) * sieveV g P' := by rw [Finset.prod_insert hnp, sieveV]
          _ = sieveV g P' - g p * sieveV g P' := by ring
      have ihP' := ih P'.card hP'card P' rfl
      by_cases hup : u ≤ (p : ℝ)
      · have hge_eq : P.filter (fun q : ℕ => u ≤ (q : ℝ)) =
            insert p (P'.filter (fun q : ℕ => u ≤ (q : ℝ))) := by
          ext q
          simp only [Finset.mem_insert, Finset.mem_filter, P', Finset.mem_erase]
          constructor
          · rintro ⟨hqP, huq⟩
            by_cases hqp : q = p
            · exact Or.inl hqp
            · exact Or.inr ⟨⟨hqp, hqP⟩, huq⟩
          · rintro (rfl | ⟨⟨_, hqP⟩, huq⟩)
            · exact ⟨hpP, hup⟩
            · exact ⟨hqP, huq⟩
        have hp_nf : p ∉ P'.filter (fun q : ℕ => u ≤ (q : ℝ)) := fun h =>
          Finset.notMem_erase p P (Finset.mem_filter.mp h).1
        have hlt_u_eq : P.filter (fun q : ℕ => (q : ℝ) < u) =
            P'.filter (fun q : ℕ => (q : ℝ) < u) := by
          ext q
          simp only [Finset.mem_filter, P', Finset.mem_erase]
          exact ⟨fun ⟨hqP, hqu⟩ => ⟨⟨fun h => by linarith [h ▸ hup, hqu], hqP⟩, hqu⟩,
            fun ⟨⟨_, hqP⟩, hqu⟩ => ⟨hqP, hqu⟩⟩
        have hcongr :
            ∑ q ∈ P'.filter (fun q : ℕ => u ≤ (q : ℝ)), g q * sieveV g (P.filter (· < q)) =
              ∑ q ∈ P'.filter (fun q : ℕ => u ≤ (q : ℝ)), g q * sieveV g (P'.filter (· < q)) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq' := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
          have hqp : q < p := lt_of_le_of_ne (Finset.le_max' P q hq'.2) hq'.1
          have hf : P.filter (· < q) = P'.filter (· < q) := by
            ext r
            simp only [Finset.mem_filter, P', Finset.mem_erase]
            exact ⟨fun ⟨hrP, hrq⟩ => ⟨⟨by omega, hrP⟩, hrq⟩, fun ⟨⟨_, hrP⟩, hrq⟩ => ⟨hrP, hrq⟩⟩
          rw [hf]
        rw [hge_eq, Finset.sum_insert hp_nf, hlt_eq, hcongr, ihP', hlt_u_eq, hV_split]
        ring
      · have hpu : (p : ℝ) < u := lt_of_not_ge hup
        have hge_empty : P.filter (fun q : ℕ => u ≤ (q : ℝ)) = ∅ := by
          ext q
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hqP huq
          have hqp : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Finset.le_max' P q hqP)
          linarith
        have hlt_u_eq : P.filter (fun q : ℕ => (q : ℝ) < u) = P := by
          ext q
          simp only [Finset.mem_filter]
          refine ⟨fun h => h.1, fun hqP => ⟨hqP, ?_⟩⟩
          have hqp : (q : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Finset.le_max' P q hqP)
          linarith
        rw [hge_empty, Finset.sum_empty, hlt_u_eq, sub_self]

private lemma sum_sub_mul_eq_abel (k : ℕ) (V a : ℕ → ℝ) :
    ∑ i ∈ Finset.range k, (V i - V (i + 1)) * a i =
      V 0 * a 0 - V k * a k + ∑ i ∈ Finset.range k, V (i + 1) * (a (i + 1) - a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma abel_recombine_t (k : ℕ) (t a : ℕ → ℝ) :
    t 0 * a 0 + ∑ i ∈ Finset.range k, t (i + 1) * (a (i + 1) - a i) =
      t k * a k + ∑ i ∈ Finset.range k, a i * (t i - t (i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih]

private lemma abel_algebraic_bound (k : ℕ) (V t a : ℕ → ℝ) (K s : ℝ)
    (hs : 0 < s) (hVk : 0 ≤ V k) (htk : t k = s)
    (ha0 : 0 ≤ a 0) (ha_mono : ∀ i < k, 0 ≤ a (i + 1) - a i)
    (hV_ub : ∀ i ≤ k, V i ≤ (K / s) * V k * t i) :
    ∑ i ∈ Finset.range k, (V i - V (i + 1)) * a i ≤
      V k * ((K - 1) * a k + (K / s) * ∑ i ∈ Finset.range k, a i * (t i - t (i + 1))) := by
  rw [sum_sub_mul_eq_abel]
  have h0 : V 0 * a 0 ≤ ((K / s) * V k * t 0) * a 0 :=
    mul_le_mul_of_nonneg_right (hV_ub 0 (Nat.zero_le k)) ha0
  have hsum : ∑ i ∈ Finset.range k, V (i + 1) * (a (i + 1) - a i) ≤
      ∑ i ∈ Finset.range k, ((K / s) * V k * t (i + 1)) * (a (i + 1) - a i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (hV_ub (i + 1) hik) (ha_mono i hik)
  have hmul : ∑ i ∈ Finset.range k, ((K / s) * V k * t (i + 1)) * (a (i + 1) - a i) =
      V k * ((K / s) * ∑ i ∈ Finset.range k, t (i + 1) * (a (i + 1) - a i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hs0 : s ≠ 0 := hs.ne'
  have _ := hVk
  calc V 0 * a 0 - V k * a k + ∑ i ∈ Finset.range k, V (i + 1) * (a (i + 1) - a i)
      ≤ ((K / s) * V k * t 0) * a 0 - V k * a k +
          ∑ i ∈ Finset.range k, ((K / s) * V k * t (i + 1)) * (a (i + 1) - a i) := by linarith
    _ = V k * (-a k + (K / s) * (t 0 * a 0 + ∑ i ∈ Finset.range k, t (i + 1) * (a (i + 1) - a i))) := by
          rw [hmul]; ring
    _ = V k * (-a k + (K / s) * (t k * a k + ∑ i ∈ Finset.range k, a i * (t i - t (i + 1)))) := by
          rw [abel_recombine_t]
    _ = V k * ((K - 1) * a k + (K / s) * ∑ i ∈ Finset.range k, a i * (t i - t (i + 1))) := by
          rw [htk]; field_simp [hs0]; ring

private lemma t_chain_le_zero (j : ℕ) (t : ℕ → ℝ) (ht_anti : ∀ i < j, t (i + 1) ≤ t i) :
    t j ≤ t 0 := by
  induction j with
  | zero => exact le_rfl
  | succ m ih =>
    exact (ht_anti m (Nat.lt_succ_self m)).trans (ih fun i hi => ht_anti i (Nat.lt_succ_of_lt hi))

private lemma sum_range_integral_telescope (k : ℕ) (t : ℕ → ℝ) (f : ℝ → ℝ)
    (ht_ge : ∀ i ≤ k, 2 ≤ t i)
    (ht_anti : ∀ i < k, t (i + 1) ≤ t i)
    (hf_int : ∀ a b, 2 ≤ a → a ≤ b → IntervalIntegrable f volume a b) :
    ∑ i ∈ Finset.range k, ∫ x in (t (i + 1))..(t i), f x = ∫ x in (t k)..(t 0), f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (fun i hi => ht_ge i (Nat.le_succ_of_le hi))
      (fun i hi => ht_anti i (Nat.lt_succ_of_lt hi))
    have ht_chain1 : t (k + 1) ≤ t k := ht_anti k (Nat.lt_succ_self k)
    have ht_chain2 : t k ≤ t 0 := t_chain_le_zero k t fun i hi => ht_anti i (Nat.lt_succ_of_lt hi)
    have h1 := hf_int (t (k + 1)) (t k) (ht_ge (k + 1) (le_refl _)) ht_chain1
    have h2 := hf_int (t k) (t 0) (ht_ge k (by omega)) ht_chain2
    have hadd := integral_add_adjacent_intervals h1 h2
    linarith

/-- **Finite Telescoping Abel Summation Comparison Lemma** (Nathanson Lemma 9.8 / BJS Lemma 10):
For `1 < z ≤ D` with `s = log D / log z ≥ 2`, `1 ≤ K`, `1 ≤ u`, `s ≤ M`, if `P` satisfies
`AllLevelsMertensCondFrom g P u K` and `φ : ℝ → ℝ` is nonnegative, antitone on `[1, ∞)`,
and vanishes for `M ≤ t` (`φ (t - 1) = 0`), then
`∑_{p ∈ P, u ≤ p} g(p) V(P_{< p}) φ(log(D/p)/log p) ≤ V(P) ((K - 1) φ(s - 1) + (K / s) ∫_s^M φ(t - 1) dt)`. -/
theorem abel_summation_bjs {g : ℕ → ℝ} {P : Finset ℕ} {z D u K M : ℝ}
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hK : 1 ≤ K) (_hu : 1 ≤ u)
    (hsM : Real.log D / Real.log z ≤ M)
    (hP_ge2 : ∀ p ∈ P, 2 ≤ p) (hP_ltz : ∀ p ∈ P, (p : ℝ) < z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCondFrom g P u K)
    {φ : ℝ → ℝ} (hφ_nn : ∀ t, 1 ≤ t → 0 ≤ φ t)
    (hφ_anti : AntitoneOn φ (Set.Ici 1))
    (hφ_supp : ∀ t, M ≤ t → φ (t - 1) = 0) :
    ∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)),
      g p * sieveV g (P.filter (· < p)) * φ (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) ≤
      sieveV g P *
        ((K - 1) * φ (Real.log D / Real.log z - 1) +
          (K / (Real.log D / Real.log z)) * ∫ t in (Real.log D / Real.log z)..M, φ (t - 1)) := by
  set s : ℝ := Real.log D / Real.log z
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  have hD_ge_z : z ≤ D := by nlinarith
  have hD_gt1 : 1 < D := lt_of_lt_of_le hz hD_ge_z
  have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D / Real.log z from rfl, le_div_iff₀ hlogz_pos]
    have hlog_sq : Real.log (z ^ 2) ≤ Real.log D := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    linarith
  have hs_pos : 0 < s := by linarith
  have hshift_int : ∀ a b, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => φ (t - 1)) volume a b := by
    intro a b ha hab
    refine AntitoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    exact hφ_anti (by simp only [Set.mem_Ici]; linarith [hx.1])
      (by simp only [Set.mem_Ici]; linarith [hy.1]) (by linarith)
  set Psub : Finset ℕ := P.filter (fun p : ℕ => u ≤ (p : ℝ))
  by_cases hPsub_empty : Psub = ∅
  · rw [hPsub_empty, Finset.sum_empty]
    have hVP : 0 ≤ sieveV g P := sieveV_nonneg fun p hp => (hg p hp).2
    have hφs : 0 ≤ φ (s - 1) := hφ_nn (s - 1) (by linarith)
    have hI_nn : 0 ≤ ∫ t in s..M, φ (t - 1) := by
      refine intervalIntegral.integral_nonneg hsM fun t ht => ?_
      exact hφ_nn (t - 1) (by linarith [ht.1])
    refine mul_nonneg hVP (add_nonneg (mul_nonneg (by linarith) hφs) (mul_nonneg (by positivity) hI_nn))
  · have hPsub_ne : Psub.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPsub_empty
    set L : List ℕ := Psub.sort (· ≤ ·)
    set k : ℕ := L.length
    have hk_pos : 0 < k := by
      dsimp [k, L]
      rw [Finset.length_sort]
      exact Finset.card_pos.mpr hPsub_ne
    have hL_sorted : L.SortedLT := Psub.sortedLT_sort
    have hL_mem_Psub : ∀ i (hi : i < k), L[i] ∈ Psub := fun i hi =>
      (Psub.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hL_mem_P : ∀ i (hi : i < k), L[i] ∈ P := fun i hi =>
      (Finset.mem_filter.mp (hL_mem_Psub i hi)).1
    have hL_ge_u : ∀ i (hi : i < k), u ≤ (L[i] : ℝ) := fun i hi =>
      (Finset.mem_filter.mp (hL_mem_Psub i hi)).2
    have hL_ge2 : ∀ i (hi : i < k), 2 ≤ L[i] := fun i hi => hP_ge2 _ (hL_mem_P i hi)
    have hL_ltz : ∀ i (hi : i < k), (L[i] : ℝ) < z := fun i hi => hP_ltz _ (hL_mem_P i hi)
    let V : ℕ → ℝ := fun i =>
      if hi : i < k then sieveV g (P.filter (· < L[i])) else sieveV g P
    let t : ℕ → ℝ := fun i =>
      if hi : i < k then Real.log D / Real.log (L[i] : ℝ) else s
    let a : ℕ → ℝ := fun i => φ (t i - 1)
    have hsum_eq_L :
        ∑ p ∈ Psub, g p * sieveV g (P.filter (· < p)) * φ (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) =
          ∑ i ∈ Finset.range k, (V i - V (i + 1)) * a i := by
      symm
      refine Finset.sum_bij (fun i hi => L[i]'(Finset.mem_range.mp hi)) ?_ ?_ ?_ ?_
      · intro i hi
        exact hL_mem_Psub i (Finset.mem_range.mp hi)
      · intro i₁ hi₁ i₂ hi₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (Nat.ne_of_lt (hL_sorted.getElem_lt_getElem_iff.mpr hlt)) heq
        · exact (Nat.ne_of_gt (hL_sorted.getElem_lt_getElem_iff.mpr hlt)) heq
      · intro p hp
        have hpL : p ∈ L := (Psub.mem_sort (· ≤ ·)).mpr hp
        rcases List.mem_iff_getElem.mp hpL with ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hV_diff : V i - V (i + 1) = g (L[i]) * sieveV g (P.filter (· < L[i])) := by
          by_cases hi1 : i + 1 < k
          · have hflt : P.filter (· < L[i + 1]) = insert (L[i]) (P.filter (· < L[i])) := by
              ext q
              simp only [Finset.mem_insert, Finset.mem_filter]
              constructor
              · rintro ⟨hqP, hq_lt⟩
                rcases lt_trichotomy q (L[i]) with hlt | rfl | hgt
                · exact Or.inr ⟨hqP, hlt⟩
                · exact Or.inl rfl
                · exfalso
                  have hqu : u ≤ (q : ℝ) := (hL_ge_u i hik).trans (Nat.cast_le.mpr hgt.le)
                  have hq_sub : q ∈ Psub := Finset.mem_filter.mpr ⟨hqP, hqu⟩
                  have hq_L : q ∈ L := (Psub.mem_sort (· ≤ ·)).mpr hq_sub
                  rcases List.mem_iff_getElem.mp hq_L with ⟨j, hj, hqj⟩
                  have hij : i < j := hL_sorted.getElem_lt_getElem_iff.mp (by omega)
                  have hji1 : j < i + 1 := hL_sorted.getElem_lt_getElem_iff.mp (by omega)
                  omega
              · rintro (rfl | ⟨hqP, hq_lt⟩)
                · exact ⟨hL_mem_P i hik, hL_sorted.getElem_lt_getElem_iff.mpr (Nat.lt_succ_self i)⟩
                · exact ⟨hqP, lt_trans hq_lt (hL_sorted.getElem_lt_getElem_iff.mpr (Nat.lt_succ_self i))⟩
            have hnmem : L[i] ∉ P.filter (· < L[i]) := fun h =>
              Nat.lt_irrefl _ (Finset.mem_filter.mp h).2
            simp only [V, hik, hi1, ↓reduceDIte, hflt, sieveV, Finset.prod_insert hnmem]
            ring
          · have hi_last : i + 1 = k := by omega
            have hflt : P = insert (L[i]) (P.filter (· < L[i])) := by
              ext q
              simp only [Finset.mem_insert, Finset.mem_filter]
              constructor
              · intro hqP
                rcases lt_trichotomy q (L[i]) with hlt | rfl | hgt
                · exact Or.inr ⟨hqP, hlt⟩
                · exact Or.inl rfl
                · exfalso
                  have hqu : u ≤ (q : ℝ) := (hL_ge_u i hik).trans (Nat.cast_le.mpr hgt.le)
                  have hq_sub : q ∈ Psub := Finset.mem_filter.mpr ⟨hqP, hqu⟩
                  have hq_L : q ∈ L := (Psub.mem_sort (· ≤ ·)).mpr hq_sub
                  rcases List.mem_iff_getElem.mp hq_L with ⟨j, hj, hqj⟩
                  have hij : i < j := hL_sorted.getElem_lt_getElem_iff.mp (by omega)
                  omega
              · rintro (rfl | ⟨hqP, _⟩)
                · exact hL_mem_P i hik
                · exact hqP
            have hnmem : L[i] ∉ P.filter (· < L[i]) := fun h =>
              Nat.lt_irrefl _ (Finset.mem_filter.mp h).2
            simp only [V, hik, hi1, ↓reduceDIte]
            conv_lhs => rhs; rw [hflt]
            simp only [sieveV, Finset.prod_insert hnmem]
            ring
        have ha_eq : a i = φ (Real.log (D / (L[i] : ℝ)) / Real.log (L[i] : ℝ)) := by
          have hLi_ge2 := hL_ge2 i hik
          have hLi_pos : (0 : ℝ) < (L[i] : ℝ) := by exact_mod_cast (by omega : 0 < L[i])
          have hLi_gt1 : (1 : ℝ) < (L[i] : ℝ) := by exact_mod_cast (by omega : 1 < L[i])
          have hlogp_ne : Real.log (L[i] : ℝ) ≠ 0 := (Real.log_pos hLi_gt1).ne'
          have hsub : Real.log (D / (L[i] : ℝ)) / Real.log (L[i] : ℝ) =
              Real.log D / Real.log (L[i] : ℝ) - 1 := by
            rw [Real.log_div (by linarith) hLi_pos.ne', sub_div, div_self hlogp_ne]
          simp only [a, t, hik, ↓reduceDIte, hsub]
        rw [hV_diff, ha_eq]
    rw [hsum_eq_L]
    have ht_ge2 : ∀ i ≤ k, 2 ≤ t i := by
      intro i hik
      by_cases hi : i < k
      · simp only [t, hi, ↓reduceDIte]
        have hLi_ge2 := hL_ge2 i hi
        have hLi_gt1 : (1 : ℝ) < (L[i] : ℝ) := by exact_mod_cast (by omega : 1 < L[i])
        have hlogp_pos : 0 < Real.log (L[i] : ℝ) := Real.log_pos hLi_gt1
        have hlogp_lt : Real.log (L[i] : ℝ) < Real.log z := Real.log_lt_log (by linarith) (hL_ltz i hi)
        have h1 : s < Real.log D / Real.log (L[i] : ℝ) :=
          div_lt_div_of_pos_left hlogD_pos hlogp_pos hlogp_lt
        linarith
      · simp only [t, hi, ↓reduceDIte]
        exact hs_ge2
    have ht_anti : ∀ i < k, t (i + 1) ≤ t i := by
      intro i hik
      by_cases hi1 : i + 1 < k
      · simp only [t, hik, hi1, ↓reduceDIte]
        have hLi_ge2 := hL_ge2 i hik
        have hLi_gt1 : (1 : ℝ) < (L[i] : ℝ) := by exact_mod_cast (by omega : 1 < L[i])
        have hlogp_pos : 0 < Real.log (L[i] : ℝ) := Real.log_pos hLi_gt1
        have hlt : (L[i] : ℝ) < (L[i + 1] : ℝ) :=
          Nat.cast_lt.mpr (hL_sorted.getElem_lt_getElem_iff.mpr (Nat.lt_succ_self i))
        have hlog_le : Real.log (L[i] : ℝ) ≤ Real.log (L[i + 1] : ℝ) :=
          Real.log_le_log (by linarith) hlt.le
        exact div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlog_le
      · simp only [t, hik, hi1, ↓reduceDIte]
        have hLi_ge2 := hL_ge2 i hik
        have hLi_gt1 : (1 : ℝ) < (L[i] : ℝ) := by exact_mod_cast (by omega : 1 < L[i])
        have hlogp_pos : 0 < Real.log (L[i] : ℝ) := Real.log_pos hLi_gt1
        have hlog_le : Real.log (L[i] : ℝ) ≤ Real.log z :=
          Real.log_le_log (by linarith) (hL_ltz i hik).le
        exact div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlog_le
    have hVk_nonneg : 0 ≤ V k := by
      simp only [V, lt_irrefl, ↓reduceDIte]
      exact sieveV_nonneg fun p hp => (hg p hp).2
    have hVk_eq : V k = sieveV g P := by simp [V]
    have htk_eq : t k = s := by simp [t]
    have ha0_nn : 0 ≤ a 0 := hφ_nn (t 0 - 1) (by linarith [ht_ge2 0 (Nat.zero_le k)])
    have ha_mono : ∀ i < k, 0 ≤ a (i + 1) - a i := by
      intro i hik
      have h1 : 1 ≤ t (i + 1) - 1 := by linarith [ht_ge2 (i + 1) hik]
      have h2 : t (i + 1) - 1 ≤ t i - 1 := by linarith [ht_anti i hik]
      have hle : φ (t i - 1) ≤ φ (t (i + 1) - 1) :=
        hφ_anti (by simp only [Set.mem_Ici]; exact h1)
          (by simp only [Set.mem_Ici]; exact h1.trans h2) h2
      dsimp [a]
      linarith
    have hV_ub : ∀ i ≤ k, V i ≤ (K / s) * V k * t i := by
      intro i hik
      by_cases hi : i < k
      · simp only [V, t, hi, ↓reduceDIte, hVk_eq]
        have hLi_ge2 := hL_ge2 i hi
        have hw : 1 < (L[i] : ℝ) := by exact_mod_cast (by omega : 1 < L[i])
        have huw : u ≤ (L[i] : ℝ) := hL_ge_u i hi
        have hwz : (L[i] : ℝ) ≤ z := (hL_ltz i hi).le
        have hcond := hCond hw huw hwz
        have hflt_w : P.filter (fun p : ℕ => (p : ℝ) < (L[i] : ℝ)) = P.filter (· < L[i]) := by
          ext p; simp [Nat.cast_lt]
        have hflt_z : P.filter (fun p : ℕ => (p : ℝ) < z) = P := by
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.1, fun hp => ⟨hp, hP_ltz p hp⟩⟩
        rw [hflt_w, hflt_z] at hcond
        have hlogp_ne : Real.log (L[i] : ℝ) ≠ 0 := (Real.log_pos hw).ne'
        have hlogD_ne : Real.log D ≠ 0 := hlogD_pos.ne'
        have hlogz_ne : Real.log z ≠ 0 := hlogz_pos.ne'
        have heq_ratio : (K / s) * sieveV g P * (Real.log D / Real.log (L[i] : ℝ)) =
            K * (Real.log z / Real.log (L[i] : ℝ)) * sieveV g P := by
          dsimp [s]
          field_simp [hlogp_ne, hlogD_ne, hlogz_ne]
        linarith
      · have heq : i = k := by omega
        subst heq
        simp only [htk_eq]
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hrhs : (K / s) * V k * s = K * V k := by field_simp [hs_ne]
        rw [hrhs]
        exact le_mul_of_one_le_left hVk_nonneg hK
    have habel := abel_algebraic_bound k V t a K s hs_pos hVk_nonneg htk_eq ha0_nn ha_mono hV_ub
    have hsum_int : ∑ i ∈ Finset.range k, a i * (t i - t (i + 1)) ≤
        ∫ x in s..M, φ (x - 1) := by
      have hpiece : ∑ i ∈ Finset.range k, a i * (t i - t (i + 1)) ≤
          ∑ i ∈ Finset.range k, ∫ x in (t (i + 1))..(t i), φ (x - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hti_le := ht_anti i hik
        have hc : a i * (t i - t (i + 1)) = ∫ _ in (t (i + 1))..(t i), a i := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hc]
        refine intervalIntegral.integral_mono_on hti_le intervalIntegrable_const
          (hshift_int (t (i + 1)) (t i) (ht_ge2 (i + 1) hik) hti_le) fun x hx => ?_
        have hx1 : 1 ≤ x - 1 := by linarith [ht_ge2 (i + 1) hik, hx.1]
        have hxi : x - 1 ≤ t i - 1 := by linarith [hx.2]
        exact hφ_anti (by simp only [Set.mem_Ici]; exact hx1)
          (by simp only [Set.mem_Ici]; exact hx1.trans hxi) hxi
      have htele := sum_range_integral_telescope k t (fun x => φ (x - 1)) ht_ge2 ht_anti hshift_int
      rw [htk_eq] at htele
      have ht0_ge_s : s ≤ t 0 := by
        rw [← htk_eq]
        exact t_chain_le_zero k t ht_anti
      have htail_le : ∫ x in s..(t 0), φ (x - 1) ≤ ∫ x in s..M, φ (x - 1) := by
        rcases le_or_gt (t 0) M with ht0M | hMt0
        · have hadd := integral_add_adjacent_intervals
            (hshift_int s (t 0) hs_ge2 ht0_ge_s) (hshift_int (t 0) M (hs_ge2.trans ht0_ge_s) ht0M)
          have hnn : 0 ≤ ∫ x in (t 0)..M, φ (x - 1) :=
            intervalIntegral.integral_nonneg ht0M fun x hx =>
              hφ_nn (x - 1) (by linarith [hs_ge2, ht0_ge_s, hx.1])
          linarith
        · have hadd := integral_add_adjacent_intervals
            (hshift_int s M hs_ge2 hsM) (hshift_int M (t 0) (hs_ge2.trans hsM) hMt0.le)
          have hzero : ∫ x in M..(t 0), φ (x - 1) = 0 := by
            have hEq : EqOn (fun x => φ (x - 1)) (fun _ => 0) (uIcc M (t 0)) := by
              intro x hx
              rw [uIcc_of_le hMt0.le] at hx
              exact hφ_supp x hx.1
            rw [integral_congr hEq, intervalIntegral.integral_zero]
          linarith
      exact hpiece.trans (htele.le.trans htail_le)
    have hbracket : (K - 1) * a k + (K / s) * ∑ i ∈ Finset.range k, a i * (t i - t (i + 1)) ≤
        (K - 1) * φ (s - 1) + (K / s) * ∫ x in s..M, φ (x - 1) := by
      have ha_k : a k = φ (s - 1) := by simp [a, htk_eq]
      rw [ha_k]
      have hK_div : 0 ≤ K / s := by positivity
      linarith [mul_le_mul_of_nonneg_left hsum_int hK_div]
    rw [← hVk_eq]
    exact habel.trans (mul_le_mul_of_nonneg_left hbracket hVk_nonneg)

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Linear Sieve Constants and BJS Error Weight `h_bjs`

Formalizes the Euler–Mascheroni constant `eGamma`, the Buchstab normalization constant
`cBuchstab = 2 * exp γ`, and the BJS Lyapunov-type error weight `h_bjs`, including positivity,
antitonicity, continuity, and integral comparison bounds for `(1 / s) * ∫_s^M h_bjs (t - 1) dt`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

section Constants

/-- Euler–Mascheroni constant `γ`. -/
noncomputable def eGamma : ℝ := Real.eulerMascheroniConstant

/-- Standard linear-sieve normalization constant `2 * exp γ`. -/
noncomputable def cBuchstab : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem cBuchstab_pos : 0 < cBuchstab := by
  unfold cBuchstab
  positivity

theorem three_lt_cBuchstab : 3 < cBuchstab := by
  unfold cBuchstab
  have hγ : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hexp1 : (9 / 4 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hsq : (3 / 2 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact hexp1
  have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hmono : Real.exp (1 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr hγ
  linarith

end Constants

section BJSWeight

/-- BJS Lyapunov-type error weight `h(s)`: `e⁻²` for `s ≤ 2`, `e⁻ˢ` for `2 < s ≤ 3`, and
`(3 / s) * e⁻ˢ` for `s > 3`. -/
noncomputable def h_bjs (s : ℝ) : ℝ :=
  if s ≤ 2 then Real.exp (-2)
  else if s ≤ 3 then Real.exp (-s)
  else (3 / s) * Real.exp (-s)

@[simp]
theorem h_bjs_of_le_two {s : ℝ} (hs : s ≤ 2) : h_bjs s = Real.exp (-2) := by
  simp [h_bjs, hs]

theorem h_bjs_of_two_to_three {s : ℝ} (h2 : 2 ≤ s) (h3 : s ≤ 3) :
    h_bjs s = Real.exp (-s) := by
  by_cases hs : s ≤ 2
  · have : s = 2 := le_antisymm hs h2
    subst this
    simp [h_bjs]
  · simp [h_bjs, hs, h3]

theorem h_bjs_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    h_bjs s = (3 / s) * Real.exp (-s) := by
  by_cases h3 : s ≤ 3
  · have : s = 3 := le_antisymm h3 hs
    subst this
    have hnot : ¬ (3 : ℝ) ≤ 2 := by norm_num
    simp [h_bjs, hnot]
  · have hnot2 : ¬ s ≤ 2 := by linarith
    simp [h_bjs, hnot2, h3]

theorem h_bjs_pos (s : ℝ) : 0 < h_bjs s := by
  unfold h_bjs
  split_ifs with h2 h3
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · have hs3 : 3 < s := lt_of_not_ge h3
    positivity

theorem h_bjs_nonneg (s : ℝ) : 0 ≤ h_bjs s := (h_bjs_pos s).le

theorem h_bjs_antitone : Antitone h_bjs := by
  intro a b hab
  by_cases ha2 : a ≤ 2
  · rw [h_bjs_of_le_two ha2]
    by_cases hb2 : b ≤ 2
    · rw [h_bjs_of_le_two hb2]
    · have hb2' : 2 ≤ b := le_of_not_ge hb2
      by_cases hb3 : b ≤ 3
      · rw [h_bjs_of_two_to_three hb2' hb3]
        exact Real.exp_le_exp.mpr (by linarith)
      · have hb3' : 3 ≤ b := le_of_not_ge hb3
        rw [h_bjs_of_three_le hb3']
        have h3b : 3 / b ≤ 1 := div_le_one_of_le₀ hb3' (by linarith)
        have hexp : Real.exp (-b) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
        calc (3 / b) * Real.exp (-b)
            ≤ 1 * Real.exp (-b) := mul_le_mul_of_nonneg_right h3b (Real.exp_pos _).le
          _ = Real.exp (-b) := one_mul _
          _ ≤ Real.exp (-2) := hexp
  · have ha2' : 2 ≤ a := le_of_not_ge ha2
    have hb2' : 2 ≤ b := le_trans ha2' hab
    by_cases ha3 : a ≤ 3
    · rw [h_bjs_of_two_to_three ha2' ha3]
      by_cases hb3 : b ≤ 3
      · rw [h_bjs_of_two_to_three hb2' hb3]
        exact Real.exp_le_exp.mpr (by linarith)
      · have hb3' : 3 ≤ b := le_of_not_ge hb3
        rw [h_bjs_of_three_le hb3']
        have h3b : 3 / b ≤ 1 := div_le_one_of_le₀ hb3' (by linarith)
        have hexp : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
        calc (3 / b) * Real.exp (-b)
            ≤ 1 * Real.exp (-b) := mul_le_mul_of_nonneg_right h3b (Real.exp_pos _).le
          _ = Real.exp (-b) := one_mul _
          _ ≤ Real.exp (-a) := hexp
    · have ha3' : 3 ≤ a := le_of_not_ge ha3
      have hb3' : 3 ≤ b := le_trans ha3' hab
      rw [h_bjs_of_three_le ha3', h_bjs_of_three_le hb3']
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hab

theorem h_bjs_antitoneOn_zero : AntitoneOn h_bjs (Set.Ici 0) :=
  h_bjs_antitone.antitoneOn _

theorem h_bjs_antitoneOn_one : AntitoneOn h_bjs (Set.Ici 1) :=
  h_bjs_antitone.antitoneOn _

theorem h_bjs_continuous : Continuous h_bjs := by
  let g2 : ℝ → ℝ := fun s =>
    if s ≤ 3 then Real.exp (-s)
    else (3 / max s 1) * Real.exp (-s)
  have hg2_cont : Continuous g2 := by
    refine Continuous.if_le (Real.continuous_exp.comp continuous_neg) ?_ continuous_id continuous_const
      (fun s hs => by rw [hs]; norm_num)
    refine Continuous.mul ?_ (Real.continuous_exp.comp continuous_neg)
    refine continuous_const.div (continuous_id.max continuous_const) fun s =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right s 1))
  let g : ℝ → ℝ := fun s => if s ≤ 2 then Real.exp (-2) else g2 s
  have hg_cont : Continuous g := by
    refine Continuous.if_le continuous_const hg2_cont continuous_id continuous_const fun s hs => ?_
    rw [hs]
    have h23 : (2 : ℝ) ≤ 3 := by norm_num
    simp [g2, h23]
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s < 2
  · have hev : h_bjs =ᶠ[𝓝 s] (fun _ => Real.exp (-2)) := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      exact h_bjs_of_le_two (le_of_lt hx)
    exact continuousAt_const.congr hev.symm
  · have hs1 : 1 < s := by linarith [le_of_not_gt hs]
    have hev : h_bjs =ᶠ[𝓝 s] g := by
      filter_upwards [Ioi_mem_nhds hs1] with x hx
      have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
      simp only [h_bjs, g, g2, max_eq_left hx1]
    exact hg_cont.continuousAt.congr hev.symm

theorem h_bjs_continuousOn : ContinuousOn h_bjs (Set.Ici 1) :=
  h_bjs_continuous.continuousOn

theorem h_bjs_sub_one_le_exp {t : ℝ} (ht : 3 ≤ t) :
    h_bjs (t - 1) ≤ Real.exp (-(t - 1)) := by
  by_cases ht4 : t ≤ 4
  · rw [h_bjs_of_two_to_three (by linarith) (by linarith)]
  · have ht4' : 4 ≤ t := le_of_not_ge ht4
    rw [h_bjs_of_three_le (by linarith)]
    have hdiv : 3 / (t - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    calc (3 / (t - 1)) * Real.exp (-(t - 1))
        ≤ 1 * Real.exp (-(t - 1)) := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      _ = Real.exp (-(t - 1)) := one_mul _

theorem integral_exp_neg_sub_one (a b : ℝ) :
    ∫ t in a..b, Real.exp (-(t - 1)) = Real.exp (-(a - 1)) - Real.exp (-(b - 1)) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -Real.exp (-(x - 1))) (Real.exp (-(t - 1))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x - 1)) (-1) t := by
      convert ((hasDerivAt_id t).sub_const (1 : ℝ)).neg using 1
      ext x; simp
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x - 1))) (Real.exp (-(t - 1)) * (-1)) t := by
      convert h1.exp using 1
    convert h2.neg using 1
    ring
  have hint : IntervalIntegrable (fun t => Real.exp (-(t - 1))) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).continuousOn).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem intervalIntegral_h_bjs_sub_one_le_of_ge_three {s M : ℝ} (hs : 3 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ Real.exp (-(s - 1)) - Real.exp (-(M - 1)) := by
  have hc1 : IntervalIntegrable (fun t => h_bjs (t - 1)) volume s M :=
    (h_bjs_continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable s M
  have hc2 : IntervalIntegrable (fun t => Real.exp (-(t - 1))) volume s M :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).intervalIntegrable s M
  calc ∫ t in s..M, h_bjs (t - 1)
      ≤ ∫ t in s..M, Real.exp (-(t - 1)) := by
        refine integral_mono_on hM hc1 hc2 fun t ht => ?_
        exact h_bjs_sub_one_le_exp (by linarith [ht.1])
    _ = Real.exp (-(s - 1)) - Real.exp (-(M - 1)) := integral_exp_neg_sub_one s M

theorem intervalIntegral_h_bjs_sub_one_le_exp_of_ge_three {s M : ℝ} (hs : 3 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ Real.exp (-(s - 1)) := by
  have h := intervalIntegral_h_bjs_sub_one_le_of_ge_three hs hM
  linarith [Real.exp_pos (-(M - 1))]

theorem inv_mul_intervalIntegral_h_bjs_le_of_ge_three {s M : ℝ} (hs : 3 ≤ s) (hM : s ≤ M) :
    (1 / s) * ∫ t in s..M, h_bjs (t - 1) ≤ (Real.exp 1 / 3) * h_bjs s := by
  have hI : ∫ t in s..M, h_bjs (t - 1) ≤ Real.exp (-(s - 1)) :=
    intervalIntegral_h_bjs_sub_one_le_exp_of_ge_three hs hM
  have hexp : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h_bjs_of_three_le hs]
  have hs0 : 0 < s := by linarith
  calc (1 / s) * ∫ t in s..M, h_bjs (t - 1)
      ≤ (1 / s) * Real.exp (-(s - 1)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (1 / s) * (Real.exp 1 * Real.exp (-s)) := by rw [hexp]
    _ = (Real.exp 1 / 3) * ((3 / s) * Real.exp (-s)) := by field_simp

theorem inv_mul_intervalIntegral_h_bjs_le_of_ge_four {s M : ℝ} (hs : 4 ≤ s) (hM : s ≤ M) :
    (1 / s) * ∫ t in s..M, h_bjs (t - 1) ≤ (Real.exp 1 / (s - 1)) * h_bjs s := by
  have hc1 : IntervalIntegrable (fun t => h_bjs (t - 1)) volume s M :=
    (h_bjs_continuous.comp (continuous_id.sub continuous_const)).intervalIntegrable s M
  have hc2 : IntervalIntegrable (fun t => (3 / (s - 1)) * Real.exp (-(t - 1))) volume s M :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).intervalIntegrable s M
  have hs1 : 0 < s - 1 := by linarith
  have hI : ∫ t in s..M, h_bjs (t - 1) ≤ (3 / (s - 1)) * Real.exp (-(s - 1)) := by
    calc ∫ t in s..M, h_bjs (t - 1)
        ≤ ∫ t in s..M, (3 / (s - 1)) * Real.exp (-(t - 1)) := by
          refine integral_mono_on hM hc1 hc2 fun t ht => ?_
          have ht3 : 3 ≤ t - 1 := by linarith [ht.1]
          rw [h_bjs_of_three_le ht3]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by norm_num) hs1 (by linarith [ht.1])
      _ = (3 / (s - 1)) * ∫ t in s..M, Real.exp (-(t - 1)) := intervalIntegral.integral_const_mul _ _
      _ = (3 / (s - 1)) * (Real.exp (-(s - 1)) - Real.exp (-(M - 1))) := by
          rw [integral_exp_neg_sub_one]
      _ ≤ (3 / (s - 1)) * Real.exp (-(s - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [Real.exp_pos (-(M - 1))]
  have hexp : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  rw [h_bjs_of_three_le (by linarith)]
  have hs0 : 0 < s := by linarith
  calc (1 / s) * ∫ t in s..M, h_bjs (t - 1)
      ≤ (1 / s) * ((3 / (s - 1)) * Real.exp (-(s - 1))) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (Real.exp 1 / (s - 1)) * ((3 / s) * Real.exp (-s)) := by
        rw [hexp]; field_simp

theorem intervalIntegral_h_bjs_sub_one_le_of_le_three {s M : ℝ} (hs : s ≤ 3) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ (4 - s) * Real.exp (-2) := by
  have hint_fn : Continuous (fun t => h_bjs (t - 1)) :=
    h_bjs_continuous.comp (continuous_id.sub continuous_const)
  by_cases hM3 : M ≤ 3
  · have hEq : EqOn (fun t => h_bjs (t - 1)) (fun _ => Real.exp (-2)) (uIcc s M) := by
      intro t ht
      rw [uIcc_of_le hM] at ht
      exact h_bjs_of_le_two (by linarith [ht.2])
    rw [integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [Real.exp_pos (-2 : ℝ)]
  · have h3M : 3 ≤ M := le_of_not_ge hM3
    have hsplit : ∫ t in s..M, h_bjs (t - 1) =
        (∫ t in s..3, h_bjs (t - 1)) + ∫ t in (3 : ℝ)..M, h_bjs (t - 1) :=
      (integral_add_adjacent_intervals (hint_fn.intervalIntegrable s 3)
        (hint_fn.intervalIntegrable 3 M)).symm
    have hEq1 : EqOn (fun t => h_bjs (t - 1)) (fun _ => Real.exp (-2)) (uIcc s 3) := by
      intro t ht
      rw [uIcc_of_le hs] at ht
      exact h_bjs_of_le_two (by linarith [ht.2])
    have hI1 : ∫ t in s..3, h_bjs (t - 1) = (3 - s) * Real.exp (-2) := by
      rw [integral_congr hEq1, intervalIntegral.integral_const, smul_eq_mul]
    have hI2 : ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ Real.exp (-2) := by
      have h := intervalIntegral_h_bjs_sub_one_le_exp_of_ge_three (le_refl 3) h3M
      rwa [show (-(3 - 1) : ℝ) = -2 by norm_num] at h
    linarith

/-- Key inequality `(4 - s) * exp (-2) ≤ s * exp (-s)` for `2 ≤ s ≤ 3`. -/
theorem four_sub_mul_exp_neg_two_le {s : ℝ} (h2 : 2 ≤ s) (_h3 : s ≤ 3) :
    (4 - s) * Real.exp (-2) ≤ s * Real.exp (-s) := by
  let g : ℝ → ℝ := fun t => (4 - t) * Real.exp (t - 2) - t
  have hg_deriv : ∀ t ∈ uIcc 2 s, HasDerivAt g ((3 - t) * Real.exp (t - 2) - 1) t := by
    intro t _
    have h4t : HasDerivAt (fun x : ℝ => 4 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (4 : ℝ)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (x - 2)) (Real.exp (t - 2)) t := by
      have hsub := (hasDerivAt_id t).sub_const (2 : ℝ)
      simpa using hsub.exp
    have hmul := h4t.mul hexp
    have hsub := hmul.sub (hasDerivAt_id t)
    refine hsub.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · ring
    · simp [g]
  have hg_nonpos : ∀ t ∈ Icc 2 s, (3 - t) * Real.exp (t - 2) - 1 ≤ 0 := by
    intro t _
    have h1' : 3 - t ≤ Real.exp (-(t - 2)) := by
      have := Real.add_one_le_exp (-(t - 2))
      linarith
    have hexp_pos : 0 < Real.exp (t - 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1' hexp_pos.le
    rw [← Real.exp_add] at hmul
    simp only [neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hcont_d : Continuous (fun t : ℝ => (3 - t) * Real.exp (t - 2) - 1) :=
    ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const))).sub continuous_const
  have hg_int : ∫ t in (2 : ℝ)..s, ((3 - t) * Real.exp (t - 2) - 1) = g s - g 2 :=
    integral_eq_sub_of_hasDerivAt hg_deriv (hcont_d.intervalIntegrable 2 s)
  have hg_le : g s ≤ g 2 := by
    have hnonneg : 0 ≤ ∫ t in (2 : ℝ)..s, -((3 - t) * Real.exp (t - 2) - 1) := by
      refine intervalIntegral.integral_nonneg h2 fun t ht => ?_
      linarith [hg_nonpos t ht]
    rw [intervalIntegral.integral_neg] at hnonneg
    linarith [hg_int]
  have hg2 : g 2 = 0 := by
    dsimp [g]
    norm_num
  have hgs : (4 - s) * Real.exp (s - 2) ≤ s := by
    have : g s ≤ 0 := hg_le.trans_eq hg2
    dsimp [g] at this
    linarith
  have hmul := mul_le_mul_of_nonneg_right hgs (Real.exp_pos (-s)).le
  calc (4 - s) * Real.exp (-2)
      = (4 - s) * Real.exp (s - 2) * Real.exp (-s) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ s * Real.exp (-s) := hmul

theorem inv_mul_intervalIntegral_h_bjs_le {s M : ℝ} (hs : 2 ≤ s) (hM : s ≤ M) :
    (1 / s) * ∫ t in s..M, h_bjs (t - 1) ≤ h_bjs s := by
  by_cases hs3 : s ≤ 3
  · rw [h_bjs_of_two_to_three hs hs3]
    have hI := intervalIntegral_h_bjs_sub_one_le_of_le_three hs3 hM
    have h4 := four_sub_mul_exp_neg_two_le hs hs3
    have hs0 : 0 < s := by linarith
    calc (1 / s) * ∫ t in s..M, h_bjs (t - 1)
        ≤ (1 / s) * ((4 - s) * Real.exp (-2)) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ ≤ (1 / s) * (s * Real.exp (-s)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.exp (-s) := by field_simp
  · have hs3' : 3 ≤ s := le_of_not_ge hs3
    have h1 := inv_mul_intervalIntegral_h_bjs_le_of_ge_three hs3' hM
    have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hdiv : Real.exp 1 / 3 ≤ 1 := div_le_one_of_le₀ hexp_lt.le (by norm_num)
    calc (1 / s) * ∫ t in s..M, h_bjs (t - 1)
        ≤ (Real.exp 1 / 3) * h_bjs s := h1
      _ ≤ 1 * h_bjs s := mul_le_mul_of_nonneg_right hdiv (h_bjs_nonneg s)
      _ = h_bjs s := one_mul _

theorem inv_mul_intervalIntegral_h_bjs_le_of_one_to_two {s M : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hM : s ≤ M) :
    (1 / s) * ∫ t in s..M, h_bjs (t - 1) ≤ 3 * h_bjs s := by
  have hI := intervalIntegral_h_bjs_sub_one_le_of_le_three (by linarith) hM
  rw [h_bjs_of_le_two hs2]
  have hs0 : 0 < s := by linarith
  have h4s : (4 - s) / s ≤ 3 := by
    rw [div_le_iff₀ hs0]
    linarith
  calc (1 / s) * ∫ t in s..M, h_bjs (t - 1)
      ≤ (1 / s) * ((4 - s) * Real.exp (-2)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = ((4 - s) / s) * Real.exp (-2) := by ring
    _ ≤ 3 * Real.exp (-2) := mul_le_mul_of_nonneg_right h4s (Real.exp_pos _).le

end BJSWeight

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Buchstab Functions `F, f`: Recursive Construction, Delay Equations, and Closed Forms

Formalizes the stepwise recursive construction `buchstabPairAux`, `buchstabPair`, `buchstabF`,
`buchstabf`, continuity on `(0, ∞)`, the delay integral equations for `2 ≤ a ≤ s`, the BJS
Lemma 19 / Cai Lemma 2 closed forms on `[2, 4]`, `[3, 5]`, and `[4, 6]`, and scaling linearity
in `c`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

section BuchstabFunctions

private theorem continuousOn_Ioc_union_Icc {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h1 : ContinuousOn g (Set.Ioc 0 a)) (h2 : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn g (Set.Ioc 0 a ∪ Set.Icc a b) := by
  intro x hx
  refine .union ?_ ?_
  · by_cases hx1 : x ∈ Set.Ioc 0 a
    · exact h1 x hx1
    · refine continuousWithinAt_of_notMem_closure ?_
      rw [closure_Ioc ha.ne]
      simp only [Set.mem_Ioc, not_and, not_le] at hx1
      rcases hx with hx0 | hxab
      · exact False.elim ((hx1 hx0.1).not_ge hx0.2)
      · rintro ⟨_, hxa⟩
        exact (hx1 (lt_of_lt_of_le ha hxab.1)).not_ge hxa
  · by_cases hx2 : x ∈ Set.Icc a b
    · exact h2 x hx2
    · refine continuousWithinAt_of_notMem_closure ?_
      rwa [isClosed_Icc.closure_eq]

/-- Stepwise recursive auxiliary construction for the Buchstab pair `(F, f)` valid on `(-∞, n + 2]`. -/
noncomputable def buchstabPairAux (c : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, s => if s ≤ 0 then (0, 0) else (c / s, 0)
  | n + 1, s =>
    let prev := buchstabPairAux c n
    if s ≤ (n : ℝ) + 2 then prev s
    else if n = 0 then
      (c / s, (1 / s) * ∫ t in (2 : ℝ)..s, (prev (t - 1)).1)
    else
      let k : ℝ := (n : ℝ) + 2
      ((k * (prev k).1 + ∫ t in k..s, (prev (t - 1)).2) / s,
       (k * (prev k).2 + ∫ t in k..s, (prev (t - 1)).1) / s)

/-- The Buchstab pair `(F(c, s), f(c, s))`. -/
noncomputable def buchstabPair (c s : ℝ) : ℝ × ℝ :=
  buchstabPairAux c (Nat.ceil s) s

/-- Upper Buchstab function `F(c, s)` (with parameter `c > 0`, where `c = 2 e^γ` is canonical). -/
noncomputable def buchstabF (c s : ℝ) : ℝ := (buchstabPair c s).1

/-- Lower Buchstab function `f(c, s)` (with parameter `c > 0`, where `c = 2 e^γ` is canonical). -/
noncomputable def buchstabf (c s : ℝ) : ℝ := (buchstabPair c s).2

theorem buchstabPairAux_eq_of_le {c : ℝ} :
    ∀ {m n : ℕ} {s : ℝ}, s ≤ (m : ℝ) + 2 → m ≤ n →
      buchstabPairAux c n s = buchstabPairAux c m s := by
  intro m n s hsm hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have hsn : s ≤ (n : ℝ) + 2 := by
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn'
        linarith
      conv_lhs => rw [buchstabPairAux]
      split_ifs with h
      · exact ih hmn'
      · exact absurd hsn h

private theorem buchstabPairAux_step_eq (c : ℝ) (n : ℕ) {s : ℝ}
    (hs : ¬ s ≤ (n : ℝ) + 2) (hn : n ≠ 0) :
    buchstabPairAux c (n + 1) s =
      let prev := buchstabPairAux c n
      let k : ℝ := (n : ℝ) + 2
      ((k * (prev k).1 + ∫ t in k..s, (prev (t - 1)).2) / s,
       (k * (prev k).2 + ∫ t in k..s, (prev (t - 1)).1) / s) := by
  conv_lhs => rw [buchstabPairAux]
  split_ifs <;> first | contradiction | rfl

theorem buchstabPair_eq_aux {c : ℝ} {n : ℕ} {s : ℝ} (hs : s ≤ (n : ℝ) + 2) :
    buchstabPair c s = buchstabPairAux c n s := by
  unfold buchstabPair
  have hceil : s ≤ (Nat.ceil s : ℝ) + 2 := by
    have := Nat.le_ceil s
    linarith
  have h1 := buchstabPairAux_eq_of_le (c := c) hs (le_max_left n (Nat.ceil s))
  have h2 := buchstabPairAux_eq_of_le (c := c) hceil (le_max_right n (Nat.ceil s))
  exact h2.symm.trans h1

theorem buchstabF_le_zero (c : ℝ) {s : ℝ} (hs : s ≤ 0) : buchstabF c s = 0 := by
  unfold buchstabF
  rw [buchstabPair_eq_aux (n := 0) (by linarith)]
  simp [buchstabPairAux, hs]

theorem buchstabf_le_two (c : ℝ) {s : ℝ} (hs : s ≤ 2) : buchstabf c s = 0 := by
  unfold buchstabf
  rw [buchstabPair_eq_aux (n := 0) (by linarith)]
  simp only [buchstabPairAux]
  split_ifs <;> rfl

theorem buchstabF_on_zero_two (c : ℝ) {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    buchstabF c s = c / s := by
  unfold buchstabF
  rw [buchstabPair_eq_aux (n := 0) (by linarith)]
  have hnot : ¬ s ≤ 0 := not_le.mpr hs0
  simp [buchstabPairAux, hnot]

theorem buchstabF_on_zero_three (c : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) :
    buchstabF c s = c / s := by
  by_cases hs2 : s ≤ 2
  · exact buchstabF_on_zero_two c hs0 hs2
  · unfold buchstabF
    rw [buchstabPair_eq_aux (n := 1) (by norm_num; exact hs3)]
    simp [buchstabPairAux, hs2]

theorem buchstabf_on_two_three (c : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    buchstabf c s = (1 / s) * ∫ t in (2 : ℝ)..s, buchstabF c (t - 1) := by
  by_cases hlt : 2 < s
  · unfold buchstabf
    rw [buchstabPair_eq_aux (n := 1) (by norm_num; exact hs3)]
    have hnot : ¬ s ≤ ((0 : ℕ) : ℝ) + 2 := by norm_num; linarith
    conv_lhs => rw [buchstabPairAux]
    split_ifs with h1 h2
    · exact absurd h1 hnot
    · dsimp only
      congr 1
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hs2] at ht
      have ht1 : t - 1 ≤ ((0 : ℕ) : ℝ) + 2 := by norm_num; linarith [ht.2]
      unfold buchstabF
      rw [buchstabPair_eq_aux (n := 0) ht1]
    · exact absurd rfl h2
  · have heq : s = 2 := le_antisymm (le_of_not_gt hlt) hs2
    subst heq
    rw [buchstabf_le_two c (le_refl 2), integral_same, mul_zero]

theorem buchstabF_step (c : ℝ) {k : ℕ} (hk : 3 ≤ k) {s : ℝ}
    (hks : (k : ℝ) < s) (hs : s ≤ (k : ℝ) + 1) :
    buchstabF c s = ((k : ℝ) * buchstabF c k + ∫ t in (k : ℝ)..s, buchstabf c (t - 1)) / s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  unfold buchstabF
  have hs' : s ≤ ((m + 2 : ℕ) : ℝ) + 2 := by push_cast at hs ⊢; linarith
  rw [buchstabPair_eq_aux (n := m + 2) hs']
  have hnot : ¬ s ≤ ((m + 1 : ℕ) : ℝ) + 2 := by push_cast at hks ⊢; linarith
  have hm0 : m + 1 ≠ 0 := by omega
  rw [buchstabPairAux_step_eq c (m + 1) hnot hm0]
  dsimp only
  have hk_cast : ((m + 1 : ℕ) : ℝ) + 2 = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hk_cast]
  have hFk : (buchstabPairAux c (m + 1) ((m + 3 : ℕ) : ℝ)).1 = buchstabF c ((m + 3 : ℕ) : ℝ) := by
    unfold buchstabF
    rw [buchstabPair_eq_aux (n := m + 1) (by push_cast; linarith)]
  rw [hFk]
  congr 2
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hks.le] at ht
  unfold buchstabf
  rw [buchstabPair_eq_aux (n := m + 1) (by push_cast at ht hs ⊢; linarith [ht.2, hs])]

theorem buchstabf_step (c : ℝ) {k : ℕ} (hk : 3 ≤ k) {s : ℝ}
    (hks : (k : ℝ) < s) (hs : s ≤ (k : ℝ) + 1) :
    buchstabf c s = ((k : ℝ) * buchstabf c k + ∫ t in (k : ℝ)..s, buchstabF c (t - 1)) / s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  unfold buchstabf
  have hs' : s ≤ ((m + 2 : ℕ) : ℝ) + 2 := by push_cast at hs ⊢; linarith
  rw [buchstabPair_eq_aux (n := m + 2) hs']
  have hnot : ¬ s ≤ ((m + 1 : ℕ) : ℝ) + 2 := by push_cast at hks ⊢; linarith
  have hm0 : m + 1 ≠ 0 := by omega
  rw [buchstabPairAux_step_eq c (m + 1) hnot hm0]
  dsimp only
  have hk_cast : ((m + 1 : ℕ) : ℝ) + 2 = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hk_cast]
  have hfk : (buchstabPairAux c (m + 1) ((m + 3 : ℕ) : ℝ)).2 = buchstabf c ((m + 3 : ℕ) : ℝ) := by
    unfold buchstabf
    rw [buchstabPair_eq_aux (n := m + 1) (by push_cast; linarith)]
  rw [hfk]
  congr 2
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hks.le] at ht
  unfold buchstabF
  rw [buchstabPair_eq_aux (n := m + 1) (by push_cast at ht hs ⊢; linarith [ht.2, hs])]

theorem buchstabF_step_all (c : ℝ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hks : (k : ℝ) ≤ s) (hs : s ≤ (k : ℝ) + 1) :
    buchstabF c s = ((k : ℝ) * buchstabF c k + ∫ t in (k : ℝ)..s, buchstabf c (t - 1)) / s := by
  have hk0 : (0 : ℝ) < k := by positivity
  rcases eq_or_lt_of_le hks with rfl | hlt
  · rw [integral_same, add_zero]
    field_simp
  · by_cases hk2 : k = 2
    · subst hk2
      push_cast at hlt hs ⊢
      have hs3 : s ≤ 3 := by linarith
      have hF2 : buchstabF c 2 = c / 2 := buchstabF_on_zero_two c (by norm_num) (le_refl 2)
      have hFs : buchstabF c s = c / s := buchstabF_on_zero_three c (by linarith) hs3
      have hEq : EqOn (fun t => buchstabf c (t - 1)) (fun _ => 0) (uIcc (2 : ℝ) s) := by
        intro t ht
        rw [uIcc_of_le hlt.le] at ht
        exact buchstabf_le_two c (by linarith [ht.2])
      rw [hFs, hF2, integral_congr hEq, intervalIntegral.integral_zero]
      field_simp
      ring
    · exact buchstabF_step c (by omega) hlt hs

theorem buchstabf_step_all (c : ℝ) {k : ℕ} (hk : 2 ≤ k) {s : ℝ}
    (hks : (k : ℝ) ≤ s) (hs : s ≤ (k : ℝ) + 1) :
    buchstabf c s = ((k : ℝ) * buchstabf c k + ∫ t in (k : ℝ)..s, buchstabF c (t - 1)) / s := by
  have hk0 : (0 : ℝ) < k := by positivity
  rcases eq_or_lt_of_le hks with rfl | hlt
  · rw [integral_same, add_zero]
    field_simp
  · by_cases hk2 : k = 2
    · subst hk2
      push_cast at hlt hs ⊢
      have hs3 : s ≤ 3 := by linarith
      rw [buchstabf_le_two c (le_refl 2), buchstabf_on_two_three c hlt.le hs3]
      ring
    · exact buchstabf_step c (by omega) hlt hs

private theorem buchstab_continuousOn_Ioc_aux (c : ℝ) :
    ∀ n : ℕ,
      ContinuousOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 2)) ∧
      ContinuousOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 2)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · refine ((continuousOn_const (c := c)).div continuousOn_id fun x hx =>
        ne_of_gt (Set.mem_Ioc.mp hx).1).congr ?_
      intro x hx
      have hx' := Set.mem_Ioc.mp hx
      exact buchstabF_on_zero_two c hx'.1 (by norm_num at hx'; exact hx'.2)
    · refine (continuousOn_const (c := (0 : ℝ))).congr ?_
      intro x hx
      have hx' := Set.mem_Ioc.mp hx
      exact buchstabf_le_two c (by norm_num at hx'; exact hx'.2)
  | succ n ih =>
    have hF_prev := ih.1
    have hf_prev := ih.2
    have hF_sub : ContinuousOn (fun t => buchstabF c (t - 1)) (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
      refine hF_prev.comp (continuousOn_id.sub continuousOn_const) fun t ht => ?_
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hf_sub : ContinuousOn (fun t => buchstabf c (t - 1)) (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
      refine hf_prev.comp (continuousOn_id.sub continuousOn_const) fun t ht => ?_
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hI_F : ContinuousOn (fun s => ∫ t in ((n : ℝ) + 2)..s, buchstabF c (t - 1))
        (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
      have hint : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume ((n : ℝ) + 2) ((n : ℝ) + 3) :=
        hF_sub.intervalIntegrable_of_Icc (by linarith)
      simpa [uIcc_of_le (by linarith : (n : ℝ) + 2 ≤ (n : ℝ) + 3)] using
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hI_f : ContinuousOn (fun s => ∫ t in ((n : ℝ) + 2)..s, buchstabf c (t - 1))
        (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
      have hint : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume ((n : ℝ) + 2) ((n : ℝ) + 3) :=
        hf_sub.intervalIntegrable_of_Icc (by linarith)
      simpa [uIcc_of_le (by linarith : (n : ℝ) + 2 ≤ (n : ℝ) + 3)] using
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hk : 2 ≤ n + 2 := by omega
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hR_F : ContinuousOn (buchstabF c) (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
      let G : ℝ → ℝ := fun s =>
        (((n : ℝ) + 2) * buchstabF c ((n : ℝ) + 2) +
          ∫ t in ((n : ℝ) + 2)..s, buchstabf c (t - 1)) / s
      have hG : ContinuousOn G (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
        refine ContinuousOn.div ?_ continuousOn_id fun x hx => by linarith [hx.1]
        exact continuousOn_const.add hI_f
      refine hG.congr ?_
      intro x hx
      have hx1 : ((n + 2 : ℕ) : ℝ) ≤ x := by rw [hcast]; exact hx.1
      have hx2 : x ≤ ((n + 2 : ℕ) : ℝ) + 1 := by rw [hcast]; linarith [hx.2]
      have hx' := buchstabF_step_all c hk hx1 hx2
      dsimp [G]
      rwa [← hcast]
    have hR_f : ContinuousOn (buchstabf c) (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
      let g : ℝ → ℝ := fun s =>
        (((n : ℝ) + 2) * buchstabf c ((n : ℝ) + 2) +
          ∫ t in ((n : ℝ) + 2)..s, buchstabF c (t - 1)) / s
      have hg : ContinuousOn g (Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3)) := by
        refine ContinuousOn.div ?_ continuousOn_id fun x hx => by linarith [hx.1]
        exact continuousOn_const.add hI_F
      refine hg.congr ?_
      intro x hx
      have hx1 : ((n + 2 : ℕ) : ℝ) ≤ x := by rw [hcast]; exact hx.1
      have hx2 : x ≤ ((n + 2 : ℕ) : ℝ) + 1 := by rw [hcast]; linarith [hx.2]
      have hx' := buchstabf_step_all c hk hx1 hx2
      dsimp [g]
      rwa [← hcast]
    have hcov : Set.Ioc (0 : ℝ) (((n + 1 : ℕ) : ℝ) + 2) =
        Set.Ioc 0 ((n : ℝ) + 2) ∪ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Icc, Nat.cast_succ]
      constructor
      · rintro ⟨hx0, hx3⟩
        rcases le_or_gt x ((n : ℝ) + 2) with hx2 | hx2
        · exact Or.inl ⟨hx0, hx2⟩
        · exact Or.inr ⟨hx2.le, by linarith⟩
      · rintro (⟨hx0, hx2⟩ | ⟨hx2, hx3⟩)
        · exact ⟨hx0, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
    rw [hcov]
    exact ⟨continuousOn_Ioc_union_Icc (by positivity) hF_prev hR_F,
      continuousOn_Ioc_union_Icc (by positivity) hf_prev hR_f⟩

theorem buchstabF_continuousOn (c : ℝ) : ContinuousOn (buchstabF c) (Set.Ioi 0) := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hcont := (buchstab_continuousOn_Ioc_aux c n).1
  have hmem : s ∈ Set.Ioo (0 : ℝ) ((n : ℝ) + 2) := ⟨hs, by linarith⟩
  have hca : ContinuousAt (buchstabF c) s :=
    hcont.continuousAt (Ioc_mem_nhds hmem.1 hmem.2)
  exact hca.continuousWithinAt

theorem buchstabf_continuousOn (c : ℝ) : ContinuousOn (buchstabf c) (Set.Ioi 0) := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hcont := (buchstab_continuousOn_Ioc_aux c n).2
  have hmem : s ∈ Set.Ioo (0 : ℝ) ((n : ℝ) + 2) := ⟨hs, by linarith⟩
  have hca : ContinuousAt (buchstabf c) s :=
    hcont.continuousAt (Ioc_mem_nhds hmem.1 hmem.2)
  exact hca.continuousWithinAt

theorem buchstabF_continuousOn_two (c : ℝ) : ContinuousOn (buchstabF c) (Set.Ici 2) :=
  (buchstabF_continuousOn c).mono fun _ hx => by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]

theorem buchstabf_continuousOn_two (c : ℝ) : ContinuousOn (buchstabf c) (Set.Ici 2) :=
  (buchstabf_continuousOn c).mono fun _ hx => by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]

theorem buchstab_intervalIntegrable_shift {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t => g (t - 1)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hg.comp (continuousOn_id.sub continuousOn_const) fun t ht => ?_
  rw [Set.mem_uIcc] at ht
  rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith

theorem buchstabF_integral_eq_from_two (c : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * buchstabF c s - 2 * buchstabF c 2 = ∫ t in (2 : ℝ)..s, buchstabf c (t - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (s - 2)
  have hsN : s ≤ (N : ℝ) + 2 := by linarith
  clear hN
  induction N generalizing s with
  | zero =>
    have heq : s = 2 := le_antisymm (by simpa using hsN) hs
    subst heq
    simp
  | succ N ih =>
    by_cases hle : s ≤ (N : ℝ) + 2
    · exact ih hs hle
    · have hgt : (N : ℝ) + 2 < s := lt_of_not_ge hle
      have hN2 : 2 ≤ N + 2 := by omega
      have hstep := buchstabF_step_all c hN2 (by push_cast; exact hgt.le) (by push_cast at hsN ⊢; linarith)
      have hs0 : 0 < s := by linarith
      have hsEq : s * buchstabF c s = ((N + 2 : ℕ) : ℝ) * buchstabF c ((N + 2 : ℕ) : ℝ) +
          ∫ t in ((N + 2 : ℕ) : ℝ)..s, buchstabf c (t - 1) := by
        rw [hstep]
        field_simp
      have ihN := ih (s := ((N + 2 : ℕ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith)
      have hi1 : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume 2 ((N + 2 : ℕ) : ℝ) :=
        buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by norm_num) (by push_cast; linarith)
      have hi2 : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume ((N + 2 : ℕ) : ℝ) s :=
        buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by push_cast; linarith) (by linarith)
      have hadd := integral_add_adjacent_intervals hi1 hi2
      linarith

theorem buchstabf_integral_eq_from_two (c : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * buchstabf c s - 2 * buchstabf c 2 = ∫ t in (2 : ℝ)..s, buchstabF c (t - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (s - 2)
  have hsN : s ≤ (N : ℝ) + 2 := by linarith
  clear hN
  induction N generalizing s with
  | zero =>
    have heq : s = 2 := le_antisymm (by simpa using hsN) hs
    subst heq
    simp
  | succ N ih =>
    by_cases hle : s ≤ (N : ℝ) + 2
    · exact ih hs hle
    · have hgt : (N : ℝ) + 2 < s := lt_of_not_ge hle
      have hN2 : 2 ≤ N + 2 := by omega
      have hstep := buchstabf_step_all c hN2 (by push_cast; exact hgt.le) (by push_cast at hsN ⊢; linarith)
      have hs0 : 0 < s := by linarith
      have hsEq : s * buchstabf c s = ((N + 2 : ℕ) : ℝ) * buchstabf c ((N + 2 : ℕ) : ℝ) +
          ∫ t in ((N + 2 : ℕ) : ℝ)..s, buchstabF c (t - 1) := by
        rw [hstep]
        field_simp
      have ihN := ih (s := ((N + 2 : ℕ) : ℝ)) (by push_cast; linarith) (by push_cast; linarith)
      have hi1 : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume 2 ((N + 2 : ℕ) : ℝ) :=
        buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by norm_num) (by push_cast; linarith)
      have hi2 : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume ((N + 2 : ℕ) : ℝ) s :=
        buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by push_cast; linarith) (by linarith)
      have hadd := integral_add_adjacent_intervals hi1 hi2
      linarith

/-- Delay integral equation for `F`: for `2 ≤ a ≤ s`,
`s * F(c, s) - a * F(c, a) = ∫ t in a..s, f(c, t - 1)`. -/
theorem buchstabF_integral_eq (c : ℝ) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    s * buchstabF c s - a * buchstabF c a = ∫ t in a..s, buchstabf c (t - 1) := by
  have hs : 2 ≤ s := le_trans ha has
  have h1 := buchstabF_integral_eq_from_two c ha
  have h2 := buchstabF_integral_eq_from_two c hs
  have hi1 : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume 2 a :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by norm_num) (by linarith)
  have hi2 : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
  have hadd := integral_add_adjacent_intervals hi1 hi2
  linarith

/-- Delay integral equation for `f`: for `2 ≤ a ≤ s`,
`s * f(c, s) - a * f(c, a) = ∫ t in a..s, F(c, t - 1)`. -/
theorem buchstabf_integral_eq (c : ℝ) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    s * buchstabf c s - a * buchstabf c a = ∫ t in a..s, buchstabF c (t - 1) := by
  have hs : 2 ≤ s := le_trans ha has
  have h1 := buchstabf_integral_eq_from_two c ha
  have h2 := buchstabf_integral_eq_from_two c hs
  have hi1 : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume 2 a :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by norm_num) (by linarith)
  have hi2 : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
  have hadd := integral_add_adjacent_intervals hi1 hi2
  linarith

/-- Exact closed form of `f(c, s)` on `[2, 4]` (BJS Lemma 19 / Cai Lemma 2). -/
theorem buchstabf_eq_on_2_4 (c : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    buchstabf c s = c * Real.log (s - 1) / s := by
  have hEq := buchstabf_integral_eq_from_two c hs2
  rw [buchstabf_le_two c (le_refl 2), mul_zero, sub_zero] at hEq
  have hcongr : ∫ t in (2 : ℝ)..s, buchstabF c (t - 1) = ∫ t in (2 : ℝ)..s, c * (t - 1)⁻¹ := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hs2] at ht
    rw [buchstabF_on_zero_three c (by linarith [ht.1]) (by linarith [ht.2]), div_eq_mul_inv]
  rw [hcongr, intervalIntegral.integral_const_mul] at hEq
  have hlog : ∫ t in (2 : ℝ)..s, (t - 1)⁻¹ = Real.log (s - 1) := by
    have hderiv : ∀ t ∈ uIcc (2 : ℝ) s, HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
      intro t ht
      rw [uIcc_of_le hs2] at ht
      have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
      have hlog' := hsub.log (by linarith [ht.1])
      simpa using hlog'
    have hint : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) volume 2 s := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => ?_
      rw [uIcc_of_le hs2] at ht
      show t - 1 ≠ 0
      linarith [ht.1]
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  rw [hlog] at hEq
  have hs0 : 0 < s := by linarith
  calc buchstabf c s = (s * buchstabf c s) / s := by field_simp
    _ = (c * Real.log (s - 1)) / s := by rw [hEq]

/-- Exact closed form of `F(c, s)` on `[3, 5]` (BJS Lemma 19 / Cai Lemma 2). -/
theorem buchstabF_eq_on_3_5 (c : ℝ) {s : ℝ} (hs3 : 3 ≤ s) (hs5 : s ≤ 5) :
    buchstabF c s = (c / s) * (1 + ∫ t in (2 : ℝ)..(s - 1), Real.log (t - 1) / t) := by
  have hEq := buchstabF_integral_eq c (by norm_num : (2 : ℝ) ≤ 3) hs3
  have hF3 : buchstabF c 3 = c / 3 := buchstabF_on_zero_three c (by norm_num) (le_refl 3)
  rw [hF3] at hEq
  have h3c : 3 * (c / 3) = c := by ring
  rw [h3c] at hEq
  have hcongr : ∫ t in (3 : ℝ)..s, buchstabf c (t - 1) =
      ∫ t in (3 : ℝ)..s, c * (Real.log ((t - 1) - 1) / (t - 1)) := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hs3] at ht
    rw [buchstabf_eq_on_2_4 c (by linarith [ht.1]) (by linarith [ht.2])]
    ring
  rw [hcongr] at hEq
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => c * (Real.log (u - 1) / u)) (1 : ℝ) (a := 3) (b := s)
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at hshift
  rw [hshift, intervalIntegral.integral_const_mul] at hEq
  have hs0 : 0 < s := by linarith
  have hnum : s * buchstabF c s = c + c * ∫ t in (2 : ℝ)..(s - 1), Real.log (t - 1) / t := by
    linarith
  calc buchstabF c s = (s * buchstabF c s) / s := by field_simp
    _ = (c + c * ∫ t in (2 : ℝ)..(s - 1), Real.log (t - 1) / t) / s := by rw [hnum]
    _ = (c / s) * (1 + ∫ t in (2 : ℝ)..(s - 1), Real.log (t - 1) / t) := by ring

/-- Exact closed form of `f(c, s)` on `[4, 6]` (BJS Lemma 19 / Cai Lemma 2). -/
theorem buchstabf_eq_on_4_6 (c : ℝ) {s : ℝ} (hs4 : 4 ≤ s) (hs6 : s ≤ 6) :
    buchstabf c s =
      (c / s) * (Real.log (s - 1) +
        ∫ t in (3 : ℝ)..(s - 1), (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) := by
  have hEq := buchstabf_integral_eq c (by norm_num : (2 : ℝ) ≤ 4) hs4
  have hf4 : 4 * buchstabf c 4 = c * Real.log 3 := by
    rw [buchstabf_eq_on_2_4 c (by norm_num) (le_refl 4)]
    norm_num
    ring
  rw [hf4] at hEq
  have hcongr : ∫ t in (4 : ℝ)..s, buchstabF c (t - 1) =
      ∫ t in (4 : ℝ)..s, c * (1 / (t - 1) + (1 / (t - 1)) * ∫ u in (2 : ℝ)..((t - 1) - 1), Real.log (u - 1) / u) := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hs4] at ht
    rw [buchstabF_eq_on_3_5 c (by linarith [ht.1]) (by linarith [ht.2])]
    ring
  rw [hcongr] at hEq
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun v : ℝ => c * (1 / v + (1 / v) * ∫ u in (2 : ℝ)..(v - 1), Real.log (u - 1) / u))
    (1 : ℝ) (a := 4) (b := s)
  rw [show (4 : ℝ) - 1 = 3 by norm_num] at hshift
  rw [hshift, intervalIntegral.integral_const_mul] at hEq
  have hi_inner : ContinuousOn (fun v : ℝ => ∫ u in (2 : ℝ)..(v - 1), Real.log (u - 1) / u)
      (Set.Icc 3 (s - 1)) := by
    have hlog : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.Icc 2 (s - 2)) := by
      refine ContinuousOn.div ?_ continuousOn_id fun u hu => by linarith [hu.1]
      exact ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun u hu => by
        linarith [hu.1]
    have hint : IntervalIntegrable (fun u : ℝ => Real.log (u - 1) / u) volume 2 (s - 2) :=
      hlog.intervalIntegrable_of_Icc (by linarith)
    have hprim : ContinuousOn (fun w : ℝ => ∫ u in (2 : ℝ)..w, Real.log (u - 1) / u)
        (Set.Icc 2 (s - 2)) := by
      simpa [uIcc_of_le (by linarith : (2 : ℝ) ≤ s - 2)] using
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    refine hprim.comp (continuousOn_id.sub continuousOn_const) fun v hv => ?_
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hi1 : IntervalIntegrable (fun v : ℝ => 1 / v) volume 3 (s - 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_const.div continuousOn_id fun v hv => by show v ≠ 0; linarith [hv.1]
  have hi2 : IntervalIntegrable
      (fun v : ℝ => (1 / v) * ∫ u in (2 : ℝ)..(v - 1), Real.log (u - 1) / u) volume 3 (s - 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact (continuousOn_const.div continuousOn_id fun v hv => by show v ≠ 0; linarith [hv.1]).mul hi_inner
  rw [intervalIntegral.integral_add hi1 hi2] at hEq
  have hlogv : ∫ v in (3 : ℝ)..(s - 1), 1 / v = Real.log (s - 1) - Real.log 3 := by
    have hderiv : ∀ v ∈ uIcc (3 : ℝ) (s - 1), HasDerivAt Real.log (1 / v) v := by
      intro v hv
      rw [uIcc_of_le (by linarith)] at hv
      simpa [one_div] using Real.hasDerivAt_log (by linarith [hv.1])
    rw [integral_eq_sub_of_hasDerivAt hderiv hi1]
  rw [hlogv] at hEq
  have hs0 : 0 < s := by linarith
  have hnum : s * buchstabf c s = c * (Real.log (s - 1) +
      ∫ t in (3 : ℝ)..(s - 1), (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) := by
    linarith
  calc buchstabf c s = (s * buchstabf c s) / s := by field_simp
    _ = (c * (Real.log (s - 1) +
          ∫ t in (3 : ℝ)..(s - 1), (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u)) / s := by
        rw [hnum]
    _ = (c / s) * (Real.log (s - 1) +
          ∫ t in (3 : ℝ)..(s - 1), (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) := by
        ring

/-- Scaling linearity of `buchstabF` and `buchstabf` in `c`. -/
private theorem buchstabPairAux_smul (c : ℝ) :
    ∀ n s, (buchstabPairAux c n s).1 = c * (buchstabPairAux 1 n s).1 ∧
      (buchstabPairAux c n s).2 = c * (buchstabPairAux 1 n s).2 := by
  intro n
  induction n with
  | zero =>
    intro s
    simp only [buchstabPairAux]
    split_ifs
    · simp
    · simp [div_eq_mul_inv]
  | succ n ih =>
    intro s
    simp only [buchstabPairAux]
    split_ifs with h1 h2
    · exact ih s
    · constructor
      · ring
      · have hcongr : ∫ t in (2 : ℝ)..s, (buchstabPairAux c n (t - 1)).1 =
            ∫ t in (2 : ℝ)..s, c * (buchstabPairAux 1 n (t - 1)).1 := by
          refine integral_congr fun t _ => (ih (t - 1)).1
        rw [hcongr, intervalIntegral.integral_const_mul]
        ring
    · constructor
      · have hcongr : ∫ t in ((n : ℝ) + 2)..s, (buchstabPairAux c n (t - 1)).2 =
            ∫ t in ((n : ℝ) + 2)..s, c * (buchstabPairAux 1 n (t - 1)).2 := by
          refine integral_congr fun t _ => (ih (t - 1)).2
        rw [(ih ((n : ℝ) + 2)).1, hcongr, intervalIntegral.integral_const_mul]
        ring
      · have hcongr : ∫ t in ((n : ℝ) + 2)..s, (buchstabPairAux c n (t - 1)).1 =
            ∫ t in ((n : ℝ) + 2)..s, c * (buchstabPairAux 1 n (t - 1)).1 := by
          refine integral_congr fun t _ => (ih (t - 1)).1
        rw [(ih ((n : ℝ) + 2)).2, hcongr, intervalIntegral.integral_const_mul]
        ring

theorem buchstabF_smul (c s : ℝ) : buchstabF c s = c * buchstabF 1 s :=
  (buchstabPairAux_smul c (Nat.ceil s) s).1

theorem buchstabf_smul (c s : ℝ) : buchstabf c s = c * buchstabf 1 s :=
  (buchstabPairAux_smul c (Nat.ceil s) s).2

end BuchstabFunctions

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Buchstab Functions `F, f`: Strict Separation, Global Monotonicity, and Sandwich Bounds

Formalizes `buchstabDiff`, the Dickman-type self-averaging integral identity for `s * (F - f)`,
strict separation `buchstabf c s < buchstabF c s` for `c > 0, s > 0`, global monotonicity
(`buchstabF_antitoneOn`, `buchstabf_monotoneOn`), positivity, lower bounds at `s ≤ 3`, and
sandwich bounds `buchstabF_sandwich`, `buchstabf_sandwich`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

section BuchstabFunctions

/-- Difference `D(c, s) = F(c, s) - f(c, s)`. -/
noncomputable def buchstabDiff (c s : ℝ) : ℝ := buchstabF c s - buchstabf c s

theorem buchstabDiff_integral_eq (c : ℝ) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    s * buchstabDiff c s - a * buchstabDiff c a = - ∫ t in a..s, buchstabDiff c (t - 1) := by
  have hF := buchstabF_integral_eq c ha has
  have hf := buchstabf_integral_eq c ha has
  have hiF : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
  have hif : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
  have hsub := intervalIntegral.integral_sub hiF hif
  dsimp [buchstabDiff]
  linarith

/-- Dickman-type self-averaging integral identity for `g(s) = s * (F(c, s) - f(c, s))`:
for all `s ≥ 2`, `(s - 1) * g(s) = ∫ t in (s - 1)..s, g(t)`. -/
theorem buchstabDiff_self_integral (c : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    (s - 1) * (s * buchstabDiff c s) = ∫ t in (s - 1)..s, t * buchstabDiff c t := by
  let g : ℝ → ℝ := fun t => t * buchstabDiff c t
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_id.mul ((buchstabF_continuousOn c).sub (buchstabf_continuousOn c))
  have hg_one_two : ∀ t ∈ Set.Icc (1 : ℝ) 2, g t = c := by
    intro t ht
    dsimp [g, buchstabDiff]
    rw [buchstabF_on_zero_two c (by linarith [ht.1]) ht.2, buchstabf_le_two c ht.2, sub_zero]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp
  have hg_eq : ∀ t, 2 ≤ t → g t = c - ∫ u in (2 : ℝ)..t, g (u - 1) / (u - 1) := by
    intro t ht
    have hd := buchstabDiff_integral_eq c (le_refl 2) ht
    have hg2 : g 2 = c := hg_one_two 2 ⟨by norm_num, le_refl 2⟩
    have hcongr : ∫ u in (2 : ℝ)..t, buchstabDiff c (u - 1) =
        ∫ u in (2 : ℝ)..t, g (u - 1) / (u - 1) := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
      dsimp [g]
      field_simp
    rw [hcongr] at hd
    dsimp [g] at hd ⊢
    linarith [hg2]
  have hsub_cont : ContinuousOn (fun u => g (u - 1) / (u - 1)) (Set.Ioi 1) := by
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) fun u hu => ?_
    · refine hg_cont.comp (continuousOn_id.sub continuousOn_const) fun v hv => ?_
      have hv1 : 1 < v := Set.mem_Ioi.mp hv
      show 0 < v - 1
      linarith
    · have hu1 : 1 < u := Set.mem_Ioi.mp hu
      show u - 1 ≠ 0
      linarith
  have hcont_prod : ContinuousOn (fun x => (x - 1) * g x) (Set.Icc 2 s) :=
    (continuousOn_id.sub continuousOn_const).mul
      (hg_cont.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
  have hderiv : ∀ t ∈ Set.Ioo 2 s,
      HasDerivAt (fun x => (x - 1) * g x) (g t - g (t - 1)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hi : IntervalIntegrable (fun u => g (u - 1) / (u - 1)) volume 2 t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hsub_cont.mono fun u hu => ?_
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith
    have hca : ContinuousAt (fun u => g (u - 1) / (u - 1)) t :=
      hsub_cont.continuousAt (Ioi_mem_nhds ht1)
    have hmeas : StronglyMeasurableAtFilter (fun u => g (u - 1) / (u - 1)) (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hsub_cont t ht1
    have hI := intervalIntegral.integral_hasDerivAt_right hi hmeas hca
    have hg_d : HasDerivAt g (-(g (t - 1) / (t - 1))) t := by
      have hsub := (hasDerivAt_const t c).sub hI
      have hsub' : HasDerivAt (fun x => c - ∫ u in (2 : ℝ)..x, g (u - 1) / (u - 1))
          (-(g (t - 1) / (t - 1))) t := by
        convert hsub using 1
        ring
      refine hsub'.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht.1] with x hx
      exact hg_eq x hx.le
    have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    have hmul := hlin.mul hg_d
    convert hmul using 1
    have ht1_ne : t - 1 ≠ 0 := by linarith [ht.1]
    field_simp
    ring
  have hint_g2s : IntervalIntegrable g volume 2 s :=
    (hg_cont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith).intervalIntegrable
  have hint_gshift : IntervalIntegrable (fun t => g (t - 1)) volume 2 s :=
    (hg_cont.comp (continuousOn_id.sub continuousOn_const) fun t ht => by
      rw [Set.mem_uIcc] at ht
      show 0 < t - 1
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith).intervalIntegrable
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs hcont_prod hderiv (hint_g2s.sub hint_gshift)
  have hi_g12 : IntervalIntegrable g volume 1 2 :=
    (hg_cont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith).intervalIntegrable
  have hi_g1s1 : IntervalIntegrable g volume 1 (s - 1) :=
    (hg_cont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith).intervalIntegrable
  have hi_gs1s : IntervalIntegrable g volume (s - 1) s :=
    (hg_cont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith).intervalIntegrable
  rw [intervalIntegral.integral_sub hint_g2s hint_gshift] at hFTC
  have hshift := intervalIntegral.integral_comp_sub_right g 1 (a := 2) (b := s)
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hshift
  rw [hshift] at hFTC
  have hadd1 := integral_add_adjacent_intervals hi_g12 hint_g2s
  have hadd2 := integral_add_adjacent_intervals hi_g1s1 hi_gs1s
  have hI12 : ∫ t in (1 : ℝ)..2, g t = c := by
    have hcongr : EqOn g (fun _ => c) (uIcc 1 2) := fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact hg_one_two t ht
    rw [integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hg2 : g 2 = c := hg_one_two 2 ⟨by norm_num, le_refl 2⟩
  dsimp [g] at hFTC hadd1 hadd2 hI12 hg2 ⊢
  linarith

/-- Strict separation `f(c, s) < F(c, s)` for all `c > 0` and `s > 0`. -/
theorem buchstabf_lt_buchstabF {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    buchstabf c s < buchstabF c s := by
  by_cases hs2 : s ≤ 2
  · rw [buchstabf_le_two c hs2, buchstabF_on_zero_two c hs hs2]
    exact div_pos hc hs
  · have hs2' : 2 < s := lt_of_not_ge hs2
    let g : ℝ → ℝ := fun t => t * buchstabDiff c t
    have hg_cont : ContinuousOn g (Set.Ici 1) :=
      (continuousOn_id.mul ((buchstabF_continuousOn c).sub (buchstabf_continuousOn c))).mono
        fun t ht => by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp ht]
    have hg_one_two : ∀ t, 1 ≤ t → t ≤ 2 → g t = c := fun t ht1 ht2 => by
      dsimp [g, buchstabDiff]
      rw [buchstabF_on_zero_two c (by linarith) ht2, buchstabf_le_two c ht2, sub_zero]
      have ht0 : t ≠ 0 := by linarith
      field_simp
    have hpos_all : ∀ t, 1 ≤ t → 0 < g t := by
      by_contra hbad
      push Not at hbad
      let S : Set ℝ := Set.Ici (1 : ℝ) ∩ g ⁻¹' Set.Iic 0
      have hS_ne : S.Nonempty := by
        rcases hbad with ⟨t, ht1, hgt⟩
        exact ⟨t, ht1, hgt⟩
      have hS_bdd : BddBelow S := ⟨1, fun _ hx => hx.1⟩
      let t₀ : ℝ := sInf S
      have ht₀_ge1 : 1 ≤ t₀ := le_csInf hS_ne fun _ hx => hx.1
      have ht₀_lt : ∀ t, 1 ≤ t → t < t₀ → 0 < g t := fun t ht1 htt₀ => by
        by_contra hle
        have htS : t ∈ S := ⟨ht1, le_of_not_gt hle⟩
        exact absurd (csInf_le hS_bdd htS) (not_le.mpr htt₀)
      have hgt₀_le : g t₀ ≤ 0 := by
        have hc_closed : IsClosed S :=
          hg_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
        exact (hc_closed.csInf_mem hS_ne hS_bdd).2
      have ht₀_gt2 : 2 < t₀ := by
        by_contra hle2
        have ht₀_le2 : t₀ ≤ 2 := le_of_not_gt hle2
        have hgt₀_eq := hg_one_two t₀ ht₀_ge1 ht₀_le2
        linarith
      have hself := buchstabDiff_self_integral c ht₀_gt2.le
      have hI_eq : ∫ t in (t₀ - 1)..t₀, g t = 0 := by
        have hge0 : 0 ≤ g t₀ := by
          have htend : Tendsto g (𝓝[<] t₀) (𝓝 (g t₀)) :=
            (hg_cont.continuousAt (Ici_mem_nhds (by linarith : (1 : ℝ) < t₀))).tendsto.mono_left
              nhdsWithin_le_nhds
          refine ge_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < t₀)] with x hx
          exact (ht₀_lt x hx.1.le hx.2).le
        have hgt0_zero : g t₀ = 0 := le_antisymm hgt₀_le hge0
        have h0 : (t₀ - 1) * g t₀ = 0 := by simp [hgt0_zero]
        dsimp [g] at h0 ⊢
        linarith [hself]
      have hnonneg : ∀ t ∈ Ioc (t₀ - 1) t₀, 0 ≤ g t := fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have htend : Tendsto g (𝓝[<] t₀) (𝓝 (g t₀)) :=
            (hg_cont.continuousAt (Ici_mem_nhds (by linarith : (1 : ℝ) < t₀))).tendsto.mono_left
              nhdsWithin_le_nhds
          refine ge_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < t₀)] with x hx
          exact (ht₀_lt x hx.1.le hx.2).le
        · exact (ht₀_lt t (by linarith [ht.1]) hlt).le
      have hpos_mid : 0 < g (t₀ - 1 / 2) := ht₀_lt (t₀ - 1 / 2) (by linarith) (by linarith)
      have hcont_sub : ContinuousOn g (Icc (t₀ - 1) t₀) :=
        hg_cont.mono fun t ht => by simp only [Set.mem_Ici]; linarith [ht.1]
      have hpos_int : 0 < ∫ t in (t₀ - 1)..t₀, g t :=
        integral_pos (by linarith) hcont_sub hnonneg ⟨t₀ - 1 / 2, ⟨by linarith, by linarith⟩, hpos_mid⟩
      linarith
    have hgs : 0 < g s := hpos_all s (by linarith)
    have hdiff : 0 < buchstabDiff c s := by
      dsimp [g] at hgs
      exact pos_of_mul_pos_right hgs (by linarith)
    dsimp [buchstabDiff] at hdiff
    linarith

theorem buchstabF_antitoneOn_and_buchstabf_monotoneOn {c : ℝ} (hc : 0 < c) :
    AntitoneOn (buchstabF c) (Set.Ioi 0) ∧ MonotoneOn (buchstabf c) (Set.Ioi 0) := by
  have hstep : ∀ n : ℕ,
      AntitoneOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 2)) ∧
      MonotoneOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 2)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro a ha b hb hab
        rw [buchstabF_on_zero_two c ha.1 (by simpa using ha.2),
          buchstabF_on_zero_two c hb.1 (by simpa using hb.2)]
        exact div_le_div_of_nonneg_left hc.le ha.1 hab
      · intro a ha b hb _
        rw [buchstabf_le_two c (by simpa using ha.2), buchstabf_le_two c (by simpa using hb.2)]
    | succ n ih =>
      let S : Set ℝ :=
        { s ∈ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) |
          ¬ (AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s)) }
      by_cases hS : S.Nonempty
      · exfalso
        have hS_bdd : BddBelow S := ⟨(n : ℝ) + 2, fun _ hx => hx.1.1⟩
        let s₀ : ℝ := sInf S
        have hs₀_ge : (n : ℝ) + 2 ≤ s₀ := le_csInf hS fun _ hx => hx.1.1
        have hs₀_le : s₀ ≤ (n : ℝ) + 3 := by
          obtain ⟨w, hw⟩ := hS
          exact (csInf_le hS_bdd hw).trans hw.1.2
        have hs₀_pos : 0 < s₀ := by linarith
        have hgood_lt : ∀ s, s < s₀ →
            AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s) := by
          intro s hss₀
          by_cases hs2 : s ≤ (n : ℝ) + 2
          · exact ⟨ih.1.mono fun x hx => ⟨hx.1, hx.2.trans hs2⟩,
              ih.2.mono fun x hx => ⟨hx.1, hx.2.trans hs2⟩⟩
          · have hs_not : s ∉ S := fun hmem => absurd (csInf_le hS_bdd hmem) (not_le.mpr hss₀)
            have hs_mem : s ∈ Set.Icc ((n : ℝ) + 2) ((n : ℝ) + 3) := ⟨by linarith, by linarith⟩
            simp only [S, Set.mem_ofPred_eq, hs_mem, true_and, not_not] at hs_not
            exact hs_not
        have hgood_s₀ :
            AntitoneOn (buchstabF c) (Set.Ioc 0 s₀) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s₀) := by
          constructor
          · intro x hx y hy hxy
            rcases eq_or_lt_of_le hy.2 with hyeq | hylt
            · rw [hyeq] at hxy ⊢
              rcases eq_or_lt_of_le hxy with rfl | hxlt
              · exact le_refl _
              · have hca := (buchstabF_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
                have hle_ev : ∀ᶠ z in 𝓝[<] s₀, buchstabF c z ≤ buchstabF c x := by
                  filter_upwards [Ioo_mem_nhdsLT hxlt] with z hz
                  exact (hgood_lt z hz.2).1 ⟨hx.1, hz.1.le⟩ ⟨by linarith [hx.1, hz.1], le_refl z⟩ hz.1.le
                exact le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
            · exact (hgood_lt y hylt).1 ⟨hx.1, hxy⟩ ⟨hy.1, le_refl y⟩ hxy
          · intro x hx y hy hxy
            rcases eq_or_lt_of_le hy.2 with hyeq | hylt
            · rw [hyeq] at hxy ⊢
              rcases eq_or_lt_of_le hxy with rfl | hxlt
              · exact le_refl _
              · have hca := (buchstabf_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
                have hle_ev : ∀ᶠ z in 𝓝[<] s₀, buchstabf c x ≤ buchstabf c z := by
                  filter_upwards [Ioo_mem_nhdsLT hxlt] with z hz
                  exact (hgood_lt z hz.2).2 ⟨hx.1, hz.1.le⟩ ⟨by linarith [hx.1, hz.1], le_refl z⟩ hz.1.le
                exact ge_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
            · exact (hgood_lt y hylt).2 ⟨hx.1, hxy⟩ ⟨hy.1, le_refl y⟩ hxy
        have hs₀_not_mem : s₀ ∉ S := fun hmem => hmem.2 hgood_s₀
        have hs₀_lt : s₀ < (n : ℝ) + 3 := by
          rcases eq_or_lt_of_le hs₀_le with hEq | hlt
          · obtain ⟨w, hw⟩ := hS
            have hws : w = s₀ := le_antisymm (hw.1.2.trans hEq.symm.le) (csInf_le hS_bdd hw)
            exact absurd (hws ▸ hw) hs₀_not_mem
          · exact hlt
        have hgap : buchstabf c s₀ < buchstabF c s₀ := buchstabf_lt_buchstabF hc hs₀_pos
        let m : ℝ := (buchstabf c s₀ + buchstabF c s₀) / 2
        have hm1 : buchstabf c s₀ < m := by dsimp [m]; linarith
        have hm2 : m < buchstabF c s₀ := by dsimp [m]; linarith
        have hcaF : ContinuousAt (buchstabF c) s₀ :=
          (buchstabF_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
        have hcaf : ContinuousAt (buchstabf c) s₀ :=
          (buchstabf_continuousOn c).continuousAt (Ioi_mem_nhds hs₀_pos)
        have hev : ∀ᶠ v in 𝓝 s₀, m < buchstabF c v ∧ buchstabf c v < m :=
          (hcaF.eventually (Ioi_mem_nhds hm2)).and (hcaf.eventually (Iio_mem_nhds hm1))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        let ε : ℝ := min (δ / 2) ((n : ℝ) + 3 - s₀)
        have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
        have hε_le_top : s₀ + ε ≤ (n : ℝ) + 3 := by linarith [min_le_right (δ / 2) ((n : ℝ) + 3 - s₀)]
        have hδ_ball : ∀ v ∈ Set.Icc s₀ (s₀ + ε), m < buchstabF c v ∧ buchstabf c v < m := by
          intro v hv
          refine hδ ?_
          rw [Real.dist_eq, abs_lt]
          have hε_le : ε ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hv.1, hv.2]
        have hmono_loc : ∀ a b, s₀ ≤ a → a ≤ b → b ≤ s₀ + ε →
            buchstabF c b ≤ buchstabF c a ∧ buchstabf c a ≤ buchstabf c b := by
          intro a b hsa hab hbs
          have ha2 : 2 ≤ a := by linarith
          have hb0 : 0 < b := by linarith
          have hIF := buchstabF_integral_eq c ha2 hab
          have hIf := buchstabf_integral_eq c ha2 hab
          have hi_f : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a b :=
            buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
          have hi_F : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a b :=
            buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
          have hFa : m < buchstabF c a := (hδ_ball a ⟨hsa, hab.trans hbs⟩).1
          have hfa : buchstabf c a < m := (hδ_ball a ⟨hsa, hab.trans hbs⟩).2
          have hF_le : buchstabF c b ≤ buchstabF c a := by
            have hI_le : ∫ t in a..b, buchstabf c (t - 1) ≤ ∫ _ in a..b, buchstabF c a := by
              refine integral_mono_on hab hi_f intervalIntegrable_const fun t ht => ?_
              have ht1_pos : 0 < t - 1 := by linarith [ht.1]
              have ht1_le : t - 1 ≤ s₀ := by linarith [ht.2, hε_le_top]
              have hmono_t := hgood_s₀.2 ⟨ht1_pos, ht1_le⟩ ⟨hs₀_pos, le_refl s₀⟩ ht1_le
              linarith
            rw [intervalIntegral.integral_const, smul_eq_mul] at hI_le
            have hmul : b * buchstabF c b ≤ b * buchstabF c a := by linarith
            exact le_of_mul_le_mul_left hmul hb0
          have hf_le : buchstabf c a ≤ buchstabf c b := by
            have hI_ge : ∫ _ in a..b, buchstabf c a ≤ ∫ t in a..b, buchstabF c (t - 1) := by
              refine integral_mono_on hab intervalIntegrable_const hi_F fun t ht => ?_
              have ht1_pos : 0 < t - 1 := by linarith [ht.1]
              have ht1_le : t - 1 ≤ s₀ := by linarith [ht.2, hε_le_top]
              have hanti_t := hgood_s₀.1 ⟨ht1_pos, ht1_le⟩ ⟨hs₀_pos, le_refl s₀⟩ ht1_le
              linarith
            rw [intervalIntegral.integral_const, smul_eq_mul] at hI_ge
            have hmul : b * buchstabf c a ≤ b * buchstabf c b := by linarith
            exact le_of_mul_le_mul_left hmul hb0
          exact ⟨hF_le, hf_le⟩
        have hgood_ext :
            AntitoneOn (buchstabF c) (Set.Ioc 0 (s₀ + ε)) ∧
            MonotoneOn (buchstabf c) (Set.Ioc 0 (s₀ + ε)) := by
          constructor
          · intro x hx y hy hxy
            rcases le_or_gt y s₀ with hys₀ | hs₀y
            · exact hgood_s₀.1 ⟨hx.1, hxy.trans hys₀⟩ ⟨hy.1, hys₀⟩ hxy
            · rcases le_or_gt x s₀ with hxs₀ | hs₀x
              · have h1 := hgood_s₀.1 ⟨hx.1, hxs₀⟩ ⟨hs₀_pos, le_refl s₀⟩ hxs₀
                have h2 := (hmono_loc s₀ y (le_refl s₀) hs₀y.le hy.2).1
                exact h2.trans h1
              · exact (hmono_loc x y hs₀x.le hxy hy.2).1
          · intro x hx y hy hxy
            rcases le_or_gt y s₀ with hys₀ | hs₀y
            · exact hgood_s₀.2 ⟨hx.1, hxy.trans hys₀⟩ ⟨hy.1, hys₀⟩ hxy
            · rcases le_or_gt x s₀ with hxs₀ | hs₀x
              · have h1 := hgood_s₀.2 ⟨hx.1, hxs₀⟩ ⟨hs₀_pos, le_refl s₀⟩ hxs₀
                have h2 := (hmono_loc s₀ y (le_refl s₀) hs₀y.le hy.2).2
                exact h1.trans h2
              · exact (hmono_loc x y hs₀x.le hxy hy.2).2
        have hS_ge : ∀ s ∈ S, s₀ + ε ≤ s := fun s hs => by
          by_contra hlt
          have hs_le : s ≤ s₀ + ε := (not_le.mp hlt).le
          have hcontra : AntitoneOn (buchstabF c) (Set.Ioc 0 s) ∧ MonotoneOn (buchstabf c) (Set.Ioc 0 s) :=
            ⟨hgood_ext.1.mono fun x hx => ⟨hx.1, hx.2.trans hs_le⟩,
             hgood_ext.2.mono fun x hx => ⟨hx.1, hx.2.trans hs_le⟩⟩
          exact hs.2 hcontra
        have hinf : s₀ + ε ≤ sInf S := le_csInf hS hS_ge
        linarith
      · have hnot : ((n : ℝ) + 3) ∉ S := fun hmem => hS ⟨(n : ℝ) + 3, hmem⟩
        dsimp only [S] at hnot
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_refl, and_true] at hnot
        have hres : AntitoneOn (buchstabF c) (Set.Ioc 0 ((n : ℝ) + 3)) ∧
            MonotoneOn (buchstabf c) (Set.Ioc 0 ((n : ℝ) + 3)) := by
          by_contra hbad
          exact hnot ⟨by linarith, hbad⟩
        convert hres using 2 <;> (push_cast; ring)
  constructor
  · intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact (hstep n).1 ⟨hx, by linarith⟩ ⟨hy, by linarith⟩ hxy
  · intro x hx y hy hxy
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact (hstep n).2 ⟨hx, by linarith⟩ ⟨hy, by linarith⟩ hxy

theorem buchstabF_antitoneOn {c : ℝ} (hc : 0 < c) : AntitoneOn (buchstabF c) (Set.Ioi 0) :=
  (buchstabF_antitoneOn_and_buchstabf_monotoneOn hc).1

theorem buchstabf_monotoneOn {c : ℝ} (hc : 0 < c) : MonotoneOn (buchstabf c) (Set.Ioi 0) :=
  (buchstabF_antitoneOn_and_buchstabf_monotoneOn hc).2

theorem buchstabF_antitoneOn_one {c : ℝ} (hc : 0 < c) : AntitoneOn (buchstabF c) (Set.Ici 1) :=
  (buchstabF_antitoneOn hc).mono fun _ hx => by simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp hx]

theorem buchstabf_monotoneOn_zero {c : ℝ} (hc : 0 < c) : MonotoneOn (buchstabf c) (Set.Ici 0) := by
  intro x hx y hy hxy
  · rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx0
    · rw [buchstabf_le_two c (by norm_num)]
      rcases le_or_gt y 2 with hy2 | hy2
      · rw [buchstabf_le_two c hy2]
      · have h2 := (buchstabf_monotoneOn hc) (by norm_num : (0 : ℝ) < 2)
          (by simp only [Set.mem_Ioi]; linarith) hy2.le
        rw [buchstabf_le_two c (le_refl 2)] at h2
        exact h2
    · exact (buchstabf_monotoneOn hc) hx0 (lt_of_lt_of_le hx0 hxy) hxy

theorem buchstabf_nonneg {c : ℝ} (hc : 0 ≤ c) (s : ℝ) : 0 ≤ buchstabf c s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [buchstabf_smul, zero_mul]
  · rcases le_or_gt s 2 with hs2 | hs2
    · rw [buchstabf_le_two c hs2]
    · have h := (buchstabf_monotoneOn hc_pos) (by norm_num : (0 : ℝ) < 2)
        (by simp only [Set.mem_Ioi]; linarith) hs2.le
      rw [buchstabf_le_two c (le_refl 2)] at h
      exact h

theorem buchstabF_pos {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : 0 < buchstabF c s :=
  lt_of_le_of_lt (buchstabf_nonneg hc.le s) (buchstabf_lt_buchstabF hc hs)

theorem one_lt_buchstabF_cBuchstab_three : 1 < buchstabF cBuchstab 3 := by
  rw [buchstabF_on_zero_three cBuchstab (by norm_num) (le_refl 3)]
  have h := three_lt_cBuchstab
  linarith

theorem one_lt_buchstabF_cBuchstab_of_le_three {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) :
    1 < buchstabF cBuchstab s :=
  lt_of_lt_of_le one_lt_buchstabF_cBuchstab_three
    ((buchstabF_antitoneOn cBuchstab_pos) hs0 (by norm_num) hs3)

theorem buchstabF_sandwich {c : ℝ} (hc : 0 < c) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    a * buchstabF c a + (s - a) * buchstabf c (a - 1) ≤ s * buchstabF c s ∧
    s * buchstabF c s ≤ a * buchstabF c a + (s - a) * buchstabf c (s - 1) := by
  have hEq := buchstabF_integral_eq c ha has
  have hi : IntervalIntegrable (fun t => buchstabf c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabf_continuousOn c) (by linarith) (by linarith)
  have hlo : (s - a) * buchstabf c (a - 1) ≤ ∫ t in a..s, buchstabf c (t - 1) := by
    have hc_int : ∫ _ in a..s, buchstabf c (a - 1) = (s - a) * buchstabf c (a - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has intervalIntegrable_const hi fun t ht => ?_
    exact (buchstabf_monotoneOn hc) (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith [ha, ht.1]) (by linarith [ht.1])
  have hhi : ∫ t in a..s, buchstabf c (t - 1) ≤ (s - a) * buchstabf c (s - 1) := by
    have hc_int : ∫ _ in a..s, buchstabf c (s - 1) = (s - a) * buchstabf c (s - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has hi intervalIntegrable_const fun t ht => ?_
    exact (buchstabf_monotoneOn hc) (by simp only [Set.mem_Ioi]; linarith [ha, ht.1])
      (by simp only [Set.mem_Ioi]; linarith) (by linarith [ht.2])
  constructor <;> linarith

theorem buchstabf_sandwich {c : ℝ} (hc : 0 < c) {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    a * buchstabf c a + (s - a) * buchstabF c (s - 1) ≤ s * buchstabf c s ∧
    s * buchstabf c s ≤ a * buchstabf c a + (s - a) * buchstabF c (a - 1) := by
  have hEq := buchstabf_integral_eq c ha has
  have hi : IntervalIntegrable (fun t => buchstabF c (t - 1)) volume a s :=
    buchstab_intervalIntegrable_shift (buchstabF_continuousOn c) (by linarith) (by linarith)
  have hlo : (s - a) * buchstabF c (s - 1) ≤ ∫ t in a..s, buchstabF c (t - 1) := by
    have hc_int : ∫ _ in a..s, buchstabF c (s - 1) = (s - a) * buchstabF c (s - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has intervalIntegrable_const hi fun t ht => ?_
    exact (buchstabF_antitoneOn hc) (by simp only [Set.mem_Ioi]; linarith [ha, ht.1])
      (by simp only [Set.mem_Ioi]; linarith) (by linarith [ht.2])
  have hhi : ∫ t in a..s, buchstabF c (t - 1) ≤ (s - a) * buchstabF c (a - 1) := by
    have hc_int : ∫ _ in a..s, buchstabF c (a - 1) = (s - a) * buchstabF c (a - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc_int]
    refine integral_mono_on has hi intervalIntegrable_const fun t ht => ?_
    exact (buchstabF_antitoneOn hc) (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith [ha, ht.1]) (by linarith [ht.1])
  constructor <;> linarith

end BuchstabFunctions

end BuchstabSwitching
end SphMS
