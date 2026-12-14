import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace AdjacentRootEnvelopeProof

noncomputable def Pfn (t k : ℕ) : ℝ :=
  ((k : ℝ) - (t : ℝ)) * ((k : ℝ) - (t : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) + 1))

lemma Pfn_nonneg {t : ℕ} (ht : 1 ≤ t) (k : ℕ) : 0 ≤ Pfn t k := by
  unfold Pfn
  have hden : (0 : ℝ) < (t : ℝ) * ((t : ℝ) + 1) := by
    have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    positivity
  refine div_nonneg ?_ (le_of_lt hden)
  by_cases hkt : k ≤ t
  · have h1 : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
    nlinarith
  · have h1 : t + 1 ≤ k := by omega
    have h2 : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    nlinarith

lemma Pfn_expand {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    Pfn t k = 1 + (-2 / ((t : ℝ) + 1)) * (k : ℝ) +
      (1 / ((t : ℝ) * ((t : ℝ) + 1))) * (k : ℝ) * ((k : ℝ) - 1) := by
  unfold Pfn
  have ht0 : (t : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    exact ne_of_gt this
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ht0, ht1]
  ring

lemma Pfn_at_succ (t : ℕ) : Pfn t (t + 1) = 0 := by
  unfold Pfn
  push_cast
  ring

lemma Pfn_at_self (t : ℕ) : Pfn t t = 0 := by
  unfold Pfn
  ring

lemma main_proof (n : ℕ) (a b : ℝ) (hn : 3 ≤ n)
    (hQ : ∀ k ∈ Finset.Icc 1 n, 0 ≤ 1 + a * (k : ℝ) + b * (k : ℝ) * ((k : ℝ) - 1)) :
    ∃ (t : ℕ) (r : ℝ), 1 ≤ t ∧ t + 2 ≤ n ∧ 0 ≤ r ∧ r ≤ 1 ∧
      ∀ k ∈ Finset.Icc 0 n,
        0 ≤ r * Pfn t k + (1 - r) * Pfn (t + 1) k ∧
        r * Pfn t k + (1 - r) * Pfn (t + 1) k ≤ 1 + a * (k : ℝ) + b * (k : ℝ) * ((k : ℝ) - 1) := by
  have hcomb_nn : ∀ (t : ℕ) (r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ 1 → ∀ k : ℕ,
      0 ≤ r * Pfn t k + (1 - r) * Pfn (t + 1) k := by
    intro t r ht hr0 hr1 k
    have h1 := Pfn_nonneg ht k
    have h2 := Pfn_nonneg (by omega : 1 ≤ t + 1) k
    nlinarith
  by_cases hb_hi : 1 / 2 ≤ b
  · refine ⟨1, 1, le_rfl, by omega, by norm_num, le_rfl, fun k hk => ?_⟩
    refine ⟨hcomb_nn 1 1 le_rfl (by norm_num) le_rfl k, ?_⟩
    have hQ1 : 0 ≤ 1 + a := by
      have h := hQ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      norm_num at h
      linarith
    have hP1 : Pfn 1 k = 1 - (k : ℝ) + (1 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
      have h := Pfn_expand (le_rfl : 1 ≤ 1) k
      norm_num at h
      linarith
    have hsimp : (1 : ℝ) * Pfn 1 k + (1 - 1) * Pfn 2 k = Pfn 1 k := by ring
    rw [hsimp, hP1]
    by_cases hk0 : k = 0
    · subst hk0; norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      nlinarith
  · push Not at hb_hi
    by_cases hb_lo : b ≤ 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))
    · refine ⟨n - 2, 0, by omega, by omega, le_rfl, by norm_num, fun k hk => ?_⟩
      refine ⟨hcomb_nn (n - 2) 0 (by omega) le_rfl (by norm_num) k, ?_⟩
      have hsimp : (0 : ℝ) * Pfn (n - 2) k + (1 - 0) * Pfn (n - 2 + 1) k = Pfn (n - 1) k := by
        have hidx : n - 2 + 1 = n - 1 := by omega
        rw [hidx]; ring
      rw [hsimp]
      by_cases hk0 : k = 0
      · subst hk0
        have hP0 := Pfn_expand (by omega : 1 ≤ n - 1) 0
        norm_num at hP0
        rw [hP0]
        norm_num
      · have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hQn : 0 ≤ 1 + a * (n : ℝ) + b * (n : ℝ) * ((n : ℝ) - 1) :=
          hQ n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hPn_zero : Pfn (n - 1) n = 0 := by
          have h1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [h1]
          exact Pfn_at_succ (n - 1)
        have hPn_exp : Pfn (n - 1) n =
            1 + (-2 / (n : ℝ)) * (n : ℝ) +
              (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * (n : ℝ) * ((n : ℝ) - 1) := by
          have h := Pfn_expand (by omega : 1 ≤ n - 1) n
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            have : (n - 1) + 1 = n := by omega
            exact_mod_cast this
          rwa [hcast] at h
        have hPk_exp : Pfn (n - 1) k =
            1 + (-2 / (n : ℝ)) * (k : ℝ) +
              (1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * (k : ℝ) * ((k : ℝ) - 1) := by
          have h := Pfn_expand (by omega : 1 ≤ n - 1) k
          have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            have : (n - 1) + 1 = n := by omega
            exact_mod_cast this
          rwa [hcast] at h
        have hdiff_n : 0 ≤ (n : ℝ) * ((a - (-2 / (n : ℝ))) +
            (b - 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * ((n : ℝ) - 1)) := by
          have : 1 + a * (n : ℝ) + b * (n : ℝ) * ((n : ℝ) - 1) - Pfn (n - 1) n =
              (n : ℝ) * ((a - (-2 / (n : ℝ))) +
                (b - 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * ((n : ℝ) - 1)) := by
            rw [hPn_exp]; ring
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlin_n : 0 ≤ (a - (-2 / (n : ℝ))) +
            (b - 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * ((n : ℝ) - 1) := by
          nlinarith
        have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hlin_k : 0 ≤ (a - (-2 / (n : ℝ))) +
            (b - 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * ((k : ℝ) - 1) := by
          nlinarith
        have hdiff_k : 1 + a * (k : ℝ) + b * (k : ℝ) * ((k : ℝ) - 1) - Pfn (n - 1) k =
            (k : ℝ) * ((a - (-2 / (n : ℝ))) +
              (b - 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) * ((k : ℝ) - 1)) := by
          rw [hPk_exp]; ring
        nlinarith
    · push Not at hb_lo
      let S : Finset ℕ := (Finset.Icc 1 (n - 2)).filter
        (fun t => 1 / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ)) ≤ b)
      have hS_ne : S.Nonempty := by
        refine ⟨n - 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
        have h1 : n - 2 + 1 = n - 1 := by omega
        have h2 : n - 2 + 2 = n := by omega
        rw [h1, h2]
        exact le_of_lt hb_lo
      let t : ℕ := S.min' hS_ne
      have ht_mem : t ∈ S := Finset.min'_mem S hS_ne
      have ht_icc := (Finset.mem_filter.mp ht_mem).1
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht_icc).1
      have htn2 : t ≤ n - 2 := (Finset.mem_Icc.mp ht_icc).2
      have hbt1_le : 1 / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ)) ≤ b :=
        (Finset.mem_filter.mp ht_mem).2
      have hb_le_bt : b ≤ 1 / ((t : ℝ) * ((t : ℝ) + 1)) := by
        by_cases ht_eq1 : t = 1
        · rw [ht_eq1]; norm_num; linarith
        · have htm1_not : t - 1 ∉ S := by
            intro hmem
            have hle : t ≤ t - 1 := Finset.min'_le S (t - 1) hmem
            omega
          have htm1_icc : t - 1 ∈ Finset.Icc 1 (n - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hnot_le : ¬ (1 / (((t - 1 + 1 : ℕ) : ℝ) * ((t - 1 + 2 : ℕ) : ℝ)) ≤ b) := by
            intro hle
            exact htm1_not (Finset.mem_filter.mpr ⟨htm1_icc, hle⟩)
          push Not at hnot_le
          have hc1 : t - 1 + 1 = t := by omega
          have hc2 : t - 1 + 2 = t + 1 := by omega
          rw [hc1, hc2] at hnot_le
          push_cast at hnot_le
          exact le_of_lt hnot_le
      let bt : ℝ := 1 / ((t : ℝ) * ((t : ℝ) + 1))
      let bt1 : ℝ := 1 / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ))
      have hbt1_eq : bt1 = 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
        dsimp [bt1]; push_cast; rfl
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
      have hgap_pos : 0 < bt - bt1 := by
        rw [hbt1_eq]
        dsimp [bt]
        have hd1 : (0 : ℝ) < (t : ℝ) * ((t : ℝ) + 1) := by positivity
        have hd2 : (0 : ℝ) < ((t : ℝ) + 1) * ((t : ℝ) + 2) := by positivity
        rw [sub_pos, div_lt_div_iff₀ hd2 hd1]
        nlinarith
      let r : ℝ := (b - bt1) / (bt - bt1)
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (le_of_lt hgap_pos)
      have hr1 : r ≤ 1 := (div_le_one hgap_pos).mpr (by linarith)
      have hcomb_b : r * bt + (1 - r) * bt1 = b := by
        dsimp [r]
        have hne : bt - bt1 ≠ 0 := ne_of_gt hgap_pos
        field_simp [hne]
        ring
      refine ⟨t, r, ht1, by omega, hr0, hr1, fun k _ => ?_⟩
      refine ⟨hcomb_nn t r ht1 hr0 hr1 k, ?_⟩
      let at0 : ℝ := -2 / ((t : ℝ) + 1)
      let at1 : ℝ := -2 / (((t + 1 : ℕ) : ℝ) + 1)
      have hR_exp : ∀ j : ℕ,
          r * Pfn t j + (1 - r) * Pfn (t + 1) j =
            1 + (r * at0 + (1 - r) * at1) * (j : ℝ) + b * (j : ℝ) * ((j : ℝ) - 1) := by
        intro j
        have h1 := Pfn_expand ht1 j
        have h2 := Pfn_expand (by omega : 1 ≤ t + 1) j
        have hbt1_cast : 1 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) = bt1 := by
          dsimp [bt1]; push_cast; ring
        rw [h1, h2, hbt1_cast]
        have : r * (1 + at0 * (j : ℝ) + bt * (j : ℝ) * ((j : ℝ) - 1)) +
            (1 - r) * (1 + at1 * (j : ℝ) + bt1 * (j : ℝ) * ((j : ℝ) - 1)) =
            1 + (r * at0 + (1 - r) * at1) * (j : ℝ) + (r * bt + (1 - r) * bt1) * (j : ℝ) * ((j : ℝ) - 1) := by
          ring
        rw [this, hcomb_b]
      have hR_root : r * Pfn t (t + 1) + (1 - r) * Pfn (t + 1) (t + 1) = 0 := by
        rw [Pfn_at_succ, Pfn_at_self]; ring
      have hQ_root : 0 ≤ 1 + a * ((t + 1 : ℕ) : ℝ) + b * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1) :=
        hQ (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hdiff_root : (a - (r * at0 + (1 - r) * at1)) * ((t + 1 : ℕ) : ℝ) =
          (1 + a * ((t + 1 : ℕ) : ℝ) + b * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1)) -
          (r * Pfn t (t + 1) + (1 - r) * Pfn (t + 1) (t + 1)) := by
        rw [hR_exp (t + 1)]; ring
      have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
      have ha_ge : 0 ≤ a - (r * at0 + (1 - r) * at1) := by
        have hprod : 0 ≤ (a - (r * at0 + (1 - r) * at1)) * ((t + 1 : ℕ) : ℝ) := by linarith
        nlinarith
      have hdiff_k : 1 + a * (k : ℝ) + b * (k : ℝ) * ((k : ℝ) - 1) -
          (r * Pfn t k + (1 - r) * Pfn (t + 1) k) =
          (a - (r * at0 + (1 - r) * at1)) * (k : ℝ) := by
        rw [hR_exp k]; ring
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith

end AdjacentRootEnvelopeProof

theorem Conjectures.TwinPrimes.AdjacentRootEnvelopeForDepthPrices : (by
  classical
  exact
    ∀ (n : ℕ) (a b : ℝ), 3 ≤ n →
    let Q := fun k : ℕ => 1+a*(k:ℝ)+b*(k:ℝ)*((k:ℝ)-1)
    let P := fun t k : ℕ => ((k:ℝ)-t)*((k:ℝ)-t-1)/((t:ℝ)*((t:ℝ)+1))
    (∀ k ∈ Finset.Icc 1 n, 0 ≤ Q k) →
    ∃ (t : ℕ) (r : ℝ), 1 ≤ t ∧ t+2 ≤ n ∧ 0 ≤ r ∧ r ≤ 1 ∧
     ∀ k ∈ Finset.Icc 0 n, 0 ≤ r*P t k+(1-r)*P (t+1) k ∧ r*P t k+(1-r)*P (t+1) k ≤ Q k) := by
  classical
  intro n a b hn
  dsimp only
  intro hQ
  exact AdjacentRootEnvelopeProof.main_proof n a b hn hQ
