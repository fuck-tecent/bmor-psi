import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorRect
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorWoff

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorBridge
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### 1. Universal Ordered-Semiprime Discrepancy & High-Divisor Modulus Pruning -/

lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hun : (∑ x ∈ t i ∪ s.biUnion t, f x) + (∑ x ∈ t i ∩ s.biUnion t, f x) =
        (∑ x ∈ t i, f x) + (∑ x ∈ s.biUnion t, f x) := Finset.sum_union_inter
    have hnn : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

lemma card_Icc_mod_eq_le (N d r : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => m % d = r)).card ≤ N / d + 1 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hsub : (Finset.Icc 1 N).filter (fun m => m % 0 = r) ⊆ {r} := by
      intro m hm
      have hmr := (Finset.mem_filter.mp hm).2
      rw [Nat.mod_zero] at hmr
      exact Finset.mem_singleton.mpr hmr
    simpa using Finset.card_le_card hsub
  · refine (Finset.card_le_card_of_injOn (t := Finset.range (N / d + 1)) (fun m => m / d) ?_ ?_).trans
      (by simp)
    · intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm1))
    · intro m₁ hm₁ m₂ hm₂ hdiv
      dsimp at hdiv
      have hr₁ : m₁ % d = r := (Finset.mem_filter.mp hm₁).2
      have hr₂ : m₂ % d = r := (Finset.mem_filter.mp hm₂).2
      calc m₁ = d * (m₁ / d) + m₁ % d := (Nat.div_add_mod m₁ d).symm
        _ = d * (m₂ / d) + m₂ % d := by rw [hdiv, hr₁, hr₂]
        _ = m₂ := Nat.div_add_mod m₂ d

lemma abs_discN_ordered_primes_le
    {N d : ℕ} {T : Finset (ℕ × ℕ)}
    (_hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (hT : ∀ v ∈ T, v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ v.1 * v.2 < N) :
    |discN T N d| ≤ 3 * (N : ℝ) / (d.totient : ℝ) := by
  have hinj : Set.InjOn (fun v : ℕ × ℕ => v.1 * v.2) (T : Set (ℕ × ℕ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨hr₁, hq₁, hlt₁, _⟩ := hT v₁ hv₁
    obtain ⟨hr₂, hq₂, hlt₂, _⟩ := hT v₂ hv₂
    have h := semiprime_ordered_unique hr₁ hq₁ hlt₁ hr₂ hq₂ hlt₂ heq
    exact Prod.ext h.1 h.2
  have hmaps_all : ∀ v ∈ T, v.1 * v.2 ∈ Finset.Icc 1 N := by
    intro v hv
    obtain ⟨hr, hq, _, hltN⟩ := hT v hv
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos hq.pos, hltN.le⟩
  have hcard_T : T.card ≤ N := by
    have hle := Finset.card_le_card_of_injOn (t := Finset.Icc 1 N)
      (fun v : ℕ × ℕ => v.1 * v.2) hmaps_all hinj
    simpa [Nat.card_Icc] using hle
  have hcard_hit : (T.filter (fun v => (v.1 * v.2) % d = N % d)).card ≤ N / d + 1 := by
    have hle : (T.filter (fun v => (v.1 * v.2) % d = N % d)).card ≤
        ((Finset.Icc 1 N).filter (fun m => m % d = N % d)).card := by
      refine Finset.card_le_card_of_injOn
        (t := (Finset.Icc 1 N).filter (fun m => m % d = N % d))
        (fun v : ℕ × ℕ => v.1 * v.2) ?_ ?_
      · intro v hv
        have hvf := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hmaps_all v hvf.1, hvf.2⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        exact hinj (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 heq
    exact hle.trans (card_Icc_mod_eq_le N d (N % d))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  have hphi_le_d : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
  have hhit_R : (((T.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ)) ≤
      2 * ((N : ℝ) / (d.totient : ℝ)) := by
    have h1 : ((N / d + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
      push_cast
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self N d
      linarith
    have h2 : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [one_le_div hd_pos]; exact_mod_cast hdN
    have h3 : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) / (d.totient : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hphi_pos hphi_le_d
    have h0 : (((T.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ)) ≤
        ((N / d + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_hit
    linarith
  have hmain_R : (((T.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ)) /
      (d.totient : ℝ) ≤ (N : ℝ) / (d.totient : ℝ) := by
    apply div_le_div_of_nonneg_right _ hphi_pos.le
    exact_mod_cast (Finset.card_filter_le _ _).trans hcard_T
  unfold discN
  have hA_nn : 0 ≤ (((T.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ)) :=
    Nat.cast_nonneg _
  have hB_nn : 0 ≤ (((T.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ)) /
      (d.totient : ℝ) := by positivity
  have h3eq : 3 * (N : ℝ) / (d.totient : ℝ) = 3 * ((N : ℝ) / (d.totient : ℝ)) := by ring
  rw [h3eq, abs_le]
  constructor <;> linarith

theorem high_divisor_pruning_expansion
    {N A B J : ℕ} {S_mod : Finset ℕ} {w : ℕ → ℝ} {cost L_τ : ℝ}
    {T : Finset (ℕ × ℕ)}
    (hN : 1 ≤ N) (hcost : 0 ≤ cost) (hLτ : 1 ≤ L_τ)
    (hS_sub : S_mod ⊆ Finset.Icc 1 N)
    (hexp : Dyadic2k.RI.RealBilinearExpansion S_mod w A B J cost)
    (hT : ∀ v ∈ T, v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ v.1 * v.2 < N) :
    ∃ (M : ℕ) (v_wt : Fin M → ℝ) (α_tr β_tr : Fin M → ℕ → ℝ),
      (∑ i, |v_wt i|) ≤ cost ∧
      (∀ i n, |α_tr i n| ≤ L_τ ^ J ∧ |β_tr i n| ≤ L_τ ^ J) ∧
      (∀ i n, (A < n → α_tr i n = 0) ∧ (B < n → β_tr i n = 0)) ∧
      let w_tr : ℕ → ℝ := fun d =>
        ∑ i, v_wt i * ∑ d₁ ∈ d.divisors, α_tr i d₁ * β_tr i (d / d₁)
      ∑ d ∈ S_mod, |w d - w_tr d| * |discN T N d| ≤
        (12 * cost * (N : ℝ) / L_τ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * J + 2) + 1) := by
  rcases hexp with ⟨M, v_wt, α, β, hv_cost, hαβ_bd, hαβ_supp, hw_eq⟩
  let α_tr : Fin M → ℕ → ℝ := fun i n => if (n.divisors.card : ℝ) ≤ L_τ then α i n else 0
  let β_tr : Fin M → ℕ → ℝ := fun i n => if (n.divisors.card : ℝ) ≤ L_τ then β i n else 0
  refine ⟨M, v_wt, α_tr, β_tr, hv_cost, ?_, ?_, ?_⟩
  · intro i n
    constructor
    · dsimp [α_tr]
      split_ifs with hle
      · exact (hαβ_bd i n).1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle J)
      · rw [abs_zero]; positivity
    · dsimp [β_tr]
      split_ifs with hle
      · exact (hαβ_bd i n).2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hle J)
      · rw [abs_zero]; positivity
  · intro i n
    constructor
    · intro hAn; dsimp [α_tr]; rw [(hαβ_supp i n).1 hAn, ite_self]
    · intro hBn; dsimp [β_tr]; rw [(hαβ_supp i n).2 hBn, ite_self]
  · intro w_tr
    have hw_agree : ∀ d ∈ S_mod, (d.divisors.card : ℝ) ≤ L_τ → w d = w_tr d := by
      intro d hd hle
      have hd_pos : d ≠ 0 := by
        have := (Finset.mem_Icc.mp (hS_sub hd)).1; omega
      rw [hw_eq d hd]
      dsimp [w_tr]
      apply Finset.sum_congr rfl; intro i _
      congr 1
      apply Finset.sum_congr rfl; intro d₁ hd₁
      have hdvd1 : d₁ ∣ d := (Nat.mem_divisors.mp hd₁).1
      have hdvd2 : (d / d₁) ∣ d := Nat.div_dvd_of_dvd hdvd1
      have h1nat : d₁.divisors.card ≤ d.divisors.card :=
        ExceptionalModuli.divisors_card_le_of_dvd hdvd1 hd_pos
      have h2nat : (d / d₁).divisors.card ≤ d.divisors.card :=
        ExceptionalModuli.divisors_card_le_of_dvd hdvd2 hd_pos
      have h1 : (d₁.divisors.card : ℝ) ≤ L_τ :=
        (show (d₁.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) by exact_mod_cast h1nat).trans hle
      have h2 : ((d / d₁).divisors.card : ℝ) ≤ L_τ :=
        (show ((d / d₁).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) by exact_mod_cast h2nat).trans hle
      simp only [α_tr, β_tr, h1, h2, ↓reduceIte]
    have hw_diff_bd : ∀ d ∈ S_mod, ¬ ((d.divisors.card : ℝ) ≤ L_τ) →
        |w d - w_tr d| ≤ (2 * cost / L_τ) * ((d.divisors.card : ℝ) ^ (2 * J + 2)) := by
      intro d hd hgt
      push Not at hgt
      have hd_pos : d ≠ 0 := by
        have := (Finset.mem_Icc.mp (hS_sub hd)).1; omega
      have hper_box : ∀ (aF bF : Fin M → ℕ → ℝ),
          (∀ i n, |aF i n| ≤ (n.divisors.card : ℝ) ^ J ∧ |bF i n| ≤ (n.divisors.card : ℝ) ^ J) →
          |∑ i, v_wt i * ∑ d₁ ∈ d.divisors, aF i d₁ * bF i (d / d₁)| ≤
            cost * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
        intro aF bF hbd
        calc |∑ i, v_wt i * ∑ d₁ ∈ d.divisors, aF i d₁ * bF i (d / d₁)|
            ≤ ∑ i, |v_wt i * ∑ d₁ ∈ d.divisors, aF i d₁ * bF i (d / d₁)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |v_wt i| * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
              apply Finset.sum_le_sum; intro i _
              rw [abs_mul]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              calc |∑ d₁ ∈ d.divisors, aF i d₁ * bF i (d / d₁)|
                  ≤ ∑ d₁ ∈ d.divisors, |aF i d₁ * bF i (d / d₁)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _d₁ ∈ d.divisors, ((d.divisors.card : ℝ) ^ (2 * J)) := by
                    apply Finset.sum_le_sum; intro d₁ hd₁
                    rw [abs_mul]
                    have hdvd1 : d₁ ∣ d := (Nat.mem_divisors.mp hd₁).1
                    have hdvd2 : (d / d₁) ∣ d := Nat.div_dvd_of_dvd hdvd1
                    have hτ1 : (d₁.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
                      exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd hdvd1 hd_pos
                    have hτ2 : ((d / d₁).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
                      exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd hdvd2 hd_pos
                    have ha := (hbd i d₁).1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ1 J)
                    have hb := (hbd i (d / d₁)).2.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ2 J)
                    calc |aF i d₁| * |bF i (d / d₁)|
                        ≤ ((d.divisors.card : ℝ) ^ J) * ((d.divisors.card : ℝ) ^ J) :=
                          mul_le_mul ha hb (abs_nonneg _) (by positivity)
                      _ = (d.divisors.card : ℝ) ^ (2 * J) := by
                          rw [← pow_add]; congr 1; omega
                _ = (d.divisors.card : ℝ) ^ (2 * J + 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
          _ = (∑ i, |v_wt i|) * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
              rw [← Finset.sum_mul]
          _ ≤ cost * ((d.divisors.card : ℝ) ^ (2 * J + 1)) :=
              mul_le_mul_of_nonneg_right hv_cost (by positivity)
      have hw1 : |w d| ≤ cost * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
        rw [hw_eq d hd]; exact hper_box α β hαβ_bd
      have hw2 : |w_tr d| ≤ cost * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
        apply hper_box α_tr β_tr
        intro i n
        constructor
        · dsimp [α_tr]; split_ifs
          · exact (hαβ_bd i n).1
          · rw [abs_zero]; positivity
        · dsimp [β_tr]; split_ifs
          · exact (hαβ_bd i n).2
          · rw [abs_zero]; positivity
      have h1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) / L_τ := (one_le_div (by positivity)).mpr hgt.le
      calc |w d - w_tr d|
          ≤ |w d| + |w_tr d| := abs_sub _ _
        _ ≤ 2 * cost * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by linarith
        _ ≤ (2 * cost * ((d.divisors.card : ℝ) ^ (2 * J + 1))) * ((d.divisors.card : ℝ) / L_τ) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = (2 * cost / L_τ) * ((d.divisors.card : ℝ) ^ (2 * J + 2)) := by
            rw [pow_succ]; ring
    calc ∑ d ∈ S_mod, |w d - w_tr d| * |discN T N d|
        ≤ ∑ d ∈ S_mod,
            ((6 * cost * (N : ℝ) / L_τ) *
              (((d.divisors.card : ℝ) ^ (2 * J + 2)) / (d.totient : ℝ))) := by
          apply Finset.sum_le_sum; intro d hd
          by_cases hle : (d.divisors.card : ℝ) ≤ L_τ
          · rw [hw_agree d hd hle, sub_self, abs_zero, zero_mul]
            positivity
          · have hdI := Finset.mem_Icc.mp (hS_sub hd)
            have hdisc := abs_discN_ordered_primes_le hN hdI.1 hdI.2 hT
            have hw := hw_diff_bd d hd hle
            calc |w d - w_tr d| * |discN T N d|
                ≤ ((2 * cost / L_τ) * ((d.divisors.card : ℝ) ^ (2 * J + 2))) *
                    (3 * (N : ℝ) / (d.totient : ℝ)) :=
                  mul_le_mul hw hdisc (abs_nonneg _) (by positivity)
              _ = (6 * cost * (N : ℝ) / L_τ) *
                    (((d.divisors.card : ℝ) ^ (2 * J + 2)) / (d.totient : ℝ)) := by ring
      _ ≤ ∑ d ∈ Finset.Icc 1 N,
            ((6 * cost * (N : ℝ) / L_τ) *
              (((d.divisors.card : ℝ) ^ (2 * J + 2)) / (d.totient : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      _ = (6 * cost * (N : ℝ) / L_τ) *
            ∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℝ) ^ (2 * J + 2)) / (d.totient : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (6 * cost * (N : ℝ) / L_τ) *
            (2 * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * J + 2) + 1)) :=
          mul_le_mul_of_nonneg_left
            (ExceptionalModuli.sum_divisors_pow_div_totient_le (2 * J + 2) N hN)
            (by positivity)
      _ = (12 * cost * (N : ℝ) / L_τ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * J + 2) + 1) := by
          ring

/-! ### 2. Single-Box Bilinear Reindexing & Range-1 / Range-2 Dyadic Split -/

theorem single_box_split_range1_dyadic
    (N A B D₀ : ℕ) (α β F : ℕ → ℝ) (M_box : ℝ)
    (hD₀ : 1 ≤ D₀) (hM_nn : 0 ≤ M_box)
    (hα_bd : ∀ n, |α n| ≤ M_box) (hβ_bd : ∀ n, |β n| ≤ M_box)
    (hα_supp : ∀ n, A < n → α n = 0) (hβ_supp : ∀ n, B < n → β n = 0) :
    let S_mod := (Finset.Icc 1 (A * B)).filter
      (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
    let S_B := (Finset.Icc 1 B).filter
      (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
    let J_dyad := (Finset.range (Nat.log 2 A + 1)).filter
      (fun j => 2 ^ j * (D₀ + 1) ≤ A)
    |∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α d₁ * β (d / d₁)) * F d| ≤
      M_box ^ 2 *
        (∑ m ∈ (Finset.Icc 1 (D₀ * B)).filter (fun m => Odd m ∧ Nat.Coprime m N),
          (m.divisors.card : ℝ) * |F m|) +
      ∑ j ∈ J_dyad,
        let D₁ := 2 ^ j * (D₀ + 1)
        let S₁_dyad := (Finset.Icc D₁ (2 * D₁)).filter
          (fun d₁ => Odd d₁ ∧ Squarefree d₁ ∧ Nat.Coprime d₁ N)
        ∑ d₁ ∈ S₁_dyad,
          |α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)| := by
  intro S_mod S_B J_dyad
  let S_A := (Finset.Icc 1 A).filter
    (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N)
  have hreindex :
      (∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α d₁ * β (d / d₁)) * F d) =
      ∑ d₁ ∈ S_A, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂) := by
    have hlhs :
        (∑ d ∈ S_mod, (∑ d₁ ∈ d.divisors, α d₁ * β (d / d₁)) * F d) =
        ∑ p ∈ S_mod.sigma (fun d => d.divisors.filter (fun d₁ => d₁ ≤ A ∧ d / d₁ ≤ B)),
          α p.2 * β (p.1 / p.2) * F p.1 := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d₁ _
      by_cases h1 : d₁ ≤ A
      · by_cases h2 : d / d₁ ≤ B
        · simp [h1, h2]
        · simp [h1, h2, hβ_supp (d / d₁) (not_le.mp h2)]
      · simp [h1, hα_supp d₁ (not_le.mp h1)]
    have hrhs :
        (∑ d₁ ∈ S_A, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)) =
        ∑ q ∈ S_A.sigma (fun d₁ => S_B.filter (Nat.Coprime d₁)),
          α q.1 * β q.2 * F (q.1 * q.2) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₂ _; ring
    rw [hlhs, hrhs]
    refine Finset.sum_bij
      (fun p _ => ⟨p.2, p.1 / p.2⟩)
      ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨d, d₁⟩
      have hp_sig := Finset.mem_sigma.mp hp
      have hp1 := hp_sig.1
      have hp2 := Finset.mem_filter.mp hp_sig.2
      dsimp only at hp1 hp2 ⊢
      have hd_mod := Finset.mem_filter.mp hp1
      have hdI := Finset.mem_Icc.mp hd_mod.1
      obtain ⟨hodd, hsq, hcopN⟩ := hd_mod.2
      have hdvd : d₁ ∣ d := (Nat.mem_divisors.mp hp2.1).1
      have hmul : d₁ * (d / d₁) = d := Nat.mul_div_cancel' hdvd
      have hd_pos : 0 < d := hdI.1
      have hd1_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, zero_mul] at hmul; exact hd_pos.ne' hmul.symm)
      have hd2_pos : 1 ≤ d / d₁ := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hmul; exact hd_pos.ne' hmul.symm)
      have hsq_iff := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)
      have hodd1 : Odd d₁ := Odd.of_dvd_nat hodd hdvd
      have hodd2 : Odd (d / d₁) := Odd.of_dvd_nat hodd (Nat.div_dvd_of_dvd hdvd)
      have hcopN1 : Nat.Coprime d₁ N := (hmul.symm ▸ hcopN).coprime_dvd_left (dvd_mul_right _ _)
      have hcopN2 : Nat.Coprime (d / d₁) N := (hmul.symm ▸ hcopN).coprime_dvd_left (dvd_mul_left _ _)
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, hp2.2.1⟩, hodd1, hsq_iff.2.1, hcopN1⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2_pos, hp2.2.2⟩, hodd2, hsq_iff.2.2, hcopN2⟩,
           hsq_iff.1⟩
    · intro p hp p' hp' heq
      rcases p with ⟨d, d₁⟩
      rcases p' with ⟨d', d₁'⟩
      have h1 : d₁ = d₁' := congrArg Sigma.fst heq
      subst h1
      have h2 : d / d₁ = d' / d₁ := by simpa using congrArg Sigma.snd heq
      have hdvd : d₁ ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1
      have hdvd' : d₁ ∣ d' := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp').2).1).1
      have hdd : d = d' := by
        rw [← Nat.mul_div_cancel' hdvd, ← Nat.mul_div_cancel' hdvd', h2]
      subst hdd; rfl
    · intro q hq
      rcases q with ⟨d₁, d₂⟩
      have hq_sig := Finset.mem_sigma.mp hq
      have hq1 := Finset.mem_filter.mp hq_sig.1
      have hq2f := Finset.mem_filter.mp hq_sig.2
      dsimp only at hq1 hq2f ⊢
      have hq2 := Finset.mem_filter.mp hq2f.1
      have hd1I := Finset.mem_Icc.mp hq1.1
      have hd2I := Finset.mem_Icc.mp hq2.1
      refine ⟨⟨d₁ * d₂, d₁⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1I.1 hd2I.1,
              Nat.mul_le_mul hd1I.2 hd2I.2⟩, ?_, ?_, ?_⟩
          · exact hq1.2.1.mul hq2.2.1
          · exact Nat.squarefree_mul_iff.mpr ⟨hq2f.2, hq1.2.2.1, hq2.2.2.1⟩
          · exact hq1.2.2.2.mul_left hq2.2.2.2
        · refine Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d₁ d₂, (Nat.mul_pos hd1I.1 hd2I.1).ne'⟩,
             hd1I.2, ?_⟩
          rw [Nat.mul_div_right d₂ hd1I.1]
          exact hd2I.2
      · simp [Nat.mul_div_right d₂ hd1I.1]
    · intro p hp
      rcases p with ⟨d, d₁⟩
      have hdvd : d₁ ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).1).1
      dsimp only at hdvd ⊢
      simp [Nat.mul_div_cancel' hdvd]
  rw [hreindex]
  let S_A1 := S_A.filter (fun d₁ => d₁ ≤ D₀)
  let S_A2 := S_A.filter (fun d₁ => ¬ d₁ ≤ D₀)
  have hsplit :
      (∑ d₁ ∈ S_A, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)) =
      (∑ d₁ ∈ S_A1, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)) +
      (∑ d₁ ∈ S_A2, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · let M_set := (Finset.Icc 1 (D₀ * B)).filter (fun m => Odd m ∧ Nat.Coprime m N)
    let P1 := S_A1.sigma (fun d₁ => S_B.filter (Nat.Coprime d₁))
    have h1 : |∑ d₁ ∈ S_A1, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)| ≤
        M_box ^ 2 * ∑ p ∈ P1, |F (p.1 * p.2)| := by
      calc |∑ d₁ ∈ S_A1, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)|
          = |∑ p ∈ P1, α p.1 * β p.2 * F (p.1 * p.2)| := by
            congr 1
            rw [Finset.sum_sigma]
            apply Finset.sum_congr rfl; intro d₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d₂ _; ring
        _ ≤ ∑ p ∈ P1, |α p.1 * β p.2 * F (p.1 * p.2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P1, M_box ^ 2 * |F (p.1 * p.2)| := by
            apply Finset.sum_le_sum; intro p _
            rw [abs_mul, abs_mul]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            calc |α p.1| * |β p.2| ≤ M_box * M_box :=
                  mul_le_mul (hα_bd p.1) (hβ_bd p.2) (abs_nonneg _) hM_nn
              _ = M_box ^ 2 := by ring
        _ = M_box ^ 2 * ∑ p ∈ P1, |F (p.1 * p.2)| := by rw [← Finset.mul_sum]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M_box))
    have hmaps_M : ∀ p ∈ P1, p.1 * p.2 ∈ M_set := by
      intro p hp
      rcases p with ⟨d₁, d₂⟩
      have hps := Finset.mem_sigma.mp hp
      have hp1f := Finset.mem_filter.mp hps.1
      have hp1 := Finset.mem_filter.mp hp1f.1
      have hp2 := Finset.mem_filter.mp (Finset.mem_filter.mp hps.2).1
      dsimp only at hp1f hp1 hp2 ⊢
      have hd1I := Finset.mem_Icc.mp hp1.1
      have hd2I := Finset.mem_Icc.mp hp2.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1I.1 hd2I.1, Nat.mul_le_mul hp1f.2 hd2I.2⟩,
         hp1.2.1.mul hp2.2.1, hp1.2.2.2.mul_left hp2.2.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
    apply Finset.sum_le_sum; intro m hm
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hcongr_fib : ∀ p ∈ P1.filter (fun p => p.1 * p.2 = m), |F (p.1 * p.2)| = |F m| := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr_fib, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hcard_fib : (P1.filter (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card := by
      refine Finset.card_le_card_of_injOn (t := m.divisors) Sigma.fst ?_ ?_
      · intro p hp
        rcases p with ⟨d₁, d₂⟩
        have hpm := (Finset.mem_filter.mp hp).2
        dsimp only at hpm ⊢
        exact Nat.mem_divisors.mpr ⟨⟨d₂, hpm.symm⟩, by omega⟩
      · intro p₁ hp₁ p₂ hp₂ hf_eq
        rcases p₁ with ⟨d₁, d₂⟩
        rcases p₂ with ⟨d₁', d₂'⟩
        dsimp at hf_eq
        subst hf_eq
        have hm1 : d₁ * d₂ = m := (Finset.mem_filter.mp hp₁).2
        have hm2 : d₁ * d₂' = m := (Finset.mem_filter.mp hp₂).2
        have hd1_pos : 0 < d₁ := by
          have hps := Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1
          have hp1f := Finset.mem_filter.mp hps.1
          have hp1 := Finset.mem_filter.mp hp1f.1
          exact (Finset.mem_Icc.mp hp1.1).1
        have hd2_eq : d₂ = d₂' := Nat.eq_of_mul_eq_mul_left hd1_pos (hm1.trans hm2.symm)
        subst hd2_eq; rfl
    exact_mod_cast hcard_fib
  · let blk (j : ℕ) : Finset ℕ :=
      (Finset.Icc (2 ^ j * (D₀ + 1)) (2 * (2 ^ j * (D₀ + 1)))).filter
        (fun d₁ => Odd d₁ ∧ Squarefree d₁ ∧ Nat.Coprime d₁ N)
    have hcov2 : S_A2 ⊆ J_dyad.biUnion blk := by
      intro d₁ hd₁
      have hd1f := Finset.mem_filter.mp hd₁
      have hd1A := Finset.mem_filter.mp hd1f.1
      have hd1I := Finset.mem_Icc.mp hd1A.1
      have hge : D₀ + 1 ≤ d₁ := by omega
      let j := Nat.log 2 (d₁ / (D₀ + 1))
      have hq_pos : 1 ≤ d₁ / (D₀ + 1) := Nat.div_pos hge (by omega)
      have hj_le : j ≤ Nat.log 2 A :=
        Nat.log_mono_right ((Nat.div_le_self d₁ (D₀ + 1)).trans hd1I.2)
      have h2j_le : 2 ^ j ≤ d₁ / (D₀ + 1) := Nat.pow_log_le_self 2 (by omega)
      have h2j_gt : d₁ / (D₀ + 1) < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hlo : 2 ^ j * (D₀ + 1) ≤ d₁ :=
        (Nat.mul_le_mul_right (D₀ + 1) h2j_le).trans (Nat.div_mul_le_self d₁ (D₀ + 1))
      have hhi : d₁ ≤ 2 * (2 ^ j * (D₀ + 1)) := by
        have h1 : d₁ / (D₀ + 1) + 1 ≤ 2 ^ (j + 1) := by omega
        have h2 : d₁ < (d₁ / (D₀ + 1) + 1) * (D₀ + 1) := by
          have hdiv := Nat.div_add_mod d₁ (D₀ + 1)
          have hmod := Nat.mod_lt d₁ (by omega : 0 < D₀ + 1)
          nlinarith
        have h3 : (d₁ / (D₀ + 1) + 1) * (D₀ + 1) ≤ 2 ^ (j + 1) * (D₀ + 1) :=
          Nat.mul_le_mul_right (D₀ + 1) h1
        have h4 : 2 ^ (j + 1) * (D₀ + 1) = 2 * (2 ^ j * (D₀ + 1)) := by ring
        omega
      refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo.trans hd1I.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hd1A.2⟩
    calc |∑ d₁ ∈ S_A2, α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)|
        ≤ ∑ d₁ ∈ S_A2, |α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ J_dyad.biUnion blk,
            |α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov2 (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ j ∈ J_dyad, ∑ d₁ ∈ blk j,
            |α d₁ * ∑ d₂ ∈ S_B.filter (Nat.Coprime d₁), β d₂ * F (d₁ * d₂)| :=
          sum_biUnion_le_sum_of_nonneg J_dyad blk _ (fun _ => abs_nonneg _)

/-! ### 3. Universal `apVar` Bound & Log-Truncated `two_factor_MT_bound_log` -/

lemma apVar_le_general {R₁ R₂ m : ℕ} (hm : 1 ≤ m) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    apVar Ip m ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) + ((R₂ - R₁ : ℕ) : ℝ) := by
  intro Ip
  unfold apVar
  set U := (Finset.range m).filter (fun a => Nat.Coprime a m)
  have hcard_cls : ∀ a ∈ U, (Ip.filter (fun r => r % m = a)).card ≤ (R₂ - R₁) / m + 1 := by
    intro a _
    set Sa := Ip.filter (fun r => r % m = a)
    by_cases hne : Sa.Nonempty
    · let r₀ := Sa.min' hne
      have hr₀_mem : r₀ ∈ Sa := Finset.min'_mem Sa hne
      have hr₀_I : R₁ < r₀ ∧ r₀ ≤ R₂ :=
        Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₀_mem).1).1
      have hr₀_mod : r₀ % m = a := (Finset.mem_filter.mp hr₀_mem).2
      refine (Finset.card_le_card_of_injOn (t := Finset.range ((R₂ - R₁) / m + 1))
        (fun r => (r - r₀) / m) ?_ ?_).trans (by simp)
      · intro r hr
        have hr_I : R₁ < r ∧ r ≤ R₂ :=
          Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hr_ge : r₀ ≤ r := Finset.min'_le Sa r hr
        have hsub : r - r₀ ≤ R₂ - R₁ := by omega
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro r₁ hr₁ r₂ hr₂ hdiv
        dsimp at hdiv
        have hge₁ : r₀ ≤ r₁ := Finset.min'_le Sa r₁ hr₁
        have hge₂ : r₀ ≤ r₂ := Finset.min'_le Sa r₂ hr₂
        have hm₁ : r₁ % m = r₀ % m := (Finset.mem_filter.mp hr₁).2.trans hr₀_mod.symm
        have hm₂ : r₂ % m = r₀ % m := (Finset.mem_filter.mp hr₂).2.trans hr₀_mod.symm
        have hdvd₁ : m ∣ (r₁ - r₀) := (Nat.modEq_iff_dvd' hge₁).mp hm₁.symm
        have hdvd₂ : m ∣ (r₂ - r₀) := (Nat.modEq_iff_dvd' hge₂).mp hm₂.symm
        have heq_sub : r₁ - r₀ = r₂ - r₀ := by
          rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hdiv]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hphi_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hphi_le_m : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
  have hcls_R : ∀ a ∈ U,
      (((Ip.filter (fun r => r % m = a)).card : ℝ)) ≤ ((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) + 1 := by
    intro a ha
    have h1 : (((Ip.filter (fun r => r % m = a)).card : ℝ)) ≤
        ((((R₂ - R₁) / m + 1 : ℕ) : ℝ)) := by exact_mod_cast hcard_cls a ha
    have h2 : ((((R₂ - R₁) / m : ℕ) : ℝ)) ≤ ((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self (R₂ - R₁) m
    push_cast at h1
    linarith
  have hsq_le : ∀ a ∈ U,
      (((Ip.filter (fun r => r % m = a)).card : ℝ) -
        (Ip.card : ℝ) / (m.totient : ℝ)) ^ 2 ≤
      (((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) + 1) * (((Ip.filter (fun r => r % m = a)).card : ℝ)) +
      ((Ip.card : ℝ) / (m.totient : ℝ)) ^ 2 := by
    intro a ha
    set c := ((Ip.filter (fun r => r % m = a)).card : ℝ)
    set μ := (Ip.card : ℝ) / (m.totient : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hμ0 : 0 ≤ μ := by positivity
    have h1 : (c - μ) ^ 2 ≤ c ^ 2 + μ ^ 2 := by nlinarith
    have h2 : c ^ 2 ≤ (((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) + 1) * c := by
      have hca := hcls_R a ha
      nlinarith
    linarith
  have hsum_c : (∑ a ∈ U, ((Ip.filter (fun r => r % m = a)).card : ℝ)) ≤
      ((R₂ - R₁ : ℕ) : ℝ) := by
    have h1 : (∑ a ∈ U, (Ip.filter (fun r => r % m = a)).card) ≤ Ip.card := by
      calc (∑ a ∈ U, (Ip.filter (fun r => r % m = a)).card)
          ≤ ∑ a ∈ Finset.range m, (Ip.filter (fun r => r % m = a)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = Ip.card := by
            have hmaps : ∀ r ∈ Ip, r % m ∈ Finset.range m :=
              fun r _ => Finset.mem_range.mpr (Nat.mod_lt r hm)
            exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
    have h2 : Ip.card ≤ R₂ - R₁ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
    exact_mod_cast h1.trans h2
  have hIp_le : (Ip.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
    have h2 : Ip.card ≤ R₂ - R₁ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
    exact_mod_cast h2
  have hU_card : (U.card : ℝ) = (m.totient : ℝ) := by
    have h1 : m.totient = U.card := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext a; simp [U, Nat.coprime_comm]
    exact_mod_cast h1.symm
  have hmean : (∑ _a ∈ U, ((Ip.card : ℝ) / (m.totient : ℝ)) ^ 2) ≤
      ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hU_card]
    have h1 : (m.totient : ℝ) * ((Ip.card : ℝ) / (m.totient : ℝ)) ^ 2 =
        (Ip.card : ℝ) ^ 2 / (m.totient : ℝ) := by
      field_simp [hphi_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hIp_le 2) hphi_pos.le
  have hdiv_m_phi : ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m : ℝ) ≤
      ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hphi_pos hphi_le_m
  have h2eq : 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) =
      2 * (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ)) := by ring
  calc ∑ a ∈ U, (((Ip.filter (fun r => r % m = a)).card : ℝ) -
          (Ip.card : ℝ) / (m.totient : ℝ)) ^ 2
      ≤ ∑ a ∈ U, ((((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) + 1) *
            (((Ip.filter (fun r => r % m = a)).card : ℝ)) +
          ((Ip.card : ℝ) / (m.totient : ℝ)) ^ 2) := Finset.sum_le_sum hsq_le
    _ = (((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) + 1) *
          (∑ a ∈ U, ((Ip.filter (fun r => r % m = a)).card : ℝ)) +
        ∑ _a ∈ U, ((Ip.card : ℝ) / (m.totient : ℝ)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (((R₂ - R₁ : ℕ) : ℝ) / (m : ℝ) + 1) * ((R₂ - R₁ : ℕ) : ℝ) +
        ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_c (by positivity)) hmean
    _ = ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m : ℝ) + ((R₂ - R₁ : ℕ) : ℝ) +
        ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) := by ring
    _ ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) + ((R₂ - R₁ : ℕ) : ℝ) := by linarith

lemma sum_inv_mul_apVar_Icc_le
    (R₁ R₂ D₀_lo M_hi F₀ : ℕ) (Msw : ℝ)
    (hD₀ : 2 ≤ D₀_lo) (hMhi : 1 ≤ M_hi) (hR : R₁ < R₂) (hLR_half : 2 * (R₂ - R₁) ≤ R₁)
    (hF₀ : 2 ≤ F₀) (hFD : F₀ ≤ 2 * D₀_lo) (hMsw0 : 0 ≤ Msw)
    (hsw : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, χ (r : ZMod f)‖ ≤ Msw) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    (∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m) ≤
      ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((2 * M_hi : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((2 * M_hi : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
      6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by
  intro Ip
  have hap_nn : ∀ m, 0 ≤ apVar Ip m := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let S_lo := (Finset.Icc D₀_lo M_hi).filter (fun m => 2 * m < R₁)
  let S_hi := (Finset.Icc D₀_lo M_hi).filter (fun m => ¬ 2 * m < R₁)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc D₀_lo M_hi) (fun m => 2 * m < R₁)]
  refine add_le_add ?_ ?_
  · let J_idx := (Finset.range (Nat.log 2 M_hi + 1)).filter
      (fun j => 2 ^ j * D₀_lo ≤ M_hi ∧ 2 * (2 ^ j * D₀_lo) < R₁)
    have hcov_lo : S_lo ⊆ J_idx.biUnion (fun j => Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo))) := by
      intro m hm
      have hm1 := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hm1.1
      let j := Nat.log 2 (m / D₀_lo)
      have hq_pos : 1 ≤ m / D₀_lo := Nat.div_pos hmI.1 (by omega)
      have hj_le : j ≤ Nat.log 2 M_hi :=
        Nat.log_mono_right ((Nat.div_le_self m D₀_lo).trans hmI.2)
      have h2j_le : 2 ^ j ≤ m / D₀_lo := Nat.pow_log_le_self 2 (by omega)
      have h2j_gt : m / D₀_lo < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hlo_m : 2 ^ j * D₀_lo ≤ m :=
        (Nat.mul_le_mul_right D₀_lo h2j_le).trans (Nat.div_mul_le_self m D₀_lo)
      have hhi_m : m ≤ 2 * (2 ^ j * D₀_lo) := by
        have h1 : m / D₀_lo + 1 ≤ 2 ^ (j + 1) := by omega
        have h2 : m < (m / D₀_lo + 1) * D₀_lo := by
          have hdiv := Nat.div_add_mod m D₀_lo
          have hmod := Nat.mod_lt m (by omega : 0 < D₀_lo)
          nlinarith
        have h3 : (m / D₀_lo + 1) * D₀_lo ≤ 2 ^ (j + 1) * D₀_lo := Nat.mul_le_mul_right D₀_lo h1
        have h4 : 2 ^ (j + 1) * D₀_lo = 2 * (2 ^ j * D₀_lo) := by ring
        omega
      refine Finset.mem_biUnion.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo_m.trans hmI.2, by omega⟩,
        Finset.mem_Icc.mpr ⟨hlo_m, hhi_m⟩⟩
    have hper_j : ∀ j ∈ J_idx,
        (∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)),
          (1 / (m : ℝ)) * apVar Ip m) ≤
        (2 * Real.log ((2 * M_hi : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((2 * M_hi : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ))) := by
      intro j hj
      set D_blk := 2 ^ j * D₀_lo
      have hj_p := (Finset.mem_filter.mp hj).2
      have hD_ge : D₀_lo ≤ D_blk := Nat.le_mul_of_pos_left D₀_lo Nat.one_le_two_pow
      have hFD_blk : F₀ ≤ 2 * D_blk := by omega
      have hbdh := SwitchSqrt.barban_davenport_halberstam_prime
        D_blk F₀ R₁ R₂ Msw hF₀ hFD_blk (by omega) hR hj_p.2 hMsw0 hsw
      have h2D_le : 2 * D_blk ≤ 2 * M_hi := Nat.mul_le_mul_left 2 hj_p.1
      have hlog_mono : Real.log ((2 * D_blk : ℕ) : ℝ) ≤ Real.log ((2 * M_hi : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2D_le)
      have hlog2_mono : ((Nat.log 2 (2 * D_blk) + 1 : ℕ) : ℝ) ≤
          ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h2D_le) 1
      have hD_pos : (0 : ℝ) < (D₀_lo : ℝ) := by exact_mod_cast (show 0 < D₀_lo by omega)
      have hF_pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast (show 0 < F₀ by omega)
      have hD_le_R : (D₀_lo : ℝ) ≤ (D_blk : ℝ) := by exact_mod_cast hD_ge
      have hdiv1 : ((F₀ : ℝ) / (D_blk : ℝ)) * Msw ^ 2 ≤ ((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hD_pos hD_le_R) (sq_nonneg _)
      have hdiv2 : 4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D_blk : ℝ) * (F₀ : ℝ)) ≤
          4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hD_pos hF_pos)
          (mul_le_mul_of_nonneg_right hD_le_R hF_pos.le)
      have hlog_nn1 : 0 ≤ Real.log ((2 * D_blk : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * D_blk by omega))
      refine hbdh.trans ?_
      apply mul_le_mul
      · apply mul_le_mul
        · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        · linarith
        · positivity
        · positivity
      · refine add_le_add hdiv1 ?_
        exact mul_le_mul hlog2_mono (by linarith) (by positivity) (by positivity)
      · positivity
      · positivity
    let blk (j : ℕ) : Finset ℕ := Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo))
    calc (∑ m ∈ S_lo, (1 / (m : ℝ)) * apVar Ip m)
        ≤ ∑ m ∈ J_idx.biUnion blk, (1 / (m : ℝ)) * apVar Ip m :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_lo
            (fun m _ _ => mul_nonneg (by positivity) (hap_nn m))
      _ ≤ ∑ j ∈ J_idx, ∑ m ∈ blk j, (1 / (m : ℝ)) * apVar Ip m :=
          sum_biUnion_le_sum_of_nonneg J_idx blk _
            (fun m => mul_nonneg (by positivity) (hap_nn m))
      _ ≤ ∑ _j ∈ J_idx,
            ((2 * Real.log ((2 * M_hi : ℕ) : ℝ) + 1) ^ 2 *
              (Real.log ((2 * M_hi : ℕ) : ℝ) + 1) *
              (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
                ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) *
                  (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                    8 * ((R₂ - R₁ : ℕ) : ℝ)))) :=
          Finset.sum_le_sum hper_j
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : 0 ≤ Real.log ((2 * M_hi : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M_hi by omega))
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  · have hper_hi : ∀ m ∈ S_hi,
        (1 / (m : ℝ)) * apVar Ip m ≤
        (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) := by
      intro m hm
      have hm1 := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hm1.1
      have hm_pos : 1 ≤ m := by omega
      have hLR_m : R₂ - R₁ ≤ m := by omega
      have hap := apVar_le_of_interval_le hm_pos hLR_m
      have hlog_m : Real.log (m : ℝ) ≤ Real.log (M_hi : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hmI.2)
      calc (1 / (m : ℝ)) * apVar Ip m
          ≤ (1 / (m : ℝ)) * (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hap (by positivity)
        _ ≤ (1 / (m : ℝ)) * (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
        _ = _ := by ring
    have hsub_hi : S_hi ⊆ Finset.Icc 1 M_hi :=
      (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left (by omega))
    have hlogM_nn : 0 ≤ Real.log (M_hi : ℝ) := Real.log_nonneg (by exact_mod_cast hMhi)
    calc (∑ m ∈ S_hi, (1 / (m : ℝ)) * apVar Ip m)
        ≤ ∑ m ∈ S_hi,
            (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum hper_hi
      _ ≤ ∑ m ∈ Finset.Icc 1 M_hi,
            (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun _ _ _ => by positivity)
      _ = (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) *
            ∑ m ∈ Finset.Icc 1 M_hi, (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) *
            (1 + Real.log (M_hi : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (ExceptionalModuli.sum_inv_nat_le_one_add_log M_hi hMhi) (by positivity)
      _ = 6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by ring

theorem two_factor_MT_bound_log
    (R₁ R₂ Q₁ Q₂ D₁ B F₀ : ℕ) (S₂ D₁_supp : Finset ℕ)
    (β : ℕ → ℝ) (M_β L_τ' Msw : ℝ)
    (hD₁ : 4 ≤ D₁) (hB : 1 ≤ B) (hR : R₁ < R₂) (hLR_half : 2 * (R₂ - R₁) ≤ R₁)
    (_hQ : Q₁ < Q₂) (hF₀ : 2 ≤ F₀) (hFD : 2 * F₀ ≤ D₁) (hMsw0 : 0 ≤ Msw)
    (hMβ : 0 ≤ M_β) (hβ_bd : ∀ d₂ ∈ S₂, |β d₂| ≤ M_β)
    (hS₂_sub : S₂ ⊆ Finset.Icc 1 B)
    (hD₁_sub : D₁_supp ⊆ Finset.Icc 1 (3 * D₁))
    (hLτ' : 1 ≤ L_τ')
    (hsw : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, χ (r : ZMod f)‖ ≤ Msw) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    let L_Q := Q₂ - Q₁
    let c₀ : ℝ := (SwitchSqrt.bumpHat 0).re
    (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
      ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        β d₂ * β d₃ *
          (((L_Q : ℝ) /
            ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
            c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
      4 * M_β ^ 2 * L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw ^ 2 +
              ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
          6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) +
      2 * M_β ^ 2 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
            (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
          (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4) := by
  intro Ip L_Q c₀
  obtain ⟨c₀_val, hc0_lo, hc0_hi, hc0_eq⟩ := SwitchSqrt.bumpHat_zero_real
  have hc0_re : c₀ = c₀_val := by dsimp [c₀]; rw [hc0_eq]; simp
  have hc0_pos : 0 ≤ c₀ := by linarith
  have hc0_le2 : c₀ ≤ 2 := by linarith
  have hap_nn : ∀ m, 0 ≤ apVar Ip m := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set D₀_lo := D₁ / 2
  have hD0_lo_pos : 2 ≤ D₀_lo := by dsimp [D₀_lo]; omega
  set M_hi := 3 * D₁ * B
  have hMhi_pos : 1 ≤ M_hi := by dsimp [M_hi]; nlinarith
  have hD_active : ∀ d₁ ∈ D₁_supp, d₁ < D₀_lo →
      SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = 0 := by
    intro d₁ _ hlt
    apply SwitchSqrt.bumpFun_eq_zero_of_le
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
    rw [div_le_iff₀ hD1_pos]
    have h2d : 2 * d₁ ≤ D₁ := by dsimp [D₀_lo] at hlt; omega
    have h2dR : (2 : ℝ) * (d₁ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast h2d
    linarith
  have hper_d1 : ∀ d₁ ∈ Finset.Icc D₀_lo (3 * D₁),
      SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ *
            (((L_Q : ℝ) /
              ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
              c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤
      2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
    intro d₁ _hd₁
    have hbump_le1 := SwitchSqrt.bumpFun_le_one ((d₁ : ℝ) / (D₁ : ℝ))
    have hbump_nn := SwitchSqrt.bumpFun_nonneg ((d₁ : ℝ) / (D₁ : ℝ))
    have hinner_d23 :
        (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ *
            (((L_Q : ℝ) /
              ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
              c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
        2 * M_β ^ 2 * (L_Q : ℝ) *
          ∑ d₂ ∈ Finset.Icc 1 B, ∑ d₃ ∈ Finset.Icc 1 B,
            (1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
              (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
              (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
              apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
      calc (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * β d₃ *
                (((L_Q : ℝ) /
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)))
          ≤ ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              (2 * M_β ^ 2 * (L_Q : ℝ)) *
                ((1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                  (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                  (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                  apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by
            apply Finset.sum_le_sum; intro d₂ hd₂
            apply Finset.sum_le_sum; intro d₃ hd₃
            have hd2_S : d₂ ∈ S₂ := (Finset.mem_filter.mp hd₂).1
            have hd3_S : d₃ ∈ S₂ := (Finset.mem_filter.mp hd₃).1
            have hβ2 : β d₂ * β d₃ ≤ M_β ^ 2 := by
              calc β d₂ * β d₃ ≤ |β d₂ * β d₃| := le_abs_self _
                _ = |β d₂| * |β d₃| := abs_mul _ _
                _ ≤ M_β * M_β := mul_le_mul (hβ_bd d₂ hd2_S) (hβ_bd d₃ hd3_S) (abs_nonneg _) hMβ
                _ = M_β ^ 2 := by ring
            have hden_eq :
                ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ) =
                ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                  ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                  ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ) := by push_cast; ring
            rw [hden_eq]
            have hfac_nn : 0 ≤ ((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                  ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
              have := hap_nn (d₁ * Nat.gcd d₂ d₃); positivity
            calc β d₂ * β d₃ *
                  (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
                ≤ M_β ^ 2 *
                  (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) :=
                  mul_le_mul_of_nonneg_right hβ2 hfac_nn
              _ = M_β ^ 2 *
                  (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                    (c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) := by ring
              _ ≤ M_β ^ 2 *
                  (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                    (2 * apVar Ip (d₁ * Nat.gcd d₂ d₃))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hc0_le2 (hap_nn _))
                      (by positivity))
                    (sq_nonneg M_β)
              _ = (2 * M_β ^ 2 * (L_Q : ℝ)) *
                  ((1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by ring
        _ ≤ (2 * M_β ^ 2 * (L_Q : ℝ)) *
              ∑ d₂ ∈ Finset.Icc 1 B, ∑ d₃ ∈ Finset.Icc 1 B,
                (1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                  (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                  (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                  apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
            simp_rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub2 : S₂.filter (Nat.Coprime d₁) ⊆ Finset.Icc 1 B :=
              (Finset.filter_subset _ _).trans hS₂_sub
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun a _ _ =>
              Finset.sum_nonneg fun b _ => by have := hap_nn (d₁ * Nat.gcd a b); positivity)).trans ?_
            apply Finset.sum_le_sum; intro d₂ _
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun d₃ _ _ => by
              have := hap_nn (d₁ * Nat.gcd d₂ d₃); positivity)
    have hgcd_map :
        (∑ d₂ ∈ Finset.Icc 1 B, ∑ d₃ ∈ Finset.Icc 1 B,
          (1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
            (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
            (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
            apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤
        (1 + Real.log (B : ℝ)) ^ 2 *
          ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
      rw [← Finset.sum_product']
      let T3 := Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)
      let e_fn (p : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
        (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
      let w_fn (t : ℕ × (ℕ × ℕ)) : ℝ :=
        (1 / ((d₁ * t.1 : ℕ) : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ)) *
          apVar Ip (d₁ * t.1)
      have hmaps : ∀ p ∈ Finset.Icc 1 B ×ˢ Finset.Icc 1 B, e_fn p ∈ T3 := by
        intro p hp
        have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
        have hg1 : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1.1
        have hgB : Nat.gcd p.1 p.2 ≤ B := (Nat.le_of_dvd hp1.1 (Nat.gcd_dvd_left _ _)).trans hp1.2
        have hu1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd hp1.1 (Nat.gcd_dvd_left _ _)) hg1
        have hv1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd hp2.1 (Nat.gcd_dvd_right _ _)) hg1
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgB⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, (Nat.div_le_self _ _).trans hp1.2⟩,
            Finset.mem_Icc.mpr ⟨hv1, (Nat.div_le_self _ _).trans hp2.2⟩⟩⟩
      have hinj : Set.InjOn e_fn ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p₁ _ p₂ _ heq
        have hg_eq : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg Prod.fst heq
        have hu_eq : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 :=
          congrArg (Prod.fst ∘ Prod.snd) heq
        have hv_eq : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 :=
          congrArg (Prod.snd ∘ Prod.snd) heq
        ext
        · calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
            _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := congrArg₂ (· * ·) hg_eq hu_eq
            _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        · calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
            _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := congrArg₂ (· * ·) hg_eq hv_eq
            _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
      have himg_le :
          (∑ p ∈ Finset.Icc 1 B ×ˢ Finset.Icc 1 B, w_fn (e_fn p)) ≤ ∑ t ∈ T3, w_fn t := by
        rw [← Finset.sum_image hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps)
          (fun t _ _ => by dsimp [w_fn]; have := hap_nn (d₁ * t.1); positivity)
      have hT3_eq : ∑ t ∈ T3, w_fn t =
          (∑ u ∈ Finset.Icc 1 B, (1 : ℝ) / (u : ℝ)) ^ 2 *
            ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
        dsimp [T3, w_fn]
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product]
        have h1 : ∀ g ∈ Finset.Icc 1 B,
            (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
              (1 / ((d₁ * g : ℕ) : ℝ)) * (1 / (u : ℝ)) * (1 / (v : ℝ)) * apVar Ip (d₁ * g)) =
            ((∑ u ∈ Finset.Icc 1 B, (1 : ℝ) / (u : ℝ)) ^ 2) *
              ((1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) := by
          intro g _
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      have hharm := ExceptionalModuli.sum_inv_nat_le_one_add_log B hB
      have hharm_sq : (∑ u ∈ Finset.Icc 1 B, (1 : ℝ) / (u : ℝ)) ^ 2 ≤
          (1 + Real.log (B : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm 2
      refine himg_le.trans (hT3_eq.le.trans ?_)
      exact mul_le_mul_of_nonneg_right hharm_sq
        (Finset.sum_nonneg fun g _ => by have := hap_nn (d₁ * g); positivity)
    have h2 := hinner_d23.trans (mul_le_mul_of_nonneg_left hgcd_map (by positivity))
    have hnn_rhs : 0 ≤ 2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
      have : 0 ≤ ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) :=
        Finset.sum_nonneg fun g _ => by have := hap_nn (d₁ * g); positivity
      positivity
    by_cases hneg : ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        β d₂ * β d₃ *
          (((L_Q : ℝ) /
            ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
            c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos hbump_nn hneg).trans hnn_rhs
    · push Not at hneg
      calc SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * β d₃ *
                (((L_Q : ℝ) /
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
          ≤ 1 * ((2 * M_β ^ 2 * (L_Q : ℝ)) *
              ((1 + Real.log (B : ℝ)) ^ 2 *
                ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g))) :=
            mul_le_mul hbump_le1 h2 hneg.le zero_le_one
        _ = _ := by ring
  have hregroup_tau :
      (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ *
            (((L_Q : ℝ) /
              ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
              c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
      2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        ∑ m ∈ Finset.Icc D₀_lo M_hi, (m.divisors.card : ℝ) * ((1 / (m : ℝ)) * apVar Ip m) := by
    have hfilter_eq :
        (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
          ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            β d₂ * β d₃ *
              (((L_Q : ℝ) /
                ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) =
        ∑ d₁ ∈ D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁),
          SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * β d₃ *
                (((L_Q : ℝ) /
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d₁ hd₁
      by_cases hge : D₀_lo ≤ d₁
      · simp [hge]
      · simp [hge, hD_active d₁ hd₁ (not_le.mp hge)]
    rw [hfilter_eq]
    have hsub_D : D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁) ⊆ Finset.Icc D₀_lo (3 * D₁) := by
      intro d₁ hd₁
      have h1 := Finset.mem_filter.mp hd₁
      exact Finset.mem_Icc.mpr ⟨h1.2, (Finset.mem_Icc.mp (hD₁_sub h1.1)).2⟩
    have hsum_D :
        (∑ d₁ ∈ D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁),
          SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * β d₃ *
                (((L_Q : ℝ) /
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
        2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc D₀_lo (3 * D₁), ∑ g ∈ Finset.Icc 1 B,
            (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
      calc _ ≤ ∑ d₁ ∈ D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁),
              (2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
                ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) :=
            Finset.sum_le_sum (fun d₁ hd₁ => hper_d1 d₁ (hsub_D hd₁))
        _ ≤ ∑ d₁ ∈ Finset.Icc D₀_lo (3 * D₁),
              (2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
                ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_D (fun d₁ _ _ =>
              mul_nonneg (by positivity)
                (Finset.sum_nonneg fun g _ => by have := hap_nn (d₁ * g); positivity))
        _ = _ := by rw [← Finset.mul_sum]
    refine hsum_D.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Finset.sum_product']
    have hmaps_m : ∀ p ∈ Finset.Icc D₀_lo (3 * D₁) ×ˢ Finset.Icc 1 B,
        p.1 * p.2 ∈ Finset.Icc D₀_lo M_hi := by
      intro p hp
      have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
      have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by dsimp [M_hi]; nlinarith⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_m]
    apply Finset.sum_le_sum; intro m hm
    have hcongr_fib : ∀ p ∈ (Finset.Icc D₀_lo (3 * D₁) ×ˢ Finset.Icc 1 B).filter
          (fun p => p.1 * p.2 = m),
        (1 / ((p.1 * p.2 : ℕ) : ℝ)) * apVar Ip (p.1 * p.2) =
        (1 / (m : ℝ)) * apVar Ip m := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr_fib, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (hap_nn m))
    have hcard_div : ((Finset.Icc D₀_lo (3 * D₁) ×ˢ Finset.Icc 1 B).filter
          (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card := by
      refine Finset.card_le_card_of_injOn (t := m.divisors) Prod.fst ?_ ?_
      · intro p hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩,
          by have := (Finset.mem_Icc.mp hm).1; omega⟩
      · intro p₁ hp₁ p₂ hp₂ hf_eq
        have hm1 := (Finset.mem_filter.mp hp₁).2
        have hm2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := by
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1; omega
        ext
        · exact hf_eq
        · apply Nat.eq_of_mul_eq_mul_left hp1_pos
          rw [hm1, hf_eq, hm2]
    exact_mod_cast hcard_div
  have hsplit_tau :
      (∑ m ∈ Finset.Icc D₀_lo M_hi, (m.divisors.card : ℝ) * ((1 / (m : ℝ)) * apVar Ip m)) ≤
      L_τ' * (∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m) +
      ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ')) *
          (1 + Real.log (M_hi : ℝ)) ^ 5 +
        (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log (M_hi : ℝ)) ^ 4) := by
    let M_good := (Finset.Icc D₀_lo M_hi).filter (fun m => (m.divisors.card : ℝ) ≤ L_τ')
    let M_bad := (Finset.Icc D₀_lo M_hi).filter (fun m => ¬ (m.divisors.card : ℝ) ≤ L_τ')
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc D₀_lo M_hi)
      (fun m => (m.divisors.card : ℝ) ≤ L_τ')]
    refine add_le_add ?_ ?_
    · calc (∑ m ∈ M_good, (m.divisors.card : ℝ) * ((1 / (m : ℝ)) * apVar Ip m))
          ≤ ∑ m ∈ M_good, L_τ' * ((1 / (m : ℝ)) * apVar Ip m) := by
            apply Finset.sum_le_sum; intro m hm
            exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hm).2
              (mul_nonneg (by positivity) (hap_nn m))
        _ ≤ ∑ m ∈ Finset.Icc D₀_lo M_hi, L_τ' * ((1 / (m : ℝ)) * apVar Ip m) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun m _ _ => by have := hap_nn m; positivity)
        _ = L_τ' * ∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m := by
            rw [← Finset.mul_sum]
    · have hbad_per : ∀ m ∈ M_bad,
          (m.divisors.card : ℝ) * ((1 / (m : ℝ)) * apVar Ip m) ≤
          (2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ')) *
            (((m.divisors.card : ℝ) ^ 2) / (m.totient : ℝ)) +
          (((R₂ - R₁ : ℕ) : ℝ) / L_τ') *
            (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hmf.1
        have hm1 : 1 ≤ m := by omega
        have hgt : L_τ' < (m.divisors.card : ℝ) := not_le.mp hmf.2
        have hLτ'_pos : (0 : ℝ) < L_τ' := lt_of_lt_of_le zero_lt_one hLτ'
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hphi_nn : (0 : ℝ) ≤ (m.totient : ℝ) := Nat.cast_nonneg m.totient
        have hLR_nn : (0 : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := Nat.cast_nonneg _
        have htau_nn : (0 : ℝ) ≤ (m.divisors.card : ℝ) := Nat.cast_nonneg _
        have htau_le : (m.divisors.card : ℝ) ≤ ((m.divisors.card : ℝ) ^ 2) / L_τ' := by
          rw [le_div_iff₀ hLτ'_pos]
          nlinarith only [hgt, hLτ', htau_nn]
        have hap_gen : apVar Ip m ≤
            2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) + ((R₂ - R₁ : ℕ) : ℝ) :=
          apVar_le_general (R₁ := R₁) (R₂ := R₂) hm1
        have hinv_m : (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / (D₀_lo : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one
            (by exact_mod_cast (show 0 < D₀_lo by omega))
            (by exact_mod_cast hmI.1)
        have h1m_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_nn
        calc (m.divisors.card : ℝ) * ((1 / (m : ℝ)) * apVar Ip m)
            ≤ (((m.divisors.card : ℝ) ^ 2) / L_τ') *
                ((1 / (m : ℝ)) *
                  (2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (m.totient : ℝ) + ((R₂ - R₁ : ℕ) : ℝ))) :=
              mul_le_mul htau_le
                (mul_le_mul_of_nonneg_left hap_gen h1m_nn)
                (mul_nonneg h1m_nn (hap_nn m))
                (div_nonneg (sq_nonneg _) hLτ'_pos.le)
          _ = (2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / L_τ') * (1 / (m : ℝ)) *
                (((m.divisors.card : ℝ) ^ 2) / (m.totient : ℝ)) +
              (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) := by
              ring
          _ ≤ (2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / L_τ') * (1 / (D₀_lo : ℝ)) *
                (((m.divisors.card : ℝ) ^ 2) / (m.totient : ℝ)) +
              (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_m
                    (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hLτ'_pos.le))
                  (div_nonneg (sq_nonneg _) hphi_nn))
                le_rfl
          _ = _ := by ring
      have hsub_M : M_bad ⊆ Finset.Icc 1 M_hi :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left (by omega))
      have htot2 := ExceptionalModuli.sum_divisors_pow_div_totient_le 2 M_hi hMhi_pos
      have hpow5 : 2 ^ 2 + 1 = 5 := rfl
      rw [hpow5] at htot2
      have hdiv2 := ExceptionalModuli.sum_divisors_pow_div_le 2 M_hi hMhi_pos
      have hpow4 : 2 ^ 2 = 4 := rfl
      rw [hpow4] at hdiv2
      have hLτ'_pos : (0 : ℝ) < L_τ' := lt_of_lt_of_le zero_lt_one hLτ'
      have hD0_nn : (0 : ℝ) ≤ (D₀_lo : ℝ) := Nat.cast_nonneg D₀_lo
      have hLR_nn : (0 : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcoef1_nn : 0 ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ') :=
        div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg hD0_nn hLτ'_pos.le)
      have hcoef2_nn : 0 ≤ ((R₂ - R₁ : ℕ) : ℝ) / L_τ' := div_nonneg hLR_nn hLτ'_pos.le
      calc (∑ m ∈ M_bad, (m.divisors.card : ℝ) * ((1 / (m : ℝ)) * apVar Ip m))
          ≤ ∑ m ∈ M_bad,
              ((2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ')) *
                  (((m.divisors.card : ℝ) ^ 2) / (m.totient : ℝ)) +
                (((R₂ - R₁ : ℕ) : ℝ) / L_τ') *
                  (((m.divisors.card : ℝ) ^ 2) / (m : ℝ))) :=
            Finset.sum_le_sum hbad_per
        _ ≤ ∑ m ∈ Finset.Icc 1 M_hi,
              ((2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ')) *
                  (((m.divisors.card : ℝ) ^ 2) / (m.totient : ℝ)) +
                (((R₂ - R₁ : ℕ) : ℝ) / L_τ') *
                  (((m.divisors.card : ℝ) ^ 2) / (m : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_M (fun _ _ _ =>
              (add_nonneg
                (mul_nonneg hcoef1_nn (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
                (mul_nonneg hcoef2_nn (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))))
        _ = (2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ')) *
              (∑ m ∈ Finset.Icc 1 M_hi, ((m.divisors.card : ℝ) ^ 2) / (m.totient : ℝ)) +
            (((R₂ - R₁ : ℕ) : ℝ) / L_τ') *
              (∑ m ∈ Finset.Icc 1 M_hi, ((m.divisors.card : ℝ) ^ 2) / (m : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * L_τ')) *
              (2 * (1 + Real.log (M_hi : ℝ)) ^ 5) +
            (((R₂ - R₁ : ℕ) : ℝ) / L_τ') *
              ((1 + Real.log (M_hi : ℝ)) ^ 4) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left htot2 hcoef1_nn)
              (mul_le_mul_of_nonneg_left hdiv2 hcoef2_nn)
        _ = _ := by ring
  have hFD_lo : F₀ ≤ 2 * D₀_lo := by dsimp [D₀_lo]; omega
  have hbdh_sum := sum_inv_mul_apVar_Icc_le R₁ R₂ D₀_lo M_hi F₀ Msw
    hD0_lo_pos hMhi_pos hR hLR_half hF₀ hFD_lo hMsw0 hsw
  have h2M_eq : 2 * M_hi = 6 * D₁ * B := by dsimp [M_hi]; ring
  rw [h2M_eq] at hbdh_sum
  have hstep_all := hregroup_tau.trans
    (mul_le_mul_of_nonneg_left
      (hsplit_tau.trans (add_le_add (mul_le_mul_of_nonneg_left hbdh_sum (by positivity)) le_rfl))
      (by positivity))
  refine hstep_all.trans ?_
  have hnn_rhs : 0 ≤ ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
      6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by
    have : 0 ≤ Real.log ((6 * D₁ * B : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 6 * D₁ * B by nlinarith))
    have : 0 ≤ Real.log (M_hi : ℝ) := Real.log_nonneg (by exact_mod_cast hMhi_pos)
    positivity
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  dsimp [M_hi, D₀_lo, L_Q] at hstep_all hnn_rhs ⊢
  set RHS1 := ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
      6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2
  set RHS2 := (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
        (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
      (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4
  set FAC := M_β ^ 2 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2
  have hFAC_nn : 0 ≤ FAC := by dsimp [FAC]; positivity
  have h1 : 0 ≤ FAC * L_τ' * RHS1 := mul_nonneg (mul_nonneg hFAC_nn (by positivity)) hnn_rhs
  linarith [show 2 * M_β ^ 2 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
      (L_τ' * RHS1 + RHS2) = 2 * (FAC * L_τ' * RHS1) + 2 * FAC * RHS2 by dsimp [FAC]; ring,
    show 4 * M_β ^ 2 * L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 * RHS1 +
      2 * M_β ^ 2 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 * RHS2 =
      4 * (FAC * L_τ' * RHS1) + 2 * FAC * RHS2 by dsimp [FAC]; ring]

/-! ### 4. Dyadic Block CS1 + Poisson + Fourier 5-Way Decomposition -/

lemma rowErr_mod_eq_of_dvd (Ip : Finset ℕ) (N d L m : ℕ) (hdvd : d ∣ L) :
    rowErr Ip N d (m % L) = rowErr Ip N d m := by
  unfold rowErr
  have hmod_mul : ∀ r : ℕ, (((m % L) * r) % d) = ((m * r) % d) := by
    intro r
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd m hdvd, ← Nat.mul_mod]
  have hcop : Nat.Coprime (m % L) d ↔ Nat.Coprime m d := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, Nat.mod_mod_of_dvd m hdvd,
        ← Nat.gcd_rec, ← Nat.Coprime, Nat.coprime_comm]
  simp only [hmod_mul, hcop]

lemma sum_triple_five_way (D₁_supp S₂ : Finset ℕ) (w1 : ℕ → ℂ) (w2 : ℕ → ℕ → ℂ)
    (T1 T2 T3 T4 T5 : ℕ → ℕ → ℕ → ℂ) :
    (∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * T1 d₁ d₂ d₃) +
    (∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * T2 d₁ d₂ d₃) -
    (∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * T3 d₁ d₂ d₃) -
    (∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * T4 d₁ d₂ d₃) +
    (∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * T5 d₁ d₂ d₃) =
    ∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ *
        (T1 d₁ d₂ d₃ + T2 d₁ d₂ d₃ - T3 d₁ d₂ d₃ - T4 d₁ d₂ d₃ + T5 d₁ d₂ d₃) := by
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro d₁ _
  simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

lemma sum_H_five_way (Hset : Finset ℤ) (w0 c13 c12 cU : ℂ) (wH F1 F2 F3 F4 F5 : ℤ → ℂ) :
    w0 * (∑ h ∈ Hset, wH h * F1 h) +
    w0 * (∑ h ∈ Hset, wH h * F2 h) -
    w0 * c13 * (∑ h ∈ Hset, wH h * F3 h) -
    w0 * c12 * (∑ h ∈ Hset, wH h * F4 h) +
    w0 * cU * (∑ h ∈ Hset, wH h * F5 h) =
    w0 * ∑ h ∈ Hset, wH h *
      (F1 h + F2 h - c13 * F3 h - c12 * F4 h + cU * F5 h) := by
  have h1 : ∀ (c : ℂ) (F : ℤ → ℂ), w0 * c * (∑ h ∈ Hset, wH h * F h) =
      w0 * ∑ h ∈ Hset, wH h * (c * F h) := by
    intro c F
    rw [mul_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro h _; ring
  rw [h1 c13 F3, h1 c12 F4, h1 cU F5]
  simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

lemma sum_triple_diff_three (D₁_supp S₂ : Finset ℕ) (w1 : ℕ → ℝ) (w2 : ℕ → ℕ → ℝ)
    (A B : ℕ → ℕ → ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℂ) :
    (((∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
        ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * A d₁ d₂ d₃ : ℝ) : ℂ) -
     ((∑ d₁ ∈ D₁_supp, w1 d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
        ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), w2 d₂ d₃ * B d₁ d₂ d₃ : ℝ) : ℂ)) -
    (∑ d₁ ∈ D₁_supp, ((w1 d₁ : ℝ) : ℂ) * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
        ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), ((w2 d₂ d₃ : ℝ) : ℂ) * C d₁ d₂ d₃) =
    ∑ d₁ ∈ D₁_supp, ((w1 d₁ : ℝ) : ℂ) * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), ((w2 d₂ d₃ : ℝ) : ℂ) *
        ((((A d₁ d₂ d₃ : ℝ) : ℂ) - ((B d₁ d₂ d₃ : ℝ) : ℂ)) - C d₁ d₂ d₃) := by
  push_cast
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro d₁ _
  simp only [← mul_sub, ← Finset.sum_sub_distrib]

theorem two_factor_quad_poisson_decomp
    {P : ℕ} {C_P : ℝ} (hCP : 0 < C_P)
    (hPois : ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ),
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C_P * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P)
    (N R₁ R₂ Q₁ Q₂ D₁ B : ℕ) (S₂ : Finset ℕ) (Hfn : ℕ → ℕ)
    (β : ℕ → ℝ) (M_box X_scale : ℝ)
    (hD₁ : 4 ≤ D₁) (_hB : 1 ≤ B) (h6D_R1 : 6 * D₁ < R₁) (hB_R1 : B < R₁)
    (_hR : R₁ < R₂) (hQ : Q₁ < Q₂) (hLQ_small : 2 * (Q₂ - Q₁) ≤ Q₁)
    (hX : 1 ≤ X_scale) (hMbox : 0 ≤ M_box)
    (hβ_bd : ∀ d₂ ∈ S₂, |β d₂| ≤ M_box)
    (hS₂_sub : S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N))
    (hH_eq_fn : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      Hfn m_L = Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale)) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    let L_Q := Q₂ - Q₁
    let Q₀ : ℝ := (Q₁ : ℝ) - (L_Q : ℝ)
    let c₀ : ℝ := (SwitchSqrt.bumpHat 0).re
    let D₁_supp := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ N)
    let T_MT : ℝ :=
      ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ *
            (((L_Q : ℝ) /
              ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
              c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
    let Z_Wd : ℂ :=
      ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   SwitchSqrt.eC (((h : ℝ) *
                     (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ)))
    let Z_Wo : ℂ :=
      ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                     SwitchSqrt.eC (((h : ℝ) *
                       (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)))
    let Z_V1 : ℂ :=
      ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   ∑ a ∈ (Finset.range L).filter
                       (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
                     SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))
    let Z_U : ℂ :=
      ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let m_L := g * (d₂ / g) * (d₃ / g)
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
               ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                   SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))
    (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
      ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
        (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), β d₂ * rowErr Ip N (d₁ * d₂) m) ^ 2) ≤
      T_MT + ‖Z_Wd‖ + ‖Z_Wo‖ + 2 * ‖Z_V1‖ + ‖Z_U‖ +
      27 * C_P * M_box ^ 2 *
        (((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
          (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ P)) := by
  intro Ip L_Q Q₀ c₀ D₁_supp T_MT Z_Wd Z_Wo Z_V1 Z_U
  have hLQ_pos : 0 < (L_Q : ℝ) := by dsimp [L_Q]; exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hQ0_nn : 0 ≤ Q₀ := by
    dsimp [Q₀, L_Q]
    have : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast (show Q₂ - Q₁ ≤ Q₁ by omega)
    linarith
  have hQ0_top : Q₀ + 3 * (L_Q : ℝ) ≤ ((2 * Q₂ : ℕ) : ℝ) := by
    dsimp [Q₀, L_Q]
    have hle : Q₁ ≤ Q₂ := hQ.le
    push_cast [hle]
    linarith [show (0 : ℝ) ≤ (Q₁ : ℝ) by positivity]
  have hS₂_Icc : S₂ ⊆ Finset.Icc 1 B := hS₂_sub.trans (Finset.filter_subset _ _)
  have hD₁_supp_Icc : D₁_supp ⊆ Finset.Icc 1 (3 * D₁) := Finset.filter_subset _ _
  have hprime_cop_lt : ∀ {p a : ℕ}, p.Prime → 1 ≤ a → a < p → Nat.Coprime p a := by
    intro p a hp ha1 hap
    exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => by have := Nat.le_of_dvd ha1 hdvd; omega)
  let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
  have hmL_mem : ∀ d₂ ∈ S₂, ∀ d₃ ∈ S₂, mL_fn d₂ d₃ ∈ Finset.Icc 1 (B ^ 2) := by
    intro d₂ hd₂ d₃ hd₃
    have hd2I := Finset.mem_Icc.mp (hS₂_Icc hd₂)
    have hd3I := Finset.mem_Icc.mp (hS₂_Icc hd₃)
    have hg_pos : 1 ≤ Nat.gcd d₂ d₃ := Nat.gcd_pos_of_pos_left d₃ hd2I.1
    have h1 : Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) = d₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
    have h2 : d₃ / Nat.gcd d₂ d₃ ≤ B := (Nat.div_le_self _ _).trans hd3I.2
    have h3 : 1 ≤ d₃ / Nat.gcd d₂ d₃ :=
      Nat.div_pos (Nat.le_of_dvd hd3I.1 (Nat.gcd_dvd_right d₂ d₃)) hg_pos
    dsimp [mL_fn]
    rw [h1]
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd2I.1 h3, by rw [sq]; exact Nat.mul_le_mul hd2I.2 h2⟩
  let I_m (d₁ d₂ d₃ : ℕ) : ℝ :=
    ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
      (rowErr Ip N (d₁ * d₂) m * rowErr Ip N (d₁ * d₃) m)
  have hlhs_eq :
      (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
          (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), β d₂ * rowErr Ip N (d₁ * d₂) m) ^ 2) =
      ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ * I_m d₁ d₂ d₃ := by
    apply Finset.sum_congr rfl; intro d₁ _
    congr 1
    have hsq : ∀ m ∈ Finset.Icc 1 (2 * Q₂),
        SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
          (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), β d₂ * rowErr Ip N (d₁ * d₂) m) ^ 2 =
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ *
            (SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) *
              (rowErr Ip N (d₁ * d₂) m * rowErr Ip N (d₁ * d₃) m)) := by
      intro m _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₂ _
      apply Finset.sum_congr rfl; intro d₃ _; ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d₂ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d₃ _
    dsimp [I_m]; rw [Finset.mul_sum]
  rw [hlhs_eq]
  set S_quad : ℝ := ∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
    ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
      β d₂ * β d₃ * I_m d₁ d₂ d₃
  let Z_V2 : ℂ :=
    ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        ((β d₂ * β d₃ : ℝ) : ℂ) *
        (let g := Nat.gcd d₂ d₃
         let d₂p := d₂ / g
         let d₃p := d₃ / g
         let m_L := g * d₂p * d₃p
         let L := d₁ * m_L
         let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
         (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
           (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ) : ℝ) : ℂ) *
           ∑ h ∈ Hset,
             SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
               SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
               ∑ r₂ ∈ Ip,
                 ∑ a ∈ (Finset.range L).filter
                     (fun a => (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) ∧ Nat.Coprime a d₂p),
                   SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))
  let oscTriple (d₁ d₂ d₃ : ℕ) : ℂ :=
    let m_L := mL_fn d₂ d₃
    let L := d₁ * m_L
    let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
    (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
      ∑ h ∈ Hset,
        SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
          SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
          ∑ a ∈ Finset.range L,
            ((rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a : ℝ) : ℂ) *
              SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))
  have hZosc_eq : Z_Wd + Z_Wo - Z_V1 - Z_V2 + Z_U =
      ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) * oscTriple d₁ d₂ d₃ := by
    rw [sum_triple_five_way]
    apply Finset.sum_congr rfl; intro d₁ hd₁
    refine congrArg (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) * ·) ?_
    apply Finset.sum_congr rfl; intro d₂ hd₂
    apply Finset.sum_congr rfl; intro d₃ hd₃
    refine congrArg (((β d₂ * β d₃ : ℝ) : ℂ) * ·) ?_
    have hd1f := Finset.mem_filter.mp hd₁
    have hd2f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_filter.mp hd₂).1)
    have hd3f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_filter.mp hd₃).1)
    have hd1I := Finset.mem_Icc.mp hd1f.1
    have hd2I := Finset.mem_Icc.mp hd2f.1
    have hd3I := Finset.mem_Icc.mp hd3f.1
    have hIp_cop3 : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₂ * d₃) := by
      intro r hr
      have hrp := (Finset.mem_filter.mp hr).2
      have hr_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
      exact ((hprime_cop_lt hrp hd1I.1 (by omega)).mul_right
        (hprime_cop_lt hrp hd2I.1 (by omega))).mul_right
        (hprime_cop_lt hrp hd3I.1 (by omega))
    dsimp only [oscTriple, mL_fn]
    rw [sum_H_five_way]
    apply congrArg
    apply Finset.sum_congr rfl; intro h _
    apply congrArg
    have hL_assoc :
        d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) =
        d₁ * Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃) := by ring
    have hfour := rowErr_mul_fourier_eq (N := N) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (Ip := Ip) h
      hd1I.1 hd2I.1 hd3I.1 (Finset.mem_filter.mp hd₂).2 (Finset.mem_filter.mp hd₃).2
      hd2f.2.2.1 hd3f.2.2.1 hd1f.2.2 hd2f.2.2.2 hd3f.2.2.2 hIp_cop3
    dsimp only at hfour
    rw [← hL_assoc] at hfour
    exact hfour.symm
  have hdiff_eq :
      ((S_quad : ℂ) - (T_MT : ℂ)) - (Z_Wd + Z_Wo - Z_V1 - Z_V2 + Z_U) =
      ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
            (((I_m d₁ d₂ d₃ : ℂ) -
              ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) : ℝ) : ℂ)) -
              oscTriple d₁ d₂ d₃) := by
    rw [hZosc_eq]
    exact sum_triple_diff_three D₁_supp S₂
      (fun d₁ => SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)))
      (fun d₂ d₃ => β d₂ * β d₃)
      I_m
      (fun d₁ d₂ d₃ => ((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
        c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
      oscTriple
  have hper_triple : ∀ d₁ ∈ D₁_supp, ∀ d₂ ∈ S₂.filter (Nat.Coprime d₁),
      ∀ d₃ ∈ S₂.filter (Nat.Coprime d₁),
      ‖(((I_m d₁ d₂ d₃ : ℂ) -
          ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
            c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) : ℝ) : ℂ)) -
          oscTriple d₁ d₂ d₃)‖ ≤
      C_P * (9 * (D₁ : ℝ) ^ 2 * (B : ℝ) ^ 4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
        ((L_Q : ℝ) * X_scale ^ P) := by
    intro d₁ hd₁ d₂ hd₂ d₃ hd₃
    have hd1f := Finset.mem_filter.mp hd₁
    have hd2f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_filter.mp hd₂).1)
    have hd3f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_filter.mp hd₃).1)
    have hd1I := Finset.mem_Icc.mp hd1f.1
    have hd2I := Finset.mem_Icc.mp hd2f.1
    have hd3I := Finset.mem_Icc.mp hd3f.1
    have hmL_I := Finset.mem_Icc.mp (hmL_mem d₂ (Finset.mem_filter.mp hd₂).1 d₃ (Finset.mem_filter.mp hd₃).1)
    set m_L := mL_fn d₂ d₃
    set L := d₁ * m_L
    have hL_pos : 1 ≤ L := Nat.mul_pos hd1I.1 hmL_I.1
    have hL_le : L ≤ 3 * D₁ * B ^ 2 := Nat.mul_le_mul hd1I.2 hmL_I.2
    have hd12_dvd : d₁ * d₂ ∣ L := by
      dsimp [L, m_L, mL_fn]
      have h1 : Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) = d₂ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
      rw [h1]
      exact ⟨d₃ / Nat.gcd d₂ d₃, by ring⟩
    have hd13_dvd : d₁ * d₃ ∣ L := by
      dsimp [L, m_L, mL_fn]
      have h1 : Nat.gcd d₂ d₃ * (d₃ / Nat.gcd d₂ d₃) = d₃ :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
      exact ⟨d₂ / Nat.gcd d₂ d₃, by
        calc d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃))
            = d₁ * (Nat.gcd d₂ d₃ * (d₃ / Nat.gcd d₂ d₃)) * (d₂ / Nat.gcd d₂ d₃) := by ring
          _ = d₁ * d₃ * (d₂ / Nat.gcd d₂ d₃) := by rw [h1]⟩
    let ψ : ℕ → ℝ := fun a => rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a
    have hIm_eq : I_m d₁ d₂ d₃ =
        ∑ m ∈ Finset.Icc 1 (2 * Q₂), SwitchSqrt.bumpFun (((m : ℝ) - Q₀) / (L_Q : ℝ)) * ψ (m % L) := by
      dsimp [I_m, ψ]
      apply Finset.sum_congr rfl; intro m _
      rw [rowErr_mod_eq_of_dvd Ip N (d₁ * d₂) L m hd12_dvd,
          rowErr_mod_eq_of_dvd Ip N (d₁ * d₃) L m hd13_dvd]
    have hIp_cop3 : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₂ * d₃) := by
      intro r hr
      have hrp := (Finset.mem_filter.mp hr).2
      have hr_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
      exact ((hprime_cop_lt hrp hd1I.1 (by omega)).mul_right
        (hprime_cop_lt hrp hd2I.1 (by omega))).mul_right
        (hprime_cop_lt hrp hd3I.1 (by omega))
    have hL_assoc : L = d₁ * Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃) := by
      dsimp [L, m_L, mL_fn]; ring
    have hsum_ψ : ∑ a ∈ Finset.range L, ψ a = apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
      have hap := rowErr_mul_sum_mod_eq_apVar (N := N) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (Ip := Ip)
        hd1I.1 hd2I.1 hd3I.1 (Finset.mem_filter.mp hd₂).2 (Finset.mem_filter.mp hd₃).2
        hd2f.2.2.1 hd3f.2.2.1 hd1f.2.2 hd2f.2.2.2 hd3f.2.2.2 hIp_cop3
      dsimp only at hap
      rw [← hL_assoc] at hap
      exact hap
    have hp_trunc := periodic_bump_poisson_trunc hPois (d := L) (N_top := 2 * Q₂)
      (M := Hfn m_L) (R₀ := Q₀) (L := (L_Q : ℝ)) ψ hL_pos hQ0_nn hLQ_pos hQ0_top
    dsimp only at hp_trunc
    rw [← hIm_eq, hsum_ψ] at hp_trunc
    refine hp_trunc.trans ?_
    have hIp_card : (Ip.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
    have hsum_abs_ψ : ∑ a ∈ Finset.range L, |ψ a| ≤ (L : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 := by
      calc ∑ a ∈ Finset.range L, |ψ a|
          ≤ ∑ _a ∈ Finset.range L, ((R₂ - R₁ : ℕ) : ℝ) ^ 2 := by
            apply Finset.sum_le_sum; intro a _
            dsimp [ψ]; rw [abs_mul]
            have hr1 := (abs_rowErr_le Ip N (d₁ * d₂) a (Nat.mul_pos hd1I.1 hd2I.1)).trans hIp_card
            have hr2 := (abs_rowErr_le Ip N (d₁ * d₃) a (Nat.mul_pos hd1I.1 hd3I.1)).trans hIp_card
            calc |rowErr Ip N (d₁ * d₂) a| * |rowErr Ip N (d₁ * d₃) a|
                ≤ ((R₂ - R₁ : ℕ) : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) :=
                  mul_le_mul hr1 hr2 (abs_nonneg _) (by positivity)
              _ = ((R₂ - R₁ : ℕ) : ℝ) ^ 2 := by ring
        _ = (L : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hH_eq := hH_eq_fn m_L (hmL_mem d₂ (Finset.mem_filter.mp hd₂).1 d₃ (Finset.mem_filter.mp hd₃).1)
    have hH1_gt : ((L : ℝ) / (L_Q : ℝ)) * X_scale ≤ ((Hfn m_L + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale)
      rw [← hH_eq] at hlt
      have hL_3D : (L : ℝ) ≤ 3 * (D₁ : ℝ) * (m_L : ℝ) := by
        dsimp [L]
        have : (d₁ : ℝ) ≤ 3 * (D₁ : ℝ) := by exact_mod_cast hd1I.2
        push_cast
        nlinarith [show (0 : ℝ) ≤ (m_L : ℝ) by positivity]
      have h1 : ((L : ℝ) / (L_Q : ℝ)) * X_scale ≤
          (3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL_3D hLQ_pos.le) (by positivity)
      exact h1.trans (by exact_mod_cast hlt.le)
    have hratio_le : (L : ℝ) / (((Hfn m_L + 1 : ℕ) : ℝ) * (L_Q : ℝ)) ≤ 1 / X_scale := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hH1_gt hLQ_pos.le
      have hcancel : ((L : ℝ) / (L_Q : ℝ)) * X_scale * (L_Q : ℝ) = (L : ℝ) * X_scale := by
        field_simp [hLQ_pos.ne']
      linarith
    have hpow_le : ((L : ℝ) / (((Hfn m_L + 1 : ℕ) : ℝ) * (L_Q : ℝ))) ^ P ≤
        1 / X_scale ^ P := by
      calc ((L : ℝ) / (((Hfn m_L + 1 : ℕ) : ℝ) * (L_Q : ℝ))) ^ P
          ≤ (1 / X_scale) ^ P := pow_le_pow_left₀ (by positivity) hratio_le P
        _ = 1 / X_scale ^ P := one_div_pow X_scale P
    have hL_sq_le : (L : ℝ) ^ 2 ≤ 9 * (D₁ : ℝ) ^ 2 * (B : ℝ) ^ 4 := by
      have hLR : (L : ℝ) ≤ 3 * (D₁ : ℝ) * (B : ℝ) ^ 2 := by exact_mod_cast hL_le
      calc (L : ℝ) ^ 2 ≤ (3 * (D₁ : ℝ) * (B : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hLR 2
        _ = 9 * (D₁ : ℝ) ^ 2 * (B : ℝ) ^ 4 := by ring
    calc C_P * (∑ a ∈ Finset.range L, |ψ a|) * ((L : ℝ) / (L_Q : ℝ)) *
          ((L : ℝ) / (((Hfn m_L + 1 : ℕ) : ℝ) * (L_Q : ℝ))) ^ P
        ≤ C_P * ((L : ℝ) * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) * ((L : ℝ) / (L_Q : ℝ)) *
            (1 / X_scale ^ P) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hsum_abs_ψ hCP.le
            · positivity
          · exact hpow_le
          · positivity
          · positivity
      _ = C_P * ((L : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
            ((L_Q : ℝ) * X_scale ^ P) := by ring
      _ ≤ C_P * (9 * (D₁ : ℝ) ^ 2 * (B : ℝ) ^ 4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
            ((L_Q : ℝ) * X_scale ^ P) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : C_P * ((L : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) ≤
              C_P * ((9 * (D₁ : ℝ) ^ 2 * (B : ℝ) ^ 4) * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hL_sq_le (sq_nonneg _)) hCP.le
          linarith
  set E_unit := C_P * (9 * (D₁ : ℝ) ^ 2 * (B : ℝ) ^ 4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
    ((L_Q : ℝ) * X_scale ^ P)
  have hEu_nn : 0 ≤ E_unit := by dsimp [E_unit]; positivity
  have hcard_D1 : (D₁_supp.card : ℝ) ≤ 3 * (D₁ : ℝ) := by
    have : D₁_supp.card ≤ 3 * D₁ :=
      (Finset.card_le_card hD₁_supp_Icc).trans (by simp [Nat.card_Icc])
    exact_mod_cast this
  have hcard_S2 : ∀ d₁, ((S₂.filter (Nat.Coprime d₁)).card : ℝ) ≤ (B : ℝ) := by
    intro d₁
    have : (S₂.filter (Nat.Coprime d₁)).card ≤ B :=
      (Finset.card_le_card ((Finset.filter_subset _ _).trans hS₂_Icc)).trans (by simp [Nat.card_Icc])
    exact_mod_cast this
  have herr_norm :
      ‖((S_quad : ℂ) - (T_MT : ℂ)) - (Z_Wd + Z_Wo - Z_V1 - Z_V2 + Z_U)‖ ≤
      27 * C_P * M_box ^ 2 *
        (((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
          (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ P)) := by
    rw [hdiff_eq]
    calc ‖∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              ((β d₂ * β d₃ : ℝ) : ℂ) *
                (((I_m d₁ d₂ d₃ : ℂ) -
                  ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) : ℝ) : ℂ)) -
                  oscTriple d₁ d₂ d₃)‖
        ≤ ∑ d₁ ∈ D₁_supp, ‖((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              ((β d₂ * β d₃ : ℝ) : ℂ) *
                (((I_m d₁ d₂ d₃ : ℂ) -
                  ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) : ℝ) : ℂ)) -
                  oscTriple d₁ d₂ d₃)‖ := norm_sum_le _ _
      _ ≤ ∑ _d₁ ∈ D₁_supp, (B : ℝ) ^ 2 * M_box ^ 2 * E_unit := by
          apply Finset.sum_le_sum; intro d₁ hd₁
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
          have hb1 := SwitchSqrt.bumpFun_le_one ((d₁ : ℝ) / (D₁ : ℝ))
          calc SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
                ‖∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                  ((β d₂ * β d₃ : ℝ) : ℂ) *
                    (((I_m d₁ d₂ d₃ : ℂ) -
                      ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                        c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) : ℝ) : ℂ)) -
                      oscTriple d₁ d₂ d₃)‖
              ≤ 1 * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                  (M_box ^ 2 * E_unit) := by
                apply mul_le_mul hb1 _ (norm_nonneg _) zero_le_one
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₃ hd₃ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
                have hβ2 : |β d₂| * |β d₃| ≤ M_box ^ 2 := by
                  calc |β d₂| * |β d₃| ≤ M_box * M_box :=
                        mul_le_mul (hβ_bd d₂ (Finset.mem_filter.mp hd₂).1)
                          (hβ_bd d₃ (Finset.mem_filter.mp hd₃).1) (abs_nonneg _) hMbox
                    _ = M_box ^ 2 := by ring
                exact mul_le_mul hβ2 (hper_triple d₁ hd₁ d₂ hd₂ d₃ hd₃) (norm_nonneg _) (sq_nonneg _)
            _ ≤ (B : ℝ) ^ 2 * M_box ^ 2 * E_unit := by
                simp only [one_mul, Finset.sum_const, nsmul_eq_mul]
                have hc := hcard_S2 d₁
                have hcsq : ((S₂.filter (Nat.Coprime d₁)).card : ℝ) *
                    ((S₂.filter (Nat.Coprime d₁)).card : ℝ) ≤ (B : ℝ) ^ 2 := by
                  calc _ ≤ (B : ℝ) * (B : ℝ) := mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
                    _ = (B : ℝ) ^ 2 := by ring
                calc ((S₂.filter (Nat.Coprime d₁)).card : ℝ) *
                      (((S₂.filter (Nat.Coprime d₁)).card : ℝ) * (M_box ^ 2 * E_unit))
                    = (((S₂.filter (Nat.Coprime d₁)).card : ℝ) *
                        ((S₂.filter (Nat.Coprime d₁)).card : ℝ)) * (M_box ^ 2 * E_unit) := by ring
                  _ ≤ (B : ℝ) ^ 2 * (M_box ^ 2 * E_unit) :=
                      mul_le_mul_of_nonneg_right hcsq (mul_nonneg (sq_nonneg _) hEu_nn)
                  _ = _ := by ring
      _ ≤ (3 * (D₁ : ℝ)) * ((B : ℝ) ^ 2 * M_box ^ 2 * E_unit) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_D1 (by positivity)
      _ = 27 * C_P * M_box ^ 2 *
            (((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
              (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ P)) := by
          dsimp [E_unit, L_Q]; ring
  have hV2_eq : Z_V2 = Z_V1 :=
    two_factor_V2_eq_V1 N Ip S₂ D₁_supp Hfn β D₁ L_Q Q₀
  have hfive_norm : ∀ (a b c d e : ℂ),
      d = c → ‖a + b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + 2 * ‖c‖ + ‖e‖ := by
    intro a b c d e hdc
    rw [hdc]
    have h1 := norm_add_le (a + b - c - c) e
    have h2 := norm_sub_le (a + b - c) c
    have h3 := norm_sub_le (a + b) c
    have h4 := norm_add_le a b
    linarith
  have hZosc_norm : ‖Z_Wd + Z_Wo - Z_V1 - Z_V2 + Z_U‖ ≤
      ‖Z_Wd‖ + ‖Z_Wo‖ + 2 * ‖Z_V1‖ + ‖Z_U‖ :=
    hfive_norm Z_Wd Z_Wo Z_V1 Z_V2 Z_U hV2_eq
  have hre_le : ∀ (x y : ℝ) (z : ℂ), x - y ≤ ‖((x : ℂ) - (y : ℂ)) - z‖ + ‖z‖ := by
    intro x y z
    have hid : x - y = ((((x : ℂ) - (y : ℂ)) - z) + z).re := by
      rw [sub_add_cancel]; simp
    rw [hid]
    exact (Complex.re_le_norm _).trans (norm_add_le _ _)
  have h0 := hre_le S_quad T_MT (Z_Wd + Z_Wo - Z_V1 - Z_V2 + Z_U)
  linarith

lemma weighted_seven_outer_le
    {M D L S c3 c4 c5 c6 c7 a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hc3 : 0 < c3) (hc4 : 0 < c4) (hc5 : 0 < c5) (hc6 : 0 < c6) (hc7 : 0 < c7)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6) (ha7 : 0 ≤ a7)
    (hS : S ≤ M ^ 2 * (4 * a1 + 2 * a2) + c3 * M ^ 2 * a3 + c4 * M ^ 2 * a4 +
      2 * c5 * M ^ 2 * a5 + c6 * M ^ 2 * a6 + 27 * c7 * M ^ 2 * a7) :
    M ^ 2 * (2 * D) * L * S ≤
      (4 + c3 + c4 + 2 * c5 + c6 + 27 * c7) * M ^ 4 * (2 * D) * L *
        (a1 + a2 + a3 + a4 + a5 + a6 + a7) := by
  have p1 : 0 ≤ (c3 + c4 + 2 * c5 + c6 + 27 * c7) * a1 := mul_nonneg (by linarith) ha1
  have p2 : 0 ≤ (2 + c3 + c4 + 2 * c5 + c6 + 27 * c7) * a2 := mul_nonneg (by linarith) ha2
  have p3 : 0 ≤ (4 + c4 + 2 * c5 + c6 + 27 * c7) * a3 := mul_nonneg (by linarith) ha3
  have p4 : 0 ≤ (4 + c3 + 2 * c5 + c6 + 27 * c7) * a4 := mul_nonneg (by linarith) ha4
  have p5 : 0 ≤ (4 + c3 + c4 + c6 + 27 * c7) * a5 := mul_nonneg (by linarith) ha5
  have p6 : 0 ≤ (4 + c3 + c4 + 2 * c5 + 27 * c7) * a6 := mul_nonneg (by linarith) ha6
  have p7 : 0 ≤ (4 + c3 + c4 + 2 * c5 + c6) * a7 := mul_nonneg (by linarith) ha7
  have h1 : 4 * a1 + 2 * a2 + c3 * a3 + c4 * a4 + 2 * c5 * a5 + c6 * a6 + 27 * c7 * a7 ≤
      (4 + c3 + c4 + 2 * c5 + c6 + 27 * c7) * (a1 + a2 + a3 + a4 + a5 + a6 + a7) := by linarith
  have h2 : S ≤ M ^ 2 * ((4 + c3 + c4 + 2 * c5 + c6 + 27 * c7) *
      (a1 + a2 + a3 + a4 + a5 + a6 + a7)) := by
    calc S ≤ M ^ 2 * (4 * a1 + 2 * a2 + c3 * a3 + c4 * a4 + 2 * c5 * a5 + c6 * a6 + 27 * c7 * a7) := by
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
  calc M ^ 2 * (2 * D) * L * S
      ≤ M ^ 2 * (2 * D) * L *
          (M ^ 2 * ((4 + c3 + c4 + 2 * c5 + c6 + 27 * c7) *
            (a1 + a2 + a3 + a4 + a5 + a6 + a7))) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (sq_nonneg M) (by linarith)) hL)
    _ = _ := by ring

theorem two_factor_dyadic_block_sq_bound (P : ℕ) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧
    ∀ (N R₁ R₂ Q₁ Q₂ D₁ B F₀ : ℕ) (S₂ : Finset ℕ) (Hfn : ℕ → ℕ)
      (α β : ℕ → ℝ) (M_box L_τ' M_τ1 M_τ2 M_τ4 Msw X_scale W_osc : ℝ),
      1 ≤ N → N < R₁ ^ 3 → 4 ≤ D₁ → 1 ≤ B → 6 * D₁ < R₁ → B < R₁ →
      R₁ < R₂ → R₂ ≤ 2 * R₁ → 2 * (R₂ - R₁) ≤ R₁ →
      R₂ ≤ Q₁ → Q₁ < Q₂ → 2 * (Q₂ - Q₁) ≤ Q₁ →
      2 ≤ F₀ → 2 * F₀ ≤ D₁ → 0 ≤ Msw →
      1 ≤ X_scale → 1 ≤ W_osc → 1 ≤ L_τ' →
      0 ≤ M_box →
      (∀ d₁ ∈ Finset.Icc D₁ (2 * D₁), |α d₁| ≤ M_box) →
      (∀ d₂ ∈ S₂, |β d₂| ≤ M_box) →
      S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N) →
      0 ≤ M_τ1 → (∀ n ∈ Finset.Icc 1 (N * B ^ 2), (n.divisors.card : ℝ) ≤ M_τ1) →
      0 ≤ M_τ2 → (∀ n ∈ Finset.Icc 1 (3 * D₁ * B ^ 2), ((n.divisors.card : ℝ) ^ 2) ≤ M_τ2) →
      1 ≤ M_τ4 → (∀ n ∈ Finset.Icc 1 (max R₂ (N * B ^ 4)), (n.divisors.card : ℝ) ≤ M_τ4) →
      (∀ m_L ∈ Finset.Icc 1 (B ^ 2),
        Hfn m_L = Nat.floor ((3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale) ∧
        2 * Hfn m_L * B ^ 2 < R₁) →
      (∀ r₁ ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime,
        |((Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)) - (N : ℝ) / (r₁ : ℝ)| ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * W_osc) →
      (∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
        2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
        ‖∑ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, χ (r : ZMod f)‖ ≤ Msw) →
      let S₁_dyad := (Finset.Icc D₁ (2 * D₁)).filter
        (fun d₁ => Odd d₁ ∧ Squarefree d₁ ∧ Nat.Coprime d₁ N)
      (∑ d₁ ∈ S₁_dyad,
          |α d₁ * ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁),
            β d₂ * discN (SwitchSqrt.primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) N (d₁ * d₂)|) ^ 2 ≤
        C_dyad * M_box ^ 4 * (2 * (D₁ : ℝ)) * ((Q₂ - Q₁ : ℕ) : ℝ) *
          (L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
              (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
                ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
                  (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
                  (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw ^ 2 +
                    ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                      (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                        8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
                6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) +
            ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
              ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
                  (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
                (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4) +
            M_τ1 * X_scale ^ 3 * W_osc ^ 2 * (B : ℝ) ^ 2 *
              (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
              (2 * Real.log (R₂ : ℝ) + 6) +
            M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
              (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
              ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
               ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
               (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
                 (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) +
            M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
              (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
              (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
              (1 + Real.log (B : ℝ)) *
              (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
              (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6) +
            M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
              (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) +
            ((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
              (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ P)) := by
  obtain ⟨C_P, hCP, hPois⟩ := poisson_ap_bump_trunc_any P
  obtain ⟨C_Wd, hCWd, hWd_bd⟩ := two_factor_Wdiag_bound
  obtain ⟨C_Wo, hCWo, hWo_bd⟩ := two_factor_Woff_bound
  obtain ⟨C_V, hCV, hV_bd⟩ := two_factor_V_bound
  obtain ⟨C_U, hCU, hU_bd⟩ := two_factor_U_bound
  refine ⟨4 + C_Wd + C_Wo + 2 * C_V + C_U + 27 * C_P, by positivity, ?_⟩
  intro N R₁ R₂ Q₁ Q₂ D₁ B F₀ S₂ Hfn α β M_box L_τ' M_τ1 M_τ2 M_τ4 Msw X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hR2_2R1 hLR_half hR2_Q1 hQ hLQ_small
    hF₀ hFD hMsw0 hX hWosc hLτ' hMbox hα_bd hβ_bd hS₂_sub
    hMτ1 hτ1_bd hMτ2 hτ2_bd hMτ4 hτ4_bd hH_spec hQ0_bd hsw S₁_dyad
  have hD₁_1 : 1 ≤ D₁ := by omega
  have hS₂_Icc : S₂ ⊆ Finset.Icc 1 B := hS₂_sub.trans (Finset.filter_subset _ _)
  let D₁_supp := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ N)
  have hD₁_supp_Icc : D₁_supp ⊆ Finset.Icc 1 (3 * D₁) := Finset.filter_subset _ _
  have hprime_cop_lt : ∀ {p a : ℕ}, p.Prime → 1 ≤ a → a < p → Nat.Coprime p a := by
    intro p a hp ha1 hap
    exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => by have := Nat.le_of_dvd ha1 hdvd; omega)
  have hI_cop_cs1 : ∀ d₁ ∈ Finset.Icc D₁ (2 * D₁), ∀ d₂ ∈ S₂,
      ∀ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, Nat.Coprime r (d₁ * d₂) := by
    intro d₁ hd₁ d₂ hd₂ r hr
    have hrp := (Finset.mem_filter.mp hr).2
    have hr_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
    have hd1I := Finset.mem_Icc.mp hd₁
    have hd2I := Finset.mem_Icc.mp (hS₂_Icc hd₂)
    exact (hprime_cop_lt hrp (by omega) (by omega)).mul_right
      (hprime_cop_lt hrp hd2I.1 (by omega))
  have hJ_cop_cs1 : ∀ d₁ ∈ Finset.Icc D₁ (2 * D₁), ∀ d₂ ∈ S₂,
      ∀ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, Nat.Coprime q (d₁ * d₂) := by
    intro d₁ hd₁ d₂ hd₂ q hq
    have hqp := (Finset.mem_filter.mp hq).2
    have hq_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hd1I := Finset.mem_Icc.mp hd₁
    have hd2I := Finset.mem_Icc.mp (hS₂_Icc hd₂)
    exact (hprime_cop_lt hqp (by omega) (by omega)).mul_right
      (hprime_cop_lt hqp hd2I.1 (by omega))
  have hcs1 := two_factor_cs1_reduction N R₁ R₂ Q₁ Q₂ D₁ S₂ α β M_box
    hD₁_1 hR hQ hLQ_small hMbox hα_bd hI_cop_cs1 hJ_cop_cs1
  have hquad := two_factor_quad_poisson_decomp hCP hPois N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β M_box X_scale
    hD₁ hB h6D_R1 hB_R1 hR hQ hLQ_small hX hMbox hβ_bd hS₂_sub
    (fun m_L hm => (hH_spec m_L hm).1)
  let Q₀ : ℝ := (Q₁ : ℝ) - ((Q₂ - Q₁ : ℕ) : ℝ)
  have hH_le_only : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale := by
    intro m_L hm
    rw [(hH_spec m_L hm).1]
    exact Nat.floor_le (by positivity)
  have hH_lt_R1 : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale ∧
      Hfn m_L < R₁ := by
    intro m_L hm
    refine ⟨hH_le_only m_L hm, ?_⟩
    have h2 := (hH_spec m_L hm).2
    have hB2 : 1 ≤ B ^ 2 := by nlinarith
    nlinarith
  have hH_woff : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale ∧
      2 * Hfn m_L * B ^ 2 < R₁ :=
    fun m_L hm => ⟨hH_le_only m_L hm, (hH_spec m_L hm).2⟩
  have hMT := two_factor_MT_bound_log R₁ R₂ Q₁ Q₂ D₁ B F₀ S₂ D₁_supp β M_box L_τ' Msw
    hD₁ hB hR hLR_half hQ hF₀ hFD hMsw0 hMbox hβ_bd hS₂_Icc hD₁_supp_Icc hLτ' hsw
  have hWd := hWd_bd N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_box M_τ1 X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hQ hX hWosc hMbox hβ_bd hS₂_sub hMτ1 hτ1_bd hH_lt_R1 hQ0_bd
  have hWo := hWo_bd N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_box M_τ4 X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hR2_2R1 hQ hX hWosc hMbox hβ_bd hS₂_sub hMτ4 hτ4_bd hH_woff hQ0_bd
  have hV := hV_bd N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_box M_τ1 X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hQ hX hWosc hMbox hβ_bd hS₂_sub hMτ1 hτ1_bd hH_lt_R1 hQ0_bd
  have hU := hU_bd R₁ R₂ Q₁ Q₂ D₁ B S₂ D₁_supp Hfn β Q₀ M_box M_τ2 X_scale
    hD₁_1 hB hQ hX hMbox hβ_bd hS₂_Icc hD₁_supp_Icc hMτ2 hτ2_bd hH_le_only
  dsimp only at hcs1 hquad hMT hWd hWo hV hU
  refine hcs1.trans ?_
  set A1 := L_τ' * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
      (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
        6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2)
  set A2 := ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
      ((4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * L_τ')) *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 5 +
        (((R₂ - R₁ : ℕ) : ℝ) / L_τ') * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 4)
  set A3 := M_τ1 * X_scale ^ 3 * W_osc ^ 2 * (B : ℝ) ^ 2 *
      (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
      (2 * Real.log (R₂ : ℝ) + 6)
  set A4 := M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
      (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
      ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
       ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
       (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
         (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))
  set A5 := M_τ1 ^ 3 * X_scale ^ 3 * W_osc ^ 2 *
      (B : ℝ) ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) *
      (((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (R₂ : ℝ) + (R₂ : ℝ)) *
      (1 + Real.log (B : ℝ)) *
      (1 + Real.log ((3 * D₁ : ℕ) : ℝ)) *
      (2 * Real.log ((B * R₂ : ℕ) : ℝ) + 6)
  set A6 := M_τ2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
      (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ)
  set A7 := ((D₁ : ℝ) ^ 3 * (B : ℝ) ^ 6 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2) /
      (((Q₂ - Q₁ : ℕ) : ℝ) * X_scale ^ P)
  have hl1 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hl2 : 0 ≤ Real.log ((6 * D₁ * B : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
  have hl3 : 0 ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB))
  have hl4 : 0 ≤ Real.log (R₂ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ R₂ by omega))
  have hl5 : 0 ≤ Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ B ^ 4 * R₂ by
      exact Nat.mul_pos (pow_pos (by omega) 4) (by omega)))
  have hl6 : 0 ≤ Real.log ((3 * D₁ : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D₁ by omega))
  have hl7 : 0 ≤ Real.log ((B * R₂ : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ B * R₂ by exact Nat.mul_pos hB (by omega)))
  have hA1_nn : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA2_nn : 0 ≤ A2 := by dsimp [A2]; positivity
  have hA3_nn : 0 ≤ A3 := by dsimp [A3]; positivity
  have hA4_nn : 0 ≤ A4 := by dsimp [A4]; positivity
  have hA5_nn : 0 ≤ A5 := by dsimp [A5]; positivity
  have hA6_nn : 0 ≤ A6 := by dsimp [A6]; positivity
  have hA7_nn : 0 ≤ A7 := by dsimp [A7]; positivity
  have hMT' : _ ≤ M_box ^ 2 * (4 * A1 + 2 * A2) := hMT.trans (le_of_eq (by
    dsimp [A1, A2]; ring))
  have hWd' : _ ≤ C_Wd * M_box ^ 2 * A3 := hWd.trans (le_of_eq (by
    dsimp [A3]; ring))
  have hWo' : _ ≤ C_Wo * M_box ^ 2 * A4 := hWo.trans (le_of_eq (by
    dsimp [A4]; ring))
  have hV' : _ ≤ 2 * C_V * M_box ^ 2 * A5 :=
    (mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by
      dsimp [A5]; ring))
  have hU' : _ ≤ C_U * M_box ^ 2 * A6 := hU.trans (le_of_eq (by
    dsimp [A6]; ring))
  have hstep1 := hquad.trans (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add hMT' hWd') hWo') hV') hU') le_rfl)
  exact weighted_seven_outer_le (Nat.cast_nonneg D₁) (Nat.cast_nonneg _)
    hCWd hCWo hCV hCU hCP
    hA1_nn hA2_nn hA3_nn hA4_nn hA5_nn hA6_nn hA7_nn hstep1

end WeakChen17693
