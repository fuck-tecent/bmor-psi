import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.PrimeRoughExceptionalSieve

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/PrimeRoughReflectedChowla.lean
-/

open scoped BigOperators Classical

namespace ZArith

abbrev ReflectedTypeIIBilinear : Prop :=
  by
    classical
    exact ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A : ℝ, 0 < C_β → 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ b : ℕ → ℝ, (∀ r, |b r| ≤ L ^ C_β) →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
            C * (H : ℝ) / L ^ A

lemma card_filter_lt_rank_eq (S : Finset ℕ) :
    ∀ m : ℕ, m ≤ S.card → (S.filter (fun j => (S.filter (· < j)).card < m)).card = m := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro m hm
    by_cases hE : S = ∅
    · subst hE; simp at hm; subst hm; simp
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      set M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      set S' := S.erase M
      have hS'_ssub : S' ⊂ S := Finset.erase_ssubset hM_mem
      have hS'_card : S'.card + 1 = S.card := by
        have := Finset.card_erase_add_one hM_mem; omega
      have hrank_lt : ∀ j ∈ S', (S.filter (· < j)).card = (S'.filter (· < j)).card := by
        intro j hj
        have hj_mem : j ∈ S := Finset.mem_of_mem_erase hj
        have hj_lt_M : j < M := lt_of_le_of_ne (Finset.le_max' S j hj_mem) (Finset.ne_of_mem_erase hj)
        congr 1
        ext x
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, hxj⟩
          exact ⟨⟨by omega, hxS⟩, hxj⟩
        · rintro ⟨⟨_, hxS⟩, hxj⟩
          exact ⟨hxS, hxj⟩
      have hrank_M : (S.filter (· < M)).card = S'.card := by
        have hEq : S.filter (· < M) = S' := by
          ext x
          simp only [S', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hxS, hxlt⟩; exact ⟨ne_of_lt hxlt, hxS⟩
          · rintro ⟨hxne, hxS⟩
            exact ⟨hxS, lt_of_le_of_ne (Finset.le_max' S x hxS) hxne⟩
        rw [hEq]
      by_cases hfull : m = S.card
      · subst hfull
        have hEq : S.filter (fun j => (S.filter (· < j)).card < S.card) = S := by
          ext j
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hj
          have hss : S.filter (· < j) ⊂ S := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
            intro heq
            have : j ∈ S.filter (· < j) := heq.symm ▸ hj
            exact lt_irrefl j (Finset.mem_filter.mp this).2
          exact Finset.card_lt_card hss
        rw [hEq]
      · have hm_le' : m ≤ S'.card := by omega
        have hEq : S.filter (fun j => (S.filter (· < j)).card < m) =
            S'.filter (fun j => (S'.filter (· < j)).card < m) := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjS, hlt⟩
            have hj_ne_M : j ≠ M := by
              intro rfl; rw [hrank_M] at hlt; omega
            have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hj_ne_M, hjS⟩
            rw [hrank_lt j hjS'] at hlt
            exact ⟨hjS', hlt⟩
          · rintro ⟨hjS', hlt⟩
            have hjS : j ∈ S := Finset.mem_of_mem_erase hjS'
            rw [← hrank_lt j hjS'] at hlt
            exact ⟨hjS, hlt⟩
        rw [hEq]
        exact ih S' hS'_ssub m hm_le'

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_cases hsf : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      simp

private lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma powersetCard_card_le_pow {B m : ℕ} :
    (((Finset.range B).powersetCard m).card : ℝ) ≤ ((B : ℝ) + 1) ^ m := by
  rw [Finset.card_powersetCard, Finset.card_range]
  have h1 : B.choose m ≤ (B + 1) ^ m :=
    (Nat.choose_le_pow B m).trans (Nat.pow_le_pow_left (Nat.le_succ B) m)
  exact_mod_cast h1

private lemma reflected_bilinear_split_of_type_ii
    (hTypeII : ReflectedTypeIIBilinear)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C_T : ℝ, 0 < C_T ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      let hit := fun j n : ℕ =>
        ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
          p ∣ n
      let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
      ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
      ∀ S_b : Finset ℕ, S_b ⊆ Finset.Ioc M₂ (2 * M₂) →
      ∀ w : ℕ → ℝ, (∀ r ∈ S_b, |w r| ≤ 1) →
      ∀ isLiouville : Bool,
        |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
          ∑ r ∈ S_b.filter (fun r => m * r < H),
            (ArithmeticFunction.moebius m : ℝ) * w r *
              (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
               else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
          C_T * (H : ℝ) / L ^ (9 / 4 - ε) +
          (((S_b ×ˢ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
            (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card : ℝ) := by
  classical
  obtain ⟨k, hk, C_T, hCT_pos, H₁, hH₁4, hT2⟩ := hTypeII ε hε0 hε1 (1 : ℝ) (10 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨H₂, hH₂4, hThr⟩ := eventually_pr_bounds ε hε0 hε1 k hk
  refine ⟨k, hk, C_T, hCT_pos, max H₁ H₂, le_trans hH₁4 (le_max_left _ _), ?_⟩
  intro H hH hEven L B z W hit typ M₂ hM2_lo hM2_hi S_b hSb_sub w hw isLiouville
  have ht := hThr H ((le_max_right H₁ H₂).trans hH)
  have hT2H := hT2 H ((le_max_left H₁ H₂).trans hH) hEven
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hW2_ge2 : 2 ≤ W ^ 2 := by
    have hzW : z < ((W ^ 2 : ℕ) : ℝ) := ht.hz_lt_W2
    have h1 : (2 : ℝ) ≤ ((W ^ 2 : ℕ) : ℝ) := by
      have := Real.add_one_le_exp (L ^ ((3 : ℝ) / 4))
      have : 1 ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith [ht.hL100]) (by norm_num)
      linarith
    exact_mod_cast h1
  let b : ℕ → ℝ := fun r => if r ∈ S_b then w r else 0
  have hb_bd : ∀ r, |b r| ≤ L ^ (1 : ℝ) := by
    intro r
    dsimp only [b]
    rw [Real.rpow_one]
    split_ifs with hr
    · exact (hw r hr).trans (by linarith [ht.hL100])
    · simp; linarith
  have hSb_in_Ioo : S_b ⊆ Finset.Ioo (W ^ 2) H := by
    intro r hr
    rcases Finset.mem_Ioc.mp (hSb_sub hr) with ⟨h1, h2⟩
    refine Finset.mem_Ioo.mpr ⟨by omega, ?_⟩
    have : 4 * M₂ * 2 ≤ 4 * M₂ * W ^ 2 := Nat.mul_le_mul_left (4 * M₂) hW2_ge2
    omega
  set Rset := (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))
  let g : ℕ → ℝ := fun x =>
    if isLiouville then (ArithmeticFunction.liouville x : ℝ)
    else (ArithmeticFunction.moebius x : ℝ)
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by
    dsimp only [g]; split_ifs
    · exact abs_liouville_le_one x
    · exact abs_moebius_le_one x

  have hrew_b : (∑ m ∈ Rset, ∑ r ∈ S_b.filter (fun r => m * r < H),
      (ArithmeticFunction.moebius m : ℝ) * w r * g (H - m * r)) =
      ∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff hSb_in_Ioo ?_ ?_
    · intro r hr
      have hrnot : r ∉ S_b := (Finset.mem_sdiff.mp hr).2
      simp [b, hrnot]
    · intro r hr
      simp [b, hr]
  rw [hrew_b]

  have hsplit : (∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H),
      (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) =
      (∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ typ (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) +
      (∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ ¬ typ (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have h1 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H))
      (fun r => typ (H - m * r))
      (fun r => (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r))).symm
    simpa only [Finset.filter_filter] using h1

  let pat : Finset ℕ → ℕ → Prop := fun J n =>
    let S := (Finset.range B).filter (fun j => hit j n)
    S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
  have htyp_eq : (∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ typ (H - m * r)),
      (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)) =
      ∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    have hpart : (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ typ (H - m * r)) =
        ((Finset.range B).powersetCard (3 * k)).biUnion (fun J =>
          (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r))) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hrIoo, hmr, htyp⟩
        set S := (Finset.range B).filter (fun j => hit j (H - m * r))
        set J := S.filter (fun j => (S.filter (· < j)).card < 3 * k)
        refine ⟨J, ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_⟩, hrIoo, hmr, rfl⟩
        exact card_filter_lt_rank_eq S (3 * k) htyp
      · rintro ⟨J, ⟨_, hJcard⟩, hrIoo, hmr, hpat⟩
        refine ⟨hrIoo, hmr, ?_⟩
        dsimp only [typ]
        set S := (Finset.range B).filter (fun j => hit j (H - m * r))
        have hsub : J ⊆ S := hpat ▸ Finset.filter_subset _ _
        have hle := Finset.card_le_card hsub
        omega
    have hdisj : Set.PairwiseDisjoint (((Finset.range B).powersetCard (3 * k)) : Set (Finset ℕ))
        (fun J => (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r))) := by
      intro J₁ _ J₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      exact hne ((Finset.mem_filter.mp hr1).2.2.symm.trans (Finset.mem_filter.mp hr2).2.2)
    rw [hpart, Finset.sum_biUnion hdisj]
  have htyp_bd : |∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ typ (H - m * r)),
      (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤ C_T * (H : ℝ) / L ^ (9 / 4 - ε) := by
    rw [htyp_eq]
    have hsum1 : |∑ J ∈ (Finset.range B).powersetCard (3 * k),
        ∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ pat J (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
        ∑ J ∈ (Finset.range B).powersetCard (3 * k), C_T * (H : ℝ) / L ^ (10 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ => ?_)
      exact hT2H J hJ b hb_bd isLiouville
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcardJ : (((Finset.range B).powersetCard (3 * k)).card : ℝ) ≤ L ^ (ε / 8) := by
      have h1 : (((Finset.range B).powersetCard (3 * k)).card : ℝ) ≤ ((B : ℝ) + 1) ^ (3 * k) :=
        powersetCard_card_le_pow
      have hk1 : (1 : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * k)
      have h2 : ((B : ℝ) + 1) ^ (3 * k) ≤ (3 * (k : ℝ)) * ((B : ℝ) + 1) ^ (3 * k) :=
        le_mul_of_one_le_left (by positivity) hk1
      exact (h1.trans h2).trans ht.hsub_cnt
    have hpow_cmp : L ^ (ε / 8) * (C_T * (H : ℝ) / L ^ (10 : ℝ)) ≤ C_T * (H : ℝ) / L ^ (9 / 4 - ε) := by
      have hmul : L ^ (ε / 8) * L ^ (9 / 4 - ε) ≤ L ^ (10 : ℝ) := by
        rw [← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by linarith)
      have hp1 : 0 < L ^ (10 : ℝ) := Real.rpow_pos_of_pos hLpos _
      have hp2 : 0 < L ^ (9 / 4 - ε) := Real.rpow_pos_of_pos hLpos _
      rw [mul_div_assoc', div_le_div_iff₀ hp1 hp2]
      have hnn : 0 ≤ C_T * (H : ℝ) := by positivity
      calc
        L ^ (ε / 8) * (C_T * (H : ℝ)) * L ^ (9 / 4 - ε)
            = (C_T * (H : ℝ)) * (L ^ (ε / 8) * L ^ (9 / 4 - ε)) := by ring
        _ ≤ (C_T * (H : ℝ)) * L ^ (10 : ℝ) := mul_le_mul_of_nonneg_left hmul hnn
    exact hsum1.trans ((mul_le_mul_of_nonneg_right hcardJ (by positivity)).trans hpow_cmp)

  have hexc_bd : |∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ ¬ typ (H - m * r)),
      (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
      (((S_b ×ˢ Rset).filter (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card : ℝ) := by
    have h1 : |∑ m ∈ Rset, ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ ¬ typ (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| ≤
        ∑ m ∈ Rset, ∑ r ∈ S_b.filter (fun r => m * r < H ∧ ¬ typ (H - m * r)), (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      have heqS : (∑ r ∈ Finset.Ioo (W ^ 2) H,
          if m * r < H ∧ ¬ typ (H - m * r) then
            |(ArithmeticFunction.moebius m : ℝ) * b r * g (H - m * r)| else 0) =
          ∑ r ∈ S_b, if m * r < H ∧ ¬ typ (H - m * r) then
            |(ArithmeticFunction.moebius m : ℝ) * w r * g (H - m * r)| else 0 := by
        symm
        refine Finset.sum_subset_zero_on_sdiff hSb_in_Ioo ?_ ?_
        · intro r hr
          have hrnot : r ∉ S_b := (Finset.mem_sdiff.mp hr).2
          simp [b, hrnot]
        · intro r hr
          simp [b, hr]
      rw [heqS]
      apply Finset.sum_le_sum
      intro r hr
      split_ifs
      · have hm1 := abs_moebius_le_one m
        have hw1 := hw r hr
        have hg1 := hg_bd (H - m * r)
        rw [abs_mul, abs_mul]
        calc
          |(ArithmeticFunction.moebius m : ℝ)| * |w r| * |g (H - m * r)|
              ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hm1 hw1 (abs_nonneg _) (by norm_num)) hg1 (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      · rfl
    have hcard_eq' : (∑ m ∈ Rset, ∑ r ∈ S_b.filter (fun r => m * r < H ∧ ¬ typ (H - m * r)), (1 : ℝ)) =
        (((S_b ×ˢ Rset).filter (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card : ℝ) := by
      have h1' : (∑ m ∈ Rset, ∑ r ∈ S_b.filter (fun r => m * r < H ∧ ¬ typ (H - m * r)), (1 : ℝ)) =
          ∑ r ∈ S_b, ∑ m ∈ Rset, if m * r < H ∧ ¬ typ (H - m * r) then (1 : ℝ) else 0 := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [h1']
      have hnat : ((S_b ×ˢ Rset).filter (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card =
          ∑ r ∈ S_b, ∑ m ∈ Rset, if m * r < H ∧ ¬ typ (H - m * r) then 1 else 0 := by
        rw [Finset.card_filter, Finset.sum_product]
      rw [hnat, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
    exact h1.trans_eq hcard_eq'
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add htyp_bd hexc_bd)

theorem prime_rough_reflected_chowla_of_type_ii
    (hTypeII : ReflectedTypeIIBilinear) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ p ∈ ((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime).filter (fun p => m * p < H),
              (ArithmeticFunction.moebius m : ℝ) *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * p) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * p) : ℝ))| ≤
            C * (H : ℝ) / L ^ (9 / 4 - ε) := by
  classical
  intro ε hε0 hε1
  obtain ⟨k, hk, C_T, hCT_pos, H₁, hH₁4, hSplit⟩ := reflected_bilinear_split_of_type_ii hTypeII ε hε0 hε1
  obtain ⟨C_E, hCE_pos, H₂, hH₂4, hExc⟩ := prime_rough_exceptional_bound ε hε0 hε1 k hk
  refine ⟨C_T + C_E, by positivity, max H₁ H₂, le_trans hH₁4 (le_max_left _ _), ?_⟩
  intro H hH hEven L z W M₂ hM2_lo hM2_hi isLiouville
  have h1 := hSplit H ((le_max_left H₁ H₂).trans hH) hEven M₂ hM2_lo hM2_hi
    ((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime) (Finset.filter_subset _ _)
    (fun _ => 1) (fun _ _ => by norm_num) isLiouville
  have h2 := hExc H ((le_max_right H₁ H₂).trans hH) hEven M₂ hM2_lo hM2_hi
  simp only [mul_one] at h1
  calc
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ p ∈ ((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime).filter (fun p => m * p < H),
          (ArithmeticFunction.moebius m : ℝ) *
            (if isLiouville then (ArithmeticFunction.liouville (H - m * p) : ℝ)
             else (ArithmeticFunction.moebius (H - m * p) : ℝ))|
        ≤ C_T * (H : ℝ) / L ^ (9 / 4 - ε) + C_E * (H : ℝ) / L ^ (9 / 4 - ε) := by linarith
    _ = (C_T + C_E) * (H : ℝ) / L ^ (9 / 4 - ε) := by ring

theorem rough_rough_reflected_chowla_of_type_ii
    (hTypeII : ReflectedTypeIIBilinear) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ ((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).filter (fun r => m * r < H),
              (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
                 else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
            C * (H : ℝ) / L ^ (2 - ε) := by
  classical
  intro ε hε0 hε1
  obtain ⟨k, hk, C_T, hCT_pos, H₁, hH₁4, hSplit⟩ := reflected_bilinear_split_of_type_ii hTypeII ε hε0 hε1
  obtain ⟨C_E, hCE_pos, H₂, hH₂4, hExc⟩ := rough_rough_exceptional_bound ε hε0 hε1 k hk
  obtain ⟨H₃, hH₃4, hThr⟩ := eventually_pr_bounds ε hε0 hε1 k hk
  refine ⟨C_T + C_E, by positivity, max H₁ (max H₂ H₃), le_trans hH₁4 (le_max_left _ _), ?_⟩
  intro H hH hEven L z W M₂ hM2_lo hM2_hi isLiouville
  have ht := hThr H ((le_max_right H₂ H₃).trans ((le_max_right H₁ _).trans hH))
  have hLpos : 0 < L := by linarith [ht.hL100]
  have h1 := hSplit H ((le_max_left H₁ _).trans hH) hEven M₂ hM2_lo hM2_hi
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ)))
    (Finset.filter_subset _ _)
    (fun r => (ArithmeticFunction.moebius r : ℝ))
    (fun r _ => abs_moebius_le_one r) isLiouville
  have h2 := hExc H ((le_max_left H₂ H₃).trans ((le_max_right H₁ _).trans hH)) hEven M₂ hM2_lo hM2_hi
  have hpow : C_T * (H : ℝ) / L ^ (9 / 4 - ε) ≤ C_T * (H : ℝ) / L ^ (2 - ε) := by
    refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) ?_
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num)
  calc
    |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
        ∑ r ∈ ((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).filter (fun r => m * r < H),
          (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
            (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
             else (ArithmeticFunction.moebius (H - m * r) : ℝ))|
        ≤ C_T * (H : ℝ) / L ^ (2 - ε) + C_E * (H : ℝ) / L ^ (2 - ε) := by linarith
    _ = (C_T + C_E) * (H : ℝ) / L ^ (2 - ε) := by ring

theorem sequential_et_decomp (E T : ℕ → ℝ) (hET : ∀ i, E i + T i = 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, (∏ i ∈ Finset.range j, E i) * T j) + (∏ i ∈ Finset.range k, E i) = 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hstep : (∏ i ∈ Finset.range n, E i) * T n + (∏ i ∈ Finset.range n, E i) * E n =
        (∏ i ∈ Finset.range n, E i) * (E n + T n) := by ring
    rw [add_assoc, hstep, hET n, mul_one]
    exact ih

end ZArith
