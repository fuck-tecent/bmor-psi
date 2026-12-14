import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicDefsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPrimeGrossenFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIFejerProfileFI

/-!
# Core Helpers for 2-Adic Dispersion Split (FI 1998)

Provides three self-contained building blocks for `TypeII2AdicSplitFI`:
1. `tail_fiOddInnerSum_bound_FI`: bounds the low-angle (`b^2 < δ_ang √n`) and high-2-adic
   (`2^(K_2 + 1) ∣ b`) tail of `fiOddInnerSum` by `(1 / 8) * x^(3/4) / (log x)^20`.
2. Exact 2-adic character orthogonality modulo `qTwoAdic k = (8 * 4^k : GaussianInt)`:
   computes `gPhi (qTwoAdic k) = 32 * 16^k`, `card (twoAdicClassSet k) = 4 * 4^k`, and
   expands `1_{Im(u) % (8 * 4^k) = 4^k}` into `1 / (8 * 4^k)` plus nontrivial `GaussianChar (qTwoAdic k)`.
3. Narrow-ramp `2π`-periodic angular profile `rampProfile2Pi δ ε` (bounded by `δ^(-1/2)`,
   `(δ^(-1/2) / ε)`-Lipschitz, supported on `(arcsin δ, π/2) mod 2π`) and exact 4-unit collapse
   `sum_gBoxAll_primitive_grossenM_collapse` for arbitrary `GaussianChar q` and `m : ℤ`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Odd-Modulus `rho` Upper Bound and Tail Bound for `fiOddInnerSum` -/

private lemma rho_prime_pow_le_succ {p k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hk : 1 ≤ k) :
    rho (p ^ (k + 1)) ≤ rho (p ^ k) := by
  unfold rho
  refine Finset.card_le_card_of_injOn (fun x => x % p ^ k) ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx ⊢
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    refine ⟨Nat.mod_lt x hpk_pos, ?_⟩
    have hdvd1 : p ^ (k + 1) ∣ x ^ 2 + 1 := Nat.dvd_of_mod_eq_zero hx.2
    have hdvd2 : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [pow_succ]⟩
    have hdvd3 : p ^ k ∣ x ^ 2 + 1 := dvd_trans hdvd2 hdvd1
    rw [← Nat.dvd_iff_mod_eq_zero]
    have hmod : ((x % p ^ k) ^ 2 + 1) % p ^ k = (x ^ 2 + 1) % p ^ k := by
      simp [Nat.add_mod, Nat.pow_mod]
    exact Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd hdvd3))
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    have hpk_dvd_sub : (p ^ k : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
      have h1 : (y : ℤ) % (p ^ k : ℤ) = (x : ℤ) % (p ^ k : ℤ) := by
        exact_mod_cast hxy.symm
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    have hpk1_dvd_diff : (p ^ (k + 1) : ℤ) ∣ ((y : ℤ) - (x : ℤ)) * ((y : ℤ) + (x : ℤ)) := by
      have hx_dvd : (p ^ (k + 1) : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by
        exact_mod_cast Nat.dvd_of_mod_eq_zero hx.2
      have hy_dvd : (p ^ (k + 1) : ℤ) ∣ (y : ℤ) ^ 2 + 1 := by
        exact_mod_cast Nat.dvd_of_mod_eq_zero hy.2
      have hdiff : ((y : ℤ) - (x : ℤ)) * ((y : ℤ) + (x : ℤ)) = ((y : ℤ) ^ 2 + 1) - ((x : ℤ) ^ 2 + 1) := by ring
      rw [hdiff]
      exact dvd_sub hy_dvd hx_dvd
    rcases hpk_dvd_sub with ⟨t, ht⟩
    have hp_dvd_t : (p : ℤ) ∣ t := by
      have hmul : (p ^ k : ℤ) * (p : ℤ) ∣ (p ^ k : ℤ) * (t * ((y : ℤ) + (x : ℤ))) := by
        have h1 : (p ^ (k + 1) : ℤ) = (p ^ k : ℤ) * (p : ℤ) := by rw [pow_succ]
        rw [← h1, ← mul_assoc, ← ht]
        exact hpk1_dvd_diff
      have hpk_ne : (p ^ k : ℤ) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
      have hp_dvd_prod : (p : ℤ) ∣ t * ((y : ℤ) + (x : ℤ)) :=
        (mul_dvd_mul_iff_left hpk_ne).mp hmul
      have hp_not_dvd_sum : ¬ ((p : ℤ) ∣ (y : ℤ) + (x : ℤ)) := by
        intro hdvd_sum
        have hp_dvd_pk : (p : ℤ) ∣ (p ^ k : ℤ) := by
          have : k = 1 + (k - 1) := by omega
          conv_rhs => rw [this, pow_add, pow_one]
          exact dvd_mul_right _ _
        have hp_dvd_sub : (p : ℤ) ∣ (y : ℤ) - (x : ℤ) := dvd_trans hp_dvd_pk ⟨t, ht⟩
        have hp_dvd_2x : (p : ℤ) ∣ 2 * (x : ℤ) := by
          have : 2 * (x : ℤ) = ((y : ℤ) + (x : ℤ)) - ((y : ℤ) - (x : ℤ)) := by ring
          rw [this]; exact dvd_sub hdvd_sum hp_dvd_sub
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp_not2 : ¬ ((p : ℤ) ∣ 2) := by
          intro h2
          have h2n : p ∣ 2 := by exact_mod_cast h2
          rcases hp_odd with ⟨m, hm⟩
          have hp2 : 2 ≤ p := hp.two_le
          have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2n
          omega
        have hp_dvd_x : (p : ℤ) ∣ (x : ℤ) := (hpZ.dvd_or_dvd hp_dvd_2x).resolve_left hp_not2
        have hp_dvd_x21 : (p : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by
          have h1 : (p : ℤ) ∣ (p ^ (k + 1) : ℤ) := dvd_trans hp_dvd_pk ⟨p, by rw [pow_succ]⟩
          exact dvd_trans h1 (by exact_mod_cast Nat.dvd_of_mod_eq_zero hx.2)
        have hp_dvd_1 : (p : ℤ) ∣ 1 := by
          have : (1 : ℤ) = ((x : ℤ) ^ 2 + 1) - (x : ℤ) * (x : ℤ) := by ring
          rw [this]; exact dvd_sub hp_dvd_x21 (dvd_mul_of_dvd_left hp_dvd_x _)
        exact hpZ.not_isUnit (isUnit_of_dvd_one hp_dvd_1)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hpZ.dvd_or_dvd hp_dvd_prod).resolve_right hp_not_dvd_sum
    rcases hp_dvd_t with ⟨s, hs⟩
    have hpk1_dvd : (p ^ (k + 1) : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
      refine ⟨s, ?_⟩
      rw [ht, hs, pow_succ]; ring
    rcases hpk1_dvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      have hxlt : (x : ℤ) < (p ^ (k + 1) : ℤ) := by exact_mod_cast hx.1
      have hylt : (y : ℤ) < (p ^ (k + 1) : ℤ) := by exact_mod_cast hy.1
      nlinarith
    rw [hq0, mul_zero] at hq
    omega

private lemma rho_prime_pow_le_fiModelWeight {p k : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) (hk : 1 ≤ k) :
    rho (p ^ k) ≤ fiModelWeight (p ^ k) := by
  have hle_p : rho (p ^ k) ≤ rho p := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hk
    induction m with
    | zero => simp
    | succ m ih => exact (rho_prime_pow_le_succ hp hp_odd (by omega)).trans ih
  rw [fiModelWeight_prime_pow hp hk]
  rcases hp.eq_two_or_odd with h2 | hmod2
  · rcases hp_odd with ⟨t, ht⟩; omega
  · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · simp only [h1, ↓reduceIte]; rw [← rho_prime_eq_two hp h1]; exact hle_p
    · have hne : p % 4 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]; rw [← rho_prime_eq_zero hp h3]; exact hle_p

lemma rho_le_fiModelWeight_of_odd : ∀ d : ℕ, 1 ≤ d → Odd d → rho d ≤ fiModelWeight d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 hodd
    by_cases hd_eq1 : d = 1
    · subst hd_eq1; rw [rho_one, fiModelWeight_one]
    · set p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      set k := d.factorization p
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))
      set pk := p ^ k
      have hpk_dvd : pk ∣ d := Nat.ordProj_dvd d p
      set m := d / pk
      have hdm : d = pk * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hp_odd : Odd p := Odd.of_dvd_nat hodd hpd
      have hm_odd : Odd m := Odd.of_dvd_nat hodd ⟨pk, by rw [mul_comm]; exact hdm⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp h0
        rw [hm0, mul_zero] at hdm; omega
      have hpk_gt1 : 1 < pk := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < d := by
        calc m = 1 * m := (one_mul m).symm
          _ < pk * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = d := hdm.symm
      have hcop : Nat.Coprime pk m := by
        refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr ?_)
        intro hpm
        have hpk1_dvd : p ^ (k + 1) ∣ d := by
          rcases hpm with ⟨r, hr⟩
          exact ⟨r, by rw [hdm, hr, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1_dvd
        omega
      rw [hdm, rho_mul_of_coprime hcop, fiModelWeight_mul_of_coprime hcop]
      exact Nat.mul_le_mul (rho_prime_pow_le_fiModelWeight hp hp_odd hk1) (ih m hm_lt hm1 hm_odd)

private lemma sum_fiModelWeight_odd_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter Odd, fiModelWeight d ≤ 9 * N := by
  have heq : ∑ d ∈ (Finset.Icc 1 N).filter Odd, fiModelWeight d =
      ∑ d ∈ (Finset.Icc 1 N).filter Odd, (primPrimary d).card := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hdI, hodd⟩
    exact (card_primPrimary_eq_fiModelWeight d (Finset.mem_Icc.mp hdI).1 hodd).symm
  rw [heq, ← Finset.card_biUnion]
  · refine (Finset.card_le_card ?_).trans (card_gBoxPrimary_le (M₀ := 1) hN)
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨d, hd, hud⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hodd⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdN⟩
    rcases mem_primPrimary_iff.mp hud with ⟨hp, hpr, hnorm⟩
    have hu_odd : Odd u.norm := hnorm ▸ (by exact_mod_cast hodd)
    exact mem_gBoxPrimary_iff.mpr ⟨hp, hpr, hu_odd, by omega, by omega⟩
  · intro d₁ _ d₂ _ hne
    show Disjoint (primPrimary d₁) (primPrimary d₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 := (mem_primPrimary_iff.mp hu₁).2.2
    have h2 := (mem_primPrimary_iff.mp hu₂).2.2
    exact hne (by omega)

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma sum_rho_div_odd_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter Odd, (rho d : ℝ) / (d : ℝ) ≤ 30 * (Real.log (N : ℝ) + 1) := by
  set L := Nat.log 2 N
  have hcover : (Finset.Icc 1 N).filter Odd ⊆
      (Finset.range (L + 1)).biUnion (fun j => (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hodd⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdN⟩
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 d, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hdN)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩, hodd⟩
      have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
      omega
  have hsum_le : ∑ d ∈ (Finset.Icc 1 N).filter Odd, (rho d : ℝ) / (d : ℝ) ≤
      ∑ j ∈ Finset.range (L + 1),
        ∑ d ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd, (rho d : ℝ) / (d : ℝ) := by
    calc ∑ d ∈ (Finset.Icc 1 N).filter Odd, (rho d : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (Finset.range (L + 1)).biUnion
            (fun j => (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd), (rho d : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.range (L + 1),
            ∑ d ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd, (rho d : ℝ) / (d : ℝ) :=
          sum_biUnion_le_nonneg _ _ _ fun _ => by positivity
  have hblock : ∀ j ∈ Finset.range (L + 1),
      ∑ d ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd, (rho d : ℝ) / (d : ℝ) ≤ 18 := by
    intro j _
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    calc ∑ d ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd, (rho d : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd,
            (fiModelWeight d : ℝ) / (2 ^ j : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.mp hd with ⟨hdI, hodd⟩
          have hd_lo : 2 ^ j ≤ d := (Finset.mem_Icc.mp hdI).1
          have hd1 : 1 ≤ d := le_trans (Nat.one_le_two_pow) hd_lo
          have hrho : (rho d : ℝ) ≤ (fiModelWeight d : ℝ) := by
            exact_mod_cast rho_le_fiModelWeight_of_odd d hd1 hodd
          calc (rho d : ℝ) / (d : ℝ)
              ≤ (fiModelWeight d : ℝ) / (d : ℝ) :=
                div_le_div_of_nonneg_right hrho (Nat.cast_nonneg d)
            _ ≤ (fiModelWeight d : ℝ) / (2 ^ j : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2j_pos (by exact_mod_cast hd_lo)
      _ = (∑ d ∈ (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter Odd, (fiModelWeight d : ℝ)) / (2 ^ j : ℝ) := by
          rw [Finset.sum_div]
      _ ≤ (∑ d ∈ (Finset.Icc 1 (2 ^ (j + 1))).filter Odd, (fiModelWeight d : ℝ)) / (2 ^ j : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ h2j_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdI, hodd⟩
          rcases Finset.mem_Icc.mp hdI with ⟨hlo, hhi⟩
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hodd⟩
      _ ≤ (9 * (2 ^ (j + 1) : ℝ)) / (2 ^ j : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ h2j_pos.le
          have hbd := sum_fiModelWeight_odd_le (2 ^ (j + 1)) Nat.one_le_two_pow
          exact_mod_cast hbd
      _ = 18 := by rw [pow_succ]; field_simp [h2j_pos.ne']; ring
  have hL_le : (L : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
  have hlog2_ge : (3 : ℝ) / 5 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h18_le : 18 * ((L : ℝ) + 1) ≤ 30 * (Real.log (N : ℝ) + 1) := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have hdiv : Real.log (N : ℝ) / Real.log 2 ≤ (5 / 3) * Real.log (N : ℝ) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith
    linarith
  calc ∑ d ∈ (Finset.Icc 1 N).filter Odd, (rho d : ℝ) / (d : ℝ)
      ≤ ∑ _j ∈ Finset.range (L + 1), (18 : ℝ) := hsum_le.trans (Finset.sum_le_sum hblock)
    _ = 18 * ((L : ℝ) + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 30 * (Real.log (N : ℝ) + 1) := h18_le

private lemma exists_two_pow_mul_odd : ∀ b : ℕ, 1 ≤ b → ∃ v b₀ : ℕ, Odd b₀ ∧ b = 2 ^ v * b₀ := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb1
    rcases Nat.even_or_odd b with ⟨t, ht⟩ | hodd
    · have ht1 : 1 ≤ t := by omega
      have ht_lt : t < b := by omega
      obtain ⟨v, b₀, hb₀, hteq⟩ := ih t ht_lt ht1
      refine ⟨v + 1, b₀, hb₀, ?_⟩
      rw [ht, hteq, pow_succ]; ring
    · exact ⟨0, b, hodd, by simp⟩

/-- **Tail Bound for the 2-Adic + Low-Angle Truncation of `fiOddInnerSum`**:
bounds the contribution of pairs with `b^2 < (log x)^(-44) √n` or `2^(K_2 + 1) ∣ b`
by `(1 / 8) * x^(3/4) / (log x)^20`. -/
theorem tail_fiOddInnerSum_bound_FI :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_tail : ℝ, 16 ≤ X_tail ∧
        ∀ x : ℝ, X_tail ≤ x →
          ∀ (D₀ D₁ M₀ M₁ : ℕ) (α β : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
            (∀ m, |β m| ≤ 1) →
            |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
                (fiOddInnerSum D₀ D₁ α w -
                 ∑ k ∈ Finset.range (twoAdicCutoffK x + 1),
                   fiOddInnerSumK k (1 / (Real.log x) ^ 44) D₀ D₁ α w)| ≤
              (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by
  intro δ hδ_pos _hδ_le
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x ∧ (1500 : ℝ) ≤ Real.log x := by
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1500 : ℝ))] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨X_raw, hX_raw⟩ := hev.exists_forall_of_atTop
  refine ⟨max 16 X_raw, le_max_left _ _, fun x hx D₀ D₁ M₀ M₁ α β hD₀_fl hD₀₁ _hD₁_2 hD₁_hi
    hM₀ hM₀₁ _hM₁_2 hDM hα hβ => ?_⟩
  obtain ⟨hx16, hL1500⟩ := hX_raw x (le_trans (le_max_right 16 X_raw) hx)
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL_pos : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  obtain ⟨δ_ang, hδ_eq⟩ : ∃ d : ℝ, d = 1 / (Real.log x) ^ 44 := ⟨_, rfl⟩
  set K₂ : ℕ := twoAdicCutoffK x
  have hD₀_ge1 : 1 ≤ D₀ := by
    have hxpow : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := Real.one_le_rpow hx1.le (by positivity)
    have hfl : 1 ≤ ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ := Nat.le_floor hxpow
    omega
  have hD₁_ge1 : 1 ≤ D₁ := le_trans hD₀_ge1 hD₀₁
  have hD₁_le_sqrt : (D₁ : ℝ) ≤ Real.sqrt x := by
    have h1 : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (by exact_mod_cast hD₁_hi : (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.rpow_nonneg hx_pos.le _))
    have h2 : x ^ ((1 : ℝ) / 2 - δ) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    rw [← Real.sqrt_eq_rpow] at h2
    exact h1.trans h2
  -- Rewrite inner difference as sum over tail pairs
  let TailOf (w : GaussianInt) : Finset GaussianInt :=
    (gBoxAll D₀ D₁).filter (fun z => IsFIPair w z ∧ ∀ k ≤ K₂, ¬ IsFIPairK k δ_ang w z)
  have hinner_diff : ∀ w : GaussianInt,
      fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w =
      ∑ z ∈ TailOf w, α z.norm.toNat := by
    intro w
    let S := (gBoxAll D₀ D₁).filter (fun z => IsFIPair w z)
    let U := (Finset.range (K₂ + 1)).biUnion (fun k => (gBoxAll D₀ D₁).filter (fun z => IsFIPairK k δ_ang w z))
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K₂ + 1)) : Set ℕ)
        (fun k => (gBoxAll D₀ D₁).filter (fun z => IsFIPairK k δ_ang w z)) := by
      intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      exact isFIPairK_disjoint hne (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2
    have hsumU : ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w =
        ∑ z ∈ U, α z.norm.toNat := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold fiOddInnerSumK
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp
    have hU_sub_S : U ⊆ S := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨k, _, hzk⟩
      rcases Finset.mem_filter.mp hzk with ⟨hzb, hpairk⟩
      exact Finset.mem_filter.mpr ⟨hzb, hpairk.1⟩
    have hS_sdiff : S \ U = TailOf w := by
      ext z
      simp only [Finset.mem_sdiff, S, U, TailOf, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hzb, hfi⟩, hnot⟩
        refine ⟨hzb, hfi, fun k hk hpk => hnot ⟨k, by omega, hzb, hpk⟩⟩
      · rintro ⟨hzb, hfi, hall⟩
        refine ⟨⟨hzb, hfi⟩, ?_⟩
        rintro ⟨k, hk, _, hpk⟩
        exact hall k (by omega) hpk
    have hodd_eq : fiOddInnerSum D₀ D₁ α w = ∑ z ∈ S, α z.norm.toNat := by
      unfold fiOddInnerSum
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp [S]
    rw [hodd_eq, hsumU, ← hS_sdiff, sub_eq_iff_eq_add]
    exact (Finset.sum_sdiff hU_sub_S).symm
  -- Bound the bilinear tail by the cardinality of `TailSigma`
  let TailSigma := (gBoxPrimary M₀ M₁).sigma TailOf
  have hsum_le_card :
      |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
        (fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w)| ≤
      (TailSigma.card : ℝ) := by
    calc _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁, |β w.norm.toNat * (∑ z ∈ TailOf w, α z.norm.toNat)| := by
            simp_rw [hinner_diff]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ gBoxPrimary M₀ M₁, ((TailOf w).card : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [abs_mul]
            have h1 : |∑ z ∈ TailOf w, α z.norm.toNat| ≤ ((TailOf w).card : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun z _ => hα.bound _).trans (by simp))
            calc |β w.norm.toNat| * |∑ z ∈ TailOf w, α z.norm.toNat|
                ≤ 1 * ((TailOf w).card : ℝ) :=
                  mul_le_mul (hβ _) h1 (abs_nonneg _) zero_le_one
              _ = ((TailOf w).card : ℝ) := one_mul _
      _ = (TailSigma.card : ℝ) := by
            dsimp only [TailSigma]; rw [Finset.card_sigma, Nat.cast_sum]
  -- Define target triple finset `(b, d, a)` with `b ∈ BTail`, `d ∈ Icc 1 D₁ odd`, `a ∈ Icc 1 A`
  set A : ℕ := ⌊Real.sqrt x⌋₊
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  set B_small : ℕ := ⌊Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22⌋₊
  let BTail : Finset ℕ := (Finset.Icc 1 B).filter (fun b => b ≤ B_small ∨ 2 ^ (K₂ + 1) ∣ b)
  let TripleSet : Finset (ℕ × ℕ × ℕ) :=
    BTail.biUnion fun b =>
      ((Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d)).biUnion fun d =>
        ((Finset.Icc 1 A).filter (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (b ^ 2) ^ 2)).image
          (fun a => (b, d, a))
  have hcard_inj : TailSigma.card ≤ TripleSet.card := by
    refine Finset.card_le_card_of_injOn
      (fun q => (Nat.sqrt (q.1 * q.2).im.toNat, q.2.norm.toNat, (q.1 * q.2).re.toNat)) ?_ ?_
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hw, hz_f⟩
      rcases Finset.mem_filter.mp hz_f with ⟨hz, hfi, hnotK⟩
      rcases mem_gBoxPrimary_iff.mp hw with ⟨_, _, _, hw_lo, hw_hi⟩
      rcases mem_gBoxAll_iff.mp hz with ⟨_, hz_odd, hz_lo, hz_hi⟩
      rcases hfi with ⟨hre1, ⟨b, hb1, him_eq, hcop⟩, hodd_wz⟩
      have hsqrt_eq : Nat.sqrt (q.1 * q.2).im.toNat = b := by
        have : (q.1 * q.2).im.toNat = b * b := by
          rw [him_eq, sq]; exact_mod_cast Int.toNat_natCast (b * b)
        rw [this, Nat.sqrt_eq]
      set a : ℕ := (q.1 * q.2).re.toNat
      set d : ℕ := q.2.norm.toNat
      set m : ℕ := q.1.norm.toNat
      have ha_eq : (a : ℤ) = (q.1 * q.2).re := Int.toNat_of_nonneg (by omega)
      have hd_eq : (d : ℤ) = q.2.norm := Int.toNat_of_nonneg (gnorm_nonneg q.2)
      have hm_eq : (m : ℤ) = q.1.norm := Int.toNat_of_nonneg (gnorm_nonneg q.1)
      have hsum_eq : a ^ 2 + b ^ 4 = d * m := by
        have hZ : ((a ^ 2 + b ^ 4 : ℕ) : ℤ) = ((d * m : ℕ) : ℤ) := by
          push_cast
          rw [ha_eq, hd_eq, hm_eq]
          have h1 : (q.1 * q.2).norm = q.1.norm * q.2.norm := Zsqrtd.norm_mul q.1 q.2
          rw [gnorm_eq, him_eq] at h1
          nlinarith
        exact_mod_cast hZ
      have hdm_le : d * m ≤ ⌊x⌋₊ := by
        have hd_hi : d ≤ D₁ := by omega
        have hm_hi : m ≤ M₁ := by omega
        exact (Nat.mul_le_mul hd_hi hm_hi).trans hDM
      have hdm_le_x : ((d * m : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast hdm_le : ((d * m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
      have ha_le_A : a ≤ A := by
        refine Nat.le_floor ?_
        rw [Real.le_sqrt (Nat.cast_nonneg a) hx_pos.le]
        have : (a ^ 2 : ℕ) ≤ d * m := by omega
        have hR : ((a ^ 2 : ℕ) : ℝ) ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast this
        simpa [Nat.cast_pow] using hR.trans hdm_le_x
      have hb_le_B : b ≤ B := by
        refine Nat.le_floor ?_
        rw [Real.le_sqrt (Nat.cast_nonneg b) (Real.sqrt_nonneg x),
          Real.le_sqrt (by positivity) hx_pos.le]
        have : (b ^ 4 : ℕ) ≤ d * m := by omega
        have hR : ((b ^ 4 : ℕ) : ℝ) ≤ ((d * m : ℕ) : ℝ) := by exact_mod_cast this
        calc ((b : ℝ) ^ 2) ^ 2 = ((b ^ 4 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ x := hR.trans hdm_le_x
      have hd_odd : Odd d := by
        have : Odd (d : ℤ) := hd_eq ▸ hz_odd
        exact_mod_cast this
      have hd_dvd : d ∣ a ^ 2 + (b ^ 2) ^ 2 := ⟨m, by rw [show (b ^ 2) ^ 2 = b ^ 4 by ring, hsum_eq]⟩
      have hcop_bd : Nat.Coprime b d := by
        rw [Nat.coprime_comm]
        refine Nat.Coprime.coprime_dvd_left (dvd_refl d) ?_
        -- If `p ∣ d` and `p ∣ b`, then `p ∣ a^2 + b^4`, so `p ∣ a`, contradicting `Nat.Coprime a b`.
        refine Nat.coprime_of_dvd' fun p hp hpd hpb => ?_
        have hpa2 : p ∣ a ^ 2 := by
          have h1 : p ∣ a ^ 2 + b ^ 4 := dvd_trans hpd ⟨m, hsum_eq⟩
          have h2 : p ∣ b ^ 4 := dvd_pow hpb (by norm_num)
          exact (Nat.dvd_add_left h2).mp h1
        have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
        exact hcop ▸ Nat.dvd_gcd hpa hpb
      have hodd_nat : Odd (a ^ 2 + b ^ 4) := by
        have hZ : Odd (((a ^ 2 + b ^ 4 : ℕ) : ℤ)) := by
          have h1 : (((a ^ 2 + b ^ 4 : ℕ) : ℤ)) = (q.1 * q.2).norm := by
            push_cast; rw [ha_eq, gnorm_eq, him_eq]; ring
          rwa [h1]
        exact_mod_cast hZ
      have hpar : a % 2 = (1 - b % 2) % 2 := by
        rcases hodd_nat with ⟨t, ht⟩
        have ha2 : a ^ 2 % 2 = a % 2 := by
          rw [sq, Nat.mul_mod]; have := Nat.mod_lt a (by norm_num : 0 < 2); interval_cases (a % 2) <;> norm_num
        have hb2 : b ^ 2 % 2 = b % 2 := by
          rw [sq, Nat.mul_mod]; have := Nat.mod_lt b (by norm_num : 0 < 2); interval_cases (b % 2) <;> norm_num
        have hb4 : b ^ 4 % 2 = b % 2 := by
          rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, sq, Nat.mul_mod, hb2]
          have := Nat.mod_lt b (by norm_num : 0 < 2); interval_cases (b % 2) <;> norm_num
        omega
      have hb_tail : b ≤ B_small ∨ 2 ^ (K₂ + 1) ∣ b := by
        obtain ⟨v, b₀, hb₀, hbeq⟩ := exists_two_pow_mul_odd b hb1
        by_cases hv : v ≤ K₂
        · left
          have hnot_ang : ¬ (δ_ang * Real.sqrt ((q.1 * q.2).norm : ℝ) ≤ ((q.1 * q.2).im : ℝ)) := by
            intro hang
            apply hnotK v hv
            refine ⟨⟨hre1, ⟨b, hb1, him_eq, hcop⟩, hodd_wz⟩, hang, b₀, hb₀, ?_⟩
            rw [him_eq, hbeq]; push_cast
            have h24 : ((2 : ℤ) ^ v) ^ 2 = (4 : ℤ) ^ v := by
              rw [← pow_mul, mul_comm v 2, pow_mul]; norm_num
            rw [mul_pow, h24]
          push Not at hnot_ang
          have hnorm_le_x : ((q.1 * q.2).norm : ℝ) ≤ x := by
            have h1 : (q.1 * q.2).norm = ((d * m : ℕ) : ℤ) := by
              rw [Zsqrtd.norm_mul]; push_cast; rw [hd_eq, hm_eq]; ring
            rw [h1]; exact_mod_cast hdm_le_x
          have hb2_lt : (b : ℝ) ^ 2 < δ_ang * Real.sqrt x := by
            have him_R : ((q.1 * q.2).im : ℝ) = (b : ℝ) ^ 2 := by rw [him_eq]; push_cast; ring
            rw [him_R] at hnot_ang
            exact lt_of_lt_of_le hnot_ang (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt hnorm_le_x) (by rw [hδ_eq]; positivity))
          refine Nat.le_floor ?_
          have hsq : (b : ℝ) ^ 2 ≤ (Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg x),
              show ((Real.log x) ^ 22) ^ 2 = (Real.log x) ^ 44 by ring, ← one_div_mul_eq_div, ← hδ_eq]
            exact hb2_lt.le
          have hnn : 0 ≤ Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) b]
        · right
          have hge : K₂ + 1 ≤ v := by omega
          have hpow : 2 ^ v = 2 ^ (K₂ + 1) * 2 ^ (v - (K₂ + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          exact ⟨2 ^ (v - (K₂ + 1)) * b₀, by rw [hbeq, hpow]; ring⟩
      dsimp only
      rw [hsqrt_eq]
      refine Finset.mem_coe.mpr ?_
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le_B⟩, hb_tail⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hd_odd, hcop_bd⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_le_A⟩, hpar, hd_dvd⟩, rfl⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, TailSigma, TailOf, Finset.mem_sigma, Finset.mem_filter] at hq₁ hq₂
      rcases hq₁ with ⟨hw₁, hz₁, hfi₁, _⟩
      rcases hq₂ with ⟨hw₂, hz₂, hfi₂, _⟩
      rcases mem_gBoxPrimary_iff.mp hw₁ with ⟨hprim₁, _, _, hw₁_lo, _⟩
      rcases mem_gBoxPrimary_iff.mp hw₂ with ⟨hprim₂, _, _, hw₂_lo, _⟩
      rcases mem_gBoxAll_iff.mp hz₁ with ⟨_, _, hz₁_lo, _⟩
      rcases mem_gBoxAll_iff.mp hz₂ with ⟨_, _, hz₂_lo, _⟩
      rcases hfi₁ with ⟨hre₁, ⟨b₁, hb₁, him₁, hcop₁⟩, hodd₁⟩
      rcases hfi₂ with ⟨hre₂, ⟨b₂, hb₂, him₂, hcop₂⟩, hodd₂⟩
      have hb_eq : b₁ = b₂ := by
        have h := congrArg Prod.fst heq
        dsimp only at h
        have hs1 : Nat.sqrt (q₁.1 * q₁.2).im.toNat = b₁ := by
          have : (q₁.1 * q₁.2).im.toNat = b₁ * b₁ := by rw [him₁, sq]; exact_mod_cast Int.toNat_natCast (b₁ * b₁)
          rw [this, Nat.sqrt_eq]
        have hs2 : Nat.sqrt (q₂.1 * q₂.2).im.toNat = b₂ := by
          have : (q₂.1 * q₂.2).im.toNat = b₂ * b₂ := by rw [him₂, sq]; exact_mod_cast Int.toNat_natCast (b₂ * b₂)
          rw [this, Nat.sqrt_eq]
        omega
      have hd_eq : q₁.2.norm = q₂.2.norm := by
        have h := congrArg (fun p => p.2.1) heq
        dsimp only at h
        have h1 := gnorm_nonneg q₁.2
        have h2 := gnorm_nonneg q₂.2
        omega
      have hre_eq : (q₁.1 * q₁.2).re = (q₂.1 * q₂.2).re := by
        have h := congrArg (fun p => p.2.2) heq
        dsimp only at h
        omega
      have hprod_eq : q₁.1 * q₁.2 = q₂.1 * q₂.2 := by
        ext
        · exact hre_eq
        · rw [him₁, him₂, hb_eq]
      have hnorm_w : q₁.1.norm = q₂.1.norm := by
        have h1 : q₁.1.norm * q₁.2.norm = q₂.1.norm * q₂.2.norm := by
          rw [← Zsqrtd.norm_mul, ← Zsqrtd.norm_mul, hprod_eq]
        rw [hd_eq] at h1
        have hz2_ne : q₂.2.norm ≠ 0 := by omega
        exact mul_right_cancel₀ hz2_ne h1
      set a := (q₁.1 * q₁.2).re.toNat
      have ha_Z : (a : ℤ) = (q₁.1 * q₁.2).re := Int.toNat_of_nonneg (by omega)
      have hα_eq : q₁.1 * q₁.2 = (⟨(a : ℤ), (b₁ : ℤ) ^ 2⟩ : GaussianInt) := by
        ext; exact ha_Z.symm; exact him₁
      have hodd_ab : Odd (a ^ 2 + b₁ ^ 4) := by
        have hZ : Odd (((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ)) := by
          have h1 : (((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ)) = (q₁.1 * q₁.2).norm := by
            rw [hα_eq, gnorm_eq]; push_cast; ring
          rwa [h1]
        exact_mod_cast hZ
      have hm_pos : 1 ≤ q₁.1.norm.toNat := by omega
      have hm_dvd : q₁.1.norm.toNat ∣ a ^ 2 + b₁ ^ 4 := by
        have hZ : (q₁.1.norm.toNat : ℤ) ∣ ((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg (gnorm_nonneg q₁.1)]
          have h1 : ((a ^ 2 + b₁ ^ 4 : ℕ) : ℤ) = q₁.1.norm * q₁.2.norm := by
            rw [← Zsqrtd.norm_mul, hα_eq, gnorm_eq]; push_cast; ring
          exact ⟨q₁.2.norm, h1⟩
        exact_mod_cast hZ
      obtain ⟨w₀, _, hw₀_uniq⟩ := gaussian_factorization_of_a2_plus_b4 hcop₁ hodd_ab hm_pos hm_dvd
      have hw₁_eq : q₁.1 = w₀ := hw₀_uniq q₁.1 ⟨hprim₁, ⟨q₁.2, hα_eq.symm⟩, by
        rw [Int.toNat_of_nonneg (gnorm_nonneg q₁.1)]⟩
      have hw₂_eq : q₂.1 = w₀ := hw₀_uniq q₂.1 ⟨hprim₂, ⟨q₂.2, by rw [← hα_eq, hprod_eq]⟩, by
        rw [← hnorm_w, Int.toNat_of_nonneg (gnorm_nonneg q₁.1)]⟩
      have h1_eq : q₁.1 = q₂.1 := hw₁_eq.trans hw₂_eq.symm
      have hw₁_ne : q₁.1 ≠ 0 := by intro h0; rw [h0, Zsqrtd.norm_zero] at hw₁_lo; omega
      have h2_eq : q₁.2 = q₂.2 := mul_left_cancel₀ hw₁_ne (by rwa [← h1_eq] at hprod_eq)
      exact Sigma.ext h1_eq (heq_of_eq h2_eq)
  -- Bound `TripleSet.card` via `abs_countParityCong_sub_main_le` and `sum_rho_div_odd_le`
  have hper_b : ∀ b ∈ BTail,
      (∑ d ∈ (Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d),
        (((Finset.Icc 1 A).filter (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (b ^ 2) ^ 2)).card : ℝ)) ≤
      45 * Real.sqrt x * (Real.log x + 1) := by
    intro b _
    have hD₁_le_x : (D₁ : ℝ) ≤ x := hD₁_le_sqrt.trans (by
      rw [Real.sqrt_le_left hx_pos.le]; nlinarith)
    calc _ ≤ ∑ d ∈ (Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d),
            ((3 / 2) * Real.sqrt x * ((rho d : ℝ) / (d : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.mp hd with ⟨hdI, hodd, hcop_bd⟩
          rcases Finset.mem_Icc.mp hdI with ⟨hd1, hd_hi⟩
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          have hcop_b2 : Nat.Coprime (b ^ 2) d := hcop_bd.pow_left 2
          have hcong := abs_countParityCong_sub_main_le (par := 1 - b % 2) (c := b ^ 2)
            (d := d) (M := A) (by omega) hodd hcop_b2
          have hA_le : (A : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
          have hd_le_sq : (d : ℝ) ≤ Real.sqrt x := (by exact_mod_cast hd_hi : (d : ℝ) ≤ (D₁ : ℝ)).trans hD₁_le_sqrt
          have hle_cnt : (countParityCong (1 - b % 2) (b ^ 2) d A : ℝ) ≤
              (rho d : ℝ) * (A : ℝ) / (2 * (d : ℝ)) + (rho d : ℝ) := by
            linarith [(abs_le.mp hcong).2]
          have h1 : (rho d : ℝ) * (A : ℝ) / (2 * (d : ℝ)) ≤ (1 / 2) * Real.sqrt x * ((rho d : ℝ) / (d : ℝ)) := by
            have hmul : (rho d : ℝ) * (A : ℝ) ≤ (rho d : ℝ) * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg _)
            calc (rho d : ℝ) * (A : ℝ) / (2 * (d : ℝ))
                ≤ (rho d : ℝ) * Real.sqrt x / (2 * (d : ℝ)) :=
                  div_le_div_of_nonneg_right hmul (by positivity)
              _ = (1 / 2) * Real.sqrt x * ((rho d : ℝ) / (d : ℝ)) := by ring
          have h2 : (rho d : ℝ) ≤ Real.sqrt x * ((rho d : ℝ) / (d : ℝ)) := by
            have : (1 : ℝ) ≤ Real.sqrt x / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_sq
            calc (rho d : ℝ) = (rho d : ℝ) * 1 := (mul_one _).symm
              _ ≤ (rho d : ℝ) * (Real.sqrt x / (d : ℝ)) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
              _ = Real.sqrt x * ((rho d : ℝ) / (d : ℝ)) := by ring
          change (countParityCong (1 - b % 2) (b ^ 2) d A : ℝ) ≤ _
          linarith
      _ = (3 / 2) * Real.sqrt x *
            ∑ d ∈ (Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d), (rho d : ℝ) / (d : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (3 / 2) * Real.sqrt x *
            ∑ d ∈ (Finset.Icc 1 D₁).filter Odd, (rho d : ℝ) / (d : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdI, hodd, _⟩
          exact Finset.mem_filter.mpr ⟨hdI, hodd⟩
      _ ≤ (3 / 2) * Real.sqrt x * (30 * (Real.log (D₁ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_rho_div_odd_le hD₁_ge1) (by positivity)
      _ ≤ (3 / 2) * Real.sqrt x * (30 * (Real.log x + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlog : Real.log (D₁ : ℝ) ≤ Real.log x :=
            Real.log_le_log (by exact_mod_cast hD₁_ge1) hD₁_le_x
          linarith
      _ = 45 * Real.sqrt x * (Real.log x + 1) := by ring
  -- Bound `BTail.card ≤ 2 * x^(1/4) / (log x)^22`
  have h2K_ge : (Real.log x) ^ 24 ≤ (2 ^ (K₂ + 1) : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK_ge : 24 * Real.log (Real.log x) / Real.log 2 ≤ (K₂ : ℝ) := Nat.le_ceil _
    have hexp : 24 * Real.log (Real.log x) ≤ ((K₂ + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : 24 * Real.log (Real.log x) ≤ (K₂ : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp hK_ge
      push_cast; linarith
    calc (Real.log x) ^ 24 = Real.exp (24 * Real.log (Real.log x)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL_pos]; push_cast; ring_nf
      _ ≤ Real.exp (((K₂ + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
      _ = (2 : ℝ) ^ ((K₂ + 1 : ℕ) : ℝ) := by rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      _ = (2 ^ (K₂ + 1) : ℝ) := by rw [Real.rpow_natCast]
  have hBTail_card : (BTail.card : ℝ) ≤ 2 * Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 := by
    let B1 := (Finset.Icc 1 B).filter (fun b => b ≤ B_small)
    let B2 := (Finset.Icc 1 B).filter (fun b => 2 ^ (K₂ + 1) ∣ b)
    have hsub : BTail ⊆ B1 ∪ B2 := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbI, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbI, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbI, h2⟩)
    have hB1 : (B1.card : ℝ) ≤ Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 := by
      have h1 : B1.card ≤ B_small := by
        calc B1.card ≤ (Finset.Icc 1 B_small).card := Finset.card_le_card fun b hb => by
              rcases Finset.mem_filter.mp hb with ⟨hbI, hle⟩
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hbI).1, hle⟩
          _ = B_small := by simp
      exact (by exact_mod_cast h1 : (B1.card : ℝ) ≤ (B_small : ℝ)).trans (Nat.floor_le (by positivity))
    have hB2 : (B2.card : ℝ) ≤ Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 := by
      set Q := 2 ^ (K₂ + 1)
      have hQ_pos : 0 < Q := pow_pos (by norm_num) _
      have h2card : B2.card ≤ B / Q := by
        calc B2.card ≤ (Finset.Icc 1 (B / Q)).card := by
              refine Finset.card_le_card_of_injOn (fun b => b / Q) ?_ ?_
              · intro b hb
                rcases Finset.mem_filter.mp hb with ⟨hbI, hdvd⟩
                rcases Finset.mem_Icc.mp hbI with ⟨hb1, hbB⟩
                rcases hdvd with ⟨t, rfl⟩
                have ht1 : 1 ≤ t := by
                  by_contra h0; push Not at h0
                  have : t = 0 := by omega
                  rw [this, mul_zero] at hb1; omega
                have hdiv : Q * t / Q = t := Nat.mul_div_right t hQ_pos
                dsimp only
                rw [hdiv]
                exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ht1, (Nat.le_div_iff_mul_le hQ_pos).mpr (by rw [mul_comm]; exact hbB)⟩)
              · intro b₁ hb₁ b₂ hb₂ heq
                dsimp only at heq
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp hb₁) with ⟨_, h1⟩
                rcases Finset.mem_filter.mp (Finset.mem_coe.mp hb₂) with ⟨_, h2⟩
                rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          _ = B / Q := by simp
      have hB_le : (B : ℝ) ≤ Real.sqrt (Real.sqrt x) := Nat.floor_le (Real.sqrt_nonneg _)
      have hdiv_le : ((B / Q : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) / (Q : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hQ_pos : (0 : ℝ) < (Q : ℝ))]
        have hnat : (B / Q) * Q ≤ B := Nat.div_mul_le_self B Q
        exact (by exact_mod_cast hnat : ((B / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (B : ℝ)).trans hB_le
      have hQ_ge22 : (Real.log x) ^ 22 ≤ (Q : ℝ) := by
        have h1 : (Real.log x) ^ 22 ≤ (Real.log x) ^ 24 := pow_le_pow_right₀ hL1 (by norm_num)
        exact h1.trans (by exact_mod_cast h2K_ge)
      calc (B2.card : ℝ) ≤ ((B / Q : ℕ) : ℝ) := by exact_mod_cast h2card
        _ ≤ Real.sqrt (Real.sqrt x) / (Q : ℝ) := hdiv_le
        _ ≤ Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hQ_ge22
    have hcu : (BTail.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
    have h2eq : Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 + Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 =
        2 * Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22 := by ring
    linarith [hcu, hB1, hB2, h2eq]
  -- Combine `hBTail_card` and `hper_b`
  have hTriple_le : (TripleSet.card : ℝ) ≤
      90 * (Real.log x + 1) / (Real.log x) ^ 22 * x ^ ((3 : ℝ) / 4) := by
    have hcard_le : (TripleSet.card : ℝ) ≤
        ∑ b ∈ BTail, ∑ d ∈ (Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d),
          (((Finset.Icc 1 A).filter (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (b ^ 2) ^ 2)).card : ℝ) := by
      have h1 : TripleSet.card ≤ ∑ b ∈ BTail,
          (((Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d)).biUnion fun d =>
            ((Finset.Icc 1 A).filter (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (b ^ 2) ^ 2)).image
              (fun a => (b, d, a))).card := Finset.card_biUnion_le
      have h2 : ∀ b ∈ BTail,
          (((Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d)).biUnion fun d =>
            ((Finset.Icc 1 A).filter (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (b ^ 2) ^ 2)).image
              (fun a => (b, d, a))).card ≤
          ∑ d ∈ (Finset.Icc 1 D₁).filter (fun d => Odd d ∧ Nat.Coprime b d),
            ((Finset.Icc 1 A).filter (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (b ^ 2) ^ 2)).card := by
        intro b _
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => Finset.card_image_le)
      exact_mod_cast h1.trans (Finset.sum_le_sum h2)
    have hx34 : Real.sqrt (Real.sqrt x) * Real.sqrt x = x ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; ring
    calc (TripleSet.card : ℝ)
        ≤ ∑ _b ∈ BTail, (45 * Real.sqrt x * (Real.log x + 1)) := hcard_le.trans (Finset.sum_le_sum hper_b)
      _ = (BTail.card : ℝ) * (45 * Real.sqrt x * (Real.log x + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.sqrt (Real.sqrt x) / (Real.log x) ^ 22) * (45 * Real.sqrt x * (Real.log x + 1)) :=
          mul_le_mul_of_nonneg_right hBTail_card (by positivity)
      _ = 90 * (Real.log x + 1) / (Real.log x) ^ 22 * (Real.sqrt (Real.sqrt x) * Real.sqrt x) := by ring
      _ = 90 * (Real.log x + 1) / (Real.log x) ^ 22 * x ^ ((3 : ℝ) / 4) := by rw [hx34]
  have hcoef : 90 * (Real.log x + 1) / (Real.log x) ^ 22 ≤ (1 / 8) / (Real.log x) ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL2 : 720 * (Real.log x + 1) ≤ (Real.log x) ^ 2 := by
      calc 720 * (Real.log x + 1) ≤ 1500 * Real.log x := by linarith
        _ ≤ Real.log x * Real.log x := mul_le_mul_of_nonneg_right hL1500 hL_pos.le
        _ = (Real.log x) ^ 2 := (sq _).symm
    calc 90 * (Real.log x + 1) * (Real.log x) ^ 20
        = (1 / 8) * ((720 * (Real.log x + 1)) * (Real.log x) ^ 20) := by ring
      _ ≤ (1 / 8) * ((Real.log x) ^ 2 * (Real.log x) ^ 20) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2 (by positivity)) (by norm_num)
      _ = 1 / 8 * (Real.log x) ^ 22 := by ring
  rw [← hδ_eq]
  calc |∑ w ∈ gBoxPrimary M₀ M₁, β w.norm.toNat *
          (fiOddInnerSum D₀ D₁ α w - ∑ k ∈ Finset.range (K₂ + 1), fiOddInnerSumK k δ_ang D₀ D₁ α w)|
      ≤ (TailSigma.card : ℝ) := hsum_le_card
    _ ≤ (TripleSet.card : ℝ) := by exact_mod_cast hcard_inj
    _ ≤ 90 * (Real.log x + 1) / (Real.log x) ^ 22 * x ^ ((3 : ℝ) / 4) := hTriple_le
    _ ≤ ((1 / 8) / (Real.log x) ^ 20) * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (1 / 8) * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 20) := by ring

/-! ### Section 2: Exact 2-Adic Character Orthogonality mod `qTwoAdic k = 8 * 4^k` -/

/-- The 2-adic rational integer modulus `8 * 4^k` in `ℤ[i]`. -/
def qTwoAdic (k : ℕ) : GaussianInt := ⟨(8 * 4 ^ k : ℤ), 0⟩

lemma qTwoAdic_ne_zero (k : ℕ) : qTwoAdic k ≠ 0 := by
  intro h
  have hre := congrArg Zsqrtd.re h
  dsimp [qTwoAdic] at hre
  have hpos : (0 : ℤ) < 8 * 4 ^ k := by positivity
  linarith

lemma gnorm_qTwoAdic (k : ℕ) : GaussianChen.gnorm (qTwoAdic k) = (8 * 4 ^ k) ^ 2 := by
  unfold GaussianChen.gnorm qTwoAdic
  rw [gnorm_eq]; dsimp only
  have h : (8 * (4 ^ k : ℤ)) ^ 2 + 0 ^ 2 = (((8 * 4 ^ k) ^ 2 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, Int.natAbs_natCast]

lemma qTwoAdic_dvd_iff (k : ℕ) (z : GaussianInt) :
    qTwoAdic k ∣ z ↔ (8 * (4 ^ k : ℤ)) ∣ z.re ∧ (8 * (4 ^ k : ℤ)) ∣ z.im := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨c.re, ?_⟩, ⟨c.im, ?_⟩⟩
    · have := congrArg Zsqrtd.re hc; rw [gmul_re] at this; dsimp [qTwoAdic] at this; linarith
    · have := congrArg Zsqrtd.im hc; rw [gmul_im] at this; dsimp [qTwoAdic] at this; linarith
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · rw [gmul_re]; dsimp [qTwoAdic]; linarith
    · rw [gmul_im]; dsimp [qTwoAdic]; linarith

lemma isCoprime_qTwoAdic_iff (k : ℕ) (u : GaussianInt) :
    IsCoprime u (qTwoAdic k) ↔ Odd u.norm := by
  have hq_pow : qTwoAdic k = (2 : GaussianInt) ^ (2 * k + 3) := by
    have hcast : ∀ n : ℕ, ((2 : GaussianInt) ^ n) = ⟨(2 ^ n : ℤ), 0⟩ := by
      intro n
      induction n with
      | zero => ext <;> simp
      | succ n ih =>
        rw [pow_succ, ih]
        ext <;> simp [pow_succ]
    rw [hcast]
    ext
    · dsimp [qTwoAdic]
      rw [pow_add, pow_mul]; norm_num; ring
    · rfl
  constructor
  · intro hcop
    by_contra hnot
    have hev : Even u.norm := Int.not_odd_iff_even.mp hnot
    have hpar : 2 ∣ u.re + u.im := by
      rcases hev with ⟨t, ht⟩
      rw [gnorm_eq] at ht
      have hsq : (u.re + u.im) ^ 2 = 2 * t + 2 * u.re * u.im := by nlinarith
      have h2sq : (2 : ℤ) ∣ (u.re + u.im) ^ 2 := ⟨t + u.re * u.im, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow h2sq
    have hpar2 : 2 ∣ u.im - u.re := by
      rcases hpar with ⟨s, hs⟩
      exact ⟨s - u.re, by linarith⟩
    rcases hpar with ⟨s₁, hs₁⟩
    rcases hpar2 with ⟨s₂, hs₂⟩
    have h1i_dvd_u : (⟨1, 1⟩ : GaussianInt) ∣ u := by
      refine ⟨⟨s₁, s₂⟩, ?_⟩
      ext
      · rw [gmul_re]; dsimp; linarith
      · rw [gmul_im]; dsimp; linarith
    have h1i_dvd_2 : (⟨1, 1⟩ : GaussianInt) ∣ (2 : GaussianInt) := ⟨⟨1, -1⟩, by ext <;> decide⟩
    have h1i_dvd_q : (⟨1, 1⟩ : GaussianInt) ∣ qTwoAdic k := by
      rw [hq_pow]
      exact dvd_trans h1i_dvd_2 (dvd_pow_self _ (by omega))
    rcases hcop with ⟨a, b, hab⟩
    have h1i_dvd_1 : (⟨1, 1⟩ : GaussianInt) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right h1i_dvd_u a) (dvd_mul_of_dvd_right h1i_dvd_q b)
    rcases h1i_dvd_1 with ⟨c, hc⟩
    have hnorm := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hnorm
    have h2n : (⟨1, 1⟩ : GaussianInt).norm = 2 := by rw [gnorm_eq]; norm_num
    rw [h2n] at hnorm
    omega
  · intro hodd
    rw [hq_pow]
    refine IsCoprime.pow_right ?_
    rcases hodd with ⟨t, ht⟩
    refine ⟨star u, ⟨-t, 0⟩, ?_⟩
    have hmul : star u * u = ⟨u.norm, 0⟩ := by
      ext
      · rw [gmul_re, gnorm_eq]; simp; ring
      · rw [gmul_im]; simp; ring
    rw [hmul]
    ext
    · change u.norm + ((-t) * 2 - 0 * 0) = 1; linarith
    · change 0 + ((-t) * 0 + 0 * 2) = 0; ring

/-- Explicit bijection `(Fin (8 * 4^k) × Fin (8 * 4^k)) ≃ GMod (qTwoAdic k)`. -/
noncomputable def gModTwoAdicEquiv (k : ℕ) :
    (Fin (8 * 4 ^ k) × Fin (8 * 4 ^ k)) ≃ GaussianChen.GMod (qTwoAdic k) := by
  let Q : ℕ := 8 * 4 ^ k
  have hQ_pos : 0 < Q := by positivity
  let f : Fin Q × Fin Q → GaussianChen.GMod (qTwoAdic k) :=
    fun p => GaussianChen.gModMk (qTwoAdic k) ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ heq
      have hdvd := (GaussianChen.gModMk_eq_iff.mp heq)
      rcases (qTwoAdic_dvd_iff k _).mp hdvd with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
      change (p₁.1.val : ℤ) - (p₂.1.val : ℤ) = (8 * (4 ^ k : ℤ)) * c₁ at hc₁
      change (p₁.2.val : ℤ) - (p₂.2.val : ℤ) = (8 * (4 ^ k : ℤ)) * c₂ at hc₂
      have h1lt : (p₁.1.val : ℤ) < (8 * (4 ^ k : ℤ)) := by exact_mod_cast p₁.1.isLt
      have h2lt : (p₂.1.val : ℤ) < (8 * (4 ^ k : ℤ)) := by exact_mod_cast p₂.1.isLt
      have h3lt : (p₁.2.val : ℤ) < (8 * (4 ^ k : ℤ)) := by exact_mod_cast p₁.2.isLt
      have h4lt : (p₂.2.val : ℤ) < (8 * (4 ^ k : ℤ)) := by exact_mod_cast p₂.2.isLt
      have hc10 : c₁ = 0 := by nlinarith
      have hc20 : c₂ = 0 := by nlinarith
      rw [hc10, mul_zero] at hc₁
      rw [hc20, mul_zero] at hc₂
      ext <;> omega
    · intro r
      obtain ⟨z, rfl⟩ := GaussianChen.gModMk_surjective (qTwoAdic k) r
      set QZ : ℤ := (8 * 4 ^ k : ℤ)
      have hQZ_pos : 0 < QZ := by positivity
      have hr1 : 0 ≤ z.re % QZ := Int.emod_nonneg z.re hQZ_pos.ne'
      have hr2 : z.re % QZ < QZ := Int.emod_lt_of_pos z.re hQZ_pos
      have hi1 : 0 ≤ z.im % QZ := Int.emod_nonneg z.im hQZ_pos.ne'
      have hi2 : z.im % QZ < QZ := Int.emod_lt_of_pos z.im hQZ_pos
      have hr_lt : (z.re % QZ).toNat < Q := by
        have h1 : (((z.re % QZ).toNat : ℤ)) < (Q : ℤ) := by
          rw [Int.toNat_of_nonneg hr1]; exact_mod_cast hr2
        exact_mod_cast h1
      have hi_lt : (z.im % QZ).toNat < Q := by
        have h1 : (((z.im % QZ).toNat : ℤ)) < (Q : ℤ) := by
          rw [Int.toNat_of_nonneg hi1]; exact_mod_cast hi2
        exact_mod_cast h1
      refine ⟨(⟨(z.re % QZ).toNat, hr_lt⟩, ⟨(z.im % QZ).toNat, hi_lt⟩), ?_⟩
      dsimp only [f]
      rw [GaussianChen.gModMk_eq_iff, qTwoAdic_dvd_iff]
      have hre_eq : (((z.re % QZ).toNat : ℤ)) = z.re % QZ := Int.toNat_of_nonneg hr1
      have him_eq : (((z.im % QZ).toNat : ℤ)) = z.im % QZ := Int.toNat_of_nonneg hi1
      constructor
      · change QZ ∣ (((z.re % QZ).toNat : ℤ)) - z.re
        rw [hre_eq]
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod z.re QZ))
      · change QZ ∣ (((z.im % QZ).toNat : ℤ)) - z.im
        rw [him_eq]
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod z.im QZ))
  exact Equiv.ofBijective f hbij

private lemma gModTwoAdicEquiv_apply (k : ℕ) (p : Fin (8 * 4 ^ k) × Fin (8 * 4 ^ k)) :
    gModTwoAdicEquiv k p = GaussianChen.gModMk (qTwoAdic k) ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ := rfl

private lemma card_fin_parity (m : ℕ) (par : ℕ) (hpar : par < 2) :
    ((Finset.univ : Finset (Fin (2 * m))).filter (fun x => x.val % 2 = par)).card = m := by
  have h1 : ((Finset.univ : Finset (Fin (2 * m))).filter (fun x => x.val % 2 = par)).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun x _ => x.val / 2) ?_ ?_ ?_
    · intro x _
      have hxlt := x.isLt
      rw [Finset.mem_range]; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨⟨2 * t + par, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · show (2 * t + par) % 2 = par; omega
      · show (2 * t + par) / 2 = t; omega
  rw [h1, Finset.card_range]

lemma gPhi_qTwoAdic (k : ℕ) : GaussianChen.gPhi (qTwoAdic k) = 32 * 16 ^ k := by
  let _ : Fintype (GaussianChen.GMod (qTwoAdic k)) := GaussianChen.fintypeGMod (qTwoAdic_ne_zero k)
  let _ : Fintype (GaussianChen.GMod (qTwoAdic k))ˣ := Fintype.ofFinite _
  rw [← GaussianChen.card_gMod_units (qTwoAdic_ne_zero k)]
  have hunits : Fintype.card (GaussianChen.GMod (qTwoAdic k))ˣ =
      ((Finset.univ : Finset (GaussianChen.GMod (qTwoAdic k))).filter IsUnit).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun u => ⟨(u : GaussianChen.GMod (qTwoAdic k)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩,
      fun x => (Finset.mem_filter.mp x.2).2.unit, fun u => by ext; simp, fun x => by ext; simp⟩
  rw [hunits]
  let Q : ℕ := 8 * 4 ^ k
  have hbij : ((Finset.univ : Finset (GaussianChen.GMod (qTwoAdic k))).filter IsUnit).card =
      ((Finset.univ : Finset (Fin Q × Fin Q)).filter (fun p => p.1.val % 2 = 1 - p.2.val % 2)).card := by
    refine Finset.card_bij (fun r _ => (gModTwoAdicEquiv k).symm r) ?_ ?_ ?_
    · intro r hr
      have hu : IsUnit r := (Finset.mem_filter.mp hr).2
      set p := (gModTwoAdicEquiv k).symm r
      have hp_eq : GaussianChen.gModMk (qTwoAdic k) ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ = r := by
        rw [← gModTwoAdicEquiv_apply]; exact (gModTwoAdicEquiv k).apply_symm_apply r
      rw [← hp_eq, GaussianChen.isUnit_gModMk_iff, isCoprime_qTwoAdic_iff] at hu
      rw [gnorm_eq] at hu; dsimp only at hu
      have hodd : Odd (p.1.val ^ 2 + p.2.val ^ 2) := by
        have hZ : Odd (((p.1.val ^ 2 + p.2.val ^ 2 : ℕ) : ℤ)) := by
          have h1 : (p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 = ((p.1.val ^ 2 + p.2.val ^ 2 : ℕ) : ℤ) := by
            push_cast; ring
          rwa [← h1]
        exact_mod_cast hZ
      have hp1 : p.1.val ^ 2 % 2 = p.1.val % 2 := by
        rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.1.val (by norm_num : 0 < 2); interval_cases (p.1.val % 2) <;> norm_num
      have hp2 : p.2.val ^ 2 % 2 = p.2.val % 2 := by
        rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.2.val (by norm_num : 0 < 2); interval_cases (p.2.val % 2) <;> norm_num
      rcases hodd with ⟨t, ht⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro r₁ _ r₂ _ heq; exact (gModTwoAdicEquiv k).symm.injective heq
    · intro p hp
      have hpar := (Finset.mem_filter.mp hp).2
      refine ⟨gModTwoAdicEquiv k p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (gModTwoAdicEquiv k).symm_apply_apply p⟩
      rw [gModTwoAdicEquiv_apply, GaussianChen.isUnit_gModMk_iff, isCoprime_qTwoAdic_iff, gnorm_eq]; dsimp only
      have hodd : Odd (p.1.val ^ 2 + p.2.val ^ 2) := by
        have hp1 : p.1.val ^ 2 % 2 = p.1.val % 2 := by
          rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.1.val (by norm_num : 0 < 2); interval_cases (p.1.val % 2) <;> norm_num
        have hp2 : p.2.val ^ 2 % 2 = p.2.val % 2 := by
          rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.2.val (by norm_num : 0 < 2); interval_cases (p.2.val % 2) <;> norm_num
        exact Nat.odd_iff.mpr (by omega)
      have h1 : (p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 = ((p.1.val ^ 2 + p.2.val ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1]; exact_mod_cast hodd
  rw [hbij]
  have hprod : ((Finset.univ : Finset (Fin Q × Fin Q)).filter (fun p => p.1.val % 2 = 1 - p.2.val % 2)).card =
      ∑ y : Fin Q, ((Finset.univ : Finset (Fin Q)).filter (fun x => x.val % 2 = 1 - y.val % 2)).card := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
  rw [hprod]
  have hQ_eq : Q = 2 * (4 * 4 ^ k) := by dsimp only [Q]; ring
  have hinner : ∀ y : Fin Q,
      ((Finset.univ : Finset (Fin Q)).filter (fun x => x.val % 2 = 1 - y.val % 2)).card = 4 * 4 ^ k := by
    intro y
    have hpar_lt : 1 - y.val % 2 < 2 := by omega
    have h1 := card_fin_parity (4 * 4 ^ k) (1 - y.val % 2) hpar_lt
    have heq : ((Finset.univ : Finset (Fin Q)).filter (fun x => x.val % 2 = 1 - y.val % 2)).card =
        ((Finset.univ : Finset (Fin (2 * (4 * 4 ^ k)))).filter (fun x => x.val % 2 = 1 - y.val % 2)).card := by
      refine Finset.card_bij (fun x _ => Fin.cast hQ_eq x) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro z hz
        exact ⟨Fin.cast hQ_eq.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, by ext; simp⟩
    rw [heq, h1]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  dsimp only [Q]
  have h4sq : (4 ^ k) * (4 ^ k) = 16 ^ k := by rw [← mul_pow]; norm_num
  calc 8 * 4 ^ k * (4 * 4 ^ k) = 32 * (4 ^ k * 4 ^ k) := by ring
    _ = 32 * 16 ^ k := by rw [h4sq]

/-- The set of unit residue classes in `GMod (qTwoAdic k)` whose imaginary part is `4^k mod 8*4^k`. -/
noncomputable def twoAdicClassSet (k : ℕ) : Finset (GaussianChen.GMod (qTwoAdic k)) := by
  letI : Fintype (GaussianChen.GMod (qTwoAdic k)) := GaussianChen.fintypeGMod (qTwoAdic_ne_zero k)
  letI := Classical.propDecidable
  exact (Finset.univ : Finset (GaussianChen.GMod (qTwoAdic k))).filter fun r =>
    IsUnit r ∧ ((gModTwoAdicEquiv k).symm r).2.val = 4 ^ k

lemma mem_twoAdicClassSet_iff (k : ℕ) (r : GaussianChen.GMod (qTwoAdic k)) :
    r ∈ twoAdicClassSet k ↔ IsUnit r ∧ ((gModTwoAdicEquiv k).symm r).2.val = 4 ^ k := by
  unfold twoAdicClassSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_twoAdicClassSet_gModMk_iff (k : ℕ) {u : GaussianInt} (hu : Odd u.norm) :
    GaussianChen.gModMk (qTwoAdic k) u ∈ twoAdicClassSet k ↔
      u.im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
  rw [mem_twoAdicClassSet_iff]
  have hunit : IsUnit (GaussianChen.gModMk (qTwoAdic k) u) :=
    GaussianChen.isUnit_gModMk_iff.mpr ((isCoprime_qTwoAdic_iff k u).mpr hu)
  set p := (gModTwoAdicEquiv k).symm (GaussianChen.gModMk (qTwoAdic k) u)
  have hp_eq : GaussianChen.gModMk (qTwoAdic k) ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ =
      GaussianChen.gModMk (qTwoAdic k) u := by
    rw [← gModTwoAdicEquiv_apply]; exact (gModTwoAdicEquiv k).apply_symm_apply _
  have him_dvd : (8 * (4 ^ k : ℤ)) ∣ (p.2.val : ℤ) - u.im :=
    ((qTwoAdic_dvd_iff k _).mp (GaussianChen.gModMk_eq_iff.mp hp_eq)).2
  have him_mod : (p.2.val : ℤ) = u.im % (8 * (4 ^ k : ℤ)) := by
    have hlt : (p.2.val : ℤ) < 8 * (4 ^ k : ℤ) := by exact_mod_cast p.2.isLt
    have hmod_eq : (p.2.val : ℤ) % (8 * (4 ^ k : ℤ)) = u.im % (8 * (4 ^ k : ℤ)) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd him_dvd)
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt] at hmod_eq
    exact hmod_eq
  constructor
  · rintro ⟨_, hp2⟩
    rw [← him_mod, hp2]; push_cast; rfl
  · intro him
    refine ⟨hunit, ?_⟩
    have : (p.2.val : ℤ) = (4 ^ k : ℤ) := him_mod.trans him
    exact_mod_cast this

lemma card_twoAdicClassSet (k : ℕ) : (twoAdicClassSet k).card = 4 * 4 ^ k := by
  let Q : ℕ := 8 * 4 ^ k
  have h4k_lt : 4 ^ k < Q := by
    dsimp only [Q]
    have : 0 < 4 ^ k := pow_pos (by norm_num) k
    omega
  have hQ_eq : Q = 2 * (4 * 4 ^ k) := by dsimp only [Q]; ring
  set par : ℕ := 1 - (4 ^ k) % 2
  have hpar_lt : par < 2 := by dsimp only [par]; omega
  have hbij : (twoAdicClassSet k).card =
      ((Finset.univ : Finset (Fin (2 * (4 * 4 ^ k)))).filter (fun x => x.val % 2 = par)).card := by
    refine Finset.card_bij (fun r _ => Fin.cast hQ_eq ((gModTwoAdicEquiv k).symm r).1) ?_ ?_ ?_
    · intro r hr
      rcases (mem_twoAdicClassSet_iff k r).mp hr with ⟨hu, hp2⟩
      set p := (gModTwoAdicEquiv k).symm r
      have hp_eq : GaussianChen.gModMk (qTwoAdic k) ⟨(p.1.val : ℤ), (p.2.val : ℤ)⟩ = r := by
        rw [← gModTwoAdicEquiv_apply]; exact (gModTwoAdicEquiv k).apply_symm_apply r
      rw [← hp_eq, GaussianChen.isUnit_gModMk_iff, isCoprime_qTwoAdic_iff, gnorm_eq] at hu
      dsimp only at hu
      have hodd : Odd (p.1.val ^ 2 + p.2.val ^ 2) := by
        have hZ : Odd (((p.1.val ^ 2 + p.2.val ^ 2 : ℕ) : ℤ)) := by
          have h1 : (p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 = ((p.1.val ^ 2 + p.2.val ^ 2 : ℕ) : ℤ) := by
            push_cast; ring
          rwa [← h1]
        exact_mod_cast hZ
      have hp1 : p.1.val ^ 2 % 2 = p.1.val % 2 := by
        rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.1.val (by norm_num : 0 < 2); interval_cases (p.1.val % 2) <;> norm_num
      have hp2m : p.2.val ^ 2 % 2 = p.2.val % 2 := by
        rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.2.val (by norm_num : 0 < 2); interval_cases (p.2.val % 2) <;> norm_num
      rcases hodd with ⟨t, ht⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change p.1.val % 2 = par
      have hp2' : p.2.val = 4 ^ k := hp2
      dsimp only [par]; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      have h2₁ := ((mem_twoAdicClassSet_iff k r₁).mp hr₁).2
      have h2₂ := ((mem_twoAdicClassSet_iff k r₂).mp hr₂).2
      have h1 : ((gModTwoAdicEquiv k).symm r₁).1 = ((gModTwoAdicEquiv k).symm r₂).1 :=
        Fin.ext (by simpa using congrArg Fin.val heq)
      have h2 : ((gModTwoAdicEquiv k).symm r₁).2 = ((gModTwoAdicEquiv k).symm r₂).2 :=
        Fin.ext (h2₁.trans h2₂.symm)
      exact (gModTwoAdicEquiv k).symm.injective (Prod.ext h1 h2)
    · intro x hx
      have hpx := (Finset.mem_filter.mp hx).2
      let p : Fin Q × Fin Q := (Fin.cast hQ_eq.symm x, ⟨4 ^ k, h4k_lt⟩)
      refine ⟨gModTwoAdicEquiv k p, ?_, ?_⟩
      · rw [mem_twoAdicClassSet_iff]
        refine ⟨?_, ?_⟩
        · rw [gModTwoAdicEquiv_apply, GaussianChen.isUnit_gModMk_iff, isCoprime_qTwoAdic_iff, gnorm_eq]; dsimp only
          have hodd : Odd (p.1.val ^ 2 + p.2.val ^ 2) := by
            have hp1 : p.1.val ^ 2 % 2 = p.1.val % 2 := by
              rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.1.val (by norm_num : 0 < 2); interval_cases (p.1.val % 2) <;> norm_num
            have hp2 : p.2.val ^ 2 % 2 = p.2.val % 2 := by
              rw [sq, Nat.mul_mod]; have := Nat.mod_lt p.2.val (by norm_num : 0 < 2); interval_cases (p.2.val % 2) <;> norm_num
            have hxp : p.1.val = x.val := rfl
            have hyp : p.2.val = 4 ^ k := rfl
            exact Nat.odd_iff.mpr (by dsimp only [par] at hpx; omega)
          have h1 : (p.1.val : ℤ) ^ 2 + (p.2.val : ℤ) ^ 2 = ((p.1.val ^ 2 + p.2.val ^ 2 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h1]; exact_mod_cast hodd
        · rw [(gModTwoAdicEquiv k).symm_apply_apply]
      · rw [(gModTwoAdicEquiv k).symm_apply_apply]; ext; simp [p]
  rw [hbij, card_fin_parity (4 * 4 ^ k) par hpar_lt]

/-- Exact character orthogonality identity for `u.im % (8 * 4^k) = 4^k` on odd-norm `u : GaussianInt`. -/
theorem twoAdic_indicator_eq_char_sum (k : ℕ) [Fintype (GaussianChen.GaussianChar (qTwoAdic k))]
    {u : GaussianInt} (hu : Odd u.norm) :
    (if u.im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℂ) else 0) =
      1 / ((8 * 4 ^ k : ℕ) : ℂ) +
      (1 / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
        ∑ χ ∈ Finset.univ.erase (1 : GaussianChen.GaussianChar (qTwoAdic k)),
          (∑ r ∈ twoAdicClassSet k, χ⁻¹ r) * GaussianChen.gCharEval χ u := by
  have hphi_pos : 0 < GaussianChen.gPhi (qTwoAdic k) := by rw [gPhi_qTwoAdic]; positivity
  have hphi_ne : (GaussianChen.gPhi (qTwoAdic k) : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hmem_iff := mem_twoAdicClassSet_gModMk_iff k hu
  have hind : (if u.im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) then (1 : ℂ) else 0) =
      ∑ r ∈ twoAdicClassSet k, if r = GaussianChen.gModMk (qTwoAdic k) u then (1 : ℂ) else 0 := by
    rw [Finset.sum_ite_eq']
    by_cases h : u.im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ)
    · have hm := hmem_iff.mpr h
      simp only [h, hm, ↓reduceIte]
    · have hnm : GaussianChen.gModMk (qTwoAdic k) u ∉ twoAdicClassSet k := fun hm => h (hmem_iff.mp hm)
      simp only [h, hnm, ↓reduceIte]
  rw [hind]
  have horth : ∀ r ∈ twoAdicClassSet k,
      (if r = GaussianChen.gModMk (qTwoAdic k) u then (1 : ℂ) else 0) =
      (1 / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
        ∑ χ : GaussianChen.GaussianChar (qTwoAdic k), χ⁻¹ r * GaussianChen.gCharEval χ u := by
    intro r hr
    have hunit : IsUnit r := ((mem_twoAdicClassSet_iff k r).mp hr).1
    have hsum := GaussianChen.sum_gaussianChar_inv_mul (qTwoAdic_ne_zero k) hunit
      (GaussianChen.gModMk (qTwoAdic k) u)
    change _ = (1 / (GaussianChen.gPhi (qTwoAdic k) : ℂ)) *
      ∑ χ : GaussianChen.GaussianChar (qTwoAdic k), χ⁻¹ r * χ (GaussianChen.gModMk (qTwoAdic k) u)
    rw [hsum]
    split_ifs <;> simp [hphi_ne]
  rw [Finset.sum_congr rfl horth, ← Finset.mul_sum, Finset.sum_comm]
  have h1_mem : (1 : GaussianChen.GaussianChar (qTwoAdic k)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h1_mem, mul_add]
  congr 1
  · have hsum_one : ∑ r ∈ twoAdicClassSet k,
        (1 : GaussianChen.GaussianChar (qTwoAdic k))⁻¹ r *
          GaussianChen.gCharEval (1 : GaussianChen.GaussianChar (qTwoAdic k)) u =
        ((twoAdicClassSet k).card : ℂ) := by
      have hu1 : GaussianChen.gCharEval (1 : GaussianChen.GaussianChar (qTwoAdic k)) u = 1 := by
        unfold GaussianChen.gCharEval
        exact MulChar.one_apply (GaussianChen.isUnit_gModMk_iff.mpr ((isCoprime_qTwoAdic_iff k u).mpr hu))
      have hterm : ∀ r ∈ twoAdicClassSet k,
          (1 : GaussianChen.GaussianChar (qTwoAdic k))⁻¹ r *
            GaussianChen.gCharEval (1 : GaussianChen.GaussianChar (qTwoAdic k)) u = 1 := by
        intro r hr
        have hunit : IsUnit r := ((mem_twoAdicClassSet_iff k r).mp hr).1
        rw [hu1, mul_one, inv_one, MulChar.one_apply hunit]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_one, card_twoAdicClassSet, gPhi_qTwoAdic]
    have h4ne : ((4 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have h16 : (16 : ℂ) ^ k = (4 : ℂ) ^ k * (4 : ℂ) ^ k := by rw [← mul_pow]; norm_num
    push_cast
    rw [h16]
    field_simp [h4ne]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun χ _ => by rw [Finset.sum_mul]

/-! ### Section 3: Narrow-Ramp `2π`-Periodic Profile and 4-Unit Grössencharacter Collapse -/

/-- Narrow-ramp core profile supported on `(arcsin δ, π/2)`, agreeing identically with
`sharpAngDensity δ` on `[arcsin δ + ε, π/2 - ε]`, with linear ramps of width `ε` at both ends. -/
noncomputable def rampProfileCore (δ ε u : ℝ) : ℝ :=
  if u ≤ Real.arcsin δ then 0
  else if u ≤ Real.arcsin δ + ε then
    ((u - Real.arcsin δ) / ε) * (1 / (2 * Real.sqrt (Real.sin (Real.arcsin δ + ε))))
  else if u ≤ Real.pi / 2 - ε then
    1 / (2 * Real.sqrt (Real.sin u))
  else if u ≤ Real.pi / 2 then
    ((Real.pi / 2 - u) / ε) * (1 / (2 * Real.sqrt (Real.sin (Real.pi / 2 - ε))))
  else 0

/-- `2π`-periodic extension of `rampProfileCore δ ε`. -/
noncomputable def rampProfile2Pi (δ ε t : ℝ) : ℝ :=
  rampProfileCore δ ε (t - (2 * Real.pi) * (⌊t / (2 * Real.pi)⌋ : ℝ))

lemma rampProfile2Pi_periodic (δ ε t : ℝ) :
    rampProfile2Pi δ ε (t + 2 * Real.pi) = rampProfile2Pi δ ε t := by
  unfold rampProfile2Pi
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hdiv : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
    rw [add_div, div_self h2pi]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

private lemma arcsin_le_pi_div_four {δ : ℝ} (hδ16 : δ ≤ 1 / 16) :
    Real.arcsin δ ≤ Real.pi / 4 := by
  have h1 : Real.arcsin δ ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin (by linarith)
  have h2 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  linarith [Real.pi_pos]

private lemma rampProfileCore_nonneg_and_le {δ ε u : ℝ}
    (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) :
    0 ≤ rampProfileCore δ ε u ∧ rampProfileCore δ ε u ≤ 1 / (2 * Real.sqrt δ) := by
  have ha_pos : 0 < Real.arcsin δ := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hδ0 (by linarith)
  have ha_le : Real.arcsin δ ≤ Real.pi / 4 := arcsin_le_pi_div_four hδ16
  have hsin_ge : ∀ v : ℝ, Real.arcsin δ ≤ v → v ≤ Real.pi / 2 → δ ≤ Real.sin v := by
    intro v hv1 hv2
    have h1 : Real.sin (Real.arcsin δ) ≤ Real.sin v :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hv2 hv1
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
  have hbound_sin : ∀ v : ℝ, Real.arcsin δ ≤ v → v ≤ Real.pi / 2 →
      0 ≤ 1 / (2 * Real.sqrt (Real.sin v)) ∧ 1 / (2 * Real.sqrt (Real.sin v)) ≤ 1 / (2 * Real.sqrt δ) := by
    intro v hv1 hv2
    have hsv := hsin_ge v hv1 hv2
    refine ⟨by positivity, ?_⟩
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsv) (by norm_num)
  have hmid_le : Real.arcsin δ + ε ≤ Real.pi / 2 - ε := by linarith [Real.pi_gt_three]
  unfold rampProfileCore
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, by positivity⟩
  · have hb := hbound_sin (Real.arcsin δ + ε) (by linarith) (by linarith)
    have ht0 : 0 ≤ (u - Real.arcsin δ) / ε := div_nonneg (by linarith) hε0.le
    have ht1 : (u - Real.arcsin δ) / ε ≤ 1 := (div_le_one hε0).mpr (by linarith)
    exact ⟨mul_nonneg ht0 hb.1, (mul_le_of_le_one_left hb.1 ht1).trans hb.2⟩
  · exact hbound_sin u (by linarith) (by linarith)
  · have hb := hbound_sin (Real.pi / 2 - ε) (by linarith) (by linarith)
    have ht0 : 0 ≤ (Real.pi / 2 - u) / ε := div_nonneg (by linarith) hε0.le
    have ht1 : (Real.pi / 2 - u) / ε ≤ 1 := (div_le_one hε0).mpr (by linarith)
    exact ⟨mul_nonneg ht0 hb.1, (mul_le_of_le_one_left hb.1 ht1).trans hb.2⟩
  · exact ⟨le_rfl, by positivity⟩

lemma rampProfile2Pi_abs_le {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (t : ℝ) :
    |rampProfile2Pi δ ε t| ≤ δ ^ (-(1 : ℝ) / 2) := by
  have hb := rampProfileCore_nonneg_and_le (u := t - (2 * Real.pi) * (⌊t / (2 * Real.pi)⌋ : ℝ))
    hδ0 hδ16 hε0 hεδ
  rw [rampProfile2Pi, abs_of_nonneg hb.1]
  have hsq : 1 / Real.sqrt δ = δ ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le, one_div]
  have hhalf : 1 / (2 * Real.sqrt δ) ≤ 1 / Real.sqrt δ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ0) (by linarith [Real.sqrt_pos.mpr hδ0])
  exact hb.2.trans (hhalf.trans hsq.le)

lemma rampProfile2Pi_eq_zero_of_not_firstQuad {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4)
    {u : GaussianInt} (hre_ne : u.re ≠ 0) (_him_ne : u.im ≠ 0)
    (hnot : ¬ (1 ≤ u.re ∧ 1 ≤ u.im)) :
    rampProfile2Pi δ ε (Complex.arg (u : ℂ)) = 0 := by
  have ha_pos : 0 < Real.arcsin δ := by
    rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hδ0 (by linarith)
  have ha_le : Real.arcsin δ ≤ Real.pi / 4 := arcsin_le_pi_div_four hδ16
  have hu_ne : (u : ℂ) ≠ 0 := by
    intro h0
    have hre : ((u : ℂ)).re = (u.re : ℝ) := by unfold GaussianInt.toComplex; simp
    rw [h0, Complex.zero_re] at hre
    exact hre_ne (by exact_mod_cast hre.symm)
  set θ := Complex.arg (u : ℂ)
  have hmem := Complex.arg_mem_Ioc (u : ℂ)
  have hnot_open : ¬ (0 < θ ∧ θ < Real.pi / 2) := by
    rintro ⟨h1, h2⟩
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
    have hnorm : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr hu_ne
    have hreR : (0 : ℝ) < (u.re : ℝ) := by
      have hre : ((u : ℂ)).re = (u.re : ℝ) := by unfold GaussianInt.toComplex; simp
      have hcos_eq := Complex.cos_arg hu_ne
      have hmul := congrArg (· * ‖(u : ℂ)‖) hcos_eq
      rw [div_mul_cancel₀ _ hnorm.ne', hre] at hmul
      rw [← hmul]; exact mul_pos hcos hnorm
    have himR : (0 : ℝ) < (u.im : ℝ) := by
      have him : ((u : ℂ)).im = (u.im : ℝ) := by unfold GaussianInt.toComplex; simp
      have hsin_eq := Complex.sin_arg (u : ℂ)
      have hmul := congrArg (· * ‖(u : ℂ)‖) hsin_eq
      rw [div_mul_cancel₀ _ hnorm.ne', him] at hmul
      rw [← hmul]; exact mul_pos hsin hnorm
    have hre_int : (0 : ℤ) < u.re := by exact_mod_cast hreR
    have him_int : (0 : ℤ) < u.im := by exact_mod_cast himR
    exact hnot ⟨by omega, by omega⟩
  have hcases : θ ≤ 0 ∨ Real.pi / 2 ≤ θ := by
    by_contra h; push Not at h; exact hnot_open h
  have hcore_zero_ge : ∀ v : ℝ, Real.pi / 2 ≤ v → rampProfileCore δ ε v = 0 := by
    intro v hv
    unfold rampProfileCore
    have h1 : ¬ (v ≤ Real.arcsin δ) := by linarith [Real.pi_pos]
    have h2 : ¬ (v ≤ Real.arcsin δ + ε) := by linarith [Real.pi_gt_three]
    have h3 : ¬ (v ≤ Real.pi / 2 - ε) := by linarith
    by_cases h4 : v ≤ Real.pi / 2
    · have hveq : v = Real.pi / 2 := le_antisymm h4 hv
      simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [hveq, sub_self, zero_div, zero_mul]
    · simp only [h1, h2, h3, h4, ↓reduceIte]
  unfold rampProfile2Pi
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rcases hcases with hle0 | hge_pi2
  · rcases eq_or_lt_of_le hle0 with h0 | hlt0
    · rw [h0, zero_div, Int.floor_zero, Int.cast_zero, mul_zero, sub_zero]
      have h0le : 0 ≤ Real.arcsin δ := ha_pos.le
      unfold rampProfileCore; simp only [h0le, ↓reduceIte]
    · have hfl : ⌊θ / (2 * Real.pi)⌋ = -1 := by
        rw [Int.floor_eq_iff]; push_cast
        constructor
        · rw [le_div_iff₀ h2pi_pos]; linarith [hmem.1, Real.pi_pos]
        · norm_num; exact div_neg_of_neg_of_pos hlt0 h2pi_pos
      rw [hfl]; push_cast
      exact hcore_zero_ge _ (by linarith [hmem.1, Real.pi_pos])
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨div_nonneg (by linarith [Real.pi_pos]) h2pi_pos.le,
        by simpa using (div_lt_one h2pi_pos).mpr (by linarith [hmem.2, Real.pi_pos])⟩
    rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero]
    exact hcore_zero_ge θ hge_pi2

private lemma inv_two_sqrt_sin_lipschitz {δ u₁ u₂ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hu₁ : Real.arcsin δ ≤ u₁) (hu₁' : u₁ ≤ Real.pi / 2)
    (hu₂ : Real.arcsin δ ≤ u₂) (hu₂' : u₂ ≤ Real.pi / 2) :
    |1 / (2 * Real.sqrt (Real.sin u₁)) - 1 / (2 * Real.sqrt (Real.sin u₂))| ≤
      (1 / 4) * δ ^ (-(3 : ℝ) / 2) * |u₁ - u₂| := by
  have hsin_ge : ∀ v, Real.arcsin δ ≤ v → v ≤ Real.pi / 2 → δ ≤ Real.sin v := by
    intro v hv1 hv2
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin δ) hv2 hv1
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
  have hs1 : δ ≤ Real.sin u₁ := hsin_ge u₁ hu₁ hu₁'
  have hs2 : δ ≤ Real.sin u₂ := hsin_ge u₂ hu₂ hu₂'
  have hs1_pos : 0 < Real.sin u₁ := lt_of_lt_of_le hδ0 hs1
  have hs2_pos : 0 < Real.sin u₂ := lt_of_lt_of_le hδ0 hs2
  have hsq1_pos : 0 < Real.sqrt (Real.sin u₁) := Real.sqrt_pos.mpr hs1_pos
  have hsq2_pos : 0 < Real.sqrt (Real.sin u₂) := Real.sqrt_pos.mpr hs2_pos
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsq1_ge : Real.sqrt δ ≤ Real.sqrt (Real.sin u₁) := Real.sqrt_le_sqrt hs1
  have hsq2_ge : Real.sqrt δ ≤ Real.sqrt (Real.sin u₂) := Real.sqrt_le_sqrt hs2
  have hden_pos : 0 < 2 * Real.sqrt (Real.sin u₁) * Real.sqrt (Real.sin u₂) *
      (Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂)) :=
    mul_pos (mul_pos (mul_pos two_pos hsq1_pos) hsq2_pos) (add_pos hsq1_pos hsq2_pos)
  have hdiff_eq : 1 / (2 * Real.sqrt (Real.sin u₁)) - 1 / (2 * Real.sqrt (Real.sin u₂)) =
      (Real.sin u₂ - Real.sin u₁) /
        (2 * Real.sqrt (Real.sin u₁) * Real.sqrt (Real.sin u₂) *
          (Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂))) := by
    have hsum_pos : 0 < Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂) := add_pos hsq1_pos hsq2_pos
    have hrat : Real.sqrt (Real.sin u₂) - Real.sqrt (Real.sin u₁) =
        (Real.sin u₂ - Real.sin u₁) / (Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂)) := by
      rw [eq_div_iff hsum_pos.ne']
      have h1 := Real.mul_self_sqrt hs1_pos.le
      have h2 := Real.mul_self_sqrt hs2_pos.le
      nlinarith
    have hsub : 1 / (2 * Real.sqrt (Real.sin u₁)) - 1 / (2 * Real.sqrt (Real.sin u₂)) =
        (Real.sqrt (Real.sin u₂) - Real.sqrt (Real.sin u₁)) /
          (2 * Real.sqrt (Real.sin u₁) * Real.sqrt (Real.sin u₂)) := by
      field_simp [hsq1_pos.ne', hsq2_pos.ne']
    rw [hsub, hrat, div_div]; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  have hsin_lip : |Real.sin u₂ - Real.sin u₁| ≤ |u₁ - u₂| := by
    rw [abs_sub_comm u₁ u₂]
    exact Real.abs_sin_sub_sin_le u₂ u₁
  have hden_ge : 4 * (Real.sqrt δ) ^ 3 ≤
      2 * Real.sqrt (Real.sin u₁) * Real.sqrt (Real.sin u₂) *
        (Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂)) := by
    have hprod : Real.sqrt δ * Real.sqrt δ ≤ Real.sqrt (Real.sin u₁) * Real.sqrt (Real.sin u₂) :=
      mul_le_mul hsq1_ge hsq2_ge hsqδ_pos.le hsq1_pos.le
    have hsum : 2 * Real.sqrt δ ≤ Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂) := by linarith
    have h1 := mul_le_mul hprod hsum (by positivity) (by positivity)
    linarith [show (Real.sqrt δ) ^ 3 = (Real.sqrt δ * Real.sqrt δ) * Real.sqrt δ by ring]
  have hδ32 : δ ^ (-(3 : ℝ) / 2) = 1 / (Real.sqrt δ) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le,
      show (1 : ℝ) / 2 * ((3 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num, one_div,
      ← Real.rpow_neg hδ0.le]
    congr 1; ring
  calc |Real.sin u₂ - Real.sin u₁| /
        (2 * Real.sqrt (Real.sin u₁) * Real.sqrt (Real.sin u₂) *
          (Real.sqrt (Real.sin u₁) + Real.sqrt (Real.sin u₂)))
      ≤ |u₁ - u₂| / (4 * (Real.sqrt δ) ^ 3) :=
        div_le_div₀ (abs_nonneg _) hsin_lip (by positivity) hden_ge
    _ = (1 / 4) * (1 / (Real.sqrt δ) ^ 3) * |u₁ - u₂| := by ring
    _ = (1 / 4) * δ ^ (-(3 : ℝ) / 2) * |u₁ - u₂| := by rw [← hδ32]

private lemma rampProfileCore_lipschitz {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (u₁ u₂ : ℝ) :
    |rampProfileCore δ ε u₁ - rampProfileCore δ ε u₂| ≤ (δ ^ (-(1 : ℝ) / 2) / ε) * |u₁ - u₂| := by
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]
    exact this u₂ u₁ (le_of_not_ge hle)
  set a := Real.arcsin δ
  set b := a + ε
  set c := Real.pi / 2 - ε
  set d := Real.pi / 2
  set L := δ ^ (-(1 : ℝ) / 2) / ε
  have ha_pos : 0 < a := by
    dsimp only [a]; rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hδ0 (by linarith)
  have ha_le : a ≤ Real.pi / 4 := arcsin_le_pi_div_four hδ16
  have hab : a < b := by linarith
  have hbc : b < c := by dsimp only [b, c]; linarith [Real.pi_gt_three, ha_le, hεδ, hδ16]
  have hcd : c < d := by dsimp only [c, d]; linarith
  have hL_nn : 0 ≤ L := by positivity
  have hsin_ge : ∀ v, a ≤ v → v ≤ d → δ ≤ Real.sin v := by
    intro v hv1 hv2
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin δ) hv2 hv1
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
  have hval_le : ∀ v, a ≤ v → v ≤ d → 1 / (2 * Real.sqrt (Real.sin v)) ≤ δ ^ (-(1 : ℝ) / 2) := by
    intro v hv1 hv2
    have hsq : 1 / Real.sqrt δ = δ ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le, one_div]
    calc 1 / (2 * Real.sqrt (Real.sin v))
        ≤ 1 / (2 * Real.sqrt δ) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsin_ge v hv1 hv2)) (by norm_num))
      _ ≤ 1 / Real.sqrt δ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hδ0) (by linarith [Real.sqrt_pos.mpr hδ0])
      _ = δ ^ (-(1 : ℝ) / 2) := hsq
  have hmid_slope : (1 / 4) * δ ^ (-(3 : ℝ) / 2) ≤ L := by
    have hδ32 : δ ^ (-(3 : ℝ) / 2) = δ ^ (-(1 : ℝ) / 2) / δ := by
      rw [show -(3 : ℝ) / 2 = -(1 : ℝ) / 2 - 1 by ring, Real.rpow_sub hδ0, Real.rpow_one]
    rw [hδ32]
    dsimp only [L]
    have h1 : (1 / 4) * (δ ^ (-(1 : ℝ) / 2) / δ) = δ ^ (-(1 : ℝ) / 2) / (4 * δ) := by ring
    rw [h1]
    exact div_le_div_of_nonneg_left (by positivity) hε0 (by linarith)
  -- Values at the 5 intervals (including endpoints!)
  have hI0 : ∀ u, u ≤ a → rampProfileCore δ ε u = 0 := by
    intro u hu; unfold rampProfileCore; split_ifs <;> first | rfl | (exfalso; linarith)
  have hI1 : ∀ u, a ≤ u → u ≤ b →
      rampProfileCore δ ε u = ((u - a) / ε) * (1 / (2 * Real.sqrt (Real.sin b))) := by
    intro u hu1 hu2
    unfold rampProfileCore
    split_ifs with h1
    · have hua : u = a := le_antisymm h1 hu1
      rw [hua, sub_self, zero_div, zero_mul]
    · rfl
  have hI2 : ∀ u, b ≤ u → u ≤ c → rampProfileCore δ ε u = 1 / (2 * Real.sqrt (Real.sin u)) := by
    intro u hu1 hu2
    unfold rampProfileCore
    split_ifs with h1 h2
    · exfalso; linarith
    · have hub : u = b := le_antisymm h2 hu1
      rw [hub, show b - a = ε by dsimp only [b]; ring, div_self hε0.ne', one_mul]
    · rfl
  have hI3 : ∀ u, c ≤ u → u ≤ d →
      rampProfileCore δ ε u = ((d - u) / ε) * (1 / (2 * Real.sqrt (Real.sin c))) := by
    intro u hu1 hu2
    unfold rampProfileCore
    split_ifs with h1 h2 h3
    · exfalso; linarith
    · exfalso; linarith
    · have huc : u = c := le_antisymm h3 hu1
      rw [huc, show d - c = ε by dsimp only [c, d]; ring, div_self hε0.ne', one_mul]
    · rfl
  have hI4 : ∀ u, d ≤ u → rampProfileCore δ ε u = 0 := by
    intro u hu
    unfold rampProfileCore
    split_ifs with h1 h2 h3 h4
    · exfalso; dsimp only [d] at hu; linarith
    · exfalso; dsimp only [d] at hu; linarith [ha_le, hεδ, hδ16, Real.pi_gt_three]
    · exfalso; dsimp only [d] at hu; linarith
    · have hud : u = d := le_antisymm h4 hu
      rw [hud, sub_self, zero_div, zero_mul]
    · rfl
  -- Lipschitz on each single piece
  have hseg : ∀ x y, x ≤ y →
      ((y ≤ a) ∨ (a ≤ x ∧ y ≤ b) ∨ (b ≤ x ∧ y ≤ c) ∨ (c ≤ x ∧ y ≤ d) ∨ (d ≤ x)) →
      |rampProfileCore δ ε x - rampProfileCore δ ε y| ≤ L * (y - x) := by
    intro x y hxy hcase
    rcases hcase with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h4
    · rw [hI0 x (hxy.trans h0), hI0 y h0, sub_self, abs_zero]
      exact mul_nonneg hL_nn (by linarith)
    · rw [hI1 x h1 (hxy.trans h2), hI1 y (h1.trans hxy) h2]
      have hfac : ((x - a) / ε) * (1 / (2 * Real.sqrt (Real.sin b))) -
          ((y - a) / ε) * (1 / (2 * Real.sqrt (Real.sin b))) =
          -(1 / (2 * Real.sqrt (Real.sin b)) / ε) * (y - x) := by ring
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
      have hsl : 1 / (2 * Real.sqrt (Real.sin b)) / ε ≤ L :=
        div_le_div_of_nonneg_right (hval_le b hab.le (hbc.le.trans hcd.le)) hε0.le
      exact mul_le_mul_of_nonneg_right hsl (by linarith)
    · rw [hI2 x h1 (hxy.trans h2), hI2 y (h1.trans hxy) h2]
      have hlip := inv_two_sqrt_sin_lipschitz hδ0 hδ16 (hab.le.trans h1) ((hxy.trans h2).trans hcd.le)
        (hab.le.trans (h1.trans hxy)) (h2.trans hcd.le)
      rw [abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_right hmid_slope (by linarith))
    · rw [hI3 x h1 (hxy.trans h2), hI3 y (h1.trans hxy) h2]
      have hfac : ((d - x) / ε) * (1 / (2 * Real.sqrt (Real.sin c))) -
          ((d - y) / ε) * (1 / (2 * Real.sqrt (Real.sin c))) =
          (1 / (2 * Real.sqrt (Real.sin c)) / ε) * (y - x) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
      have hsl : 1 / (2 * Real.sqrt (Real.sin c)) / ε ≤ L :=
        div_le_div_of_nonneg_right (hval_le c (hab.le.trans hbc.le) hcd.le) hε0.le
      exact mul_le_mul_of_nonneg_right hsl (by linarith)
    · rw [hI4 x h4, hI4 y (h4.trans hxy), sub_self, abs_zero]
      exact mul_nonneg hL_nn (by linarith)
  -- Glue across breakpoints `a < b < c < d`
  have hglue : ∀ x m y, x ≤ m → m ≤ y →
      |rampProfileCore δ ε x - rampProfileCore δ ε m| ≤ L * (m - x) →
      |rampProfileCore δ ε m - rampProfileCore δ ε y| ≤ L * (y - m) →
      |rampProfileCore δ ε x - rampProfileCore δ ε y| ≤ L * (y - x) := by
    intro x m y _ _ h1 h2
    calc |rampProfileCore δ ε x - rampProfileCore δ ε y|
        = |(rampProfileCore δ ε x - rampProfileCore δ ε m) + (rampProfileCore δ ε m - rampProfileCore δ ε y)| := by ring_nf
      _ ≤ |rampProfileCore δ ε x - rampProfileCore δ ε m| + |rampProfileCore δ ε m - rampProfileCore δ ε y| :=
          abs_add_le _ _
      _ ≤ L * (m - x) + L * (y - m) := by linarith
      _ = L * (y - x) := by ring
  -- Glue from right: prove `∀ x y, x ≤ y → |f x - f y| ≤ L * (y - x)` by splitting at `a, b, c, d`
  have hfrom_c : ∀ x y, c ≤ x → x ≤ y → |rampProfileCore δ ε x - rampProfileCore δ ε y| ≤ L * (y - x) := by
    intro x y hcx hxy
    by_cases hyd : y ≤ d
    · exact hseg x y hxy (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcx, hyd⟩))))
    · push Not at hyd
      by_cases hxd : x ≤ d
      · exact hglue x d y hxd hyd.le
          (hseg x d hxd (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcx, le_rfl⟩)))))
          (hseg d y hyd.le (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))
      · exact hseg x y hxy (Or.inr (Or.inr (Or.inr (Or.inr (le_of_not_ge hxd)))))
  have hfrom_b : ∀ x y, b ≤ x → x ≤ y → |rampProfileCore δ ε x - rampProfileCore δ ε y| ≤ L * (y - x) := by
    intro x y hbx hxy
    by_cases hyc : y ≤ c
    · exact hseg x y hxy (Or.inr (Or.inr (Or.inl ⟨hbx, hyc⟩)))
    · push Not at hyc
      by_cases hxc : x ≤ c
      · exact hglue x c y hxc hyc.le
          (hseg x c hxc (Or.inr (Or.inr (Or.inl ⟨hbx, le_rfl⟩))))
          (hfrom_c c y le_rfl hyc.le)
      · exact hfrom_c x y (le_of_not_ge hxc) hxy
  have hfrom_a : ∀ x y, a ≤ x → x ≤ y → |rampProfileCore δ ε x - rampProfileCore δ ε y| ≤ L * (y - x) := by
    intro x y hax hxy
    by_cases hyb : y ≤ b
    · exact hseg x y hxy (Or.inr (Or.inl ⟨hax, hyb⟩))
    · push Not at hyb
      by_cases hxb : x ≤ b
      · exact hglue x b y hxb hyb.le
          (hseg x b hxb (Or.inr (Or.inl ⟨hax, le_rfl⟩)))
          (hfrom_b b y le_rfl hyb.le)
      · exact hfrom_b x y (le_of_not_ge hxb) hxy
  rw [abs_of_nonpos (by linarith : u₁ - u₂ ≤ 0), neg_sub]
  by_cases hu₂a : u₂ ≤ a
  · exact hseg u₁ u₂ hle (Or.inl hu₂a)
  · push Not at hu₂a
    by_cases hu₁a : u₁ ≤ a
    · exact hglue u₁ a u₂ hu₁a hu₂a.le (hseg u₁ a hu₁a (Or.inl le_rfl)) (hfrom_a a u₂ le_rfl hu₂a.le)
    · exact hfrom_a u₁ u₂ (le_of_not_ge hu₁a) hle

lemma rampProfile2Pi_lipschitz {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (t₁ t₂ : ℝ) :
    |rampProfile2Pi δ ε t₁ - rampProfile2Pi δ ε t₂| ≤ (δ ^ (-(1 : ℝ) / 2) / ε) * |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]
    exact this t₂ t₁ (le_of_not_ge hle)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set k₁ : ℤ := ⌊t₁ / (2 * Real.pi)⌋
  set k₂ : ℤ := ⌊t₂ / (2 * Real.pi)⌋
  set r₁ : ℝ := t₁ - 2 * Real.pi * (k₁ : ℝ)
  set r₂ : ℝ := t₂ - 2 * Real.pi * (k₂ : ℝ)
  have hr₁_nn : 0 ≤ r₁ := by
    have := Int.floor_le (t₁ / (2 * Real.pi))
    have := (le_div_iff₀ h2pi_pos).mp this
    dsimp only [r₁, k₁]; linarith
  have hr₁_lt : r₁ < 2 * Real.pi := by
    have := Int.lt_floor_add_one (t₁ / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi_pos).mp this
    dsimp only [r₁, k₁]; linarith
  have hr₂_nn : 0 ≤ r₂ := by
    have := Int.floor_le (t₂ / (2 * Real.pi))
    have := (le_div_iff₀ h2pi_pos).mp this
    dsimp only [r₂, k₂]; linarith
  have hr₂_lt : r₂ < 2 * Real.pi := by
    have := Int.lt_floor_add_one (t₂ / (2 * Real.pi))
    have := (div_lt_iff₀ h2pi_pos).mp this
    dsimp only [r₂, k₂]; linarith
  have hk_le : k₁ ≤ k₂ := Int.floor_mono (div_le_div_of_nonneg_right hle h2pi_pos.le)
  change |rampProfileCore δ ε r₁ - rampProfileCore δ ε r₂| ≤ _
  by_cases hkeq : k₁ = k₂
  · have hdiff : r₁ - r₂ = t₁ - t₂ := by dsimp only [r₁, r₂]; rw [hkeq]; ring
    rw [← hdiff]
    exact rampProfileCore_lipschitz hδ0 hδ16 hε0 hεδ r₁ r₂
  · have hk1 : k₁ + 1 ≤ k₂ := by omega
    have h0_val : rampProfileCore δ ε 0 = 0 := by
      unfold rampProfileCore
      have h0le : 0 ≤ Real.arcsin δ := by
        rw [← Real.arcsin_zero]; exact Real.arcsin_le_arcsin hδ0.le
      simp only [h0le, ↓reduceIte]
    have h2pi_val : rampProfileCore δ ε (2 * Real.pi) = 0 := by
      unfold rampProfileCore
      have ha_le : Real.arcsin δ ≤ Real.pi / 4 := arcsin_le_pi_div_four hδ16
      have h1 : ¬ (2 * Real.pi ≤ Real.arcsin δ) := by linarith [Real.pi_gt_three]
      have h2 : ¬ (2 * Real.pi ≤ Real.arcsin δ + ε) := by linarith [Real.pi_gt_three, ha_le, hεδ, hδ16]
      have h3 : ¬ (2 * Real.pi ≤ Real.pi / 2 - ε) := by linarith [Real.pi_gt_three]
      have h4 : ¬ (2 * Real.pi ≤ Real.pi / 2) := by linarith [Real.pi_gt_three]
      simp only [h1, h2, h3, h4, ↓reduceIte]
    have hl1 := rampProfileCore_lipschitz hδ0 hδ16 hε0 hεδ r₁ (2 * Real.pi)
    have hl2 := rampProfileCore_lipschitz hδ0 hδ16 hε0 hεδ 0 r₂
    rw [h2pi_val, sub_zero, abs_of_nonpos (by linarith : r₁ - 2 * Real.pi ≤ 0), neg_sub] at hl1
    rw [h0_val, zero_sub, abs_neg, abs_of_nonpos (by linarith : 0 - r₂ ≤ 0), neg_sub, sub_zero] at hl2
    have hgap : (2 * Real.pi - r₁) + r₂ ≤ t₂ - t₁ := by
      have hkR : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk1
      dsimp only [r₁, r₂]; nlinarith [Real.pi_pos]
    have hL_nn : 0 ≤ δ ^ (-(1 : ℝ) / 2) / ε := by positivity
    calc |rampProfileCore δ ε r₁ - rampProfileCore δ ε r₂|
        ≤ |rampProfileCore δ ε r₁| + |rampProfileCore δ ε r₂| := abs_sub _ _
      _ ≤ (δ ^ (-(1 : ℝ) / 2) / ε) * (2 * Real.pi - r₁) + (δ ^ (-(1 : ℝ) / 2) / ε) * r₂ := by linarith
      _ = (δ ^ (-(1 : ℝ) / 2) / ε) * ((2 * Real.pi - r₁) + r₂) := by ring
      _ ≤ (δ ^ (-(1 : ℝ) / 2) / ε) * (t₂ - t₁) := mul_le_mul_of_nonneg_left hgap hL_nn
      _ = (δ ^ (-(1 : ℝ) / 2) / ε) * |t₁ - t₂| := by rw [abs_of_nonpos (by linarith : t₁ - t₂ ≤ 0), neg_sub]

lemma abs_sharp_sub_rampProfile2Pi_le {δ ε θ : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    |sharpAngDensity δ θ - rampProfile2Pi δ ε θ| ≤
      if (Real.arcsin δ ≤ θ ∧ θ ≤ Real.arcsin δ + ε) ∨ (Real.pi / 2 - ε ≤ θ ∧ θ ≤ Real.pi / 2)
      then 1 / (2 * Real.sqrt δ) else 0 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]; push_cast
    exact ⟨div_nonneg hθ0.le h2pi_pos.le,
      by simpa using (div_lt_one h2pi_pos).mpr (by linarith [Real.pi_pos])⟩
  have hramp_eq : rampProfile2Pi δ ε θ = rampProfileCore δ ε θ := by
    unfold rampProfile2Pi; rw [hfl]; simp
  rw [hramp_eq]
  have hsin_iff : δ ≤ Real.sin θ ↔ Real.arcsin δ ≤ θ := by
    constructor
    · intro h
      have h1 := Real.arcsin_le_arcsin h
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hθ1.le] at h1
    · intro h
      have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin δ) hθ1.le h
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
  have hsh_nn_le : 0 ≤ sharpAngDensity δ θ ∧ sharpAngDensity δ θ ≤ 1 / (2 * Real.sqrt δ) := by
    unfold sharpAngDensity
    split_ifs with h
    · refine ⟨by positivity, one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))⟩
    · exact ⟨le_rfl, by positivity⟩
  have hrc_nn_le := rampProfileCore_nonneg_and_le (u := θ) hδ0 hδ16 hε0 hεδ
  split_ifs with hbad
  · rw [abs_le]; constructor <;> linarith [hsh_nn_le.1, hsh_nn_le.2, hrc_nn_le.1, hrc_nn_le.2]
  · push Not at hbad
    by_cases hle : θ ≤ Real.arcsin δ
    · have hlt : θ < Real.arcsin δ := by
        by_contra hc; push Not at hc
        have heq : θ = Real.arcsin δ := le_antisymm hle hc
        exact (by linarith [hbad.1 (by linarith)] : False)
      have hnsin : ¬ (δ ≤ Real.sin θ) := fun hs => by linarith [hsin_iff.mp hs]
      unfold sharpAngDensity rampProfileCore
      simp only [hnsin, hle, ↓reduceIte, sub_self, abs_zero]
      exact le_rfl
    · push Not at hle
      have hgt1 : Real.arcsin δ + ε < θ := hbad.1 hle.le
      have hlt2 : θ < Real.pi / 2 - ε := by
        by_contra hc; push Not at hc
        linarith [hbad.2 hc]
      have hsin : δ ≤ Real.sin θ := hsin_iff.mpr hle.le
      have hna : ¬ (θ ≤ Real.arcsin δ) := by linarith
      have hnb : ¬ (θ ≤ Real.arcsin δ + ε) := by linarith
      unfold sharpAngDensity rampProfileCore
      simp only [hsin, hna, hnb, hlt2.le, ↓reduceIte, sub_self, abs_zero]
      exact le_rfl

private lemma isPrimitive_mul_unit_iff' {u : GaussianIntˣ} {z : GaussianInt} :
    IsPrimitive ((u : GaussianInt) * z) ↔ IsPrimitive z := by
  have hgcd : ∀ (v : GaussianIntˣ) (x : GaussianInt), Int.gcd ((v : GaussianInt) * x).re ((v : GaussianInt) * x).im =
      Int.gcd x.re x.im := by
    intro v x
    rcases gaussian_unit_cases v with hv | hv | hv | hv
    · rw [hv, one_mul]
    · rw [hv, neg_one_mul]; change Int.gcd (-x.re) (-x.im) = Int.gcd x.re x.im; simp [Int.gcd]
    · rw [hv]
      have hr : (⟨0, 1⟩ * x : GaussianInt).re = -x.im := by rw [gmul_re]; ring
      have hi : (⟨0, 1⟩ * x : GaussianInt).im = x.re := by rw [gmul_im]; ring
      rw [hr, hi, Int.gcd, Int.gcd, Int.natAbs_neg, Nat.gcd_comm]
    · rw [hv]
      have hr : (⟨0, -1⟩ * x : GaussianInt).re = x.im := by rw [gmul_re]; ring
      have hi : (⟨0, -1⟩ * x : GaussianInt).im = -x.re := by rw [gmul_im]; ring
      rw [hr, hi, Int.gcd, Int.gcd, Int.natAbs_neg, Nat.gcd_comm]
  unfold IsPrimitive; rw [hgcd u z]

private lemma norm_unit_mul' (u : GaussianIntˣ) (z : GaussianInt) :
    ((u : GaussianInt) * z).norm = z.norm := by
  rw [Zsqrtd.norm_mul]
  rcases gaussian_unit_cases u with hu | hu | hu | hu <;> (rw [hu, gnorm_eq]; norm_num)

/-- Exact 4-unit collapse of `∑_{z ∈ gBoxAll D₀ D₁, IsPrimitive (w * z)}` for arbitrary
Grössencharacter `gGrossenCharM χ m`: equals `4 * w^(-1/4) * gGrossenCharM χ m w * ∑_{primary}`
when `IsCompatibleGrossenChar χ m`, and vanishes identically otherwise. -/
theorem sum_gBoxAll_primitive_grossenM_collapse {D₀ D₁ : ℕ} (hD₀ : 2 ≤ D₀)
    (α : ℕ → ℝ) {w : GaussianInt} (hw_pos : 1 ≤ w.norm)
    {q : GaussianInt} (χ : GaussianChen.GaussianChar q) (m : ℤ) :
    (∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsPrimitive (w * z)),
        (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          gGrossenCharM χ m (w * z)) =
      if IsCompatibleGrossenChar χ m then
        (4 : ℂ) * ((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gGrossenCharM χ m w) *
          ∑ z₀ ∈ (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z)),
            (α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              gGrossenCharM χ m z₀
      else 0 := by
  let ui : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
  let uPow : Fin 4 → GaussianIntˣ := fun j => ui ^ (j.val)
  have huPow_inj : Function.Injective (fun j : Fin 4 => (uPow j : GaussianInt)) := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (exfalso; revert h; decide)
  have huPow_surj : ∀ v : GaussianIntˣ, ∃ j : Fin 4, (uPow j : GaussianInt) = (v : GaussianInt) := by
    intro v
    rcases gaussian_unit_cases v with hv | hv | hv | hv
    · exact ⟨0, by rw [hv]; rfl⟩
    · exact ⟨2, by rw [hv]; decide⟩
    · exact ⟨1, by rw [hv]; rfl⟩
    · exact ⟨3, by rw [hv]; decide⟩
  -- Bijection `(Fin 4 × gBoxPrimary_filt) → gBoxAll_filt` via `(j, z₀) ↦ uPow j * z₀`
  let PSet := (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive (w * z))
  let ASet := (gBoxAll D₀ D₁).filter (fun z => IsPrimitive (w * z))
  have hbij : ∑ z ∈ ASet,
      (α z.norm.toNat : ℂ) * ((((w * z).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        gGrossenCharM χ m (w * z) =
      ∑ p ∈ (Finset.univ : Finset (Fin 4)) ×ˢ PSet,
        (α (uPow p.1 * p.2 : GaussianInt).norm.toNat : ℂ) *
          ((((w * (uPow p.1 * p.2 : GaussianInt)).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM χ m (w * (uPow p.1 * p.2 : GaussianInt)) := by
    symm
    refine Finset.sum_bij (fun p _ => ((uPow p.1 : GaussianInt) * p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hz₀⟩
      rcases Finset.mem_filter.mp hz₀ with ⟨hb₀, hpr_wz₀⟩
      rcases mem_gBoxPrimary_iff.mp hb₀ with ⟨_, hpr₀, hodd₀, hlo₀, hhi₀⟩
      refine Finset.mem_filter.mpr ⟨mem_gBoxAll_iff.mpr ⟨isPrimitive_mul_unit_iff'.mpr hpr₀,
        by rw [norm_unit_mul']; exact hodd₀, by rw [norm_unit_mul']; exact hlo₀,
        by rw [norm_unit_mul']; exact hhi₀⟩, ?_⟩
      rw [show w * ((uPow p.1 : GaussianInt) * p.2) = (uPow p.1 : GaussianInt) * (w * p.2) by ring]
      exact isPrimitive_mul_unit_iff'.mpr hpr_wz₀
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨_, hz₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, hz₂⟩
      have hpr₁ := (mem_gBoxPrimary_iff.mp (Finset.mem_filter.mp hz₁).1).1
      have hpr₂ := (mem_gBoxPrimary_iff.mp (Finset.mem_filter.mp hz₂).1).1
      have hlo₁ := (mem_gBoxPrimary_iff.mp (Finset.mem_filter.mp hz₁).1).2.2.2.1
      have hass : Associated p₁.2 p₂.2 := by
        refine ⟨(uPow p₁.1) * (uPow p₂.1)⁻¹, ?_⟩
        have h1 := congrArg (fun t : GaussianInt => (((uPow p₂.1)⁻¹ : GaussianIntˣ) : GaussianInt) * t) heq
        calc p₁.2 * (((uPow p₁.1 * (uPow p₂.1)⁻¹ : GaussianIntˣ) : GaussianInt))
            = (((uPow p₂.1)⁻¹ : GaussianIntˣ) : GaussianInt) * ((uPow p₁.1 : GaussianInt) * p₁.2) := by
              rw [Units.val_mul]; ring
          _ = (((uPow p₂.1)⁻¹ : GaussianIntˣ) : GaussianInt) * ((uPow p₂.1 : GaussianInt) * p₂.2) := h1
          _ = p₂.2 := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hz_eq : p₁.2 = p₂.2 := eq_of_associated_primary hpr₁ hpr₂ hass
      rw [hz_eq] at heq
      have hz₂_ne : p₂.2 ≠ 0 := by intro h0; rw [hz_eq, h0, Zsqrtd.norm_zero] at hlo₁; omega
      have hu_eq : (uPow p₁.1 : GaussianInt) = (uPow p₂.1 : GaussianInt) := mul_right_cancel₀ hz₂_ne heq
      exact Prod.ext (huPow_inj hu_eq) hz_eq
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hb, hpr_wz⟩
      rcases mem_gBoxAll_iff.mp hb with ⟨hpr, hodd, hlo, hhi⟩
      obtain ⟨z₀, ⟨⟨v, hv⟩, hprim₀⟩, _⟩ := exists_unique_primary_associate hodd
      have hz_eq : z = ((v⁻¹ : GaussianIntˣ) : GaussianInt) * z₀ := by
        rw [← hv, mul_comm z, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      obtain ⟨j, hj⟩ := huPow_surj v⁻¹
      have hz₀_mem : z₀ ∈ PSet := by
        have hz₀_eq : z₀ = (v : GaussianInt) * z := by rw [← hv, mul_comm]
        refine Finset.mem_filter.mpr ⟨mem_gBoxPrimary_iff.mpr ⟨hprim₀,
          by rw [hz₀_eq]; exact isPrimitive_mul_unit_iff'.mpr hpr,
          by rw [hz₀_eq, norm_unit_mul']; exact hodd,
          by rw [hz₀_eq, norm_unit_mul']; exact hlo,
          by rw [hz₀_eq, norm_unit_mul']; exact hhi⟩, ?_⟩
        rw [hz₀_eq, show w * ((v : GaussianInt) * z) = (v : GaussianInt) * (w * z) by ring]
        exact isPrimitive_mul_unit_iff'.mpr hpr_wz
      refine ⟨(j, z₀), Finset.mem_product.mpr ⟨Finset.mem_univ j, hz₀_mem⟩, ?_⟩
      rw [hj, ← hz_eq]
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  have hfactor : ∀ (j : Fin 4) (z₀ : GaussianInt),
      (α ((uPow j : GaussianInt) * z₀).norm.toNat : ℂ) *
        ((((w * ((uPow j : GaussianInt) * z₀)).norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
          gGrossenCharM χ m (w * ((uPow j : GaussianInt) * z₀)) =
      gGrossenCharM χ m (uPow j : GaussianInt) *
        (((((w.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gGrossenCharM χ m w) *
          ((α z₀.norm.toNat : ℂ) * (((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM χ m z₀)) := by
    intro j z₀
    have hnorm_uz : ((uPow j : GaussianInt) * z₀).norm = z₀.norm := norm_unit_mul' (uPow j) z₀
    have hnorm_wuz : (w * ((uPow j : GaussianInt) * z₀)).norm = w.norm * z₀.norm := by
      rw [Zsqrtd.norm_mul, hnorm_uz]
    have hpow_mul : ((w.norm * z₀.norm : ℤ) : ℝ) ^ (-(1 : ℝ) / 4) =
        ((w.norm : ℝ) ^ (-(1 : ℝ) / 4)) * ((z₀.norm : ℝ) ^ (-(1 : ℝ) / 4)) := by
      rw [Int.cast_mul, Real.mul_rpow (by exact_mod_cast gnorm_nonneg w) (by exact_mod_cast gnorm_nonneg z₀)]
    rw [hnorm_uz, hnorm_wuz, hpow_mul, Complex.ofReal_mul, gGrossenCharM_mul, gGrossenCharM_mul]
    ring
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
  -- Evaluate `∑ j : Fin 4, gGrossenCharM χ m (uPow j)`
  set ζ : ℂ := gGrossenCharM χ m GaussianChen.gi
  have hgi_eq : (ui : GaussianInt) = GaussianChen.gi := rfl
  have hpow_ζ : ∀ j : Fin 4, gGrossenCharM χ m (uPow j : GaussianInt) = ζ ^ j.val := by
    intro j
    have hu : (uPow j : GaussianInt) = GaussianChen.gi ^ j.val := by
      dsimp only [uPow]; rw [Units.val_pow_eq_pow_val, hgi_eq]
    rw [hu]
    induction j.val with
    | zero => simp [gGrossenCharM_one]
    | succ n ih => rw [pow_succ, pow_succ, gGrossenCharM_mul, ih]
  have hsum4 : ∑ j : Fin 4, gGrossenCharM χ m (uPow j : GaussianInt) = 1 + ζ + ζ ^ 2 + ζ ^ 3 := by
    simp_rw [hpow_ζ, Fin.sum_univ_four]
    simp [pow_zero, pow_one]
  have hζ_iff : ζ = 1 ↔ IsCompatibleGrossenChar χ m := by
    dsimp only [ζ]; unfold gGrossenCharM IsCompatibleGrossenChar
    have hang_gi : gAngCharM m GaussianChen.gi = Complex.I ^ m := by
      unfold gAngCharM gComplexAngCharM
      have hgiC : ((GaussianChen.gi : GaussianInt) : ℂ) = Complex.I := by
        unfold GaussianInt.toComplex GaussianChen.gi; simp
      rw [hgiC, Complex.norm_I, Complex.ofReal_one, div_one]
      simp [Complex.I_ne_zero]
    rw [hang_gi]
  rw [hsum4]
  split_ifs with hcompat
  · have hζ1 : ζ = 1 := hζ_iff.mpr hcompat
    rw [hζ1]; ring
  · have hζ_ne : ζ ≠ 1 := fun h => hcompat (hζ_iff.mp h)
    have hζ4 : ζ ^ 4 = 1 := by
      have hgi4 : (GaussianChen.gi : GaussianInt) ^ 4 = 1 := by decide
      have hmul4 : ∀ n : ℕ, gGrossenCharM χ m (GaussianChen.gi ^ n) = ζ ^ n := by
        intro n
        induction n with
        | zero => simp [gGrossenCharM_one]
        | succ n ih => rw [pow_succ, pow_succ, gGrossenCharM_mul, ih]
      rw [← hmul4 4, hgi4, gGrossenCharM_one]
    have hsum0 : 1 + ζ + ζ ^ 2 + ζ ^ 3 = 0 := by
      have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3) = 0 := by
        calc (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3) = ζ ^ 4 - 1 := by ring
          _ = 0 := by rw [hζ4, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, zero_mul]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
