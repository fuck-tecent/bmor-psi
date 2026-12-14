import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ConvBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs

open scoped BigOperators Classical
open Finset Filter BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect

namespace Chen1978

/-!
# Auxiliary Infrastructure for the Master Switched-Sieve Theorem

Provides elementary counting, multiplicative grid, rectangular cell decomposition,
fiber-weight identities, BJS upper-sieve main-term estimation, and `riRemX` reduction
to `ConvBV.rectangular_conv_bv` plus the non-coprime tail.
-/

/-! ### 1. Elementary Counting, Multiplicative Grid, and Sieve Helpers -/

lemma sw_card_filter_Icc_real_le {N : ℕ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)).card : ℝ) ≤
      (v - u) + 2 := by
  have hsub : (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v) ⊆
      Finset.Icc ⌊u⌋₊ ⌊v⌋₊ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hup, hpv⟩
    refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hpv⟩
    exact_mod_cast (Nat.floor_le hu).trans hup
  have hle : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hc : ((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)).card ≤
      ⌊v⌋₊ + 1 - ⌊u⌋₊ := by
    have h1 := Finset.card_le_card hsub
    rwa [Nat.card_Icc] at h1
  have hcR : (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)).card : ℝ) ≤
      (⌊v⌋₊ : ℝ) + 1 - (⌊u⌋₊ : ℝ) := by
    have h2 : (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)).card : ℝ) ≤
        ((⌊v⌋₊ + 1 - ⌊u⌋₊ : ℕ) : ℝ) := by exact_mod_cast hc
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h2
  have hv_bd : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (hu.trans huv)
  have hu_bd : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  linarith

lemma sw_card_filter_Ioc_mul_le {N m : ℕ} {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ)).card : ℝ) ≤
      (m : ℝ) * (Δ - 1) := by
  have hsub : (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ) ⊆
      Finset.Ioc m ⌊(m : ℝ) * Δ⌋₊ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hmp, hpΔ⟩
    exact Finset.mem_Ioc.mpr ⟨by exact_mod_cast hmp, Nat.le_floor hpΔ⟩
  have hm_le : m ≤ ⌊(m : ℝ) * Δ⌋₊ :=
    Nat.le_floor (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
  have hc : ((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ)).card ≤
      ⌊(m : ℝ) * Δ⌋₊ - m := by
    have h1 := Finset.card_le_card hsub
    rwa [Nat.card_Ioc] at h1
  have hcR : (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
      (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ)).card : ℝ) ≤
      (⌊(m : ℝ) * Δ⌋₊ : ℝ) - (m : ℝ) := by
    have h2 : (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
        (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ)).card : ℝ) ≤
        ((⌊(m : ℝ) * Δ⌋₊ - m : ℕ) : ℝ) := by exact_mod_cast hc
    rwa [Nat.cast_sub hm_le] at h2
  have hfl : (⌊(m : ℝ) * Δ⌋₊ : ℝ) ≤ (m : ℝ) * Δ := Nat.floor_le (by positivity)
  linarith

noncomputable def swGridPt (N : ℕ) (η Δ : ℝ) (j : ℕ) : ℝ :=
  (N : ℝ) ^ η * Δ ^ j

lemma swGridPt_pos {N : ℕ} {η Δ : ℝ} (hN : 1 ≤ N) (hΔ : 0 < Δ) (j : ℕ) :
    0 < swGridPt N η Δ j := by
  unfold swGridPt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

lemma swGridPt_succ (N : ℕ) (η Δ : ℝ) (j : ℕ) :
    swGridPt N η Δ (j + 1) = Δ * swGridPt N η Δ j := by
  unfold swGridPt; rw [pow_succ]; ring

lemma swGridPt_strictMono {N : ℕ} {η Δ : ℝ} (hN : 1 ≤ N) (hΔ : 1 < Δ) :
    StrictMono (swGridPt N η Δ) := by
  intro i j hij
  unfold swGridPt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hΔ hij) (Real.rpow_pos_of_pos hNpos η)

lemma swGridPt_unique_index {N : ℕ} {η Δ x : ℝ} (hN : 1 ≤ N) (hΔ : 1 < Δ)
    {j₁ j₂ : ℕ}
    (h₁ : swGridPt N η Δ j₁ ≤ x ∧ x < swGridPt N η Δ (j₁ + 1))
    (h₂ : swGridPt N η Δ j₂ ≤ x ∧ x < swGridPt N η Δ (j₂ + 1)) :
    j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : swGridPt N η Δ (j₁ + 1) ≤ swGridPt N η Δ j₂ :=
      (swGridPt_strictMono hN hΔ).monotone (Nat.succ_le_of_lt hlt)
    linarith [h₁.2, h₂.1]
  · have hle : swGridPt N η Δ (j₂ + 1) ≤ swGridPt N η Δ j₁ :=
      (swGridPt_strictMono hN hΔ).monotone (Nat.succ_le_of_lt hgt)
    linarith [h₂.2, h₁.1]

lemma swGridPt_exists_index {N : ℕ} {η Δ x : ℝ}
    (hx_lo : (N : ℝ) ^ η ≤ x) :
    ∀ J_max : ℕ, x < swGridPt N η Δ J_max →
      ∃ j ∈ Finset.range J_max, swGridPt N η Δ j ≤ x ∧ x < swGridPt N η Δ (j + 1)
  | 0, hlt => by
      simp only [swGridPt, pow_zero, mul_one] at hlt
      linarith
  | k + 1, hlt => by
      rcases lt_or_ge x (swGridPt N η Δ k) with hlt_k | hge_k
      · obtain ⟨j, hj, hjl, hjr⟩ := swGridPt_exists_index hx_lo k hlt_k
        exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hjl, hjr⟩
      · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hge_k, hlt⟩

private lemma log_one_add_ge_half_sw {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at h1
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [h1x.ne']; ring]
    exact div_le_div_of_nonneg_left hx0 h1x (by linarith)
  linarith

lemma swGridPt_Jmax_props {N B_nat : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη : 0 ≤ η) (hlog1 : 1 ≤ Real.log (N : ℝ)) :
    let Δ := 1 + 1 / (Real.log (N : ℝ)) ^ B_nat
    let J_max := Nat.ceil (Real.log (N : ℝ) / Real.log Δ) + 1
    1 < Δ ∧ Δ ≤ 2 ∧ (N : ℝ) < swGridPt N η Δ J_max ∧
      (J_max : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (B_nat + 1) := by
  intro Δ J_max
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpow_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ B_nat := one_le_pow₀ hlog1
  set x : ℝ := 1 / (Real.log (N : ℝ)) ^ B_nat
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one (by positivity)]; exact hpow_ge1
  have hΔ1 : 1 < Δ := by dsimp [Δ]; linarith
  have hΔ2 : Δ ≤ 2 := by dsimp [Δ]; linarith
  have hlogΔ_ge : x / 2 ≤ Real.log Δ := log_one_add_ge_half_sw hx0.le hx1
  have hlogΔ_pos : 0 < Real.log Δ := lt_of_lt_of_le (by positivity) hlogΔ_ge
  have hJ_gt : Real.log (N : ℝ) / Real.log Δ < (J_max : ℝ) := by
    dsimp [J_max]
    have h1 : Real.log (N : ℝ) / Real.log Δ ≤ (Nat.ceil (Real.log (N : ℝ) / Real.log Δ) : ℝ) :=
      Nat.le_ceil _
    push_cast
    linarith
  have hlogN_lt : Real.log (N : ℝ) < Real.log (Δ ^ J_max) := by
    rw [Real.log_pow]
    exact (div_lt_iff₀ hlogΔ_pos).mp hJ_gt
  have hN_lt_pow : (N : ℝ) < Δ ^ J_max :=
    (Real.log_lt_log_iff hNpos (pow_pos (by linarith) _)).mp hlogN_lt
  have hN_lt_grid : (N : ℝ) < swGridPt N η Δ J_max := by
    unfold swGridPt
    have hNη : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη
    nlinarith [pow_pos (by linarith : (0 : ℝ) < Δ) J_max]
  have hJ_le : (J_max : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (B_nat + 1) := by
    dsimp [J_max]
    have hceil : (Nat.ceil (Real.log (N : ℝ) / Real.log Δ) : ℝ) <
        Real.log (N : ℝ) / Real.log Δ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_pos.le hlogΔ_pos.le)
    have hdiv : Real.log (N : ℝ) / Real.log Δ ≤ 2 * (Real.log (N : ℝ)) ^ (B_nat + 1) := by
      calc Real.log (N : ℝ) / Real.log Δ
          ≤ Real.log (N : ℝ) / (x / 2) :=
            div_le_div_of_nonneg_left hlog_pos.le (by positivity) hlogΔ_ge
        _ = 2 * (Real.log (N : ℝ)) ^ (B_nat + 1) := by
            dsimp [x]; rw [pow_succ]; field_simp [hlog_pos.ne']
    have hpow_ge1' : 1 ≤ (Real.log (N : ℝ)) ^ (B_nat + 1) := one_le_pow₀ hlog1
    push_cast
    linarith
  exact ⟨hΔ1, hΔ2, hN_lt_grid, hJ_le⟩

private lemma prod_totient_of_prime_finset_sw {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient_sw {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd ChenCore.chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_sw (fun p hp => (hR p hp).1),
    Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 := (hR p hp).2
  simp only [ChenCore.chenG, hp2, ↓reduceIte, one_div,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn_sw {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) :
        Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases Finset.mem_product.mp h₁ with ⟨hS₁, hT₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := Finset.mem_powerset.mp hS₁
  have hS₂Q := Finset.mem_powerset.mp hS₂
  have hT₁P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
  have hT₂P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₁Q hT₁P hp)),
      ← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (Finset.disjoint_left.mp hdisj (hS₁Q hp))
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (Finset.disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (Finset.disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (Finset.disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

private lemma dvd_sub_iff_mod_eq_sw {N m q : ℕ} (hm : m ≤ N) :
    q ∣ (N - m) ↔ Nat.mod m q = Nat.mod N q := by
  change q ∣ (N - m) ↔ m ≡ N [MOD q]
  constructor
  · intro hd
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right m
    rw [Nat.sub_add_cancel hm, zero_add] at h1
    exact h1.symm
  · intro hmod
    exact Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.add_right_cancel' m (by rw [Nat.sub_add_cancel hm, zero_add]; exact hmod.symm))

private lemma coprime_mod_of_coprime_sw {N q : ℕ} (h : Nat.Coprime N q) :
    Nat.Coprime (Nat.mod N q) q := by
  change (N % q).gcd q = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

private lemma sum_biUnion_le_of_nonneg_sw {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t a) ((s.biUnion t) \ t a) := disjoint_sdiff_self_right
    have hun : t a ∪ (s.biUnion t) = t a ∪ ((s.biUnion t) \ t a) :=
      (Finset.union_sdiff_self_eq_union).symm
    rw [hun, Finset.sum_union hdisj]
    have hsdiff : ∑ b ∈ (s.biUnion t) \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b _ _ => hf b
    linarith

/-! ### 2. Rectangular Cell Decomposition and Fiber Weight -/

noncomputable def swCellJSet (N : ℕ) (η Δ : ℝ) (J_max : ℕ) : Finset ℕ :=
  (Finset.range J_max).filter (fun j => swGridPt N η Δ j ≤ (N : ℝ) ^ (1 - η))

noncomputable def swCellLSet (N : ℕ) (η P_max Δ : ℝ) (J_max : ℕ) : Finset ℕ :=
  (Finset.range J_max).filter (fun l => swGridPt N η Δ l ≤ P_max)

noncomputable def swCellM1 (N : ℕ) (η Δ : ℝ) (l : ℕ) : ℕ :=
  ⌊swGridPt N η Δ (l + 1)⌋₊

noncomputable def swCellM2 (N : ℕ) (η P_max Δ : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (min P_max ((N : ℝ) / swGridPt N η Δ (j + 1))) - 1

noncomputable def swCellK (N : ℕ) (η Δ : ℝ) (j : ℕ) : ℕ :=
  Nat.ceil (swGridPt N η Δ (j + 1)) - 1

noncomputable def swActiveCells (N : ℕ) (η P_max Δ : ℝ) (J_max : ℕ) : Finset (ℕ × ℕ) :=
  (swCellJSet N η Δ J_max ×ˢ swCellLSet N η P_max Δ J_max).filter
    (fun jl => swCellM1 N η Δ jl.2 < swCellM2 N η P_max Δ jl.1)

noncomputable def swCellB (N : ℕ) (η Δ : ℝ) (W : ℕ → ℕ → ℝ) (j l a : ℕ) : ℝ :=
  if a ∈ Finset.Icc (1 : ℕ) N ∧ swGridPt N η Δ j ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (j + 1) then
    ∑ m ∈ (Finset.Icc (1 : ℕ) N).filter (fun m : ℕ =>
      swGridPt N η Δ l ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (l + 1)), W a m
  else 0

noncomputable def swCellFiberWeight (N : ℕ) (η P_max Δ : ℝ) (J_max : ℕ)
    (W : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ jl ∈ swActiveCells N η P_max Δ J_max,
    ∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
      ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
        if N - p * a = n then swCellB N η Δ W jl.1 jl.2 a else 0

noncomputable def swInteriorMass (N : ℕ) (η P_max Δ : ℝ) (J_max : ℕ)
    (W : ℕ → ℕ → ℝ) : ℝ :=
  ∑ jl ∈ swActiveCells N η P_max Δ J_max,
    ∑ _p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
      ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1), swCellB N η Δ W jl.1 jl.2 a

lemma swCellB_nonneg {N : ℕ} {η Δ : ℝ} {W : ℕ → ℕ → ℝ}
    (hW_nn : ∀ a m, 0 ≤ W a m) (j l a : ℕ) : 0 ≤ swCellB N η Δ W j l a := by
  unfold swCellB
  split_ifs
  · exact Finset.sum_nonneg fun m _ => hW_nn a m
  · exact le_rfl

lemma swCellB_le_Cb {N : ℕ} {η Δ C_b : ℝ} {W : ℕ → ℕ → ℝ}
    (hCb : 0 ≤ C_b) (hW_nn : ∀ a m, 0 ≤ W a m)
    (hW_sum : ∀ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m ≤ C_b) (j l a : ℕ) :
    swCellB N η Δ W j l a ≤ C_b := by
  unfold swCellB
  split_ifs with h
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun m _ _ => hW_nn a m).trans (hW_sum a h.1)
  · exact hCb

lemma swCellFiberWeight_nonneg {N : ℕ} {η P_max Δ : ℝ} {J_max : ℕ} {W : ℕ → ℕ → ℝ}
    (hW_nn : ∀ a m, 0 ≤ W a m) (n : ℕ) :
    0 ≤ swCellFiberWeight N η P_max Δ J_max W n := by
  unfold swCellFiberWeight
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact swCellB_nonneg hW_nn _ _ _; exact le_rfl]

lemma swInteriorMass_nonneg {N : ℕ} {η P_max Δ : ℝ} {J_max : ℕ} {W : ℕ → ℕ → ℝ}
    (hW_nn : ∀ a m, 0 ≤ W a m) :
    0 ≤ swInteriorMass N η P_max Δ J_max W := by
  unfold swInteriorMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => swCellB_nonneg hW_nn _ _ _

lemma sw_le_cellM2_iff {N : ℕ} {η P_max Δ : ℝ} {j p : ℕ}
    (hN : 1 ≤ N) (hΔ : 0 < Δ) (hP : 0 < P_max) :
    p ≤ swCellM2 N η P_max Δ j ↔ (p : ℝ) < min P_max ((N : ℝ) / swGridPt N η Δ (j + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hApos : 0 < swGridPt N η Δ (j + 1) := swGridPt_pos hN hΔ (j + 1)
  have hy_pos : 0 < min P_max ((N : ℝ) / swGridPt N η Δ (j + 1)) :=
    lt_min hP (div_pos hNpos hApos)
  have hceil_pos : 1 ≤ Nat.ceil (min P_max ((N : ℝ) / swGridPt N η Δ (j + 1))) :=
    Nat.ceil_pos.mpr hy_pos
  unfold swCellM2
  rw [← Nat.lt_ceil]
  omega

lemma sw_le_cellK_iff {N : ℕ} {η Δ : ℝ} {j a : ℕ}
    (hN : 1 ≤ N) (hΔ : 0 < Δ) :
    a ≤ swCellK N η Δ j ↔ (a : ℝ) < swGridPt N η Δ (j + 1) := by
  have hceil_pos : 1 ≤ Nat.ceil (swGridPt N η Δ (j + 1)) :=
    Nat.ceil_pos.mpr (swGridPt_pos hN hΔ (j + 1))
  unfold swCellK
  rw [← Nat.lt_ceil]
  omega

lemma sw_cell_prod_lt_N {N : ℕ} {η P_max Δ : ℝ} {j p a : ℕ}
    (hN : 1 ≤ N) (hΔ : 0 < Δ) (hP : 0 < P_max)
    (hp : p ≤ swCellM2 N η P_max Δ j) (ha : a ≤ swCellK N η Δ j) :
    p * a < N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hApos : 0 < swGridPt N η Δ (j + 1) := swGridPt_pos hN hΔ (j + 1)
  have hp_lt : (p : ℝ) < (N : ℝ) / swGridPt N η Δ (j + 1) :=
    ((sw_le_cellM2_iff hN hΔ hP).mp hp).trans_le (min_le_right _ _)
  have ha_lt : (a : ℝ) < swGridPt N η Δ (j + 1) := (sw_le_cellK_iff hN hΔ).mp ha
  have hpa_lt : (p : ℝ) * (a : ℝ) < (N : ℝ) := by
    calc (p : ℝ) * (a : ℝ)
        ≤ ((N : ℝ) / swGridPt N η Δ (j + 1)) * (a : ℝ) :=
          mul_le_mul_of_nonneg_right hp_lt.le (Nat.cast_nonneg a)
      _ < ((N : ℝ) / swGridPt N η Δ (j + 1)) * swGridPt N η Δ (j + 1) :=
          mul_lt_mul_of_pos_left ha_lt (div_pos hNpos hApos)
      _ = (N : ℝ) := div_mul_cancel₀ _ hApos.ne'
  exact_mod_cast hpa_lt

lemma sw_sum_cellFiberWeight_filter {N : ℕ} {η P_max Δ : ℝ} {J_max : ℕ}
    {W : ℕ → ℕ → ℝ} (hN : 1 ≤ N) (hΔ : 0 < Δ) (hP : 0 < P_max)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.range (N + 1)).filter P, swCellFiberWeight N η P_max Δ J_max W n =
      ∑ jl ∈ swActiveCells N η P_max Δ J_max,
        ∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
          ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
            if P (N - p * a) then swCellB N η Δ W jl.1 jl.2 a else 0 := by
  unfold swCellFiberWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jl _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hp_le : p ≤ swCellM2 N η P_max Δ jl.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have ha_le : a ≤ swCellK N η Δ jl.1 := (Finset.mem_Icc.mp ha).2
  have hlt : N - p * a < N + 1 := by
    have := sw_cell_prod_lt_N hN hΔ hP hp_le ha_le; omega
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range, hlt, true_and]

lemma sw_sieveDivMass_cellFiberWeight_eq {N : ℕ} {η P_max Δ : ℝ} {J_max : ℕ}
    {W : ℕ → ℕ → ℝ} (hN : 1 ≤ N) (hΔ : 0 < Δ) (hP : 0 < P_max) (q : ℕ) :
    sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W) q =
      ∑ jl ∈ swActiveCells N η P_max Δ J_max,
        ∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
          ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
            if Nat.mod (p * a) q = Nat.mod N q then swCellB N η Δ W jl.1 jl.2 a else 0 := by
  unfold sieveDivMass
  rw [sw_sum_cellFiberWeight_filter hN hΔ hP (fun n => q ∣ n)]
  refine Finset.sum_congr rfl fun jl _ => Finset.sum_congr rfl fun p hp =>
    Finset.sum_congr rfl fun a ha => ?_
  have hpa : p * a ≤ N := (sw_cell_prod_lt_N hN hΔ hP
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_Icc.mp ha).2).le
  simp only [dvd_sub_iff_mod_eq_sw hpa]

lemma swCellB_sum_over_K_eq_Icc {N : ℕ} (η : ℝ) {Δ : ℝ} (W : ℕ → ℕ → ℝ)
    (hN : 1 ≤ N) (hΔ : 0 < Δ) (j l : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ j), swCellB N η Δ W j l a * f a =
      ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N,
        if (swGridPt N η Δ j ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (j + 1)) ∧
           (swGridPt N η Δ l ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (l + 1))
        then W a m * f a else 0 := by
  have hstep1 : ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ j), swCellB N η Δ W j l a * f a =
      ∑ a ∈ Finset.Icc (1 : ℕ) N, swCellB N η Δ W j l a * f a := by
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro a _ hnot
      unfold swCellB
      split_ifs with h
      · exfalso; exact hnot h.1
      · ring
    · intro a ha hnot
      unfold swCellB
      split_ifs with h
      · exfalso
        apply hnot
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, (sw_le_cellK_iff hN hΔ).mpr h.2.2⟩
      · ring
    · intro _ _ _; rfl
  rw [hstep1]
  refine Finset.sum_congr rfl fun a ha => ?_
  unfold swCellB
  by_cases ha_in : swGridPt N η Δ j ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (j + 1)
  · simp only [ha, ha_in, and_self, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by
      by_cases hm : swGridPt N η Δ l ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (l + 1)
      · simp [hm]
      · simp [hm]
  · simp only [ha, ha_in, and_false, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-! ### 3. Remainder Reduction (`riRemX` to `ConvBV` + Non-Coprime Tail) -/

private lemma sum_inv_totient_not_coprime_le_sw {N Q_lim m : ℕ} {η : ℝ}
    (hN : 2 ≤ N) (hη : 0 < η) (hQ1 : 1 ≤ Q_lim) (hQN : Q_lim ≤ N)
    (hlog1 : 1 ≤ Real.log (N : ℝ))
    (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (hm_rough : ∀ r ∈ m.primeFactors, (N : ℝ) ^ η ≤ (r : ℝ)) :
    ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => ¬ Nat.Coprime m q),
        (1 : ℝ) / (q.totient : ℝ) ≤
      (4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hcard_pf : (m.primeFactors.card : ℝ) ≤ 1 / η := by
    have hprod_le : (∏ r ∈ m.primeFactors, (r : ℝ)) ≤ (N : ℝ) := by
      have hnat : (∏ r ∈ m.primeFactors, r) ≤ m :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
      rw [← Nat.cast_prod]
      exact_mod_cast hnat.trans hmN
    have hpow_le : (N : ℝ) ^ (η * (m.primeFactors.card : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
      calc (N : ℝ) ^ (η * (m.primeFactors.card : ℝ))
          = ((N : ℝ) ^ η) ^ m.primeFactors.card := by
              rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
        _ = ∏ _r ∈ m.primeFactors, (N : ℝ) ^ η := (Finset.prod_const _).symm
        _ ≤ ∏ r ∈ m.primeFactors, (r : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) hm_rough
        _ ≤ (N : ℝ) := hprod_le
        _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    have hexp : η * (m.primeFactors.card : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_left_iff hNgt1).mp hpow_le
    rw [le_div_iff₀ hη]; linarith
  have hsub : (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => ¬ Nat.Coprime m q) ⊆
      m.primeFactors.biUnion (fun r => (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hnc⟩
    have hgcd_ne1 : Nat.gcd m q ≠ 1 := hnc
    set r := (Nat.gcd m q).minFac
    have hrP : r.Prime := Nat.minFac_prime hgcd_ne1
    have hrgcd : r ∣ Nat.gcd m q := Nat.minFac_dvd _
    have hrm : r ∣ m := dvd_trans hrgcd (Nat.gcd_dvd_left m q)
    have hrq : r ∣ q := dvd_trans hrgcd (Nat.gcd_dvd_right m q)
    exact Finset.mem_biUnion.mpr ⟨r,
      Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩,
      Finset.mem_filter.mpr ⟨hqI, hrq⟩⟩
  have hstep1 :
      ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => ¬ Nat.Coprime m q),
          (1 : ℝ) / (q.totient : ℝ) ≤
      ∑ r ∈ m.primeFactors, ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q),
        (1 : ℝ) / (q.totient : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_biUnion_le_of_nonneg_sw fun _ => by positivity)
  have hinner : ∀ r ∈ m.primeFactors,
      ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q), (1 : ℝ) / (q.totient : ℝ) ≤
      4 * Real.exp 1 * Real.log (N : ℝ) / (N : ℝ) ^ η := by
    intro r hr
    have hrP : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ge : (N : ℝ) ^ η ≤ (r : ℝ) := hm_rough r hr
    have hmap : ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q),
          (1 : ℝ) / (q.totient : ℝ) ≤
        ∑ k ∈ Finset.Icc (1 : ℕ) Q_lim, (1 : ℝ) / ((r * k).totient : ℝ) := by
      have hinj : Set.InjOn (fun q : ℕ => q / r)
          (((Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q) : Finset ℕ) : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hq₁).2
        have h2 := (Finset.mem_filter.mp hq₂).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hmaps : ∀ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q),
          q / r ∈ Finset.Icc (1 : ℕ) Q_lim := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqI, hrq⟩
        rcases Finset.mem_Icc.mp hqI with ⟨hq1, hqQ⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq1 hrq) hrP.pos,
          (Nat.div_le_self q r).trans hqQ⟩
      calc ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q), (1 : ℝ) / (q.totient : ℝ)
          = ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q),
              (1 : ℝ) / ((r * (q / r)).totient : ℝ) :=
            Finset.sum_congr rfl fun q hq => by rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hq).2]
        _ = ∑ k ∈ ((Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q)).image (fun q => q / r),
              (1 : ℝ) / ((r * k).totient : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((r * k).totient : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) Q_lim, (1 : ℝ) / ((r * k).totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ => by positivity
    have htot := ExceptionalModuli.sum_inv_totient_mul_le r Q_lim hrP.one_le hQ1
    have hlogQ : 1 + Real.log (Q_lim : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 : Real.log (Q_lim : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQN)
      linarith
    have hphi_ge : (N : ℝ) ^ η / 2 ≤ (r.totient : ℝ) := by
      rw [Nat.totient_prime hrP, Nat.cast_sub hrP.one_le, Nat.cast_one]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrP.two_le
      linarith
    calc ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => r ∣ q), (1 : ℝ) / (q.totient : ℝ)
        ≤ Real.exp 1 * (1 + Real.log (Q_lim : ℝ)) / (r.totient : ℝ) := hmap.trans htot
      _ ≤ Real.exp 1 * (2 * Real.log (N : ℝ)) / ((N : ℝ) ^ η / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hlogQ (Real.exp_pos 1).le)
            (by positivity) hphi_ge
      _ = 4 * Real.exp 1 * Real.log (N : ℝ) / (N : ℝ) ^ η := by ring
  calc ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => ¬ Nat.Coprime m q),
          (1 : ℝ) / (q.totient : ℝ)
      ≤ ∑ _r ∈ m.primeFactors, (4 * Real.exp 1 * Real.log (N : ℝ) / (N : ℝ) ^ η) :=
        hstep1.trans (Finset.sum_le_sum hinner)
    _ = (m.primeFactors.card : ℝ) * (4 * Real.exp 1 * Real.log (N : ℝ) / (N : ℝ) ^ η) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / η) * (4 * Real.exp 1 * Real.log (N : ℝ) / (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_right hcard_pf (by positivity)
    _ = (4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η := by ring

lemma sw_riRemX_cells_le {N J_max : ℕ} {η P_max Δ σ_sw u₀ z D_sieve : ℝ}
    {W : ℕ → ℕ → ℝ} {Q P' : Finset ℕ}
    (hdisj : Disjoint Q P') (hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀)
    (hN : 2 ≤ N) (hη : 0 < η) (hΔ : 1 < Δ) (hP_lo : (N : ℝ) ^ η ≤ P_max)
    (hlog1 : 1 ≤ Real.log (N : ℝ))
    (hσ_pos : 0 < σ_sw) (hσ_lt1 : σ_sw ≤ 1)
    (hD_eq : D_sieve = (N : ℝ) ^ σ_sw / SieveDirect.prodSmallPrimes u₀)
    (hW_nn : ∀ a m, 0 ≤ W a m)
    (hW_supp : ∀ a m, W a m ≠ 0 →
      (N : ℝ) ^ η ≤ (a : ℝ) ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
      (∀ p ∈ a.primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) ∧
      (N : ℝ) ^ η ≤ (m : ℝ) ∧ (m : ℝ) ≤ P_max)
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter (DPlus D_sieve),
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    let Q_lim := ⌊(N : ℝ) ^ σ_sw⌋₊
    SieveDirect.riRemX (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W)
        (gProd ChenCore.chenG) (swInteriorMass N η P_max Δ J_max W) Q P' (DPlus D_sieve) ≤
      (∑ jl ∈ swActiveCells N η P_max Δ J_max,
        ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim,
          ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1))
            (swCellK N η Δ jl.1) (swCellB N η Δ W jl.1 jl.2) q) +
      ((4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η) *
        swInteriorMass N η P_max Δ J_max W := by
  intro Q_lim
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hΔ0 : 0 < Δ := by linarith
  have hPpos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos η) hP_lo
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hD_nn : 0 ≤ D_sieve := by
    rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  have hQlim1 : 1 ≤ Q_lim := Nat.le_floor (Real.one_le_rpow hNge1 hσ_pos.le)
  have hQlimN : Q_lim ≤ N := Nat.floor_le_of_le <| by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNge1 hσ_lt1
  set dom := Q.powerset ×ˢ P'.powerset.filter (DPlus D_sieve)
  let X_noncop : ℕ → ℝ := fun q =>
    ∑ jl ∈ swActiveCells N η P_max Δ J_max,
      ∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
        ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
          if ¬ Nat.Coprime (p * a) q then swCellB N η Δ W jl.1 jl.2 a else 0
  have hXnc_nn_all : ∀ q : ℕ, 0 ≤ X_noncop q := fun q =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => by
      by_cases hc : Nat.Coprime (p * a) q
      · simp [hc]
      · simp [hc, swCellB_nonneg hW_nn]
  let F : ℕ → ℝ := fun q =>
    (∑ jl ∈ swActiveCells N η P_max Δ J_max,
      ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1))
        (swCellK N η Δ jl.1) (swCellB N η Δ W jl.1 jl.2) q) +
    (1 / (q.totient : ℝ)) * X_noncop q
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc (1 : ℕ) Q_lim := by
    intro ST hST
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hq_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).pos
    have hq_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ σ_sw :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ)
          < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ σ_sw := by
            rw [hD_eq]; field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne']
    exact Finset.mem_Icc.mpr ⟨hq_pos, Nat.le_floor hq_lt.le⟩
  have hterm : ∀ ST ∈ dom,
      |sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W)
          (∏ p ∈ ST.1 ∪ ST.2, p) -
        gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) * swInteriorMass N η P_max Δ J_max W| ≤
      F (∏ p ∈ ST.1 ∪ ST.2, p) := by
    intro ST hST
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    set R := ST.1 ∪ ST.2
    set q := ∏ p ∈ R, p
    have hR_sift : ∀ p ∈ R, p ∈ ChenCore.siftPrimes N 1 z := fun p hp =>
      hQP ▸ Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
    have hR_prop : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N := fun p hp => by
      rcases Finset.mem_filter.mp (hR_sift p hp) with ⟨_, hpP, hp2, hpnd⟩
      rw [mul_one] at hpnd
      exact ⟨hpP, hp2, hpnd⟩
    have hq_pos : 0 < q := Finset.prod_pos fun p hp => (hR_prop p hp).1.pos
    have hcop_Nq : Nat.Coprime N q := Nat.Coprime.prod_right fun p hp =>
      ((hR_prop p hp).1.coprime_iff_not_dvd.mpr (hR_prop p hp).2.2).symm
    have hg_eq : gProd ChenCore.chenG q = 1 / (q.totient : ℝ) :=
      gProd_chenG_eq_inv_totient_sw fun p hp => ⟨(hR_prop p hp).1, (hR_prop p hp).2.1⟩
    set c := Nat.mod N q
    have hc_lt : c < q := Nat.mod_lt N hq_pos
    have hc_cop : Nat.Coprime c q := coprime_mod_of_coprime_sw hcop_Nq
    let X_cop : ℝ :=
      ∑ jl ∈ swActiveCells N η P_max Δ J_max,
        ∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
          ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
            if Nat.Coprime (p * a) q then swCellB N η Δ W jl.1 jl.2 a else 0
    have hX_split : swInteriorMass N η P_max Δ J_max W = X_cop + X_noncop q := by
      unfold swInteriorMass
      dsimp only [X_cop, X_noncop]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jl _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    have htri : |sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W) q -
        (1 / (q.totient : ℝ)) * swInteriorMass N η P_max Δ J_max W| ≤
        |sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W) q -
          (1 / (q.totient : ℝ)) * X_cop| +
        (1 / (q.totient : ℝ)) * X_noncop q := by
      rw [hX_split, mul_add]
      have hrew : sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W) q -
            ((1 / (q.totient : ℝ)) * X_cop + (1 / (q.totient : ℝ)) * X_noncop q) =
          (sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W) q -
            (1 / (q.totient : ℝ)) * X_cop) +
          (-((1 / (q.totient : ℝ)) * X_noncop q)) := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (hXnc_nn_all q))]
    have hcop_err : |sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W) q -
        (1 / (q.totient : ℝ)) * X_cop| ≤
        ∑ jl ∈ swActiveCells N η P_max Δ J_max,
          ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1))
            (swCellK N η Δ jl.1) (swCellB N η Δ W jl.1 jl.2) q := by
      rw [sw_sieveDivMass_cellFiberWeight_eq hN1 hΔ0 hPpos q]
      dsimp only [X_cop]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun jl _ => ?_)
      exact ConvBV.abs_conv_sub_main_le_convAPError
        (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1))
        (swCellK N η Δ jl.1) (swCellB N η Δ W jl.1 jl.2) hc_lt hc_cop
    rw [hg_eq]
    dsimp only [F]
    linarith
  have hF_nn : ∀ q ∈ Finset.Icc (1 : ℕ) Q_lim, 0 ≤ F q := fun q _ => by
    dsimp only [F]
    exact (add_nonneg
      (Finset.sum_nonneg fun _ _ => ConvBV.convAPError_nonneg _ _ _ _)
      (mul_nonneg (by positivity) (hXnc_nn_all q)))
  have hR2_le : ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim, (1 / (q.totient : ℝ)) * X_noncop q ≤
      ((4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η) *
        swInteriorMass N η P_max Δ J_max W := by
    have hswap : ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim, (1 / (q.totient : ℝ)) * X_noncop q =
        ∑ jl ∈ swActiveCells N η P_max Δ J_max,
          ∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
            ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
              swCellB N η Δ W jl.1 jl.2 a *
                ∑ q ∈ (Finset.Icc (1 : ℕ) Q_lim).filter (fun q => ¬ Nat.Coprime (p * a) q),
                  (1 : ℝ) / (q.totient : ℝ) := by
      dsimp only [X_noncop]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jl _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [hswap]
    unfold swInteriorMass
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun jl _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases hb0 : swCellB N η Δ W jl.1 jl.2 a = 0
    · simp [hb0]
    · have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have ha_icc := Finset.mem_Icc.mp ha
      have hpa1 : 1 ≤ p * a := Nat.mul_pos hp_prime.pos ha_icc.1
      have hpaN : p * a ≤ N := (sw_cell_prod_lt_N hN1 hΔ0 hPpos hp_ioc.2 ha_icc.2).le
      have hp_ge : (N : ℝ) ^ η ≤ (p : ℝ) := by
        have h1 : swGridPt N η Δ (jl.2 + 1) < (p : ℝ) :=
          (Nat.floor_lt (swGridPt_pos hN1 hΔ0 _).le).mp hp_ioc.1
        have h2 : (N : ℝ) ^ η ≤ swGridPt N η Δ (jl.2 + 1) := by
          unfold swGridPt
          have hpow1 : (1 : ℝ) ≤ Δ ^ (jl.2 + 1) := one_le_pow₀ hΔ.le
          nlinarith [Real.rpow_pos_of_pos hNpos η]
        linarith
      have ha_rough : ∀ r ∈ a.primeFactors, (N : ℝ) ^ η ≤ (r : ℝ) := by
        unfold swCellB at hb0
        by_cases hcond : a ∈ Finset.Icc (1 : ℕ) N ∧ swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧
            (a : ℝ) < swGridPt N η Δ (jl.1 + 1)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)] at hb0
          obtain ⟨m, _, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
          exact (hW_supp a m hmne).2.2.1
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at hb0
          exact absurd rfl hb0
      have hpa_rough : ∀ r ∈ (p * a).primeFactors, (N : ℝ) ^ η ≤ (r : ℝ) := by
        intro r hr
        rw [Nat.primeFactors_mul hp_prime.ne_zero (by omega), Finset.mem_union] at hr
        rcases hr with hrp | hra
        · rw [hp_prime.primeFactors, Finset.mem_singleton] at hrp
          subst hrp; exact hp_ge
        · exact ha_rough r hra
      have hinner := sum_inv_totient_not_coprime_le_sw hN hη hQlim1 hQlimN hlog1 hpa1 hpaN hpa_rough
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hinner (swCellB_nonneg hW_nn jl.1 jl.2 a)
  have hsum_F : ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim, F q =
      (∑ jl ∈ swActiveCells N η P_max Δ J_max,
        ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim,
          ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1))
            (swCellK N η Δ jl.1) (swCellB N η Δ W jl.1 jl.2) q) +
      ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim, (1 / (q.totient : ℝ)) * X_noncop q := by
    dsimp only [F]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [SieveDirect.riRemX, ← Finset.sum_product']
  calc ∑ ST ∈ dom, |sieveDivMass (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W)
            (∏ p ∈ ST.1 ∪ ST.2, p) -
          gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) * swInteriorMass N η P_max Δ J_max W|
      ≤ ∑ ST ∈ dom, F (∏ p ∈ ST.1 ∪ ST.2, p) := Finset.sum_le_sum hterm
    _ = ∑ q ∈ dom.image (fun ST => ∏ p ∈ ST.1 ∪ ST.2, p), F q :=
        (Finset.sum_image (prod_union_injOn_sw hdisj hprime (DPlus D_sieve))).symm
    _ ≤ ∑ q ∈ Finset.Icc (1 : ℕ) Q_lim, F q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun q hq _ => hF_nn q hq
    _ ≤ _ := by rw [hsum_F]; linarith

/-! ### 4. Main-Term and Cell-BV Sum Helpers -/

lemma sw_main_term_upper {N : ℕ} {σ_sw α ε ε_bjs u₀ z D_sieve X M : ℝ}
    (hN : 4 ≤ N)
    (hσ_pos : 0 < σ_sw) (hσ_lt : σ_sw < 1 / 2)
    (hα_pos : 0 < α) (hα_10 : α ≤ 1 / 10) (hε_pos : 0 < ε)
    (hε0 : 0 < ε_bjs) (hε74 : ε_bjs ≤ 1 / 74)
    (hε_bjs : ε_bjs * SieveDirect.bjsLyapBound ≤ α)
    (hconst_le : (1 + α) * (1 + 2 * α) * (4 / σ_sw) ≤ 8 + ε)
    (hz_eq : z = (N : ℝ) ^ (σ_sw / 2))
    (hD_eq : D_sieve = (N : ℝ) ^ σ_sw / SieveDirect.prodSmallPrimes u₀)
    (hΔQ_lt : Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ) < (α / 2) * σ_sw)
    (hNV : |eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) -
        2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z| ≤
      α * (2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z))
    (hX_nn : 0 ≤ X) (hX_le : X ≤ M) :
    let s := Real.log D_sieve / Real.log z
    1 < z ∧ z ≤ D_sieve ∧
      (buchstabF cBuchstab s + ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) * X *
          eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤
        (8 + ε) * ChenCore.singularFactor N 1 * M / Real.log (N : ℝ) := by
  intro s
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hz1 : 1 < z := by rw [hz_eq]; exact Real.one_lt_rpow hNgt1 (by positivity)
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlog_pos.le
  have hΔQ_quarter : Δ_Q ≤ σ_sw / 4 := by nlinarith [hΔQ_lt, hα_10, hσ_pos]
  have hD_pos : 0 < D_sieve := by
    rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  have hlogD : Real.log D_sieve = (σ_sw - Δ_Q) * Real.log (N : ℝ) := by
    rw [hD_eq, Real.log_div (Real.rpow_pos_of_pos hNpos σ_sw).ne'
        (SieveDirect.prodSmallPrimes_pos u₀).ne',
      Real.log_rpow hNpos σ_sw]
    dsimp [Δ_Q]; field_simp [hlog_pos.ne']
  have hlogz : Real.log z = (σ_sw / 2) * Real.log (N : ℝ) := by
    rw [hz_eq]; exact Real.log_rpow hNpos (σ_sw / 2)
  have hs_eq : s = (σ_sw - Δ_Q) / (σ_sw / 2) := by
    dsimp [s]; rw [hlogD, hlogz]; field_simp [hlog_pos.ne', hσ_pos.ne']
  have hs_ge1 : 1 ≤ s := by
    rw [hs_eq, one_le_div (by positivity)]; linarith
  have hs_le3 : s ≤ 3 := by
    rw [hs_eq, div_le_iff₀ (by positivity)]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
  set V_base : ℝ :=
    2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hV_le : eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤ (1 + α) * V_base := by
    have h := (abs_le.mp hNV).2
    linarith
  have hF_gamma : buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 + α := by
    rw [BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (by linarith : s ≠ 0),
      BjsBridge.u_F_on_zero_three (by linarith) hs_le3, mul_one, hs_eq]
    have hsimp : 2 / ((σ_sw - Δ_Q) / (σ_sw / 2)) = σ_sw / (σ_sw - Δ_Q) := by
      field_simp [hσ_pos.ne', (show σ_sw - Δ_Q ≠ 0 by linarith)]
    rw [hsimp, div_le_iff₀ (by linarith)]
    have hα_Δ : (1 + α) * Δ_Q ≤ α * σ_sw := by
      nlinarith [hΔQ_lt, hα_pos, hα_10, hΔQ_nn, hσ_pos]
    linarith
  have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε_bjs :=
    tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
  have hbjs_err : (ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) *
      Real.exp (-Real.eulerMascheroniConstant) ≤ α := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (by linarith : 0 ≤ s)
    have hC1_le := SieveDirect.C1_bjs_le_lyapBound hε0 hε74
    have h1 : ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s ≤
        ε_bjs * SieveDirect.bjsLyapBound := by
      rw [mul_assoc (ε_bjs * C1_bjs constDecaySeq ε_bjs)]
      exact (mul_le_mul_of_nonneg_left hh_le (mul_nonneg hε0.le hC1_nn)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hC1_le hε0.le)
    have hnn : 0 ≤ ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s := by
      have := h_bjs_nonneg s; positivity
    have h2 : (ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) *
        Real.exp (-Real.eulerMascheroniConstant) ≤
        ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s :=
      mul_le_of_le_one_right hnn hexp1
    linarith
  have hcoef_nn : 0 ≤ buchstabF cBuchstab s + ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s := by
    have hF_nn : 0 ≤ buchstabF cBuchstab s := by
      have h := BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (s := s) (by linarith)
      rw [BjsBridge.u_F_on_zero_three (by linarith) hs_le3, mul_one] at h
      exact nonneg_of_mul_nonneg_left
        (h.symm ▸ div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith)) (Real.exp_pos _)
    have herr_nn : 0 ≤ ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s := by
      have := h_bjs_nonneg s; positivity
    linarith
  refine ⟨hz1, hDz, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hV_le (mul_nonneg hcoef_nn hX_nn)
  have hrew : (buchstabF cBuchstab s + ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) *
        X * ((1 + α) * V_base) =
      ((1 + α) *
        (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
          (ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) *
            Real.exp (-Real.eulerMascheroniConstant)) * (4 / σ_sw)) *
        (ChenCore.singularFactor N 1 * X / Real.log (N : ℝ)) := by
    dsimp [V_base]; rw [hlogz]
    field_simp [hσ_pos.ne', hlog_pos.ne']
    ring
  rw [hrew] at h1
  have hfac_nn : 0 ≤ ChenCore.singularFactor N 1 * X / Real.log (N : ℝ) :=
    div_nonneg (mul_nonneg (ChenCore.singularFactor_pos N 1).le hX_nn) hlog_pos.le
  have hcoef_le : (1 + α) *
        (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
          (ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) *
            Real.exp (-Real.eulerMascheroniConstant)) * (4 / σ_sw) ≤ 8 + ε := by
    have hmid : (1 + α) *
        (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
          (ε_bjs * C1_bjs constDecaySeq ε_bjs * Real.exp 2 * h_bjs s) *
            Real.exp (-Real.eulerMascheroniConstant)) ≤ (1 + α) * (1 + 2 * α) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right hmid (by positivity)).trans hconst_le
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hcoef_le hfac_nn)
  have h3 : (8 + ε) * (ChenCore.singularFactor N 1 * X / Real.log (N : ℝ)) ≤
      (8 + ε) * ChenCore.singularFactor N 1 * M / Real.log (N : ℝ) := by
    rw [show (8 + ε) * (ChenCore.singularFactor N 1 * X / Real.log (N : ℝ)) =
        ((8 + ε) * ChenCore.singularFactor N 1 / Real.log (N : ℝ)) * X by ring,
      show (8 + ε) * ChenCore.singularFactor N 1 * M / Real.log (N : ℝ) =
        ((8 + ε) * ChenCore.singularFactor N 1 / Real.log (N : ℝ)) * M by ring]
    exact mul_le_mul_of_nonneg_left hX_le
      (div_nonneg (mul_nonneg (by linarith) (ChenCore.singularFactor_pos N 1).le) hlog_pos.le)
  exact h2.trans h3

lemma sw_cells_conv_bv_sum_le {N J_max B_nat A_nat : ℕ}
    {η P_max Δ_sw σ_sw C_b C_bv : ℝ} {W : ℕ → ℕ → ℝ}
    (hN : 2 ≤ N) (hη : 0 < η) (hη_small : η ≤ 1 / 8)
    (hΔ1 : 1 < Δ_sw) (hΔ2 : Δ_sw ≤ 2)
    (hP_lo : (N : ℝ) ^ η ≤ P_max) (hP_hi : P_max ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hCb : 0 < C_b) (hCbv : 0 < C_bv)
    (hlog1 : 1 ≤ Real.log (N : ℝ)) (hlog_Cbv : 80 * C_bv ≤ Real.log (N : ℝ))
    (hN_eta_gap : (N : ℝ) ^ (η / 2) + 1 ≤ (N : ℝ) ^ η)
    (hJ_le : (J_max : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (B_nat + 1))
    (hW_nn : ∀ a m, 0 ≤ W a m)
    (hW_sum : ∀ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m ≤ C_b)
    (hNbv : ∀ (M₁ M₂ M K : ℕ) (b : ℕ → ℝ),
      M₂ ≤ M →
      (M₁ = 0 ∨ (N : ℝ) ^ (η / 2) ≤ (M₁ : ℝ)) →
      (N : ℝ) ^ (η / 2) ≤ (M₂ : ℝ) →
      (M : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η / 2) →
      (N : ℝ) ^ (η / 2) ≤ (K : ℝ) →
      (K : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η / 2) →
      (M : ℝ) * (K : ℝ) ≤ 2 * (N : ℝ) →
      (∀ n ∈ Finset.Icc (1 : ℕ) K, |b n| ≤ C_b) →
      ∑ q ∈ Finset.Icc (1 : ℕ) ⌊(N : ℝ) ^ σ_sw⌋₊,
        ((q.divisors.card : ℝ) ^ 0) * ConvBV.convAPError (Finset.Ioc M₁ M₂) K b q ≤
        C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((2 * B_nat + A_nat + 4 : ℕ) : ℝ))) :
    (∑ jl ∈ swActiveCells N η P_max Δ_sw J_max,
      ∑ q ∈ Finset.Icc (1 : ℕ) ⌊(N : ℝ) ^ σ_sw⌋₊,
        ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ_sw jl.2) (swCellM2 N η P_max Δ_sw jl.1))
          (swCellK N η Δ_sw jl.1) (swCellB N η Δ_sw W jl.1 jl.2) q) ≤
    (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hΔ0 : 0 < Δ_sw := by linarith
  have hPpos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos η) hP_lo
  set A_bv_nat : ℕ := 2 * B_nat + A_nat + 4
  have hcell_bv : ∀ jl ∈ swActiveCells N η P_max Δ_sw J_max,
      ∑ q ∈ Finset.Icc (1 : ℕ) ⌊(N : ℝ) ^ σ_sw⌋₊,
        ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ_sw jl.2) (swCellM2 N η P_max Δ_sw jl.1))
          (swCellK N η Δ_sw jl.1) (swCellB N η Δ_sw W jl.1 jl.2) q ≤
      C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A_bv_nat : ℝ)) := by
    intro jl hjl
    rcases Finset.mem_filter.mp hjl with ⟨hprod, hM12⟩
    rcases Finset.mem_product.mp hprod with ⟨hjSet, _⟩
    have hj_le : swGridPt N η Δ_sw jl.1 ≤ (N : ℝ) ^ (1 - η) := (Finset.mem_filter.mp hjSet).2
    have hM1_ge : (N : ℝ) ^ (η / 2) ≤ (swCellM1 N η Δ_sw jl.2 : ℝ) := by
      have h1 : swGridPt N η Δ_sw (jl.2 + 1) < (swCellM1 N η Δ_sw jl.2 : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (N : ℝ) ^ η ≤ swGridPt N η Δ_sw (jl.2 + 1) := by
        unfold swGridPt
        have : (1 : ℝ) ≤ Δ_sw ^ (jl.2 + 1) := one_le_pow₀ hΔ1.le
        nlinarith [Real.rpow_pos_of_pos hNpos η]
      linarith
    have hM2_ge : (N : ℝ) ^ (η / 2) ≤ (swCellM2 N η P_max Δ_sw jl.1 : ℝ) :=
      hM1_ge.trans (by exact_mod_cast hM12.le)
    have hM2_lt : (swCellM2 N η P_max Δ_sw jl.1 : ℝ) <
        min P_max ((N : ℝ) / swGridPt N η Δ_sw (jl.1 + 1)) :=
      (sw_le_cellM2_iff hN1 hΔ0 hPpos).mp le_rfl
    have hM2_le : (swCellM2 N η P_max Δ_sw jl.1 : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η / 2) := by
      have h1 : (swCellM2 N η P_max Δ_sw jl.1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        hM2_lt.le.trans ((min_le_left _ _).trans hP_hi)
      have h2 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 - η / 2) :=
        Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
      linarith [Real.rpow_pos_of_pos hNpos (1 - η / 2)]
    have hK_ge : (N : ℝ) ^ (η / 2) ≤ (swCellK N η Δ_sw jl.1 : ℝ) := by
      have hceil_pos : 1 ≤ Nat.ceil (swGridPt N η Δ_sw (jl.1 + 1)) :=
        Nat.ceil_pos.mpr (swGridPt_pos hN1 hΔ0 _)
      have hK_cast : (swCellK N η Δ_sw jl.1 : ℝ) =
          (Nat.ceil (swGridPt N η Δ_sw (jl.1 + 1)) : ℝ) - 1 := by
        unfold swCellK; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have h1 : swGridPt N η Δ_sw (jl.1 + 1) ≤ (Nat.ceil (swGridPt N η Δ_sw (jl.1 + 1)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (N : ℝ) ^ η ≤ swGridPt N η Δ_sw (jl.1 + 1) := by
        unfold swGridPt
        have : (1 : ℝ) ≤ Δ_sw ^ (jl.1 + 1) := one_le_pow₀ hΔ1.le
        nlinarith [Real.rpow_pos_of_pos hNpos η]
      linarith
    have hK_lt : (swCellK N η Δ_sw jl.1 : ℝ) < swGridPt N η Δ_sw (jl.1 + 1) :=
      (sw_le_cellK_iff hN1 hΔ0).mp le_rfl
    have hK_le : (swCellK N η Δ_sw jl.1 : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η / 2) := by
      have h1 : swGridPt N η Δ_sw (jl.1 + 1) ≤ 2 * (N : ℝ) ^ (1 - η) := by
        rw [swGridPt_succ]; nlinarith [hj_le, hΔ2, swGridPt_pos (η := η) hN1 hΔ0 jl.1]
      have h2 : (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 - η / 2) :=
        Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith)
      linarith
    have hMK_le : (swCellM2 N η P_max Δ_sw jl.1 : ℝ) * (swCellK N η Δ_sw jl.1 : ℝ) ≤ 2 * (N : ℝ) := by
      have hApos := swGridPt_pos (η := η) hN1 hΔ0 (jl.1 + 1)
      have h1 : (swCellM2 N η P_max Δ_sw jl.1 : ℝ) ≤ (N : ℝ) / swGridPt N η Δ_sw (jl.1 + 1) :=
        hM2_lt.le.trans (min_le_right _ _)
      calc (swCellM2 N η P_max Δ_sw jl.1 : ℝ) * (swCellK N η Δ_sw jl.1 : ℝ)
          ≤ ((N : ℝ) / swGridPt N η Δ_sw (jl.1 + 1)) * swGridPt N η Δ_sw (jl.1 + 1) :=
            mul_le_mul h1 hK_lt.le (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) := div_mul_cancel₀ _ hApos.ne'
        _ ≤ 2 * (N : ℝ) := by linarith
    have hb_bd : ∀ n ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ_sw jl.1),
        |swCellB N η Δ_sw W jl.1 jl.2 n| ≤ C_b := fun n _ => by
      rw [abs_of_nonneg (swCellB_nonneg hW_nn _ _ _)]
      exact swCellB_le_Cb hCb.le hW_nn hW_sum _ _ _
    have hbv := hNbv (swCellM1 N η Δ_sw jl.2) (swCellM2 N η P_max Δ_sw jl.1)
      (swCellM2 N η P_max Δ_sw jl.1) (swCellK N η Δ_sw jl.1) (swCellB N η Δ_sw W jl.1 jl.2)
      le_rfl (Or.inr hM1_ge) hM2_ge hM2_le hK_ge hK_le hMK_le hb_bd
    simpa only [pow_zero, one_mul] using hbv
  have hcells_card : ((swActiveCells N η P_max Δ_sw J_max).card : ℝ) ≤
      16 * (Real.log (N : ℝ)) ^ (2 * B_nat + 2) := by
    have hc1 : (swActiveCells N η P_max Δ_sw J_max).card ≤ J_max * J_max := by
      calc (swActiveCells N η P_max Δ_sw J_max).card
          ≤ (swCellJSet N η Δ_sw J_max ×ˢ swCellLSet N η P_max Δ_sw J_max).card :=
            Finset.card_filter_le _ _
        _ = (swCellJSet N η Δ_sw J_max).card * (swCellLSet N η P_max Δ_sw J_max).card :=
            Finset.card_product _ _
        _ ≤ (Finset.range J_max).card * (Finset.range J_max).card :=
            Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
        _ = J_max * J_max := by simp
    have hcR : ((swActiveCells N η P_max Δ_sw J_max).card : ℝ) ≤ (J_max : ℝ) * (J_max : ℝ) := by
      exact_mod_cast hc1
    calc ((swActiveCells N η P_max Δ_sw J_max).card : ℝ)
        ≤ (4 * (Real.log (N : ℝ)) ^ (B_nat + 1)) * (4 * (Real.log (N : ℝ)) ^ (B_nat + 1)) :=
          hcR.trans (mul_le_mul hJ_le hJ_le (Nat.cast_nonneg _) (by positivity))
      _ = 16 * (Real.log (N : ℝ)) ^ (2 * B_nat + 2) := by
          rw [show 2 * B_nat + 2 = (B_nat + 1) + (B_nat + 1) by omega, pow_add]; ring
  have hlog_neg : (Real.log (N : ℝ)) ^ (-(A_bv_nat : ℝ)) =
      1 / (Real.log (N : ℝ)) ^ A_bv_nat := by
    rw [Real.rpow_neg hlog_pos.le, Real.rpow_natCast, one_div]
  have hlog_sq_ge : 80 * C_bv ≤ (Real.log (N : ℝ)) ^ 2 := by
    have : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    linarith
  calc (∑ jl ∈ swActiveCells N η P_max Δ_sw J_max,
          ∑ q ∈ Finset.Icc (1 : ℕ) ⌊(N : ℝ) ^ σ_sw⌋₊,
            ConvBV.convAPError (Finset.Ioc (swCellM1 N η Δ_sw jl.2) (swCellM2 N η P_max Δ_sw jl.1))
              (swCellK N η Δ_sw jl.1) (swCellB N η Δ_sw W jl.1 jl.2) q)
      ≤ ∑ _jl ∈ swActiveCells N η P_max Δ_sw J_max,
          C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A_bv_nat : ℝ)) :=
        Finset.sum_le_sum hcell_bv
    _ = ((swActiveCells N η P_max Δ_sw J_max).card : ℝ) *
          (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A_bv_nat : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16 * (Real.log (N : ℝ)) ^ (2 * B_nat + 2)) *
          (C_bv * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ A_bv_nat)) := by
        rw [hlog_neg]
        exact mul_le_mul_of_nonneg_right hcells_card (by positivity)
    _ = (16 * C_bv / (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
        have hpow_eq : (Real.log (N : ℝ)) ^ A_bv_nat =
            (Real.log (N : ℝ)) ^ (2 * B_nat + 2) * (Real.log (N : ℝ)) ^ A_nat *
              (Real.log (N : ℝ)) ^ 2 := by
          rw [show A_bv_nat = (2 * B_nat + 2) + A_nat + 2 by dsimp [A_bv_nat]; omega,
            pow_add, pow_add]
        rw [hpow_eq]
        field_simp [hlog_pos.ne']
    _ ≤ (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
        linarith

end Chen1978
