import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiEvenSplit

/-!
Layer 1C (`BfiHeathBrown`):
- Dyadic blocks `dyadBlock`, signed elementary Type I bound `norm_centeredErrZ_typeI_box_le`,
- Small-product clearance (`small_product_sum_bound`) and trivial Type I clearance
  (`typeI_sum_bound`) for BFI level `4/7 - ε`,
- The 4-variable `[1/3 - ε/40, 1/2]` subset-sum partition lemma (`four_reals_subset_in_interval`),
  which completely eliminates `Type I₂` for BFI `4/7 - ε`!
- Twisted Heath–Brown `k = 2` pointwise identity (`twisted_vonMangoldt_eq_hbTwo`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Dyadic blocks and signed elementary Type I bound -/

/-- Dyadic block `{n ∈ Icc 1 X | Nat.log 2 n = i}`. -/
def dyadBlock (X i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => Nat.log 2 n = i)

theorem mem_dyadBlock_iff {X i n : ℕ} :
    n ∈ dyadBlock X i ↔ 1 ≤ n ∧ n ≤ X ∧ 2 ^ i ≤ n ∧ n < 2 ^ (i + 1) := by
  unfold dyadBlock
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hlog⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide) n
  · rintro ⟨h1, h2, hlo, hhi⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hge : i ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hlo
    have hlt : Nat.log 2 n < i + 1 := Nat.log_lt_of_lt_pow (by omega) hhi
    omega

/-- Summing a Dirichlet convolution `dirConv α g` over `(Icc 1 X).filter P` equals
`∑ m ∈ Icc 1 M, α m * ∑ k ∈ (Icc 1 (X / m)).filter (fun k => P (m * k)), g k`
whenever `α` vanishes outside `Icc 1 M`. -/
theorem sum_conv_filter_eq {X M : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (α g : ℕ → ℂ) (hα_supp : ∀ m, m ∉ Finset.Icc 1 M → α m = 0) :
    ∑ n ∈ (Finset.Icc 1 X).filter P, dirConv α g n =
      ∑ m ∈ Finset.Icc 1 M, α m *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => P (m * k)), g k := by
  unfold dirConv
  let U := (Finset.Icc 1 (max M X) ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X ∧ P (p.1 * p.2))
  have hL : ∑ n ∈ (Finset.Icc 1 X).filter P, ∑ p ∈ n.divisorsAntidiagonal, α p.1 * g p.2 =
      ∑ p ∈ U, α p.1 * g p.2 := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpn⟩
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hPn⟩
        obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        have hnX : n ≤ X := (Finset.mem_Icc.mp hnIcc).2
        have hp1_pos : 1 ≤ p.1 := by
          by_contra h0; have hz : p.1 = 0 := by omega
          rw [hz, zero_mul] at hmul; omega
        have hp2_pos : 1 ≤ p.2 := by
          by_contra h0; have hz : p.2 = 0 := by omega
          rw [hz, mul_zero] at hmul; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp1_pos, (by nlinarith : p.1 ≤ n).trans (hnX.trans (le_max_right M X))⟩,
           Finset.mem_Icc.mpr ⟨hp2_pos, (by nlinarith : p.2 ≤ n).trans hnX⟩⟩,
          hmul.le.trans hnX, hmul.symm ▸ hPn⟩
      · intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpU, hpnot⟩
        rcases Finset.mem_filter.mp hpU with ⟨hprod, hmul_le, hP⟩
        rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
        have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).1
        exfalso
        exact hpnot (Finset.mem_biUnion.mpr ⟨p.1 * p.2,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hmul_le⟩, hP⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩⟩)
    · intro n₁ _ n₂ _ hne
      show Disjoint n₁.divisorsAntidiagonal n₂.divisorsAntidiagonal
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      exact hne ((Nat.mem_divisorsAntidiagonal.mp hp₁).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hp₂).1)
  have hR : ∑ m ∈ Finset.Icc 1 M, α m *
        ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => P (m * k)), g k =
      ∑ p ∈ U, α p.1 * g p.2 := by
    let V := (Finset.Icc 1 M ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X ∧ P (p.1 * p.2))
    have hV : ∑ m ∈ Finset.Icc 1 M, α m *
          ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k => P (m * k)), g k =
        ∑ p ∈ V, α p.1 * g p.2 := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => α p.1 * g p.2)]
      refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hm, hk⟩
        rcases Finset.mem_filter.mp hk with ⟨hkIcc, hP⟩
        have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm).1
        have hk1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hkIcc).1
        have hmul_le : p.1 * p.2 ≤ X :=
          (Nat.mul_le_mul_left p.1 (Finset.mem_Icc.mp hkIcc).2).trans (Nat.mul_div_le X p.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hm, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_mul_of_pos_left p.2 hm1).trans hmul_le⟩⟩, hmul_le, hP⟩
      · intro p₁ _ p₂ _ heq
        exact Sigma.ext (congrArg Prod.fst heq) (by simpa using congrArg Prod.snd heq)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hmul_le, hP⟩
        rcases Finset.mem_product.mp hprod with ⟨hm, hk⟩
        have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm).1
        have hk1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hk).1
        have hkdiv : p.2 ≤ X / p.1 := (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact hmul_le)
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hm,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkdiv⟩, hP⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hV]
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hmul, hP⟩
      rcases Finset.mem_product.mp hprod with ⟨hm, hk⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (le_max_left M X)⟩, hk⟩,
        hmul, hP⟩
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpU, hpnot⟩
      rcases Finset.mem_filter.mp hpU with ⟨hprod, hmul, hP⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      have hnotM : p.1 ∉ Finset.Icc 1 M := fun hM =>
        hpnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hM, hp2⟩, hmul, hP⟩)
      rw [hα_supp p.1 hnotM, zero_mul]
  exact hL.trans hR.symm

/-- Elementary Type I centered discrepancy for `dirConv α (χ · w · 1_{[K₁, K₂]})` modulo odd `d'`
and signed residue class `a : ℤ` with `Nat.Coprime d' a.natAbs`. -/
theorem norm_centeredErrZ_typeI_box_le {v X d' M K₁ K₂ : ℕ} {a : ℤ}
    (hd'1 : 1 ≤ d') (hodd : Odd d') (hcop_da : Nat.Coprime d' a.natAbs) (hK₁ : 1 ≤ K₁)
    (χ : DirichletCharacter ℂ (2 ^ v)) (α : ℕ → ℂ)
    (hα_supp : ∀ m, m ∉ Finset.Icc 1 M → α m = 0)
    {w : ℕ → ℝ} (hw_nn : ∀ k, 0 ≤ w k) (hw_mono : Monotone w) :
    let g : ℕ → ℂ := fun k => if k ∈ Finset.Icc K₁ K₂ then χ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0
    ‖centeredErrZ a X d' (dirConv α g)‖ ≤
      ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ *
        ∑ m ∈ Finset.Icc 1 M, ‖α m‖ := by
  intro g
  have h2v_pos : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hphi_pos : (0 : ℝ) < Nat.totient d' := by exact_mod_cast Nat.totient_pos.mpr hd'1
  unfold centeredErrZ
  rw [sum_conv_filter_eq (fun n : ℕ => ((d' : ℤ) ∣ ((n : ℤ) - a))) α g hα_supp,
      sum_conv_filter_eq (fun n : ℕ => Nat.Coprime n d') α g hα_supp,
      Finset.sum_div, ← Finset.sum_sub_distrib]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      ‖α m * (∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))), g k) -
       (α m * (∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'), g k)) /
         (Nat.totient d' : ℂ)‖ ≤
      ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ * ‖α m‖ := by
    intro m hm
    rw [mul_div_assoc, ← mul_sub, norm_mul]
    by_cases hcop_m : Nat.Coprime m d'
    · have : NeZero d' := ⟨by omega⟩
      have hmUnit : IsUnit (m : ZMod d') := (ZMod.isUnit_iff_coprime m d').mpr hcop_m
      let b : ℕ := ((a : ZMod d') * (m : ZMod d')⁻¹).val
      have hmod_iff : ∀ k : ℕ, ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ↔ k % d' = b % d' := by
        intro k
        rw [int_dvd_sub_iff_zmod_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul]
        have hb : (b : ZMod d') = (a : ZMod d') * (m : ZMod d')⁻¹ := ZMod.natCast_zmod_val _
        rw [hb]
        constructor
        · intro h
          calc (k : ZMod d') = ((m : ZMod d') * (k : ZMod d')) * (m : ZMod d')⁻¹ := by
                rw [mul_comm (m : ZMod d'), mul_assoc, ZMod.mul_inv_of_unit _ hmUnit, mul_one]
            _ = (a : ZMod d') * (m : ZMod d')⁻¹ := by rw [h]
        · intro h
          rw [h, mul_left_comm, ZMod.mul_inv_of_unit _ hmUnit, mul_one]
      have hcop_iff : ∀ k : ℕ, Nat.Coprime (m * k) d' ↔ Nat.Coprime k d' := by
        intro k; rw [Nat.coprime_mul_iff_left]; exact ⟨fun h => h.2, fun h => ⟨hcop_m, h⟩⟩
      let B : ℕ := min K₂ (X / m)
      have hB_le : B ≤ K₂ := min_le_left _ _
      have hsum_ap :
          ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))), g k =
          ∑ r ∈ Finset.range (2 ^ v), χ (r : ZMod (2 ^ v)) *
            ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k : ℝ) : ℂ) := by
        have hfilt_eq :
            ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))), g k =
            ∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % d' = b % d'),
              χ (k : ZMod (2 ^ v)) * (w k : ℂ) := by
          dsimp only [g]; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hmod_iff, B, le_min_iff]; omega
        rw [hfilt_eq]
        have hmaps : ∀ k ∈ (Finset.Icc K₁ B).filter (fun k => k % d' = b % d'), k % 2 ^ v ∈ Finset.range (2 ^ v) :=
          fun k _ => Finset.mem_range.mpr (Nat.mod_lt k h2v_pos)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_mod : r % 2 ^ v = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr)
        have hset : ((Finset.Icc K₁ B).filter (fun k => k % d' = b % d')).filter (fun k => k % 2 ^ v = r) =
            (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d') := by
          ext k; simp only [Finset.mem_filter, hr_mod]; tauto
        rw [hset, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(ZMod.natCast_eq_natCast_iff' k r (2 ^ v)).mpr (Finset.mem_filter.mp hk).2.1]
      have hsum_cop :
          ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'), g k =
          ∑ r ∈ Finset.range (2 ^ v), χ (r : ZMod (2 ^ v)) *
            ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k : ℝ) : ℂ) := by
        have hfilt_eq :
            ∑ k ∈ (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d'), g k =
            ∑ k ∈ (Finset.Icc K₁ B).filter (fun k => Nat.Coprime k d'),
              χ (k : ZMod (2 ^ v)) * (w k : ℂ) := by
          dsimp only [g]; rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hcop_iff, B, le_min_iff]; omega
        rw [hfilt_eq]
        have hmaps : ∀ k ∈ (Finset.Icc K₁ B).filter (fun k => Nat.Coprime k d'), k % 2 ^ v ∈ Finset.range (2 ^ v) :=
          fun k _ => Finset.mem_range.mpr (Nat.mod_lt k h2v_pos)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_mod : r % 2 ^ v = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr)
        have hset : ((Finset.Icc K₁ B).filter (fun k => Nat.Coprime k d')).filter (fun k => k % 2 ^ v = r) =
            (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d') := by
          ext k; simp only [Finset.mem_filter, hr_mod]; tauto
        rw [hset, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(ZMod.natCast_eq_natCast_iff' k r (2 ^ v)).mpr (Finset.mem_filter.mp hk).2.1]
      rw [hsum_ap, hsum_cop, Finset.sum_div, ← Finset.sum_sub_distrib]
      have hinner :
          ‖∑ r ∈ Finset.range (2 ^ v),
            (χ (r : ZMod (2 ^ v)) *
              ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k : ℝ) : ℂ) -
             χ (r : ZMod (2 ^ v)) *
              ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k : ℝ) : ℂ) /
              (Nat.totient d' : ℂ))‖ ≤
          ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ := by
        calc _ ≤ ∑ r ∈ Finset.range (2 ^ v), ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.range (2 ^ v), ((1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [mul_div_assoc, ← mul_sub, norm_mul]
              have hχ1 : ‖χ (r : ZMod (2 ^ v))‖ ≤ 1 := χ.norm_le_one _
              have hdiff :
                  ‖((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k : ℝ) : ℂ) -
                    ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k : ℝ) : ℂ) /
                    (Nat.totient d' : ℂ)‖ ≤
                  (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ := by
                have hcast :
                    ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k : ℝ) : ℂ) -
                    ((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k : ℝ) : ℂ) /
                    (Nat.totient d' : ℂ) =
                    (((∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ k % d' = b % d'), w k) -
                      (∑ k ∈ (Finset.Icc K₁ B).filter (fun k => k % 2 ^ v = r % 2 ^ v ∧ Nat.Coprime k d'), w k) /
                        (Nat.totient d' : ℝ) : ℝ) : ℂ) := by push_cast; rfl
                rw [hcast, Complex.norm_real, Real.norm_eq_abs]
                exact (abs_monotone_ap_sub_coprime_le hd'1 hodd hw_nn hw_mono).trans
                  (mul_le_mul_of_nonneg_left (hw_mono hB_le) (by positivity))
              exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hdiff
          _ = ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hinner (norm_nonneg _)
    · -- Non-coprime `m`: BOTH filters are empty!
      have h1 : (Finset.Icc 1 (X / m)).filter (fun k : ℕ => ((d' : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hdvd⟩
        have hgdvd : Nat.gcd m d' ∣ d' := Nat.gcd_dvd_right m d'
        have hgm : Nat.gcd m d' ∣ m := Nat.gcd_dvd_left m d'
        have hga : (Nat.gcd m d' : ℤ) ∣ a := by
          have h1' : (Nat.gcd m d' : ℤ) ∣ ((m * k : ℕ) : ℤ) - a :=
            dvd_trans (Int.ofNat_dvd.mpr hgdvd) hdvd
          have h2' : (Nat.gcd m d' : ℤ) ∣ ((m * k : ℕ) : ℤ) :=
            Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left hgm k)
          have h3' := dvd_sub h2' h1'
          simpa using h3'
        have hga_nat : Nat.gcd m d' ∣ a.natAbs := Int.natCast_dvd.mp hga
        have hgcd1 : Nat.gcd m d' = 1 :=
          Nat.eq_one_of_dvd_one (hcop_da.gcd_eq_one ▸ Nat.dvd_gcd hgdvd hga_nat)
        exact hcop_m hgcd1
      have h2 : (Finset.Icc 1 (X / m)).filter (fun k : ℕ => Nat.Coprime (m * k) d') = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hcop_mk⟩; exact hcop_m (Nat.coprime_mul_iff_left.mp hcop_mk).1
      rw [h1, h2, Finset.sum_empty, zero_div, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (hw_nn K₂)) (norm_nonneg _)
  calc ‖∑ m ∈ Finset.Icc 1 M, _‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M,
          ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ * ‖α m‖ :=
        Finset.sum_le_sum hterm
    _ = ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ *
          ∑ m ∈ Finset.Icc 1 M, ‖α m‖ := by rw [← Finset.mul_sum]

/-! ### 2. Small-product and trivial Type I modulus-sum bounds -/

/-- Small-product clearance: any `F` supported on `Icc 1 Y` with `Y ≤ 64 * X^(1 - ε/40)`
and `‖F n‖ ≤ τ(n)^5 * (1 + log X)`, summed over `d ≤ Q ≤ X^(4/7)`, is `≪ X^(1 - ε/50) * (1 + log X)^3`. -/
theorem small_product_sum_bound (a : ℤ) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y Q : ℕ) (F : ℕ → ℂ) (w : ℕ → ℝ),
      2 ≤ X → Y ≤ X → Q ≤ X →
      (Y : ℝ) ≤ 64 * (X : ℝ) ^ (1 - ε / 40) →
      (Q : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7) →
      (∀ n, Y < n → F n = 0) →
      (∀ n, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      (∀ d, |w d| ≤ 1) →
      ‖∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
          (w d : ℂ) * centeredErrZ a X d F‖ ≤
        C * (X : ℝ) ^ (1 - ε / 50) * (1 + Real.log (X : ℝ)) ^ 3 := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := exists_divisors_card_le_rpow (η := ε / 1000) (by positivity)
  refine ⟨140 * Cdiv ^ 5, by positivity, ?_⟩
  intro X Y Q F w hX hYX hQX hYpow hQpow hFsupp hFnorm hw
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  let M : ℝ := Cdiv ^ 5 * (X : ℝ) ^ (ε / 200) * (1 + Real.log (X : ℝ))
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hF_unif : ∀ n ∈ Finset.Icc 1 X, ‖F n‖ ≤ M := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hd : (n.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (ε / 1000) :=
      (hdiv n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) hnx (by positivity)) hCdiv_pos.le)
    have hd5 : (n.divisors.card : ℝ) ^ 5 ≤ Cdiv ^ 5 * (X : ℝ) ^ (ε / 200) := by
      calc (n.divisors.card : ℝ) ^ 5
          ≤ (Cdiv * (X : ℝ) ^ (ε / 1000)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 5
        _ = Cdiv ^ 5 * ((X : ℝ) ^ (ε / 1000)) ^ 5 := by ring
        _ = Cdiv ^ 5 * (X : ℝ) ^ (ε / 200) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 1000)) 5, ← Real.rpow_mul hXpos.le]
            congr 2; push_cast; ring
    exact (hFnorm n).trans (mul_le_mul_of_nonneg_right hd5 (by linarith))
  have hterm : ∀ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
      ‖(w d : ℂ) * centeredErrZ a X d F‖ ≤ M * ((Y : ℝ) / (d : ℝ) + 1 + (Y : ℝ) / (Nat.totient d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hphipos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hce : ‖centeredErrZ a X d F‖ ≤ M * ((Y : ℝ) / (d : ℝ) + 1 + (Y : ℝ) / (Nat.totient d : ℝ)) := by
      unfold centeredErrZ
      have h1 : ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), F n‖ ≤
          M * ((Y : ℝ) / (d : ℝ) + 1) := by
        have hsub : ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), F n =
            ∑ n ∈ (Finset.Icc 1 Y).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), F n := by
          symm; refine Finset.sum_subset ?_ ?_
          · intro n hn; rcases Finset.mem_filter.mp hn with ⟨hI, hdvd⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hYX⟩, hdvd⟩
          · intro n hn hnot; rcases Finset.mem_filter.mp hn with ⟨hI, hdvd⟩
            refine hFsupp n (by by_contra hle; exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, not_lt.mp hle⟩, hdvd⟩))
        rw [hsub]
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 Y).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), ‖F n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ (Finset.Icc 1 Y).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a))), M :=
              Finset.sum_le_sum fun n hn => hF_unif n (Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
                 (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans hYX⟩)
          _ = (((Finset.Icc 1 Y).filter (fun n : ℕ => ((d : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) * M := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Y / d + 1 : ℕ) : ℝ) * M :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_int_dvd_sub_le Y d a hd1) hM_nn
          _ ≤ ((Y : ℝ) / (d : ℝ) + 1) * M := by
              refine mul_le_mul_of_nonneg_right ?_ hM_nn
              have : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
              push_cast; linarith
          _ = M * ((Y : ℝ) / (d : ℝ) + 1) := mul_comm _ _
      have h2 : ‖(∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n d), F n) / (Nat.totient d : ℂ)‖ ≤
          M * ((Y : ℝ) / (Nat.totient d : ℝ)) := by
        rw [norm_div, Complex.norm_natCast]
        have hsub : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n d), F n =
            ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n d), F n := by
          symm; refine Finset.sum_subset ?_ ?_
          · intro n hn; rcases Finset.mem_filter.mp hn with ⟨hI, hcop⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hYX⟩, hcop⟩
          · intro n hn hnot; rcases Finset.mem_filter.mp hn with ⟨hI, hcop⟩
            exact hFsupp n (by by_contra hle; exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, not_lt.mp hle⟩, hcop⟩))
        rw [hsub]
        have hnum : ‖∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n d), F n‖ ≤ M * (Y : ℝ) := by
          calc _ ≤ ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n d), ‖F n‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.Coprime n d), M :=
                Finset.sum_le_sum fun n hn => hF_unif n (Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
                   (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans hYX⟩)
            _ = (((Finset.Icc 1 Y).filter (fun n => Nat.Coprime n d)).card : ℝ) * M := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Y : ℝ) * M := mul_le_mul_of_nonneg_right (by
                have hc : ((Finset.Icc 1 Y).filter (fun n => Nat.Coprime n d)).card ≤ Y :=
                  (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
                exact_mod_cast hc) hM_nn
            _ = M * (Y : ℝ) := mul_comm _ _
        calc _ ≤ (M * (Y : ℝ)) / (Nat.totient d : ℝ) := div_le_div_of_nonneg_right hnum hphipos.le
          _ = M * ((Y : ℝ) / (Nat.totient d : ℝ)) := by ring
      calc _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ M * ((Y : ℝ) / (d : ℝ) + 1) + M * ((Y : ℝ) / (Nat.totient d : ℝ)) := add_le_add h1 h2
        _ = M * ((Y : ℝ) / (d : ℝ) + 1 + (Y : ℝ) / (Nat.totient d : ℝ)) := by ring
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw d)).trans hce
  by_cases hQ0 : Q = 0
  · subst hQ0; simp; positivity
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ0
  have hharm : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (X : ℝ) :=
    (harmonic_sum_le_one_add_log hQ1).trans (by
      have := Real.log_le_log (by positivity : (0 : ℝ) < Q) (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ)); linarith)
  have hphi_s : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
    (sum_inv_totient_le hQ1).trans (by
      have h1 : 1 + Real.log (Q : ℝ) ≤ 1 + Real.log (X : ℝ) := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < Q) (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ)); linarith
      have hnn : 0 ≤ 1 + Real.log (Q : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hQ1 : (1 : ℝ) ≤ Q); linarith
      exact pow_le_pow_left₀ hnn h1 2)
  have hsum_d :
      ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
        ((Y : ℝ) / (d : ℝ) + 1 + (Y : ℝ) / (Nat.totient d : ℝ)) ≤
      140 * (X : ℝ) ^ (1 - ε / 40) * (1 + Real.log (X : ℝ)) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
    have hsum_lhs :
        ∑ d ∈ Finset.Icc 1 Q, ((Y : ℝ) / (d : ℝ) + 1 + (Y : ℝ) / (Nat.totient d : ℝ)) =
        (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) + (Q : ℝ) +
        (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d : ℝ) := by
      simp_rw [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum, ← one_div]
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      simp only [one_mul]
    rw [hsum_lhs]
    have hlog1 : 1 ≤ 1 + Real.log (X : ℝ) := by linarith
    have hlog12 : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by nlinarith
    have hlog1sq : 1 ≤ (1 + Real.log (X : ℝ)) ^ 2 := by nlinarith
    have hQp : (Q : ℝ) ≤ (X : ℝ) ^ (1 - ε / 40) :=
      hQpow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have h1 : (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℝ) ≤
        64 * (X : ℝ) ^ (1 - ε / 40) * (1 + Real.log (X : ℝ)) ^ 2 :=
      mul_le_mul hYpow (hharm.trans hlog12) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have h2 : (Q : ℝ) ≤ 12 * (X : ℝ) ^ (1 - ε / 40) * (1 + Real.log (X : ℝ)) ^ 2 := by
      have : 0 ≤ (X : ℝ) ^ (1 - ε / 40) := by positivity
      nlinarith
    have h3 : (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient d : ℝ) ≤
        64 * (X : ℝ) ^ (1 - ε / 40) * (1 + Real.log (X : ℝ)) ^ 2 :=
      mul_le_mul hYpow hphi_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith
  calc ‖∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs), (w d : ℂ) * centeredErrZ a X d F‖
      ≤ ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs), ‖(w d : ℂ) * centeredErrZ a X d F‖ :=
        norm_sum_le _ _
    _ ≤ M * ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d a.natAbs),
          ((Y : ℝ) / (d : ℝ) + 1 + (Y : ℝ) / (Nat.totient d : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ M * (140 * (X : ℝ) ^ (1 - ε / 40) * (1 + Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_d hM_nn
    _ = 140 * Cdiv ^ 5 * ((X : ℝ) ^ (ε / 200) * (X : ℝ) ^ (1 - ε / 40)) * (1 + Real.log (X : ℝ)) ^ 3 := by
        dsimp only [M]; ring
    _ = 140 * Cdiv ^ 5 * (X : ℝ) ^ (1 - ε / 50) * (1 + Real.log (X : ℝ)) ^ 3 := by
        rw [← Real.rpow_add hXpos]; congr 3; ring

/-- Trivial Type I modulus-sum bound for BFI `4/7 - ε`: for `M ≤ 64 * X^(3/7 + ε/4)`,
`Q ≤ X^(4/7 - ε)`, and `‖α m‖ ≤ τ(m)^5 * (1 + log X)`, summing over odd `d' ≤ Q` gives
`≤ C * 2^v * X^(1 - ε/2) * (1 + log X)^2`. -/
theorem typeI_sum_bound (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v X Q M K₁ K₂ : ℕ)
      (χ : DirichletCharacter ℂ (2 ^ v)) (α : ℕ → ℂ) (w : ℕ → ℝ) (lam : ℕ → ℝ),
      2 ≤ X → Q ≤ X → M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
      (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε / 4) →
      (Q : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
      (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
      (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      (∀ k, 0 ≤ w k) → Monotone w → w K₂ ≤ 1 + Real.log (X : ℝ) →
      (∀ d, |lam d| ≤ 1) →
      let g : ℕ → ℂ := fun k => if k ∈ Finset.Icc K₁ K₂ then χ (k : ZMod (2 ^ v)) * (w k : ℂ) else 0
      ‖∑ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
          (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g)‖ ≤
        C * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - ε / 2) * (1 + Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := exists_divisors_card_le_rpow (η := ε / 40) (by positivity)
  refine ⟨64 * Cdiv ^ 5 * (1 + Cdiv), by positivity, ?_⟩
  intro v X Q M K₁ K₂ χ α w lam hX hQX hMX hK₁ hK₂X hMpow hQpow hα_supp hα_norm hw_nn hw_mono hwK₂ hlam g
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hsum_α : ∑ m ∈ Finset.Icc 1 M, ‖α m‖ ≤
      64 * Cdiv ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) * (1 + Real.log (X : ℝ)) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M,
        ‖α m‖ ≤ Cdiv ^ 5 * (X : ℝ) ^ (ε / 8) * (1 + Real.log (X : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmx : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2.trans hMX
      have hd : (m.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (ε / 40) :=
        (hdiv m hm1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg m) hmx (by positivity)) hCdiv_pos.le)
      have hd5 : (m.divisors.card : ℝ) ^ 5 ≤ Cdiv ^ 5 * (X : ℝ) ^ (ε / 8) := by
        calc (m.divisors.card : ℝ) ^ 5 ≤ (Cdiv * (X : ℝ) ^ (ε / 40)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 5
          _ = Cdiv ^ 5 * ((X : ℝ) ^ (ε / 40)) ^ 5 := by ring
          _ = Cdiv ^ 5 * (X : ℝ) ^ (ε / 8) := by
              rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 40)) 5, ← Real.rpow_mul hXpos.le]; congr 2; push_cast; ring
      exact (hα_norm m).trans (mul_le_mul_of_nonneg_right hd5 (by linarith))
    calc ∑ m ∈ Finset.Icc 1 M, ‖α m‖
        ≤ ∑ _m ∈ Finset.Icc 1 M, (Cdiv ^ 5 * (X : ℝ) ^ (ε / 8) * (1 + Real.log (X : ℝ))) := Finset.sum_le_sum hpt
      _ = (M : ℝ) * (Cdiv ^ 5 * (X : ℝ) ^ (ε / 8) * (1 + Real.log (X : ℝ))) := by simp [Nat.card_Icc]
      _ ≤ (64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε / 4)) * (Cdiv ^ 5 * (X : ℝ) ^ (ε / 8) * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hMpow (by positivity)
      _ = 64 * Cdiv ^ 5 * ((X : ℝ) ^ ((3 : ℝ) / 7 + ε / 4) * (X : ℝ) ^ (ε / 8)) * (1 + Real.log (X : ℝ)) := by ring
      _ = 64 * Cdiv ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) * (1 + Real.log (X : ℝ)) := by
          rw [← Real.rpow_add hXpos]; congr 3; ring
  have hterm : ∀ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
      ‖(lam d' : ℂ) * centeredErrZ a X d' (dirConv α g)‖ ≤
      ((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
        (64 * Cdiv ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) * (1 + Real.log (X : ℝ))) := by
    intro d' hd'
    obtain ⟨hdI, hodd, hcop⟩ := Finset.mem_filter.mp hd'
    have hd1 : 1 ≤ d' := (Finset.mem_Icc.mp hdI).1
    have hdX : (d' : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hdI).2.trans hQX
    have hphi1 : (1 : ℝ) ≤ (Nat.totient d' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have htau : (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ) ≤ Cdiv * (X : ℝ) ^ (ε / 40) :=
      (div_le_self (Nat.cast_nonneg _) hphi1).trans
        ((hdiv d' hd1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hdX (by positivity)) hCdiv_pos.le))
    have h1plus : 1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ) ≤ (1 + Cdiv) * (X : ℝ) ^ (ε / 40) := by
      have hge1 : 1 ≤ (X : ℝ) ^ (ε / 40) := Real.one_le_rpow hX1 (by positivity)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hlam d')).trans ?_
    refine (norm_centeredErrZ_typeI_box_le hd1 hodd hcop hK₁ χ α hα_supp hw_nn hw_mono).trans ?_
    have hstep1 : ((2 ^ v : ℕ) : ℝ) * (1 + (d'.divisors.card : ℝ) / (Nat.totient d' : ℝ)) * w K₂ ≤
        ((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) := by
      have ha' := mul_le_mul_of_nonneg_left h1plus (by positivity : (0 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ))
      have hb' := mul_le_mul ha' hwK₂ (hw_nn K₂) (by positivity)
      linarith
    exact mul_le_mul hstep1 hsum_α (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hcard : (((Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).card : ℝ) ≤
      (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
    have hc : ((Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).card ≤ Q :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hc : _ ≤ (Q : ℝ)).trans hQpow
  calc ‖∑ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
          (lam d' : ℂ) * centeredErrZ a X d' (dirConv α g)‖
      ≤ ∑ d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
          ‖(lam d' : ℂ) * centeredErrZ a X d' (dirConv α g)‖ := norm_sum_le _ _
    _ ≤ ∑ _d' ∈ (Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
          (((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
            (64 * Cdiv ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) * (1 + Real.log (X : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 1 Q).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).card : ℝ) *
          (((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
            (64 * Cdiv ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) * (1 + Real.log (X : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε) *
          (((2 ^ v : ℕ) : ℝ) * (1 + Cdiv) * (X : ℝ) ^ (ε / 40) * (1 + Real.log (X : ℝ)) *
            (64 * Cdiv ^ 5 * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) * (1 + Real.log (X : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 64 * Cdiv ^ 5 * (1 + Cdiv) * ((2 ^ v : ℕ) : ℝ) *
          ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ (ε / 40) * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8)) *
          (1 + Real.log (X : ℝ)) ^ 2 := by ring
    _ ≤ 64 * Cdiv ^ 5 * (1 + Cdiv) * ((2 ^ v : ℕ) : ℝ) * (X : ℝ) ^ (1 - ε / 2) *
          (1 + Real.log (X : ℝ)) ^ 2 := by
        have hpow : (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ (ε / 40) * (X : ℝ) ^ ((3 : ℝ) / 7 + 3 * ε / 8) ≤
            (X : ℝ) ^ (1 - ε / 2) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        gcongr

/-! ### 3. The 4-variable `[1/3 - ε/40, 1/2]` subset-sum partition lemma (ZERO `Type I₂`!) -/

/-- For any four reals `r 0, r 1, r 2, r 3 ∈ [0, 4/7 - ε/4]` summing to `[1 - ε/40, 1]`
(with `0 < ε ≤ 1/100`), there exists a nonempty subset `S ⊆ Fin 4` of size `≤ 3`
whose sum lies in `[1/3 - ε/40, 1/2]`. -/
theorem four_reals_subset_in_interval {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    (r : Fin 4 → ℝ) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ (4 : ℝ) / 7 - ε / 4)
    (hsum_lo : 1 - ε / 40 ≤ ∑ i : Fin 4, r i) (hsum_hi : ∑ i : Fin 4, r i ≤ 1) :
    ∃ S : Finset (Fin 4), S.Nonempty ∧ S.card ≤ 3 ∧
      (1 : ℝ) / 3 - ε / 40 ≤ ∑ i ∈ S, r i ∧ ∑ i ∈ S, r i ≤ (1 : ℝ) / 2 := by
  have hsum_eq : ∑ i : Fin 4, r i = r 0 + r 1 + r 2 + r 3 := by
    simp [Fin.sum_univ_four]
  rw [hsum_eq] at hsum_lo hsum_hi
  -- Case 1: some single element lies in `[1/3 - ε/40, 1/2]`
  by_cases h0 : (1 : ℝ) / 3 - ε / 40 ≤ r 0 ∧ r 0 ≤ (1 : ℝ) / 2
  · exact ⟨{0}, by simp, by simp, by simpa using h0.1, by simpa using h0.2⟩
  by_cases h1 : (1 : ℝ) / 3 - ε / 40 ≤ r 1 ∧ r 1 ≤ (1 : ℝ) / 2
  · exact ⟨{1}, by simp, by simp, by simpa using h1.1, by simpa using h1.2⟩
  by_cases h2 : (1 : ℝ) / 3 - ε / 40 ≤ r 2 ∧ r 2 ≤ (1 : ℝ) / 2
  · exact ⟨{2}, by simp, by simp, by simpa using h2.1, by simpa using h2.2⟩
  by_cases h3 : (1 : ℝ) / 3 - ε / 40 ≤ r 3 ∧ r 3 ≤ (1 : ℝ) / 2
  · exact ⟨{3}, by simp, by simp, by simpa using h3.1, by simpa using h3.2⟩
  -- Case 2: some single element exceeds `1/2` (and is `≤ 4/7 - ε/4`) -> take its 3-element complement!
  by_cases g0 : (1 : ℝ) / 2 < r 0
  · refine ⟨{1, 2, 3}, by simp, by decide, ?_, ?_⟩
    · have : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), r i = r 1 + r 2 + r 3 := by simp; ring
      rw [this]; linarith [hhi 0]
    · have : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), r i = r 1 + r 2 + r 3 := by simp; ring
      rw [this]; linarith
  by_cases g1 : (1 : ℝ) / 2 < r 1
  · refine ⟨{0, 2, 3}, by simp, by decide, ?_, ?_⟩
    · have : ∑ i ∈ ({0, 2, 3} : Finset (Fin 4)), r i = r 0 + r 2 + r 3 := by simp; ring
      rw [this]; linarith [hhi 1]
    · have : ∑ i ∈ ({0, 2, 3} : Finset (Fin 4)), r i = r 0 + r 2 + r 3 := by simp; ring
      rw [this]; linarith
  by_cases g2 : (1 : ℝ) / 2 < r 2
  · refine ⟨{0, 1, 3}, by simp, by decide, ?_, ?_⟩
    · have : ∑ i ∈ ({0, 1, 3} : Finset (Fin 4)), r i = r 0 + r 1 + r 3 := by simp; ring
      rw [this]; linarith [hhi 2]
    · have : ∑ i ∈ ({0, 1, 3} : Finset (Fin 4)), r i = r 0 + r 1 + r 3 := by simp; ring
      rw [this]; linarith
  by_cases g3 : (1 : ℝ) / 2 < r 3
  · refine ⟨{0, 1, 2}, by simp, by decide, ?_, ?_⟩
    · have : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), r i = r 0 + r 1 + r 2 := by simp; ring
      rw [this]; linarith [hhi 3]
    · have : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), r i = r 0 + r 1 + r 2 := by simp; ring
      rw [this]; linarith
  -- Case 3: ALL FOUR elements satisfy `r i < 1/3 - ε/40`!
  -- Every pair `{i, j}` has sum `< 2/3 - ε/20`, so if ANY pair has sum `∈ [1/3 - ε/40, 1/2]` we win;
  -- otherwise if `{0, 1}` has sum `> 1/2`, then `{2, 3}` lies in `[1/3 + ε/40, 1/2]`!
  have hr0 : r 0 < (1 : ℝ) / 3 - ε / 40 := by by_contra h; exact h0 ⟨not_lt.mp h, not_lt.mp g0⟩
  have hr1 : r 1 < (1 : ℝ) / 3 - ε / 40 := by by_contra h; exact h1 ⟨not_lt.mp h, not_lt.mp g1⟩
  have hr2 : r 2 < (1 : ℝ) / 3 - ε / 40 := by by_contra h; exact h2 ⟨not_lt.mp h, not_lt.mp g2⟩
  have hr3 : r 3 < (1 : ℝ) / 3 - ε / 40 := by by_contra h; exact h3 ⟨not_lt.mp h, not_lt.mp g3⟩
  by_cases p01 : (1 : ℝ) / 3 - ε / 40 ≤ r 0 + r 1 ∧ r 0 + r 1 ≤ (1 : ℝ) / 2
  · exact ⟨{0, 1}, by simp, by decide, by simpa using p01.1, by simpa using p01.2⟩
  by_cases p23 : (1 : ℝ) / 3 - ε / 40 ≤ r 2 + r 3 ∧ r 2 + r 3 ≤ (1 : ℝ) / 2
  · exact ⟨{2, 3}, by simp, by decide, by simpa using p23.1, by simpa using p23.2⟩
  by_cases p02 : (1 : ℝ) / 3 - ε / 40 ≤ r 0 + r 2 ∧ r 0 + r 2 ≤ (1 : ℝ) / 2
  · exact ⟨{0, 2}, by simp, by decide, by simpa using p02.1, by simpa using p02.2⟩
  by_cases p13 : (1 : ℝ) / 3 - ε / 40 ≤ r 1 + r 3 ∧ r 1 + r 3 ≤ (1 : ℝ) / 2
  · exact ⟨{1, 3}, by simp, by decide, by simpa using p13.1, by simpa using p13.2⟩
  by_cases p03 : (1 : ℝ) / 3 - ε / 40 ≤ r 0 + r 3 ∧ r 0 + r 3 ≤ (1 : ℝ) / 2
  · exact ⟨{0, 3}, by simp, by decide, by simpa using p03.1, by simpa using p03.2⟩
  -- Otherwise `{1, 2}` MUST succeed!
  -- Proof: for each complementary partition `{a,b} ∪ {c,d}`, one side ≥ (1 - ε/40)/2 > 1/3 - ε/40.
  -- Since neither lies in `[1/3 - ε/40, 1/2]`, the larger side must be `> 1/2`, so the smaller side is `< 1/2`,
  -- AND since each `r_i < 1/3 - ε/40`, the larger side is `< 2/3 - ε/20`, so the smaller side is `> 1/3 + ε/40`,
  -- contradiction! In fact ALREADY `{0, 1}` vs `{2, 3}` gives a contradiction!
  exfalso
  by_cases hgt : (1 : ℝ) / 2 < r 0 + r 1
  · exact p23 ⟨by linarith, by linarith⟩
  · by_cases hgt2 : (1 : ℝ) / 2 < r 2 + r 3
    · exact p01 ⟨by linarith, by linarith⟩
    · have h01_lt : r 0 + r 1 < (1 : ℝ) / 3 - ε / 40 := by by_contra h; exact p01 ⟨not_lt.mp h, not_lt.mp hgt⟩
      have h23_lt : r 2 + r 3 < (1 : ℝ) / 3 - ε / 40 := by by_contra h; exact p23 ⟨not_lt.mp h, not_lt.mp hgt2⟩
      linarith

/-! ### 4. Twisted Heath–Brown `k = 2` identity -/

/-- Twisted Heath–Brown `k = 2` pointwise identity for `n ≤ X` and any Dirichlet character `χ`. -/
theorem twisted_vonMangoldt_eq_hbTwo {q X n : ℕ} (hn : n ≤ X) (χ : DirichletCharacter ℂ q) :
    χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      2 * dirConv
            (fun k => χ (k : ZMod q) * (Real.log (k : ℝ) : ℂ))
            (fun k => χ (k : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)) n -
      dirConv
        (dirConv
          (fun k => χ (k : ZMod q) * (Real.log (k : ℝ) : ℂ))
          (fun k => χ (k : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ)))
        (dirConv
          (fun k => χ (k : ZMod q))
          (fun k => χ (k : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ))) n := by
  have hhb := Goldbach.Dyadic2k.HighModulus.vonMangoldt_eq_hbTwo_sqrt hn
  rw [hhb]
  unfold Goldbach.Dyadic2k.HighModulus.hbTwo dirConv
  dsimp only
  have hsub_eval : ∀ (f g : ArithmeticFunction ℝ) (k : ℕ), (f - g) k = f k - g k := fun _ _ _ => rfl
  simp only [hsub_eval, add_apply, Complex.ofReal_sub, Complex.ofReal_add, mul_sub, mul_add]
  have hpair : ∀ m : ℕ,
      χ (m : ZMod q) *
        (((ArithmeticFunction.log * Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X)) m : ℝ) : ℂ) =
      ∑ p ∈ m.divisorsAntidiagonal,
        (χ (p.1 : ZMod q) * (Real.log (p.1 : ℝ) : ℂ)) *
        (χ (p.2 : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) p.2 : ℂ)) := by
    intro m
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmul : p.1 * p.2 = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hchi : χ (m : ZMod q) = χ (p.1 : ZMod q) * χ (p.2 : ZMod q) := by
      rw [← hmul, Nat.cast_mul, map_mul]
    rw [hchi, Complex.ofReal_mul, ArithmeticFunction.log_apply]; ring
  have hzeta : ∀ m : ℕ,
      χ (m : ZMod q) *
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X)) m : ℝ) : ℂ) =
      ∑ s ∈ m.divisorsAntidiagonal,
        χ (s.1 : ZMod q) *
        (χ (s.2 : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) s.2 : ℂ)) := by
    intro m
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hmul : s.1 * s.2 = m := (Nat.mem_divisorsAntidiagonal.mp hs).1
    have hs1_ne : s.1 ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul; exact (Nat.mem_divisorsAntidiagonal.mp hs).2 hmul.symm
    have hchi : χ (m : ZMod q) = χ (s.1 : ZMod q) * χ (s.2 : ZMod q) := by
      rw [← hmul, Nat.cast_mul, map_mul]
    rw [hchi, Complex.ofReal_mul, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      ite_eq_right hs1_ne]
    simp [mul_assoc]
  have hquad :
      χ (n : ZMod q) *
        ((((ArithmeticFunction.log * Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X)) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X))) n : ℝ) : ℂ) =
      ∑ p ∈ n.divisorsAntidiagonal,
        (∑ r ∈ p.1.divisorsAntidiagonal,
          (χ (r.1 : ZMod q) * (Real.log (r.1 : ℝ) : ℂ)) *
          (χ (r.2 : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) r.2 : ℂ))) *
        (∑ s ∈ p.2.divisorsAntidiagonal,
          χ (s.1 : ZMod q) *
          (χ (s.2 : ZMod q) * (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) s.2 : ℂ))) := by
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hchi : χ (n : ZMod q) = χ (p.1 : ZMod q) * χ (p.2 : ZMod q) := by
      rw [← hmul, Nat.cast_mul, map_mul]
    rw [hchi, Complex.ofReal_mul, ← hpair p.1, ← hzeta p.2]; ring
  rw [hpair n, hquad]; ring

end
end Bfi47
