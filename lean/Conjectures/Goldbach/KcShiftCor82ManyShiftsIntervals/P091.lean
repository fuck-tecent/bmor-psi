import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P042
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P059
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P079
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P033
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P061
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P111
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P076
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.UniformArith
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P087
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P108
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P110
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P099
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P109

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble.
Source SHA256 5b1be36e05604ecb73448018166125c82a424a5f07cc5f71f880b1293b7a38b4; Git blob a73e65ffaa31a65c272a079df9b954ae7f16f787.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001



/-!
# Block 4 of the minor-arc reduction: assembly of Proposition 3.4 at the shift

Assembles `Prop34hStmt` from:
* Block 1 (`ExciseShiftStmt`): `(QY - QmajY) - SminPrim = O(V^2 X Y L^(-E))`,
* Block 2a (`Lem93ShiftAbsStmt`) and Block 2b (`SabsPrimStmt`): dyadic decomposition
  `SminPrim = sum_D (V^2 / D) pairTD D + O(V^2 X Y L^(-E))`,
* Block 3 (`SDSumStmt`, already proved as `sdSum`): `sum_D s_D^(1 - 1/(2R)) <= C`,
* `MinBadShiftStmt` (bad-state removal at precision `L^(-(E+1))`),
* `MinTransferShiftStmt` (base-point averaging at precision `L^(-2 R F)`),
* `MinContrShiftStmt` (model contraction with `E0 = (F + tpar) / 2`),
* `Lem51Stmt` and `Lem52Stmt` (via `pairA_le`), plus `normSq_fD_le` and `rough_count_le`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII
namespace C2Red

open Classical

/-! ## Parameter consequences of `ParamHyp` -/

lemma paramHyp_facts {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    MinorParamHyp θ₂ ζ ι ϱ ∧
    0 < Fpar C E ζ ζβ ∧
    Fpar C E ζ ζβ < tpar C E ζ ζβ ι ϱ k ∧
    tpar C E ζ ζβ ι ϱ k + 1 ≤ A0par C E ζ ζβ ι ϱ k ∧
    0 < A0par C E ζ ζβ ι ϱ k ∧
    ι * (k : ℝ) > 2 * tpar C E ζ ζβ ι ϱ k + ϱ ∧
    12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k ∧
    10 * (2 * (k : ℝ) + 3 * A0par C E ζ ζβ ι ϱ k + 1 + tpar C E ζ ζβ ι ϱ k + 2) ≤
      B0par δ C E ζ ζβ ι ϱ k ∧
    2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin_pos : 0 < min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by nlinarith)
  have hFt : Fpar C E ζ ζβ < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar; linarith
  have ht_hi : tpar C E ζ ζβ ι ϱ k ≤
      Fpar C E ζ ζβ + (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by
    unfold tpar; linarith [min_le_right (1 : ℝ) ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ))]
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 10 * (2 * (k : ℝ) + 3 * A0par C E ζ ζβ ι ϱ k + 1 + tpar C E ζ ζβ ι ϱ k + 2) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  refine ⟨⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1⟩, hF, hFt, by unfold A0par; exact le_rfl,
    hA0, by linarith, hB1, hB2, by linarith⟩

/-! ## Shifted marks and products of `m` marks -/

lemma isProdCard_facts {x : ℝ} {N : ℤ} {k m c : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hc : isProdCard x N k lam m c) :
    Squarefree c ∧ c.primeFactors.card = k * m ∧
      ∀ p ∈ c.primeFactors,
        Real.exp (lam 1) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ θ₂) := by
  classical
  obtain ⟨S, hS, rfl⟩ := hc
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  have hSdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := by
    intro i _ j _ hij
    exact (hdisj i j hij).mono (Finset.mem_powersetCard.mp (hS i)).1
      (Finset.mem_powersetCard.mp (hS j)).1
  set U : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion S with hUdef
  have hprod : ∏ i : Fin k, ∏ p ∈ S i, p = ∏ p ∈ U, p := by
    rw [hUdef, Finset.prod_biUnion hSdisj]
  have hprime : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact (HA.mem_markSet.mp ((Finset.mem_powersetCard.mp (hS i)).1 hpi)).2.1
  have hsq := KcThm26.MinRed.squarefree_prod_distinct_primes U id hprime (Set.injOn_id _)
  rw [hprod]
  refine ⟨by simpa using hsq.1, ?_, ?_⟩
  · have hpf : (∏ p ∈ U, p).primeFactors = U := by simpa using hsq.2
    rw [hpf, hUdef, Finset.card_biUnion hSdisj]
    have hcard : ∀ i : Fin k, (S i).card = m := fun i => (Finset.mem_powersetCard.mp (hS i)).2
    simp [hcard]
  · intro p hp
    have hpf : (∏ p ∈ U, p).primeFactors = U := by simpa using hsq.2
    rw [hpf] at hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    exact HA.mark_bounds hF hB0 hL1 ((Finset.mem_powersetCard.mp (hS i)).1 hpi)

/-- Uniqueness of the mark product `c` at an active position of `fD`. -/
lemma state_unique_of_fD_ne_zero {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    {J D Y M₁ M₂ a b c₂ d₂ g : ℕ} {α β : ℕ → ℂ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    {u u' : (ℕ × ℕ) × ℕ}
    (hu : u ∈ stateSet x N k lam J D Y M₁ M₂ g)
    (hf : fD x ζ a b c₂ d₂ α β u ≠ 0)
    (hu' : u' ∈ stateSet x N k lam J D Y M₁ M₂ g)
    (hpos : u'.1 = u.1) : u' = u := by
  classical
  obtain ⟨_, hdu, _, hpcu⟩ := mem_stateSet_iff.mp hu
  obtain ⟨_, hdu', _, hpcu'⟩ := mem_stateSet_iff.mp hu'
  obtain ⟨hsqu, hcardu, _⟩ := isProdCard_facts hF hB0 hL1 hpcu
  obtain ⟨hsqu', hcardu', hbu'⟩ := isProdCard_facts hF hB0 hL1 hpcu'
  have hm_rough : u.1.1 / u.2 = 1 ∨ Real.exp (Real.log x ^ ζ) < ((u.1.1 / u.2).minFac : ℝ) := by
    unfold fD at hf
    split_ifs at hf with hc
    · exact (Finset.mem_filter.mp hc.1).2
    · exact absurd rfl hf
  have hdiv_eq : u.1.1 = u.2 * (u.1.1 / u.2) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdu)).symm
  have hsub : u'.2.primeFactors ⊆ u.2.primeFactors := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpu' : p ∣ u'.2 := Nat.dvd_of_mem_primeFactors hp
    have hpx : p ∣ u.2 * (u.1.1 / u.2) := by
      rw [← hdiv_eq, ← hpos]
      exact hpu'.trans (Nat.dvd_of_mem_divisors hdu')
    have hp_lt : (p : ℝ) < Real.exp (Real.log x ^ ζ) :=
      (hbu' p hp).2.trans_lt (Real.exp_lt_exp.mpr hθζ)
    have hnotm : ¬ p ∣ (u.1.1 / u.2) := by
      intro hpm
      rcases hm_rough with hm1 | hmz
      · rw [hm1] at hpm
        exact hpr.one_lt.ne' (Nat.dvd_one.mp hpm)
      · have hmf : (u.1.1 / u.2).minFac ≤ p := Nat.minFac_le_of_dvd hpr.two_le hpm
        have hmfr : ((u.1.1 / u.2).minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmf
        linarith
    have hpu : p ∣ u.2 := (hpr.dvd_mul.mp hpx).resolve_right hnotm
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpu, hsqu.ne_zero⟩
  have hpf_eq : u'.2.primeFactors = u.2.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardu, hcardu'])
  have hc_eq : u'.2 = u.2 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsqu', hpf_eq,
      Nat.prod_primeFactors_of_squarefree hsqu]
  exact Prod.ext hpos hc_eq

/-- Coprimality of `u.1.1` to `N.natAbs` at an active state of `fD`. -/
lemma coprime_first_of_fD_ne_zero {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    {J D Y M₁ M₂ a b c₂ d₂ g : ℕ} {α β : ℕ → ℂ}
    (hN : N ≠ 0) (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hNlam : (N.natAbs : ℝ) < Real.exp (lam 1))
    (hNz : (N.natAbs : ℝ) < Real.exp (Real.log x ^ ζ))
    {u : (ℕ × ℕ) × ℕ}
    (hu : u ∈ stateSet x N k lam J D Y M₁ M₂ g)
    (hf : fD x ζ a b c₂ d₂ α β u ≠ 0) :
    Nat.Coprime u.1.1 N.natAbs := by
  obtain ⟨_, hdu, _, hpcu⟩ := mem_stateSet_iff.mp hu
  obtain ⟨hsqu, _, hbu⟩ := isProdCard_facts hF hB0 hL1 hpcu
  have hm_rough : u.1.1 / u.2 = 1 ∨ Real.exp (Real.log x ^ ζ) < ((u.1.1 / u.2).minFac : ℝ) := by
    unfold fD at hf
    split_ifs at hf with hc
    · exact (Finset.mem_filter.mp hc.1).2
    · exact absurd rfl hf
  have hNpos : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have hcop_c : Nat.Coprime u.2 N.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hpr hpc hpN
    have hp_mem : p ∈ u.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpc, hsqu.ne_zero⟩
    have hgt := (hbu p hp_mem).1
    have hle : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd hNpos hpN
    linarith
  have hcop_m : Nat.Coprime (u.1.1 / u.2) N.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hpr hpm hpN
    have hle : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd hNpos hpN
    rcases hm_rough with hm1 | hmz
    · rw [hm1] at hpm; exact hpr.one_lt.ne' (Nat.dvd_one.mp hpm)
    · have hmf : ((u.1.1 / u.2).minFac : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.minFac_le_of_dvd hpr.two_le hpm
      linarith
  have heq : u.1.1 = u.2 * (u.1.1 / u.2) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdu)).symm
  rw [heq]
  exact hcop_c.mul_left hcop_m

/-! ## Elementary numeric helpers -/

lemma exp_neg_le_rpow_shift {L B lam1 : ℝ} (hL : 0 < L) (h : B * Real.log L ≤ lam1) :
    Real.exp (-lam1) ≤ L ^ (-B) := by
  rw [Real.rpow_def_of_pos hL]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma rpow_theta_le_add_one {a θ : ℝ} (ha : 0 ≤ a) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    a ^ θ ≤ a + 1 := by
  by_cases h : a ≤ 1
  · exact (Real.rpow_le_one ha h hθ0).trans (by linarith)
  · push Not at h
    have h1 : a ^ θ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hθ1
    rw [Real.rpow_one] at h1
    linarith

lemma rough_card_le_three {x δ ζ : ℝ} {M a b : ℕ}
    (hxpos : 0 < x) (hL1 : 1 ≤ Real.log x) (hζ0 : 0 < ζ)
    (hM_lo : x ^ δ ≤ (M : ℝ)) (hMa : M ≤ a) (hb : b ≤ 2 * M)
    (h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x) :
    ((((Finset.Ioc a b).filter
        (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M : ℝ) * Real.log x ^ (-ζ) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  set z := Real.exp (L ^ ζ) with hzdef
  by_cases hab : a ≤ b
  swap
  · have hI : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hI]; simp; positivity
  have hLζ1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL1 hζ0.le
  have hz2 : 2 ≤ z := by
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  have hrc := rough_count_le a b z hz2 hab
  have hlogz : Real.log z = L ^ ζ := Real.log_exp _
  rw [hlogz] at hrc
  have hba : (b : ℝ) - (a : ℝ) ≤ (M : ℝ) := by
    have haR : (M : ℝ) ≤ (a : ℝ) := by exact_mod_cast hMa
    have hbR : (b : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hb
    linarith
  have hmain : 2 * ((b : ℝ) - (a : ℝ)) / L ^ ζ ≤ 2 * (M : ℝ) * L ^ (-ζ) := by
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htail : 1 + z ^ 8 * (1 + 4 * L ^ ζ) ^ 4 ≤ (M : ℝ) * L ^ (-ζ) := by
    have h1 : 1 ≤ z ^ 8 * (1 + 4 * L ^ ζ) ^ 4 := by
      have hz1 : 1 ≤ z ^ 8 := one_le_pow₀ (by linarith)
      have h41 : 1 ≤ (1 + 4 * L ^ ζ) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have h2 : 1 + 4 * L ^ ζ ≤ Real.exp (4 * L ^ ζ) := by
      have := Real.add_one_le_exp (4 * L ^ ζ); linarith
    have h4 : (1 + 4 * L ^ ζ) ^ 4 ≤ Real.exp (16 * L ^ ζ) := by
      calc (1 + 4 * L ^ ζ) ^ 4 ≤ (Real.exp (4 * L ^ ζ)) ^ 4 :=
            pow_le_pow_left₀ (by linarith) h2 4
        _ = Real.exp (16 * L ^ ζ) := by rw [← Real.exp_nat_mul]; ring_nf
    have hz8 : z ^ 8 = Real.exp (8 * L ^ ζ) := by
      rw [hzdef, ← Real.exp_nat_mul]; ring_nf
    have h2e : (2 : ℝ) ≤ Real.exp (L ^ ζ) := by linarith
    have hprod : 1 + z ^ 8 * (1 + 4 * L ^ ζ) ^ 4 ≤ Real.exp (25 * L ^ ζ) := by
      calc 1 + z ^ 8 * (1 + 4 * L ^ ζ) ^ 4 ≤ 2 * (z ^ 8 * (1 + 4 * L ^ ζ) ^ 4) := by linarith
        _ ≤ Real.exp (L ^ ζ) * (Real.exp (8 * L ^ ζ) * Real.exp (16 * L ^ ζ)) := by
            rw [hz8]
            exact mul_le_mul h2e (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (25 * L ^ ζ) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hlogL : ζ * Real.log L ≤ L ^ ζ := by
      have hpos : 0 < L ^ ζ := Real.rpow_pos_of_pos hLpos ζ
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_rpow hLpos] at hle
      linarith
    have hexp : Real.exp (25 * L ^ ζ) ≤ x ^ δ * L ^ (-ζ) := by
      have e1 : x ^ δ = Real.exp (Real.log x * δ) := Real.rpow_def_of_pos hxpos δ
      have e2 : L ^ (-ζ) = Real.exp (Real.log L * (-ζ)) := Real.rpow_def_of_pos hLpos (-ζ)
      rw [e1, e2, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← hLdef]
      nlinarith
    have hM : x ^ δ * L ^ (-ζ) ≤ (M : ℝ) * L ^ (-ζ) :=
      mul_le_mul_of_nonneg_right hM_lo (Real.rpow_nonneg hLpos.le _)
    linarith
  linarith

/-! ## Block 2 assembly: `Lem93ShiftAbsStmt` + `SabsPrimStmt` → `Lem93ShiftStmt` -/

theorem lem93Shift_of_abs (h93 : Lem93ShiftAbsStmt) (hsabs : SabsPrimStmt) :
    Lem93ShiftStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨_, _, _, _, hA0, _, hB1, _, _⟩ := paramHyp_facts hP
  obtain ⟨x₁, hx₁3, h93_app⟩ := h93 θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Cs, hCs, x₂, hx₂3, hsabs_app⟩ := hsabs θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  refine ⟨450 * (k : ℝ) * Cs, by positivity, max x₁ x₂, le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁3 hx1
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have h1 := h93_app x hx1 lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  have h2 := hsabs_app x hx2 lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  set J := Jpar x ι with hJdef
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hι1 : ι < 1 := by linarith
  have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
      calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
        _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
        _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
      mul_le_mul hJle (by linarith) (by positivity) (by positivity)
    have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]; ring
    linarith
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-(B0par δ C E ζ ζβ ι ϱ k)) :=
    exp_neg_le_rpow_shift hLpos hD.1.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_exp : ι + 1 + (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8) + E ≤ B0par δ C E ζ ζβ ι ϱ k := by
    nlinarith
  have hLpow : L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k)) *
      L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hSabs0 : 0 ≤ SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β := by
    unfold SabsPrim
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k))) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ DyadicR x ι lam Y,
            ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
      ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
          SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β := h1
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k)))) *
          (Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)) :=
        mul_le_mul hpref h2 hSabs0 (by positivity)
    _ = 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k)) *
            L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)) := by ring
    _ ≤ 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)

/-! ## Single-scale Piece 4 helper -/

/-- `pairA` at scale `D`, matching `pairTD` with `KA` in place of `KT`. -/
noncomputable def pairAD (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KA x N k lam η ψ A₀ h (Jpar x ι) D Y g u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

lemma dyadic_log_bounds {x θ₂ ι ϱ B₀ : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθ0 : 0 < θ₂) (hι : 0 < ι) (hθιϱ : θ₂ + ι < ϱ) (hk : 1 ≤ k)
    (hY1 : 1 ≤ Y) (hAY : (AY x N k lam Y).Nonempty)
    (hkL2 : 2 ≤ (k : ℝ) * Real.log x ^ θ₂)
    (hDy_le_L : 13 * (k : ℝ) * Real.log x ^ (θ₂ + ι) ≤ Real.log x) :
    Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * Real.log x ^ θ₂ ∧
    ((DyadicR x ι lam Y).card : ℝ) ≤ Real.log x ∧
    Real.log x ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  obtain ⟨a₀, ha₀⟩ := hAY
  have hY_hi : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    have h1 := HA.AY_le_exp hF hB0 hL1 ha₀
    have h2 : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (HA.AY_facts hF hB0 hL1 ha₀).1.1
    linarith
  have hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂ := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h22 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h4Y : ((4 * Y : ℕ) : ℝ) ≤ Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      push_cast
      calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul he2 hY_hi (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]
    have hlg := (Real.log_le_log (by positivity) h4Y).trans_eq (Real.log_exp _)
    linarith
  have hJle : (Jpar x ι : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hcard : ((DyadicR x ι lam Y).card : ℝ) ≤ L := by
    set J := Jpar x ι
    have hcard1 : (DyadicR x ι lam Y).card ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hpow_le : ((2 : ℝ) ^ Nat.log 2 ((4 * Y) ^ (2 * J))) ≤
        (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0))
    have hlog_ineq : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) * Real.log 2 ≤
        (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hprod : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤ 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have h1 : (2 * (J : ℝ)) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul (by linarith) hlog4Y
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
      have h2 : (2 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 6 * (k : ℝ) * L ^ (θ₂ + ι) := by
        rw [Real.rpow_add hLpos]; ring
      linarith
    have hlog_bd : (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) ≤ 12 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have := mul_le_mul_of_nonneg_left hlog2.le
        (Nat.cast_nonneg (Nat.log 2 ((4 * Y) ^ (2 * J))))
      linarith
    have hcard_r : ((DyadicR x ι lam Y).card : ℝ) ≤ (Nat.log 2 ((4 * Y) ^ (2 * J)) : ℝ) + 1 := by
      exact_mod_cast hcard1
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hLθι1 : 1 ≤ L ^ (θ₂ + ι) := Real.one_le_rpow hL1.le (by linarith)
    have h1le : (1 : ℝ) ≤ (k : ℝ) * L ^ (θ₂ + ι) := by nlinarith
    linarith
  have h2R : L ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1.le hθιϱ.le).trans
      (two_Rpar_ge x ϱ (by linarith) hL1.le)
  exact ⟨hlog4Y, hcard, h2R⟩

lemma piece4_scale_le {L C E ζ ζβ ι θ₂ ϱ V κ sD Mtr : ℝ} {D Y M₁ M₂ J R k : ℕ}
    {pairA TRv : ℂ}
    (hL1 : 1 < L) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hζβ : ζβ = 0 ∨ ζβ = ζ) (hϱ0 : 0 < ϱ)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM1 : 1 ≤ M₁) (hM2 : 1 ≤ M₂) (hJ1 : 1 ≤ J) (hR1 : 1 ≤ R)
    (hk1 : 1 ≤ k) (hκ0 : 0 ≤ κ) (hsD0 : 0 ≤ sD) (hMtr0 : 0 ≤ Mtr)
    (hDhi : D ≤ (4 * Y) ^ (2 * J))
    (hJle : (J : ℝ) ≤ L ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ θ₂)
    (h2R_θι : L ^ (θ₂ + ι) ≤ 2 * (R : ℝ))
    (h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ))
    (hpairA : ‖pairA‖ ≤
      (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
          (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 * ‖TRv‖) ^
          (1 / (2 * (R : ℝ))))
    (hTR : ‖TRv / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
      Mtr * L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ)) :
    ‖((V ^ 2 / (D : ℝ) : ℝ) : ℂ) * pairA‖ ≤
      (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))) *
        V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
        sD ^ (1 - 1 / (2 * (R : ℝ))) := by
  have hLpos : 0 < L := by linarith
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hXpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  set X : ℝ := (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) with hXdef
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθdef
  have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have h2Rpos : (0 : ℝ) < 2 * (R : ℝ) := by linarith
  have hθ0 : 0 < θ := div_pos one_pos h2Rpos
  have hθhalf : θ ≤ 1 / 2 := by
    rw [hθdef, div_le_div_iff₀ h2Rpos (by norm_num)]; linarith
  have hθ1 : θ ≤ 1 := by linarith
  have h1θ0 : 0 ≤ 1 - θ := by linarith
  have h1θ1 : 1 - θ ≤ 1 := by linarith
  -- Factor 1
  have hF1 : (9 * X * L ^ (4 * C - ζ - ζβ) * sD) ^ (1 - θ) ≤
      9 * X ^ (1 - θ) * L ^ ((4 * C - ζ - ζβ) * (1 - θ)) * sD ^ (1 - θ) := by
    rw [Real.mul_rpow (by positivity) hsD0,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hLpos.le _),
      Real.mul_rpow (by norm_num) hXpos.le,
      ← Real.rpow_mul hLpos.le]
    have h9 : (9 : ℝ) ^ (1 - θ) ≤ 9 := by
      calc (9 : ℝ) ^ (1 - θ) ≤ (9 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1θ1
        _ = 9 := Real.rpow_one _
    gcongr
  -- Factor 2
  have hTR_norm : ‖TRv‖ ≤ X * (Mtr * L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ)) := by
    have hnd : ‖TRv / (X : ℂ)‖ = ‖TRv‖ / X := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos]
    have hTR' : ‖TRv / (X : ℂ)‖ ≤ Mtr * L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ) := by
      simpa [hXdef] using hTR
    rw [hnd, div_le_iff₀ hXpos] at hTR'
    linarith
  have h2_23 : ((2 : ℝ) ^ 23) ^ θ ≤ (2 : ℝ) ^ 23 := by
    calc ((2 : ℝ) ^ 23) ^ θ ≤ ((2 : ℝ) ^ 23) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 2 ^ 23 := Real.rpow_one _
  have hR_rpow : (R : ℝ) ^ θ ≤ 2 := by
    have hlt : R ≤ 2 ^ (2 * R) := (Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hRle : (R : ℝ) ≤ (2 : ℝ) ^ (2 * (R : ℝ)) := by
      have h' : (R : ℝ) ≤ ((2 ^ (2 * R) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h'
      rwa [show (2 : ℝ) ^ (2 * (R : ℝ)) = (2 : ℝ) ^ ((2 * R : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    calc (R : ℝ) ^ θ ≤ ((2 : ℝ) ^ (2 * (R : ℝ))) ^ θ :=
          Real.rpow_le_rpow (by positivity) hRle hθ0.le
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), hθdef, mul_one_div_cancel h2Rpos.ne', Real.rpow_one]
  have hDY_rpow : (((D * Y : ℕ) : ℝ)) ^ θ ≤ Real.exp (9 * (k : ℝ)) := by
    have hDY_le : D * Y ≤ (4 * Y) ^ (2 * J + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul hDhi (by omega)
    have hlogDY : Real.log ((D * Y : ℕ) : ℝ) ≤ 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
      have h1 : Real.log ((D * Y : ℕ) : ℝ) ≤
          ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := by
        calc Real.log ((D * Y : ℕ) : ℝ) ≤ Real.log (((4 * Y : ℕ) : ℝ) ^ (2 * J + 1)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hDY_le)
          _ = ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) := Real.log_pow _ _
      have h2J1 : ((2 * J + 1 : ℕ) : ℝ) ≤ 3 * L ^ ι := by
        push_cast
        have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
        linarith
      have h2 : ((2 * J + 1 : ℕ) : ℝ) * Real.log ((4 * Y : ℕ) : ℝ) ≤
          (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul h2J1 hlog4Y
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * Y))) (by positivity)
      have h3 : (3 * L ^ ι) * (3 * (k : ℝ) * L ^ θ₂) = 9 * (k : ℝ) * L ^ (θ₂ + ι) := by
        rw [Real.rpow_add hLpos]; ring
      linarith
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    rw [hθdef, mul_one_div, div_le_iff₀ h2Rpos]
    have hk0 : (0 : ℝ) ≤ 9 * (k : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h2R_θι hk0
    linarith
  have hMtr_rpow : Mtr ^ θ ≤ Mtr + 1 := rpow_theta_le_add_one hMtr0 hθ0.le hθ1
  have hLC2 : (L ^ (2 * C)) ^ 2 = L ^ (4 * C) := by
    rw [sq, ← Real.rpow_add hLpos]; congr 1; ring
  have hF2_base : 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 * ‖TRv‖ ≤
      ((2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * Mtr) * X) *
        (L ^ (4 * C) * L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ)) := by
    rw [hLC2]
    have hmul := mul_le_mul_of_nonneg_left hTR_norm
      (show 0 ≤ 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * L ^ (4 * C) by positivity)
    linarith
  have hF2 : (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 * ‖TRv‖) ^ θ ≤
      (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1)) * X ^ θ *
        (L ^ (4 * C * θ) * L ^ (-Fpar C E ζ ζβ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hF2_base hθ0.le
    have hsplitR : (((2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * Mtr) * X) *
        (L ^ (4 * C) * L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ))) ^ θ =
        ((2 : ℝ) ^ 23) ^ θ * (R : ℝ) ^ θ * (((D * Y : ℕ) : ℝ)) ^ θ * Mtr ^ θ * X ^ θ *
          (L ^ (4 * C * θ) * L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ * θ)) := by
      have hP : 0 ≤ L ^ (4 * C) := Real.rpow_nonneg hLpos.le _
      have hQ : 0 ≤ L ^ (-(2 * (R : ℝ)) * Fpar C E ζ ζβ) := Real.rpow_nonneg hLpos.le _
      have h23 : (0 : ℝ) ≤ 2 ^ 23 := by positivity
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      have hDY0 : (0 : ℝ) ≤ ((D * Y : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h23 hR0) hDY0) hMtr0)
          hXpos.le) (mul_nonneg hP hQ),
        Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg h23 hR0) hDY0) hMtr0) hXpos.le,
        Real.mul_rpow (mul_nonneg (mul_nonneg h23 hR0) hDY0) hMtr0,
        Real.mul_rpow (mul_nonneg h23 hR0) hDY0, Real.mul_rpow h23 hR0, Real.mul_rpow hP hQ,
        ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le]
    rw [hsplitR] at h1
    have hexp : -(2 * (R : ℝ)) * Fpar C E ζ ζβ * θ = -Fpar C E ζ ζβ := by
      rw [hθdef]; field_simp [h2Rpos.ne']
    rw [hexp] at h1
    have hcoef : ((2 : ℝ) ^ 23) ^ θ * (R : ℝ) ^ θ * (((D * Y : ℕ) : ℝ)) ^ θ * Mtr ^ θ ≤
        2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) := by
      gcongr
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hXpos.le _)) (by positivity))
  -- Combine powers of L
  have hL_comb : L ^ ((4 * C - ζ - ζβ) * (1 - θ)) * (L ^ (4 * C * θ) * L ^ (-Fpar C E ζ ζβ)) ≤
      L ^ (-E) * Real.exp (2 / ϱ) := by
    have he1 : L ^ ((4 * C - ζ - ζβ) * (1 - θ)) * (L ^ (4 * C * θ) * L ^ (-Fpar C E ζ ζβ)) =
        L ^ (-E) * L ^ ((ζ + ζβ) * θ) := by
      rw [← mul_assoc, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      congr 1; unfold Fpar; ring
    rw [he1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hLpos.le _)
    have hlogL : Real.log L ≤ (2 * (R : ℝ)) / ϱ := by
      have hpos : 0 < L ^ ϱ := Real.rpow_pos_of_pos hLpos ϱ
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_rpow hLpos] at hle
      rw [le_div_iff₀ hϱ0]
      linarith
    have hζsum : 0 ≤ ζ + ζβ ∧ ζ + ζβ ≤ 2 := by
      rcases hζβ with rfl | rfl <;> constructor <;> linarith
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    have hstep : Real.log L * ((ζ + ζβ) * θ) ≤ ((2 * (R : ℝ)) / ϱ) * (2 * θ) :=
      mul_le_mul hlogL (mul_le_mul_of_nonneg_right hζsum.2 hθ0.le)
        (mul_nonneg hζsum.1 hθ0.le) (by positivity)
    have heq : ((2 * (R : ℝ)) / ϱ) * (2 * θ) = 2 / ϱ := by
      rw [hθdef]; field_simp [h2Rpos.ne', hϱ0.ne']
    linarith
  -- Combine Factors 1 and 2
  have hX_comb : X ^ (1 - θ) * X ^ θ = X := by
    rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
  have hpair_bd : ‖pairA‖ ≤
      (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))) *
        X * L ^ (-E) * sD ^ (1 - θ) := by
    have h1 := hpairA.trans (mul_le_mul hF1 hF2 (Real.rpow_nonneg (by positivity) _) (by positivity))
    have h2 : (9 * X ^ (1 - θ) * L ^ ((4 * C - ζ - ζβ) * (1 - θ)) * sD ^ (1 - θ)) *
          ((2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1)) * X ^ θ *
            (L ^ (4 * C * θ) * L ^ (-Fpar C E ζ ζβ))) =
        (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1))) *
          (X ^ (1 - θ) * X ^ θ) *
          (L ^ ((4 * C - ζ - ζβ) * (1 - θ)) * (L ^ (4 * C * θ) * L ^ (-Fpar C E ζ ζβ))) *
          sD ^ (1 - θ) := by ring
    rw [h2, hX_comb] at h1
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_comb
        (show 0 ≤ 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1)) * X by positivity))
      (Real.rpow_nonneg hsD0 (1 - θ))
    linarith
  have hscal0 : 0 ≤ V ^ 2 / (D : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal0]
  calc (V ^ 2 / (D : ℝ)) * ‖pairA‖
      ≤ (V ^ 2 / (D : ℝ)) *
          ((9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))) *
            X * L ^ (-E) * sD ^ (1 - θ)) := mul_le_mul_of_nonneg_left hpair_bd hscal0
    _ = (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))) *
          V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * sD ^ (1 - θ) := by
        rw [hXdef]; field_simp [hDpos.ne']

/-! ## Main assembly: `Prop34hStmt` -/

set_option maxHeartbeats 2000000 in
/-- Minor-arc estimate `Prop34hStmt` assembled from Block 1 (`ExciseShiftStmt`),
Block 2 (`Lem93ShiftStmt`), Block 3 (`SDSumStmt`), and Section 5 (`MinBad`, `MinTransfer`,
`MinContr`, `Lem51`, `Lem52`). -/
theorem prop34h_of_lem93
    (hexc : ExciseShiftStmt)
    (h93 : Lem93ShiftStmt)
    (hsd : SDSumStmt)
    (hbad : MinBadShiftStmt)
    (htr : MinTransferShiftStmt)
    (hctr : MinContrShiftStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hζh, hι, hθιϱ, hϱ1, hδ0, hδ2, hC, hE, hζβ, hF0, hk, hιk⟩ := hP'
  obtain ⟨hMP, _, hFt, hA0_le, hA0_pos, hιk_t, _, hB_ctr, hB2⟩ := paramHyp_facts hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA0def
  set B₀ := B0par δ C E ζ ζβ ι ϱ k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := tpar C E ζ ζβ ι ϱ k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hE0_pos : 0 < E₀ := by linarith
  have hE0_lt : E₀ < t := by linarith
  have hF_le_E0 : F ≤ E₀ := by linarith
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  -- Obtain constants and thresholds from each block
  obtain ⟨Cexc, hCexc, x_exc, hx_exc3, hexc_app⟩ :=
    hexc θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨C93, hC93, x_93, hx_933, h93_app⟩ :=
    h93 θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Csd, hCsd, x_sd, hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2 hk N hN
  obtain ⟨Cbad, hCbad, x_bad, hx_bad3, hbad_app⟩ :=
    hbad θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Ctr, hCtr, x_tr, hx_tr3, htr_app⟩ :=
    htr θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Cctr, hCctr, x_ctr, hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ hMP E₀ t A₀ k hE0_pos hE0_lt hA0_le hk hιk_t η ψ hη hψ δ hδ0 hδ2 N hN
  -- Auxiliary large-L threshold
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      (N.natAbs : ℝ) + 1 ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) ∧
      ((N.natAbs : ℝ) + 1) ≤ L ^ ζ := by
    refine ((((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (Filter.eventually_ge_atTop ((N.natAbs : ℝ) + 1))).and
      (ev_rpow' 3 θ₂ ζ hθζ)).and
      (ev_rpow' (26 / δ) ζ 1 hζ1)).and
      ((tendsto_rpow_atTop hθ0).eventually_ge_atTop 2)).and
      (ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1)).and
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ζ)).eventually_ge_atTop ((N.natAbs : ℝ) + 1))
      |>.mono fun L h => ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set Mtr : ℝ := Ctr * (Cctr + 1) with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ)) with hK4def
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd with hCtotdef
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc x_93) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀))) with hx0def
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx => ?_⟩
  have hxx_exc : x_exc ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, hNL, h3θζ, h26δ, h2θ, h13k, hNζ⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_one] at h26δ h13k
  have h26 : 26 * L ^ ζ ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left h26δ hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
  have h2θζ : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  intro lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 hAY
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, hβsupp⟩ := id hCo
  have hx1 : 1 ≤ x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxδ1.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hxδ1.trans hM₂lo)
  set V := Vmass x N k lam with hVdef
  set J := Jpar x ι with hJdef
  set R := Rpar x ϱ with hRdef
  set Dy := DyadicR x ι lam Y with hDydef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hκ0 : 0 ≤ kappaJ x N k lam J := by
    unfold kappaJ; exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  -- Dyadic scale bounds
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_bounds hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRanges x δ N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- Piece 1: Excision
  have hP1 : ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖ ≤
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    hexc_app x hxx_exc lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  -- Piece 2: Lemma 9.3
  have hP2 : ‖SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    h93_app x hxx_93 lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  -- Piece 3: Bad-state removal
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
          Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
      intro r hr
      have hbd := hbad_app x hxx_bad lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr)
        hMa hb hMc hd (fun m => star (α m)) β hαstar hβ h hh
      have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              ‖pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
                pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
            mul_le_mul_of_nonneg_left hbd hscal
        _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
            field_simp [hDpos.ne']
    have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
      have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
      rw [e, ← Real.rpow_add hLpos]
      congr 1; ring
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
          Finset.sum_le_sum hper
      _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_right hDy_card (by positivity)
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]
  -- Piece 4: Spectral reduction + Transfer + Contraction + SDSum
  have hFam_ctr : Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB_ctr (Real.log_nonneg hL1.le)) hFam.1,
      hFam.2.1, hFam.2.2⟩
  have hNlam : (N.natAbs : ℝ) < Real.exp (lam 1) := by
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
    have h2 : L ≤ Real.exp (lam 1) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    linarith
  have hNz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  -- Rough counts for Im and In
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le (by linarith) hM₁lo hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ M₂ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (rough_card_le_three hxpos hL1.le (by linarith) hM₂lo hMc hd h26)
  have hP4 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
          K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      set D : ℕ := 2 ^ r with hDdef
      have hMR := hDy_MR r hr
      have hD1 : 1 ≤ D := Nat.one_le_two_pow
      have hDhi : D ≤ (4 * Y) ^ (2 * J) := hMR.2.2.2.2.2.2.2.2
      -- Apply pairA_le
      set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) β
      have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
        intro u
        simp only [f, fD]
        split_ifs
        · rw [norm_mul, norm_star]
          calc ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C * L ^ C :=
                mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
            _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
        fun g u hu hf u' hu' hpos =>
          state_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
      have hpair := pairA_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
        (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
        h51 h52 f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
      -- Apply normSq_fD_le
      have hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          Nat.Coprime u.1.1 N.natAbs :=
        fun g u hu hf => coprime_first_of_fD_ne_zero hN hFam hB0_pos hL1 hNlam hNz hu hf
      have hnf := normSq_fD_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
        (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
        (α := fun m => star (α m)) (β := β) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
      set sD : ℝ := kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ)) with hsDdef
      have hsD0 : 0 ≤ sD := by positivity
      have hnorm_le : kappaJ x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
          9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
        have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
              ‖f u‖ ^ 2 ≤
            L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetD x N k lam J D Y M₁ b).card : ℝ) := by
          refine hnf.trans ?_
          rw [hLC4]
          have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
          have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
        calc kappaJ x N k lam J *
                ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
            ≤ kappaJ x N k lam J *
                (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
                  ((CsetD x N k lam J D Y M₁ b).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnf2 hκ0
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
                (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
              rw [hsDdef]; field_simp [hDYpos.ne']; ring
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
              rw [hLcomb]
      have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
        have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hpair' : ‖pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
          (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
              (1 - 1 / (2 * (R : ℝ))) *
            (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
              ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
        refine hpair.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow
          (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          hnorm_le h1θ0
      -- Apply MinContr + MinTransfer
      have hW0 : 0 ≤ Wpar R D Y := by unfold Wpar; positivity
      have hWle : Wpar R D Y ≤ Wpar R D Y + 20 := by linarith
      have hMsup_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
          ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
        intro s hs t₀ ht₀ rv hrv
        have hc : ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * E₀) :=
          hctr_app x hxx_ctr lam hFam_ctr M₁ M₂ Y D hMR h hh (Wpar R D Y) hW0 hWle
            s hs t₀ ht₀ rv hrv
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hCctr.le)
        apply Real.rpow_le_rpow_of_exponent_le hL1.le
        have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
        linarith
      have hTR_bd := htr_app x hxx_tr lam hFam M₁ M₂ Y D hMR h hh
        (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
      have hTR_bd' : ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
        refine hTR_bd.trans_eq ?_
        rw [hMtrdef]; ring
      exact piece4_scale_le (V := V) (κ := kappaJ x N k lam J) (sD := sD) (Mtr := Mtr)
        hL1 (by linarith) hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 (by positivity)
        hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd'
    have hsd_bd := hsd_app x hxx_sd lam hFam Y M₁ b hY1 hAY hM₁1 hb
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Finset.sum_le_sum hper
      _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ∑ r ∈ Dy, (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
          mul_le_mul_of_nonneg_left hsd_bd (by positivity)
      _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
  -- Final 4-way triangle inequality
  have hdecomp :
      ((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
        (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
          SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
        (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) := by
    have hsplit :
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) =
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have htri1 := norm_add_le
    (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β)
    (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have htri2 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
        pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
  have htri3 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
      (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have hsum_eq :
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) =
      Ctot * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    rw [hCtotdef]; ring
  linarith

/-- Main assembly of `Prop34hStmt` taking Blocks 1, 2a, 2b, 3 and Section 5 as premises. -/
theorem prop34h_assemble
    (hexc : ExciseShiftStmt)
    (h93 : Lem93ShiftAbsStmt)
    (hsabs : SabsPrimStmt)
    (hsd : SDSumStmt)
    (hbad : MinBadShiftStmt)
    (htr : MinTransferShiftStmt)
    (hctr : MinContrShiftStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hStmt :=
  prop34h_of_lem93 hexc (lem93Shift_of_abs h93 hsabs) hsd hbad htr hctr h51 h52

/-- Assembly of `Prop34hStmt` plugging in the already-proved Block 3 (`sdSum`). -/
theorem prop34h_of_blocks_red
    (hexc : ExciseShiftStmt)
    (h93 : Lem93ShiftAbsStmt)
    (hsabs : SabsPrimStmt)
    (hbad : MinBadShiftStmt)
    (htr : MinTransferShiftStmt)
    (hctr : MinContrShiftStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hStmt :=
  prop34h_assemble hexc h93 hsabs sdSum hbad htr hctr h51 h52

/- Uniform primitive reduction: the extra mark exponent absorbs the actual shift loss. -/
theorem lem93Shift_uniformN : (∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧
  ∀ B : ℝ, B₂ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ H hH
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨_, _, _, _, hA0, _, hB1, _, _⟩ := paramHyp_facts hP
  let B₂ := max (B0par δ C E ζ ζβ ι ϱ k + H) (H + 1)
  have hbase : B0par δ C E ζ ζβ ι ϱ k ≤ B₂ := by
    have := le_max_left (B0par δ C E ζ ζβ ι ϱ k + H) (H + 1)
    linarith
  have hBbase2 : 2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := paramHyp_facts hP
    exact h
  refine ⟨B₂, hBbase2.trans hbase, hbase, ?_⟩
  intro B hBB
  have hBH : H < B := by
    have := (le_max_right (B0par δ C E ζ ζβ ι ϱ k + H) (H + 1)).trans hBB
    linarith
  have hBsum : B0par δ C E ζ ζβ ι ϱ k + H ≤ B :=
    (le_max_left _ _).trans hBB
  obtain ⟨x₁, hx₁3, h93_app⟩ := lem93ShiftAbs_uniform_geometric θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ
  obtain ⟨x₂, hx₂3, hsabs_app⟩ := sabsPrim_uniform_geometric θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ
  obtain ⟨xr, hxr3, hr⟩ := KcCor82Uniform.uniform_shift_ranges H (ζ / 2) B hH (by linarith) hBH
  refine ⟨450 * (k : ℝ) * 181248, by positivity, max x₁ (max x₂ xr),
    hx₁3.trans (le_max_left _ _), ?_⟩
  intro x hx N hN hNlog lam M₁ M₂ a b c₂ d₂ α β hDstrong h hh Y hY hAY
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : x₂ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxr : xr ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx3 : 3 ≤ x := hx₁3.trans hx1
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLgt : 1 < L := by
    rw [hLdef, Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have hD : TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β :=
    ⟨⟨(mul_le_mul_of_nonneg_right (hbase.trans hBB) (Real.log_nonneg hL1)).trans hDstrong.1.1,
      hDstrong.1.2⟩, hDstrong.2⟩
  have hs := hr x hxr N hNlog (lam 1) hDstrong.1.1
  have hNz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) :=
    hs.2.1.trans_lt (Real.exp_lt_exp.mpr
      (Real.rpow_lt_rpow_of_exponent_lt hLgt (by linarith : ζ / 2 < ζ)))
  have h1 := h93_app x hx1 N hN hNz lam M₁ M₂ a b c₂ d₂ α β hs.1 hD h hh Y hY hAY
  have hraw := hsabs_app x hx2 N hN hs.2.2.2 lam M₁ M₂ a b c₂ d₂ α β hs.1 hD h hh Y hY hAY
  have hCs := KcCor82Uniform.primitive_constant_le hL1 hH hNlog
  have h2 : SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β ≤
      181248 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8 + H) := by
    calc _ ≤ (181248 * L ^ H) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8) :=
        hraw.trans (by gcongr)
      _ = _ := by
        rw [Real.rpow_add hLpos (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8) H]
        ring
  set J := Jpar x ι with hJdef
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hι1 : ι < 1 := by linarith
  have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
      calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
        _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
        _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
      mul_le_mul hJle (by linarith) (by positivity) (by positivity)
    have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]; ring
    linarith
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-(B0par δ C E ζ ζβ ι ϱ k + H)) :=
    exp_neg_le_rpow_shift hLpos ((mul_le_mul_of_nonneg_right hBsum (Real.log_nonneg hL1)).trans hDstrong.1.1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_exp : ι + 1 + (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8 + H) + E ≤ B0par δ C E ζ ζβ ι ϱ k + H := by
    nlinarith
  have hLpow : L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k + H)) *
      L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8 + H) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hSabs0 : 0 ≤ SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β := by
    unfold SabsPrim
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k + H))) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ DyadicR x ι lam Y,
            ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
      ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
          SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β := h1
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k + H)))) *
          (181248 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8 + H)) :=
        mul_le_mul hpref h2 hSabs0 (by positivity)
    _ = 450 * (k : ℝ) * 181248 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k + H)) *
            L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8 + H)) := by ring
    _ ≤ 450 * (k : ℝ) * 181248 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)

/- Uniform minor-arc assembly; every numerical threshold is chosen before the shift. -/
set_option maxHeartbeats 2000000 in
theorem prop34h_uniformN (h51 : Lem51Stmt) (h52 : Lem52Stmt) : (∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ H hH
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hζh, hι, hθιϱ, hϱ1, hδ0, hδ2, hC, hE, hζβ, hF0, hk, hιk⟩ := hP'
  obtain ⟨hMP, _, hFt, hA0_le, hA0_pos, hιk_t, _, hB_ctr, hB2⟩ := paramHyp_facts hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA0def
  set B₀ := B0par δ C E ζ ζβ ι ϱ k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := tpar C E ζ ζβ ι ϱ k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hE0_pos : 0 < E₀ := by linarith
  have hE0_lt : E₀ < t := by linarith
  have hF_le_E0 : F ≤ E₀ := by linarith
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  obtain ⟨Bexc, hBexc2, hBexcbase, hexcB⟩ := excise_shift_uniformN θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ H hH
  obtain ⟨B93, hB932, hB93base, h93B⟩ := lem93Shift_uniformN θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ H hH
  obtain ⟨Bbad, hBbad2, hBbadbase, hbadB⟩ := C2Bad.minBadShift_uniformN θ₂ ζ ι ϱ δ C E ζβ k hP H hH η ψ hη hψ
  obtain ⟨Btr, hBtr2, hBtrbase, htrB⟩ := minTransferShift_uniformN θ₂ ζ ι ϱ δ C E ζβ k hP H hH η ψ hη hψ
  let B₂ := max Bexc (max B93 (max Bbad (max Btr (H + 1))))
  have hbase : B₀ ≤ B₂ := hBexcbase.trans (le_max_left _ _)
  refine ⟨B₂, hBexc2.trans (le_max_left _ _), hbase, ?_⟩
  intro B hBB
  have hBexc : Bexc ≤ B := (le_max_left _ _).trans hBB
  have hB93 : B93 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hBB
  have hBbad : Bbad ≤ B := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hBB
  have hBtr : Btr ≤ B := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hBB
  have hBH : H < B := by
    have := ((le_max_right Btr (H + 1)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hBB
    linarith
  obtain ⟨Cexc, hCexc, x_exc, hx_exc3, hexc_app⟩ := hexcB B hBexc
  obtain ⟨C93, hC93, x_93, hx_933, h93_app⟩ := h93B B hB93
  obtain ⟨Csd, hCsd, x_sd, hx_sd3, hsd_app⟩ := sdSum_uniform_allN θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2 hk
  obtain ⟨Cbad, hCbad, x_bad, hx_bad3, hbad_app⟩ := hbadB B hBbad
  obtain ⟨Ctr, hCtr, x_tr, hx_tr3, htr_app⟩ := htrB B hBtr
  obtain ⟨Cctr, hCctr, x_ctr, hx_ctr3, hctr_app⟩ := KcThm26.CM.KSC.minContrShift_allN
    θ₂ ζ ι ϱ hMP E₀ t A₀ k hE0_pos hE0_lt hA0_le hk hιk_t η ψ hη hψ δ hδ0 hδ2
  obtain ⟨xr, hxr3, hrange⟩ := KcCor82Uniform.uniform_shift_ranges H (ζ / 2) B hH (by linarith) hBH
  -- Auxiliary large-L threshold
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      (1 : ℝ) ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) ∧
      ((1 : ℝ)) ≤ L ^ ζ := by
    refine ((((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (Filter.eventually_ge_atTop ((1 : ℝ)))).and
      (ev_rpow' 3 θ₂ ζ hθζ)).and
      (ev_rpow' (26 / δ) ζ 1 hζ1)).and
      ((tendsto_rpow_atTop hθ0).eventually_ge_atTop 2)).and
      (ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1)).and
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ζ)).eventually_ge_atTop ((1 : ℝ)))
      |>.mono fun L h => ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set Mtr : ℝ := Ctr * (Cctr + 1) with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ)) with hK4def
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd with hCtotdef
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc x_93) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀))) with hx0def
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, max x₀ xr, hx0_3.trans (le_max_left _ _), ?_⟩
  intro x hxall N hN hNlog
  have hx : x₀ ≤ x := (le_max_left _ _).trans hxall
  have hxr : xr ≤ x := (le_max_right _ _).trans hxall
  have hxx_exc : x_exc ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, hNL, h3θζ, h26δ, h2θ, h13k, hNζ⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_one] at h26δ h13k
  have h26 : 26 * L ^ ζ ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left h26δ hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
  have h2θζ : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  intro lam M₁ M₂ a b c₂ d₂ α β hDstrong h hh Y hY1 hAY
  have hD : TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β :=
    ⟨⟨(mul_le_mul_of_nonneg_right (hbase.trans hBB) (Real.log_nonneg hL1.le)).trans hDstrong.1.1,
      hDstrong.1.2⟩, hDstrong.2⟩
  have hshift := hrange x hxr N hNlog (lam 1) hDstrong.1.1
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, hβsupp⟩ := id hCo
  have hx1 : 1 ≤ x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxδ1.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hxδ1.trans hM₂lo)
  set V := Vmass x N k lam with hVdef
  set J := Jpar x ι with hJdef
  set R := Rpar x ϱ with hRdef
  set Dy := DyadicR x ι lam Y with hDydef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hκ0 : 0 ≤ kappaJ x N k lam J := by
    unfold kappaJ; exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  -- Dyadic scale bounds
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_bounds hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRanges x δ N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- Piece 1: Excision
  have hP1 : ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖ ≤
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    hexc_app x hxx_exc N hN hNlog lam M₁ M₂ a b c₂ d₂ α β hDstrong h hh Y hY1 hAY
  -- Piece 2: Lemma 9.3
  have hP2 : ‖SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    h93_app x hxx_93 N hN hNlog lam M₁ M₂ a b c₂ d₂ α β hDstrong h hh Y hY1 hAY
  -- Piece 3: Bad-state removal
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
          Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
      intro r hr
      have hbd := hbad_app x hxx_bad N hN hNlog lam hDstrong.1 M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr)
        hMa hb hMc hd (fun m => star (α m)) β hαstar hβ h hh
      have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              ‖pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
                pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
            mul_le_mul_of_nonneg_left hbd hscal
        _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
            field_simp [hDpos.ne']
    have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
      have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
      rw [e, ← Real.rpow_add hLpos]
      congr 1; ring
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
          Finset.sum_le_sum hper
      _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_right hDy_card (by positivity)
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]
  -- Piece 4: Spectral reduction + Transfer + Contraction + SDSum
  have hFam_ctr : Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB_ctr (Real.log_nonneg hL1.le)) hFam.1,
      hFam.2.1, hFam.2.2⟩
  have hNlam : (N.natAbs : ℝ) < Real.exp (lam 1) := hshift.1
  have hNz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) :=
    hshift.2.1.trans_lt (Real.exp_lt_exp.mpr
      (Real.rpow_lt_rpow_of_exponent_lt hL1 (by linarith : ζ / 2 < ζ)))
  -- Rough counts for Im and In
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le (by linarith) hM₁lo hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ M₂ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (rough_card_le_three hxpos hL1.le (by linarith) hM₂lo hMc hd h26)
  have hP4 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
          K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      set D : ℕ := 2 ^ r with hDdef
      have hMR := hDy_MR r hr
      have hD1 : 1 ≤ D := Nat.one_le_two_pow
      have hDhi : D ≤ (4 * Y) ^ (2 * J) := hMR.2.2.2.2.2.2.2.2
      -- Apply pairA_le
      set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) β
      have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
        intro u
        simp only [f, fD]
        split_ifs
        · rw [norm_mul, norm_star]
          calc ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C * L ^ C :=
                mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
            _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
        fun g u hu hf u' hu' hpos =>
          state_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
      have hpair := pairA_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
        (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
        h51 h52 f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
      -- Apply normSq_fD_le
      have hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          Nat.Coprime u.1.1 N.natAbs :=
        fun g u hu hf => coprime_first_of_fD_ne_zero hN hFam hB0_pos hL1 hNlam hNz hu hf
      have hnf := normSq_fD_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
        (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
        (α := fun m => star (α m)) (β := β) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
      set sD : ℝ := kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ)) with hsDdef
      have hsD0 : 0 ≤ sD := by positivity
      have hnorm_le : kappaJ x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
          9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
        have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
              ‖f u‖ ^ 2 ≤
            L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetD x N k lam J D Y M₁ b).card : ℝ) := by
          refine hnf.trans ?_
          rw [hLC4]
          have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
          have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
        calc kappaJ x N k lam J *
                ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
            ≤ kappaJ x N k lam J *
                (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
                  ((CsetD x N k lam J D Y M₁ b).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnf2 hκ0
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
                (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
              rw [hsDdef]; field_simp [hDYpos.ne']; ring
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
              rw [hLcomb]
      have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
        have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hpair' : ‖pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
          (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
              (1 - 1 / (2 * (R : ℝ))) *
            (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
              ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
        refine hpair.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow
          (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          hnorm_le h1θ0
      -- Apply MinContr + MinTransfer
      have hW0 : 0 ≤ Wpar R D Y := by unfold Wpar; positivity
      have hWle : Wpar R D Y ≤ Wpar R D Y + 20 := by linarith
      have hMsup_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
          ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
        intro s hs t₀ ht₀ rv hrv
        have hc : ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * E₀) :=
          hctr_app x hxx_ctr N hN lam hFam_ctr M₁ M₂ Y D hMR h hh (Wpar R D Y) hW0 hWle
            s hs t₀ ht₀ rv hrv
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hCctr.le)
        apply Real.rpow_le_rpow_of_exponent_le hL1.le
        have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
        linarith
      have hTR_bd := htr_app x hxx_tr N hN hNlog lam hDstrong.1 M₁ M₂ Y D hMR h hh
        (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
      have hTR_bd' : ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
        refine hTR_bd.trans_eq ?_
        rw [hMtrdef]; ring
      exact piece4_scale_le (V := V) (κ := kappaJ x N k lam J) (sD := sD) (Mtr := Mtr)
        hL1 (by linarith) hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 (by positivity)
        hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd'
    have hsd_bd := hsd_app x hxx_sd N hN lam hFam Y M₁ b hY1 hAY hM₁1 hb
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Finset.sum_le_sum hper
      _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ∑ r ∈ Dy, (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
          mul_le_mul_of_nonneg_left hsd_bd (by positivity)
      _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
  -- Final 4-way triangle inequality
  have hdecomp :
      ((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
        (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
          SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
        (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) := by
    have hsplit :
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) =
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have htri1 := norm_add_le
    (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β)
    (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have htri2 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
        pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
  have htri3 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
      (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have hsum_eq :
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) =
      Ctot * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    rw [hCtotdef]; ring
  linarith

end C2Red
end KcShiftTII

end
end SourcePart001

