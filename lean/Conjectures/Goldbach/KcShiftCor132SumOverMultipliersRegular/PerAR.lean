import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrD
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Mert
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift Type I part: proof of `KcShiftReg.typeIR_of_b5`

Proves `KcShiftReg.typeIR_of_b5 : KcShiftReg.B5RStmt → KcShiftReg.TypeIRStmt` for nonzero even
shifts `N` satisfying `(N.natAbs : ℝ) ≤ x^θ` (`0 < θ < 1/2`), cutoffs `U = x^(deltaR θ)`,
`V = x^(VexpR θ)`, and exclusion-modulus multipliers `Aset71R`. Uses `GrhProgressionError`
(discharged by `LFunction_eq_zero_re`) in place of Bombieri--Vinogradov.
-/

namespace KcShiftReg

open Finset Filter
open scoped BigOperators Classical
open KcShiftP71 KcShiftP71.TypeI

noncomputable section

/-! ## Structure helpers for `markSet71R`, `Aset71R`, `Vmass71R`, `F71R` -/

private lemma markSet71R_eq_filter (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) :
    markSet71R N k lam i = (markSet71 k lam i).filter (fun ℓ => ¬ (ℓ ∣ N.natAbs)) := by
  ext ℓ; unfold markSet71R markSet71; simp only [Finset.mem_filter]; tauto

private lemma markSet71R_disjoint {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (markSet71R N k lam i) (markSet71R N k lam j) := by
  rw [markSet71R_eq_filter, markSet71R_eq_filter]
  exact (KcShiftP71.TypeI.markSet_disjoint h hij).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma primeFactors_biUnion71R {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InA71R N k lam a) :
    a.primeFactors = Finset.univ.biUnion
      (fun i : Fin k => a.primeFactors.filter (fun p => p ∈ markSet71R N k lam i)) := by
  have hsub : Finset.univ.biUnion
      (fun i : Fin k => a.primeFactors.filter (fun p => p ∈ markSet71R N k lam i)) ⊆
      a.primeFactors := by
    intro p hp; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hi).1
  have hpw : (Set.univ : Set (Fin k)).PairwiseDisjoint
      (fun i : Fin k => a.primeFactors.filter (fun p => p ∈ markSet71R N k lam i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    exact Finset.disjoint_left.mp (markSet71R_disjoint (N := N) h hij)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard : (Finset.univ.biUnion
      (fun i : Fin k => a.primeFactors.filter (fun p => p ∈ markSet71R N k lam i))).card =
      a.primeFactors.card := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hpw (Set.mem_univ i) (Set.mem_univ j) hij)]
    simp only [ha.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      ha.2.1]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

private lemma coprime_of_inA71R {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InA71R N k lam a) (ha1 : 1 ≤ a) : Nat.Coprime a N.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpN
  have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
  rw [primeFactors_biUnion71R h ha] at hmem
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
  have hm := (Finset.mem_filter.mp hi).2
  unfold markSet71R at hm
  exact (Finset.mem_filter.mp hm).2.2.2.2 hpN

private lemma inA71_of_inA71R {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InA71R N k lam a) (ha1 : 1 ≤ a) : InA71 k lam a := by
  have hcop := coprime_of_inA71R h ha ha1
  refine ⟨ha.1, ha.2.1, fun i => ?_⟩
  have hfeq : a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k lam i) =
      a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i) := by
    ext ℓ; simp only [Finset.mem_filter, markSet71R_eq_filter]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun hd => ?_⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    have h1d : ℓ ∣ Nat.gcd a N.natAbs := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) hd
    rw [hcop.gcd_eq_one] at h1d
    exact (Nat.prime_of_mem_primeFactors h1).not_dvd_one h1d
  rw [hfeq]; exact ha.2.2 i

private lemma sum_inv_le_V71R {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) (S : Finset ℕ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ InA71R N k lam a) :
    ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ Vmass71R N k lam := by
  have hS71 : ∀ a ∈ S, InA71 k lam a := fun a ha => inA71_of_inA71R h (hS a ha).2 (hS a ha).1
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (pr71 k lam a i : ℝ) := by
    intro a ha; conv_lhs => rw [eq_prod_pr h (hS71 a ha)]
    push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]
  unfold Vmass71R; rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => pr71 k lam a i) (S : Set ℕ) :=
    fun a ha b hb hab => prVec_injOn h (hS71 a ha) (hS71 b hb) hab
  rw [← Finset.sum_image (f := fun y : Fin k → ℕ => ∏ i : Fin k, (1 : ℝ) / (y i : ℝ)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy
  rw [Fintype.mem_piFinset]; intro i
  rw [markSet71R_eq_filter, Finset.mem_filter]
  refine ⟨pr_mem_markSet (hS71 a haS) i, fun hd => ?_⟩
  have hpm := pr_mem_primeFactors (hS71 a haS) i
  have hcop := coprime_of_inA71R h (hS a haS).2 (hS a haS).1
  have h1d : pr71 k lam a i ∣ Nat.gcd a N.natAbs := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpm) hd
  rw [hcop.gcd_eq_one] at h1d
  exact (Nat.prime_of_mem_primeFactors hpm).not_dvd_one h1d

private lemma Vmass71R_nonneg (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : 0 ≤ Vmass71R N k lam :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma F71R_support {x : ℝ} (hx : 0 < x) {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {W : ℝ → ℝ}
    {u v : ℕ → ℝ} (hWJ : WJ71R x N k lam W u v) :
    ∀ n, F71R x N k lam W u v n ≠ 0 → 1 ≤ n ∧ n ≤ Nat.floor x := by
  intro n hn; unfold F71R at hn
  obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hc : Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a := by
    by_contra h; exact hq (ite_eq_right h)
  obtain ⟨hu, -, hv⟩ := hWJ.2.2 a ha
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  exact ⟨by exact_mod_cast (show (0 : ℝ) < n by linarith [hc.2.2.1]), Nat.le_floor (by linarith [hc.2.2.2])⟩

private lemma sum_F71R_mul {x : ℝ} (hx : 0 < x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ)
    (u v : ℕ → ℝ) (hWJ : WJ71R x N k lam W u v) (Φ : ℕ → ℝ) :
    ∑ n ∈ Icc 1 (Nat.floor x), F71R x N k lam W u v n * Φ n =
      (1 / Vmass71R N k lam) * ∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N,
        Gw N W u v a q * Φ (Int.toNat ((a : ℤ) * (q : ℤ) + N)) := by
  unfold F71R; simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a ha
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
  obtain ⟨hu, -, hv⟩ := hWJ.2.2 a ha
  have hpos : 0 < 4 * x ^ (3 / 4 : ℝ) := by positivity
  unfold Gw
  by_cases hG : (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
  · rw [ite_eq_left hG]
    set m : ℕ := Int.toNat ((a : ℤ) * (q : ℤ) + N) with hm
    have hzpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by linarith [hG.2.1]
    have hzint : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hzpos
      exact_mod_cast this
    have hmZ : (m : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hzint.le
    have hmR : (m : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : ((m : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hmZ]
      push_cast at this; exact this
    have hmem : m ∈ Icc 1 (Nat.floor x) := Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (show (0 : ℝ) < m by rw [hmR]; exact hzpos), Nat.le_floor (by rw [hmR]; linarith [hG.2.2])⟩
    have hiff : ∀ n : ℕ, (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧
        (n : ℝ) ≤ v a) ↔ n = m := fun n =>
      ⟨fun h => by exact_mod_cast (show (n : ℤ) = (m : ℤ) by rw [hmZ]; linarith [h.2.1]),
       fun hn => hn ▸ ⟨hG.1, by rw [hmZ]; ring, by rw [hmR]; exact hG.2.1, by rw [hmR]; exact hG.2.2⟩⟩
    have e : ∀ n ∈ Icc 1 (Nat.floor x),
        (1 / Vmass71R N k lam) * (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧
          u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) then W (q : ℝ) else 0) * Φ n =
        if m = n then (1 / Vmass71R N k lam) * (W (q : ℝ) * Φ m) else 0 := by
      intro n _; by_cases hn : n = m
      · subst hn; rw [ite_eq_left ((hiff _).mpr rfl), ite_eq_left rfl]; ring
      · rw [ite_eq_right (fun h => hn ((hiff n).mp h)), ite_eq_right (fun h => hn h.symm)]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq, ite_eq_left hmem]
  · rw [ite_eq_right hG, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [ite_eq_right]; · ring
    rintro ⟨hq, h, h1, h2⟩; apply hG
    have hnR : (n : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : ((n : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [h]; ring
      push_cast at this; exact this
    exact ⟨hq, by rw [← hnR]; exact h1, by rw [← hnR]; exact h2⟩

private lemma Gw_ne_zero_props {N : ℤ} {W : ℝ → ℝ} {u v : ℕ → ℝ} {a q : ℕ}
    (hu0 : 0 < u a) (hG : Gw N W u v a q ≠ 0) :
    q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a ∧
      ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧
      ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ 1 ≤ nq N a q := by
  have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
    unfold Gw at hG; by_contra h; exact hG (ite_eq_right h)
  have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
    have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; linarith [hc.2.1]
    exact_mod_cast this
  have hnqZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
  have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
    have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hnqZ]
    push_cast at this; exact this
  exact ⟨hc.1, hc.2.1, hc.2.2, hnqZ, hnqR, by unfold nq; omega⟩

/-! ## GRH prime AP bound and Abel summation for Step 3 -/

private lemma grh_nonprime_sum (X : ℕ) (hX : 2 ≤ X) :
    ∑ v ∈ (Finset.Icc 1 X).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v ≤
      4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h1 := Chebyshev.psi_sub_theta_le hX1
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h1
  have hs : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hX1)
  refine le_trans (le_of_eq ?_) (le_trans h1 (by linarith))
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  exact and_congr_left' (by omega)

private lemma grh_psi_sub_theta (M r x : ℕ) (hx : 2 ≤ x) :
    0 ≤ (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ∧
    (∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % M = r % M),
          ArithmeticFunction.vonMangoldt k) -
        ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) ≤
      4 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.range (x + 1)).filter (fun k => k % M = r % M)) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)
  have hprime : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt k =
      ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
        Real.log (q : ℝ) :=
    Finset.sum_congr (by ext k; simp only [Finset.mem_filter]; tauto)
      fun q hq => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2.1
  have hnn : 0 ≤ ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hle : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter
      (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k ≤
      ∑ v ∈ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime), ArithmeticFunction.vonMangoldt v := by
    have hsub : ((Finset.range (x + 1)).filter (fun k => k % M = r % M)).filter (fun k => ¬ k.Prime) ⊆
        insert 0 ((Finset.Icc 1 x).filter (fun v => ¬ v.Prime)) := by
      intro k hk
      obtain ⟨hk1, hk3⟩ := Finset.mem_filter.mp hk
      have hkx := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Finset.mem_insert.mpr (Or.inl h0)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0, by omega⟩, hk3⟩))
    have h0 : (0 : ℕ) ∉ (Finset.Icc 1 x).filter (fun v => ¬ v.Prime) := by
      intro h; have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (le_of_eq ?_)
    rw [Finset.sum_insert h0, ArithmeticFunction.map_zero, zero_add]
  have hB := grh_nonprime_sum x hx
  constructor <;> linarith

private lemma theta_initial_grh :
    ∃ C : ℝ, 0 < C ∧ ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M →
      y ≤ X + 1 → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          (y : ℝ) / (Nat.totient M : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hψ⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨9 * C₀ + 16, by positivity, ?_⟩
  intro M r y X hM hr hy hMX hX
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hs1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) := by
    have h2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hXr
    linarith [Real.log_two_gt_d9]
  have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM
  have hφ0 : (0 : ℝ) < (Nat.totient M : ℝ) := by linarith
  have harith : ∀ a lx lg : ℝ, a ≤ Real.sqrt (X : ℝ) → 0 ≤ lx → lx ≤ Real.log (X : ℝ) →
      0 ≤ lg → lg ≤ 3 * Real.log (X : ℝ) →
      C₀ * a * lg ^ 2 + 4 * a * lx + 2 ≤
        (9 * C₀ + 16) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro a lx lg ha hlx0 hlx hlg0 hlg
    set s := Real.sqrt (X : ℝ); set l := Real.log (X : ℝ)
    have h1 : a * lg ^ 2 ≤ s * (3 * l) ^ 2 :=
      mul_le_mul ha (pow_le_pow_left₀ hlg0 hlg 2) (pow_nonneg hlg0 2) (by linarith)
    have h2 : a * lx ≤ s * l := mul_le_mul ha hlx hlx0 (by linarith)
    have h3 : 0 ≤ s * l * (2 * l - 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h4 : 0 ≤ (s - 1) * l ^ 2 := mul_nonneg (by linarith) (sq_nonneg l)
    have h5 : 0 ≤ (l - 1 / 2) * (l + 1 / 2) := mul_nonneg (by linarith) (by linarith)
    have h6 : C₀ * (a * lg ^ 2) ≤ C₀ * (s * (3 * l) ^ 2) := mul_le_mul_of_nonneg_left h1 hC₀.le
    linarith
  have hsmall : (2 : ℝ) ≤ (9 * C₀ + 16) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
    have h := harith 0 0 0 (by linarith) le_rfl (by linarith) le_rfl (by linarith); linarith
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_div,
      sub_zero, abs_zero]; linarith
  · obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
    have hxX : x ≤ X := by omega
    rw [show ((x + 1 : ℕ) : ℝ) / (Nat.totient M : ℝ) =
        (x : ℝ) / (Nat.totient M : ℝ) + 1 / (Nat.totient M : ℝ) by push_cast; ring]
    have hinv0 : 0 ≤ 1 / (Nat.totient M : ℝ) := by positivity
    have hinv1 : 1 / (Nat.totient M : ℝ) ≤ 1 := (div_le_one hφ0).mpr hφ
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · have hzero : ∑ q ∈ (Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % M = r % M),
          Real.log (q : ℝ) = 0 := Finset.sum_eq_zero fun q hq => by
        exfalso; obtain ⟨hq1, hq2, -⟩ := Finset.mem_filter.mp hq
        have := hq2.two_le; have := Finset.mem_range.mp hq1; omega
      have hx0 : 0 ≤ (x : ℝ) / (Nat.totient M : ℝ) := by positivity
      have hx1 : (x : ℝ) / (Nat.totient M : ℝ) ≤ 1 := by
        rw [div_le_one hφ0]; have : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
        linarith
      rw [hzero, abs_le]; constructor <;> linarith
    · have hxr : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
      have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hMX' : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast hMX
      have hxX' : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
      have hprod2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) ^ 3 := by
        have h1 : 2 * (M : ℝ) ≤ (X : ℝ) * (X : ℝ) := mul_le_mul hXr hMX' (by linarith) (by linarith)
        have h2 : 2 * (M : ℝ) * (x : ℝ) ≤ (X : ℝ) * (X : ℝ) * (X : ℝ) :=
          mul_le_mul h1 hxX' (by linarith) (by positivity)
        linarith [show (X : ℝ) * (X : ℝ) * (X : ℝ) = (X : ℝ) ^ 3 by ring]
      have hlg : Real.log (2 * (M : ℝ) * (x : ℝ)) ≤ 3 * Real.log (X : ℝ) := by
        have h := Real.log_le_log (by positivity) hprod2
        rwa [Real.log_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
      have h1 := hψ M r x hM hr hx2
      obtain ⟨h0, h4⟩ := grh_psi_sub_theta M r x hx2
      have hA := harith (Real.sqrt (x : ℝ)) (Real.log (x : ℝ)) (Real.log (2 * (M : ℝ) * (x : ℝ)))
        (Real.sqrt_le_sqrt hxX') (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) hxX') (Real.log_nonneg (by nlinarith)) hlg
      obtain ⟨h1l, h1u⟩ := abs_le.mp h1
      rw [abs_le]; constructor <;> linarith

private lemma sum_Ioc_eq_sub_range (f : ℕ → ℝ) {lo t : ℕ} (h : lo ≤ t) :
    ∑ n ∈ Ioc lo t, f n = ∑ n ∈ range (t + 1), f n - ∑ n ∈ range (lo + 1), f n := by
  have hIoc : Ioc lo t = Ico (lo + 1) (t + 1) := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIoc]; linarith [Finset.sum_range_add_sum_Ico f (show lo + 1 ≤ t + 1 by omega)]

private lemma step3_progression_grh (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hθ : ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M → y ≤ X + 1 → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          (y : ℝ) / (Nat.totient M : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (Yn : ℕ) (hYn2 : 2 ≤ Yn) (m : ℕ) (hm : 1 ≤ m) (hmY : m ≤ Yn)
    (c : ℕ) (hc : c < m) (hcop : Nat.Coprime c m)
    (lo hi : ℕ) (hlo1 : 1 ≤ lo) (hlh : lo ≤ hi) (hhiY : hi ≤ Yn)
    (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n) (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1)) :
    |∑ q ∈ Finset.Ioc lo hi, (if q.Prime ∧ q % m = c then w q else 0) -
       (1 / (m.totient : ℝ)) * ∑ q ∈ Finset.Ioc lo hi, (if q.Prime then w q else 0)| ≤
     24 * C_grh * B * Real.sqrt (Yn : ℝ) * (Real.log (Yn : ℝ)) ^ 2 := by
  set φ : ℝ := (m.totient : ℝ) with hφ
  have hφ1 : (1 : ℝ) ≤ φ := by rw [hφ]; exact_mod_cast Nat.totient_pos.mpr hm
  have hφpos : 0 < φ := by linarith
  have hinvφ : 1 / φ ≤ 1 := (div_le_one hφpos).mpr hφ1
  set E : ℝ := C_grh * Real.sqrt (Yn : ℝ) * (Real.log (Yn : ℝ)) ^ 2 with hEdef
  set D : ℝ := 4 * E with hDdef
  have hD0 : 0 ≤ D := by positivity
  let cθ : ℕ → ℝ := fun n =>
    (if n.Prime ∧ n % m = c then Real.log (n : ℝ) else 0) -
      (1 / φ) * (if n.Prime then Real.log (n : ℝ) else 0)
  let g : ℕ → ℝ := fun n => w n / Real.log (n : ℝ)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : ∀ n : ℕ, lo < n → (1 : ℝ) / 2 < Real.log (n : ℝ) := fun n hn =>
    lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega)))
  have hsum_eq : ∑ q ∈ Finset.Ioc lo hi, (if q.Prime ∧ q % m = c then w q else 0) -
      (1 / φ) * ∑ q ∈ Finset.Ioc lo hi, (if q.Prime then w q else 0) =
      ∑ n ∈ Ioc lo hi, cθ n * g n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlogpos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) (hlog_ge n (Finset.mem_Ioc.mp hn).1)
    simp only [cθ, g]
    have hlogne : Real.log (n : ℝ) ≠ 0 := hlogpos.ne'
    by_cases h1 : n.Prime
    · by_cases h2 : n % m = c
      · simp only [h1, h2, and_self, ite_true]
        rw [show (Real.log (n : ℝ) - 1 / φ * Real.log (n : ℝ)) * (w n / Real.log (n : ℝ)) =
          (1 - 1 / φ) * w n * (Real.log (n : ℝ) / Real.log (n : ℝ)) by ring, div_self hlogne]; ring
      · simp only [h1, h2, and_false, ite_true, ite_false]
        rw [show (0 - 1 / φ * Real.log (n : ℝ)) * (w n / Real.log (n : ℝ)) =
          -(1 / φ * w n) * (Real.log (n : ℝ) / Real.log (n : ℝ)) by ring, div_self hlogne]; ring
    · simp only [h1, false_and, ite_false]; ring
  rw [hsum_eq]
  have hcm : c % m = c := Nat.mod_eq_of_lt hc
  have hD : ∀ t, lo ≤ t → t ≤ hi → |∑ n ∈ Ioc lo t, cθ n| ≤ D := by
    intro t hlt hth
    have ha1 := hθ m c (t + 1) Yn hm hcop (by omega) hmY hYn2
    have ha2 := hθ m c (lo + 1) Yn hm hcop (by omega) hmY hYn2
    have hb1 := hθ 1 0 (t + 1) Yn one_pos (by norm_num) (by omega) (by omega) hYn2
    have hb2 := hθ 1 0 (lo + 1) Yn one_pos (by norm_num) (by omega) (by omega) hYn2
    have heq_m : ∀ y, ∑ q ∈ (range y).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) =
        ∑ q ∈ range y, if q.Prime ∧ q % m = c then Real.log (q : ℝ) else 0 := fun y => by
      rw [Finset.sum_filter, hcm]
    have heq_1 : ∀ y, ∑ q ∈ (range y).filter (fun q => q.Prime ∧ q % 1 = 0 % 1), Real.log (q : ℝ) =
        ∑ q ∈ range y, if q.Prime then Real.log (q : ℝ) else 0 := fun y => by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun q _ => by simp [Nat.mod_one]
    rw [heq_m] at ha1 ha2; rw [heq_1] at hb1 hb2
    simp only [Nat.totient_one, Nat.cast_one, div_one] at hb1 hb2
    set a1 := (∑ q ∈ range (t + 1), if q.Prime ∧ q % m = c then Real.log (q : ℝ) else 0) - ((t + 1 : ℕ) : ℝ) / φ
    set a2 := (∑ q ∈ range (lo + 1), if q.Prime ∧ q % m = c then Real.log (q : ℝ) else 0) - ((lo + 1 : ℕ) : ℝ) / φ
    set b1 := (∑ q ∈ range (t + 1), if q.Prime then Real.log (q : ℝ) else 0) - ((t + 1 : ℕ) : ℝ)
    set b2 := (∑ q ∈ range (lo + 1), if q.Prime then Real.log (q : ℝ) else 0) - ((lo + 1 : ℕ) : ℝ)
    have hsplit : ∑ n ∈ Ioc lo t, cθ n = (a1 - a2) - (1 / φ) * (b1 - b2) := by
      simp only [cθ, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ioc_eq_sub_range _ hlt, a1, a2, b1, b2]; ring
    rw [hsplit]
    have hb : |(1 / φ) * (b1 - b2)| ≤ 2 * E := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / φ)]
      calc (1 / φ) * |b1 - b2| ≤ 1 * (|b1| + |b2|) := mul_le_mul hinvφ (abs_sub _ _) (abs_nonneg _) zero_le_one
        _ ≤ 2 * E := by linarith [show |b1| ≤ E from hb1, show |b2| ≤ E from hb2]
    have htri : |(a1 - a2) - (1 / φ) * (b1 - b2)| ≤ |a1| + |a2| + |(1 / φ) * (b1 - b2)| := by
      linarith [abs_sub (a1 - a2) ((1 / φ) * (b1 - b2)), abs_sub a1 a2]
    rw [hDdef]; linarith [show |a1| ≤ E from ha1, show |a2| ≤ E from ha2]
  obtain ⟨k, rfl⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  rw [abel_Ioc cθ g lo k]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, zero_mul, Finset.Ico_self, sub_zero, abs_zero]
    positivity
  · have htop_log : (1 : ℝ) / 2 < Real.log ((lo + k : ℕ) : ℝ) := hlog_ge (lo + k) (by omega)
    have hgtop0 : 0 ≤ g (lo + k) := div_nonneg (hw0 (lo + k) (by omega) le_rfl) (by linarith)
    have hgtopB : g (lo + k) ≤ 2 * B := by
      simp only [g]; rw [div_le_iff₀ (by linarith)]; nlinarith [hwB (lo + k) (by omega) le_rfl]
    have h1 : |(∑ n ∈ Ioc lo (lo + k), cθ n) * g (lo + k)| ≤ D * (2 * B) := by
      rw [abs_mul, abs_of_nonneg hgtop0]
      exact mul_le_mul (hD (lo + k) (by omega) le_rfl) hgtopB hgtop0 hD0
    have h2 : |∑ t ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo t, cθ n) * (g (t + 1) - g t)| ≤ D * (4 * B) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Finset.Ioc_self, Finset.sum_empty, zero_mul, zero_add]
      have hstep : ∀ t ∈ Ico (lo + 1) (lo + k),
          |(∑ n ∈ Ioc lo t, cθ n) * (g (t + 1) - g t)| ≤
            D * (2 * (w (t + 1) - w t) + B * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ))) := by
        intro t ht; obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
        have hlt := hlog_ge t (by omega); have hlt1 := hlog_ge (t + 1) (by omega)
        have hlog_mono : Real.log (t : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast Nat.le_succ t)
        have hwt0 := hw0 t (by omega) (by omega); have hwtB := hwB t (by omega) (by omega)
        have hwmo := hmono t (by omega) (by omega)
        have hinv_diff : 0 ≤ 1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hlog_mono)
        have hdecomp : g (t + 1) - g t = (w (t + 1) - w t) / Real.log ((t + 1 : ℕ) : ℝ) -
            w t * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) := by simp only [g]; ring
        have hdg : |g (t + 1) - g t| ≤ 2 * (w (t + 1) - w t) +
            B * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) := by
          rw [hdecomp]
          have ha : |(w (t + 1) - w t) / Real.log ((t + 1 : ℕ) : ℝ)| ≤ 2 * (w (t + 1) - w t) := by
            rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hwmo) (by linarith)), div_le_iff₀ (by linarith)]
            nlinarith
          have hb : |w t * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ))| ≤
              B * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) := by
            rw [abs_of_nonneg (mul_nonneg hwt0 hinv_diff)]
            exact mul_le_mul_of_nonneg_right hwtB hinv_diff
          exact (abs_sub _ _).trans (add_le_add ha hb)
        rw [abs_mul]; exact mul_le_mul (hD t (by omega) (by omega)) hdg (abs_nonneg _) hD0
      calc _ ≤ ∑ t ∈ Ico (lo + 1) (lo + k), |(∑ n ∈ Ioc lo t, cθ n) * (g (t + 1) - g t)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Ico (lo + 1) (lo + k), D * (2 * (w (t + 1) - w t) + B * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ))) :=
            Finset.sum_le_sum hstep
        _ = D * (2 * ∑ t ∈ Ico (lo + 1) (lo + k), (w (t + 1) - w t) +
              B * ∑ t ∈ Ico (lo + 1) (lo + k), (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ D * (4 * B) := by
            apply mul_le_mul_of_nonneg_left _ hD0
            have ht1 := Finset.sum_Ico_sub w (show lo + 1 ≤ lo + k by omega)
            have ht2 : ∑ t ∈ Ico (lo + 1) (lo + k), (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) =
                1 / Real.log ((lo + 1 : ℕ) : ℝ) - 1 / Real.log ((lo + k : ℕ) : ℝ) := by
              have hneg := Finset.sum_Ico_sub (fun t : ℕ => -(1 / Real.log (t : ℝ))) (show lo + 1 ≤ lo + k by omega)
              have heq : ∑ t ∈ Ico (lo + 1) (lo + k), (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) =
                  ∑ t ∈ Ico (lo + 1) (lo + k), (-(1 / Real.log ((t + 1 : ℕ) : ℝ)) - -(1 / Real.log (t : ℝ))) :=
                Finset.sum_congr rfl fun t _ => by ring
              rw [heq, hneg]; ring
            rw [ht1, ht2]
            have hinv1 : 1 / Real.log ((lo + 1 : ℕ) : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by linarith [hlog_ge (lo + 1) (by omega)])]; linarith [hlog_ge (lo + 1) (by omega)]
            have hinv2 : 0 ≤ 1 / Real.log ((lo + k : ℕ) : ℝ) := by positivity
            nlinarith [hw0 (lo + 1) (by omega) (by omega), hwB (lo + k) (by omega) le_rfl]
    calc _ ≤ |(∑ n ∈ Ioc lo (lo + k), cθ n) * g (lo + k)| +
            |∑ t ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo t, cθ n) * (g (t + 1) - g t)| := abs_sub _ _
      _ ≤ D * (2 * B) + D * (4 * B) := add_le_add h1 h2
      _ = 24 * C_grh * B * Real.sqrt (Yn : ℝ) * (Real.log (Yn : ℝ)) ^ 2 := by rw [hDdef, hEdef]; ring

private lemma step3_term_grh (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hθ : ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M → y ≤ X + 1 → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          (y : ℝ) / (Nat.totient M : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (x Y : ℝ) (hY : 2 ≤ Y) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hu : (N : ℝ) < u a) (hu0 : 0 < u a) (hlo2 : (1 : ℝ) < (u a - N) / a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y)
    (ω : ℕ → ℝ) (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hω0 : ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → 0 ≤ ω n)
    (hωΩ : ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → ω n ≤ Ω)
    (hωm : ∀ n n' : ℕ, u a ≤ (n : ℝ) → n ≤ n' → (n' : ℝ) ≤ v a → ω n ≤ ω n')
    (m : ℕ) (hm : 1 ≤ m) (hmY : m ≤ Nat.floor Y) (ham : Nat.Coprime a m) (hNm : Int.gcd N m = 1) :
    |∑ q ∈ rng x N, Gw N W u v a q *
        (if m ∣ Int.toNat ((a : ℤ) * (q : ℤ) + N) then ω (Int.toNat ((a : ℤ) * (q : ℤ) + N)) else 0) -
      (1 / (m.totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q * ω (Int.toNat ((a : ℤ) * (q : ℤ) + N))| ≤
      24 * C_grh * Ω * Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2 := by
  set lo := Nat.ceil ((u a - N) / a) - 1; set hi := Nat.floor ((v a - N) / a)
  set nq_f : ℕ → ℕ := fun q => Int.toNat ((a : ℤ) * (q : ℤ) + N)
  have hlo1 : 1 ≤ lo := by
    have h1 : (1 : ℕ) < Nat.ceil ((u a - N) / a) := Nat.lt_ceil.mpr (by simpa using hlo2)
    omega
  have hYn2 : 2 ≤ Nat.floor Y := Nat.le_floor (by exact_mod_cast hY)
  have hwin := fun q hq => (window_iff a ha N (u a) (v a) hu q).mpr hq
  have hnqZ : ∀ q ∈ Ioc lo hi, ((nq_f q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := fun q hq => by
    have h1 := (hwin q hq).1
    have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact Int.toNat_of_nonneg hposZ
  have hnqR : ∀ q ∈ Ioc lo hi, ((nq_f q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := fun q hq => by
    have : (((nq_f q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hnqZ q hq]
    push_cast at this; exact this
  obtain ⟨c, hc, hcm, hres⟩ := residue_of_dvd a m N hm ham hNm
  rw [sum_rng_eq_Ioc x N a ha W u v hu hvx, sum_rng_eq_Ioc x N a ha W u v hu hvx]
  have e1 : ∑ q ∈ Ioc lo hi, (if q.Prime then W (q : ℝ) * (if m ∣ nq_f q then ω (nq_f q) else 0) else 0) =
      ∑ q ∈ Ioc lo hi, (if q.Prime ∧ q % m = c then W (q : ℝ) * ω (nq_f q) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hd : (m ∣ nq_f q ↔ q % m = c) := by
      change m ∣ nq_f q ↔ q.mod m = c
      rw [← hres q, ← hnqZ q hq]; exact Int.natCast_dvd_natCast.symm
    by_cases hp : q.Prime
    · by_cases hmq : m ∣ nq_f q
      · rw [ite_eq_left hp, ite_eq_left hmq, ite_eq_left ⟨hp, hd.mp hmq⟩]
      · rw [ite_eq_left hp, ite_eq_right hmq, ite_eq_right (fun h => hmq (hd.mpr h.2)), mul_zero]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]
  rw [e1]
  rcases le_or_gt lo hi with hlh | hlh
  · have hhiY : hi ≤ Nat.floor Y := by
      rcases le_or_gt 0 ((v a - N) / a) with h | h
      · exact Nat.floor_le_floor hvY
      · rw [show hi = 0 from Nat.floor_eq_zero.mpr (by linarith)]; omega
    exact step3_progression_grh C_grh hC_grh hθ (Nat.floor Y) hYn2 m hm hmY c hc hcm lo hi hlo1
      hlh hhiY (fun q => W (q : ℝ) * ω (nq_f q)) Ω hΩ
      (fun q h1 h2 => mul_nonneg (hW0 _) (by
        have hw := hwin q (Finset.mem_Ioc.mpr ⟨h1, h2⟩); rw [← hnqR q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)] at hw
        exact hω0 _ hw.1 hw.2))
      (fun q h1 h2 => by
        have hw := hwin q (Finset.mem_Ioc.mpr ⟨h1, h2⟩); rw [← hnqR q (Finset.mem_Ioc.mpr ⟨h1, h2⟩)] at hw
        calc W (q : ℝ) * ω (nq_f q) ≤ 1 * Ω := mul_le_mul (hW1 _) (hωΩ _ hw.1 hw.2) (hω0 _ hw.1 hw.2) zero_le_one
          _ = Ω := one_mul Ω)
      (fun q h1 h2 => by
        have hq1 : q ∈ Ioc lo hi := Finset.mem_Ioc.mpr ⟨h1, h2.le⟩
        have hq2 : q + 1 ∈ Ioc lo hi := Finset.mem_Ioc.mpr ⟨by omega, h2⟩
        have hw1 := hwin q hq1; rw [← hnqR q hq1] at hw1
        have hw2 := hwin (q + 1) hq2; rw [← hnqR (q + 1) hq2] at hw2
        have hle : nq_f q ≤ nq_f (q + 1) := by
          have : ((nq_f q : ℕ) : ℝ) ≤ ((nq_f (q + 1) : ℕ) : ℝ) := by
            rw [hnqR q hq1, hnqR (q + 1) hq2]; push_cast; linarith [show (0 : ℝ) ≤ a by positivity]
          exact_mod_cast this
        exact mul_le_mul (hWm (q : ℝ) ((q + 1 : ℕ) : ℝ) (by push_cast; linarith))
          (hωm _ _ hw1.1 hle hw2.2) (hω0 _ hw1.1 hw1.2) (hW0 _))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    positivity

/-! ## Two-cutoff index set `I12_UV`, coprime filter `I12R`, and Brun/GRH bounds -/

private def I12_UV (U V : ℝ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (Icc 1 (Nat.floor U)).disjSum (Icc 1 (Nat.floor U) ×ˢ Icc 1 (Nat.floor V))

private def I12R (U V : ℝ) (N : ℤ) : Finset (ℕ ⊕ (ℕ × ℕ)) :=
  (I12_UV U V).filter (fun i => Nat.Coprime (hS i) N.natAbs)

private def Bp2R (z U V : ℝ) (N : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ I12R U V N, κS z i * ωS i n / ((hS i).totient : ℝ)

private lemma hS_ne_zero_UV (U V : ℝ) : ∀ i ∈ I12_UV U V, hS i ≠ 0 := by
  intro i hi; unfold I12_UV at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi; simp only [hS, Sum.elim_inl]; omega
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]; exact Nat.mul_ne_zero (by omega) (by omega)

private lemma κS_rough_UV (z U V : ℝ) : ∀ i ∈ I12_UV U V, κS z i ≠ 0 → Rz z (hS i) = 1 := by
  intro i _ hκ
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, hS, Sum.elim_inl, nuz] at hκ ⊢
    rcases Rz_eq_zero_or_one z d with h0 | h1
    · simp [h0] at hκ
    · exact h1
  · simp only [κS, hS, Sum.elim_inr] at hκ ⊢
    rcases Rz_eq_zero_or_one z (d * ℓ) with h0 | h1
    · simp [h0] at hκ
    · exact h1

private lemma Phi_eq_UV (z U V : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Phi z U V n = ∑ i ∈ I12_UV U V, κS z i * (if hS i ∣ n then ωS i n * Rz z (n / hS i) else 0) := by
  unfold Phi I12_UV
  rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    by_cases hdn : d ∣ n
    · have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
        rw [Nat.cast_div hdn (by exact_mod_cast hd0), Real.log_div (by exact_mod_cast hn) (by exact_mod_cast hd0)]
      simp only [hS, κS, ωS, Sum.elim_inl, hdn, ite_true]; rw [hlog]; ring
    · simp [hS, κS, hdn]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hdn : d * ℓ ∣ n
    · simp [hS, κS, ωS, hdn]
    · simp [hS, κS, hdn]

private lemma Phi_eq_R (z U V : ℝ) {a q : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hcop : Nat.Coprime a N.natAbs) (hq : q.Prime) (hqN : N.natAbs < q)
    {v : ℕ} (hv : (v : ℤ) = (a : ℤ) * (q : ℤ) + N) (hv0 : v ≠ 0) :
    Phi z U V v = ∑ i ∈ I12R U V N, κS z i * (if hS i ∣ v then ωS i v * Rz z (v / hS i) else 0) := by
  rw [Phi_eq_UV z U V v hv0, I12R]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => ?_
  have hnc : ¬ Nat.Coprime (hS i) N.natAbs := fun hc => hni (Finset.mem_filter.mpr ⟨hi, hc⟩)
  have hndvd : ¬ hS i ∣ v := by
    intro hdv; rw [Nat.coprime_iff_gcd_eq_one] at hnc
    set p := (Nat.gcd (hS i) N.natAbs).minFac
    have hp : p.Prime := Nat.minFac_prime hnc
    have hpv : (p : ℤ) ∣ (a : ℤ) * (q : ℤ) + N := by
      rw [← hv]; exact Int.natCast_dvd_natCast.mpr (((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)).trans hdv)
    have hpN : p ∣ a * N.natAbs := ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)).trans (Nat.dvd_mul_left _ _)
    exact not_dvd_of_dvd_aN hN hcop hq hqN hp hpv hpN
  rw [ite_eq_right hndvd, mul_zero]

private lemma Bp2_eq_UV (z U V : ℝ) (n : ℕ) :
    ∑ i ∈ I12_UV U V, κS z i * ωS i n / ((hS i).totient : ℝ) = Bp2 z U V n := by
  unfold Bp2 I12_UV; rw [Finset.sum_disjSum, Finset.sum_product, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun d _ => by simp only [hS, κS, ωS, Sum.elim_inl]; ring
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by simp only [hS, κS, ωS, Sum.elim_inr]; ring

private lemma card_I12_UV_le (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) :
    ((I12_UV U V).card : ℝ) ≤ 2 * U * V := by
  unfold I12_UV; rw [Finset.card_disjSum, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  have h1 : (Nat.floor U + 1 - 1 : ℕ) = Nat.floor U := by omega
  have h2 : (Nat.floor V + 1 - 1 : ℕ) = Nat.floor V := by omega
  rw [h1, h2]; push_cast
  nlinarith [Nat.floor_le (by linarith : 0 ≤ U), Nat.floor_le (by linarith : 0 ≤ V)]

private lemma hS_le_UV (U V : ℝ) (hU : 1 ≤ U) (hV : 1 ≤ V) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ I12_UV U V) : (hS i : ℝ) ≤ U * V := by
  unfold I12_UV at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi; simp only [hS, Sum.elim_inl]
    have hd : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2) (Nat.floor_le (by linarith))
    nlinarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]; push_cast
    exact mul_le_mul (le_trans (by exact_mod_cast hi.1.2) (Nat.floor_le (by linarith)))
      (le_trans (by exact_mod_cast hi.2.2) (Nat.floor_le (by linarith))) (Nat.cast_nonneg _) (by linarith)

private lemma abs_κS_le_UV (z U V x : ℝ) (hx : 3 ≤ x) (hV1 : 1 ≤ V) (hV : V ≤ x)
    {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12_UV U V) : |κS z i| ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx, one_lt_log_three]
  have hμ : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := fun d => by
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have hRz : ∀ m : ℕ, |Rz z m| ≤ 1 := fun m => by
    rcases Rz_eq_zero_or_one z m with h | h <;> rw [h] <;> norm_num
  unfold I12_UV at hi
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, Sum.elim_inl, nuz, abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (hμ d) (hRz d) (abs_nonneg _) zero_le_one
      _ ≤ Real.log x := by linarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [κS, Sum.elim_inr, abs_neg, abs_mul]
    have hℓx : (ℓ : ℝ) ≤ x := le_trans (by exact_mod_cast hi.2.2) (le_trans (Nat.floor_le (by linarith)) hV)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt ℓ := ArithmeticFunction.vonMangoldt_nonneg
    have hΛL : ArithmeticFunction.vonMangoldt ℓ ≤ Real.log x :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hi.2.1) hℓx)
    rw [abs_of_nonneg hΛ0]
    calc _ ≤ (1 * Real.log x) * 1 :=
          mul_le_mul (mul_le_mul (hμ d) hΛL hΛ0 zero_le_one) (hRz _) (abs_nonneg _) (by linarith)
      _ = Real.log x := by ring

private lemma ωS_bounds_UV (U V x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ I12_UV U V) {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    0 ≤ ωS i n ∧ ωS i n ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx, one_lt_log_three]
  unfold I12_UV at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi; simp only [ωS, Sum.elim_inl]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi.1
    have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2) (Nat.floor_le (by linarith))
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hlogdn : Real.log (d : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) (le_trans hdU hnU)
    have hlognx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
    exact ⟨by linarith, by linarith⟩
  · simp only [ωS, Sum.elim_inr]; exact ⟨zero_le_one, hL1⟩

private lemma ωS_mono_UV (U : ℝ) (hU1 : 1 ≤ U) (i : ℕ ⊕ (ℕ × ℕ))
    {n n' : ℕ} (hnU : U ≤ (n : ℝ)) (hnn : n ≤ n') : ωS i n ≤ ωS i n' := by
  rcases i with d | ⟨d, ℓ⟩
  · simp only [ωS, Sum.elim_inl]
    linarith [Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ)) (by exact_mod_cast hnn : (n : ℝ) ≤ (n' : ℝ))]
  · simp only [ωS, Sum.elim_inr, le_rfl]

private lemma sum_inv_totient_le_4L2 (M : ℕ) (x : ℝ) (hx : 3 ≤ x) (hMx : (M : ℝ) ≤ x) :
    ∑ d ∈ Icc 1 M, (1 : ℝ) / (d.totient : ℝ) ≤ 4 * Real.log x ^ 2 := by
  have hL1 : 1 ≤ Real.log x := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx, one_lt_log_three]
  have hlog : 1 + Real.log (M : ℝ) ≤ 2 * Real.log x := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp; linarith
    · linarith [Real.log_le_log (by exact_mod_cast hpos) hMx]
  have hlog0 : 0 ≤ 1 + Real.log (M : ℝ) := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hpos)]
  calc _ ≤ (1 + Real.log (M : ℝ)) ^ 2 := sum_inv_totient_le M
    _ ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    _ = 4 * Real.log x ^ 2 := by ring

private lemma sum_I12_UV_inv_totient_le_20 (U V x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hUx : U ≤ x)
    (hV1 : 1 ≤ V) (hVx : V ≤ x) :
    ∑ i ∈ I12_UV U V, (1 : ℝ) / ((hS i).totient : ℝ) ≤ 20 * Real.log x ^ 4 := by
  have hL1 : 1 ≤ Real.log x := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx, one_lt_log_three]
  have hU_le := sum_inv_totient_le_4L2 (Nat.floor U) x hx (le_trans (Nat.floor_le (by linarith)) hUx)
  have hV_le := sum_inv_totient_le_4L2 (Nat.floor V) x hx (le_trans (Nat.floor_le (by linarith)) hVx)
  unfold I12_UV; rw [Finset.sum_disjSum, Finset.sum_product]
  have hpart2 : ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor V),
      (1 : ℝ) / ((hS (Sum.inr (d, ℓ))).totient : ℝ) ≤ 16 * Real.log x ^ 4 := by
    calc _ ≤ ∑ d ∈ Icc 1 (Nat.floor U), ∑ ℓ ∈ Icc 1 (Nat.floor V),
              (1 / (d.totient : ℝ)) * (1 / (ℓ.totient : ℝ)) :=
            Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun ℓ hℓ => by
              simp only [hS, Sum.elim_inr]
              have hd1 := Nat.totient_pos.mpr (Finset.mem_Icc.mp hd).1
              have hl1 := Nat.totient_pos.mpr (Finset.mem_Icc.mp hℓ).1
              rw [one_div_mul_one_div]
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.totient_super_multiplicative d ℓ)
      _ = (∑ d ∈ Icc 1 (Nat.floor U), (1 : ℝ) / (d.totient : ℝ)) *
          (∑ ℓ ∈ Icc 1 (Nat.floor V), (1 : ℝ) / (ℓ.totient : ℝ)) := by rw [Finset.sum_mul_sum]
      _ ≤ (4 * Real.log x ^ 2) * (4 * Real.log x ^ 2) :=
            mul_le_mul hU_le hV_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 16 * Real.log x ^ 4 := by ring
  have hL24 : Real.log x ^ 2 ≤ Real.log x ^ 4 := by
    have : 1 ≤ Real.log x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log x)]
  have hpart1 : ∑ d ∈ Icc 1 (Nat.floor U), (1 : ℝ) / ((hS (Sum.inl d)).totient : ℝ) ≤ 4 * Real.log x ^ 2 := by
    simpa [hS] using hU_le
  linarith

private lemma abs_Bp2R_le (z U V x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hUx : U ≤ x)
    (hV1 : 1 ≤ V) (hVx : V ≤ x) (N : ℤ) {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    |Bp2R z U V N n| ≤ 20 * Real.log x ^ 6 := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  unfold Bp2R
  calc _ ≤ ∑ i ∈ I12R U V N, |κS z i * ωS i n / ((hS i).totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I12_UV U V, Real.log x ^ 2 * ((1 : ℝ) / ((hS i).totient : ℝ)) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
          (Finset.sum_le_sum fun i hi => by
            have hκ := abs_κS_le_UV z U V x hx hV1 hVx hi
            have hω := ωS_bounds_UV U V x hx hU1 hi hnU hnx
            have hφ : 0 ≤ ((hS i).totient : ℝ) := Nat.cast_nonneg _
            rw [abs_div, abs_mul, abs_of_nonneg hφ, abs_of_nonneg hω.1, mul_one_div]
            exact div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul hκ hω.2 hω.1 hL0) hφ)
    _ = Real.log x ^ 2 * ∑ i ∈ I12_UV U V, (1 : ℝ) / ((hS i).totient : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ Real.log x ^ 2 * (20 * Real.log x ^ 4) :=
        mul_le_mul_of_nonneg_left (sum_I12_UV_inv_totient_le_20 U V x hx hU1 hUx hV1 hVx) (sq_nonneg _)
    _ = 20 * Real.log x ^ 6 := by ring

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b + ∑ b ∈ t a ∩ s.biUnion t, f b =
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

private lemma sum_inv_totient_not_coprime (M : ℕ) (x z : ℝ) (hx : 3 ≤ x) (hz : 4 ≤ z)
    (hMx : (M : ℝ) ≤ x) (N : ℤ) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x) :
    ∑ d ∈ (Icc 1 M).filter (fun d => Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs),
        (1 : ℝ) / (d.totient : ℝ) ≤ 16 * Real.log x ^ 3 / z := by
  set S_hi : Finset ℕ := N.natAbs.primeFactors.filter (fun p : ℕ => z < (p : ℝ)) with hS_hi
  have hsub : (Icc 1 M).filter (fun d => Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs) ⊆
      S_hi.biUnion (fun p => (Icc 1 M).image (fun d' => p * d')) := by
    intro d hd; rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdM⟩, hRz, hnc⟩ := hd; rw [Nat.coprime_iff_gcd_eq_one] at hnc
    set p := (Nat.gcd d N.natAbs).minFac
    have hp : p.Prime := Nat.minFac_prime hnc
    have hpd : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N.natAbs := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hpS : p ∈ S_hi := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, Int.natAbs_ne_zero.mpr hN⟩, (Rz_eq_one_iff z (by omega)).mp hRz p hp hpd⟩
    obtain ⟨d', hd'⟩ := hpd
    have hd'1 : 1 ≤ d' := by
      rcases Nat.eq_zero_or_pos d' with rfl | h0
      · simp at hd'; omega
      · exact h0
    have hd'M : d' ≤ M := le_trans (Nat.le_mul_of_pos_left d' hp.pos) (hd' ▸ hdM)
    exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_image.mpr ⟨d', Finset.mem_Icc.mpr ⟨hd'1, hd'M⟩, hd'.symm⟩⟩
  have hcard : (S_hi.card : ℝ) ≤ 2 * Real.log x := by
    have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
    have hc1 : (S_hi.card : ℝ) ≤ (N.natAbs.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith [card_primeFactors_le_two_log hN1, Real.log_le_log (by exact_mod_cast hN1) hNx]
  have hper : ∀ p ∈ S_hi, ∑ d ∈ (Icc 1 M).image (fun d' => p * d'), (1 : ℝ) / (d.totient : ℝ) ≤
      (2 / z) * (4 * Real.log x ^ 2) := by
    intro p hp; have hp' := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp'.1; have hpz : z < (p : ℝ) := hp'.2
    have hphi_p : z / 2 ≤ (p.totient : ℝ) := by
      rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_lt.le, Nat.cast_one]; linarith
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpP.pos h)]
    calc _ ≤ ∑ d' ∈ Icc 1 M, (2 / z) * ((1 : ℝ) / (d'.totient : ℝ)) :=
          Finset.sum_le_sum fun d' hd' => by
            have hφd : (0 : ℝ) < (d'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hd').1
            have hden : (z / 2) * (d'.totient : ℝ) ≤ ((p * d').totient : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_right hphi_p hφd.le) (by exact_mod_cast Nat.totient_super_multiplicative p d')
            rw [show (2 / z) * ((1 : ℝ) / (d'.totient : ℝ)) = 1 / ((z / 2) * (d'.totient : ℝ)) by
              field_simp [show z ≠ 0 by linarith, hφd.ne']]
            exact one_div_le_one_div_of_le (by positivity) hden
      _ = (2 / z) * ∑ d' ∈ Icc 1 M, (1 : ℝ) / (d'.totient : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (2 / z) * (4 * Real.log x ^ 2) := mul_le_mul_of_nonneg_left (sum_inv_totient_le_4L2 M x hx hMx) (by positivity)
  calc _ ≤ ∑ d ∈ S_hi.biUnion (fun p => (Icc 1 M).image (fun d' => p * d')), (1 : ℝ) / (d.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ p ∈ S_hi, ∑ d ∈ (Icc 1 M).image (fun d' => p * d'), (1 : ℝ) / (d.totient : ℝ) :=
        sum_biUnion_le_nonneg _ _ _ fun _ => by positivity
    _ ≤ ∑ _p ∈ S_hi, ((2 / z) * (4 * Real.log x ^ 2)) := Finset.sum_le_sum hper
    _ = (S_hi.card : ℝ) * ((2 / z) * (4 * Real.log x ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log x) * ((2 / z) * (4 * Real.log x ^ 2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 16 * Real.log x ^ 3 / z := by ring

private lemma abs_Bp2_sub_Bp2R_le (z U V x : ℝ) (hx : 3 ≤ x) (hz : 4 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (hV1 : 1 ≤ V) (hVx : V ≤ x)
    (N : ℤ) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x)
    {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    |Bp2 z U V n - Bp2R z U V N n| ≤ 144 * Real.log x ^ 7 / z := by
  have hL1 : 1 ≤ Real.log x := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx, one_lt_log_three]
  have hL0 : 0 ≤ Real.log x := by linarith
  have hdiff : Bp2 z U V n - Bp2R z U V N n =
      ∑ i ∈ (I12_UV U V).filter (fun i => ¬ Nat.Coprime (hS i) N.natAbs),
        κS z i * ωS i n / ((hS i).totient : ℝ) := by
    rw [← Bp2_eq_UV z U V n, Bp2R, I12R]
    linarith [Finset.sum_filter_add_sum_filter_not (I12_UV U V)
      (fun i => Nat.Coprime (hS i) N.natAbs) (fun i => κS z i * ωS i n / ((hS i).totient : ℝ))]
  rw [hdiff]
  have h1 : |∑ i ∈ (I12_UV U V).filter (fun i => ¬ Nat.Coprime (hS i) N.natAbs),
        κS z i * ωS i n / ((hS i).totient : ℝ)| ≤
      Real.log x ^ 2 * ∑ i ∈ (I12_UV U V).filter (fun i => Rz z (hS i) = 1 ∧ ¬ Nat.Coprime (hS i) N.natAbs),
        (1 : ℝ) / ((hS i).totient : ℝ) := by
    calc _ ≤ ∑ i ∈ (I12_UV U V).filter (fun i => ¬ Nat.Coprime (hS i) N.natAbs),
            |κS z i * ωS i n / ((hS i).totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (I12_UV U V).filter (fun i => ¬ Nat.Coprime (hS i) N.natAbs),
            if Rz z (hS i) = 1 then Real.log x ^ 2 * ((1 : ℝ) / ((hS i).totient : ℝ)) else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiU := (Finset.mem_filter.mp hi).1
          by_cases hκ : κS z i = 0
          · rw [hκ, zero_mul, zero_div, abs_zero]; split_ifs <;> positivity
          · rw [ite_eq_left (κS_rough_UV z U V i hiU hκ)]
            have hκb := abs_κS_le_UV z U V x hx hV1 hVx hiU
            have hωb := ωS_bounds_UV U V x hx hU1 hiU hnU hnx
            have hφ : 0 ≤ ((hS i).totient : ℝ) := Nat.cast_nonneg _
            rw [abs_div, abs_mul, abs_of_nonneg hφ, abs_of_nonneg hωb.1, mul_one_div]
            exact div_le_div_of_nonneg_right (by rw [sq]; exact mul_le_mul hκb hωb.2 hωb.1 hL0) hφ
      _ = ∑ i ∈ (I12_UV U V).filter (fun i => Rz z (hS i) = 1 ∧ ¬ Nat.Coprime (hS i) N.natAbs),
            Real.log x ^ 2 * ((1 : ℝ) / ((hS i).totient : ℝ)) := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter]; tauto) (fun _ _ => rfl)
      _ = _ := by rw [← Finset.mul_sum]
  set Un := Nat.floor U with hUn; set Vn := Nat.floor V with hVn
  have hUnx : (Un : ℝ) ≤ x := le_trans (Nat.floor_le (by linarith)) hUx
  have hVnx : (Vn : ℝ) ≤ x := le_trans (Nat.floor_le (by linarith)) hVx
  have h2 : ∑ i ∈ (I12_UV U V).filter (fun i => Rz z (hS i) = 1 ∧ ¬ Nat.Coprime (hS i) N.natAbs),
        (1 : ℝ) / ((hS i).totient : ℝ) ≤ 144 * Real.log x ^ 5 / z := by
    rw [Finset.sum_filter, I12_UV, Finset.sum_disjSum, Finset.sum_product, ← hUn, ← hVn]
    have hL35 : Real.log x ^ 3 ≤ Real.log x ^ 5 := by
      have : 1 ≤ Real.log x ^ 2 := by nlinarith
      calc Real.log x ^ 3 = Real.log x ^ 3 * 1 := (mul_one _).symm
        _ ≤ Real.log x ^ 3 * Real.log x ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = Real.log x ^ 5 := by ring
    have h16 : 16 * Real.log x ^ 3 / z ≤ 16 * Real.log x ^ 5 / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hadd : 16 * Real.log x ^ 5 / z + 128 * Real.log x ^ 5 / z = 144 * Real.log x ^ 5 / z := by ring
    refine le_trans (add_le_add ?_ ?_) (by linarith only [h16, hadd] : 16 * Real.log x ^ 3 / z + 128 * Real.log x ^ 5 / z ≤ 144 * Real.log x ^ 5 / z)
    · convert sum_inv_totient_not_coprime Un x z hx hz hUnx N hN hNx using 1
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun d _ => by simp only [hS, Sum.elim_inl]; exact if_congr Iff.rfl rfl rfl
    · have hpt : ∀ d ∈ Icc 1 Un, ∀ ℓ ∈ Icc 1 Vn,
          (if Rz z (d * ℓ) = 1 ∧ ¬ Nat.Coprime (d * ℓ) N.natAbs
            then (1 : ℝ) / ((d * ℓ).totient : ℝ) else 0) ≤
          (if Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs then (1 : ℝ) / (d.totient : ℝ) else 0) * ((1 : ℝ) / (ℓ.totient : ℝ)) +
          ((1 : ℝ) / (d.totient : ℝ)) * (if Rz z ℓ = 1 ∧ ¬ Nat.Coprime ℓ N.natAbs then (1 : ℝ) / (ℓ.totient : ℝ) else 0) := by
        intro d hd ℓ hℓ
        have hd1 := (Finset.mem_Icc.mp hd).1; have hℓ1 := (Finset.mem_Icc.mp hℓ).1
        have hnn1 : 0 ≤ (if Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs then (1 : ℝ) / (d.totient : ℝ) else 0) *
            ((1 : ℝ) / (ℓ.totient : ℝ)) := by split_ifs <;> positivity
        have hnn2 : 0 ≤ ((1 : ℝ) / (d.totient : ℝ)) *
            (if Rz z ℓ = 1 ∧ ¬ Nat.Coprime ℓ N.natAbs then (1 : ℝ) / (ℓ.totient : ℝ) else 0) := by
          split_ifs <;> positivity
        by_cases h : Rz z (d * ℓ) = 1 ∧ ¬ Nat.Coprime (d * ℓ) N.natAbs
        · rw [ite_eq_left h]
          have hRz_d : Rz z d = 1 := (Rz_eq_one_iff z (by omega)).mpr fun p hp hpd =>
            (Rz_eq_one_iff z (Nat.mul_ne_zero (by omega) (by omega))).mp h.1 p hp (hpd.trans (Nat.dvd_mul_right d ℓ))
          have hRz_ℓ : Rz z ℓ = 1 := (Rz_eq_one_iff z (by omega)).mpr fun p hp hpℓ =>
            (Rz_eq_one_iff z (Nat.mul_ne_zero (by omega) (by omega))).mp h.1 p hp (hpℓ.trans (Nat.dvd_mul_left ℓ d))
          have hφ : (1 : ℝ) / ((d * ℓ).totient : ℝ) ≤ ((1 : ℝ) / (d.totient : ℝ)) * ((1 : ℝ) / (ℓ.totient : ℝ)) := by
            have := Nat.totient_pos.mpr hd1; have := Nat.totient_pos.mpr hℓ1
            rw [one_div_mul_one_div]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.totient_super_multiplicative d ℓ)
          by_cases hcd : Nat.Coprime d N.natAbs
          · have hnℓ : ¬ Nat.Coprime ℓ N.natAbs := fun hcℓ => h.2 (Nat.Coprime.mul_left hcd hcℓ)
            rw [ite_eq_left (⟨hRz_ℓ, hnℓ⟩ : Rz z ℓ = 1 ∧ ¬ Nat.Coprime ℓ N.natAbs)]; linarith
          · rw [ite_eq_left (⟨hRz_d, hcd⟩ : Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs)]; linarith
        · rw [ite_eq_right h]; linarith
      calc _ ≤ ∑ d ∈ Icc 1 Un, ∑ ℓ ∈ Icc 1 Vn,
              ((if Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs then (1 : ℝ) / (d.totient : ℝ) else 0) * ((1 : ℝ) / (ℓ.totient : ℝ)) +
              ((1 : ℝ) / (d.totient : ℝ)) * (if Rz z ℓ = 1 ∧ ¬ Nat.Coprime ℓ N.natAbs then (1 : ℝ) / (ℓ.totient : ℝ) else 0)) :=
            Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun ℓ hℓ => by
              convert hpt d hd ℓ hℓ using 1
              simp only [hS, Sum.elim_inr]
              exact if_congr Iff.rfl rfl rfl
        _ = (∑ d ∈ (Icc 1 Un).filter (fun d => Rz z d = 1 ∧ ¬ Nat.Coprime d N.natAbs), (1 : ℝ) / (d.totient : ℝ)) *
              (∑ ℓ ∈ Icc 1 Vn, (1 : ℝ) / (ℓ.totient : ℝ)) +
            (∑ d ∈ Icc 1 Un, (1 : ℝ) / (d.totient : ℝ)) *
              (∑ ℓ ∈ (Icc 1 Vn).filter (fun ℓ => Rz z ℓ = 1 ∧ ¬ Nat.Coprime ℓ N.natAbs), (1 : ℝ) / (ℓ.totient : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_mul_sum]
        _ ≤ (16 * Real.log x ^ 3 / z) * (4 * Real.log x ^ 2) + (4 * Real.log x ^ 2) * (16 * Real.log x ^ 3 / z) := by
            exact add_le_add
              (mul_le_mul (sum_inv_totient_not_coprime Un x z hx hz hUnx N hN hNx)
                (sum_inv_totient_le_4L2 Vn x hx hVnx) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
              (mul_le_mul (sum_inv_totient_le_4L2 Un x hx hUnx)
                (sum_inv_totient_not_coprime Vn x z hx hz hVnx N hN hNx) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
        _ = 128 * Real.log x ^ 5 / z := by ring
  calc _ ≤ Real.log x ^ 2 * ∑ i ∈ (I12_UV U V).filter (fun i => Rz z (hS i) = 1 ∧ ¬ Nat.Coprime (hS i) N.natAbs),
          (1 : ℝ) / ((hS i).totient : ℝ) := h1
    _ ≤ Real.log x ^ 2 * (144 * Real.log x ^ 5 / z) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 144 * Real.log x ^ 7 / z := by ring

private lemma coprime_N_he_R (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ) {h e : ℕ}
    (hcop : Nat.Coprime h N.natAbs) (he : e ∣ Pia z N a) :
    Int.gcd N ((h * e : ℕ) : ℤ) = 1 := by
  have h1 : Nat.Coprime N.natAbs (h * e) :=
    Nat.Coprime.mul_right hcop.symm (Nat.coprime_of_dvd fun p hp hpN hpe =>
      ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).2 (Dvd.dvd.mul_left hpN _))
  unfold Int.gcd; rw [Int.natAbs_natCast]; exact h1

private lemma dvd_Pia_le_pow_R (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a e R : ℕ)
    (he : e ∣ Pia z N a) (hω : e.primeFactors.card ≤ R) : (e : ℝ) ≤ z ^ R := by
  have hprod : e = ∏ p ∈ e.primeFactors, p :=
    (Nat.prod_primeFactors_of_squarefree ((squarefree_Pia z N a).squarefree_of_dvd he)).symm
  conv_lhs => rw [hprod]
  push_cast
  calc ∏ p ∈ e.primeFactors, (p : ℝ) ≤ ∏ _p ∈ e.primeFactors, z :=
        Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) fun p hp =>
          ((prime_dvd_Pia_iff z (by linarith) N a p (Nat.prime_of_mem_primeFactors hp)).mp
            ((Nat.dvd_of_mem_primeFactors hp).trans he)).1
    _ = z ^ e.primeFactors.card := by rw [Finset.prod_const]
    _ ≤ z ^ R := pow_le_pow_right₀ hz hω

private lemma card_Deq_le_R (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a R : ℕ) :
    ((Deq z N a R).card : ℝ) ≤ z ^ (R + 1) := by
  have hsub : Deq z N a R ⊆ Icc 1 (Nat.floor (z ^ (R + 1))) := fun e he => by
    rw [Deq, Finset.mem_filter, Nat.mem_divisors] at he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at he),
      Nat.le_floor (dvd_Pia_le_pow_R z hz N a e (R + 1) he.1.1 he.2.le)⟩
  have hcard : (Deq z N a R).card ≤ Nat.floor (z ^ (R + 1)) := by
    have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))

private lemma card_Dle_le_R (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a R : ℕ) :
    ((Dle z N a R).card : ℝ) ≤ z ^ (R + 1) := by
  have hsub : Dle z N a R ⊆ Icc 1 (Nat.floor (z ^ (R + 1))) := fun e he => by
    rw [Dle, Finset.mem_filter, Nat.mem_divisors] at he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at he),
      Nat.le_floor (dvd_Pia_le_pow_R z hz N a e (R + 1) he.1.1 (Nat.le_succ_of_le he.2))⟩
  have hcard : (Dle z N a R).card ≤ Nat.floor (z ^ (R + 1)) := by
    have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))

private lemma gen_step23_grh (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hθ : ∀ (M r y X : ℕ), 0 < M → Nat.Coprime r M → y ≤ X + 1 → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.range y).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          (y : ℝ) / (Nat.totient M : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (x Y z : ℝ) (hY : 2 ≤ Y) (hz : 0 ≤ z) (N : ℤ) (hN : N ≠ 0) (a : ℕ)
    (ha : 1 ≤ a) (hcop : Nat.Coprime a N.natAbs) (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hqN : (N.natAbs : ℝ) < (u a - N) / a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ)
    {ι : Type*} (I : Finset ι) (h : ι → ℕ) (κ : ι → ℝ) (ω : ι → ℕ → ℝ)
    (hI : ∀ i ∈ I, h i ≠ 0 ∧ Nat.Coprime (h i) N.natAbs ∧ (κ i ≠ 0 → Rz z (h i) = 1))
    (hmod : ∀ i ∈ I, ∀ e ∈ Dle z N a R, h i * e ≤ Nat.floor Y)
    (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hω0 : ∀ i ∈ I, ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → 0 ≤ ω i n)
    (hωΩ : ∀ i ∈ I, ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → ω i n ≤ Ω)
    (hωm : ∀ i ∈ I, ∀ n n' : ℕ, u a ≤ (n : ℝ) → n ≤ n' → (n' : ℝ) ≤ v a → ω i n ≤ ω i n') :
    |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
        (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) -
      (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
        ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ)| ≤
      ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I, |κ i| *
          ∑ e ∈ Deq z N a R, (if h i * e ∣ nq N a q then |ω i (nq N a q)| else 0) +
        ∑ i ∈ I, |κ i| * ∑ _e ∈ Dle z N a R,
          24 * C_grh * Ω * Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2 := by
  have ha0 : a ≠ 0 := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hlo2 : (1 : ℝ) < (u a - N) / a := lt_of_le_of_lt (by exact_mod_cast Int.natAbs_pos.mpr hN) hqN
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hu : (N : ℝ) < u a := by linarith [(div_pos_iff_of_pos_right haR).mp (lt_trans zero_lt_one hlo2)]
  have hu0 : 0 < u a := by
    have h1 : (N.natAbs : ℝ) * a < u a - N := (lt_div_iff₀ haR).mp hqN
    have h2 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    have h3 : (N.natAbs : ℝ) ≤ (N.natAbs : ℝ) * a :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast ha)
    linarith
  have hQ : ∀ q ∈ rng x N, Gw N W u v a q ≠ 0 → q.Prime ∧ N.natAbs < q ∧
      ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧ nq N a q ≠ 0 := fun q _ hG => by
    obtain ⟨hqP, hlo, -, hnqZ, -, hnq1⟩ := Gw_ne_zero_props hu0 hG
    have hq1 : (u a - N) / a ≤ q := by rw [div_le_iff₀ haR]; linarith
    exact ⟨hqP, by exact_mod_cast lt_of_lt_of_le hqN hq1, hnqZ, by omega⟩
  have S2 := step2_sum z hz N hN a hcop R (rng x N) (Gw N W u v a) (nq N a) hQ I h κ ω
    (fun i hi => ⟨(hI i hi).1, (hI i hi).2.2⟩)
  set M2 := ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
      ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) with hM2
  have hM2' : M2 = ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
      ∑ q ∈ rng x N, Gw N W u v a q * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) := by
    rw [hM2]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  set M3 := ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
      ((1 / ((h i * e).totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q)) with hM3
  have S3 : |M2 - M3| ≤ ∑ i ∈ I, |κ i| * ∑ _e ∈ Dle z N a R,
      24 * C_grh * Ω * Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2 := by
    rw [hM2', hM3, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul]
    by_cases hκ : κ i = 0; · rw [hκ, abs_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
    rw [← mul_sub, abs_mul]
    have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or e with h0 | h0 | h0 <;> rw [h0] <;> norm_num
    have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have hm1 : 1 ≤ h i * e := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (hI i hi).1 (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1).ne')
    have hst := step3_term_grh C_grh hC_grh hθ x Y hY N a ha W hW0 hW1 hWm u v hu hu0 hlo2 hvx hvY
      (ω i) Ω hΩ (hω0 i hi) (hωΩ i hi) (hωm i hi) (h i * e) hm1 (hmod i hi e he)
      (coprime_a_he z hz N a ha0 haz (hI i hi).1 ((hI i hi).2.2 hκ) hed)
      (coprime_N_he_R z hz N a (hI i hi).2.1 hed)
    exact (mul_le_mul hμ hst (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have hM3' : M3 = (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ) := by
    rw [hM3]
    set T : ι → ℕ → ℕ → ℝ := fun i e q =>
      (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ) *
        (Gw N W u v a q * (κ i * ω i (nq N a q) / ((h i).totient : ℝ))) with hT
    calc _ = ∑ i ∈ I, ∑ e ∈ Dle z N a R, ∑ q ∈ rng x N, T i e q := by
          refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_; simp only [hT]
          by_cases hκ : κ i = 0; · rw [hκ]; ring
          have hc := coprime_of_rough_of_dvd_Pia z hz N a (hI i hi).1 ((hI i hi).2.2 hκ)
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)
          rw [Nat.totient_mul hc]; push_cast; ring
      _ = ∑ e ∈ Dle z N a R, ∑ i ∈ I, ∑ q ∈ rng x N, T i e q := Finset.sum_comm
      _ = ∑ e ∈ Dle z N a R, ∑ q ∈ rng x N, ∑ i ∈ I, T i e q := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [hT, Finset.mul_sum]
  rw [← hM3']
  exact (abs_sub_le _ M2 _).trans (add_le_add S2 S3)

private lemma errBrun_bound_R (x Y z U V : ℝ) (hx : 3 ≤ x) (hY : 0 ≤ Y) (hz : 1 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (hV1 : 1 ≤ V) (hVx : V ≤ x)
    (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ)
    (hUu : U ≤ u a) (hv : v a ≤ x) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ) :
    ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12R U V N, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      Real.log x ^ 2 * (Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        (2 * U * V) * z ^ (R + 1)) := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpt : ∀ q ∈ rng x N,
      |Gw N W u v a q| * ∑ i ∈ I12R U V N, |κS z i| *
          ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      Gw N W u v a q * ∑ i ∈ I12R U V N, |κS z i| *
          ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) := fun q _ => by
    rw [abs_of_nonneg (Gw_nonneg N W hW0 u v a q)]
    by_cases hG : Gw N W u v a q = 0; · rw [hG, zero_mul, zero_mul]
    obtain ⟨-, hlo, hhi, -, hnqR, -⟩ := Gw_ne_zero_props hu0 hG
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e _ => ?_) (abs_nonneg _)) (Gw_nonneg N W hW0 u v a q)
    have hω := ωS_bounds_UV U V x hx hU1 (Finset.mem_filter.mp hi).1 (by linarith) (by linarith)
    split_ifs
    · rw [mul_one, abs_of_nonneg hω.1]; exact hω.2
    · rw [mul_zero]
  have hswap : ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12R U V N, |κS z i| *
        ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) =
      ∑ i ∈ I12R U V N, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
        ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hcnt : ∑ i ∈ I12R U V N, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
        ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) ≤
      Real.log x ^ 2 * ∑ i ∈ I12R U V N, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hiU, hhc⟩ := Finset.mem_filter.mp hi
    by_cases hκ : κS z i = 0
    · rw [hκ, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hh0 := hS_ne_zero_UV U V i hiU
      have hinner : ∑ e ∈ Deq z N a R, ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) ≤
          ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := Finset.sum_le_sum fun e he => by
        have hed := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
        have he1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
        exact count_le x Y hY N a ha W hW0 hW1 u v hu hu0 hvx hvY (hS i * e)
          (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hh0 (by omega)))
          (coprime_a_he z (by linarith) N a (by omega) haz hh0 (κS_rough_UV z U V i hiU hκ) hed)
          (coprime_N_he_R z (by linarith) N a hhc hed)
      have hnn : 0 ≤ ∑ e ∈ Deq z N a R, ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (Gw_nonneg N W hW0 u v a q) (by split_ifs <;> norm_num)
      calc _ ≤ (Real.log x * Real.log x) * ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (abs_κS_le_UV z U V x hx hV1 hVx hiU) hL0) hinner hnn (by positivity)
        _ = Real.log x ^ 2 * _ := by ring
  have hsplit : ∑ i ∈ I12R U V N, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) =
      Y * (∑ i ∈ I12R U V N, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) +
        ((I12R U V N).card : ℝ) * ((Deq z N a R).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  have hinv_I12 : ∑ i ∈ I12R U V N, (1 : ℝ) / (hS i : ℝ) ≤ 20 * Real.log x ^ 4 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      (le_trans (Finset.sum_le_sum fun i hi => inv_le_inv_totient (hS i) (Nat.pos_of_ne_zero (hS_ne_zero_UV U V i hi)))
        (sum_I12_UV_inv_totient_le_20 U V x hx hU1 hUx hV1 hVx))
  have hcard_I12 : ((I12R U V N).card : ℝ) ≤ 2 * U * V :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (card_I12_UV_le U V hU1 hV1)
  have hterm1 : Y * (∑ i ∈ I12R U V N, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) ≤
      Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hinv_I12 hY) (sum_Deq_inv_le z N a R)
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hterm2 : ((I12R U V N).card : ℝ) * ((Deq z N a R).card : ℝ) ≤ (2 * U * V) * z ^ (R + 1) :=
    mul_le_mul hcard_I12 (card_Deq_le_R z hz N a R) (Nat.cast_nonneg _) (by positivity)
  calc _ ≤ _ := Finset.sum_le_sum hpt
    _ = _ := hswap
    _ ≤ _ := hcnt
    _ = Real.log x ^ 2 * _ := by rw [hsplit]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (sq_nonneg _)

/-! ## Elementary asymptotic threshold lemmas -/

private lemma ev_rpow_le_exp_c_rpow (K α c β : ℝ) (hK : 0 < K) (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → K * L ^ α ≤ Real.exp (c * L ^ β) := by
  let n : ℕ := Nat.ceil (max α 0 / β) + 1
  let M : ℝ := (max 1 (K * (n.factorial : ℝ) / c ^ n)) ^ (1 / β)
  refine ⟨max 1 M, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLM : M ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hLb : max 1 (K * (n.factorial : ℝ) / c ^ n) ≤ L ^ β := by
    calc max 1 (K * (n.factorial : ℝ) / c ^ n) = M ^ β := by
          dsimp only [M]; rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _)),
            one_div_mul_cancel hβ.ne', Real.rpow_one]
      _ ≤ L ^ β := Real.rpow_le_rpow (by positivity) hLM hβ.le
  have hfac : K * (n.factorial : ℝ) / c ^ n ≤ L ^ β := le_trans (le_max_right _ _) hLb
  have hexp := Real.pow_div_factorial_le_exp (c * L ^ β) (by positivity) n
  have hKmul : K * (L ^ β) ^ (n - 1) ≤ (c * L ^ β) ^ n / (n.factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ)), mul_pow,
      show (L ^ β) ^ n = (L ^ β) ^ (n - 1) * L ^ β by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn1, pow_succ]]
    have h1 : K * (n.factorial : ℝ) ≤ c ^ n * L ^ β := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < c ^ n)).mp hfac; linarith
    calc K * (L ^ β) ^ (n - 1) * (n.factorial : ℝ) = (K * (n.factorial : ℝ)) * (L ^ β) ^ (n - 1) := by ring
      _ ≤ (c ^ n * L ^ β) * (L ^ β) ^ (n - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c ^ n * ((L ^ β) ^ (n - 1) * L ^ β) := by ring
  have hpow : L ^ α ≤ (L ^ β) ^ (n - 1) := by
    rw [← Real.rpow_natCast (L ^ β), ← Real.rpow_mul hLpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    have hceil : max α 0 / β ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [show n - 1 = Nat.ceil (max α 0 / β) by omega]; exact Nat.le_ceil _
    exact le_trans (le_max_left α 0) (by linarith [(div_le_iff₀ hβ).mp hceil])
  exact le_trans (mul_le_mul_of_nonneg_left hpow hK.le) (le_trans hKmul hexp)

private lemma log_le_rpow_mul_R (c γ β : ℝ) (hc : 0 < c) (hγ : 0 < γ) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → c * Real.log L ≤ γ * L ^ β := by
  let ε : ℝ := β / 2; have hε : 0 < ε := by positivity
  let B : ℝ := c / (γ * ε); have hB : 0 < B := by positivity
  refine ⟨max 1 (B ^ (1 / ε)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLB : B ^ (1 / ε) ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hlog : Real.log L ≤ L ^ ε / ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos ε)
    rw [Real.log_rpow hLpos] at h1; rw [le_div_iff₀ hε]; linarith
  have hLeps : B ≤ L ^ ε := by
    calc B = (B ^ (1 / ε)) ^ ε := by rw [← Real.rpow_mul hB.le, one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ L ^ ε := Real.rpow_le_rpow (by positivity) hLB hε.le
  calc c * Real.log L ≤ c * (L ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hc.le
    _ = γ * B * L ^ ε := by dsimp only [B]; field_simp [hγ.ne', hε.ne']
    _ ≤ γ * L ^ ε * L ^ ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLeps hγ.le) (by positivity)
    _ = γ * (L ^ ε * L ^ ε) := by ring
    _ = γ * L ^ β := by rw [← Real.rpow_add hLpos]; congr 2; dsimp only [ε]; ring

/-! ## Per-multiplier Type I theorem and full `typeIR_of_b5` -/

private def PerARStmt : Prop :=
  ∀ (θ θ₂ ζ' : ℝ) (k : ℕ), 0 < θ → θ < 1 / 2 →
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → 5 / 6 ≤ ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 36 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71R x N k lam W u v →
  ∀ a ∈ Aset71R N k lam,
    |∑ q ∈ rng x N, Gw N W u v a q *
        (Phi (Real.exp (Real.log x ^ ζ')) (x ^ (deltaR θ)) (x ^ (VexpR θ))
          (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)| ≤
      C₀ * x * Real.log x ^ (-A) / (a : ℝ)

set_option maxHeartbeats 1500000 in
private theorem perAR_proof (hB5R : B5RStmt) : PerARStmt := by
  classical
  intro θ θ₂ ζ' k hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hζ56 hζ1 hk B₀ hB₀ A hA
  have hζ0 : 0 < ζ' := by linarith
  set m₀ : ℝ := m0R θ with hm0def; set δ : ℝ := deltaR θ with hδdef; set Vexp : ℝ := VexpR θ with hVexpdef
  have hm0_pos : 0 < m₀ := by rw [hm0def]; unfold m0R; linarith
  have hm0_lt : m₀ < 1 / 2 := by rw [hm0def]; unfold m0R; linarith
  have hδ_pos : 0 < δ := by rw [hδdef]; unfold deltaR; linarith
  have hδ_lt : δ < 1 / 16 := by rw [hδdef]; unfold deltaR; linarith
  have hVexp_pos : 0 < Vexp := by rw [hVexpdef]; unfold VexpR; linarith
  have hδV_eq : δ + Vexp = 1 / 2 - m₀ / 2 := by rw [hδdef, hVexpdef, hm0def]; unfold deltaR VexpR m0R; ring
  have hVexp_lt : Vexp < 1 / 2 := by linarith
  obtain ⟨Cm, hCm0, hMert⟩ := sum_prime_inv_pred_le
  obtain ⟨Cb5, hCb5, xb5, hxb5, hb5⟩ := hB5R θ ζ' hθ0 hθh hζ56 hζ1 A hA
  obtain ⟨C_grh, hC_grh, hθ_grh⟩ := theta_initial_grh
  obtain ⟨xreg, hxreg3, hxreg⟩ := x_large_reg hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hk
  set K : ℝ := max (2 * Real.exp 2) (A + 6) with hKdef
  have hKe2 : 2 * Real.exp 2 ≤ K := le_max_left _ _
  have hKA6 : A + 6 ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hKe2
  obtain ⟨L_exp, _, hL_exp⟩ := ev_rpow_le_exp_c_rpow 2 (A + 2) (1 / 2) 1 (by norm_num) (by norm_num) one_pos
  obtain ⟨L_grh, _, hL_grh⟩ := ev_rpow_le_exp_c_rpow (384 * C_grh) (A + 4) (m₀ / 4) 1 (by positivity) (by positivity) one_pos
  obtain ⟨L_zR, _, hL_zR⟩ := log_le_rpow_mul_R (K + 2) (m₀ / 16) (1 - ζ') (by positivity) (by positivity) (by linarith)
  obtain ⟨L_zA, _, hL_zA⟩ := ev_rpow_le_exp_c_rpow 1 (A + 7) 1 ζ' one_pos one_pos hζ0
  set L1 : ℝ := max (max 30 (Real.exp Cm)) (max (Real.log xb5) (Real.log xreg))
  set L2 : ℝ := max (max L_exp L_grh) (max L_zR L_zA)
  set L0 : ℝ := max L1 L2
  set C0 : ℝ := 41 + 1 + 160 + 576 + 4 * Cb5
  refine ⟨C0, by positivity, Real.exp L0, ?_, ?_⟩
  · have hL30 : (30 : ℝ) ≤ L0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith [Real.add_one_le_exp L0]
  intro x hx N hN hNe hNle lam hFam W u v hWJ a haA
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hL_ge : L0 ≤ L := by rw [hLdef, ← Real.log_exp L0]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL1_le : L1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL2_le : L2 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hL30 : 30 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1_le
  have hLCm : Real.exp Cm ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1_le
  have hLxb5 : Real.log xb5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1_le
  have hLxreg : Real.log xreg ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1_le
  have hL_exp_le : L_exp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_le
  have hL_grh_le : L_grh ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_le
  have hL_zR_le : L_zR ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_le
  have hL_zA_le : L_zA ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_le
  have hLpos : 0 < L := by linarith only [hL30]
  have hL1 : 1 ≤ L := by linarith only [hL30]
  have hx3 : 3 ≤ x := by have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith only [this, hL30]
  have hx1 : 1 ≤ x := by linarith only [hx3]
  have hxb5_le : xb5 ≤ x := by
    have h1 := Real.exp_le_exp.mpr hLxb5; rwa [Real.exp_log (by linarith only [hxb5]), hLdef, Real.exp_log hxpos] at h1
  have hxreg_le : xreg ≤ x := by
    have h1 := Real.exp_le_exp.mpr hLxreg; rwa [Real.exp_log (by linarith only [hxreg3]), hLdef, Real.exp_log hxpos] at h1
  obtain ⟨_, _, h2kζ, _, hexp3k, _⟩ := hxreg x hxreg_le
  have hlogL1 : 1 ≤ Real.log L := by
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith only [hL30] : (3 : ℝ) ≤ L), one_lt_log_three]
  have hlogL0 : 0 ≤ Real.log L := by linarith only [hlogL1]
  set z : ℝ := Real.exp (L ^ ζ') with hzdef
  set U : ℝ := x ^ δ with hUdef; set V : ℝ := x ^ Vexp with hVdef
  set R : ℕ := Nat.ceil (K * Real.log L) with hRdef
  have hLζ2 : 2 ≤ L ^ ζ' := by
    have h2 : (2 : ℝ) ≤ 30 ^ (5 / 6 : ℝ) := by
      have hpow : ((2 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) ≤ ((30 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (30 : ℝ), ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow; exact hpow
    exact le_trans h2 (le_trans (Real.rpow_le_rpow (by norm_num) hL30 (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hL1 hζ56))
  have hz4 : 4 ≤ z := by
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    linarith only [h2, Real.exp_le_exp.mpr hLζ2]
  have hz2 : 2 ≤ z := by linarith only [hz4]
  have hz1 : 1 ≤ z := by linarith only [hz4]
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 hδ_pos.le
  have hUx : U ≤ x := by have h := Real.rpow_le_rpow_of_exponent_le hx1 (show δ ≤ 1 by linarith only [hδ_lt]); rwa [Real.rpow_one] at h
  have hV1 : 1 ≤ V := Real.one_le_rpow hx1 hVexp_pos.le
  have hVx : V ≤ x := by have h := Real.rpow_le_rpow_of_exponent_le hx1 (show Vexp ≤ 1 by linarith only [hVexp_lt]); rwa [Real.rpow_one] at h
  have hUV_eq : U * V = x ^ (1 / 2 - m₀ / 2) := by rw [hUdef, hVdef, ← Real.rpow_add hxpos, hδV_eq]
  have haIn : InA71R N k lam a := (Finset.mem_filter.mp haA).2
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1
  have haRpos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hlam1 : 0 < lam 1 := lt_of_lt_of_le (mul_pos (by linarith only [hB₀]) (by linarith only [hlogL1])) hFam.1
  have hAdm : Adm k lam := ⟨hlam1, hFam.2.2⟩
  have hcop : Nat.Coprime a N.natAbs := coprime_of_inA71R hAdm haIn ha1
  have ha71 : InA71 k lam a := inA71_of_inA71R hAdm haIn ha1
  have haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z := fun p hp =>
    le_trans (primeFactor_le hAdm ha71 hp) (Real.exp_le_exp.mpr (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2le : 2 * L ^ θ₂ ≤ 2 * ((k : ℝ) + 1) * L ^ θ₂ :=
        mul_le_mul_of_nonneg_right (by linarith only [hk1]) (Real.rpow_nonneg hLpos.le θ₂)
      linarith only [hFam.2.1, h2le, h2kζ]))
  have ha_le : (a : ℝ) ≤ x ^ (m₀ / 32) := by
    have h2 : 2 * (k : ℝ) * lam k ≤ 3 * (k : ℝ) * L ^ θ₂ := by
      have h1 := mul_le_mul_of_nonneg_left hFam.2.1 (show 0 ≤ 2 * (k : ℝ) by positivity)
      have h3 : 0 ≤ (k : ℝ) * L ^ θ₂ := by positivity
      linarith only [h1, h3]
    have h3 : x ^ (deltaR θ / 4) = x ^ (m₀ / 32) := by congr 1; rw [hm0def]; unfold deltaR; ring
    exact le_trans (le_exp_top hAdm ha71) (le_trans (Real.exp_le_exp.mpr h2) (h3 ▸ hexp3k))
  set Y : ℝ := 2 * x / (a : ℝ) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY_ge_pow : 2 * x ^ (1 - m₀ / 32) ≤ Y := by
    rw [hYdef, le_div_iff₀ haRpos]
    calc 2 * x ^ (1 - m₀ / 32) * (a : ℝ) ≤ 2 * x ^ (1 - m₀ / 32) * x ^ (m₀ / 32) := mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ = 2 * (x ^ (1 - m₀ / 32) * x ^ (m₀ / 32)) := by ring
      _ = 2 * x := by rw [← Real.rpow_add hxpos, show 1 - m₀ / 32 + m₀ / 32 = 1 by ring, Real.rpow_one]
  have hY2 : 2 ≤ Y := by linarith only [hY_ge_pow, Real.one_le_rpow hx1 (show 0 ≤ 1 - m₀ / 32 by linarith only [hm0_lt])]
  have hY_le_2x : Y ≤ 2 * x := by
    rw [hYdef, div_le_iff₀ haRpos]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast ha1)
  have hflY_ge : x ^ (1 / 2 : ℝ) ≤ (Nat.floor Y : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 2 : ℝ) ≤ 1 - m₀ / 32 by linarith only [hm0_lt])
    have h2 := Real.one_le_rpow hx1 (show 0 ≤ 1 - m₀ / 32 by linarith only [hm0_lt])
    linarith only [h1, h2, hY_ge_pow, Nat.sub_one_lt_floor Y]
  have hlogY_le : Real.log (Nat.floor Y : ℝ) ≤ 2 * L := by
    have hfl1 : (1 : ℝ) ≤ (Nat.floor Y : ℝ) := by
      have : 2 ≤ Nat.floor Y := Nat.le_floor (by exact_mod_cast hY2); exact_mod_cast (by omega : 1 ≤ Nat.floor Y)
    have hlog2x : Real.log (2 * x) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hxpos.ne']; linarith only [Real.log_two_lt_d9, hL30]
    exact le_trans (Real.log_le_log (by linarith only [hfl1]) (le_trans (Nat.floor_le hY0) hY_le_2x)) hlog2x
  obtain ⟨hu_ge, huv, hv_le⟩ := hWJ.2.2 a haA
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_le_half : (N.natAbs : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    le_trans hNle (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθh]))
  have hN_le_x : (N.natAbs : ℝ) ≤ x := by
    have h1 : x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθh])
    rw [Real.rpow_one] at h1; exact le_trans hNle h1
  have hUu : U ≤ u a := by
    have h1 : U ≤ x ^ (3 / 4 : ℝ) := by rw [hUdef]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_lt])
    have h2 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith only [h1, h2, hu_ge]
  have hqN : (N.natAbs : ℝ) < (u a - N) / a := by
    rw [lt_div_iff₀ haRpos]
    have h1 := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    have h2 : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [hNabsR]; exact le_abs_self _
    have h3 : (N.natAbs : ℝ) * (a : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (m₀ / 32) :=
      mul_le_mul hN_le_half ha_le (Nat.cast_nonneg _) (by positivity)
    have h4 : x ^ (1 / 2 : ℝ) * x ^ (m₀ / 32) ≤ x ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hm0_lt])
    linarith only [h1, h2, h3, h4, hN_le_half, hu_ge, Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
  have hu : (N : ℝ) < u a := by
    linarith only [(div_pos_iff_of_pos_right haRpos).mp (lt_of_le_of_lt (Nat.cast_nonneg _) hqN)]
  have hu0 : 0 < u a := by linarith only [hu_ge, Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
  have hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ) := by
    rw [div_le_iff₀ haRpos]
    have h1 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    have h2 : x + (N.natAbs : ℝ) ≤ (x + (N.natAbs : ℝ)) * (a : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast ha1)
    linarith only [h1, h2, hv_le]
  have hvY : (v a - N) / a ≤ Y := by
    have h1 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    rw [hYdef]; exact div_le_div_of_nonneg_right (by linarith only [h1, hv_le, hN_le_x]) haRpos.le
  have hSz_2log : Sz z ≤ 2 * Real.log L := by
    have h1 := hMert z hz2
    have hloglogz : Real.log (Real.log z) = ζ' * Real.log L := by rw [hzdef, Real.log_exp, Real.log_rpow hLpos]
    have hζlog : ζ' * Real.log L ≤ Real.log L := by
      have := mul_le_mul_of_nonneg_right hζ1.le hlogL0; linarith only [this]
    have hCm_le : Cm ≤ Real.log L := by rw [← Real.log_exp Cm]; exact Real.log_le_log (Real.exp_pos _) hLCm
    unfold Sz; linarith only [h1, hloglogz, hζlog, hCm_le]
  have hSR : Real.exp 2 * Sz z ≤ (R : ℝ) + 1 := by
    calc Real.exp 2 * Sz z ≤ Real.exp 2 * (2 * Real.log L) := mul_le_mul_of_nonneg_left hSz_2log (Real.exp_pos _).le
      _ = (2 * Real.exp 2) * Real.log L := by ring
      _ ≤ K * Real.log L := mul_le_mul_of_nonneg_right hKe2 hlogL0
      _ ≤ (R : ℝ) + 1 := by linarith only [Nat.le_ceil (K * Real.log L)]
  have hexpR : Real.exp (-((R : ℝ) + 1)) ≤ L ^ (-K) := by
    rw [Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr (by linarith only [Nat.le_ceil (K * Real.log L)])
  have hLK : L ^ (6 - K) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hKA6])
  have hzR_le : z ^ (R + 1) ≤ x ^ (m₀ / 16) := by
    have hRlt : (R : ℝ) < K * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR1 : ((R : ℝ) + 1) ≤ (K + 2) * Real.log L := by
      have : (2 : ℝ) ≤ 2 * Real.log L := by linarith only [hlogL1]
      linarith only [hRlt, this]
    have hmul : ((R : ℝ) + 1) * L ^ ζ' ≤ (m₀ / 16) * L := by
      calc ((R : ℝ) + 1) * L ^ ζ' ≤ ((K + 2) * Real.log L) * L ^ ζ' := mul_le_mul_of_nonneg_right hR1 (by positivity)
        _ ≤ ((m₀ / 16) * L ^ (1 - ζ')) * L ^ ζ' := mul_le_mul_of_nonneg_right (hL_zR L hL_zR_le) (by positivity)
        _ = (m₀ / 16) * (L ^ (1 - ζ') * L ^ ζ') := by ring
        _ = (m₀ / 16) * L := by rw [← Real.rpow_add hLpos, show 1 - ζ' + ζ' = 1 by ring, Real.rpow_one]
    rw [hzdef, ← Real.exp_nat_mul, Real.rpow_def_of_pos hxpos, ← hLdef]
    exact Real.exp_le_exp.mpr (by push_cast; linarith only [hmul])
  have hmod_le : ∀ i ∈ I12R U V N, ∀ e ∈ Dle z N a R, hS i * e ≤ Nat.floor Y := fun i hi e he => by
    have hed := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have h1 : ((hS i * e : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      push_cast
      calc (hS i : ℝ) * (e : ℝ) ≤ (U * V) * z ^ (R + 1) :=
            mul_le_mul (hS_le_UV U V hU1 hV1 (Finset.mem_filter.mp hi).1)
              (dvd_Pia_le_pow_R z hz1 N a e (R + 1) hed (Nat.le_succ_of_le (Finset.mem_filter.mp he).2))
              (Nat.cast_nonneg _) (by positivity)
        _ ≤ x ^ (1 / 2 - m₀ / 2) * x ^ (m₀ / 16) := by rw [hUV_eq]; exact mul_le_mul_of_nonneg_left hzR_le (by positivity)
        _ = x ^ (1 / 2 - 7 * m₀ / 16) := by rw [← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hm0_pos])
    exact_mod_cast le_trans h1 hflY_ge
  have hPhi_sum : ∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) =
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12R U V N, κS z i *
        (if hS i ∣ nq N a q then ωS i (nq N a q) * Rz z (nq N a q / hS i) else 0) :=
    Finset.sum_congr rfl fun q _ => by
      by_cases hG : Gw N W u v a q = 0; · rw [hG, zero_mul, zero_mul]
      obtain ⟨hqP, hlo, -, hnqZ, -, hnq1⟩ := Gw_ne_zero_props hu0 hG
      have hq1 : (u a - N) / a ≤ (q : ℝ) := (div_le_iff₀ haRpos).mpr (by linarith only [hlo])
      have hqN' : N.natAbs < q := by exact_mod_cast lt_of_lt_of_le hqN hq1
      rw [Phi_eq_R z U V hN hcop hqP hqN' hnqZ (by omega)]
  have hS23 := gen_step23_grh C_grh hC_grh hθ_grh x Y z hY2 (by linarith only [hz1]) N hN a ha1 hcop haz W
    (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) hWJ.2.1 u v hqN hvx hvY R
    (I12R U V N) hS (κS z) ωS
    (fun i hi => ⟨hS_ne_zero_UV U V i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2,
      κS_rough_UV z U V i (Finset.mem_filter.mp hi).1⟩)
    hmod_le L hLpos.le
    (fun i hi n hn1 hn2 => (ωS_bounds_UV U V x hx3 hU1 (Finset.mem_filter.mp hi).1 (le_trans hUu hn1) (le_trans hn2 hv_le)).1)
    (fun i hi n hn1 hn2 => (ωS_bounds_UV U V x hx3 hU1 (Finset.mem_filter.mp hi).1 (le_trans hUu hn1) (le_trans hn2 hv_le)).2)
    (fun i _ n n' hn1 hnn _ => ωS_mono_UV U hU1 i (le_trans hUu hn1) hnn)
  rw [← hPhi_sum] at hS23
  set VaR : ℝ := ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)
  set S_Bp2R : ℝ := ∑ q ∈ rng x N, Gw N W u v a q * Bp2R z U V N (nq N a q)
  set S_Bp2 : ℝ := ∑ q ∈ rng x N, Gw N W u v a q * Bp2 z U V (nq N a q)
  have hsumGw : ∑ q ∈ rng x N, Gw N W u v a q ≤ 2 * Y := by
    have h1 := count_le x Y hY0 N a ha1 W (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2)
      u v hu hu0 hvx hvY 1 le_rfl (Nat.coprime_one_right a) (by unfold Int.gcd; exact Nat.coprime_one_right _)
    rw [Finset.sum_congr rfl fun q _ => show Gw N W u v a q = Gw N W u v a q * (if 1 ∣ nq N a q then (1 : ℝ) else 0) by simp]
    simp only [Nat.cast_one, div_one] at h1; linarith only [h1, hY2]
  have hErr1 : ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12R U V N, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      41 * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBrun_bound_R x Y z U V hx3 hY0 hz1 hU1 hUx hV1 hVx N a ha1 haz W
      (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) u v hUu hv_le hu hu0 hvx hvY R
    have hfac : (Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ L ^ (-K) :=
      (pow_div_factorial_le_exp_neg (Sz_nonneg z) (by omega) (by push_cast; exact hSR)).trans (by push_cast; exact hexpR)
    have hsub1 : L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ))) ≤ 40 * x * L ^ (-A) / (a : ℝ) := by
      calc _ ≤ L ^ 2 * (Y * (20 * L ^ 4) * L ^ (-K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity)) (sq_nonneg _)
        _ = 20 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
        _ = 20 * Y * L ^ (6 - K) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
        _ ≤ 20 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = 40 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
    have hsub2 : L ^ 2 * ((2 * U * V) * z ^ (R + 1)) ≤ x * L ^ (-A) / (a : ℝ) := by
      rw [le_div_iff₀ haRpos]
      have h2L : 2 * L ^ (A + 2) ≤ x ^ (1 / 2 : ℝ) := by
        have h1 := hL_exp L hL_exp_le; rw [Real.rpow_one] at h1
        rw [Real.rpow_def_of_pos hxpos, ← hLdef, mul_comm L (1 / 2)]; exact h1
      have hLA : 2 * L ^ 2 = (2 * L ^ (A + 2)) * L ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hLpos, show A + 2 + -A = (2 : ℝ) by ring,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hUVza : U * V * z ^ (R + 1) * (a : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
        calc _ ≤ x ^ (1 / 2 - m₀ / 2) * x ^ (m₀ / 16) * x ^ (m₀ / 32) := by
              rw [hUV_eq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hzR_le (by positivity)) ha_le (Nat.cast_nonneg _) (by positivity)
          _ = x ^ (1 / 2 - 13 * m₀ / 32) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hm0_pos])
      calc _ = (2 * L ^ (A + 2) * L ^ (-A)) * (U * V * z ^ (R + 1) * (a : ℝ)) := by rw [← hLA]; ring
        _ ≤ (x ^ (1 / 2 : ℝ) * L ^ (-A)) * x ^ (1 / 2 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hLpos.le _)) hUVza (by positivity) (by positivity)
        _ = (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * L ^ (-A) := by ring
        _ = x * L ^ (-A) := by rw [← Real.rpow_add hxpos]; norm_num
    refine hB.trans ?_; rw [← hLdef, mul_add]
    rw [show 41 * x * L ^ (-A) / (a : ℝ) = 40 * x * L ^ (-A) / (a : ℝ) + x * L ^ (-A) / (a : ℝ) by ring]
    exact add_le_add hsub1 hsub2
  have hErr2 : ∑ i ∈ I12R U V N, |κS z i| * ∑ _e ∈ Dle z N a R,
        24 * C_grh * L * Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2 ≤
      1 * x * L ^ (-A) / (a : ℝ) := by
    have hsqrtY : Real.sqrt (Nat.floor Y : ℝ) ≤ 2 * x ^ (1 / 2 + m₀ / 64) / (a : ℝ) := by
      have h2 : Real.sqrt Y * (a : ℝ) ≤ 2 * x ^ (1 / 2 + m₀ / 64) := by
        have hsq : (Real.sqrt Y * (a : ℝ)) ^ 2 ≤ (2 * x ^ (1 / 2 + m₀ / 64)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hY0, hYdef, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
            ← Real.rpow_natCast (x ^ (1 / 2 + m₀ / 64)), ← Real.rpow_mul hxpos.le,
            show 2 * x / (a : ℝ) * (a : ℝ) ^ 2 = 2 * x * (a : ℝ) by field_simp [haRpos.ne']]
          have hpow2 : x ^ ((1 / 2 + m₀ / 64) * ((2 : ℕ) : ℝ)) = x * x ^ (m₀ / 32) := by
            push_cast; rw [show (1 / 2 + m₀ / 64) * 2 = 1 + m₀ / 32 by ring, Real.rpow_add hxpos, Real.rpow_one]
          rw [hpow2]
          have hmul : 2 * x * (a : ℝ) ≤ 2 * x * x ^ (m₀ / 32) := mul_le_mul_of_nonneg_left ha_le (by positivity)
          linarith only [hmul, show 0 ≤ x * x ^ (m₀ / 32) by positivity]
        have hnn1 : 0 ≤ Real.sqrt Y * (a : ℝ) := by positivity
        have hnn2 : 0 ≤ 2 * x ^ (1 / 2 + m₀ / 64) := by positivity
        nlinarith only [hsq, hnn1, hnn2]
      exact le_trans (Real.sqrt_le_sqrt (Nat.floor_le hY0)) ((le_div_iff₀ haRpos).mpr h2)
    have hlogsq : (Real.log (Nat.floor Y : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
      have hfl1 : (1 : ℝ) ≤ (Nat.floor Y : ℝ) := by
        have : 2 ≤ Nat.floor Y := Nat.le_floor (by exact_mod_cast hY2); exact_mod_cast (by omega : 1 ≤ Nat.floor Y)
      calc _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hfl1) hlogY_le 2
        _ = 4 * L ^ 2 := by ring
    have hconst : 24 * C_grh * L * Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2 ≤
        192 * C_grh * L ^ 3 * (x ^ (1 / 2 + m₀ / 64) / (a : ℝ)) := by
      calc _ = (24 * C_grh * L) * (Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2) := by ring
        _ ≤ (24 * C_grh * L) * ((2 * x ^ (1 / 2 + m₀ / 64) / (a : ℝ)) * (4 * L ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsqrtY hlogsq (sq_nonneg _) (by positivity)) (by positivity)
        _ = 192 * C_grh * L ^ 3 * (x ^ (1 / 2 + m₀ / 64) / (a : ℝ)) := by ring
    have hcard_I : ((I12R U V N).card : ℝ) ≤ 2 * U * V :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (card_I12_UV_le U V hU1 hV1)
    have hcard_D : ((Dle z N a R).card : ℝ) ≤ x ^ (m₀ / 16) := le_trans (card_Dle_le_R z hz1 N a R) hzR_le
    have hsum_le : ∑ i ∈ I12R U V N, |κS z i| * ∑ _e ∈ Dle z N a R,
          24 * C_grh * L * Real.sqrt (Nat.floor Y : ℝ) * (Real.log (Nat.floor Y : ℝ)) ^ 2 ≤
        384 * C_grh * L ^ 4 * x ^ (1 - m₀ / 4) / (a : ℝ) := by
      calc _ ≤ ∑ _i ∈ I12R U V N, L * (((Dle z N a R).card : ℝ) * (192 * C_grh * L ^ 3 * (x ^ (1 / 2 + m₀ / 64) / (a : ℝ)))) :=
            Finset.sum_le_sum fun i hi => by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul (abs_κS_le_UV z U V x hx3 hV1 hVx (Finset.mem_filter.mp hi).1)
                (mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hLpos.le
        _ = ((I12R U V N).card : ℝ) * L * ((Dle z N a R).card : ℝ) * (192 * C_grh * L ^ 3 * (x ^ (1 / 2 + m₀ / 64) / (a : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * U * V) * L * x ^ (m₀ / 16) * (192 * C_grh * L ^ 3 * (x ^ (1 / 2 + m₀ / 64) / (a : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hcard_I hLpos.le) hcard_D
              (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 384 * C_grh * L ^ 4 * (U * V * x ^ (m₀ / 16) * x ^ (1 / 2 + m₀ / 64)) / (a : ℝ) := by ring
        _ ≤ 384 * C_grh * L ^ 4 * x ^ (1 - m₀ / 4) / (a : ℝ) := by
            apply div_le_div_of_nonneg_right _ haRpos.le; apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hUV_eq, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hm0_pos])
    refine hsum_le.trans (div_le_div_of_nonneg_right ?_ haRpos.le)
    have hgrh_exp : 384 * C_grh * L ^ (A + 4) ≤ x ^ (m₀ / 4) := by
      have h1 := hL_grh L hL_grh_le; rw [Real.rpow_one] at h1
      rw [Real.rpow_def_of_pos hxpos, ← hLdef, mul_comm L (m₀ / 4)]; exact h1
    have hLA4 : 384 * C_grh * L ^ 4 = (384 * C_grh * L ^ (A + 4)) * L ^ (-A) := by
      rw [show 384 * C_grh * L ^ (A + 4) * L ^ (-A) = 384 * C_grh * (L ^ (A + 4) * L ^ (-A)) by ring,
        ← Real.rpow_add hLpos, show A + 4 + -A = (4 : ℝ) by ring,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc 384 * C_grh * L ^ 4 * x ^ (1 - m₀ / 4)
        = (384 * C_grh * L ^ (A + 4)) * x ^ (1 - m₀ / 4) * L ^ (-A) := by rw [hLA4]; ring
      _ ≤ x ^ (m₀ / 4) * x ^ (1 - m₀ / 4) * L ^ (-A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgrh_exp (by positivity)) (Real.rpow_nonneg hLpos.le _)
      _ = 1 * x * L ^ (-A) := by rw [← Real.rpow_add hxpos, show m₀ / 4 + (1 - m₀ / 4) = 1 by ring, Real.rpow_one, one_mul]
  have hErr3 : |VaR - VaZ z N a| * |S_Bp2R| ≤ 160 * x * L ^ (-A) / (a : ℝ) := by
    have htr : |VaR - VaZ z N a| ≤ 2 * L ^ (-K) :=
      (trunc_Va z N a R hSR).trans (mul_le_mul_of_nonneg_left hexpR (by norm_num))
    have hSBp : |S_Bp2R| ≤ 40 * Y * L ^ 6 := by
      calc |S_Bp2R| ≤ ∑ q ∈ rng x N, |Gw N W u v a q * Bp2R z U V N (nq N a q)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (20 * L ^ 6) := Finset.sum_le_sum fun q _ => by
            rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
            by_cases hG : Gw N W u v a q = 0; · rw [hG, zero_mul, zero_mul]
            obtain ⟨-, hlo, hhi, -, hnqR, -⟩ := Gw_ne_zero_props hu0 hG
            exact mul_le_mul_of_nonneg_left (abs_Bp2R_le z U V x hx3 hU1 hUx hV1 hVx N (by linarith only [hlo, hUu, hnqR])
              (by linarith only [hhi, hv_le, hnqR])) (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
        _ = (∑ q ∈ rng x N, Gw N W u v a q) * (20 * L ^ 6) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Y) * (20 * L ^ 6) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
        _ = 40 * Y * L ^ 6 := by ring
    calc _ ≤ (2 * L ^ (-K)) * (40 * Y * L ^ 6) := mul_le_mul htr hSBp (abs_nonneg _) (by positivity)
      _ = 80 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
      _ = 80 * Y * L ^ (6 - K) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
      _ ≤ 80 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = 160 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  have hErr3b : |VaZ z N a * (S_Bp2R - S_Bp2)| ≤ 576 * x * L ^ (-A) / (a : ℝ) := by
    have hVa_b : 0 ≤ VaZ z N a ∧ VaZ z N a ≤ 1 := by
      unfold VaZ
      have hterm : ∀ p ∈ (Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ ¬ p ∣ a * N.natAbs),
          0 ≤ 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
        have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        exact ⟨by linarith, by linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1)]⟩
      exact ⟨Finset.prod_nonneg fun p hp => (hterm p hp).1,
        Finset.prod_le_one₀ (fun p hp => (hterm p hp).1) (fun p hp => (hterm p hp).2)⟩
    have hL7z : L ^ 7 / z ≤ L ^ (-A) := by
      have hz_ge : L ^ (A + 7) ≤ z := by simpa [hzdef] using hL_zA L hL_zA_le
      rw [div_le_iff₀ (by linarith only [hz1]), show L ^ (7 : ℕ) = L ^ (-A) * L ^ (A + 7) by
        rw [← Real.rpow_add hLpos, show -A + (A + 7) = (7 : ℝ) by ring,
          show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      exact mul_le_mul_of_nonneg_left hz_ge (Real.rpow_nonneg hLpos.le _)
    have hdiff_le : |S_Bp2R - S_Bp2| ≤ 288 * Y * L ^ (-A) := by
      rw [show S_Bp2R - S_Bp2 = ∑ q ∈ rng x N, Gw N W u v a q * (Bp2R z U V N (nq N a q) - Bp2 z U V (nq N a q)) by
        simp only [S_Bp2R, S_Bp2, ← Finset.sum_sub_distrib, ← mul_sub]]
      calc _ ≤ ∑ q ∈ rng x N, |Gw N W u v a q * (Bp2R z U V N (nq N a q) - Bp2 z U V (nq N a q))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (144 * L ^ 7 / z) := Finset.sum_le_sum fun q _ => by
            rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
            by_cases hG : Gw N W u v a q = 0; · rw [hG, zero_mul, zero_mul]
            obtain ⟨-, hlo, hhi, -, hnqR, -⟩ := Gw_ne_zero_props hu0 hG
            rw [abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (abs_Bp2_sub_Bp2R_le z U V x hx3 hz4 hU1 hUx hV1 hVx N hN hN_le_x
              (by linarith only [hlo, hUu, hnqR]) (by linarith only [hhi, hv_le, hnqR]))
              (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
        _ = (∑ q ∈ rng x N, Gw N W u v a q) * (144 * L ^ 7 / z) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Y) * (144 * L ^ 7 / z) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
        _ = 288 * Y * (L ^ 7 / z) := by ring
        _ ≤ 288 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hL7z (by positivity)
    rw [abs_mul, abs_of_nonneg hVa_b.1]
    calc _ ≤ 1 * (288 * Y * L ^ (-A)) := mul_le_mul hVa_b.2 hdiff_le (abs_nonneg _) zero_le_one
      _ = 576 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  have hErr4 : |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp2 z U V (nq N a q) - Sa N a)| ≤
      4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
    calc _ ≤ ∑ q ∈ rng x N, |Gw N W u v a q * (VaZ z N a * Bp2 z U V (nq N a q) - Sa N a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (Cb5 * L ^ (-A)) := Finset.sum_le_sum fun q _ => by
          rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
          by_cases hG : Gw N W u v a q = 0; · rw [hG, zero_mul, zero_mul]
          obtain ⟨-, -, hhi, -, hnqR, hnq1⟩ := Gw_ne_zero_props hu0 hG
          exact mul_le_mul_of_nonneg_left (hb5 x hxb5_le N hN hNe hNle a ha1 hcop haz (nq N a q) hnq1
            (by linarith only [hhi, hv_le, hnqR])) (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
      _ = (∑ q ∈ rng x N, Gw N W u v a q) * (Cb5 * L ^ (-A)) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Y) * (Cb5 * L ^ (-A)) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
      _ = 4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  have hdecomp : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a) =
      (∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp2R) +
        (VaR - VaZ z N a) * S_Bp2R + VaZ z N a * (S_Bp2R - S_Bp2) +
        ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp2 z U V (nq N a q) - Sa N a) := by
    have h1 : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a) =
        (∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q)) - (∑ q ∈ rng x N, Gw N W u v a q * Sa N a) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp2 z U V (nq N a q) - Sa N a) =
        VaZ z N a * S_Bp2 - ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
      simp only [mul_sub, Finset.sum_sub_distrib, S_Bp2, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]; ring
  change |∑ q ∈ rng x N, Gw N W u v a q * (Phi z U V (nq N a q) - Sa N a)| ≤ C0 * x * L ^ (-A) / (a : ℝ)
  rw [hdecomp]
  have htri4 : ∀ a1 a2 a3 a4 : ℝ, |a1 + a2 + a3 + a4| ≤ |a1| + |a2| + |a3| + |a4| := fun a1 a2 a3 a4 => by
    linarith only [abs_add_le (a1 + a2 + a3) a4, abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
  have h12 := hS23.trans (add_le_add hErr1 hErr2)
  calc _ ≤ |∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp2R| +
          |(VaR - VaZ z N a) * S_Bp2R| + |VaZ z N a * (S_Bp2R - S_Bp2)| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp2 z U V (nq N a q) - Sa N a)| := htri4 _ _ _ _
    _ = |∑ q ∈ rng x N, Gw N W u v a q * Phi z U V (nq N a q) - VaR * S_Bp2R| +
          |VaR - VaZ z N a| * |S_Bp2R| + |VaZ z N a * (S_Bp2R - S_Bp2)| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp2 z U V (nq N a q) - Sa N a)| := by rw [abs_mul]
    _ ≤ (41 * x * L ^ (-A) / (a : ℝ) + 1 * x * L ^ (-A) / (a : ℝ)) +
          160 * x * L ^ (-A) / (a : ℝ) + 576 * x * L ^ (-A) / (a : ℝ) + 4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
        exact add_le_add (add_le_add (add_le_add h12 hErr3) hErr3b) hErr4
    _ = C0 * x * L ^ (-A) / (a : ℝ) := by dsimp only [C0]; ring

/-- Regular-shift Type I part of Proposition 7.1 from `B5RStmt`. -/
theorem typeIR_of_b5 (hB5R : B5RStmt) : TypeIRStmt := by
  classical
  intro θ θ₂ ζ' k hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hζ56 hζ1 hk B₀ hB₀ A hA
  obtain ⟨C₀, hC₀, x₀, hx₀, hP⟩ :=
    perAR_proof hB5R θ θ₂ ζ' k hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hζ56 hζ1 hk B₀ hB₀ A hA
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx N hN hNe hNle lam hFam W u v hWJ
  have hx0 : 0 < x := by linarith
  set z := Real.exp (Real.log x ^ ζ'); set U := x ^ (deltaR θ); set V := x ^ (VexpR θ)
  rw [T1_sub_T2_eq (Nat.floor x) z U V _ (F71R_support hx0 hWJ), sum_F71R_mul hx0 N k lam W u v hWJ]
  have hmain : (1 / Vmass71R N k lam) * main71R x N k lam W u v =
      (1 / Vmass71R N k lam) * ∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
    unfold main71R Gw; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
  rw [hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rcases (Vmass71R_nonneg N k lam).lt_or_eq with hVpos | hV0
  · have hll : 0 < Real.log (Real.log x) :=
      Real.log_pos (by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ x), one_lt_log_three])
    have hAdm : Adm k lam := ⟨by nlinarith [hFam.1], hFam.2.2⟩
    have hinv := sum_inv_le_V71R hAdm (Aset71R N k lam) fun a ha =>
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
    have hL : 0 ≤ C₀ * x * Real.log x ^ (-A) := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x); positivity
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / Vmass71R N k lam * |∑ a ∈ Aset71R N k lam, ∑ q ∈ rng x N,
          Gw N W u v a q * (Phi z U V (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)|
        ≤ 1 / Vmass71R N k lam * ∑ a ∈ Aset71R N k lam, C₀ * x * Real.log x ^ (-A) / (a : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha =>
            hP x hx N hN hNe hNle lam hFam W u v hWJ a ha)) (by positivity)
      _ = 1 / Vmass71R N k lam * (C₀ * x * Real.log x ^ (-A) * ∑ a ∈ Aset71R N k lam, (1 : ℝ) / (a : ℝ)) := by
          rw [Finset.mul_sum (a := C₀ * x * Real.log x ^ (-A))]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 1 / Vmass71R N k lam * (C₀ * x * Real.log x ^ (-A) * Vmass71R N k lam) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hL) (by positivity)
      _ = C₀ * x * Real.log x ^ (-A) := by field_simp
  · rw [← hV0, div_zero, zero_mul, abs_zero]
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x); positivity

end

end KcShiftReg
