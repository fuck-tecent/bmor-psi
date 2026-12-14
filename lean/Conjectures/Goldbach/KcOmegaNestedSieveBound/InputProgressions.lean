import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchingResidue

namespace KcNestedSieve

open Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

def shiftedInput (b : ℤ) (d n : ℕ) : ℕ := (b + (d : ℤ) * (n : ℤ)).toNat

def inputWeight (b : ℤ) (d n : ℕ) : ℝ := vonMangoldt (shiftedInput b d n)

lemma inputWeight_nonneg (b : ℤ) (d n : ℕ) : 0 ≤ inputWeight b d n :=
  vonMangoldt_nonneg

private lemma input_toNat_pos {n : ℤ} : 0 < n.toNat ↔ 0 < n := by omega

lemma shiftedInput_weight_sum (b : ℤ) (X : ℕ) {d q : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hX : 0 ≤ b + (d : ℤ) * (X : ℤ)) :
    (∑ n ∈ (Icc 1 X).filter (fun n => q ∣ n), inputWeight b d n) =
      ∑ p ∈ (Ioc b.toNat (shiftedInput b d X)).filter
        (fun p : ℕ => ((d * q : ℕ) : ℤ) ∣ (p : ℤ) - b), vonMangoldt p := by
  let s := (Icc 1 X).filter (fun n => q ∣ n)
  let t := s.filter (fun n => 0 < shiftedInput b d n)
  have hst : (∑ n ∈ s, inputWeight b d n) = ∑ n ∈ t, inputWeight b d n := by
    change (∑ n ∈ s, inputWeight b d n) =
      ∑ n ∈ s.filter (fun n => 0 < shiftedInput b d n), inputWeight b d n
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : 0 < shiftedInput b d n
    · simp [hn]
    · have hz : shiftedInput b d n = 0 := by omega
      simp [hn, inputWeight, hz]
  change (∑ n ∈ s, inputWeight b d n) = _
  rw [hst]
  refine sum_bij (fun n _ => shiftedInput b d n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hns, hnpos⟩ := mem_filter.mp hn
    obtain ⟨hnX, hqn⟩ := mem_filter.mp hns
    have hn₁ := (mem_Icc.mp hnX).1
    have hn₂ := (mem_Icc.mp hnX).2
    have hdn : 0 < d * n := Nat.mul_pos hd hn₁
    have hdnX : d * n ≤ d * X := Nat.mul_le_mul_left d hn₂
    have hp0 : 0 < b + (d : ℤ) * (n : ℤ) := input_toNat_pos.mp hnpos
    have hcast : (shiftedInput b d n : ℤ) = b + (d : ℤ) * (n : ℤ) :=
      Int.toNat_of_nonneg hp0.le
    have hxcast : (shiftedInput b d X : ℤ) = b + (d : ℤ) * (X : ℤ) :=
      Int.toNat_of_nonneg hX
    have hlt : b.toNat < shiftedInput b d n := by
      by_cases hb : 0 ≤ b
      · have hbc : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
        exact_mod_cast (show (b.toNat : ℤ) < (shiftedInput b d n : ℤ) by
          rw [hbc, hcast]
          have hp : (0 : ℤ) < (d : ℤ) * (n : ℤ) := by exact_mod_cast hdn
          linarith)
      · simpa [Int.toNat_of_nonpos (le_of_not_ge hb)] using hnpos
    have hle : shiftedInput b d n ≤ shiftedInput b d X := by
      exact_mod_cast (show (shiftedInput b d n : ℤ) ≤ (shiftedInput b d X : ℤ) by
        rw [hcast, hxcast]
        exact add_le_add le_rfl (by exact_mod_cast hdnX))
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, hle⟩, ?_⟩
    rw [hcast, add_sub_cancel_left]
    exact_mod_cast mul_dvd_mul_left d hqn
  · intro n hn m hm heq
    have h₁ : 0 ≤ b + (d : ℤ) * (n : ℤ) := (input_toNat_pos.mp (show 0 < shiftedInput b d n from
      (mem_filter.mp hn).2)).le
    have h₂ : 0 ≤ b + (d : ℤ) * (m : ℤ) := (input_toNat_pos.mp (show 0 < shiftedInput b d m from
      (mem_filter.mp hm).2)).le
    have h := congrArg ((↑) : ℕ → ℤ) heq
    change (((b + (d : ℤ) * (n : ℤ)).toNat : ℕ) : ℤ) =
      (((b + (d : ℤ) * (m : ℤ)).toNat : ℕ) : ℤ) at h
    rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂, add_left_cancel_iff] at h
    exact Nat.eq_of_mul_eq_mul_left hd (by exact_mod_cast h)
  · intro p hp
    obtain ⟨hpI, hpd⟩ := mem_filter.mp hp
    obtain ⟨hpA, hpB⟩ := mem_Ioc.mp hpI
    obtain ⟨j, hj⟩ := hpd
    have hjpos : 0 < j := by
      have hp_gt : b < (p : ℤ) := by
        by_cases hb : 0 ≤ b
        · have hpc : (b.toNat : ℤ) < (p : ℤ) := by exact_mod_cast hpA
          simpa only [Int.toNat_of_nonneg hb] using hpc
        · exact (lt_of_not_ge hb).trans_le (Int.natCast_nonneg _)
      have hmod : 0 < (((d * q : ℕ) : ℤ)) := by exact_mod_cast Nat.mul_pos hd hq
      exact pos_of_mul_pos_right (by linarith only [hj, hp_gt]) hmod.le
    let n := q * j.toNat
    have hn1 : 1 ≤ n := Nat.mul_pos hq (input_toNat_pos.mpr hjpos)
    have hfn : b + (d : ℤ) * (n : ℤ) = (p : ℤ) := by
      unfold n
      push_cast
      rw [Int.toNat_of_nonneg hjpos.le]
      push_cast at hj
      linarith only [hj, mul_assoc (d : ℤ) (q : ℤ) j]
    have hle : n ≤ X := by
      have hB : ((shiftedInput b d X : ℕ) : ℤ) = b + (d : ℤ) * (X : ℤ) :=
        Int.toNat_of_nonneg hX
      have hpc : (p : ℤ) ≤ (shiftedInput b d X : ℤ) := by exact_mod_cast hpB
      rw [hB, ← hfn, add_le_add_iff_left] at hpc
      exact Nat.le_of_mul_le_mul_left (by exact_mod_cast hpc) hd
    have heq : shiftedInput b d n = p := by unfold shiftedInput; rw [hfn]; simp
    have hn : n ∈ t := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hle⟩, dvd_mul_right _ _⟩, ?_⟩
      rw [heq]
      omega
    exact ⟨n, hn, heq⟩

lemma input_progression_residue {b : ℤ} {m : ℕ} (hm : 0 < m)
    (hb : b.natAbs.Coprime m) :
    ∃ a : ℕ, a < m ∧ a.Coprime m ∧ ∀ p : ℕ,
      (m : ℤ) ∣ (p : ℤ) - b ↔ p ≡ a [MOD m] := by
  have hcop : IsCoprime (-b) (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hb)
  obtain ⟨a, hlt, ha, h⟩ := switched_residue (b := -b) hm (Nat.coprime_one_left m) hcop
  refine ⟨a, hlt, ha, fun p => ?_⟩
  simpa only [Nat.cast_one, one_mul, sub_eq_add_neg, add_comm] using h p

def progressionWeight (m a B : ℕ) : ℝ :=
  ∑ p ∈ (range (B + 1)).filter (fun p => p ≡ a [MOD m]), vonMangoldt p

lemma input_progression_decomposition {b : ℤ} {X d q a : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hX : 0 ≤ b + (d : ℤ) * (X : ℤ))
    (ha : ∀ p : ℕ, ((d * q : ℕ) : ℤ) ∣ (p : ℤ) - b ↔ p ≡ a [MOD d * q]) :
    (∑ n ∈ (Icc 1 X).filter (fun n => q ∣ n), inputWeight b d n) =
      progressionWeight (d * q) a (shiftedInput b d X) - progressionWeight (d * q) a b.toNat := by
  rw [shiftedInput_weight_sum b X hd hq hX]
  let B := shiftedInput b d X
  have hAB : b.toNat ≤ B := by
    unfold B shiftedInput
    apply Int.toNat_le_toNat
    have h : (0 : ℤ) ≤ (d : ℤ) * (X : ℤ) := by positivity
    omega
  have hf :
      (Ioc b.toNat B).filter (fun p : ℕ => ((d * q : ℕ) : ℤ) ∣ (p : ℤ) - b) =
        (Ioc b.toNat B).filter (fun p : ℕ => p ≡ a [MOD d * q]) := by
    ext n
    simp only [mem_filter, ha]
  rw [hf]
  unfold progressionWeight
  have heq : range (B + 1) = range (b.toNat + 1) ∪ Ioc b.toNat B := by
    ext n
    simp only [mem_range, mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (range (b.toNat + 1)) (Ioc b.toNat B) := by
    refine disjoint_left.mpr fun n hn hI => ?_
    have h₁ := mem_range.mp hn
    have h₂ := (mem_Ioc.mp hI).1
    omega
  rw [heq, filter_union, sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  ring

lemma shiftedInput_nonneg_of_pos {b : ℤ} {d X : ℕ} (h : 0 < shiftedInput b d X) :
    0 ≤ b + (d : ℤ) * (X : ℤ) := by
  by_contra! hn
  unfold shiftedInput at h
  rw [Int.toNat_of_nonpos hn.le] at h
  omega

theorem input_progression_bound (b : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X d q : ℕ), 0 < d → 0 < q → b.natAbs.Coprime (d * q) →
      4 ≤ shiftedInput b d X →
      |(∑ n ∈ (Icc 1 X).filter (fun n => q ∣ n), inputWeight b d n) -
          (d : ℝ) * (X : ℝ) / ((d * q).totient : ℝ)| ≤
        C * Real.sqrt (shiftedInput b d X : ℝ) *
          Real.log (2 * ((d * q : ℕ) : ℝ) * (shiftedInput b d X : ℝ)) ^ 2 := by
  obtain ⟨A, hA, hgrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  let Cb : ℝ := (∑ n ∈ range (b.toNat + 1), vonMangoldt n) + (b.natAbs : ℝ)
  have hCb : 0 ≤ Cb := add_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg)) (Nat.cast_nonneg _)
  refine ⟨A + Cb, by linarith, ?_⟩
  intro X d q hd hq hc hB
  let B := shiftedInput b d X
  let m := d * q
  have hm : 0 < m := Nat.mul_pos hd hq
  obtain ⟨a, _, ha, hac⟩ := input_progression_residue hm hc
  have hx := shiftedInput_nonneg_of_pos (show 0 < B from (by omega : 0 < shiftedInput b d X))
  have hsum := input_progression_decomposition hd hq hx hac
  rw [hsum]
  have hgr : |progressionWeight m a B - (B : ℝ) / (m.totient : ℝ)| ≤
      A * Real.sqrt (B : ℝ) * Real.log (2 * (m : ℝ) * (B : ℝ)) ^ 2 :=
    hgrh m a B hm ha (by omega)
  have hphi : (1 : ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hsmall : 0 ≤ progressionWeight m a b.toNat ∧
      progressionWeight m a b.toNat ≤ ∑ n ∈ range (b.toNat + 1), vonMangoldt n :=
    ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg,
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg⟩
  have hdiff : (B : ℝ) - (d : ℝ) * (X : ℝ) = (b : ℝ) := by
    have hc' : (B : ℤ) = b + (d : ℤ) * (X : ℤ) := Int.toNat_of_nonneg hx
    have hh : (B : ℝ) = (b : ℝ) + (d : ℝ) * (X : ℝ) := by exact_mod_cast hc'
    linarith
  have habs : |(b : ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hbase : 1 ≤ Real.sqrt (B : ℝ) * Real.log (2 * (m : ℝ) * (B : ℝ)) ^ 2 := by
    have hB' : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlog : (1 : ℝ) ≤ Real.log (2 * (m : ℝ) * (B : ℝ)) := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        rw [Real.log_four_eq]
        have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at h
        linarith only [h]
      exact hlog4.trans (Real.log_le_log (by norm_num) (by nlinarith))
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (B : ℝ) :=
      (Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le hsqrt (by nlinarith)
  change |progressionWeight m a B - progressionWeight m a b.toNat -
    (d : ℝ) * (X : ℝ) / (m.totient : ℝ)| ≤ _
  have hsplit : progressionWeight m a B - progressionWeight m a b.toNat -
      (d : ℝ) * (X : ℝ) / (m.totient : ℝ) =
    (progressionWeight m a B - (B : ℝ) / (m.totient : ℝ)) +
      (b : ℝ) / (m.totient : ℝ) - progressionWeight m a b.toNat := by
    rw [← hdiff, sub_div]
    ring
  rw [hsplit]
  have hbdiv : |(b : ℝ) / (m.totient : ℝ)| ≤ (b.natAbs : ℝ) := by
    rw [abs_div, habs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_self (Nat.cast_nonneg _) hphi
  have hcoef : Cb ≤ Cb * (Real.sqrt (B : ℝ) * Real.log (2 * (m : ℝ) * (B : ℝ)) ^ 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbase hCb
  have herr := (abs_sub (progressionWeight m a B - (B : ℝ) / (m.totient : ℝ) +
    (b : ℝ) / (m.totient : ℝ)) (progressionWeight m a b.toNat)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_of_nonneg hsmall.1] at herr
  refine herr.trans ?_
  unfold Cb at hcoef ⊢
  nlinarith only [hgr, hbdiv, hsmall.2, hcoef]

lemma input_progression_nonunit_bound (b : ℤ) {X d q p : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hp : p.Prime) (hpb : p ∣ b.natAbs)
    (hpq : p ∣ q) (hb : b ≠ 0) (hB : 4 ≤ shiftedInput b d X) :
    (∑ n ∈ (Icc 1 X).filter (fun n => q ∣ n), inputWeight b d n) ≤
      (∑ n ∈ range (b.natAbs + 1), vonMangoldt n) +
        2 * Real.sqrt (shiftedInput b d X : ℝ) * Real.log (shiftedInput b d X : ℝ) := by
  let B := shiftedInput b d X
  have hX := shiftedInput_nonneg_of_pos (show 0 < B from (by omega : 0 < shiftedInput b d X))
  rw [shiftedInput_weight_sum b X hd hq hX]
  let A := (Ioc b.toNat B).filter
    (fun n : ℕ => ((d * q : ℕ) : ℤ) ∣ (n : ℤ) - b)
  let C := (range (b.natAbs + 1)).filter Nat.Prime
  let N := (Ioc 0 B).filter (fun n : ℕ => ¬ n.Prime)
  change (∑ n ∈ A, vonMangoldt n) ≤ _
  have hsub : A ⊆ C ∪ N := by
    intro n hn
    obtain ⟨hI, hndvd⟩ := mem_filter.mp hn
    by_cases hnp : n.Prime
    · have hpm : p ∣ d * q := dvd_mul_of_dvd_right hpq _
      have hpn : p ∣ n := by
        have hpz : (p : ℤ) ∣ (n : ℤ) - b := dvd_trans (by exact_mod_cast hpm) hndvd
        have hpbz : (p : ℤ) ∣ b := Int.dvd_natAbs.mp (by exact_mod_cast hpb)
        have h : (p : ℤ) ∣ (n : ℤ) := by simpa only [sub_add_cancel] using dvd_add hpz hpbz
        exact_mod_cast h
      have heq := (Nat.prime_dvd_prime_iff_eq hp hnp).mp hpn
      have hnB := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hpb
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hnp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hI).1, (mem_Ioc.mp hI).2⟩, hnp⟩)
  have hdisj : Disjoint C N :=
    disjoint_left.mpr fun n hn hN => (mem_filter.mp hN).2 (mem_filter.mp hn).2
  have hs : (∑ n ∈ A, vonMangoldt n) ≤ ∑ n ∈ C ∪ N, vonMangoldt n :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
  rw [sum_union hdisj] at hs
  have hprime : (∑ n ∈ C, vonMangoldt n) ≤ ∑ n ∈ range (b.natAbs + 1), vonMangoldt n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)
  have hnonprime : ∑ n ∈ N, vonMangoldt n ≤ 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) := by
    have h := Chebyshev.psi_sub_theta_le (x := B)
      (by exact_mod_cast (show 1 ≤ shiftedInput b d X by omega))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
    exact h
  linarith only [hs, hprime, hnonprime]

end
end KcNestedSieve
