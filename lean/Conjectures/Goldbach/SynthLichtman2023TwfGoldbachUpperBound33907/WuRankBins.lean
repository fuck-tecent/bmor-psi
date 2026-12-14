import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixPolicy
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProducts

/-!
SPDX-License-Identifier: Apache-2.0

Rounding a decreasing Rosser tuple up to the endpoints of dyadic
prime bins costs at most any fixed positive tolerance once k is
large enough, uniformly over ranks at most R.
Adapted from Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/Termination.lean
and PortWangSieveS2SecondCutoffBaseLower/Products.lean at revision
acd786e73c02e7cfeba4e7cda998230a839c7413.
-/

noncomputable section
namespace WuChen.Mesh
open Finset Filter Dyadic2k.RI WangS1.Split
open WangS1 (bin)
open WangSieve (band band_mem band_info)
open WangS4.Pack (UpperData)
open scoped Classical

structure Suffix (r : ℕ) (v : Fin r → ℝ) (A z : ℝ) (t : Bool) : Prop where
  pos : ∀ i, 0 ≤ v i
  cap : ∀ i, v i ≤ z
  total : mass v (List.finRange r) ≤ A
  square : ∀ j : ℕ, acc v (List.finRange r) j + 2*term v (List.finRange r) j ≤ A
  upper : t = true → UpperData A v (List.finRange r)

variable {k r D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ} {z d τ A : ℝ} {t : Bool}

private lemma bin_cap_tol (hk : 0 < k) (hτ : 2 ≤ (k:ℝ)*τ) {p : ℕ} (hp : 0 < p)
    (he : (p:ℝ) ≤ (2^k:ℝ)^z) : bin k p ≤ z+τ/2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have h := Real.log_le_log (by exact_mod_cast hp) he
  rw [Real.log_rpow (by positivity)] at h
  have hd : Real.log 2 ≤ τ/2 * Real.log (2^k:ℝ) := by
    rw [Real.log_pow, ← mul_assoc]
    exact le_mul_of_one_le_left h2.le (by linarith only [hτ])
  apply le_of_mul_le_mul_right _ hL
  linarith only [bin_log hk hp, h, hd]

private lemma bin_log_tol (hk : 0 < k) (hτ : (r:ℝ)+2 ≤ (k:ℝ)*τ)
    (hp : ∀ i, 0 < x i) (hD : (D:ℝ) ≤ (2^k:ℝ)^d)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ d + τ := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ τ * Real.log (2^k:ℝ) := by
    have hc' : (I.card:ℝ) ≤ r := by exact_mod_cast hc
    rw [Real.log_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc', hτ]) h2.le
  have hprod : 0 < (∏ i ∈ I, x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0:ℝ) < (((∏ i ∈ I, x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'), Real.log_pow, Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum fun i (_ : i ∈ I) => bin_log hk (hp i)
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h, hh, hδ, bin_log hk (hp j)]

private lemma lower_squares (hp : ∀ j, 0 ≤ term v (List.finRange r) j)
    (hm : Antitone (term v (List.finRange r)))
    (hz : 2 * term v (List.finRange r) 0 ≤ A)
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ A) (j : ℕ) :
    acc v (List.finRange r) j + 2 * term v (List.finRange r) j ≤ A := by
  induction j with
  | zero => rwa [acc_zero, zero_add]
  | succ j ih =>
    by_cases hj : j + 1 < r
    · by_cases he : Odd (j + 1)
      · linarith only [hc _ hj he, hp (j+1)]
      have ho : Odd j := by rw [Nat.odd_add_one] at he; exact of_not_not he
      rw [acc_succ]
      linarith only [hc j (by omega) ho, hm (Nat.le_succ j)]
    rw [term_out (le_of_not_gt hj), acc_succ]
    linarith only [ih, hp j]

private lemma suffix_of_cubes (hz : 0 ≤ z) (hA : 2*z ≤ A)
    (hp : ∀ i, 0 ≤ v i) (hb : ∀ i, v i ≤ z) (hb' : ∀ i, v i ≤ 9/100)
    (hm : Antitone v)
    (hc : ∀ i : ℕ, i < r → (if t then ¬Even (i+1) else Even (i+1)) →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ A) :
    Suffix r v A z t := by
  have hp' (j : ℕ) : 0 ≤ term v (List.finRange r) j := by
    by_cases hj : j < r
    · rw [term_fin hj]; exact hp _
    rw [term_out (le_of_not_gt hj)]
  have hcap {u : ℝ} (hu : 0 ≤ u) (hu' : ∀ i, v i ≤ u) (j : ℕ) :
      term v (List.finRange r) j ≤ u := by
    by_cases hj : j < r
    · rw [term_fin hj]; exact hu' _
    rwa [term_out (le_of_not_gt hj)]
  have hm' : Antitone (term v (List.finRange r)) := by
    intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj, term_fin (hij.trans_lt hj)]
      exact hm hij
    rw [term_out (le_of_not_gt hj)]
    exact hp' i
  cases t with
  | true =>
    have hu : UpperData A v (List.finRange r) :=
      UpperData.of_cube (by linarith only [hz, hA]) hp' (hcap (by norm_num) hb') hm'
        (fun j hj he => hc j hj (by simpa [Nat.even_add_one]))
    exact ⟨hp, hb, hu.total, hu.square, fun _ => hu⟩
  | false =>
    have hs := lower_squares hp' hm' ((mul_le_mul_of_nonneg_left (hcap hz hb 0)
      (by norm_num : (0:ℝ) ≤ 2)).trans hA)
      (fun j hj ho => hc j hj (by simpa [Nat.even_add_one]))
    refine ⟨hp, hb, ?_, hs, fun he => False.elim (Bool.false_ne_true he)⟩
    have hh := hs r
    rw [term_out le_rfl, acc, List.take_of_length_le (by simp)] at hh
    simpa using hh

private lemma suffix_bin (hk : 0 < k) (hτ : (r:ℝ)+2 ≤ (k:ℝ)*τ)
    (hz : 0 < z) (hd : 2*z ≤ d) (hτ' : 0 < τ)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, (x i:ℝ) ≤ (2^k:ℝ)^z)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d) (ht : tupleRosserCut D t x) :
    Suffix r (fun i => bin k (x i)) (d+τ) (z+τ/2) t := by
  have h2 : 2 ≤ (k:ℝ)*τ := (le_add_of_nonneg_left (Nat.cast_nonneg r)).trans hτ
  refine suffix_of_cubes (by positivity) (by linarith only [hd])
    (fun _ => bin_nonneg _ _) (fun i => bin_cap_tol hk h2 (hp i) (hb i))
    (fun _ => bin_le _ _) ((WangS1.Split.bin_mono k).comp_antitone ht.1.antitone) ?_
  intro i hi hsign
  let j : Fin r := ⟨i, hi⟩
  have hj := ht.2.2 j hsign
  have he : Iic j = initial r (i+1) := by
    ext u
    rw [mem_Iic, mem_initial]
    exact (Nat.lt_succ_iff (m := u.val) (n := i)).symm
  rw [he] at hj
  have hh := bin_log_tol hk hτ hp hD _ _ hj
  rw [← acc_fin (show i+1 ≤ r by omega), acc_succ, term_fin hi] at hh
  rw [term_fin hi]
  change acc _ _ _ + 3 * bin k (x j) ≤ _
  linarith only [hh]

theorem suffix_eventually {η z d τ : ℝ} {t : Bool} (R : ℕ)
    (hη : 0 < η) (hz : 0 < z) (hd : 2*z ≤ d) (hτ : 0 < τ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      ∀ r : ℕ, r ≤ R → ∀ j ∈ boxProfiles (band η z N) (2^k) r ⌊(N:ℝ)^d⌋₊ t,
        Suffix r (fun i => tagWeight k (j i)) (d+τ) (z+τ/2) t := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (((R:ℝ)+2)/τ+η)] with k hk N _ hu r hr j hj
  have hk0 : 0 < k := by
    exact_mod_cast show (0:ℝ) < k from lt_of_lt_of_le (by positivity) hk
  have hkr : (r:ℝ)+2 ≤ (k:ℝ)*τ :=
    (add_le_add_left (Nat.cast_le.mpr hr) _).trans
      ((div_le_iff₀ hτ).mp ((le_add_of_nonneg_right hη.le).trans hk))
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  have hp (i : Fin r) : x i ∈ band η z N :=
    (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hu' : (N:ℝ) ≤ (2^k:ℝ) := by exact_mod_cast hu
  have hD : (⌊(N:ℝ)^d⌋₊:ℝ) ≤ (2^k:ℝ)^d :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity)
      hu' (by linarith only [hz, hd]))
  rw [← WangS4.Pack.weight_eq hx]
  exact suffix_bin hk0 hkr hz hd hτ (fun i => (band_info (hp i)).1.pos)
    (fun i => (band_mem.mp (hp i)).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hu' hz.le))
    hD ht

end WuChen.Mesh
end
