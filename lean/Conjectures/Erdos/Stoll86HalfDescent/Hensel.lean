import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

namespace Conjectures.Erdos.Stoll86HalfDescent.Hensel

open Polynomial IsUltrametricDist Filter Topology
open scoped NNReal Classical

/-! ### Section 1: Ultrametric norms, `nearSquare`, and irreducibility of `f` -/

lemma norm_two_padic : ‖(2 : Padic 2)‖ = (1 : ℝ) / 2 := by
  have h := Padic.norm_p (p := 2)
  norm_num at h ⊢
  exact h

lemma norm_four_padic : ‖(4 : Padic 2)‖ = (1 : ℝ) / 4 := by
  have h4 : (4 : Padic 2) = 2 * 2 := by norm_num
  rw [h4, norm_mul, norm_two_padic]; norm_num

lemma norm_eight_padic : ‖(8 : Padic 2)‖ = (1 : ℝ) / 8 := by
  have h8 : (8 : Padic 2) = 2 * 4 := by norm_num
  rw [h8, norm_mul, norm_two_padic, norm_four_padic]; norm_num

lemma norm_five_padic : ‖(5 : Padic 2)‖ = 1 := by
  have h5 : (5 : Padic 2) = 1 + 4 := by norm_num
  rw [h5, norm_add_eq_max_of_norm_ne_norm]
  · rw [norm_one, norm_four_padic]; norm_num
  · rw [norm_one, norm_four_padic]; norm_num

lemma norm_nat_le_one (n : ℕ) : ‖(n : Padic 2)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact (norm_add_le_max _ _).trans (max_le ih (by simp))

lemma norm_int_le_one (n : ℤ) : ‖(n : Padic 2)‖ ≤ 1 := by
  cases n with
  | ofNat k => simpa using norm_nat_le_one k
  | negSucc k => rw [Int.cast_negSucc, norm_neg]; exact norm_nat_le_one (k + 1)

lemma norm_two_pow_int_padic (k : ℕ) : ‖(((2 : ℤ) ^ k : ℤ) : Padic 2)‖ = ((1 : ℝ) / 2) ^ k := by
  rw [Int.cast_pow, Int.cast_ofNat, norm_pow, norm_two_padic]

lemma nearSquare {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (h2 : ‖(2 : K)‖ = 1 / 2) (a : K) (ha : ‖a - 1‖ < 1 / 4) : IsSquare a := by
  have hn : (2 : K) ≠ 0 := norm_pos_iff.mp (by rw [h2]; norm_num)
  let r : ℝ := 2 * ‖a - 1‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r < 1 / 2 := by unfold r; linarith
  let s := Metric.closedBall (0 : K) r
  let gfun : K → K := fun z => (a - 1 - z * z) / 2
  have mem (z : K) : z ∈ s ↔ ‖z‖ ≤ r := by simp [s]
  have maps : Set.MapsTo gfun s s := by
    intro z hz
    have bz := (mem z).mp hz
    apply (mem _).mpr
    unfold gfun
    rw [norm_div, h2]
    have u : ‖a - 1 - z * z‖ ≤ r / 2 := by
      rw [sub_eq_add_neg (a - 1)]
      apply (norm_add_le_max _ _).trans
      rw [norm_neg, norm_mul]
      exact max_le (by unfold r; linarith) (by nlinarith [norm_nonneg z])
    linarith
  let c : ℝ≥0 := ⟨2 * r, by positivity⟩
  have contr : ContractingWith c (maps.restrict gfun s s) := by
    constructor
    · change 2 * r < (1 : ℝ); linarith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (gfun x.val) (gfun y.val) ≤ 2 * r * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm,
      show gfun x.val - gfun y.val = -((x.val - y.val) * (x.val + y.val)) / 2 by unfold gfun; ring,
      norm_div, norm_neg, norm_mul, h2]
    have b := (norm_add_le_max x.val y.val).trans
      (max_le ((mem _).mp x.property) ((mem _).mp y.property))
    linarith [mul_le_mul_of_nonneg_left b (norm_nonneg (x.val - y.val))]
  obtain ⟨z, _, hz_eq, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contr ((mem 0).mpr (by simpa using hr))
    (edist_ne_top _ _)
  change (a - 1 - z * z) / 2 = z at hz_eq
  have eq := (div_eq_iff hn).mp hz_eq
  exact ⟨1 + z, by linear_combination eq⟩

lemma norm_sum_le_of_forall {K : Type} [NormedField K] [IsUltrametricDist K]
    {α : Type*} (s : Finset α) (f : α → K) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_sum_lt_of_forall {K : Type} [NormedField K] [IsUltrametricDist K]
    {α : Type*} (s : Finset α) (f : α → K) (b : ℝ) (hb : 0 < b)
    (h : ∀ i ∈ s, ‖f i‖ < b) : ‖∑ i ∈ s, f i‖ < b := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma eval₂_ne_zero_of_deg_lt {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    (p : Polynomial (Padic 2)) (hp : p ≠ 0) (hd : p.natDegree < 2 * g + 1) :
    p.eval₂ ι (-(w ^ 2)⁻¹) ≠ 0 := by
  set l := 2 * g + 1
  set θ : K := -(w ^ 2)⁻¹
  have h2K : ‖(2 : K)‖ = (1 : ℝ) / 2 := by
    have h := hi.norm_map_of_map_zero (map_zero ι) (2 : Padic 2)
    rw [map_ofNat, norm_two_padic] at h; exact h
  have hwl : ‖w‖ ^ l = (1 : ℝ) / 2 := by rw [← norm_pow, hw, h2K]
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖w‖ = 0 := le_antisymm hle (norm_nonneg w)
    rw [h0, zero_pow (by omega : l ≠ 0)] at hwl; norm_num at hwl
  have hθl : ‖θ‖ ^ l = 4 := by
    dsimp only [θ]
    rw [norm_neg, norm_inv, norm_pow, inv_pow, ← pow_mul, mul_comm 2 l, pow_mul, hwl]
    norm_num
  let S : Finset ℕ := (Finset.range (p.natDegree + 1)).filter (fun k => p.coeff k ≠ 0)
  have hSne : S.Nonempty := ⟨p.natDegree, Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_self _), leadingCoeff_ne_zero.2 hp⟩⟩
  let term : ℕ → K := fun k => ι (p.coeff k) * θ ^ k
  have hsum : p.eval₂ ι θ = ∑ k ∈ S, term k := by
    rw [eval₂_eq_sum_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : p.coeff k = 0
    · simp [h0]
    · simp [h0, term]
  have hdist : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ‖term j‖ ≠ ‖term k‖ := by
    intro j hj k hk hne heq
    have hjp : p.coeff j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hkp : p.coeff k ≠ 0 := (Finset.mem_filter.1 hk).2
    have hj_lt : j < l := by have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1; omega
    have hk_lt : k < l := by have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1; omega
    have hpow := congrArg (fun r : ℝ => r ^ l) heq
    have hι : ∀ a : Padic 2, ‖ι a‖ = ‖a‖ := fun a => hi.norm_map_of_map_zero (map_zero ι) a
    dsimp only [term] at hpow
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_pow, norm_pow,
      ← pow_mul, ← pow_mul, mul_comm j l, mul_comm k l, pow_mul, pow_mul, hθl, hι, hι,
      Padic.norm_eq_zpow_neg_valuation hjp, Padic.norm_eq_zpow_neg_valuation hkp] at hpow
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    rw [h4] at hpow
    have hpow' : (2 : ℝ) ^ (-(p.coeff j).valuation * (l : ℤ) + 2 * (j : ℤ)) =
        (2 : ℝ) ^ (-(p.coeff k).valuation * (l : ℤ) + 2 * (k : ℤ)) := by
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul, zpow_mul,
        zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
      simpa using hpow
    have hexp := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpow'
    have hdvd2 : (l : ℤ) ∣ 2 * ((k : ℤ) - (j : ℤ)) :=
      ⟨-(p.coeff j).valuation - -(p.coeff k).valuation, by linarith⟩
    have hcop : IsCoprime (l : ℤ) 2 := ⟨1, -(g : ℤ), by dsimp only [l]; push_cast; ring⟩
    rcases hcop.dvd_of_dvd_mul_left hdvd2 with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have habs : (l : ℤ) ≤ |(k : ℤ) - (j : ℤ)| := by
        rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ l)]
        nlinarith [Int.one_le_abs hqne]
      have hlt : |(k : ℤ) - (j : ℤ)| < (l : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
    rw [hq0, mul_zero] at hq
    omega
  obtain ⟨k₀, hk₀S, hk₀max⟩ := Finset.exists_max_image S (fun k => ‖term k‖) hSne
  have hk₀_pos : 0 < ‖term k₀‖ := by
    dsimp only [term]
    rw [norm_mul, hi.norm_map_of_map_zero (map_zero ι), norm_pow]
    have h1 : 0 < ‖p.coeff k₀‖ := norm_pos_iff.2 (Finset.mem_filter.1 hk₀S).2
    have h2 : 0 < ‖θ‖ := by dsimp only [θ]; rw [norm_neg, norm_inv, norm_pow]; positivity
    exact mul_pos h1 (pow_pos h2 k₀)
  have hrest_lt : ‖∑ k ∈ S.erase k₀, term k‖ < ‖term k₀‖ := by
    refine norm_sum_lt_of_forall (S.erase k₀) term ‖term k₀‖ hk₀_pos fun k hk => ?_
    rcases Finset.mem_erase.1 hk with ⟨hne, hkS⟩
    exact lt_of_le_of_ne (hk₀max k hkS) (hdist k hkS k₀ hk₀S hne)
  rw [hsum, ← Finset.add_sum_erase S term hk₀S]
  have hnorm_eq : ‖term k₀ + ∑ k ∈ S.erase k₀, term k‖ = ‖term k₀‖ := by
    rw [norm_add_eq_max_of_norm_ne_norm (ne_of_gt hrest_lt), max_eq_left hrest_lt.le]
  exact norm_pos_iff.1 (by rw [hnorm_eq]; exact hk₀_pos)

lemma f_eval₂_eq_zero {K : Type} [NormedField K]
    {ι : Padic 2 →+* K} {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2) (h2K : (2 : K) ≠ 0) :
    (5 * (4 * (X : Polynomial (Padic 2)) ^ (2 * g + 1) + 1)).eval₂ ι (-(w ^ 2)⁻¹) = 0 := by
  have hf' : (5 : Polynomial (Padic 2)) * (4 * X ^ (2 * g + 1) + 1) =
      C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by simp only [map_ofNat]
  rw [hf', eval₂_mul, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_one, eval₂_X_pow,
    map_ofNat, map_ofNat]
  have hw2 : (-(w ^ 2)⁻¹) ^ (2 * g + 1) = -(4 : K)⁻¹ := by
    rw [neg_pow, Odd.neg_one_pow ⟨g, rfl⟩, inv_pow, ← pow_mul, mul_comm 2 (2 * g + 1),
      pow_mul, hw]
    norm_num
  rw [hw2]
  have h4ne : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2K h2K
  rw [mul_neg, mul_inv_cancel₀ h4ne, neg_add_cancel, mul_zero]

lemma f_dvd_of_eval₂_zero {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    (p : Polynomial (Padic 2)) (hp : p.eval₂ ι (-(w ^ 2)⁻¹) = 0) :
    (5 * (4 * (X : Polynomial (Padic 2)) ^ (2 * g + 1) + 1)) ∣ p := by
  set f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  have h2K : (2 : K) ≠ 0 := norm_pos_iff.mp (by
    have h := hi.norm_map_of_map_zero (map_zero ι) (2 : Padic 2)
    rw [map_ofNat, norm_two_padic] at h; rw [h]; norm_num)
  have h20ne : (20 : Padic 2) ≠ 0 := by
    rw [show (20 : Padic 2) = 4 * 5 by norm_num]
    exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_four_padic]; norm_num))
      (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num))
  let fm : Polynomial (Padic 2) := X ^ (2 * g + 1) + C (4 : Padic 2)⁻¹
  have hfm_monic : fm.Monic := monic_X_pow_add_C (4 : Padic 2)⁻¹ (by omega)
  have hfm_deg : fm.natDegree = 2 * g + 1 := natDegree_X_pow_add_C
  have hf_eq : f = C 20 * fm := by
    dsimp only [f, fm]
    have h4 : (4 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_four_padic]; norm_num)
    have h20_4 : C (20 : Padic 2) * C (4 : Padic 2)⁻¹ = C 5 := by
      rw [← map_mul]; congr 1
      calc (20 : Padic 2) * (4 : Padic 2)⁻¹ = 5 * (4 * (4 : Padic 2)⁻¹) := by ring
        _ = 5 := by rw [mul_inv_cancel₀ h4, mul_one]
    calc (5 : Polynomial (Padic 2)) * (4 * X ^ (2 * g + 1) + 1)
        = C 20 * X ^ (2 * g + 1) + C 5 := by simp only [map_ofNat]; ring
      _ = C 20 * X ^ (2 * g + 1) + C 20 * C (4 : Padic 2)⁻¹ := by rw [h20_4]
      _ = C 20 * (X ^ (2 * g + 1) + C (4 : Padic 2)⁻¹) := by ring
  set r := p %ₘ fm
  have hdm : r + fm * (p /ₘ fm) = p := modByMonic_add_div p fm
  have hfm_ev : fm.eval₂ ι (-(w ^ 2)⁻¹) = 0 := by
    have hfev : f.eval₂ ι (-(w ^ 2)⁻¹) = 0 := f_eval₂_eq_zero (ι := ι) hw h2K
    rw [hf_eq, eval₂_mul, eval₂_C] at hfev
    have h20K : ι 20 ≠ 0 := by
      have h := hi.norm_map_of_map_zero (map_zero ι) (20 : Padic 2)
      exact norm_pos_iff.mp (by rw [h]; exact norm_pos_iff.2 h20ne)
    exact (mul_eq_zero.1 hfev).resolve_left h20K
  have hr_ev : r.eval₂ ι (-(w ^ 2)⁻¹) = 0 := by
    have := congrArg (Polynomial.eval₂ ι (-(w ^ 2)⁻¹)) hdm
    rw [eval₂_add, eval₂_mul, hfm_ev, zero_mul, add_zero, hp] at this
    exact this
  have hfm_ne1 : fm ≠ 1 := by
    intro h1; have := congrArg Polynomial.natDegree h1; rw [hfm_deg, natDegree_one] at this; omega
  have hr_lt : r.natDegree < 2 * g + 1 := by
    rw [← hfm_deg]; exact natDegree_modByMonic_lt p hfm_monic hfm_ne1
  have hr0 : r = 0 := by
    by_contra hr_ne
    exact eval₂_ne_zero_of_deg_lt hi hw r hr_ne hr_lt hr_ev
  rw [hr0, zero_add] at hdm
  refine ⟨C (20 : Padic 2)⁻¹ * (p /ₘ fm), ?_⟩
  rw [hf_eq]
  calc p = fm * (p /ₘ fm) := hdm.symm
    _ = (C 20 * C (20 : Padic 2)⁻¹) * (fm * (p /ₘ fm)) := by
        rw [← map_mul, mul_inv_cancel₀ h20ne, map_one, one_mul]
    _ = C 20 * fm * (C (20 : Padic 2)⁻¹ * (p /ₘ fm)) := by ring

lemma isCoprime_f_of_deg_lt {K : Type} [NormedField K] [IsUltrametricDist K]
    {ι : Padic 2 →+* K} (hi : Isometry ι) {g : ℕ} {w : K} (hw : w ^ (2 * g + 1) = 2)
    {p : Polynomial (Padic 2)} (hp : p ≠ 0) (hd : p.natDegree < 2 * g + 1) :
    IsCoprime p (5 * (4 * (X : Polynomial (Padic 2)) ^ (2 * g + 1) + 1)) := by
  set f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set d := EuclideanDomain.gcd p f
  have hdp : d ∣ p := EuclideanDomain.gcd_dvd_left p f
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_right p f
  have hd_ne : d ≠ 0 := fun h0 => hp (zero_dvd_iff.1 (h0 ▸ hdp))
  have hd_le : d.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdp hp
  rcases hdf with ⟨q, hq⟩
  have h2K : (2 : K) ≠ 0 := norm_pos_iff.mp (by
    have h := hi.norm_map_of_map_zero (map_zero ι) (2 : Padic 2)
    rw [map_ofNat, norm_two_padic] at h; rw [h]; norm_num)
  have hfev : f.eval₂ ι (-(w ^ 2)⁻¹) = 0 := f_eval₂_eq_zero (ι := ι) hw h2K
  rw [hq, eval₂_mul] at hfev
  have hdev : d.eval₂ ι (-(w ^ 2)⁻¹) ≠ 0 := eval₂_ne_zero_of_deg_lt hi hw d hd_ne (by omega)
  have hqev : q.eval₂ ι (-(w ^ 2)⁻¹) = 0 := (mul_eq_zero.1 hfev).resolve_left hdev
  rcases f_dvd_of_eval₂_zero hi hw q hqev with ⟨r, hr⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have h5 := congrArg (fun P : Polynomial (Padic 2) => P.coeff 0) h0
    have hf' : f = C 20 * X ^ (2 * g + 1) + C 5 := by dsimp only [f]; simp only [map_ofNat]; ring
    have hne0 : (0 : ℕ) ≠ 2 * g + 1 := by omega
    rw [hf', coeff_add, coeff_C_mul, coeff_X_pow] at h5
    simp only [hne0, ite_false, mul_zero, zero_add, coeff_C_zero, coeff_zero] at h5
    exact norm_pos_iff.mp (by rw [norm_five_padic]; norm_num) h5
  have hdr1 : d * r = 1 := by
    have h1 : f * (d * r) = f * 1 := by
      rw [mul_one]
      calc f * (d * r) = d * (f * r) := by ring
        _ = d * q := by rw [← hr]
        _ = f := hq.symm
    exact mul_left_cancel₀ hf_ne h1
  exact isUnit_of_dvd_one ⟨r, hdr1.symm⟩

/-! ### Section 2: Fibonacci mod-2 basis, upgraded Hensel lift, and mod-4/mod-8 invariants -/

lemma sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma coeff_sum_monomial {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range n, Polynomial.monomial i (f i)).coeff k = if k < n then f k else 0 := by
  rw [sum_coeff]
  have hterm : ∀ i ∈ Finset.range n, (Polynomial.monomial i (f i)).coeff k = if i = k then f i else 0 := by
    intro i _
    have h := congrArg (fun g : ℕ →₀ R => g k) (Polynomial.coeff_monomial i (f i))
    exact h.trans Finsupp.single_apply
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

def fibPoly : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 1
  | n + 2 => X * fibPoly (n + 1) + fibPoly n

lemma zmod2_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext k; simp only [coeff_add, coeff_zero]
  have h : ∀ c : ZMod 2, c + c = 0 := by decide
  exact h (p.coeff k)

lemma zmod2_sq_add (p q : Polynomial (ZMod 2)) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h : (p + q) ^ 2 = p ^ 2 + q ^ 2 + (p * q + p * q) := by ring
  rw [h, zmod2_add_self, add_zero]

lemma fibPoly_cassini (n : ℕ) :
    (fibPoly (n + 1)) ^ 2 + X * fibPoly n * fibPoly (n + 1) + (fibPoly n) ^ 2 = 1 := by
  induction n with
  | zero => simp [fibPoly]
  | succ k ih =>
    change (X * fibPoly (k + 1) + fibPoly k) ^ 2 +
      X * fibPoly (k + 1) * (X * fibPoly (k + 1) + fibPoly k) + (fibPoly (k + 1)) ^ 2 = 1
    rw [zmod2_sq_add]
    have hrew :
        (X * fibPoly (k + 1)) ^ 2 + (fibPoly k) ^ 2 +
          X * fibPoly (k + 1) * (X * fibPoly (k + 1) + fibPoly k) + (fibPoly (k + 1)) ^ 2 =
        ((X * fibPoly (k + 1)) ^ 2 + (X * fibPoly (k + 1)) ^ 2) +
          ((fibPoly (k + 1)) ^ 2 + X * fibPoly k * fibPoly (k + 1) + (fibPoly k) ^ 2) := by ring
    rw [hrew, zmod2_add_self, zero_add, ih]

lemma fibPoly_monic_deg (n : ℕ) (hn : 1 ≤ n) :
    (fibPoly n).Monic ∧ (fibPoly n).natDegree = n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => refine ⟨monic_one, by simp [fibPoly]⟩
    | 2 =>
      change (X * (1 : Polynomial (ZMod 2)) + 0).Monic ∧
        (X * (1 : Polynomial (ZMod 2)) + 0).natDegree = 1
      simp [monic_X]
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have hmX : (X * fibPoly (k + 2)).Monic := monic_X.mul h1.1
      have hdX : (X * fibPoly (k + 2)).natDegree = k + 2 := by
        rw [monic_X.natDegree_mul h1.1, natDegree_X, h1.2]; omega
      have hlt : (fibPoly (k + 1)).natDegree < (X * fibPoly (k + 2)).natDegree := by
        rw [h0.2, hdX]; omega
      change (X * fibPoly (k + 2) + fibPoly (k + 1)).Monic ∧
        (X * fibPoly (k + 2) + fibPoly (k + 1)).natDegree = k + 2
      refine ⟨hmX.add_of_left (degree_lt_degree hlt), ?_⟩
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdX]

lemma fibPoly_subleading_zero (n : ℕ) (hn : 2 ≤ n) : (fibPoly n).coeff (n - 2) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      change (X * (1 : Polynomial (ZMod 2)) + 0).coeff 0 = 0
      simp
    | k + 3 =>
      change (X * fibPoly (k + 2) + fibPoly (k + 1)).coeff (k + 1) = 0
      rw [coeff_add, coeff_X_mul]
      have h1 : (fibPoly (k + 2)).coeff k = 0 := ih (k + 2) (by omega) (by omega)
      have h0 : (fibPoly (k + 1)).coeff (k + 1) = 0 := by
        have hd := (fibPoly_monic_deg (k + 1) (by omega)).2
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h0, add_zero]

lemma fibPoly_eval_zero (n : ℕ) : (fibPoly (n + 1)).eval 0 + (fibPoly n).eval 0 = 1 := by
  induction n with
  | zero => simp [fibPoly]
  | succ k ih =>
    change (X * fibPoly (k + 1) + fibPoly k).eval 0 + (fibPoly (k + 1)).eval 0 = 1
    simp only [eval_add, eval_mul, eval_X, zero_mul, zero_add]
    rw [add_comm]; exact ih

def A0 (g : ℕ) : Polynomial (ZMod 2) := fibPoly (g / 2 + 1) + fibPoly (g / 2)
def B0 (g : ℕ) : Polynomial (ZMod 2) := if Even g then fibPoly (g / 2) else fibPoly (g / 2 + 1)
def Q0 (g : ℕ) : Polynomial (ZMod 2) := (A0 g) ^ 2
def Rt0 (g : ℕ) : Polynomial (ZMod 2) := A0 g * B0 g
def R0 (g : ℕ) : Polynomial (ZMod 2) := 1 + X * Rt0 g

lemma A0_monic_deg (g : ℕ) : (A0 g).Monic ∧ (A0 g).natDegree = g / 2 := by
  dsimp only [A0]
  by_cases hm : g / 2 = 0
  · rw [hm]; simp [fibPoly, monic_one]
  · have h1 := fibPoly_monic_deg (g / 2 + 1) (by omega)
    have h0 := fibPoly_monic_deg (g / 2) (by omega)
    have hlt : (fibPoly (g / 2)).natDegree < (fibPoly (g / 2 + 1)).natDegree := by
      rw [h1.2, h0.2]; omega
    refine ⟨h1.1.add_of_left (degree_lt_degree hlt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1.2]; omega

lemma B0_monic_deg (g : ℕ) (hg : 1 ≤ g) :
    (B0 g).Monic ∧ (B0 g).natDegree = if Even g then g / 2 - 1 else g / 2 := by
  dsimp only [B0]
  split_ifs with he
  · rcases he with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    have hdiv : g / 2 = m := by omega
    rw [hdiv]; exact fibPoly_monic_deg m hm1
  · have h1 := fibPoly_monic_deg (g / 2 + 1) (by omega)
    exact ⟨h1.1, by omega⟩

lemma Q0_deg_le (g : ℕ) : (Q0 g).natDegree ≤ g := by
  have hA := A0_monic_deg g
  have hsq : (Q0 g).natDegree = 2 * (g / 2) := by
    dsimp only [Q0]; rw [hA.1.natDegree_pow, hA.2]
  omega

lemma Rt0_monic_deg (g : ℕ) (hg : 1 ≤ g) : (Rt0 g).Monic ∧ (Rt0 g).natDegree = g - 1 := by
  have hA := A0_monic_deg g
  have hB := B0_monic_deg g hg
  refine ⟨hA.1.mul hB.1, ?_⟩
  dsimp only [Rt0]
  rw [hA.1.natDegree_mul hB.1, hA.2, hB.2]
  by_cases he : Even g
  · simp only [he, ite_true]; rcases he with ⟨m, hm⟩; omega
  · simp only [he, ite_false]; rw [Nat.even_iff] at he; omega

lemma R0_monic_deg (g : ℕ) (hg : 1 ≤ g) : (R0 g).Monic ∧ (R0 g).natDegree = g := by
  have hRt := Rt0_monic_deg g hg
  have hmX : (X * Rt0 g).Monic := monic_X.mul hRt.1
  have hdX : (X * Rt0 g).natDegree = g := by
    rw [monic_X.natDegree_mul hRt.1, natDegree_X, hRt.2]; omega
  have hlt : (1 : Polynomial (ZMod 2)).natDegree < (X * Rt0 g).natDegree := by
    rw [natDegree_one, hdX]; omega
  dsimp only [R0]; rw [add_comm]
  refine ⟨hmX.add_of_left (degree_lt_degree hlt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdX]

lemma Rt0_subleading_odd (g : ℕ) (hg : 3 ≤ g) (hodd : ¬ Even g) :
    (Rt0 g).coeff (g - 2) = 1 := by
  have hmod : g % 2 = 1 := by rw [Nat.even_iff] at hodd; omega
  set m := g / 2
  have hm1 : 1 ≤ m := by omega
  have hgm : g - 2 = 2 * m - 1 := by omega
  have hB : B0 g = fibPoly (m + 1) := by dsimp only [B0, m]; simp only [hodd, ite_false]
  have hdegA : (A0 g).natDegree = m := (A0_monic_deg g).2
  have hdegB : (B0 g).natDegree = m := by rw [hB]; have := (fibPoly_monic_deg (m + 1) (by omega)).2; omega
  have hAm : (A0 g).coeff m = 1 := by rw [← hdegA]; exact (A0_monic_deg g).1.leadingCoeff
  have hBm : (B0 g).coeff m = 1 := by rw [← hdegB]; rw [hB]; exact (fibPoly_monic_deg (m + 1) (by omega)).1.leadingCoeff
  have hBm1 : (B0 g).coeff (m - 1) = 0 := by
    rw [hB]
    have hsub := fibPoly_subleading_zero (m + 1) (by omega)
    simpa [Nat.add_sub_cancel] using hsub
  have hAm1 : (A0 g).coeff (m - 1) = 1 := by
    dsimp only [A0]
    rw [coeff_add]
    have h1 : (fibPoly (m + 1)).coeff (m - 1) = 0 := by
      have hsub := fibPoly_subleading_zero (m + 1) (by omega)
      simpa [Nat.add_sub_cancel] using hsub
    have h0 : (fibPoly m).coeff (m - 1) = 1 := by
      have hmd := fibPoly_monic_deg m hm1
      rw [← hmd.2]; exact hmd.1.leadingCoeff
    rw [h1, h0, zero_add]
  dsimp only [Rt0]
  rw [hgm, coeff_mul]
  have hsplit : ∑ x ∈ Finset.antidiagonal (2 * m - 1), (A0 g).coeff x.1 * (B0 g).coeff x.2 =
      (A0 g).coeff m * (B0 g).coeff (m - 1) + (A0 g).coeff (m - 1) * (B0 g).coeff m := by
    have hsub : {(m, m - 1), (m - 1, m)} ⊆ Finset.antidiagonal (2 * m - 1) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_antidiagonal]
      rcases hp with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]
    · intro p hp hnot
      rw [Finset.mem_antidiagonal] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases h1 : m < p.1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · by_cases h2 : m < p.2
        · rw [coeff_eq_zero_of_natDegree_lt (p := B0 g) (by omega), mul_zero]
        · exfalso
          have hcase : (p.1 = m ∧ p.2 = m - 1) ∨ (p.1 = m - 1 ∧ p.2 = m) := by omega
          rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hnot.1 (Prod.ext ha hb)
          · exact hnot.2 (Prod.ext ha hb)
  rw [hsplit, hAm, hBm1, hAm1, hBm]
  norm_num

lemma A0_B0_id (g : ℕ) : (A0 g) ^ 2 + X * A0 g * B0 g + X * (B0 g) ^ 2 = 1 := by
  dsimp only [A0, B0]
  split_ifs
  · rw [zmod2_sq_add]
    have hrew :
        (fibPoly (g / 2 + 1)) ^ 2 + (fibPoly (g / 2)) ^ 2 +
          X * (fibPoly (g / 2 + 1) + fibPoly (g / 2)) * fibPoly (g / 2) +
          X * (fibPoly (g / 2)) ^ 2 =
        (X * (fibPoly (g / 2)) ^ 2 + X * (fibPoly (g / 2)) ^ 2) +
          ((fibPoly (g / 2 + 1)) ^ 2 + X * fibPoly (g / 2) * fibPoly (g / 2 + 1) +
            (fibPoly (g / 2)) ^ 2) := by ring
    rw [hrew, zmod2_add_self, zero_add, fibPoly_cassini]
  · rw [zmod2_sq_add]
    have hrew :
        (fibPoly (g / 2 + 1)) ^ 2 + (fibPoly (g / 2)) ^ 2 +
          X * (fibPoly (g / 2 + 1) + fibPoly (g / 2)) * fibPoly (g / 2 + 1) +
          X * (fibPoly (g / 2 + 1)) ^ 2 =
        (X * (fibPoly (g / 2 + 1)) ^ 2 + X * (fibPoly (g / 2 + 1)) ^ 2) +
          ((fibPoly (g / 2 + 1)) ^ 2 + X * fibPoly (g / 2) * fibPoly (g / 2 + 1) +
            (fibPoly (g / 2)) ^ 2) := by ring
    rw [hrew, zmod2_add_self, zero_add, fibPoly_cassini]

lemma mod2_init_eq (g : ℕ) : Q0 g * R0 g + X * (Rt0 g) ^ 2 + (Q0 g) ^ 2 = 0 := by
  dsimp only [Q0, R0, Rt0]
  have h1 : (A0 g) ^ 2 * (1 + X * (A0 g * B0 g)) + X * (A0 g * B0 g) ^ 2 + ((A0 g) ^ 2) ^ 2 =
      (A0 g) ^ 2 * (1 + ((A0 g) ^ 2 + X * A0 g * B0 g + X * (B0 g) ^ 2)) := by ring
  rw [h1, A0_B0_id g, zmod2_add_self, mul_zero]

lemma mod2_bezout (g : ℕ) : R0 g * R0 g + (X * (B0 g) ^ 2) * (X * Q0 g) = 1 := by
  dsimp only [R0, Rt0, Q0]
  have h1 : (1 + X * (A0 g * B0 g)) * (1 + X * (A0 g * B0 g)) =
      (1 + X * (A0 g * B0 g)) ^ 2 := by ring
  rw [h1, zmod2_sq_add, one_pow]
  have h2 : 1 + (X * (A0 g * B0 g)) ^ 2 + X * (B0 g) ^ 2 * (X * (A0 g) ^ 2) =
      1 + ((X * (A0 g * B0 g)) ^ 2 + (X * (A0 g * B0 g)) ^ 2) := by ring
  rw [h2, zmod2_add_self, add_zero]

lemma A0_eval_zero (g : ℕ) : (A0 g).eval 0 = 1 := by
  dsimp only [A0]; rw [eval_add, fibPoly_eval_zero]

def liftZ2 (p : Polynomial (ZMod 2)) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k ((p.coeff k).val : ℤ)

lemma liftZ2_coeff (p : Polynomial (ZMod 2)) (k : ℕ) :
    (liftZ2 p).coeff k = if k < p.natDegree + 1 then ((p.coeff k).val : ℤ) else 0 :=
  coeff_sum_monomial (p.natDegree + 1) (fun j => ((p.coeff j).val : ℤ)) k

lemma liftZ2_deg_le (p : Polynomial (ZMod 2)) : (liftZ2 p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZ2_coeff]
  simp only [show ¬ k < p.natDegree + 1 by omega, ite_false]

lemma liftZ2_monic_deg {p : Polynomial (ZMod 2)} (hp : p.Monic) :
    (liftZ2 p).Monic ∧ (liftZ2 p).natDegree = p.natDegree := by
  have hle := liftZ2_deg_le p
  have hlc : (liftZ2 p).coeff p.natDegree = 1 := by
    rw [liftZ2_coeff]
    have hlt : p.natDegree < p.natDegree + 1 := by omega
    simp only [hlt, ite_true]
    change ((p.leadingCoeff).val : ℤ) = 1
    rw [hp.leadingCoeff]; decide
  have hdeg : (liftZ2 p).natDegree = p.natDegree :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hlc]; decide))
  refine ⟨?_, hdeg⟩
  change (liftZ2 p).coeff (liftZ2 p).natDegree = 1
  rw [hdeg, hlc]

lemma map_liftZ2 (p : Polynomial (ZMod 2)) :
    (liftZ2 p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k; rw [coeff_map, liftZ2_coeff]
  by_cases hk : k < p.natDegree + 1
  · simp only [hk, ite_true, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [hk, ite_false, map_zero]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def divTwoPowMod2 (k : ℕ) (p : Polynomial ℤ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j ((p.coeff j / (2 : ℤ) ^ (k + 1)) : ZMod 2)

lemma divTwoPowMod2_coeff (k : ℕ) (p : Polynomial ℤ) (j : ℕ) :
    (divTwoPowMod2 k p).coeff j =
      if j < p.natDegree + 1 then ((p.coeff j / (2 : ℤ) ^ (k + 1)) : ZMod 2) else 0 :=
  coeff_sum_monomial (p.natDegree + 1) (fun i => ((p.coeff i / (2 : ℤ) ^ (k + 1)) : ZMod 2)) j

lemma divTwoPowMod2_deg_le (k : ℕ) (p : Polynomial ℤ) :
    (divTwoPowMod2 k p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [divTwoPowMod2_coeff]
  simp only [show ¬ j < p.natDegree + 1 by omega, ite_false]

def rhsPoly (g : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (2 * g + 1), Polynomial.monomial k ((Nat.choose (2 * g + 1) (k + 1) : ℕ) : ℤ)

lemma rhsPoly_coeff (g k : ℕ) :
    (rhsPoly g).coeff k =
      if k < 2 * g + 1 then ((Nat.choose (2 * g + 1) (k + 1) : ℕ) : ℤ) else 0 :=
  coeff_sum_monomial (2 * g + 1) (fun i => ((Nat.choose (2 * g + 1) (i + 1) : ℕ) : ℤ)) k

lemma rhsPoly_deg_le (g : ℕ) : (rhsPoly g).natDegree ≤ 2 * g := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rhsPoly_coeff]
  simp only [show ¬ k < 2 * g + 1 by omega, ite_false]

lemma X_mul_rhsPoly (g : ℕ) : X * rhsPoly g = (1 + X) ^ (2 * g + 1) - 1 := by
  rw [add_pow]
  have h1 : ∑ m ∈ Finset.range (2 * g + 1 + 1),
      (1 : Polynomial ℤ) ^ m * X ^ (2 * g + 1 - m) * ((2 * g + 1).choose m : Polynomial ℤ) =
      ∑ k ∈ Finset.range (2 * g + 1 + 1),
        Polynomial.monomial k ((Nat.choose (2 * g + 1) k : ℕ) : ℤ) := by
    rw [← Finset.sum_range_reflect (fun m =>
      (1 : Polynomial ℤ) ^ m * X ^ (2 * g + 1 - m) * ((2 * g + 1).choose m : Polynomial ℤ))
      (2 * g + 1 + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * g + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : 2 * g + 1 + 1 - 1 - k = 2 * g + 1 - k := by omega
    rw [hsub, one_pow, one_mul, Nat.sub_sub_self hk', Nat.choose_symm hk']
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, map_natCast]
  rw [h1, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, monomial_zero_left, map_one, add_sub_cancel_right]
  dsimp only [rhsPoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]; ring

def Etilde (g : ℕ) (ε : ℤ) (Q Rt : Polynomial ℤ) : Polynomial ℤ :=
  Q * (C (-5) + X * Rt) - C 10 * Rt + X * Rt ^ 2 + C ε * Q ^ 2 - C 20 * rhsPoly g

lemma Etilde_deg_le (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (Q Rt : Polynomial ℤ)
    (hQ : Q.natDegree ≤ g) (hRt : Rt.natDegree ≤ g - 1) :
    (Etilde g ε Q Rt).natDegree ≤ 2 * g := by
  dsimp only [Etilde]
  have h1 : (Q * (C (-5) + X * Rt)).natDegree ≤ 2 * g := by
    have hXRt : (X * Rt).natDegree ≤ g := (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
    have hR : (C (-5) + X * Rt).natDegree ≤ g := (natDegree_add_le _ _).trans (max_le (by simp) hXRt)
    exact (natDegree_mul_le).trans (by omega)
  have h2 : (C (10 : ℤ) * Rt).natDegree ≤ 2 * g := (natDegree_mul_le).trans (by simp; omega)
  have h3 : (X * Rt ^ 2).natDegree ≤ 2 * g :=
    (natDegree_mul_le).trans (by rw [natDegree_X]; have := natDegree_pow_le (p := Rt) (n := 2); omega)
  have h4 : (C ε * Q ^ 2).natDegree ≤ 2 * g :=
    (natDegree_mul_le).trans (by simp; have := natDegree_pow_le (p := Q) (n := 2); omega)
  have h5 : (C (20 : ℤ) * rhsPoly g).natDegree ≤ 2 * g :=
    (natDegree_mul_le).trans (by simp [rhsPoly_deg_le])
  refine (natDegree_sub_le _ _).trans (max_le ?_ h5)
  refine (natDegree_add_le _ _).trans (max_le ?_ h4)
  refine (natDegree_add_le _ _).trans (max_le ?_ h3)
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

lemma hensel_step_mod2 (g : ℕ) (hg : 1 ≤ g) (H : Polynomial (ZMod 2))
    (hH : H.natDegree ≤ 2 * g) :
    let dRt := (H * (X * (B0 g) ^ 2)) %ₘ R0 g
    let dQ := (H + X * Q0 g * dRt) /ₘ R0 g
    dRt.natDegree ≤ g - 1 ∧ dQ.natDegree ≤ g ∧ R0 g * dQ + X * Q0 g * dRt = H := by
  intro dRt dQ
  have hR := R0_monic_deg g hg
  have hR_ne1 : R0 g ≠ 1 := by
    intro h1; have hd := congrArg Polynomial.natDegree h1; rw [hR.2, natDegree_one] at hd; omega
  have hdRt_lt : dRt.natDegree < g := by rw [← hR.2]; exact natDegree_modByMonic_lt _ hR.1 hR_ne1
  have hdRt_le : dRt.natDegree ≤ g - 1 := by omega
  have hdvd_num : R0 g ∣ (H + X * Q0 g * dRt) := by
    have hdm1 : dRt + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g) = H * (X * (B0 g) ^ 2) :=
      modByMonic_add_div (H * (X * (B0 g) ^ 2)) (R0 g)
    have hdRt_eq : dRt = H * (X * (B0 g) ^ 2) + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g) := by
      have hadd := congrArg (fun p => p + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g)) hdm1
      rw [add_assoc, zmod2_add_self, add_zero] at hadd; exact hadd
    have hbez : (1 : Polynomial (ZMod 2)) + (X * (B0 g) ^ 2) * (X * Q0 g) = R0 g * R0 g := by
      have hb := mod2_bezout g
      have hadd := congrArg (fun p => p + (X * (B0 g) ^ 2) * (X * Q0 g)) hb
      rw [add_assoc, zmod2_add_self, add_zero] at hadd; exact hadd.symm
    rw [hdRt_eq]
    have hrew : H + X * Q0 g * (H * (X * (B0 g) ^ 2) + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g)) =
        H * (1 + (X * (B0 g) ^ 2) * (X * Q0 g)) +
          R0 g * (X * Q0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g)) := by ring
    rw [hrew, hbez]
    exact ⟨H * R0 g + X * Q0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g), by ring⟩
  have hrem_zero : (H + X * Q0 g * dRt) %ₘ R0 g = 0 := (modByMonic_eq_zero_iff_dvd hR.1).2 hdvd_num
  have hdiv : R0 g * dQ = H + X * Q0 g * dRt := by
    have hdm := modByMonic_add_div (H + X * Q0 g * dRt) (R0 g)
    rw [hrem_zero, zero_add] at hdm; exact hdm
  have heq : R0 g * dQ + X * Q0 g * dRt = H := by rw [hdiv, add_assoc, zmod2_add_self, add_zero]
  have hdQ_le : dQ.natDegree ≤ g := by
    by_cases hdQ0 : dQ = 0
    · simp [hdQ0]
    · have hprod_deg : (R0 g * dQ).natDegree = g + dQ.natDegree := by
        rw [hR.1.natDegree_mul' hdQ0, hR.2]
      have hrhs_deg : (H + X * Q0 g * dRt).natDegree ≤ 2 * g := by
        refine (natDegree_add_le _ _).trans (max_le hH ?_)
        have hQ := Q0_deg_le g
        have hXQ : (X * Q0 g).natDegree ≤ g + 1 := (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
        exact (natDegree_mul_le).trans (by omega)
      rw [← hdiv, hprod_deg] at hrhs_deg; omega
  exact ⟨hdRt_le, hdQ_le, heq⟩

lemma hensel_step_mod2_unique (g : ℕ) (hg : 1 ≤ g) {dQ₁ dQ₂ dRt₁ dRt₂ : Polynomial (ZMod 2)}
    (hdRt₁ : dRt₁.natDegree ≤ g - 1) (hdRt₂ : dRt₂.natDegree ≤ g - 1)
    (heq : R0 g * dQ₁ + X * Q0 g * dRt₁ = R0 g * dQ₂ + X * Q0 g * dRt₂) :
    dQ₁ = dQ₂ ∧ dRt₁ = dRt₂ := by
  have hR := R0_monic_deg g hg
  have hdiff : R0 g * (dQ₁ + dQ₂) + X * Q0 g * (dRt₁ + dRt₂) = 0 := by
    have h1 := congrArg (fun p => p + (R0 g * dQ₂ + X * Q0 g * dRt₂)) heq
    rw [zmod2_add_self] at h1
    have h2 : R0 g * dQ₁ + X * Q0 g * dRt₁ + (R0 g * dQ₂ + X * Q0 g * dRt₂) =
        R0 g * (dQ₁ + dQ₂) + X * Q0 g * (dRt₁ + dRt₂) := by ring
    rwa [h2] at h1
  have hdvd : R0 g ∣ (dRt₁ + dRt₂) := by
    have hmul : dRt₁ + dRt₂ = R0 g * (R0 g * (dRt₁ + dRt₂) + X * (B0 g) ^ 2 * (dQ₁ + dQ₂)) := by
      have hb := mod2_bezout g
      calc dRt₁ + dRt₂ = 1 * (dRt₁ + dRt₂) := (one_mul _).symm
        _ = (R0 g * R0 g + (X * (B0 g) ^ 2) * (X * Q0 g)) * (dRt₁ + dRt₂) := by rw [hb]
        _ = R0 g * R0 g * (dRt₁ + dRt₂) + X * (B0 g) ^ 2 * (X * Q0 g * (dRt₁ + dRt₂)) := by ring
        _ = R0 g * R0 g * (dRt₁ + dRt₂) + X * (B0 g) ^ 2 *
              (R0 g * (dQ₁ + dQ₂) + (R0 g * (dQ₁ + dQ₂) + X * Q0 g * (dRt₁ + dRt₂))) := by
            have hz : R0 g * (dQ₁ + dQ₂) + R0 g * (dQ₁ + dQ₂) = 0 := zmod2_add_self _
            linear_combination -X * (B0 g) ^ 2 * hz
        _ = R0 g * (R0 g * (dRt₁ + dRt₂) + X * (B0 g) ^ 2 * (dQ₁ + dQ₂)) := by
            rw [hdiff, add_zero]; ring
    exact ⟨_, hmul⟩
  have hdr0 : dRt₁ + dRt₂ = 0 := by
    by_contra hne
    rcases hdvd with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · exact hne (by rw [hq, hq0, mul_zero])
    · have hle : g + q.natDegree = (dRt₁ + dRt₂).natDegree := by
        rw [hq, hR.1.natDegree_mul' hq0, hR.2]
      have hdeg_sum : (dRt₁ + dRt₂).natDegree ≤ g - 1 :=
        (natDegree_add_le _ _).trans (max_le hdRt₁ hdRt₂)
      omega
  have hdq0 : dQ₁ + dQ₂ = 0 := by
    rw [hdr0, mul_zero, add_zero] at hdiff
    by_contra hne
    have hlc : (R0 g * (dQ₁ + dQ₂)).leadingCoeff = (dQ₁ + dQ₂).leadingCoeff := by
      rw [leadingCoeff_mul' (by rw [hR.1.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.2 hne),
        hR.1.leadingCoeff, one_mul]
    rw [hdiff, leadingCoeff_zero] at hlc
    exact leadingCoeff_ne_zero.2 hne hlc.symm
  constructor
  · have h1 := congrArg (fun p => p + dQ₂) hdq0
    rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1; exact h1
  · have h1 := congrArg (fun p => p + dRt₂) hdr0
    rw [add_assoc, zmod2_add_self, add_zero, zero_add] at h1; exact h1

/-- Upgraded Hensel sequence starting at exact `(A_Z^2, A_Z * B_Z)`. -/
def henselSeq (g : ℕ) (ε : ℤ) : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => ((liftZ2 (A0 g)) ^ 2, liftZ2 (A0 g) * liftZ2 (B0 g))
  | k + 1 =>
    let (Qk, Rtk) := henselSeq g ε k
    let E := Etilde g ε Qk Rtk
    let H := divTwoPowMod2 k E
    let dRt := (H * (X * (B0 g) ^ 2)) %ₘ R0 g
    let dQ := (H + X * Q0 g * dRt) /ₘ R0 g
    (Qk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dQ, Rtk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dRt)

lemma poly_div_two_pow_map {p : Polynomial ℤ} {k : ℕ}
    (hdvd : ∀ j, (2 : ℤ) ^ (k + 1) ∣ p.coeff j) :
    ∃ q : Polynomial ℤ, p = C ((2 : ℤ) ^ (k + 1)) * q ∧
      q.map (Int.castRingHom (ZMod 2)) = divTwoPowMod2 k p := by
  let q : Polynomial ℤ := ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial j (p.coeff j / (2 : ℤ) ^ (k + 1))
  refine ⟨q, ?_, ?_⟩
  · ext j; rw [coeff_C_mul]
    have hqc : q.coeff j = if j < p.natDegree + 1 then p.coeff j / (2 : ℤ) ^ (k + 1) else 0 :=
      coeff_sum_monomial (p.natDegree + 1) (fun i => p.coeff i / (2 : ℤ) ^ (k + 1)) j
    rw [hqc]; split_ifs with hj
    · exact (Int.mul_ediv_cancel' (hdvd j)).symm
    · rw [mul_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  · ext j; rw [coeff_map, divTwoPowMod2_coeff]
    have hqc : q.coeff j = if j < p.natDegree + 1 then p.coeff j / (2 : ℤ) ^ (k + 1) else 0 :=
      coeff_sum_monomial (p.natDegree + 1) (fun i => p.coeff i / (2 : ℤ) ^ (k + 1)) j
    rw [hqc]; split_ifs with hj
    · rfl
    · simp

lemma henselSeq_invariants (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    let (Qk, Rtk) := henselSeq g ε k
    Qk.natDegree ≤ g ∧ Rtk.natDegree ≤ g - 1 ∧
    Qk.map (Int.castRingHom (ZMod 2)) = Q0 g ∧
    Rtk.map (Int.castRingHom (ZMod 2)) = Rt0 g ∧
    ∀ j, (2 : ℤ) ^ (k + 1) ∣ (Etilde g ε Qk Rtk).coeff j := by
  induction k with
  | zero =>
    dsimp only [henselSeq]
    have hA := A0_monic_deg g
    have hB := B0_monic_deg g hg
    have hAZ := liftZ2_monic_deg hA.1
    have hBZ := liftZ2_monic_deg hB.1
    have hQdeg : ((liftZ2 (A0 g)) ^ 2).natDegree ≤ g := by
      have := natDegree_pow_le (p := liftZ2 (A0 g)) (n := 2); rw [hAZ.2, hA.2] at this; omega
    have hRtdeg : (liftZ2 (A0 g) * liftZ2 (B0 g)).natDegree ≤ g - 1 := by
      have h1 := (natDegree_mul_le (p := liftZ2 (A0 g)) (q := liftZ2 (B0 g)))
      rw [hAZ.2, hBZ.2, hA.2, hB.2] at h1
      by_cases he : Even g
      · simp only [he, ite_true] at h1; rcases he with ⟨m, hm⟩; omega
      · simp only [he, ite_false] at h1; rw [Nat.even_iff] at he; omega
    have hQmod : ((liftZ2 (A0 g)) ^ 2).map (Int.castRingHom (ZMod 2)) = Q0 g := by
      rw [Polynomial.map_pow, map_liftZ2]; rfl
    have hRtmod : (liftZ2 (A0 g) * liftZ2 (B0 g)).map (Int.castRingHom (ZMod 2)) = Rt0 g := by
      rw [Polynomial.map_mul, map_liftZ2, map_liftZ2]; rfl
    refine ⟨hQdeg, hRtdeg, hQmod, hRtmod, ?_⟩
    intro j
    rw [pow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : (Etilde g ε ((liftZ2 (A0 g)) ^ 2) (liftZ2 (A0 g) * liftZ2 (B0 g))).map
        (Int.castRingHom (ZMod 2)) = 0 := by
      dsimp only [Etilde]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_liftZ2]
      have hm5 : Int.castRingHom (ZMod 2) (-5) = 1 := by decide
      have hm10 : Int.castRingHom (ZMod 2) 10 = 0 := by decide
      have hm20 : Int.castRingHom (ZMod 2) 20 = 0 := by decide
      have hmε : Int.castRingHom (ZMod 2) ε = 1 := by rcases hε with rfl | rfl <;> decide
      rw [hm5, hm10, hm20, hmε, map_one, map_zero, zero_mul, sub_zero, one_mul, zero_mul, sub_zero]
      exact mod2_init_eq g
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hmap
    simpa [coeff_map] using hc
  | succ k ih =>
    rcases ih with ⟨hQk_deg, hRtk_deg, hQk_mod, hRtk_mod, hEk_dvd⟩
    dsimp only [henselSeq]
    set Qk := (henselSeq g ε k).1
    set Rtk := (henselSeq g ε k).2
    set E := Etilde g ε Qk Rtk
    set H := divTwoPowMod2 k E
    set dRt := (H * (X * (B0 g) ^ 2)) %ₘ R0 g
    set dQ := (H + X * Q0 g * dRt) /ₘ R0 g
    have hH_deg : H.natDegree ≤ 2 * g :=
      (divTwoPowMod2_deg_le k E).trans (Etilde_deg_le g hg ε Qk Rtk hQk_deg hRtk_deg)
    obtain ⟨hdRt_deg, hdQ_deg, hlin_eq⟩ := hensel_step_mod2 g hg H hH_deg
    have hpow_mod : Int.castRingHom (ZMod 2) ((2 : ℤ) ^ (k + 1)) = 0 := by
      rw [map_pow, show Int.castRingHom (ZMod 2) 2 = 0 by decide, zero_pow (by omega)]
    have hQ_next_deg : (Qk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dQ).natDegree ≤ g :=
      (natDegree_add_le _ _).trans (max_le hQk_deg
        ((natDegree_mul_le).trans (by simp; exact (liftZ2_deg_le dQ).trans hdQ_deg)))
    have hRt_next_deg : (Rtk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dRt).natDegree ≤ g - 1 :=
      (natDegree_add_le _ _).trans (max_le hRtk_deg
        ((natDegree_mul_le).trans (by simp; exact (liftZ2_deg_le dRt).trans hdRt_deg)))
    have hQ_next_mod :
        (Qk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dQ).map (Int.castRingHom (ZMod 2)) = Q0 g := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpow_mod, map_zero, zero_mul, add_zero, hQk_mod]
    have hRt_next_mod :
        (Rtk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dRt).map (Int.castRingHom (ZMod 2)) = Rt0 g := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpow_mod, map_zero, zero_mul, add_zero, hRtk_mod]
    refine ⟨hQ_next_deg, hRt_next_deg, hQ_next_mod, hRt_next_mod, ?_⟩
    obtain ⟨qE, hqE_eq, hqE_mod⟩ := poly_div_two_pow_map hEk_dvd
    set dqZ := liftZ2 dQ
    set drZ := liftZ2 dRt
    set p2 : Polynomial ℤ := C ((2 : ℤ) ^ (k + 1))
    set W : Polynomial ℤ :=
      qE + (C (-5) + X * Rtk) * dqZ + (X * Qk) * drZ +
        C 2 * (C ε * Qk * dqZ - C 5 * drZ + X * Rtk * drZ) +
        p2 * (X * dqZ * drZ + X * drZ ^ 2 + C ε * dqZ ^ 2)
    have hexpand : Etilde g ε (Qk + p2 * dqZ) (Rtk + p2 * drZ) = p2 * W := by
      have hC10 : (C (10 : ℤ) : Polynomial ℤ) = C 2 * C 5 := by rw [← map_mul]; norm_num
      have hC2 : (C (2 : ℤ) : Polynomial ℤ) = 2 := map_ofNat C 2
      have hE_def : Qk * (C (-5) + X * Rtk) - C 10 * Rtk + X * Rtk ^ 2 + C ε * Qk ^ 2 -
          C 20 * rhsPoly g = p2 * qE := hqE_eq
      dsimp only [Etilde, W]; rw [hC10, hC2] at hE_def ⊢; linear_combination hE_def
    have hW_mod : W.map (Int.castRingHom (ZMod 2)) = 0 := by
      have hm5 : Int.castRingHom (ZMod 2) (-5) = 1 := by decide
      have hm2 : Int.castRingHom (ZMod 2) 2 = 0 := by decide
      have hmap_p2 : p2.map (Int.castRingHom (ZMod 2)) = 0 := by
        dsimp only [p2]; rw [Polynomial.map_C, hpow_mod, map_zero]
      have hmap_C2 : (C (2 : ℤ)).map (Int.castRingHom (ZMod 2)) = 0 := by
        rw [Polynomial.map_C, hm2, map_zero]
      have hmap_Rtk : (C (-5) + X * Rtk).map (Int.castRingHom (ZMod 2)) = R0 g := by
        rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, hm5,
          map_one, hRtk_mod]; rfl
      have hmap_XQk : (X * Qk).map (Int.castRingHom (ZMod 2)) = X * Q0 g := by
        rw [Polynomial.map_mul, Polynomial.map_X, hQk_mod]
      dsimp only [W]
      rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_add, Polynomial.map_add,
        Polynomial.map_mul (p := p2), Polynomial.map_mul (p := C (2 : ℤ)),
        Polynomial.map_mul (p := C (-5) + X * Rtk), Polynomial.map_mul (p := X * Qk),
        hmap_p2, hmap_C2, zero_mul, zero_mul, add_zero, add_zero,
        hqE_mod, hmap_Rtk, hmap_XQk, map_liftZ2, map_liftZ2]
      rw [add_assoc, hlin_eq, zmod2_add_self]
    intro j; rw [hexpand]
    have h2dvd : (2 : ℤ) ∣ W.coeff j := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hW_mod
      simpa [coeff_map] using hc
    rcases h2dvd with ⟨c, hc⟩
    dsimp only [p2]; rw [coeff_C_mul, hc]; refine ⟨c, by ring⟩

/-- Exact formula for the first Hensel correction `dQ₀` at `k = 0`. -/
lemma henselSeq_step1_Q_mod4 (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    let AZ := liftZ2 (A0 g)
    let BZ := liftZ2 (B0 g)
    ∀ j, (4 : ℤ) ∣ ((henselSeq g ε 1).1 - (C (2 - ε) * AZ ^ 2 + C 2 * AZ * BZ)).coeff j := by
  intro AZ BZ
  set E0 := Etilde g ε (AZ ^ 2) (AZ * BZ)
  set H0 := divTwoPowMod2 0 E0
  set dRt0 := (H0 * (X * (B0 g) ^ 2)) %ₘ R0 g
  set dQ0 := (H0 + X * Q0 g * dRt0) /ₘ R0 g
  have hinv0 := henselSeq_invariants g hg ε hε 0
  have hH0_deg : H0.natDegree ≤ 2 * g :=
    (divTwoPowMod2_deg_le 0 E0).trans (Etilde_deg_le g hg ε _ _ hinv0.1 hinv0.2.1)
  obtain ⟨hdRt0_deg, _, hlin0⟩ := hensel_step_mod2 g hg H0 hH0_deg
  -- Construct W = (AZ^2 + X * AZ * BZ + X * BZ^2 - 1) / 2 and show X ∣ W
  set S : Polynomial ℤ := AZ ^ 2 + X * AZ * BZ + X * BZ ^ 2 - 1
  have hS_mod2 : S.map (Int.castRingHom (ZMod 2)) = 0 := by
    dsimp only [S, AZ, BZ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, map_liftZ2]
    rw [A0_B0_id g, sub_self]
  have hS_dvd2 : ∀ j, (2 : ℤ) ^ (0 + 1) ∣ S.coeff j := by
    intro j
    rw [pow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hS_mod2
    simpa [coeff_map] using hc
  obtain ⟨W, hW_eq, _⟩ := poly_div_two_pow_map hS_dvd2
  have hS_deg : S.natDegree ≤ g := by
    have hA := A0_monic_deg g
    have hB := B0_monic_deg g hg
    have hAZd := (liftZ2_monic_deg hA.1).2
    have hBZd := (liftZ2_monic_deg hB.1).2
    have h1 : (AZ ^ 2).natDegree ≤ g := by
      have := natDegree_pow_le (p := AZ) (n := 2); rw [hAZd, hA.2] at this; omega
    have h2 : (X * AZ * BZ).natDegree ≤ g := by
      have h2a := (natDegree_mul_le (p := X * AZ) (q := BZ)).trans
        (Nat.add_le_add_right ((natDegree_mul_le (p := X) (q := AZ)).trans (by rw [natDegree_X, hAZd, hA.2])) _)
      rw [hBZd, hB.2] at h2a
      by_cases he : Even g
      · simp only [he, ite_true] at h2a; rcases he with ⟨m, hm⟩; omega
      · simp only [he, ite_false] at h2a; rw [Nat.even_iff] at he; omega
    have h3 : (X * BZ ^ 2).natDegree ≤ g := by
      dsimp only [BZ]
      have h3a : (X * (liftZ2 (B0 g)) ^ 2).natDegree ≤ 1 + 2 * (liftZ2 (B0 g)).natDegree := by
        have h1' := natDegree_mul_le (p := X) (q := (liftZ2 (B0 g)) ^ 2)
        rw [natDegree_X] at h1'
        have h2' := natDegree_pow_le (p := liftZ2 (B0 g)) (n := 2)
        omega
      rw [hBZd, hB.2] at h3a
      by_cases he : Even g
      · simp only [he, ite_true] at h3a; rcases he with ⟨m, hm⟩; omega
      · simp only [he, ite_false] at h3a; rw [Nat.even_iff] at he; omega
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
  have hW_deg : W.natDegree ≤ g := by
    have hC2 : (C ((2 : ℤ) ^ (0 + 1)) : Polynomial ℤ) ≠ 0 := by simp
    have : S.natDegree = W.natDegree := by
      rw [hW_eq, natDegree_C_mul (by decide : (2 : ℤ) ^ (0 + 1) ≠ 0)]
    omega
  have hW0 : W.coeff 0 = 0 := by
    have hAZ0 : AZ.coeff 0 = 1 := by
      rw [liftZ2_coeff]
      have h0 : 0 < (A0 g).natDegree + 1 := by omega
      simp only [h0, ite_true]
      have : (A0 g).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; exact A0_eval_zero g
      rw [this]; decide
    have hS0 : S.coeff 0 = 0 := by
      dsimp only [S]
      rw [coeff_sub, coeff_add, coeff_add, sq, mul_coeff_zero, mul_assoc, coeff_X_mul_zero,
        coeff_X_mul_zero, coeff_one, hAZ0]
      simp
    have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hW_eq
    rw [hS0, coeff_C_mul] at hc0
    omega
  have hX_dvd_W : X ∣ W := by
    rw [show (X : Polynomial ℤ) = X - C 0 by simp, dvd_iff_isRoot, IsRoot.def,
      ← coeff_zero_eq_eval_zero, hW0]
  rcases hX_dvd_W with ⟨W1, hW1⟩
  have hW1_deg : W1.natDegree ≤ g - 1 := by
    by_cases h0 : W1 = 0
    · simp [h0]
    · have : W.natDegree = 1 + W1.natDegree := by
        rw [hW1, monic_X.natDegree_mul' h0, natDegree_X]
      omega
  -- Compute E0 = 2 * (...) and identify H0 mod 2
  have hE0_eq : E0 = C 2 * (AZ ^ 2 * (C (-2) + C ((ε - 1) / 2) * AZ ^ 2 + X * W1) -
      C 5 * AZ * BZ - C 10 * rhsPoly g) := by
    have hS2 : X * AZ * BZ + X * BZ ^ 2 = 1 - AZ ^ 2 + C 2 * (X * W1) := by
      have h1 : S = C 2 * (X * W1) := by simpa [pow_one, hW1] using hW_eq
      dsimp only [S] at h1
      linear_combination h1
    have hε_id : (C (ε : ℤ) : Polynomial ℤ) - 1 = C 2 * C ((ε - 1) / 2) := by
      rw [← C.map_one, ← map_sub, ← map_mul]
      congr 1; rcases hε with rfl | rfl <;> decide
    have hC10 : (C (10 : ℤ) : Polynomial ℤ) = C 2 * C 5 := by rw [← map_mul]; norm_num
    have hC20 : (C (20 : ℤ) : Polynomial ℤ) = C 2 * C 10 := by rw [← map_mul]; norm_num
    have hC5 : (C (-5 : ℤ) : Polynomial ℤ) = C 2 * C (-2) - 1 := by
      rw [← map_mul, ← C.map_one, ← map_sub]; norm_num
    dsimp only [E0, Etilde]
    have hfac : AZ ^ 2 * (C (-5) + X * (AZ * BZ)) + X * (AZ * BZ) ^ 2 + C ε * (AZ ^ 2) ^ 2 =
        AZ ^ 2 * (C (-5) + (X * AZ * BZ + X * BZ ^ 2) + C ε * AZ ^ 2) := by ring
    rw [show AZ ^ 2 * (C (-5) + X * (AZ * BZ)) - C 10 * (AZ * BZ) + X * (AZ * BZ) ^ 2 +
        C ε * (AZ ^ 2) ^ 2 - C 20 * rhsPoly g =
        (AZ ^ 2 * (C (-5) + X * (AZ * BZ)) + X * (AZ * BZ) ^ 2 + C ε * (AZ ^ 2) ^ 2) -
        C 10 * (AZ * BZ) - C 20 * rhsPoly g by ring, hfac, hS2]
    linear_combination (AZ ^ 2) ^ 2 * hε_id + AZ ^ 2 * hC5 - (AZ * BZ) * hC10 - rhsPoly g * hC20
  obtain ⟨qE0, hqE0_eq, hqE0_mod⟩ := poly_div_two_pow_map hinv0.2.2.2.2
  have hqE0_val : qE0 = AZ ^ 2 * (C (-2) + C ((ε - 1) / 2) * AZ ^ 2 + X * W1) -
      C 5 * AZ * BZ - C 10 * rhsPoly g := by
    apply mul_left_cancel₀ (C_ne_zero.2 (by decide : (2 : ℤ) ≠ 0))
    simpa [pow_one] using hqE0_eq.symm.trans hE0_eq
  set W1m : Polynomial (ZMod 2) := W1.map (Int.castRingHom (ZMod 2))
  have hW1m_deg : W1m.natDegree ≤ g - 1 := natDegree_map_le.trans hW1_deg
  have hB0_sq_deg : ((B0 g) ^ 2).natDegree ≤ g - 1 := by
    have hB := B0_monic_deg g hg
    have := natDegree_pow_le (p := B0 g) (n := 2)
    rw [hB.2] at this
    by_cases he : Even g
    · simp only [he, ite_true] at this; rcases he with ⟨m, hm⟩; omega
    · simp only [he, ite_false] at this; rw [Nat.even_iff] at he; omega
  have hH0_val : H0 = Rt0 g + X * Q0 g * W1m + (if ε = 1 then 0 else (A0 g) ^ 4) := by
    dsimp only [H0, E0, AZ, BZ]
    rw [← hqE0_mod, hqE0_val]
    have hm2 : Int.castRingHom (ZMod 2) (-2) = 0 := by decide
    have hm5 : Int.castRingHom (ZMod 2) 5 = 1 := by decide
    have hm10 : Int.castRingHom (ZMod 2) 10 = 0 := by decide
    have hmε : Int.castRingHom (ZMod 2) ((ε - 1) / 2) = if ε = 1 then 0 else 1 := by
      rcases hε with rfl | rfl <;> decide
    have hsub_eq_add : ∀ a b : Polynomial (ZMod 2), a - b = a + b := by
      intro a b
      have := congrArg (fun p => p - b) (zmod2_add_self b)
      have hnb : -b = b := by linear_combination -this
      rw [sub_eq_add_neg, hnb]
    dsimp only [AZ, BZ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_liftZ2, hm2, hm5, hm10, hmε,
      map_zero, map_one, zero_add, zero_mul, one_mul, sub_zero]
    rw [hsub_eq_add]
    dsimp only [Rt0, Q0, W1m]
    split_ifs <;> simp <;> ring
  have hcand_dQ : dQ0 = Rt0 g + (if ε = 1 then 0 else Q0 g) := by
    have h1 : R0 g * Rt0 g + X * Q0 g * (B0 g) ^ 2 = Rt0 g := by
      dsimp only [R0, Rt0, Q0]
      have : (1 + X * (A0 g * B0 g)) * (A0 g * B0 g) + X * (A0 g) ^ 2 * (B0 g) ^ 2 =
          A0 g * B0 g + (X * (A0 g) ^ 2 * (B0 g) ^ 2 + X * (A0 g) ^ 2 * (B0 g) ^ 2) := by ring
      rw [this, zmod2_add_self, add_zero]
    have h2 : R0 g * Q0 g + X * Q0 g * (B0 g) ^ 2 = (A0 g) ^ 4 := by
      have hid := congrArg (fun p => (A0 g) ^ 2 * p) (A0_B0_id g)
      dsimp only [R0, Rt0, Q0]
      have h2A : (A0 g) ^ 2 + (A0 g) ^ 2 = 0 := zmod2_add_self _
      have hlhs : (A0 g) ^ 2 * ((A0 g) ^ 2 + X * A0 g * B0 g + X * (B0 g) ^ 2) =
          (A0 g) ^ 4 + (1 + X * (A0 g * B0 g)) * (A0 g) ^ 2 + X * (A0 g) ^ 2 * (B0 g) ^ 2 + (A0 g) ^ 2 := by
        linear_combination -h2A
      rw [hlhs, mul_one] at hid
      have hadd := congrArg (fun p => p + (A0 g) ^ 2 + (A0 g) ^ 4) hid
      have hrew1 : (A0 g) ^ 4 + (1 + X * (A0 g * B0 g)) * (A0 g) ^ 2 + X * (A0 g) ^ 2 * (B0 g) ^ 2 +
          (A0 g) ^ 2 + (A0 g) ^ 2 + (A0 g) ^ 4 =
          (1 + X * (A0 g * B0 g)) * (A0 g) ^ 2 + X * (A0 g) ^ 2 * (B0 g) ^ 2 +
            ((A0 g) ^ 2 + (A0 g) ^ 2) + ((A0 g) ^ 4 + (A0 g) ^ 4) := by ring
      have hrew2 : (A0 g) ^ 2 + (A0 g) ^ 2 + (A0 g) ^ 4 = ((A0 g) ^ 2 + (A0 g) ^ 2) + (A0 g) ^ 4 := by ring
      rw [hrew1, hrew2, zmod2_add_self, zmod2_add_self, add_zero, add_zero, zero_add] at hadd
      exact hadd
    set dQ_cand : Polynomial (ZMod 2) := Rt0 g + (if ε = 1 then 0 else Q0 g)
    set dRt_cand : Polynomial (ZMod 2) := W1m + (if ε = 1 then (B0 g) ^ 2 else 0)
    have hdRt_cand_deg : dRt_cand.natDegree ≤ g - 1 := by
      refine (natDegree_add_le _ _).trans (max_le hW1m_deg ?_)
      split_ifs
      · exact hB0_sq_deg
      · simp
    have hcand_eq : R0 g * dQ_cand + X * Q0 g * dRt_cand = H0 := by
      rw [hH0_val]
      dsimp only [dQ_cand, dRt_cand]
      split_ifs
      · rw [add_zero]
        calc R0 g * Rt0 g + X * Q0 g * (W1m + (B0 g) ^ 2)
            = (R0 g * Rt0 g + X * Q0 g * (B0 g) ^ 2) + X * Q0 g * W1m := by ring
          _ = Rt0 g + X * Q0 g * W1m + 0 := by rw [h1, add_zero]
      · rw [add_zero]
        have h12 : R0 g * (Rt0 g + Q0 g) = Rt0 g + (A0 g) ^ 4 := by
          have := congrArg₂ (· + ·) h1 h2
          have hrew : R0 g * Rt0 g + X * Q0 g * (B0 g) ^ 2 + (R0 g * Q0 g + X * Q0 g * (B0 g) ^ 2) =
              R0 g * (Rt0 g + Q0 g) + (X * Q0 g * (B0 g) ^ 2 + X * Q0 g * (B0 g) ^ 2) := by ring
          rw [hrew, zmod2_add_self, add_zero] at this
          exact this
        rw [h12]; ring
    exact (hensel_step_mod2_unique g hg hdRt0_deg hdRt_cand_deg (hlin0.trans hcand_eq.symm)).1
  -- Conclude 4 ∣ ((henselSeq g ε 1).1 - (C (2 - ε) * AZ ^ 2 + C 2 * AZ * BZ))
  intro j
  change (4 : ℤ) ∣ ((AZ ^ 2 + C ((2 : ℤ) ^ 1) * liftZ2 dQ0) -
      (C (2 - ε) * AZ ^ 2 + C 2 * AZ * BZ)).coeff j
  have hdiff_eq : (AZ ^ 2 + C ((2 : ℤ) ^ 1) * liftZ2 dQ0) - (C (2 - ε) * AZ ^ 2 + C 2 * AZ * BZ) =
      C 2 * (liftZ2 dQ0 - AZ * BZ - C ((1 - ε) / 2) * AZ ^ 2) := by
    have h1 : (1 : Polynomial ℤ) - C (2 - ε) = -(C 2 * C ((1 - ε) / 2)) := by
      rw [← C.map_one, ← map_sub, ← map_mul, ← map_neg]; congr 1; rcases hε with rfl | rfl <;> decide
    rw [pow_one]
    linear_combination AZ ^ 2 * h1
  rw [hdiff_eq, coeff_C_mul]
  have h2dvd : (2 : ℤ) ∣ (liftZ2 dQ0 - AZ * BZ - C ((1 - ε) / 2) * AZ ^ 2).coeff j := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : (liftZ2 dQ0 - AZ * BZ - C ((1 - ε) / 2) * AZ ^ 2).map (Int.castRingHom (ZMod 2)) = 0 := by
      dsimp only [AZ, BZ]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        map_liftZ2]
      have hm : Int.castRingHom (ZMod 2) ((1 - ε) / 2) = if ε = 1 then 0 else 1 := by
        rcases hε with rfl | rfl <;> decide
      rw [hcand_dQ, hm]
      have hsub_eq_add : ∀ a b : Polynomial (ZMod 2), a - b = a + b := by
        intro a b
        have := congrArg (fun p => p - b) (zmod2_add_self b)
        have hnb : -b = b := by linear_combination -this
        rw [sub_eq_add_neg, hnb]
      rw [hsub_eq_add, hsub_eq_add]
      dsimp only [Rt0, Q0]
      split_ifs
      · simp only [add_zero, map_zero, zero_mul, zmod2_add_self]
      · simp only [map_one, one_mul]
        have : A0 g * B0 g + (A0 g) ^ 2 + A0 g * B0 g + (A0 g) ^ 2 =
            (A0 g * B0 g + A0 g * B0 g) + ((A0 g) ^ 2 + (A0 g) ^ 2) := by ring
        rw [this, zmod2_add_self, zmod2_add_self, add_zero]
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hmap
    rw [coeff_map, coeff_zero] at hc
    exact hc
  rcases h2dvd with ⟨c, hc⟩
  exact ⟨c, by rw [hc]; ring⟩

private lemma henselSeq_step_diff_norm (g : ℕ) (ε : ℤ) (k j : ℕ) :
    ‖(((henselSeq g ε (k + 1)).1.coeff j : Padic 2) - ((henselSeq g ε k).1.coeff j : Padic 2))‖ ≤
      ((1 : ℝ) / 2) ^ (k + 1) ∧
    ‖(((henselSeq g ε (k + 1)).2.coeff j : Padic 2) - ((henselSeq g ε k).2.coeff j : Padic 2))‖ ≤
      ((1 : ℝ) / 2) ^ (k + 1) := by
  dsimp only [henselSeq]
  constructor
  · rw [coeff_add, coeff_C_mul, Int.cast_add, add_sub_cancel_left, Int.cast_mul, norm_mul,
      norm_two_pow_int_padic]
    calc ((1 : ℝ) / 2) ^ (k + 1) * ‖((liftZ2 _).coeff j : Padic 2)‖
        ≤ ((1 : ℝ) / 2) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (norm_int_le_one _) (by positivity)
      _ = ((1 : ℝ) / 2) ^ (k + 1) := mul_one _
  · rw [coeff_add, coeff_C_mul, Int.cast_add, add_sub_cancel_left, Int.cast_mul, norm_mul,
      norm_two_pow_int_padic]
    calc ((1 : ℝ) / 2) ^ (k + 1) * ‖((liftZ2 _).coeff j : Padic 2)‖
        ≤ ((1 : ℝ) / 2) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (norm_int_le_one _) (by positivity)
      _ = ((1 : ℝ) / 2) ^ (k + 1) := mul_one _

private lemma cauchy_limit_of_step_half (s : ℕ → Padic 2)
    (hs : ∀ k, ‖s (k + 1) - s k‖ ≤ ((1 : ℝ) / 2) ^ (k + 1)) :
    ∃ a : Padic 2, Tendsto s atTop (nhds a) ∧ ‖a - s 0‖ ≤ (1 : ℝ) / 2 ∧
      ‖a - s 1‖ ≤ (1 : ℝ) / 4 ∧ ((∀ k, ‖s k‖ ≤ 1) → ‖a‖ ≤ 1) := by
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_geometric ((1 : ℝ) / 2) ((1 : ℝ) / 2) (by norm_num) ?_
    intro n; rw [dist_comm, dist_eq_norm]
    calc ‖s (n + 1) - s n‖ ≤ ((1 : ℝ) / 2) ^ (n + 1) := hs n
      _ = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ n := by ring
  obtain ⟨a, ha⟩ := CompleteSpace.complete hcauchy
  have hdiff0 : ∀ n, ‖s n - s 0‖ ≤ (1 : ℝ) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [show s (k + 1) - s 0 = (s (k + 1) - s k) + (s k - s 0) by ring]
      refine (norm_add_le_max _ _).trans (max_le ((hs k).trans ?_) ih)
      have hpow : ((1 : ℝ) / 2) ^ (k + 1) ≤ ((1 : ℝ) / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simpa using hpow
  have hdiff1 : ∀ n, 1 ≤ n → ‖s n - s 1‖ ≤ (1 : ℝ) / 4 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
      rw [show s ((1 + k) + 1) - s 1 = (s ((1 + k) + 1) - s (1 + k)) + (s (1 + k) - s 1) by ring]
      refine (norm_add_le_max _ _).trans (max_le ((hs (1 + k)).trans ?_) ih)
      have hpow : ((1 : ℝ) / 2) ^ ((1 + k) + 1) ≤ ((1 : ℝ) / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hpow; exact hpow
  have ha0 : ‖a - s 0‖ ≤ (1 : ℝ) / 2 :=
    le_of_tendsto (Filter.Tendsto.sub ha tendsto_const_nhds).norm (Eventually.of_forall hdiff0)
  have ha1 : ‖a - s 1‖ ≤ (1 : ℝ) / 4 :=
    le_of_tendsto (Filter.Tendsto.sub ha tendsto_const_nhds).norm
      (eventually_atTop.2 ⟨1, hdiff1⟩)
  exact ⟨a, ha, ha0, ha1, fun hle => le_of_tendsto (Filter.Tendsto.norm ha) (Eventually.of_forall hle)⟩

private lemma tendsto_sum_padic {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → Padic 2) (l : ι → Padic 2)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma odd_g_mod8_of_QR (g : ℕ) (hg : 1 ≤ g) (hodd : ¬ Even g) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (Qt Rtt Q2 : Polynomial (Padic 2))
    (hQt_deg : Qt.natDegree = g) (hRtt_deg_le : Rtt.natDegree ≤ g - 1)
    (hQt_norm : ∀ j, ‖Qt.coeff j‖ ≤ 1) (hQ2_norm : ∀ j, ‖Q2.coeff j‖ ≤ 1)
    (hQ_mod4 : Qt = (C (2 - (ε : Padic 2)) *
      ((liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))) ^ 2 +
      C 2 * ((liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))) *
        ((liftZ2 (B0 g)).map (Int.castRingHom (Padic 2)))) + C 4 * Q2)
    (hE_eq_zero : Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 + C (ε : Padic 2) * Qt ^ 2 -
      C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2)) = 0)
    (hRtt_tend : ∀ j, Tendsto (fun k => ((henselSeq g ε k).2.coeff j : Padic 2)) atTop (nhds (Rtt.coeff j))) :
    ‖Qt.coeff g / 4‖ = 1 ∧ ‖Qt.coeff (g - 1) + Qt.coeff g / 4‖ ≤ (1 : ℝ) / 8 := by
  have hmod2 : g % 2 = 1 := by rw [Nat.even_iff] at hodd; omega
  have h4ne : (4 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_four_padic]; norm_num)
  let Q1z : Polynomial ℤ := C (2 - ε) * (liftZ2 (A0 g)) ^ 2 + C 2 * liftZ2 (A0 g) * liftZ2 (B0 g)
  let Q1p : Polynomial (Padic 2) :=
    C (2 - (ε : Padic 2)) * ((liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))) ^ 2 +
    C 2 * ((liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))) *
      ((liftZ2 (B0 g)).map (Int.castRingHom (Padic 2)))
  have hQ1p_map : Q1p = Q1z.map (Int.castRingHom (Padic 2)) := by
    dsimp only [Q1p, Q1z]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    simp
  set qg : Padic 2 := Qt.coeff g / 4
  have hQ1p_g : Q1p.coeff g = 0 := by
    have hQ1p_lt : Q1p.natDegree < g := by
      rw [hQ1p_map]
      refine natDegree_map_le.trans_lt ?_
      have hA := A0_monic_deg g
      have hB := B0_monic_deg g hg
      have hAZd := (liftZ2_monic_deg hA.1).2
      have hBZd := (liftZ2_monic_deg hB.1).2
      have h1 : (C (2 - ε) * (liftZ2 (A0 g)) ^ 2).natDegree < g := by
        have := (natDegree_mul_le (p := C (2 - ε)) (q := (liftZ2 (A0 g)) ^ 2))
        have hpow := natDegree_pow_le (p := liftZ2 (A0 g)) (n := 2)
        rw [natDegree_C, zero_add] at this; rw [hAZd, hA.2] at hpow; omega
      have h2 : (C 2 * liftZ2 (A0 g) * liftZ2 (B0 g)).natDegree < g := by
        rw [mul_assoc]
        have := (natDegree_mul_le (p := C (2 : ℤ)) (q := liftZ2 (A0 g) * liftZ2 (B0 g)))
        have hm := natDegree_mul_le (p := liftZ2 (A0 g)) (q := liftZ2 (B0 g))
        rw [natDegree_C, zero_add] at this; rw [hAZd, hBZd, hA.2, hB.2] at hm
        simp only [hodd, ite_false] at hm; omega
      exact (natDegree_add_le _ _).trans_lt (max_lt h1 h2)
    exact coeff_eq_zero_of_natDegree_lt hQ1p_lt
  have hqg_eq_Q2 : qg = Q2.coeff g := by
    dsimp only [qg]
    have hc := congrArg (fun p : Polynomial (Padic 2) => p.coeff g) hQ_mod4
    change Qt.coeff g = (Q1p + C 4 * Q2).coeff g at hc
    rw [coeff_add, hQ1p_g, zero_add, coeff_C_mul] at hc
    rw [hc, mul_div_cancel_left₀ _ h4ne]
  have hqg_le : ‖qg‖ ≤ 1 := by rw [hqg_eq_Q2]; exact hQ2_norm g
  have hQt_deg_le : Qt.natDegree ≤ g := hQt_deg.le
  -- Extract coeff (2*g) of hE_eq_zero
  have hc2g := congrArg (fun p : Polynomial (Padic 2) => p.coeff (2 * g)) hE_eq_zero
  simp only [coeff_sub, coeff_add, coeff_zero] at hc2g
  have hterm1 : (Qt * (C (-5) + X * Rtt)).coeff (2 * g) = Qt.coeff g * Rtt.coeff (g - 1) := by
    rw [mul_add, coeff_add]
    have ha : (Qt * C (-5 : Padic 2)).coeff (2 * g) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by simp; omega))
    rw [ha, zero_add]
    have hX_mul : Qt * (X * Rtt) = X * (Qt * Rtt) := by ring
    rw [hX_mul, show 2 * g = (2 * g - 1) + 1 by omega, coeff_X_mul, coeff_mul]
    have hmem : (g, g - 1) ∈ Finset.antidiagonal (2 * g - 1) := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (g, g - 1)]
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases h1 : g < ij.1
      · rw [coeff_eq_zero_of_natDegree_lt (p := Qt) (by omega), zero_mul]
      · by_cases h2 : g - 1 < ij.2
        · rw [coeff_eq_zero_of_natDegree_lt (p := Rtt) (by omega), mul_zero]
        · exfalso; exact hne (Prod.ext (by omega) (by omega))
    · intro h; exact (h hmem).elim
  have hterm2 : (C (10 : Padic 2) * Rtt).coeff (2 * g) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by simp; omega))
  have hterm3 : (X * Rtt ^ 2).coeff (2 * g) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt
      (by rw [natDegree_X]; have := natDegree_pow_le (p := Rtt) (n := 2); omega))
  have hterm4 : (C (ε : Padic 2) * Qt ^ 2).coeff (2 * g) = (ε : Padic 2) * (Qt.coeff g) ^ 2 := by
    rw [coeff_C_mul, sq, coeff_mul]
    congr 1
    have hmem : (g, g) ∈ Finset.antidiagonal (2 * g) := by rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (g, g)]
    · ring
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases h1 : g < ij.1
      · rw [coeff_eq_zero_of_natDegree_lt (p := Qt) (by omega), zero_mul]
      · by_cases h2 : g < ij.2
        · rw [coeff_eq_zero_of_natDegree_lt (p := Qt) (n := ij.2) (by omega), mul_zero]
        · exfalso; exact hne (Prod.ext (by omega) (by omega))
    · intro h; exact (h hmem).elim
  have hterm5 : (C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff (2 * g) = 20 := by
    rw [coeff_C_mul, coeff_map, rhsPoly_coeff]
    simp only [show 2 * g < 2 * g + 1 by omega, ite_true, Nat.choose_self]
    simp
  rw [hterm1, hterm2, hterm3, hterm4, hterm5] at hc2g
  have hQtg : Qt.coeff g = 4 * qg := by dsimp only [qg]; rw [mul_div_cancel₀ _ h4ne]
  have htop : qg * Rtt.coeff (g - 1) + 4 * (ε : Padic 2) * qg ^ 2 = 5 := by
    apply mul_left_cancel₀ h4ne
    rw [hQtg] at hc2g
    linear_combination hc2g
  have hRtt_g1_odd : ∀ k, (2 : ℤ) ∣ ((henselSeq g ε k).2.coeff (g - 1) - 1) := by
    intro k
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmod := (henselSeq_invariants g hg ε hε k).2.2.2.1
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (g - 1)) hmod
    rw [coeff_map] at hc
    have hRt_lc : (Rt0 g).coeff (g - 1) = 1 := by
      have hmd := Rt0_monic_deg g hg; rw [← hmd.2]; exact hmd.1.leadingCoeff
    rw [hRt_lc] at hc
    simp only [Int.cast_sub, Int.cast_one]
    have : ((henselSeq g ε k).2.coeff (g - 1) : ZMod 2) = 1 := hc
    rw [this, sub_self]
  have hRtt_g1_sub1 : ‖Rtt.coeff (g - 1) - 1‖ ≤ (1 : ℝ) / 2 := by
    refine le_of_tendsto (Filter.Tendsto.sub (hRtt_tend (g - 1)) tendsto_const_nhds).norm
      (Eventually.of_forall fun k => ?_)
    rcases hRtt_g1_odd k with ⟨c, hc⟩
    have heq : ((henselSeq g ε k).2.coeff (g - 1) : Padic 2) - 1 = 2 * (c : Padic 2) := by
      rw [← Int.cast_one, ← Int.cast_sub, hc, Int.cast_mul, Int.cast_ofNat]
    rw [heq, norm_mul, norm_two_padic]; linarith [norm_int_le_one c]
  have hRtt_g1_sq : ‖(Rtt.coeff (g - 1)) ^ 2 - 1‖ ≤ (1 : ℝ) / 8 := by
    refine le_of_tendsto (Filter.Tendsto.sub ((hRtt_tend (g - 1)).pow 2) tendsto_const_nhds).norm
      (Eventually.of_forall fun k => ?_)
    rcases hRtt_g1_odd k with ⟨c, hc⟩
    have h8 : (8 : ℤ) ∣ (((henselSeq g ε k).2.coeff (g - 1)) ^ 2 - 1) := by
      have hval : (henselSeq g ε k).2.coeff (g - 1) = 2 * c + 1 := by omega
      rw [hval]
      have heven : (2 : ℤ) ∣ c * (c + 1) := by
        rcases Int.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      rcases heven with ⟨d, hd⟩
      exact ⟨d, by linear_combination 4 * hd⟩
    rcases h8 with ⟨d, hd⟩
    have heq : ((henselSeq g ε k).2.coeff (g - 1) : Padic 2) ^ 2 - 1 = 8 * (d : Padic 2) := by
      rw [← Int.cast_pow, ← Int.cast_one, ← Int.cast_sub, hd, Int.cast_mul, Int.cast_ofNat]
    rw [heq, norm_mul, norm_eight_padic]; linarith [norm_int_le_one d]
  have hRtt_g1_norm : ‖Rtt.coeff (g - 1)‖ = 1 := by
    rw [show Rtt.coeff (g - 1) = (Rtt.coeff (g - 1) - 1) + 1 by ring, norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one]; exact max_eq_right (hRtt_g1_sub1.trans (by norm_num))
    · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hRtt_g1_sub1 (by norm_num))
  have hqg_Rtt_sub1 : ‖qg * Rtt.coeff (g - 1) - 1‖ ≤ (1 : ℝ) / 4 := by
    rw [show qg * Rtt.coeff (g - 1) - 1 = 4 * (1 - (ε : Padic 2) * qg ^ 2) by linear_combination htop]
    rw [norm_mul, norm_four_padic]
    have hε1 : ‖(ε : Padic 2)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    have hle : ‖1 - (ε : Padic 2) * qg ^ 2‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le (by simp) ?_)
      rw [norm_neg, norm_mul, hε1, one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hqg_le
    linarith
  have hqg_sub1 : ‖qg - 1‖ ≤ (1 : ℝ) / 2 := by
    have heq : (qg - 1) * Rtt.coeff (g - 1) = (qg * Rtt.coeff (g - 1) - 1) - (Rtt.coeff (g - 1) - 1) := by ring
    have hle : ‖(qg - 1) * Rtt.coeff (g - 1)‖ ≤ (1 : ℝ) / 2 := by
      rw [heq, sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (max_le (hqg_Rtt_sub1.trans (by norm_num))
        (by rw [norm_neg]; exact hRtt_g1_sub1))
    rwa [norm_mul, hRtt_g1_norm, mul_one] at hle
  have hqg_norm : ‖qg‖ = 1 := by
    rw [show qg = (qg - 1) + 1 by ring, norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one]; exact max_eq_right (hqg_sub1.trans (by norm_num))
    · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hqg_sub1 (by norm_num))
  have hqg_sq_sub1 : ‖qg ^ 2 - 1‖ ≤ (1 : ℝ) / 2 := by
    rw [show qg ^ 2 - 1 = (qg - 1) * (qg + 1) by ring, norm_mul]
    have h1 : ‖qg + 1‖ ≤ 1 := (norm_add_le_max _ _).trans (max_le hqg_le (by simp))
    calc ‖qg - 1‖ * ‖qg + 1‖ ≤ ((1 : ℝ) / 2) * 1 := mul_le_mul hqg_sub1 h1 (norm_nonneg _) (by norm_num)
      _ = (1 : ℝ) / 2 := mul_one _
  have hqg_Rtt_mod8 : ‖qg * Rtt.coeff (g - 1) - 1‖ ≤ (1 : ℝ) / 8 := by
    rcases hε with rfl | rfl
    · rw [show qg * Rtt.coeff (g - 1) - 1 = 4 * (1 - qg ^ 2) by linear_combination htop]
      rw [norm_mul, norm_four_padic, norm_sub_rev]; linarith
    · rw [show qg * Rtt.coeff (g - 1) - 1 = 8 + 4 * (qg ^ 2 - 1) by
        push_cast at htop; linear_combination htop]
      exact (norm_add_le_max _ _).trans (max_le (by rw [norm_eight_padic])
        (by rw [norm_mul, norm_four_padic]; linarith))
  have hqg_eq_Rtt : ‖qg - Rtt.coeff (g - 1)‖ ≤ (1 : ℝ) / 8 := by
    rw [show qg - Rtt.coeff (g - 1) =
      Rtt.coeff (g - 1) * (qg * Rtt.coeff (g - 1) - 1) - qg * ((Rtt.coeff (g - 1)) ^ 2 - 1) by ring]
    rw [sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, hRtt_g1_norm, one_mul]; exact hqg_Rtt_mod8
    · rw [norm_neg, norm_mul, hqg_norm, one_mul]; exact hRtt_g1_sq
  have hRtt_norm_le : ∀ j, ‖Rtt.coeff j‖ ≤ 1 := fun j =>
    le_of_tendsto (hRtt_tend j).norm (Eventually.of_forall fun k => norm_int_le_one _)
  have hsum_mod8 : ‖Qt.coeff (g - 1) + Rtt.coeff (g - 1)‖ ≤ (1 : ℝ) / 8 := by
    have hc2gm1 := congrArg (fun p : Polynomial (Padic 2) => p.coeff (2 * g - 1)) hE_eq_zero
    simp only [coeff_sub, coeff_add, coeff_zero] at hc2gm1
    have hterm2' : (C (10 : Padic 2) * Rtt).coeff (2 * g - 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by simp; omega))
    have hterm3' : (X * Rtt ^ 2).coeff (2 * g - 1) = (Rtt.coeff (g - 1)) ^ 2 := by
      rw [show 2 * g - 1 = (2 * (g - 1)) + 1 by omega, coeff_X_mul, sq, coeff_mul]
      have hmem : (g - 1, g - 1) ∈ Finset.antidiagonal (2 * (g - 1)) := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (g - 1, g - 1)]
      · ring
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        by_cases h1 : g - 1 < ij.1
        · rw [coeff_eq_zero_of_natDegree_lt (p := Rtt) (by omega), zero_mul]
        · by_cases h2 : g - 1 < ij.2
          · rw [coeff_eq_zero_of_natDegree_lt (p := Rtt) (n := ij.2) (by omega), mul_zero]
          · exfalso; exact hne (Prod.ext (by omega) (by omega))
      · intro h; exact (h hmem).elim
    have hterm4' : (C (ε : Padic 2) * Qt ^ 2).coeff (2 * g - 1) =
        2 * (ε : Padic 2) * Qt.coeff g * Qt.coeff (g - 1) := by
      rw [coeff_C_mul, sq, coeff_mul]
      have hsub : {(g, g - 1), (g - 1, g)} ⊆ Finset.antidiagonal (2 * g - 1) := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_antidiagonal]; rcases hp with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]; ring
      · intro ij hij hnot
        rw [Finset.mem_antidiagonal] at hij
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases h1 : g < ij.1
        · rw [coeff_eq_zero_of_natDegree_lt (p := Qt) (by omega), zero_mul]
        · by_cases h2 : g < ij.2
          · rw [coeff_eq_zero_of_natDegree_lt (p := Qt) (n := ij.2) (by omega), mul_zero]
          · exfalso
            have hc : (ij.1 = g ∧ ij.2 = g - 1) ∨ (ij.1 = g - 1 ∧ ij.2 = g) := by omega
            rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact hnot.1 (Prod.ext ha hb)
            · exact hnot.2 (Prod.ext ha hb)
    have hterm5' : (C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff (2 * g - 1) =
        20 * ((2 * g + 1 : ℕ) : Padic 2) := by
      rw [coeff_C_mul, coeff_map, rhsPoly_coeff]
      simp only [show 2 * g - 1 < 2 * g + 1 by omega, ite_true, show 2 * g - 1 + 1 = 2 * g by omega]
      have hch : (2 * g + 1).choose (2 * g) = 2 * g + 1 := by
        rw [← Nat.choose_symm (by omega : 2 * g ≤ 2 * g + 1),
          show 2 * g + 1 - 2 * g = 1 by omega, Nat.choose_one_right]
      rw [hch]; simp
    have hε1 : ‖(ε : Padic 2)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    have h8term : ‖8 * (ε : Padic 2) * qg * Qt.coeff (g - 1)‖ ≤ (1 : ℝ) / 8 := by
      rw [norm_mul, norm_mul, norm_mul, norm_eight_padic, hε1, hqg_norm, mul_one, mul_one]
      linarith [hQt_norm (g - 1)]
    by_cases hg1 : g = 1
    · subst hg1
      have hterm1' : (Qt * (C (-5) + X * Rtt)).coeff 1 = -5 * Qt.coeff 1 + Qt.coeff 0 * Rtt.coeff 0 := by
        rw [mul_add, coeff_add, mul_comm Qt (C (-5 : Padic 2)), coeff_C_mul]
        have hX_mul : Qt * (X * Rtt) = X * (Qt * Rtt) := by ring
        rw [hX_mul, coeff_X_mul, mul_coeff_zero]
      rw [hterm1', hterm2', hterm3', hterm4', hterm5'] at hc2gm1
      have hrel : Rtt.coeff 0 * (Qt.coeff 0 + Rtt.coeff 0) =
          20 * (qg + 3) - 8 * (ε : Padic 2) * qg * Qt.coeff 0 := by
        rw [hQtg] at hc2gm1; norm_num at hc2gm1; linear_combination hc2gm1
      have h20term : ‖(20 : Padic 2) * (qg + 3)‖ ≤ (1 : ℝ) / 8 := by
        rw [show (20 : Padic 2) = 4 * 5 by norm_num, norm_mul, norm_mul, norm_four_padic,
          norm_five_padic, mul_one]
        have hqg3 : ‖qg + 3‖ ≤ (1 : ℝ) / 2 := by
          rw [show qg + 3 = (qg - 1) + 4 by ring]
          exact (norm_add_le_max _ _).trans (max_le hqg_sub1 (by rw [norm_four_padic]; norm_num))
        linarith
      have hprod : ‖Rtt.coeff 0 * (Qt.coeff 0 + Rtt.coeff 0)‖ ≤ (1 : ℝ) / 8 := by
        rw [hrel, sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans (max_le h20term (by rw [norm_neg]; exact h8term))
      rw [norm_mul, hRtt_g1_norm, one_mul] at hprod
      exact hprod
    · have hg3 : 3 ≤ g := by omega
      have hterm1' : (Qt * (C (-5) + X * Rtt)).coeff (2 * g - 1) =
          Qt.coeff g * Rtt.coeff (g - 2) + Qt.coeff (g - 1) * Rtt.coeff (g - 1) := by
        rw [mul_add, coeff_add]
        have ha : (Qt * C (-5 : Padic 2)).coeff (2 * g - 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by simp; omega))
        rw [ha, zero_add]
        have hX_mul : Qt * (X * Rtt) = X * (Qt * Rtt) := by ring
        rw [hX_mul, show 2 * g - 1 = (2 * g - 2) + 1 by omega, coeff_X_mul, coeff_mul]
        have hsub : {(g, g - 2), (g - 1, g - 1)} ⊆ Finset.antidiagonal (2 * g - 2) := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rw [Finset.mem_antidiagonal]; rcases hp with rfl | rfl <;> omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]
        · intro ij hij hnot
          rw [Finset.mem_antidiagonal] at hij
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases h1 : g < ij.1
          · rw [coeff_eq_zero_of_natDegree_lt (p := Qt) (by omega), zero_mul]
          · by_cases h2 : g - 1 < ij.2
            · rw [coeff_eq_zero_of_natDegree_lt (p := Rtt) (n := ij.2) (by omega), mul_zero]
            · exfalso
              have hc : (ij.1 = g ∧ ij.2 = g - 2) ∨ (ij.1 = g - 1 ∧ ij.2 = g - 1) := by omega
              rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact hnot.1 (Prod.ext ha hb)
              · exact hnot.2 (Prod.ext ha hb)
      rw [hterm1', hterm2', hterm3', hterm4', hterm5'] at hc2gm1
      have hrel : Rtt.coeff (g - 1) * (Qt.coeff (g - 1) + Rtt.coeff (g - 1)) =
          4 * (5 * ((2 * g + 1 : ℕ) : Padic 2) - qg * Rtt.coeff (g - 2)) -
          8 * (ε : Padic 2) * qg * Qt.coeff (g - 1) := by
        rw [hQtg] at hc2gm1; linear_combination hc2gm1
      have hRtt_g2_sub1 : ‖Rtt.coeff (g - 2) - 1‖ ≤ (1 : ℝ) / 2 := by
        refine le_of_tendsto (Filter.Tendsto.sub (hRtt_tend (g - 2)) tendsto_const_nhds).norm
          (Eventually.of_forall fun k => ?_)
        have hdvd2 : (2 : ℤ) ∣ ((henselSeq g ε k).2.coeff (g - 2) - 1) := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hmod := (henselSeq_invariants g hg ε hε k).2.2.2.1
          have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (g - 2)) hmod
          rw [coeff_map, Rt0_subleading_odd g hg3 hodd] at hc
          simp only [Int.cast_sub, Int.cast_one]
          have : ((henselSeq g ε k).2.coeff (g - 2) : ZMod 2) = 1 := hc
          rw [this, sub_self]
        rcases hdvd2 with ⟨c, hc⟩
        have heq : ((henselSeq g ε k).2.coeff (g - 2) : Padic 2) - 1 = 2 * (c : Padic 2) := by
          rw [← Int.cast_one, ← Int.cast_sub, hc, Int.cast_mul, Int.cast_ofNat]
        rw [heq, norm_mul, norm_two_padic]; linarith [norm_int_le_one c]
      have h4term : ‖4 * (5 * ((2 * g + 1 : ℕ) : Padic 2) - qg * Rtt.coeff (g - 2))‖ ≤ (1 : ℝ) / 8 := by
        rw [norm_mul, norm_four_padic]
        have h1 : ‖5 * ((2 * g + 1 : ℕ) : Padic 2) - 1‖ ≤ (1 : ℝ) / 2 := by
          have heq : (5 : Padic 2) * ((2 * g + 1 : ℕ) : Padic 2) - 1 = 2 * ((5 * g + 2 : ℕ) : Padic 2) := by
            push_cast; ring
          rw [heq, norm_mul, norm_two_padic]; linarith [norm_nat_le_one (5 * g + 2)]
        have h2 : ‖qg * Rtt.coeff (g - 2) - 1‖ ≤ (1 : ℝ) / 2 := by
          rw [show qg * Rtt.coeff (g - 2) - 1 = (qg - 1) * Rtt.coeff (g - 2) + (Rtt.coeff (g - 2) - 1) by ring]
          refine (norm_add_le_max _ _).trans (max_le ?_ hRtt_g2_sub1)
          rw [norm_mul]
          calc ‖qg - 1‖ * ‖Rtt.coeff (g - 2)‖ ≤ ((1 : ℝ) / 2) * 1 :=
                mul_le_mul hqg_sub1 (hRtt_norm_le (g - 2)) (norm_nonneg _) (by norm_num)
            _ = (1 : ℝ) / 2 := mul_one _
        have h3 : ‖5 * ((2 * g + 1 : ℕ) : Padic 2) - qg * Rtt.coeff (g - 2)‖ ≤ (1 : ℝ) / 2 := by
          rw [show 5 * ((2 * g + 1 : ℕ) : Padic 2) - qg * Rtt.coeff (g - 2) =
            (5 * ((2 * g + 1 : ℕ) : Padic 2) - 1) - (qg * Rtt.coeff (g - 2) - 1) by ring, sub_eq_add_neg]
          exact (norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
        linarith
      have hprod : ‖Rtt.coeff (g - 1) * (Qt.coeff (g - 1) + Rtt.coeff (g - 1))‖ ≤ (1 : ℝ) / 8 := by
        rw [hrel, sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans (max_le h4term (by rw [norm_neg]; exact h8term))
      rw [norm_mul, hRtt_g1_norm, one_mul] at hprod
      exact hprod
  refine ⟨hqg_norm, ?_⟩
  rw [show Qt.coeff (g - 1) + qg = (Qt.coeff (g - 1) + Rtt.coeff (g - 1)) + (qg - Rtt.coeff (g - 1)) by ring]
  exact (norm_add_le_max _ _).trans (max_le hsum_mod8 hqg_eq_Rtt)

private lemma padic_div4_norm_le_one {a : Padic 2} {b c : ℤ}
    (h1 : ‖a - (b : Padic 2)‖ ≤ (1 : ℝ) / 4) (h2 : (4 : ℤ) ∣ (b - c)) :
    ‖(4 : Padic 2)⁻¹ * (a - (c : Padic 2))‖ ≤ 1 := by
  rw [norm_mul, norm_inv, norm_four_padic]
  rcases h2 with ⟨k, hk⟩
  have hbc : ‖(b : Padic 2) - (c : Padic 2)‖ ≤ (1 : ℝ) / 4 := by
    rw [← Int.cast_sub, hk, Int.cast_mul, Int.cast_ofNat, norm_mul, norm_four_padic]
    linarith [norm_int_le_one k]
  have hac : ‖a - (c : Padic 2)‖ ≤ (1 : ℝ) / 4 := by
    rw [show a - (c : Padic 2) = (a - (b : Padic 2)) + ((b : Padic 2) - (c : Padic 2)) by ring]
    exact (norm_add_le_max _ _).trans (max_le h1 hbc)
  linarith

lemma exists_padic_QR_descent (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    let AZp : Polynomial (Padic 2) := (liftZ2 (A0 g)).map (Int.castRingHom (Padic 2))
    let BZp : Polynomial (Padic 2) := (liftZ2 (B0 g)).map (Int.castRingHom (Padic 2))
    ∃ (Qt Rtt Q2 : Polynomial (Padic 2)),
      Qt.natDegree = g ∧ Rtt.natDegree ≤ g - 1 ∧ Q2.natDegree ≤ g ∧
      (∀ j, ‖Qt.coeff j‖ ≤ 1) ∧ (∀ j, ‖Rtt.coeff j‖ ≤ 1) ∧ (∀ j, ‖Q2.coeff j‖ ≤ 1) ∧
      ‖Qt.coeff 0 - 1‖ ≤ (1 : ℝ) / 2 ∧
      Qt = C (2 - (ε : Padic 2)) * AZp ^ 2 + C 2 * AZp * BZp + C 4 * Q2 ∧
      Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 + C (ε : Padic 2) * Qt ^ 2 -
        C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2)) = 0 ∧
      (¬ Even g → ‖Qt.coeff g / 4‖ = 1 ∧ ‖Qt.coeff (g - 1) + Qt.coeff g / 4‖ ≤ (1 : ℝ) / 8) := by
  intro AZp BZp
  have hQ_lim : ∀ j : ℕ, ∃ a : Padic 2,
      Tendsto (fun k => ((henselSeq g ε k).1.coeff j : Padic 2)) atTop (nhds a) ∧
      ‖a - ((henselSeq g ε 0).1.coeff j : Padic 2)‖ ≤ (1 : ℝ) / 2 ∧
      ‖a - ((henselSeq g ε 1).1.coeff j : Padic 2)‖ ≤ (1 : ℝ) / 4 ∧
      ‖a‖ ≤ 1 := by
    intro j
    obtain ⟨a, ha, h0, h1, hle⟩ := cauchy_limit_of_step_half
      (fun k => ((henselSeq g ε k).1.coeff j : Padic 2))
      (fun k => (henselSeq_step_diff_norm g ε k j).1)
    exact ⟨a, ha, h0, h1, hle fun k => norm_int_le_one _⟩
  have hRt_lim : ∀ j : ℕ, ∃ a : Padic 2,
      Tendsto (fun k => ((henselSeq g ε k).2.coeff j : Padic 2)) atTop (nhds a) ∧
      ‖a - ((henselSeq g ε 0).2.coeff j : Padic 2)‖ ≤ (1 : ℝ) / 2 ∧
      ‖a‖ ≤ 1 := by
    intro j
    obtain ⟨a, ha, h0, _, hle⟩ := cauchy_limit_of_step_half
      (fun k => ((henselSeq g ε k).2.coeff j : Padic 2))
      (fun k => (henselSeq_step_diff_norm g ε k j).2)
    exact ⟨a, ha, h0, hle fun k => norm_int_le_one _⟩
  choose q_lim hq_tend hq_sub0 hq_sub1 hq_le using hQ_lim
  choose rt_lim hrt_tend hrt_sub0 hrt_le using hRt_lim
  let Qt : Polynomial (Padic 2) := ∑ j ∈ Finset.range (g + 1), Polynomial.monomial j (q_lim j)
  let Rtt : Polynomial (Padic 2) := ∑ j ∈ Finset.range g, Polynomial.monomial j (rt_lim j)
  have hQt_coeff : ∀ j, Qt.coeff j = if j < g + 1 then q_lim j else 0 :=
    fun j => coeff_sum_monomial (g + 1) q_lim j
  have hRtt_coeff : ∀ j, Rtt.coeff j = if j < g then rt_lim j else 0 :=
    fun j => coeff_sum_monomial g rt_lim j
  have hQt_tend : ∀ j,
      Tendsto (fun k => ((henselSeq g ε k).1.coeff j : Padic 2)) atTop (nhds (Qt.coeff j)) := by
    intro j; rw [hQt_coeff]; split_ifs with hj
    · exact hq_tend j
    · have h0 : ∀ k, ((henselSeq g ε k).1.coeff j : Padic 2) = 0 := fun k => by
        have hd := (henselSeq_invariants g hg ε hε k).1
        rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]
      simp [h0]
  have hRtt_tend : ∀ j,
      Tendsto (fun k => ((henselSeq g ε k).2.coeff j : Padic 2)) atTop (nhds (Rtt.coeff j)) := by
    intro j; rw [hRtt_coeff]; split_ifs with hj
    · exact hrt_tend j
    · have h0 : ∀ k, ((henselSeq g ε k).2.coeff j : Padic 2) = 0 := fun k => by
        have hd := (henselSeq_invariants g hg ε hε k).2.1
        rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]
      simp [h0]
  have hmul_tend : ∀ (P_seq Q_seq : ℕ → Polynomial ℤ) (P Q : Polynomial (Padic 2)),
      (∀ j, Tendsto (fun k => ((P_seq k).coeff j : Padic 2)) atTop (nhds (P.coeff j))) →
      (∀ j, Tendsto (fun k => ((Q_seq k).coeff j : Padic 2)) atTop (nhds (Q.coeff j))) →
      ∀ n, Tendsto (fun k => (((P_seq k) * (Q_seq k)).coeff n : Padic 2))
        atTop (nhds ((P * Q).coeff n)) := by
    intro P_seq Q_seq P Q hP hQ n
    have heq_seq : ∀ k, (((P_seq k) * (Q_seq k)).coeff n : Padic 2) =
        ∑ ij ∈ Finset.antidiagonal n,
          ((P_seq k).coeff ij.1 : Padic 2) * ((Q_seq k).coeff ij.2 : Padic 2) := by
      intro k; rw [coeff_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun ij _ => Int.cast_mul _ _
    simp_rw [heq_seq, coeff_mul]
    exact tendsto_sum_padic _ _ _ fun ij _ => (hP ij.1).mul (hQ ij.2)
  have hE_eq_zero :
      Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 + C (ε : Padic 2) * Qt ^ 2 -
        C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2)) = 0 := by
    ext n; rw [coeff_zero]
    have hE_tend_zero : Tendsto
        (fun k => ((Etilde g ε (henselSeq g ε k).1 (henselSeq g ε k).2).coeff n : Padic 2))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) ?_
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)).comp (tendsto_add_atTop_nat 1))
      intro k
      rcases (henselSeq_invariants g hg ε hε k).2.2.2.2 n with ⟨c, hc⟩
      rw [hc, Int.cast_mul, norm_mul, norm_two_pow_int_padic]
      change ((1 : ℝ) / 2) ^ (k + 1) * ‖(c : Padic 2)‖ ≤ ((1 : ℝ) / 2) ^ (k + 1)
      calc ((1 : ℝ) / 2) ^ (k + 1) * ‖(c : Padic 2)‖
          ≤ ((1 : ℝ) / 2) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (norm_int_le_one c) (by positivity)
        _ = ((1 : ℝ) / 2) ^ (k + 1) := mul_one _
    have hX_tend : ∀ j, Tendsto (fun _ : ℕ => ((X : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((X : Polynomial (Padic 2)).coeff j)) := fun j => by
      have : ((X : Polynomial ℤ).coeff j : Padic 2) = (X : Polynomial (Padic 2)).coeff j := by simp [coeff_X]
      rw [this]; exact tendsto_const_nhds
    have hC_tend : ∀ (c : ℤ) j, Tendsto (fun _ : ℕ => ((C c : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((C (c : Padic 2) : Polynomial (Padic 2)).coeff j)) := fun c j => by
      have : ((C c : Polynomial ℤ).coeff j : Padic 2) = (C (c : Padic 2) : Polynomial (Padic 2)).coeff j := by
        rw [coeff_C, coeff_C]; split_ifs <;> simp
      rw [this]; exact tendsto_const_nhds
    have hR_tend : ∀ j, Tendsto
        (fun k => (((C (-5) + X * (henselSeq g ε k).2) : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((C (-5) + X * Rtt).coeff j)) := fun j => by
      have heq : ∀ k, (((C (-5) + X * (henselSeq g ε k).2) : Polynomial ℤ).coeff j : Padic 2) =
          ((C (-5 : ℤ)).coeff j : Padic 2) + ((X * (henselSeq g ε k).2).coeff j : Padic 2) := fun k => by
        rw [coeff_add, Int.cast_add]
      have hC5 : (C (-5 : Padic 2) : Polynomial (Padic 2)) = C ((-5 : ℤ) : Padic 2) := by simp
      simp_rw [heq, coeff_add, hC5]
      exact (hC_tend (-5) j).add (hmul_tend _ _ _ _ hX_tend hRtt_tend j)
    have ht1 := hmul_tend _ _ _ _ hQt_tend hR_tend n
    have ht2 : Tendsto (fun k => ((C (10 : ℤ) * (henselSeq g ε k).2).coeff n : Padic 2))
        atTop (nhds ((C (10 : Padic 2) * Rtt).coeff n)) := by
      simpa using hmul_tend _ _ _ _ (hC_tend 10) hRtt_tend n
    have ht3_sq : ∀ j, Tendsto (fun k => (((henselSeq g ε k).2 ^ 2).coeff j : Padic 2))
        atTop (nhds ((Rtt ^ 2).coeff j)) := fun j => by
      simpa only [sq] using hmul_tend _ _ _ _ hRtt_tend hRtt_tend j
    have ht4_sq : ∀ j, Tendsto (fun k => (((henselSeq g ε k).1 ^ 2).coeff j : Padic 2))
        atTop (nhds ((Qt ^ 2).coeff j)) := fun j => by
      simpa only [sq] using hmul_tend _ _ _ _ hQt_tend hQt_tend j
    have ht3 := hmul_tend _ _ _ _ hX_tend ht3_sq n
    have ht4 := hmul_tend _ _ _ _ (hC_tend ε) ht4_sq n
    have ht5 : Tendsto (fun _ : ℕ => ((C (20 : ℤ) * rhsPoly g).coeff n : Padic 2))
        atTop (nhds ((C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff n)) := by
      have : ((C (20 : ℤ) * rhsPoly g).coeff n : Padic 2) =
          (C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff n := by
        simp [coeff_C_mul, coeff_map]
      rw [this]; exact tendsto_const_nhds
    have hE_tend_lim : Tendsto
        (fun k => ((Etilde g ε (henselSeq g ε k).1 (henselSeq g ε k).2).coeff n : Padic 2))
        atTop (nhds ((Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 +
          C (ε : Padic 2) * Qt ^ 2 -
          C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff n)) := by
      have heq : ∀ k, ((Etilde g ε (henselSeq g ε k).1 (henselSeq g ε k).2).coeff n : Padic 2) =
          (((henselSeq g ε k).1 * (C (-5) + X * (henselSeq g ε k).2)).coeff n : Padic 2) -
          ((C 10 * (henselSeq g ε k).2).coeff n : Padic 2) +
          ((X * (henselSeq g ε k).2 ^ 2).coeff n : Padic 2) +
          ((C ε * (henselSeq g ε k).1 ^ 2).coeff n : Padic 2) -
          ((C 20 * rhsPoly g).coeff n : Padic 2) := fun k => by dsimp only [Etilde]; simp
      simp_rw [heq, coeff_sub, coeff_add]
      exact ((((ht1.sub ht2).add ht3).add ht4).sub ht5)
    exact tendsto_nhds_unique hE_tend_lim hE_tend_zero
  have hQt_deg_le : Qt.natDegree ≤ g := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; rw [hQt_coeff]
    simp only [show ¬ j < g + 1 by omega, ite_false]
  have hRtt_deg_le : Rtt.natDegree ≤ g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; rw [hRtt_coeff]
    simp only [show ¬ j < g by omega, ite_false]
  have hqg_ne : Qt.coeff g ≠ 0 := by
    intro hqg0
    have hQt_lt : Qt.natDegree < g := by
      have hle : Qt.natDegree ≤ g - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
        by_cases hjg : j = g
        · rw [hjg]; exact hqg0
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      omega
    have hc2g := congrArg (fun p : Polynomial (Padic 2) => p.coeff (2 * g)) hE_eq_zero
    simp only [coeff_sub, coeff_add, coeff_zero] at hc2g
    have h1 : (Qt * (C (-5) + X * Rtt)).coeff (2 * g) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hR : (C (-5) + X * Rtt).natDegree ≤ g :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by rw [natDegree_X]; omega)))
      exact (natDegree_mul_le).trans_lt (by omega)
    have h2 : (C (10 : Padic 2) * Rtt).coeff (2 * g) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by simp; omega))
    have h3 : (X * Rtt ^ 2).coeff (2 * g) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt
        (by rw [natDegree_X]; have := natDegree_pow_le (p := Rtt) (n := 2); omega))
    have h4 : (C (ε : Padic 2) * Qt ^ 2).coeff (2 * g) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt
        (by simp; have := natDegree_pow_le (p := Qt) (n := 2); omega))
    have h5 : (C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff (2 * g) = 20 := by
      rw [coeff_C_mul, coeff_map, rhsPoly_coeff]
      simp only [show 2 * g < 2 * g + 1 by omega, ite_true, Nat.choose_self]
      simp
    rw [h1, h2, h3, h4, h5] at hc2g
    have h20 : (20 : Padic 2) = 0 := by linear_combination -hc2g
    have h20ne : (20 : Padic 2) ≠ 0 := by
      rw [show (20 : Padic 2) = 4 * 5 by norm_num]
      exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_four_padic]; norm_num))
        (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num))
    exact h20ne h20
  have hQt_deg : Qt.natDegree = g := le_antisymm hQt_deg_le (le_natDegree_of_ne_zero hqg_ne)
  let Q1z : Polynomial ℤ := C (2 - ε) * (liftZ2 (A0 g)) ^ 2 + C 2 * liftZ2 (A0 g) * liftZ2 (B0 g)
  let Q1p : Polynomial (Padic 2) := C (2 - (ε : Padic 2)) * AZp ^ 2 + C 2 * AZp * BZp
  let Q2 : Polynomial (Padic 2) := C (4 : Padic 2)⁻¹ * (Qt - Q1p)
  have h4ne : (4 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_four_padic]; norm_num)
  have hQ_mod4 : Qt = Q1p + C 4 * Q2 := by
    dsimp only [Q2]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h4ne, map_one, one_mul]
    ring
  have hQ1p_map : Q1p = Q1z.map (Int.castRingHom (Padic 2)) := by
    dsimp only [Q1p, Q1z, AZp, BZp]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    simp
  have hQ1p_deg : Q1p.natDegree ≤ g := by
    rw [hQ1p_map]
    refine natDegree_map_le.trans ?_
    have hinv0 := henselSeq_invariants g hg ε hε 0
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact hinv0.1)
    · rw [mul_assoc]
      exact (natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact hinv0.2.1.trans (Nat.sub_le g 1))
  have hQ2_deg : Q2.natDegree ≤ g := by
    dsimp only [Q2]
    exact (natDegree_mul_le).trans (by simp; exact (natDegree_sub_le _ _).trans (max_le hQt_deg_le hQ1p_deg))
  have hQ2_norm : ∀ j, ‖Q2.coeff j‖ ≤ 1 := by
    intro j
    dsimp only [Q2]
    rw [coeff_C_mul, coeff_sub, hQ1p_map, coeff_map]
    have hlim1 : ‖Qt.coeff j - ((henselSeq g ε 1).1.coeff j : Padic 2)‖ ≤ (1 : ℝ) / 4 := by
      rw [hQt_coeff]; split_ifs with hj
      · exact hq_sub1 j
      · have hd : (henselSeq g ε 1).1.natDegree ≤ g := (henselSeq_invariants g hg ε hε 1).1
        rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, sub_self, norm_zero]
        norm_num
    have hstep1 : (4 : ℤ) ∣ ((henselSeq g ε 1).1.coeff j - Q1z.coeff j) := by
      rw [← coeff_sub]; exact henselSeq_step1_Q_mod4 g hg ε hε j
    exact padic_div4_norm_le_one hlim1 hstep1
  have hq0_init : ((henselSeq g ε 0).1.coeff 0 : Padic 2) = 1 := by
    dsimp only [henselSeq]
    rw [sq, mul_coeff_zero, liftZ2_coeff]
    have h0 : 0 < (A0 g).natDegree + 1 := by omega
    simp only [h0, ite_true]
    have hval : (A0 g).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; exact A0_eval_zero g
    rw [hval]
    have h1val : ((1 : ZMod 2).val : ℕ) = 1 := by decide
    rw [h1val]; simp
  have hQt_norm : ∀ j, ‖Qt.coeff j‖ ≤ 1 := fun j => by
    rw [hQt_coeff]; split_ifs; exact hq_le j; simp
  have hRtt_norm : ∀ j, ‖Rtt.coeff j‖ ≤ 1 := fun j => by
    rw [hRtt_coeff]; split_ifs; exact hrt_le j; simp
  refine ⟨Qt, Rtt, Q2, hQt_deg, hRtt_deg_le, hQ2_deg, hQt_norm, hRtt_norm, hQ2_norm, ?_,
    hQ_mod4, hE_eq_zero,
    fun hodd => odd_g_mod8_of_QR g hg hodd ε hε Qt Rtt Q2 hQt_deg hRtt_deg_le hQt_norm hQ2_norm
      hQ_mod4 hE_eq_zero hRtt_tend⟩
  rw [hQt_coeff]
  have h0 : 0 < g + 1 := by omega
  simp only [h0, ite_true]
  simpa [hq0_init] using hq_sub0 0

end Conjectures.Erdos.Stoll86HalfDescent.Hensel

end
