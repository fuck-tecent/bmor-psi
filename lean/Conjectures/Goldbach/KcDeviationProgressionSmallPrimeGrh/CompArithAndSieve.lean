import Mathlib
import Main
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.A
import Conjectures.Goldbach.KcDeviationSmallPrimeComparison.B

namespace KcProgComp

open Finset Real Complex
open scoped BigOperators Classical

/-! ### Part 0: Real product helpers (avoids `MulLeftMono ℝ` synthesis issues) -/

lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hft (le_trans hfa hga)

lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (hst hi)
  have hsd_ge1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    real_one_le_prod _ _ fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  nlinarith

/-! ### Part 1: Radical, `SD_fn`, `GV`, and `cHat` fourth-moment bound -/

def rad (D : ℕ) : ℕ := ∏ p ∈ D.primeFactors, p

lemma rad_pos (D : ℕ) : 0 < rad D := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd (D : ℕ) (hD : 0 < D) : rad D ∣ D := by
  unfold rad
  exact Nat.prod_primeFactors_dvd D

lemma rad_le (D : ℕ) (hD : 0 < D) : rad D ≤ D :=
  Nat.le_of_dvd hD (rad_dvd D hD)

lemma prod_primes_squarefree (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_p : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_p (hs_p q hq)).mpr (fun heq => ha (heq ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

lemma rad_squarefree (D : ℕ) : Squarefree (rad D) :=
  prod_primes_squarefree D.primeFactors fun _ hq => Nat.prime_of_mem_primeFactors hq

lemma prime_dvd_finset_prod {q : ℕ} (hq : Nat.Prime q) {s : Finset ℕ} {f : ℕ → ℕ}
    (hdvd : q ∣ ∏ p ∈ s, f p) : ∃ p ∈ s, q ∣ f p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le.mpr hq.one_lt)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨p, hp, hqp⟩
      exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩

lemma rad_primeFactors (D : ℕ) : (rad D).primeFactors = D.primeFactors := by
  unfold rad
  ext q
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq hdvd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have heq := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
    rw [heq]
    exact Nat.mem_primeFactors.mp hp
  · rintro ⟨hq, hdvd, hD0⟩
    have hq_mem : q ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hD0⟩
    refine ⟨hq, Finset.dvd_prod_of_mem _ hq_mem, (rad_pos D).ne'⟩

lemma rad_coprime_iff (t D : ℕ) (hD : 0 < D) : Nat.Coprime t (rad D) ↔ Nat.Coprime t D := by
  have h1 : ∀ n : ℕ, 0 < n → (Nat.Coprime t n ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ t) := by
    intro n hn
    constructor
    · intro hc p hp hpt
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hpd : p ∣ Nat.gcd t n := Nat.dvd_gcd hpt hpn
      rw [hc.gcd_eq_one] at hpd
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hpd
    · intro h
      by_contra hc
      have hg : Nat.gcd t n ≠ 1 := hc
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
      have hpt : p ∣ t := hpg.trans (Nat.gcd_dvd_left t n)
      have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_right t n)
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩) hpt
  rw [h1 (rad D) (rad_pos D), h1 D hD, rad_primeFactors]

lemma rad_eq_self_of_squarefree {V : ℕ} (hV : Squarefree V) : rad V = V := by
  unfold rad
  exact Nat.prod_primeFactors_of_squarefree hV

lemma totient_ratio_eq_prod (n : ℕ) (hn : 0 < n) :
    ((Nat.totient n : ℝ) / (n : ℝ)) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq : ((Nat.totient n : ℚ) : ℝ) = ((n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      exact_mod_cast h
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hq
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hR, mul_div_cancel_left₀ _ hn0]
  refine Finset.prod_congr rfl fun p _ => by ring

lemma rad_totient_ratio_eq (D : ℕ) (hD : 0 < D) :
    ((Nat.totient (rad D) : ℝ) / (rad D : ℝ)) = (Nat.totient D : ℝ) / (D : ℝ) := by
  rw [totient_ratio_eq_prod (rad D) (rad_pos D), totient_ratio_eq_prod D hD, rad_primeFactors]

lemma rad_kap_eq (D : ℕ) (hD : 0 < D) :
    KcSPC.kap (rad D) = (D : ℝ) / (Nat.totient D : ℝ) := by
  unfold KcSPC.kap
  have h := rad_totient_ratio_eq D hD
  have hr : (rad D : ℝ) ≠ 0 := by exact_mod_cast (rad_pos D).ne'
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hp1 : (Nat.totient (rad D) : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (rad_pos D)).ne'
  have hp2 : (Nat.totient D : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hD).ne'
  rw [div_eq_div_iff hp1 hp2]
  rw [div_eq_div_iff hr hD0] at h
  linarith

noncomputable def SD_fn (D : ℕ) (b : ℤ) : ℝ :=
  (∏ l ∈ (D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b)), ((l : ℝ) / ((l : ℝ) - 1))) *
  (∏ l ∈ (D.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b))), (1 - 1 / ((l : ℝ) - 1) ^ 2))

lemma SD_eq_rad (D : ℕ) (b : ℤ) : SD_fn D b = SD_fn (rad D) b := by
  unfold SD_fn
  rw [rad_primeFactors]

lemma SD_fn_mul_coprime {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (hcop : Nat.Coprime a m) (b : ℤ) :
    SD_fn (a * m) b = SD_fn a b * SD_fn m b := by
  unfold SD_fn
  have hpf : (a * m).primeFactors = a.primeFactors ∪ m.primeFactors :=
    Nat.primeFactors_mul ha.ne' hm.ne'
  have hdisj : Disjoint a.primeFactors m.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop
  rw [hpf, Finset.filter_union, Finset.filter_union]
  have hd1 : Disjoint (a.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b))
      (m.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b)) :=
    Finset.disjoint_filter_filter hdisj
  have hd2 : Disjoint (a.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b)))
      (m.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b))) :=
    Finset.disjoint_filter_filter hdisj
  rw [Finset.prod_union hd1, Finset.prod_union hd2]
  ring

lemma SD_fn_prime {p : ℕ} (hp : Nat.Prime p) (b : ℤ) :
    SD_fn p b = if (p : ℤ) ∣ b then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  unfold SD_fn
  rw [hp.primeFactors]
  split_ifs with h
  · rw [Finset.filter_singleton, if_pos h, Finset.filter_singleton, if_neg (not_not.mpr h)]
    simp
  · rw [Finset.filter_singleton, if_neg h, Finset.filter_singleton, if_pos h]
    simp

lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (h1 i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr ha1)]

lemma sum_inv_sq_ge_five_le (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 3 := by
  by_cases hE : S = ∅
  · subst hE; norm_num
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
  set M := S.max' hne
  have hsub : S ⊆ Finset.Icc 5 M := fun p hp => Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
  have h1 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
      ∑ p ∈ Finset.Icc 5 M, ((1 : ℝ) / ((p : ℝ) - 2) - (1 : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have heq : (1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
      field_simp [hp1.ne', hp2.ne']; ring
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∀ k : ℕ, 4 ≤ k →
      ∑ p ∈ Finset.Icc 5 k, ((1 : ℝ) / ((p : ℝ) - 2) - (1 : ℝ) / ((p : ℝ) - 1)) =
        1 / 3 - 1 / ((k : ℝ) - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have : Finset.Icc 5 4 = ∅ := by decide
      rw [this]; norm_num
    | succ m hm ih =>
      have hIcc : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 5 m := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      push_cast; ring
  have hM4 : 4 ≤ M := by
    have := hS (S.max' hne) (Finset.max'_mem S hne)
    omega
  have h3 := htel M hM4
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (4 : ℝ) ≤ M := by exact_mod_cast hM4
    linarith
  have h4 : 0 ≤ (1 : ℝ) / ((M : ℝ) - 1) := by positivity
  linarith

lemma sum_inv_sub2_sq_ge_five_le (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) ^ 2 ≤ 1 / 2 := by
  by_cases hE : S = ∅
  · subst hE; norm_num
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
  set M := S.max' hne
  have hsub : S ⊆ Finset.Icc 5 M := fun p hp => Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
  have h1 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) ^ 2 ≤ ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) - 2) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 : ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) - 2) ^ 2 ≤
      ∑ p ∈ Finset.Icc 5 M, ((1 : ℝ) / ((p : ℝ) - 3) - (1 : ℝ) / ((p : ℝ) - 2)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hp3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    have heq : (1 : ℝ) / ((p : ℝ) - 3) - 1 / ((p : ℝ) - 2) = 1 / (((p : ℝ) - 3) * ((p : ℝ) - 2)) := by
      field_simp [hp2.ne', hp3.ne']; ring
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∀ k : ℕ, 4 ≤ k →
      ∑ p ∈ Finset.Icc 5 k, ((1 : ℝ) / ((p : ℝ) - 3) - (1 : ℝ) / ((p : ℝ) - 2)) =
        1 / 2 - 1 / ((k : ℝ) - 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have : Finset.Icc 5 4 = ∅ := by decide
      rw [this]; norm_num
    | succ m hm ih =>
      have hIcc : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 5 m := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      push_cast; ring
  have hM4 : 4 ≤ M := by
    have := hS (S.max' hne) (Finset.max'_mem S hne)
    omega
  have h3 := htel M hM4
  have hM2 : (0 : ℝ) < (M : ℝ) - 2 := by
    have : (4 : ℝ) ≤ M := by exact_mod_cast hM4
    linarith
  have h4 : 0 ≤ (1 : ℝ) / ((M : ℝ) - 2) := by positivity
  linarith

lemma SD_ge_one (D : ℕ) (b : ℤ) (h2D : 2 ∣ D) (hD : 0 < D) (hb : Even b) :
    1 ≤ SD_fn D b := by
  unfold SD_fn
  set A := D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b)
  set B := D.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b))
  have h2b : (2 : ℤ) ∣ b := by rcases hb with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  have h2A : 2 ∈ A := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2D, hD.ne'⟩, h2b⟩
  have hA_ge : (2 : ℝ) ≤ ∏ l ∈ A, ((l : ℝ) / ((l : ℝ) - 1)) := by
    rw [← Finset.mul_prod_erase A _ h2A]
    have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [h2val]
    have hrest : 1 ≤ ∏ l ∈ A.erase 2, ((l : ℝ) / ((l : ℝ) - 1)) := by
      refine real_one_le_prod _ _ fun l hl => ?_
      have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).1
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hp.two_le
      rw [one_le_div (by linarith)]; linarith
    linarith
  have hB_ge : (1 / 2 : ℝ) ≤ ∏ l ∈ B, (1 - 1 / ((l : ℝ) - 1) ^ 2) := by
    set B5 := B.erase 3
    have hB5_ge5 : ∀ p ∈ B5, 5 ≤ p := by
      intro p hp
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hpf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
      have hprime := Nat.prime_of_mem_primeFactors hpf.1
      have hp2 : p ≠ 2 := fun heq => hpf.2 (heq ▸ h2b)
      have hp4 : p ≠ 4 := fun heq => (by decide : ¬ Nat.Prime 4) (heq ▸ hprime)
      have := hprime.two_le
      omega
    have hB5_prod : (2 / 3 : ℝ) ≤ ∏ l ∈ B5, (1 - 1 / ((l : ℝ) - 1) ^ 2) := by
      have h1 := prod_one_sub_ge_one_sub_sum B5 (fun l => 1 / ((l : ℝ) - 1) ^ 2)
        (fun l _ => by positivity)
        (fun l hl => by
          have : (5 : ℝ) ≤ l := by exact_mod_cast hB5_ge5 l hl
          rw [div_le_one (by nlinarith)]; nlinarith)
      have h2 := sum_inv_sq_ge_five_le B5 hB5_ge5
      linarith
    by_cases h3B : 3 ∈ B
    · rw [← Finset.mul_prod_erase B _ h3B]
      have h3v : (1 : ℝ) - 1 / (((3 : ℕ) : ℝ) - 1) ^ 2 = 3 / 4 := by norm_num
      rw [h3v]
      linarith
    · have : B5 = B := Finset.erase_eq_of_notMem h3B
      rw [← this]; linarith
  nlinarith

lemma SD_pos (D : ℕ) (b : ℤ) (h2D : 2 ∣ D) (hD : 0 < D) (hb : Even b) :
    0 < SD_fn D b := by linarith [SD_ge_one D b h2D hD hb]

/-- `Nat.Coprime (Int.natAbs x) V ↔ IsUnit (x : ZMod V)`. -/
lemma coprime_natAbs_iff_isUnit (x : ℤ) (V : ℕ) [NeZero V] :
    Nat.Coprime (Int.natAbs x) V ↔ IsUnit (x : ZMod V) := by
  have hVpos : 0 < V := NeZero.pos V
  set r : ℕ := (x % (V : ℤ)).toNat
  have hr_mod : (r : ℤ) = x % (V : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hVpos.ne'))
  have hr_zmod : (r : ZMod V) = (x : ZMod V) := by
    have hcast : ((r : ℤ) : ZMod V) = (x : ZMod V) := by
      rw [hr_mod]
      exact ZMod.intCast_mod x V
    simpa using hcast
  rw [← hr_zmod, ZMod.isUnit_iff_coprime]
  have hgcd : Nat.gcd r V = Nat.gcd (Int.natAbs x) V := by
    have h1 : Int.gcd (r : ℤ) (V : ℤ) = Int.gcd x (V : ℤ) := by
      rw [hr_mod]
      exact Int.gcd_emod x (V : ℤ)
    simpa [Int.gcd] using h1
  unfold Nat.Coprime
  rw [hgcd]

/-- Good residue classes modulo `V` as a subset of `Finset.range V`. -/
def GV (V : ℕ) (b sgn : ℤ) : Finset ℕ :=
  (Finset.range V).filter (fun c =>
    Nat.Coprime c V ∧ Nat.Coprime (Int.natAbs (b + sgn * (c : ℤ))) V)

/-- Good residue classes in `ZMod V`. -/
def GVZ (V : ℕ) [NeZero V] (b sgn : ℤ) : Finset (ZMod V) :=
  Finset.univ.filter (fun c : ZMod V => IsUnit c ∧ IsUnit ((b : ZMod V) + (sgn : ZMod V) * c))

lemma GV_card_eq_GVZ_card (V : ℕ) [NeZero V] (b sgn : ℤ) :
    (GV V b sgn).card = (GVZ V b sgn).card := by
  refine Finset.card_bij (fun c _ => (c : ZMod V)) ?_ ?_ ?_
  · intro c hc
    simp only [GV, Finset.mem_filter, Finset.mem_range] at hc
    simp only [GVZ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(ZMod.isUnit_iff_coprime c V).mpr hc.2.1, ?_⟩
    have h := (coprime_natAbs_iff_isUnit (b + sgn * (c : ℤ)) V).mp hc.2.2
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
  · intro c1 hc1 c2 hc2 heq
    simp only [GV, Finset.mem_filter, Finset.mem_range] at hc1 hc2
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hc1.1, ZMod.val_natCast_of_lt hc2.1] at hv
    exact hv
  · intro z hz
    simp only [GVZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    simp only [GV, Finset.mem_filter, Finset.mem_range]
    have hu1 : IsUnit ((z.val : ℕ) : ZMod V) := by rw [ZMod.natCast_zmod_val]; exact hz.1
    refine ⟨z.val_lt, (ZMod.isUnit_iff_coprime z.val V).mp hu1, ?_⟩
    rw [coprime_natAbs_iff_isUnit]
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hz.2

lemma crt_mem_GVZ_iff {a m : ℕ} [NeZero a] [NeZero m] (hcop : Nat.Coprime a m) (b sgn : ℤ) :
    haveI : NeZero (a * m) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne m)⟩
    ∀ c : ZMod (a * m),
      c ∈ GVZ (a * m) b sgn ↔
        (ZMod.chineseRemainder hcop c).1 ∈ GVZ a b sgn ∧
        (ZMod.chineseRemainder hcop c).2 ∈ GVZ m b sgn := by
  haveI : NeZero (a * m) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne m)⟩
  let e := ZMod.chineseRemainder hcop
  intro c
  simp only [GVZ, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmap : e ((b : ZMod (a * m)) + (sgn : ZMod (a * m)) * c) =
      ((b : ZMod a) + (sgn : ZMod a) * (e c).1, (b : ZMod m) + (sgn : ZMod m) * (e c).2) := by
    apply Prod.ext
    · change (e ((b : ZMod (a * m)) + (sgn : ZMod (a * m)) * c)).1 = _
      rw [map_add, map_mul, map_intCast, map_intCast]; rfl
    · change (e ((b : ZMod (a * m)) + (sgn : ZMod (a * m)) * c)).2 = _
      rw [map_add, map_mul, map_intCast, map_intCast]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : IsUnit (e c) := h1.map e.toRingHom
    have h2' : IsUnit (e ((b : ZMod (a * m)) + (sgn : ZMod (a * m)) * c)) := h2.map e.toRingHom
    rw [Prod.isUnit_iff] at h1'
    rw [hmap, Prod.isUnit_iff] at h2'
    exact ⟨⟨h1'.1, h2'.1⟩, ⟨h1'.2, h2'.2⟩⟩
  · rintro ⟨⟨h1a, h2a⟩, ⟨h1m, h2m⟩⟩
    have h1' : IsUnit (e c) := Prod.isUnit_iff.mpr ⟨h1a, h1m⟩
    have h2' : IsUnit (e ((b : ZMod (a * m)) + (sgn : ZMod (a * m)) * c)) := by
      rw [hmap]; exact Prod.isUnit_iff.mpr ⟨h2a, h2m⟩
    have hc1 := h1'.map e.symm.toRingHom
    have hc2 := h2'.map e.symm.toRingHom
    simpa [e] using And.intro hc1 hc2

lemma GVZ_card_mul_coprime {a m : ℕ} [NeZero a] [NeZero m] (hcop : Nat.Coprime a m) (b sgn : ℤ) :
    haveI : NeZero (a * m) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne m)⟩
    (GVZ (a * m) b sgn).card = (GVZ a b sgn).card * (GVZ m b sgn).card := by
  haveI : NeZero (a * m) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne m)⟩
  let e := ZMod.chineseRemainder hcop
  have hmem := crt_mem_GVZ_iff hcop b sgn
  rw [← Finset.card_product]
  refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_product]
    exact (hmem c).mp hc
  · intro c1 _ c2 _ h
    exact e.injective h
  · intro p hp
    rw [Finset.mem_product] at hp
    refine ⟨e.symm p, (hmem (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
    simpa [e] using hp

lemma GVZ_card_prime {p : ℕ} (hp : Nat.Prime p) (b sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ((GVZ p b sgn).card : ℝ) = if (p : ℤ) ∣ b then (p : ℝ) - 1 else (p : ℝ) - 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  let bad : Finset (ZMod p) := {0, -(sgn : ZMod p)⁻¹ * (b : ZMod p)}
  have hcompl : GVZ p b sgn = Finset.univ \ bad := by
    ext c
    simp only [GVZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, bad, not_or]
    have hu : ∀ x : ZMod p, IsUnit x ↔ x ≠ 0 := fun x => isUnit_iff_ne_zero
    rw [hu, hu]
    have hinv : (sgn : ZMod p) * (sgn : ZMod p)⁻¹ = 1 := by
      rcases hsgn with rfl | rfl <;> simp
    constructor
    · rintro ⟨hc0, hbc⟩
      refine ⟨hc0, ?_⟩
      intro heq
      apply hbc
      rw [heq]
      calc (b : ZMod p) + (sgn : ZMod p) * (-(sgn : ZMod p)⁻¹ * (b : ZMod p))
          = (b : ZMod p) - ((sgn : ZMod p) * (sgn : ZMod p)⁻¹) * (b : ZMod p) := by ring
        _ = 0 := by rw [hinv]; ring
    · rintro ⟨hc0, hc1⟩
      refine ⟨hc0, ?_⟩
      intro h0
      apply hc1
      have hmul : (sgn : ZMod p)⁻¹ * ((b : ZMod p) + (sgn : ZMod p) * c) = 0 := by rw [h0, mul_zero]
      have hinv2 : (sgn : ZMod p)⁻¹ * (sgn : ZMod p) = 1 := by
        rcases hsgn with rfl | rfl <;> simp
      linear_combination hmul - c * hinv2
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  split_ifs with hdiv
  · have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hdiv
    have hbad1 : bad.card = 1 := by simp [bad, hb0]
    rw [hbad1, Nat.cast_sub hp.one_le]; norm_num
  · have hbne : (b : ZMod p) ≠ 0 := fun h0 => hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
    have hne : (0 : ZMod p) ≠ -(sgn : ZMod p)⁻¹ * (b : ZMod p) := by
      intro h0
      apply hbne
      have hmul := congrArg (fun x => (sgn : ZMod p) * x) h0
      rcases hsgn with rfl | rfl <;> simp_all
    have hbad2 : bad.card = 2 := Finset.card_pair hne
    rw [hbad2, Nat.cast_sub hp.two_le]; norm_num

/-- Exact formula for `(GV V b sgn).card` for squarefree `V`. -/
lemma GV_card_eq_formula {V : ℕ} (hV : Squarefree V) (b sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ((GV V b sgn).card : ℝ) = ((Nat.totient V : ℝ) ^ 2 / (V : ℝ)) * SD_fn V b := by
  have hmain : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ((GV (∏ p ∈ S, p) b sgn).card : ℝ) =
        ((Nat.totient (∏ p ∈ S, p) : ℝ) ^ 2 / ((∏ p ∈ S, p : ℕ) : ℝ)) * SD_fn (∏ p ∈ S, p) b := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h1 : GV 1 b sgn = {0} := by
        ext c; simp [GV]
      simp [h1, SD_fn]
    | insert a s ha ih =>
      intro hS
      have ha_p : Nat.Prime a := hS a (Finset.mem_insert_self a s)
      have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      set M0 := ∏ p ∈ s, p
      have hM0_pos : 0 < M0 := Finset.prod_pos fun p hp => (hs_p p hp).pos
      haveI : NeZero a := ⟨ha_p.ne_zero⟩
      haveI : NeZero M0 := ⟨hM0_pos.ne'⟩
      haveI : NeZero (a * M0) := ⟨mul_ne_zero ha_p.ne_zero hM0_pos.ne'⟩
      have hcop : Nat.Coprime a M0 :=
        Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun heq => ha (heq ▸ hp))
      rw [Finset.prod_insert ha, GV_card_eq_GVZ_card, GVZ_card_mul_coprime hcop,
        ← GV_card_eq_GVZ_card M0, Nat.cast_mul, ih hs_p, GVZ_card_prime ha_p b sgn hsgn,
        Nat.totient_mul hcop, SD_fn_mul_coprime ha_p.pos hM0_pos hcop, SD_fn_prime ha_p b]
      have ha_totR : (Nat.totient a : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.totient_prime ha_p, Nat.cast_sub ha_p.one_le]; norm_num
      have ha1 : (a : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha_p.two_le
        linarith
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha_p.ne_zero
      have hM0R : (M0 : ℝ) ≠ 0 := by exact_mod_cast hM0_pos.ne'
      have hcast1 : ((a * M0 : ℕ) : ℝ) = (a : ℝ) * (M0 : ℝ) := Nat.cast_mul a M0
      have hcast2 : ((a.totient * M0.totient : ℕ) : ℝ) = (a.totient : ℝ) * (M0.totient : ℝ) := Nat.cast_mul _ _
      split_ifs <;> rw [hcast1, hcast2, ha_totR] <;> field_simp [ha0, ha1, hM0R] <;> ring
  have heq : ∏ p ∈ V.primeFactors, p = V := Nat.prod_primeFactors_of_squarefree hV
  have hres := hmain V.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rwa [heq] at hres

/-- Exact formula for `(GV D b sgn).card` for ANY positive `D` (not just squarefree). -/
lemma GD_card_eq_formula {D : ℕ} (hD : 0 < D) (b sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ((GV D b sgn).card : ℝ) = ((Nat.totient D : ℝ) ^ 2 / (D : ℝ)) * SD_fn D b := by
  set V := rad D
  have hV_pos : 0 < V := rad_pos D
  have hV_sqf : Squarefree V := rad_squarefree D
  have hV_dvd : V ∣ D := rad_dvd D hD
  haveI : NeZero V := ⟨hV_pos.ne'⟩
  have hcard : (GV D b sgn).card = (D / V) * (GV V b sgn).card := by
    rw [← Finset.card_range (D / V), ← Finset.card_product]
    refine Finset.card_bij (fun c _ => (c / V, c % V)) ?_ ?_ ?_
    · intro c hc
      simp only [GV, Finset.mem_filter, Finset.mem_range] at hc
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨(Nat.div_lt_iff_lt_mul hV_pos).mpr (by rw [Nat.div_mul_cancel hV_dvd]; exact hc.1), ?_⟩
      simp only [GV, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt c hV_pos, ?_, ?_⟩
      · have h1 : Nat.Coprime c V := (rad_coprime_iff c D hD).mpr hc.2.1
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
        exact h1.symm.gcd_eq_one
      · have h2 : Nat.Coprime (b + sgn * (c : ℤ)).natAbs V := (rad_coprime_iff _ D hD).mpr hc.2.2
        rw [coprime_natAbs_iff_isUnit] at h2 ⊢
        have hmod : ((c % V : ℕ) : ZMod V) = (c : ZMod V) := ZMod.natCast_mod c V
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, hmod] using h2
    · intro c1 _ c2 _ h
      simp only [Prod.mk.injEq] at h
      have e1 := Nat.div_add_mod c1 V
      have e2 := Nat.div_add_mod c2 V
      rw [h.1, h.2] at e1
      omega
    · intro qr hqr
      rw [Finset.mem_product, Finset.mem_range] at hqr
      rcases hqr with ⟨hq, hr⟩
      simp only [GV, Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨qr.1 * V + qr.2, ?_, ?_⟩
      · simp only [GV, Finset.mem_filter, Finset.mem_range]
        have hlt : qr.1 * V + qr.2 < D := by
          have h1 : (qr.1 + 1) * V ≤ (D / V) * V := Nat.mul_le_mul_right V hq
          rw [Nat.div_mul_cancel hV_dvd] at h1
          linarith [hr.1]
        refine ⟨hlt, ?_, ?_⟩
        · rw [← rad_coprime_iff _ D hD]
          have hmod : (qr.1 * V + qr.2) % V = qr.2 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
          exact hr.2.1.gcd_eq_one
        · rw [← rad_coprime_iff _ D hD, coprime_natAbs_iff_isUnit]
          have h2 := (coprime_natAbs_iff_isUnit _ V).mp hr.2.2
          simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self] using h2
      · ext
        · dsimp only
          rw [mul_comm qr.1 V, Nat.mul_add_div hV_pos, Nat.div_eq_of_lt hr.1, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
  rw [hcard, Nat.cast_mul, GV_card_eq_formula hV_sqf b sgn hsgn,
    Nat.cast_div hV_dvd (by exact_mod_cast hV_pos.ne'), ← SD_eq_rad D b]
  have htot : (Nat.totient V : ℝ) / (V : ℝ) = (Nat.totient D : ℝ) / (D : ℝ) := rad_totient_ratio_eq D hD
  have hVR : (V : ℝ) ≠ 0 := by exact_mod_cast hV_pos.ne'
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hVtot : (Nat.totient V : ℝ) = (V : ℝ) * ((Nat.totient D : ℝ) / (D : ℝ)) := by
    rw [← htot]; field_simp [hVR]
  rw [hVtot]
  field_simp [hVR, hDR]

/-! ### Part 2: Progression prime-square sum via `GrhProgressionError` -/

lemma ap_sq_w_sum_coprime (A : ℝ) (hA : 1 ≤ A) :
    ∃ (C : ℝ) (M0 : ℕ), 0 < C ∧ 16 ≤ M0 ∧ ∀ (M D r : ℕ), M0 ≤ M → 1 ≤ D →
      (D : ℝ) ≤ (Real.log (M : ℝ)) ^ A → Nat.Coprime r D →
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % D = r % D), (KcSPC.w m) ^ 2 ≤
        C * ((M : ℝ) / (Nat.totient D : ℝ)) * Real.log (M : ℝ) := by
  obtain ⟨Cg, hCg, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError
    (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧
      2 * (Real.log x) ^ A ≤ x ∧
      Cg * (Real.log x) ^ A * (2 * Real.log x) ^ 2 ≤ Real.sqrt x := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (2 * A) by positivity)
    have h2 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (4 * (A + 2)) by positivity)
    have hA0 : 0 < A := by linarith
    have hev1 : ∀ᶠ x : ℝ in Filter.atTop, 2 * (Real.log x) ^ A ≤ x := by
      have hpow : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ (1 / 2) ^ (1 / A) * x ^ (1 / (2 * A)) := by
        filter_upwards [h1.bound (show (0 : ℝ) < (1 / 2) ^ (1 / A) by positivity),
          Filter.eventually_ge_atTop (16 : ℝ)] with x hx hx16
        have hx0 : 0 < x := by linarith
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
        exact hx
      filter_upwards [hpow, Filter.eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hx0 : 0 < x := by linarith
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hle := Real.rpow_le_rpow hlog0 hx hA0.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_mul hx0.le] at hle
      have e1 : (1 / A) * A = 1 := by field_simp [hA0.ne']
      have e2 : (1 / (2 * A)) * A = 1 / 2 := by field_simp [hA0.ne']
      rw [e1, e2, Real.rpow_one] at hle
      have hx12 : x ^ (1 / 2 : ℝ) ≤ x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith
    have hev2 : ∀ᶠ x : ℝ in Filter.atTop, Cg * (Real.log x) ^ A * (2 * Real.log x) ^ 2 ≤ Real.sqrt x := by
      let c0 : ℝ := (1 / (4 * Cg)) ^ (1 / (A + 2))
      have hc0 : 0 < c0 := by positivity
      have hpow : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ c0 * x ^ (1 / (4 * (A + 2))) := by
        filter_upwards [h2.bound hc0, Filter.eventually_ge_atTop (16 : ℝ)] with x hx hx16
        have hx0 : 0 < x := by linarith
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
        exact hx
      filter_upwards [hpow, Filter.eventually_ge_atTop (16 : ℝ)] with x hx hx16
      have hx0 : 0 < x := by linarith
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hle := Real.rpow_le_rpow hlog0 hx (by linarith : 0 ≤ A + 2)
      rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / (4 * Cg)),
        ← Real.rpow_mul hx0.le] at hle
      have hAp2 : A + 2 ≠ 0 := by linarith
      have e1 : (1 / (A + 2)) * (A + 2) = 1 := by field_simp [hAp2]
      have e2 : (1 / (4 * (A + 2))) * (A + 2) = 1 / 4 := by field_simp [hAp2]
      rw [e1, e2, Real.rpow_one] at hle
      have hlog_add : (Real.log x) ^ A * (Real.log x) ^ 2 = (Real.log x) ^ (A + 2) := by
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add (Real.log_pos (by linarith))]; norm_num
      have hx14 : x ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by norm_num)
      have h4Cg : 4 * Cg * ((1 / (4 * Cg)) * x ^ (1 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
        field_simp [hCg.ne']
      calc Cg * (Real.log x) ^ A * (2 * Real.log x) ^ 2
          = 4 * Cg * ((Real.log x) ^ A * (Real.log x) ^ 2) := by ring
        _ = 4 * Cg * (Real.log x) ^ (A + 2) := by rw [hlog_add]
        _ ≤ 4 * Cg * ((1 / (4 * Cg)) * x ^ (1 / 4 : ℝ)) := by gcongr
        _ = x ^ (1 / 4 : ℝ) := h4Cg
        _ ≤ Real.sqrt x := hx14
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), hev1, hev2] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨2, max (Nat.ceil X0) 16, by norm_num, le_max_right _ _, ?_⟩
  intro M D r hM hD hDA hcop
  have hM16 : 16 ≤ M := le_trans (le_max_right _ _) hM
  have hMX0 : X0 ≤ (M : ℝ) := (Nat.le_ceil X0).trans (by exact_mod_cast (le_trans (le_max_left _ _) hM))
  obtain ⟨hM16R, h2logA, hCg_bd⟩ := hX0 (M : ℝ) hMX0
  have hMpos : (0 : ℝ) < M := by linarith
  have hLpos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr hD
  have hphi_le : (Nat.totient D : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.totient_le D
  have h2DM_le : 2 * (D : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    have h2D : 2 * (D : ℝ) ≤ (M : ℝ) := by linarith
    nlinarith
  have hlog2DM : Real.log (2 * (D : ℝ) * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    have h2 := Real.log_le_log (by positivity) h2DM_le
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have herr_le : Cg * Real.sqrt (M : ℝ) * (Real.log (2 * (D : ℝ) * (M : ℝ))) ^ 2 ≤
      (M : ℝ) / (Nat.totient D : ℝ) := by
    have h1 : Cg * (Nat.totient D : ℝ) * (Real.log (2 * (D : ℝ) * (M : ℝ))) ^ 2 ≤ Real.sqrt (M : ℝ) := by
      have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD
      have hsq : (Real.log (2 * (D : ℝ) * (M : ℝ))) ^ 2 ≤ (2 * Real.log (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) hlog2DM 2
      have hphiA : (Nat.totient D : ℝ) ≤ (Real.log (M : ℝ)) ^ A := hphi_le.trans hDA
      have hm1 : Cg * (Nat.totient D : ℝ) ≤ Cg * (Real.log (M : ℝ)) ^ A :=
        mul_le_mul_of_nonneg_left hphiA hCg.le
      calc Cg * (Nat.totient D : ℝ) * (Real.log (2 * (D : ℝ) * (M : ℝ))) ^ 2
          ≤ Cg * (Real.log (M : ℝ)) ^ A * (2 * Real.log (M : ℝ)) ^ 2 :=
            mul_le_mul hm1 hsq (sq_nonneg _) (by positivity)
        _ ≤ Real.sqrt (M : ℝ) := hCg_bd
    rw [le_div_iff₀ hphi_pos]
    calc Cg * Real.sqrt (M : ℝ) * (Real.log (2 * (D : ℝ) * (M : ℝ))) ^ 2 * (Nat.totient D : ℝ)
        = Real.sqrt (M : ℝ) * (Cg * (Nat.totient D : ℝ) * (Real.log (2 * (D : ℝ) * (M : ℝ))) ^ 2) := by ring
      _ ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = (M : ℝ) := Real.mul_self_sqrt hMpos.le
  have hgrh_app := hGrh D r M hD hcop (by omega)
  have hsum_lam : ∑ m ∈ (Finset.range (M + 1)).filter (fun m => m % D = r % D),
      (ArithmeticFunction.vonMangoldt m : ℝ) ≤ 2 * ((M : ℝ) / (Nat.totient D : ℝ)) := by
    have h1 := (abs_le.mp hgrh_app).2
    linarith
  have hsub : (Finset.Icc 1 M).filter (fun m => m % D = r % D) ⊆
      (Finset.range (M + 1)).filter (fun m => m % D = r % D) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    exact ⟨by omega, hm.2⟩
  calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % D = r % D), (KcSPC.w m) ^ 2
      ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % D = r % D),
          Real.log (M : ℝ) * (ArithmeticFunction.vonMangoldt m : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmI := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1)
        unfold KcSPC.w
        split_ifs with hp
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sq]
          have hml : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
            Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hmI.2)
          exact mul_le_mul_of_nonneg_right hml (Real.log_natCast_nonneg m)
        · simp only [zero_pow (by norm_num : 2 ≠ 0)]
          exact mul_nonneg hLpos.le ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log (M : ℝ) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % D = r % D),
          (ArithmeticFunction.vonMangoldt m : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (M : ℝ) * ∑ m ∈ (Finset.range (M + 1)).filter (fun m => m % D = r % D),
          (ArithmeticFunction.vonMangoldt m : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hLpos.le
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log (M : ℝ) * (2 * ((M : ℝ) / (Nat.totient D : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_lam hLpos.le
    _ = 2 * ((M : ℝ) / (Nat.totient D : ℝ)) * Real.log (M : ℝ) := by ring

/-! ### Part 3: Progression twin-prime Selberg sieve (`ap_pair_sieve`) -/

section ApSieve

open Conjectures.Goldbach.ShiftPairSieve.Foundation OAI.Problem337

noncomputable def apShiftSieve (D r0 d U P : ℕ) (he : 2 ∣ d) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Finset.range U) (fun u => (D * u + r0) * (D * u + r0 + d)) P hP
    (goldbachSieveDensity d) (goldbachSieveDensity_isMultiplicative d)
    (fun p hp _ => goldbachSieveDensity_prime_pos d p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one d p hp (fun _ => he))

lemma apShiftSieve_remainder (D r0 d U P j : ℕ) (he : 2 ∣ d) (hP : Squarefree P)
    (hjD : Nat.Coprime j D) [NeZero j] :
    |(apShiftSieve D r0 d U P he hP).rem j| ≤ goldbachSieveRootCount d j := by
  classical
  let pred : ZMod j → Prop := fun x =>
    ((D : ZMod j) * x + (r0 : ZMod j)) * ((D : ZMod j) * x + (r0 : ZMod j) + (d : ZMod j)) = 0
  have hIco : Finset.range U = Finset.Ico 0 (0 + U) := by
    ext u; simp [Finset.mem_range, Finset.mem_Ico]
  have hf : (Finset.range U).filter (fun u => j ∣ (D * u + r0) * (D * u + r0 + d)) =
      (Finset.Ico 0 (0 + U)).filter (fun u : ℕ => pred (u : ZMod j)) := by
    rw [hIco]
    apply Finset.filter_congr
    intro u _
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [pred]; push_cast; rfl
  have hcard_eq : (Finset.univ.filter pred).card = goldbachSieveRootCount d j := by
    rw [goldbachSieveRootCount_eq_filter_card]
    have hDunit : IsUnit (D : ZMod j) := (ZMod.isUnit_iff_coprime D j).mpr hjD.symm
    obtain ⟨uD, huD⟩ := hDunit
    let uInv : ZMod j := ((uD⁻¹ : (ZMod j)ˣ) : ZMod j)
    have hInvL : uInv * (D : ZMod j) = 1 := by
      dsimp [uInv]; rw [← huD]; exact Units.inv_mul uD
    have hInvR : (D : ZMod j) * uInv = 1 := by
      dsimp [uInv]; rw [← huD]; exact Units.mul_inv uD
    refine Finset.card_bij (fun x _ => -((D : ZMod j) * x + (r0 : ZMod j))) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred] at hx ⊢
      linear_combination -hx
    · intro x1 _ x2 _ heq
      have h1 : (D : ZMod j) * x1 = (D : ZMod j) * x2 := by linear_combination -heq
      linear_combination uInv * h1 + (x2 - x1) * hInvL
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let x : ZMod j := uInv * (-y - (r0 : ZMod j))
      have hDx : (D : ZMod j) * x + (r0 : ZMod j) = -y := by
        dsimp [x]
        linear_combination (-y - (r0 : ZMod j)) * hInvR
      refine ⟨x, ?_, by rw [hDx, neg_neg]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred, hDx]
      linear_combination -hy
  unfold apShiftSieve
  rw [PrimePairSieve.imageSieve_rem, hf, Finset.card_range]
  have h := zmod_predicate_Ico_discrepancy j pred 0 U
  rw [hcard_eq] at h
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using h

lemma ap_sifted_bound (D r0 d U P z : ℕ) (he : 2 ∣ d) (hP : Squarefree P)
    (hPD : Nat.Coprime P D) (hz : 1 ≤ z) :
    (((Finset.range U).filter (fun u => P.Coprime ((D * u + r0) * (D * u + r0 + d)))).card : ℝ) ≤
      (U : ℝ) / GoldbachSelberg.denominator d P z + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  let s := apShiftSieve D r0 d U P he hP
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator d P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply Finset.sum_congr rfl
    intro l _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha b hb
    change a ∈ P.divisors at ha
    change b ∈ P.divisors at hb
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    let : NeZero (a.lcm b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have hlcm_dvd : a.lcm b ∣ P := Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    have hlcm_cop : Nat.Coprime (a.lcm b) D := Nat.Coprime.coprime_dvd_left hlcm_dvd hPD
    have ha' := goldbachSieveRootCount_le_two_pow d a (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
    have hb' := goldbachSieveRootCount_le_two_pow d b (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
    calc |(s.rem (a.lcm b))|
        ≤ (goldbachSieveRootCount d (a.lcm b) : ℝ) := apShiftSieve_remainder D r0 d U P _ he hP hlcm_cop
      _ ≤ _ := by exact_mod_cast (goldbachSieveRootCount_lcm_le d a b).trans (Nat.mul_le_mul ha' hb'))
  rw [hnorm] at h
  have hs : s.siftedSum =
      (((Finset.range U).filter (fun u => P.Coprime ((D * u + r0) * (D * u + r0 + d)))).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hm : s.totalMass = (U : ℝ) := by change ((Finset.range U).card : ℝ) = U; simp
  rwa [hs, hm] at h

/-- Comparison of Selberg denominators when dropping primes dividing `D` from `Q = primorial y`. -/
lemma denominator_coprime_compare (d Q R z : ℕ) (he : 2 ∣ d) (hQ : Squarefree Q)
    (hRQ : R ∣ Q) :
    let P := Q / R
    GoldbachSelberg.denominator d Q z ≤
      GoldbachSelberg.denominator d P z *
        ∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹ := by
  intro P
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ.ne_zero
  have hPR : P * R = Q := Nat.div_mul_cancel hRQ
  have hP_pos : 0 < P := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hPR; exact hQpos.ne' hPR.symm
  have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hPR; exact hQpos.ne' hPR.symm
  have hPR_cop : Nat.Coprime P R := (Nat.squarefree_mul_iff.mp (hPR.symm ▸ hQ)).1
  have hR_sqf : Squarefree R := hQ.squarefree_of_dvd hRQ
  let g (m : ℕ) : ℝ := goldbachSieveDensity d m * ∏ p ∈ m.primeFactors, (1 - goldbachSieveDensity d p)⁻¹
  have hg_nn : ∀ m : ℕ, 0 ≤ g m := by
    intro m
    have h1 : 0 ≤ goldbachSieveDensity d m := by
      rw [goldbachSieveDensity_apply]; positivity
    have h2 : 0 ≤ ∏ p ∈ m.primeFactors, (1 - goldbachSieveDensity d p)⁻¹ := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hlt := goldbachSieveDensity_prime_lt_one d p hpp (fun _ => he)
      exact inv_nonneg.mpr (by linarith)
    exact mul_nonneg h1 h2
  have hg_mul : ∀ a b : ℕ, Nat.Coprime a b → a ≠ 0 → b ≠ 0 → g (a * b) = g a * g b := by
    intro a b hab ha hb
    unfold g
    rw [(goldbachSieveDensity_isMultiplicative d).map_mul_of_coprime hab,
      Nat.primeFactors_mul ha hb, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
    ring
  have hg_one : g 1 = 1 := by
    unfold g
    rw [(goldbachSieveDensity_isMultiplicative d).map_one]
    simp
  have hg_prime : ∀ p : ℕ, Nat.Prime p → 1 + g p = (1 - goldbachSieveDensity d p)⁻¹ := by
    intro p hp
    unfold g
    rw [hp.primeFactors, Finset.prod_singleton]
    have hlt := goldbachSieveDensity_prime_lt_one d p hp (fun _ => he)
    have hne : 1 - goldbachSieveDensity d p ≠ 0 := by linarith
    field_simp [hne]; ring
  have hdiv_prod : ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
      (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun xy : ℕ × ℕ => xy.1 * xy.2) := by
    intro a b ha hb hab
    ext m
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, ne_eq]
    constructor
    · rintro ⟨hm, _⟩
      refine ⟨(Nat.gcd m a, Nat.gcd m b), ⟨⟨Nat.gcd_dvd_right m a, ha.ne'⟩,
        ⟨Nat.gcd_dvd_right m b, hb.ne'⟩⟩, ?_⟩
      change Nat.gcd m a * Nat.gcd m b = m
      rw [← Nat.Coprime.gcd_mul m hab]
      exact Nat.gcd_eq_left hm
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hx hy, mul_ne_zero ha.ne' hb.ne'⟩
  have hdiv_inj : ∀ {a b : ℕ}, Nat.Coprime a b →
      Set.InjOn (fun xy : ℕ × ℕ => xy.1 * xy.2) ↑(a.divisors ×ˢ b.divisors) := by
    intro a b hab xy1 hxy1 xy2 hxy2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hxy1 hxy2
    change xy1.1 * xy1.2 = xy2.1 * xy2.2 at heq
    have hc1 : Nat.Coprime xy1.1 xy2.2 :=
      Nat.Coprime.coprime_dvd_left hxy1.1.1 (Nat.Coprime.coprime_dvd_right hxy2.2.1 hab)
    have hc2 : Nat.Coprime xy2.1 xy1.2 :=
      Nat.Coprime.coprime_dvd_left hxy2.1.1 (Nat.Coprime.coprime_dvd_right hxy1.2.1 hab)
    have hx1 : xy1.1 ∣ xy2.1 := hc1.dvd_of_dvd_mul_right ⟨xy1.2, heq.symm⟩
    have hx2 : xy2.1 ∣ xy1.1 := hc2.dvd_of_dvd_mul_right ⟨xy2.2, heq⟩
    have hxe : xy1.1 = xy2.1 := Nat.dvd_antisymm hx1 hx2
    have hxy1_pos : 0 < xy1.1 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hxy1.1)
    have hye : xy1.2 = xy2.2 := Nat.eq_of_mul_eq_mul_left hxy1_pos (hxe ▸ heq)
    exact Prod.ext hxe hye
  have hR_sum : ∑ m2 ∈ R.divisors, g m2 = ∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹ := by
    have hprod_expand : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
        ∑ m ∈ (∏ p ∈ S, p).divisors, g m = ∏ p ∈ S, (1 + g p) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [hg_one]
      | insert a s ha ih =>
        intro hS
        have ha_p := hS a (Finset.mem_insert_self a s)
        have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
        set M0 := ∏ p ∈ s, p
        have hM0_pos : 0 < M0 := Finset.prod_pos fun p hp => (hs_p p hp).pos
        have hcop : Nat.Coprime a M0 :=
          Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes ha_p (hs_p p hp)).mpr (fun h => ha (h ▸ hp))
        rw [Finset.prod_insert ha, Finset.prod_insert ha, hdiv_prod ha_p.pos hM0_pos hcop,
          Finset.sum_image (hdiv_inj hcop), Finset.sum_product, ha_p.divisors,
          Finset.sum_pair ha_p.one_lt.ne]
        have h1 : ∀ y ∈ M0.divisors, g (1 * y) = g y := fun y _ => by rw [one_mul]
        have h2 : ∀ y ∈ M0.divisors, g (a * y) = g a * g y := fun y hy =>
          hg_mul a y (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hy) hcop)
            ha_p.ne_zero (Nat.pos_of_mem_divisors hy).ne'
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ih hs_p]
        ring
    have hReq : ∏ p ∈ R.primeFactors, p = R := Nat.prod_primeFactors_of_squarefree hR_sqf
    have h1 := hprod_expand R.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [hReq] at h1
    rw [h1]
    exact Finset.prod_congr rfl fun p hp => hg_prime p (Nat.prime_of_mem_primeFactors hp)
  rw [← hR_sum]
  unfold GoldbachSelberg.denominator
  change ∑ m ∈ Q.divisors, (if m ≤ z then g m else 0) ≤
    (∑ m1 ∈ P.divisors, (if m1 ≤ z then g m1 else 0)) * (∑ m2 ∈ R.divisors, g m2)
  rw [← hPR, hdiv_prod hP_pos hR_pos hPR_cop, Finset.sum_image (hdiv_inj hPR_cop),
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum fun xy hxy => ?_
  simp only [Finset.mem_product, Nat.mem_divisors] at hxy
  have hx_pos : 0 < xy.1 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hxy.1)
  have hy_pos : 0 < xy.2 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hxy.2)
  have hcop_xy : Nat.Coprime xy.1 xy.2 :=
    Nat.Coprime.coprime_dvd_left hxy.1.1 (Nat.Coprime.coprime_dvd_right hxy.2.1 hPR_cop)
  split_ifs with h1 h2
  · rw [hg_mul xy.1 xy.2 hcop_xy hx_pos.ne' hy_pos.ne']
  · exfalso; exact h2 (le_trans (Nat.le_mul_of_pos_right xy.1 hy_pos) h1)
  · exact mul_nonneg (hg_nn xy.1) (hg_nn xy.2)
  · simp


/-- When `D ∣ d` (`d = D * k`, `2 ∣ D`), the `p ∣ D` factors in `S2(D * k)` cancel with one power of `D / φ(D)`. -/
lemma prod_inv_one_sub_density_mul_S2_le (D k R : ℕ) (h2D : 2 ∣ D) (hD : 0 < D) (hk : 1 ≤ k)
    (hRD : R ∣ D) :
    (∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity (D * k) p)⁻¹) * KcSPC.S2 (D * k) ≤
      4 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
  set d := D * k
  have he : 2 ∣ d := dvd_mul_of_dvd_left h2D k
  have hsub : R.primeFactors ⊆ D.primeFactors := Nat.primeFactors_mono hRD hD.ne'
  have hR_le_D : ∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹ ≤
      ∏ p ∈ D.primeFactors, (1 - goldbachSieveDensity d p)⁻¹ := by
    refine real_prod_le_prod_of_subset hsub _
      (fun p hp => by
        have hlt := goldbachSieveDensity_prime_lt_one d p (Nat.prime_of_mem_primeFactors hp) (fun _ => he)
        exact inv_nonneg.mpr (by linarith))
      (fun p hp _ => by
        have hlt := goldbachSieveDensity_prime_lt_one d p (Nat.prime_of_mem_primeFactors hp) (fun _ => he)
        have hnn : 0 ≤ goldbachSieveDensity d p := by rw [goldbachSieveDensity_apply]; positivity
        exact (one_le_inv₀ (by linarith)).mpr (by linarith))
  have hD_inv_eq : ∏ p ∈ D.primeFactors, (1 - goldbachSieveDensity d p)⁻¹ =
      ∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpD : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have hpd : p ∣ d := dvd_mul_of_dvd_left hpD k
    rw [goldbachSieveDensity_apply, goldbachSieveRootCount_prime d p hpp, if_pos hpd]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp [hp0, hp1]
  have hS2_split : KcSPC.S2 d ≤
      (∏ p ∈ D.primeFactors, (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2))) * KcSPC.S2 k := by
    unfold KcSPC.S2
    set S := d.primeFactors.filter (fun p => 2 < p)
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∈ D.primeFactors)]
    have h1 : ∏ p ∈ S.filter (fun p => p ∈ D.primeFactors), (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        ∏ p ∈ D.primeFactors, (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      have hsub1 : S.filter (fun p => p ∈ D.primeFactors) ⊆ D.primeFactors :=
        fun _ hp => (Finset.mem_filter.mp hp).2
      have hcongr : ∏ p ∈ S.filter (fun p => p ∈ D.primeFactors), (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
          ∏ p ∈ S.filter (fun p => p ∈ D.primeFactors),
            (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hgt2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp [show p ≠ 2 by omega]
      rw [hcongr]
      refine real_prod_le_prod_of_subset hsub1 _
        (fun p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          split_ifs with hp2
          · norm_num
          · have hp3 : (3 : ℝ) ≤ p := by have := hpp.two_le; exact_mod_cast (show 3 ≤ p by omega)
            exact div_nonneg (by linarith) (by linarith))
        (fun p hp _ => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          split_ifs with hp2
          · exact le_rfl
          · have hp3 : (3 : ℝ) ≤ p := by have := hpp.two_le; exact_mod_cast (show 3 ≤ p by omega)
            rw [one_le_div (by linarith)]; linarith)
    have h2 : ∏ p ∈ S.filter (fun p => p ∉ D.primeFactors), (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      have hsub2 : S.filter (fun p => p ∉ D.primeFactors) ⊆ k.primeFactors.filter (fun p => 2 < p) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpnotD⟩
        rcases Finset.mem_filter.mp hpS with ⟨hpd, hgt2⟩
        rcases Nat.mem_primeFactors.mp hpd with ⟨hpp, hp_dvd, _⟩
        have hnotD : ¬ p ∣ D := fun h => hpnotD (Nat.mem_primeFactors.mpr ⟨hpp, h, hD.ne'⟩)
        have hpk : p ∣ k := (hpp.dvd_mul.mp hp_dvd).resolve_left hnotD
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpk, by omega⟩, hgt2⟩
      refine real_prod_le_prod_of_subset hsub2 _
        (fun p hp => by
          have hgt2 : (3 : ℝ) ≤ p := by have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 3 ≤ p by omega)
          exact div_nonneg (by linarith) (by linarith))
        (fun p hp _ => by
          have hgt2 : (3 : ℝ) ≤ p := by have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 3 ≤ p by omega)
          rw [one_le_div (by linarith)]; linarith)
    have hnn1 : 0 ≤ ∏ p ∈ S.filter (fun p => p ∈ D.primeFactors), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      Finset.prod_nonneg fun p hp => by
        have hgt2 : (3 : ℝ) ≤ p := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
    have hnn2 : 0 ≤ ∏ p ∈ S.filter (fun p => p ∉ D.primeFactors), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
      Finset.prod_nonneg fun p hp => by
        have hgt2 : (3 : ℝ) ≤ p := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul h1 h2 hnn2 (hnn1.trans h1)
  have hD_ratio : ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 =
      ∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    have htot := totient_ratio_eq_prod D hD
    have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr hD
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
    have hinv : (D : ℝ) / (Nat.totient D : ℝ) = ((Nat.totient D : ℝ) / (D : ℝ))⁻¹ := by
      field_simp [hphi_pos.ne', hD_pos.ne']
    rw [hinv, htot, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
  have hD_comb : (∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
      (∏ p ∈ D.primeFactors, (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      4 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 := by
    rw [← Finset.prod_mul_distrib, hD_ratio]
    have hterm : ∀ p ∈ D.primeFactors,
        ((p : ℝ) / ((p : ℝ) - 1)) * (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
          (if p = 2 then (1 : ℝ) else if p = 3 then 4 / 3 else 1 + 1 / ((p : ℝ) - 2) ^ 2) *
            ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      by_cases hp2 : p = 2
      · subst hp2; norm_num
      · by_cases hp3 : p = 3
        · subst hp3; norm_num
        · have hp5 : 5 ≤ p := by
            have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hpp)
            have := hpp.two_le; omega
          have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
          simp only [hp2, hp3, ↓reduceIte]
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hp2' : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have hsimp : ((p : ℝ) / ((p : ℝ) - 1)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) = (p : ℝ) / ((p : ℝ) - 2) := by
            field_simp [hp1.ne', hp2'.ne']
          rw [hsimp]
          have hmul : (p : ℝ) * ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 2) ≤
              (((p : ℝ) - 2) ^ 2 + 1) * (p : ℝ) ^ 2 := by nlinarith
          have hden : 0 < ((p : ℝ) - 2) ^ 2 * ((p : ℝ) - 1) ^ 2 := by positivity
          have heq1 : (1 + 1 / ((p : ℝ) - 2) ^ 2) * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 =
              (((p : ℝ) - 2) ^ 2 + 1) * (p : ℝ) ^ 2 / (((p : ℝ) - 2) ^ 2 * ((p : ℝ) - 1) ^ 2) := by
            field_simp [hp1.ne', hp2'.ne']
          have heq2 : (p : ℝ) / ((p : ℝ) - 2) =
              ((p : ℝ) * ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 2)) / (((p : ℝ) - 2) ^ 2 * ((p : ℝ) - 1) ^ 2) := by
            field_simp [hp1.ne', hp2'.ne']
          rw [heq1, heq2]
          exact div_le_div_of_nonneg_right hmul hden.le
    have hprod_D : ∏ p ∈ D.primeFactors,
        (((p : ℝ) / ((p : ℝ) - 1)) * (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
        (∏ p ∈ D.primeFactors, (if p = 2 then (1 : ℝ) else if p = 3 then 4 / 3 else 1 + 1 / ((p : ℝ) - 2) ^ 2)) *
          ∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine real_prod_le_prod D.primeFactors _ _ (fun p hp => ?_) hterm
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      split_ifs with hp2
      · exact mul_nonneg (div_nonneg (by linarith) (by linarith)) zero_le_one
      · have hp3 : (3 : ℝ) ≤ p := by have := hpp.two_le; exact_mod_cast (show 3 ≤ p by omega)
        exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
    have hfac_le : ∏ p ∈ D.primeFactors,
        (if p = 2 then (1 : ℝ) else if p = 3 then 4 / 3 else 1 + 1 / ((p : ℝ) - 2) ^ 2) ≤ 4 := by
      set S5 := (D.primeFactors.erase 2).erase 3
      have hS5_ge5 : ∀ p ∈ S5, 5 ≤ p := by
        intro p hp
        have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have h2m := Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)
        have hp2 : p ≠ 2 := h2m.1
        have hpp := Nat.prime_of_mem_primeFactors h2m.2
        have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hpp)
        have := hpp.two_le; omega
      have hS5_le : ∏ p ∈ S5, (if p = 2 then (1 : ℝ) else if p = 3 then 4 / 3 else 1 + 1 / ((p : ℝ) - 2) ^ 2) ≤ Real.exp (1 / 2) := by
        calc ∏ p ∈ S5, (if p = 2 then (1 : ℝ) else if p = 3 then 4 / 3 else 1 + 1 / ((p : ℝ) - 2) ^ 2)
            ≤ ∏ p ∈ S5, Real.exp (1 / ((p : ℝ) - 2) ^ 2) :=
              real_prod_le_prod S5 _ _
                (fun p hp => by have := hS5_ge5 p hp; simp only [show p ≠ 2 by omega, show p ≠ 3 by omega, ↓reduceIte]; positivity)
                (fun p hp => by have := hS5_ge5 p hp; simp only [show p ≠ 2 by omega, show p ≠ 3 by omega, ↓reduceIte]; linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2) ^ 2)])
          _ = Real.exp (∑ p ∈ S5, (1 : ℝ) / ((p : ℝ) - 2) ^ 2) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (sum_inv_sub2_sq_ge_five_le S5 hS5_ge5)
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h1_le : ∏ p ∈ D.primeFactors.erase 2,
          (if p = 2 then (1 : ℝ) else if p = 3 then 4 / 3 else 1 + 1 / ((p : ℝ) - 2) ^ 2) ≤ 4 := by
        by_cases h3 : 3 ∈ D.primeFactors.erase 2
        · rw [← Finset.mul_prod_erase _ _ h3]
          simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          change (4 / 3 : ℝ) * (∏ p ∈ S5, _) ≤ 4
          linarith
        · have hEq : S5 = D.primeFactors.erase 2 := Finset.erase_eq_of_notMem h3
          rw [← hEq]; linarith
      by_cases h2 : 2 ∈ D.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2]; simp only [↓reduceIte, one_mul]; exact h1_le
      · have : D.primeFactors.erase 2 = D.primeFactors := Finset.erase_eq_of_notMem h2; rwa [← this]
    exact hprod_D.trans (mul_le_mul_of_nonneg_right hfac_le (Finset.prod_nonneg fun _ _ => sq_nonneg _))
  have hS2d_nn : 0 ≤ KcSPC.S2 d := by linarith [KcSPC.sieve_S2_one_le d]
  have hS2k_nn : 0 ≤ KcSPC.S2 k := by linarith [KcSPC.sieve_S2_one_le k]
  have hDinv_nn : 0 ≤ ∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
  calc (∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹) * KcSPC.S2 d
      ≤ (∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) * KcSPC.S2 d := by
        rw [← hD_inv_eq]; exact mul_le_mul_of_nonneg_right hR_le_D hS2d_nn
    _ ≤ (∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
          ((∏ p ∈ D.primeFactors, (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2))) * KcSPC.S2 k) :=
        mul_le_mul_of_nonneg_left hS2_split hDinv_nn
    _ = ((∏ p ∈ D.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ D.primeFactors, (if p = 2 then (1 : ℝ) else ((p : ℝ) - 1) / ((p : ℝ) - 2)))) * KcSPC.S2 k := by ring
    _ ≤ (4 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2) * KcSPC.S2 k := mul_le_mul_of_nonneg_right hD_comb hS2k_nn
    _ = 4 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by ring

/-- Progression twin-prime upper bound for shifts `d = D * k` (with `2 ∣ D`), yielding `S2(k)` on the RHS! -/
lemma ap_pair_sieve_mul : ∃ (C : ℝ) (U0 : ℕ), 0 < C ∧ 16 ≤ U0 ∧
    ∀ (M D r0 k : ℕ), 1 ≤ D → 2 ∣ D → r0 < D → 1 ≤ k → D * k ≤ M →
      U0 ≤ M / D → (D : ℝ) ≤ Real.sqrt (M : ℝ) →
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % D = r0), KcSPC.w m * KcSPC.w (m + D * k) ≤
        C * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp CentralSelberg.scales
  refine ⟨1000000, max N0 16, by norm_num, le_max_right _ _, ?_⟩
  intro M D r0 k hD h2D hr0 hk1 hdM hU0 hDsqrt
  set d := D * k
  have he : 2 ∣ d := dvd_mul_of_dvd_left h2D k
  have hd1 : 1 ≤ d := Nat.mul_pos hD hk1
  set U := M / D + 1
  have hU_ge_N0 : N0 ≤ U := le_trans (le_max_left _ _) (le_trans hU0 (Nat.le_succ _))
  have hU16 : 16 ≤ U := le_trans (le_max_right _ _) (le_trans hU0 (Nat.le_succ _))
  obtain ⟨y, hy, hlogU, herrU⟩ := hN0 U hU_ge_N0
  have hQ_sqf : Squarefree (primorial y) := squarefree_primorial y
  set R := Nat.gcd (primorial y) D
  set P := primorial y / R
  have hRQ : R ∣ primorial y := Nat.gcd_dvd_left _ _
  have hRD : R ∣ D := Nat.gcd_dvd_right _ _
  have hPR : P * R = primorial y := Nat.div_mul_cancel hRQ
  have hP_sqf : Squarefree P := hQ_sqf.squarefree_of_dvd ⟨R, hPR.symm⟩
  have hP_cop_D : Nat.Coprime P D := by
    have hcop_g : Nat.Coprime (primorial y / R) (D / R) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hD)
    have hP_cop_R : Nat.Coprime P R := (Nat.squarefree_mul_iff.mp (hPR.symm ▸ hQ_sqf)).1
    have hD_eq : D / R * R = D := Nat.div_mul_cancel hRD
    rw [← hD_eq]
    exact hcop_g.mul_right hP_cop_R
  have hz1 : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hDenP_pos : 0 < GoldbachSelberg.denominator d P (y ^ 8) :=
    GoldbachSelberg.denominator_pos d P he hP_sqf hz1
  have hcmp := denominator_coprime_compare d (primorial y) R (y ^ 8) he hQ_sqf hRQ
  have hRS2 := prod_inv_one_sub_density_mul_S2_le D k R h2D hD hk1 hRD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hM_ge_16 : 16 ≤ M := by
    have h1 : 16 ≤ M / D := le_trans (le_max_right _ _) hU0
    have h2 : M / D ≤ M := Nat.div_le_self M D
    omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hU_le_2MD : (U : ℝ) ≤ 2 * ((M : ℝ) / (D : ℝ)) := by
    have hdiv_ge16 : (16 : ℝ) ≤ (M / D : ℕ) := by exact_mod_cast (le_trans (le_max_right _ _) hU0)
    have hdiv_le : ((M / D : ℕ) : ℝ) ≤ (M : ℝ) / (D : ℝ) := Nat.cast_div_le
    dsimp [U]; push_cast; linarith only [hdiv_ge16, hdiv_le]
  have hU_ge_sqrtM : Real.sqrt (M : ℝ) ≤ (U : ℝ) := by
    have h1 : (M : ℝ) < (U : ℝ) * (D : ℝ) := by
      have : M < (M / D + 1) * D := by have hlt := Nat.lt_div_mul_add hD (a := M); nlinarith
      exact_mod_cast this
    have h2 : (M : ℝ) / (D : ℝ) ≤ (U : ℝ) := (div_le_iff₀ hDpos).mpr h1.le
    have h3 : Real.sqrt (M : ℝ) ≤ (M : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hDpos]
      calc Real.sqrt (M : ℝ) * (D : ℝ) ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
            mul_le_mul_of_nonneg_left hDsqrt (Real.sqrt_nonneg _)
        _ = (M : ℝ) := Real.mul_self_sqrt hMpos.le
    exact h3.trans h2
  have hlogM_le_2logU : Real.log (M : ℝ) ≤ 2 * Real.log (U : ℝ) := by
    have h1 : Real.log (Real.sqrt (M : ℝ)) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.mpr hMpos) hU_ge_sqrtM
    rw [Real.log_sqrt hMpos.le] at h1
    linarith only [h1]
  have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  have hsing := CentralSelberg.singular_one_le d
  have hS : CentralSelberg.singular d = KcSPC.S2 d := by
    unfold CentralSelberg.singular KcSPC.S2
    apply Finset.prod_congr rfl
    intro l hl
    have hl2 : (2 : ℝ) < l := by exact_mod_cast (Finset.mem_filter.mp hl).2
    field_simp; ring
  have hS2k_ge1 : 1 ≤ KcSPC.S2 k := KcSPC.sieve_S2_one_le k
  have hDenQ_lb : (Real.log (U : ℝ)) ^ 2 ≤ 4096 * KcSPC.S2 d * GoldbachSelberg.denominator d (primorial y) (y ^ 8) := by
    have hsq := pow_le_pow_left₀ hlogU_pos.le hlogU 2
    have hEu := CentralSelberg.euler_mass d y he hd1
    have hcut := CentralSelberg.retained d y he hy
    change _ ≤ 2 * CentralSelberg.singular d * CentralSelberg.mass d y at hEu
    change CentralSelberg.mass d y ≤ 2 * GoldbachSelberg.denominator d (primorial y) (y ^ 8) at hcut
    rw [← hS]
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular d) (by linarith only [hsing])]
  have hratio_ge1 : (1 : ℝ) ≤ ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 := by
    have hphi_le : (Nat.totient D : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.totient_le D
    have hphi_pos : (0 : ℝ) < Nat.totient D := by exact_mod_cast Nat.totient_pos.mpr hD
    exact one_le_pow₀ ((one_le_div hphi_pos).mpr hphi_le)
  have hmain_term : ((U : ℝ) / GoldbachSelberg.denominator d P (y ^ 8)) * (Real.log (U : ℝ)) ^ 2 ≤
      32768 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
    have h1 : (Real.log (U : ℝ)) ^ 2 / GoldbachSelberg.denominator d P (y ^ 8) ≤
        16384 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
      rw [div_le_iff₀ hDenP_pos]
      have hS2d_nn : 0 ≤ KcSPC.S2 d := by rw [← hS]; linarith only [hsing]
      have hmul1 : 4096 * KcSPC.S2 d * GoldbachSelberg.denominator d (primorial y) (y ^ 8) ≤
          4096 * ((∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹) * KcSPC.S2 d) *
            GoldbachSelberg.denominator d P (y ^ 8) := by
        have hstep := mul_le_mul_of_nonneg_left hcmp (show (0 : ℝ) ≤ 4096 * KcSPC.S2 d by positivity)
        have hring : 4096 * KcSPC.S2 d * (GoldbachSelberg.denominator d P (y ^ 8) *
            ∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹) =
            4096 * ((∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹) * KcSPC.S2 d) *
              GoldbachSelberg.denominator d P (y ^ 8) := by ring
        linarith only [hstep, hring]
      have hmul2 : 4096 * ((∏ p ∈ R.primeFactors, (1 - goldbachSieveDensity d p)⁻¹) * KcSPC.S2 d) *
            GoldbachSelberg.denominator d P (y ^ 8) ≤
          16384 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k *
            GoldbachSelberg.denominator d P (y ^ 8) := by
        have hstep := mul_le_mul_of_nonneg_left hRS2 (show (0 : ℝ) ≤ 4096 by norm_num)
        have hstep2 := mul_le_mul_of_nonneg_right hstep hDenP_pos.le
        have hring : 4096 * (4 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k) *
            GoldbachSelberg.denominator d P (y ^ 8) =
            16384 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k *
              GoldbachSelberg.denominator d P (y ^ 8) := by ring
        linarith only [hstep2, hring]
      linarith only [hDenQ_lb, hmul1, hmul2]
    calc ((U : ℝ) / GoldbachSelberg.denominator d P (y ^ 8)) * (Real.log (U : ℝ)) ^ 2
        = (U : ℝ) * ((Real.log (U : ℝ)) ^ 2 / GoldbachSelberg.denominator d P (y ^ 8)) := by ring
      _ ≤ (2 * ((M : ℝ) / (D : ℝ))) * (16384 * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k) :=
          mul_le_mul hU_le_2MD h1 (by positivity) (by positivity)
      _ = 32768 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by ring
  let A := ((Finset.Icc 1 M).filter (fun m => m % D = r0)).filter (fun m => m.Prime ∧ (m + d).Prime)
  let F := (Finset.range U).filter (fun u => P.Coprime ((D * u + r0) * (D * u + r0 + d)))
  have hA_card : (A.card : ℝ) ≤ (F.card : ℝ) + (y : ℝ) := by
    have hA_big : (A.filter (fun m => ¬ m ≤ y)).card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun m => m / D) ?_ ?_
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_filter] at hm
        have hmA := hm.1
        dsimp only [A] at hmA
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hmA
        obtain ⟨⟨⟨hm1, hmM⟩, hmod⟩, ⟨hmp, hmdp⟩⟩ := hmA
        have hlt : m / D < U := Nat.lt_succ_of_le (Nat.div_le_div_right hmM)
        have hmeq : D * (m / D) + r0 = m := by have := Nat.div_add_mod m D; omega
        rw [Finset.mem_coe]
        simp only [F, Finset.mem_filter, Finset.mem_range]
        refine ⟨hlt, ?_⟩
        rw [hmeq]
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.coprime_comm, hmp.coprime_iff_not_dvd]
          intro hmpP
          have hmpQ : m ∣ primorial y := hmpP.trans ⟨R, hPR.symm⟩
          have hm_le_y : m ≤ y := by
            obtain ⟨p, hp, hmp'⟩ := prime_dvd_finset_prod hmp hmpQ
            have hpp := (Finset.mem_filter.mp hp).2
            have heq := (Nat.prime_dvd_prime_iff_eq hmp hpp).mp hmp'
            have hpr := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
            omega
          omega
        · rw [Nat.coprime_comm, hmdp.coprime_iff_not_dvd]
          intro hmpP
          have hmpQ : m + d ∣ primorial y := hmpP.trans ⟨R, hPR.symm⟩
          have hmd_le_y : m + d ≤ y := by
            obtain ⟨p, hp, hmp'⟩ := prime_dvd_finset_prod hmdp hmpQ
            have hpp := (Finset.mem_filter.mp hp).2
            have heq := (Nat.prime_dvd_prime_iff_eq hmdp hpp).mp hmp'
            have hpr := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
            omega
          omega
      · intro m1 hm1 m2 hm2 heq
        change m1 / D = m2 / D at heq
        rw [Finset.mem_coe, Finset.mem_filter] at hm1 hm2
        have h1 := hm1.1; have h2 := hm2.1
        dsimp only [A] at h1 h2
        rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
        have hm1_mod : m1 % D = r0 := h1.1.2
        have hm2_mod : m2 % D = r0 := h2.1.2
        have e1 : D * (m1 / D) + r0 = m1 := by have := Nat.div_add_mod m1 D; omega
        have e2 : D * (m2 / D) + r0 = m2 := by have := Nat.div_add_mod m2 D; omega
        rw [← e1, ← e2, heq]
    have hA_small : (A.filter (fun m => m ≤ y)).card ≤ y := by
      have hsub : A.filter (fun m => m ≤ y) ⊆ Finset.Icc 1 y := by
        intro m hm
        rw [Finset.mem_filter] at hm
        have h1 := hm.1; dsimp only [A] at h1
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at h1
        exact Finset.mem_Icc.mpr ⟨h1.1.1.1, hm.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsplit := Finset.card_filter_add_card_filter_not (fun m : ℕ => m ≤ y) (s := A)
    exact_mod_cast (show A.card ≤ F.card + y by omega)
  have hs := ap_sifted_bound D r0 d U P (y ^ 8) he hP_sqf hP_cop_D hz1
  have hA_le : (A.card : ℝ) ≤ (U : ℝ) / GoldbachSelberg.denominator d P (y ^ 8) +
      ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ) := by
    linarith only [hA_card, hs]
  have hcard_logU : (A.card : ℝ) * (Real.log (U : ℝ)) ^ 2 ≤
      40000 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
    have h1 := mul_le_mul_of_nonneg_right hA_le (sq_nonneg (Real.log (U : ℝ)))
    have herr_scale : ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * (Real.log (U : ℝ)) ^ 2) ≤
        36 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
      have hU_fac : (U : ℝ) ≤ 2 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
        have hprod1 : 1 ≤ ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
          nlinarith only [hratio_ge1, hS2k_ge1]
        calc (U : ℝ) ≤ 2 * ((M : ℝ) / (D : ℝ)) := hU_le_2MD
          _ = 2 * ((M : ℝ) / (D : ℝ)) * 1 := by ring
          _ ≤ 2 * ((M : ℝ) / (D : ℝ)) * (((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k) :=
              mul_le_mul_of_nonneg_left hprod1 (by positivity)
          _ = 2 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by ring
      have herrU' : ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * (Real.log (U : ℝ)) ^ 2) ≤ 18 * (U : ℝ) := by
        have hsplit_err : ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * (Real.log (U : ℝ)) ^ 2) ≤
            (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) * (Real.log (U : ℝ)) ^ 2 := by
          have hy_nn : (0 : ℝ) ≤ y := Nat.cast_nonneg y
          have hly_nn : 0 ≤ (Real.log (U : ℝ)) ^ 2 := sq_nonneg _
          nlinarith only [hy_nn, hly_nn]
        exact hsplit_err.trans (by simpa [Nat.cast_pow] using herrU)
      linarith only [herrU', hU_fac]
    have hdist : ((U : ℝ) / GoldbachSelberg.denominator d P (y ^ 8) +
        ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * (Real.log (U : ℝ)) ^ 2 =
        ((U : ℝ) / GoldbachSelberg.denominator d P (y ^ 8)) * (Real.log (U : ℝ)) ^ 2 +
        (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) * (Real.log (U : ℝ)) ^ 2 := by ring
    have hnn : 0 ≤ ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
      have : 0 ≤ KcSPC.S2 k := by linarith only [hS2k_ge1]
      positivity
    linarith only [h1, hdist, hmain_term, herr_scale, hnn]
  have hsumA : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % D = r0), KcSPC.w m * KcSPC.w (m + d) =
      ∑ m ∈ A, KcSPC.w m * KcSPC.w (m + d) := by
    symm
    apply Finset.sum_filter_of_ne
    intro m _ hne
    unfold KcSPC.w at hne
    constructor
    · by_contra h; simp [h] at hne
    · by_contra h; simp [h] at hne
  have hterm : ∀ m ∈ A, KcSPC.w m * KcSPC.w (m + d) ≤ 8 * (Real.log (U : ℝ)) ^ 2 := by
    intro m hm
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have a1 : KcSPC.w m ≤ Real.log (M : ℝ) :=
      (KcSPC.sieve_w_le_log m).trans (Real.log_le_log (by exact_mod_cast hmI.1) (by exact_mod_cast hmI.2))
    have a2 : KcSPC.w (m + d) ≤ 2 * Real.log (M : ℝ) := by
      have h1 : KcSPC.w (m + d) ≤ Real.log (2 * (M : ℝ)) := by
        refine (KcSPC.sieve_w_le_log (m + d)).trans (Real.log_le_log (by positivity) ?_)
        have : m + d ≤ 2 * M := by omega
        exact_mod_cast this
      rw [Real.log_mul (by norm_num) hMpos.ne'] at h1
      have hlog2 : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ M by omega))
      linarith only [h1, hlog2]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith only [hMpos, (show (16 : ℝ) ≤ M by exact_mod_cast hM_ge_16)])
    have hprod_le : KcSPC.w m * KcSPC.w (m + d) ≤ 2 * (Real.log (M : ℝ)) ^ 2 := by
      nlinarith only [a1, a2, KcSPC.sieve_w_nonneg m, KcSPC.sieve_w_nonneg (m + d), hlogM_nn]
    have hsq : (Real.log (M : ℝ)) ^ 2 ≤ 4 * (Real.log (U : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlogM_nn hlogM_le_2logU 2
      linarith only [this]
    linarith only [hprod_le, hsq]
  rw [hsumA]
  calc ∑ m ∈ A, KcSPC.w m * KcSPC.w (m + d)
      ≤ ∑ _m ∈ A, (8 * (Real.log (U : ℝ)) ^ 2) := Finset.sum_le_sum hterm
    _ = 8 * ((A.card : ℝ) * (Real.log (U : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 8 * (40000 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k) :=
        mul_le_mul_of_nonneg_left hcard_logU (by norm_num)
    _ ≤ 1000000 * ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
        have hnn : 0 ≤ ((M : ℝ) / (D : ℝ)) * ((D : ℝ) / (Nat.totient D : ℝ)) ^ 2 * KcSPC.S2 k := by
          have := KcSPC.sieve_S2_one_le k; positivity
        linarith only [hnn]

end ApSieve

end KcProgComp
