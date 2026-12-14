import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.SingularSeries

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Missing-Digit Sets and Digit-Box Bijections -/

def missingSet (g b k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (g ^ k)).filter (fun n =>
    ∀ j : ℕ, g ^ j ≤ n → (n / (g ^ j)) % g ≠ b)

def digitSet (g b : ℕ) : Finset ℕ :=
  (Finset.range g).erase b

def topDigitSet (g b : ℕ) : Finset ℕ :=
  (digitSet g b).erase 0

def digitBox (g : ℕ) (D : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.range (g ^ r)).filter (fun n => ∀ j < r, (n / (g ^ j)) % g ∈ D)

def topBox (g b k : ℕ) : Finset ℕ :=
  (Finset.Ico (g ^ (k - 1)) (g ^ k)).filter (fun n =>
    (∀ j < k - 1, (n / (g ^ j)) % g ∈ digitSet g b) ∧
      (n / (g ^ (k - 1))) % g ∈ topDigitSet g b)

def topBoxDiv (g b k d : ℕ) : Finset ℕ :=
  (topBox g b k).filter (fun n => d ∣ n)

def F_set (S : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ S, ePhase (α * (n : ℝ))

def digitPoly (D : Finset ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ D, ePhase (θ * (d : ℝ))

def binBound (g m : ℕ) : ℝ :=
  if m ≤ 1 ∨ g ≤ m + 2 then (g : ℝ)
  else if 2 * m + 1 ≤ g then (g : ℝ) / (2 * (m : ℝ)) + 2
  else (g : ℝ) / (2 * ((g - 1 - m : ℕ) : ℝ)) + 2

lemma continuous_sum_finset_aux {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma intervalIntegral_sum_finset_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b :=
      (hf i (Finset.mem_insert_self i s)).intervalIntegrable a b
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      (continuous_sum_finset_aux s f (fun j hj => hf j (Finset.mem_insert_of_mem hj))).intervalIntegrable a b
    have hcongr : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add hfi hfs, Finset.sum_insert hi,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma digitSet_subset_range (g b : ℕ) : digitSet g b ⊆ Finset.range g :=
  Finset.erase_subset b (Finset.range g)

lemma topDigitSet_subset_range (g b : ℕ) : topDigitSet g b ⊆ Finset.range g :=
  (Finset.erase_subset 0 (digitSet g b)).trans (digitSet_subset_range g b)

lemma card_digitSet {g b : ℕ} (hb : b < g) : (digitSet g b).card = g - 1 := by
  unfold digitSet
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hb), Finset.card_range]

lemma card_topDigitSet_ge {g b : ℕ} (hg : 2 ≤ g) (hb : b < g) :
    g - 2 ≤ (topDigitSet g b).card := by
  unfold topDigitSet
  by_cases h0 : 0 ∈ digitSet g b
  · rw [Finset.card_erase_of_mem h0, card_digitSet hb]
    omega
  · rw [Finset.erase_eq_of_notMem h0, card_digitSet hb]
    omega

lemma card_topDigitSet_le {g b : ℕ} (hb : b < g) :
    (topDigitSet g b).card ≤ g - 1 := by
  unfold topDigitSet
  exact (Finset.card_erase_le).trans_eq (card_digitSet hb)

lemma card_range_sdiff_digitSet {g b : ℕ} (hb : b < g) :
    (Finset.range g \ digitSet g b).card ≤ 2 := by
  have hsub : Finset.range g \ digitSet g b ⊆ {b} := by
    intro x hx
    simp only [Finset.mem_sdiff, digitSet, Finset.mem_erase, Finset.mem_range,
      Finset.mem_singleton] at hx ⊢
    by_contra hxb
    exact hx.2 ⟨hxb, hx.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

lemma card_range_sdiff_topDigitSet {g b : ℕ} (hb : b < g) :
    (Finset.range g \ topDigitSet g b).card ≤ 2 := by
  have hsub : Finset.range g \ topDigitSet g b ⊆ {0, b} := by
    intro x hx
    simp only [Finset.mem_sdiff, topDigitSet, digitSet, Finset.mem_erase, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    by_contra h
    push_neg at h
    exact hx.2 ⟨h.1, h.2, hx.1⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

lemma mem_digitSet_iff {g b d : ℕ} (hd : d < g) : d ∈ digitSet g b ↔ d ≠ b := by
  simp only [digitSet, Finset.mem_erase, Finset.mem_range]
  exact ⟨fun h => h.1, fun h => ⟨h, hd⟩⟩

lemma mem_topDigitSet_iff {g b d : ℕ} (hd : d < g) :
    d ∈ topDigitSet g b ↔ d ≠ 0 ∧ d ≠ b := by
  simp only [topDigitSet, digitSet, Finset.mem_erase, Finset.mem_range]
  exact ⟨fun ⟨h0, hb, _⟩ => ⟨h0, hb⟩, fun ⟨h0, hb⟩ => ⟨h0, hb, hd⟩⟩

lemma mem_topBox_iff {g b k n : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    n ∈ topBox g b k ↔
      g ^ (k - 1) ≤ n ∧ n < g ^ k ∧ ∀ j < k, (n / (g ^ j)) % g ≠ b := by
  have hg0 : 0 < g := by omega
  unfold topBox
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hlow, htop⟩
    refine ⟨hlo, hhi, fun j hj => ?_⟩
    have hmodlt : (n / (g ^ j)) % g < g := Nat.mod_lt _ hg0
    by_cases hjeq : j = k - 1
    · subst hjeq
      exact ((mem_topDigitSet_iff hmodlt).mp htop).2
    · exact ((mem_digitSet_iff hmodlt).mp (hlow j (by omega)))
  · rintro ⟨hlo, hhi, hdig⟩
    refine ⟨⟨hlo, hhi⟩, fun j hj => ?_, ?_⟩
    · exact (mem_digitSet_iff (Nat.mod_lt _ hg0)).mpr (hdig j (by omega))
    · refine (mem_topDigitSet_iff (Nat.mod_lt _ hg0)).mpr ⟨?_, hdig (k - 1) (by omega)⟩
      have hqpos : 1 ≤ n / g ^ (k - 1) :=
        Nat.div_pos hlo (pow_pos hg0 (k - 1))
      have hqlt : n / g ^ (k - 1) < g := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hg0 (k - 1))]
        have hpow : g * g ^ (k - 1) = g ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        omega
      rw [Nat.mod_eq_of_lt hqlt]
      omega

lemma topBox_subset_missingSet {g b k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    topBox g b k ⊆ missingSet g b k := by
  intro n hn
  obtain ⟨hlo, hhi, hdig⟩ := (mem_topBox_iff hg hk).mp hn
  have hg1 : 1 ≤ g ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  unfold missingSet
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hg1.trans hlo, hhi.le⟩, fun j hjn => ?_⟩
  have hjk : j < k := by
    by_contra hge
    have hpow : g ^ k ≤ g ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hdig j hjk

lemma topBox_disjoint {g b r₁ r₂ : ℕ} (hg : 2 ≤ g) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hne : r₁ ≠ r₂) : Disjoint (topBox g b r₁) (topBox g b r₂) := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨hlo₁, hhi₁, _⟩ := (mem_topBox_iff hg hr₁).mp hn₁
  obtain ⟨hlo₂, hhi₂, _⟩ := (mem_topBox_iff hg hr₂).mp hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : g ^ r₁ ≤ g ^ (r₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hpow : g ^ r₂ ≤ g ^ (r₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma missingSet_subset_union_topBoxes {g b k : ℕ} (hg : 2 ≤ g) (hk : 2 ≤ k) :
    missingSet g b k ⊆
      ({g ^ k} : Finset ℕ) ∪ Finset.Icc 1 (g ^ (k / 2)) ∪
        (Finset.Ioc (k / 2) k).biUnion (fun r => topBox g b r) := by
  intro n hn
  unfold missingSet at hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨⟨hn1, hngk⟩, hdig⟩ := hn
  by_cases heq : n = g ^ k
  · simp [heq]
  by_cases hle : n ≤ g ^ (k / 2)
  · simp [Finset.mem_union, Finset.mem_Icc, hn1, hle]
  have hlt : n < g ^ k := by omega
  have hgt : g ^ (k / 2) < n := by omega
  set r : ℕ := Nat.log g n + 1
  have hr_lo : g ^ (r - 1) ≤ n := by
    have : r - 1 = Nat.log g n := by omega
    rw [this]
    exact Nat.pow_log_le_self g (by omega)
  have hr_hi : n < g ^ r := Nat.lt_pow_succ_log_self (by omega) n
  have hr_gt : k / 2 < r := by
    have hlog : k / 2 ≤ Nat.log g n := Nat.le_log_of_pow_le (by omega) hgt.le
    omega
  have hr_le : r ≤ k := by
    have hlog : Nat.log g n < k := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
    omega
  have hn_top : n ∈ topBox g b r := by
    rw [mem_topBox_iff hg (by omega)]
    refine ⟨hr_lo, hr_hi, fun j hj => ?_⟩
    have hjn : g ^ j ≤ n := (Nat.pow_le_pow_right (by omega) (by omega)).trans hr_lo
    exact hdig j hjn
  refine Finset.mem_union_right _ ?_
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨hr_gt, hr_le⟩, hn_top⟩

lemma mem_digitBox_succ {g : ℕ} {D : Finset ℕ} {r n : ℕ} (hg : 0 < g) :
    n ∈ digitBox g D (r + 1) ↔ (n / g) ∈ digitBox g D r ∧ n % g ∈ D := by
  unfold digitBox
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hd⟩
    refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hg]
      simpa [pow_succ] using hlt
    · have := hd (j + 1) (by omega)
      simpa [pow_succ', Nat.div_div_eq_div_mul] using this
    · simpa using hd 0 (by omega)
  · rintro ⟨⟨hqlt, hqd⟩, hmod⟩
    refine ⟨?_, fun j hj => ?_⟩
    · have h1 : n = g * (n / g) + n % g := (Nat.div_add_mod n g).symm
      have h2 : n % g < g := Nat.mod_lt n hg
      have h3 : g * (n / g) + g ≤ g * g ^ r := by
        have : n / g + 1 ≤ g ^ r := hqlt
        calc g * (n / g) + g = g * (n / g + 1) := by ring
          _ ≤ g * g ^ r := Nat.mul_le_mul_left g this
      rw [pow_succ']
      omega
    · cases j with
      | zero => simpa using hmod
      | succ j =>
        have := hqd j (by omega)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using this

lemma card_digitBox {g : ℕ} (D : Finset ℕ) (hg : 0 < g) (hD : D ⊆ Finset.range g) (r : ℕ) :
    (digitBox g D r).card = D.card ^ r := by
  induction r with
  | zero =>
    unfold digitBox
    simp
  | succ r ih =>
    have hbij : (digitBox g D (r + 1)).card = (digitBox g D r ×ˢ D).card := by
      refine Finset.card_nbij' (fun n => (n / g, n % g)) (fun z => z.2 + g * z.1)
        (fun n hn => ?_) (fun z hz => ?_) (fun n _ => ?_) (fun z hz => ?_)
      · exact Finset.mem_product.mpr ((mem_digitBox_succ hg).mp hn)
      · obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
        have hlt : z.2 < g := Finset.mem_range.mp (hD hz2)
        show z.2 + g * z.1 ∈ digitBox g D (r + 1)
        rw [mem_digitBox_succ hg, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hlt, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        exact ⟨hz1, hz2⟩
      · simpa [add_comm] using Nat.div_add_mod n g
      · obtain ⟨_, hz2⟩ := Finset.mem_product.mp hz
        have hlt : z.2 < g := Finset.mem_range.mp (hD hz2)
        apply Prod.ext
        · simp [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hlt]
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hbij, Finset.card_product, ih, pow_succ]

lemma topBox_eq_image_prod {g b k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    topBox g b k =
      (digitBox g (digitSet g b) (k - 1) ×ˢ topDigitSet g b).image
        (fun z => z.1 + z.2 * g ^ (k - 1)) := by
  have hg0 : 0 < g := by omega
  have hgp : 0 < g ^ (k - 1) := pow_pos hg0 (k - 1)
  ext n
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · intro hn
    obtain ⟨hlo, hhi, hdig⟩ := (mem_topBox_iff hg hk).mp hn
    let u := n % g ^ (k - 1)
    let d := n / g ^ (k - 1)
    have hd_lt : d < g := by
      rw [Nat.div_lt_iff_lt_mul hgp]
      have : g * g ^ (k - 1) = g ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      omega
    have hd_pos : 1 ≤ d := Nat.div_pos hlo hgp
    refine ⟨(u, d), ⟨?_, ?_⟩, ?_⟩
    · unfold digitBox
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt n hgp, fun j hj => ?_⟩
      refine (mem_digitSet_iff (Nat.mod_lt _ hg0)).mpr ?_
      have hpow_dvd : g ^ (j + 1) ∣ g ^ (k - 1) := Nat.pow_dvd_pow g (by omega)
      have hmod_eq : (u / g ^ j) % g = (n / g ^ j) % g := by
        have h1 : n = u + g ^ (k - 1) * d := by
          dsimp only [u, d]
          rw [add_comm]
          exact (Nat.div_add_mod n (g ^ (k - 1))).symm
        have h2 : g ^ (k - 1) = g ^ j * (g * g ^ (k - 1 - (j + 1))) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        rw [h1, h2, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hg0 j),
          mul_assoc, Nat.add_mul_mod_self_left]
      rw [hmod_eq]
      exact hdig j (by omega)
    · refine (mem_topDigitSet_iff hd_lt).mpr ⟨by omega, ?_⟩
      have := hdig (k - 1) (by omega)
      rwa [Nat.mod_eq_of_lt hd_lt] at this
    · dsimp only [u, d]
      rw [add_comm, mul_comm]
      exact Nat.div_add_mod n (g ^ (k - 1))
  · rintro ⟨⟨u, d⟩, ⟨hu, hd⟩, rfl⟩
    unfold digitBox at hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hu_lt, hu_dig⟩ := hu
    have hd_lt : d < g := Finset.mem_range.mp (topDigitSet_subset_range g b hd)
    obtain ⟨hd0, hdb⟩ := (mem_topDigitSet_iff hd_lt).mp hd
    rw [mem_topBox_iff hg hk]
    have hd_ge1 : 1 ≤ d := by omega
    have hlo : g ^ (k - 1) ≤ u + d * g ^ (k - 1) := by
      have : 1 * g ^ (k - 1) ≤ d * g ^ (k - 1) := Nat.mul_le_mul_right _ hd_ge1
      omega
    have hhi : u + d * g ^ (k - 1) < g ^ k := by
      have h1 : (d + 1) * g ^ (k - 1) ≤ g * g ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : g * g ^ (k - 1) = g ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      nlinarith
    refine ⟨hlo, hhi, fun j hj => ?_⟩
    by_cases hjeq : j = k - 1
    · subst hjeq
      rw [Nat.add_mul_div_right _ _ hgp, Nat.div_eq_of_lt hu_lt, zero_add, Nat.mod_eq_of_lt hd_lt]
      exact hdb
    · have hjlt : j < k - 1 := by omega
      have hpow : g ^ (k - 1) = g ^ j * (g * g ^ (k - 1 - (j + 1))) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hmod_eq : ((u + d * g ^ (k - 1)) / g ^ j) % g = (u / g ^ j) % g := by
        rw [hpow, show d * (g ^ j * (g * g ^ (k - 1 - (j + 1)))) =
          g ^ j * (g * (d * g ^ (k - 1 - (j + 1)))) by ring,
          Nat.add_mul_div_left _ _ (pow_pos hg0 j), Nat.add_mul_mod_self_left]
      rw [hmod_eq]
      exact (mem_digitSet_iff (Nat.mod_lt _ hg0)).mp (hu_dig j hjlt)

lemma card_topBox {g b k : ℕ} (hg : 2 ≤ g) (hb : b < g) (hk : 1 ≤ k) :
    (topBox g b k).card = (topDigitSet g b).card * (g - 1) ^ (k - 1) := by
  have hg0 : 0 < g := by omega
  have hgp : 0 < g ^ (k - 1) := pow_pos hg0 (k - 1)
  rw [topBox_eq_image_prod hg hk, Finset.card_image_of_injOn]
  · rw [Finset.card_product, card_digitBox _ hg0 (digitSet_subset_range g b), card_digitSet hb,
      mul_comm]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, digitBox, Finset.mem_filter,
      Finset.mem_range] at hx hy
    have hq : x.2 = y.2 := by
      have hx' := congrArg (fun t => t / g ^ (k - 1)) hxy
      simpa [Nat.add_mul_div_right _ _ hgp, Nat.div_eq_of_lt hx.1.1,
        Nat.div_eq_of_lt hy.1.1] using hx'
    have hr : x.1 = y.1 := by
      have hx' := congrArg (fun t => t % g ^ (k - 1)) hxy
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1.1,
        Nat.mod_eq_of_lt hy.1.1] using hx'
    exact Prod.ext hr hq

lemma card_missingSet_le_three_card_topBox {g b k : ℕ} (hg : 4 ≤ g) (hb : b < g) (hk : 2 ≤ k) :
    (missingSet g b k).card ≤ 3 * (topBox g b k).card := by
  have hsub : missingSet g b k ⊆
      ({g ^ k} : Finset ℕ) ∪ (Finset.Icc 1 k).biUnion (fun r => topBox g b r) := by
    intro n hn
    unfold missingSet at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hngk⟩, hdig⟩ := hn
    by_cases heq : n = g ^ k
    · simp [heq]
    have hlt : n < g ^ k := by omega
    set r : ℕ := Nat.log g n + 1
    have hr_lo : g ^ (r - 1) ≤ n := by
      have : r - 1 = Nat.log g n := by omega
      rw [this]
      exact Nat.pow_log_le_self g (by omega)
    have hr_hi : n < g ^ r := Nat.lt_pow_succ_log_self (by omega) n
    have hr_le : r ≤ k := by
      have hlog : Nat.log g n < k := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
      omega
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hr_le⟩, ?_⟩)
    rw [mem_topBox_iff (by omega) (by omega)]
    refine ⟨hr_lo, hr_hi, fun j hj => ?_⟩
    exact hdig j ((Nat.pow_le_pow_right (by omega) (by omega)).trans hr_lo)
  have hcard1 : (missingSet g b k).card ≤ 1 + ∑ r ∈ Finset.Icc 1 k, (topBox g b r).card := by
    calc (missingSet g b k).card
        ≤ (({g ^ k} : Finset ℕ) ∪ (Finset.Icc 1 k).biUnion (fun r => topBox g b r)).card :=
          Finset.card_le_card hsub
      _ ≤ ({g ^ k} : Finset ℕ).card + ((Finset.Icc 1 k).biUnion (fun r => topBox g b r)).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + ∑ r ∈ Finset.Icc 1 k, (topBox g b r).card := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_biUnion_le 1
  have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range m, (g - 1) ^ j) * (g - 2) ≤ (g - 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, pow_succ]
      have hle : (g - 1) ^ m + (g - 1) ^ m * (g - 2) = (g - 1) ^ m * (g - 1) := by
        have : 1 + (g - 2) = g - 1 := by omega
        calc (g - 1) ^ m + (g - 1) ^ m * (g - 2) = (g - 1) ^ m * (1 + (g - 2)) := by ring
          _ = (g - 1) ^ m * (g - 1) := by rw [this]
      omega
  have hsum_eq : ∑ r ∈ Finset.Icc 1 k, (topBox g b r).card =
      (topDigitSet g b).card * ∑ j ∈ Finset.range k, (g - 1) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun r => r - 1) (fun j => j + 1)
      (fun r hr => ?_) (fun j hj => ?_) (fun r hr => ?_) (fun j hj => ?_) (fun r hr => ?_)
    · simp only [Finset.mem_Icc] at hr; exact Finset.mem_range.mpr (by omega)
    · simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr (by omega)
    · simp only [Finset.mem_Icc] at hr; omega
    · omega
    · simp only [Finset.mem_Icc] at hr
      exact card_topBox (by omega) hb hr.1
  have hsum_le : ∑ j ∈ Finset.range k, (g - 1) ^ j ≤ 2 * (g - 1) ^ (k - 1) := by
    have hsplit : ∑ j ∈ Finset.range k, (g - 1) ^ j =
        (∑ j ∈ Finset.range (k - 1), (g - 1) ^ j) + (g - 1) ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_range_succ]
    rw [hsplit]
    have h1 := hgeom (k - 1)
    have hg2 : 2 ≤ g - 2 := by omega
    have h2 : (∑ j ∈ Finset.range (k - 1), (g - 1) ^ j) * 2 ≤ (g - 1) ^ (k - 1) :=
      (Nat.mul_le_mul_left _ hg2).trans h1
    omega
  have htop_pos : 1 ≤ (topBox g b k).card := by
    rw [card_topBox (by omega) hb (by omega)]
    have htd : 1 ≤ (topDigitSet g b).card := (by omega : 1 ≤ g - 2).trans (card_topDigitSet_ge (by omega) hb)
    have hpw : 1 ≤ (g - 1) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_le_mul htd hpw
  rw [hsum_eq] at hcard1
  have hmul : (topDigitSet g b).card * ∑ j ∈ Finset.range k, (g - 1) ^ j ≤
      2 * (topBox g b k).card := by
    rw [card_topBox (by omega) hb (by omega)]
    calc (topDigitSet g b).card * ∑ j ∈ Finset.range k, (g - 1) ^ j
        ≤ (topDigitSet g b).card * (2 * (g - 1) ^ (k - 1)) := Nat.mul_le_mul_left _ hsum_le
      _ = 2 * ((topDigitSet g b).card * (g - 1) ^ (k - 1)) := by ring
  omega

lemma topBox_split_sum {g b k r : ℕ} (hg : 2 ≤ g) (hr1 : 1 ≤ r) (hrk : r < k) (f : ℕ → ℂ) :
    (∑ n ∈ topBox g b k, f n) =
      ∑ u ∈ digitBox g (digitSet g b) r, ∑ v ∈ topBox g b (k - r), f (u + g ^ r * v) := by
  have hg0 : 0 < g := by omega
  have hgr : 0 < g ^ r := pow_pos hg0 r
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun n => (n % g ^ r, n / g ^ r)) (fun uv => uv.1 + g ^ r * uv.2)
    (fun n hn => ?_) (fun uv huv => ?_) (fun n _ => ?_) (fun uv huv => ?_) (fun n _ => ?_)
  · obtain ⟨hlo, hhi, hdig⟩ := (mem_topBox_iff hg (by omega)).mp hn
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · unfold digitBox
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt n hgr, fun j hj => ?_⟩
      refine (mem_digitSet_iff (Nat.mod_lt _ hg0)).mpr ?_
      have hpow : g ^ r = g ^ j * (g * g ^ (r - (j + 1))) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hmod_eq : ((n % g ^ r) / g ^ j) % g = (n / g ^ j) % g := by
        set rn := n % g ^ r
        set qn := n / g ^ r
        have h1 : n = rn + g ^ r * qn := by
          dsimp only [rn, qn]; rw [add_comm]; exact (Nat.div_add_mod n (g ^ r)).symm
        conv_rhs => rw [h1, hpow]
        rw [show g ^ j * (g * g ^ (r - (j + 1))) * qn =
          g ^ j * (g * (g ^ (r - (j + 1)) * qn)) by ring,
          Nat.add_mul_div_left _ _ (pow_pos hg0 j), Nat.add_mul_mod_self_left]
      rw [hmod_eq]
      exact hdig j (by omega)
    · rw [mem_topBox_iff hg (by omega)]
      have hlo' : g ^ (k - r - 1) ≤ n / g ^ r := by
        rw [Nat.le_div_iff_mul_le hgr]
        have : g ^ (k - r - 1) * g ^ r = g ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        omega
      have hhi' : n / g ^ r < g ^ (k - r) := by
        rw [Nat.div_lt_iff_lt_mul hgr]
        have : g ^ (k - r) * g ^ r = g ^ k := by rw [← pow_add]; congr 1; omega
        omega
      refine ⟨hlo', hhi', fun j hj => ?_⟩
      have hdiv : (n / g ^ r) / g ^ j = n / g ^ (r + j) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hdiv]
      exact hdig (r + j) (by omega)
  · obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    unfold digitBox at hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hu_lt, hu_dig⟩ := hu
    obtain ⟨hv_lo, hv_hi, hv_dig⟩ := (mem_topBox_iff hg (by omega)).mp hv
    rw [mem_topBox_iff hg (by omega)]
    have hlo : g ^ (k - 1) ≤ uv.1 + g ^ r * uv.2 := by
      have : g ^ r * g ^ (k - r - 1) = g ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      have hmul := Nat.mul_le_mul_left (g ^ r) hv_lo
      omega
    have hhi : uv.1 + g ^ r * uv.2 < g ^ k := by
      have h1 : g ^ r * (uv.2 + 1) ≤ g ^ r * g ^ (k - r) := Nat.mul_le_mul_left _ hv_hi
      have h2 : g ^ r * g ^ (k - r) = g ^ k := by rw [← pow_add]; congr 1; omega
      nlinarith
    refine ⟨hlo, hhi, fun j hj => ?_⟩
    by_cases hjr : j < r
    · have hpow : g ^ r = g ^ j * (g * g ^ (r - (j + 1))) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hmod_eq : ((uv.1 + g ^ r * uv.2) / g ^ j) % g = (uv.1 / g ^ j) % g := by
        rw [hpow, show g ^ j * (g * g ^ (r - (j + 1))) * uv.2 =
          g ^ j * (g * (g ^ (r - (j + 1)) * uv.2)) by ring,
          Nat.add_mul_div_left _ _ (pow_pos hg0 j), Nat.add_mul_mod_self_left]
      rw [hmod_eq]
      exact (mem_digitSet_iff (Nat.mod_lt _ hg0)).mp (hu_dig j hjr)
    · have hdiv : (uv.1 + g ^ r * uv.2) / g ^ j = uv.2 / g ^ (j - r) := by
        have hpow : g ^ j = g ^ r * g ^ (j - r) := by rw [← pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hgr,
          Nat.div_eq_of_lt hu_lt, zero_add]
      rw [hdiv]
      exact hv_dig (j - r) (by omega)
  · rw [add_comm]
    exact Nat.div_add_mod n (g ^ r)
  · obtain ⟨hu, _⟩ := Finset.mem_product.mp huv
    have hu_lt : uv.1 < g ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    apply Prod.ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
    · simp [Nat.add_mul_div_left _ _ hgr, Nat.div_eq_of_lt hu_lt]
  · simp [Nat.mod_add_div]

/-! ## Exponential Sum Factorization and Periodic Properties -/

lemma continuous_F_set (S : Finset ℕ) : Continuous (F_set S) := by
  unfold F_set
  exact continuous_sum_finset_aux S _ (fun n _ => continuous_ePhase.comp (by fun_prop))

lemma F_set_periodic (S : Finset ℕ) (α : ℝ) : F_set S (α + 1) = F_set S α := by
  unfold F_set
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h : (α + 1) * (n : ℝ) = α * (n : ℝ) + (n : ℝ) := by ring
  rw [h, ePhase_add, ePhase_nat, mul_one]

lemma norm_F_set_neg (S : Finset ℕ) (α : ℝ) : ‖F_set S (-α)‖ = ‖F_set S α‖ := by
  have hconj : F_set S (-α) = conj (F_set S α) := by
    unfold F_set
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [star_ePhase]
    congr 1
    ring
  rw [hconj, Complex.norm_conj]

lemma norm_F_set_le_card (S : Finset ℕ) (α : ℝ) : ‖F_set S α‖ ≤ (S.card : ℝ) := by
  unfold F_set
  calc ‖∑ n ∈ S, ePhase (α * (n : ℝ))‖
      ≤ ∑ n ∈ S, ‖ePhase (α * (n : ℝ))‖ := norm_sum_le _ _
    _ = (S.card : ℝ) := by simp [norm_ePhase]

lemma digitPoly_add_int (D : Finset ℕ) (θ : ℝ) (m : ℤ) :
    digitPoly D (θ + (m : ℝ)) = digitPoly D θ := by
  unfold digitPoly
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have h : (θ + (m : ℝ)) * (d : ℝ) = θ * (d : ℝ) + ((m * (d : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, ePhase_add_int]

lemma norm_digitPoly_le_card (D : Finset ℕ) (θ : ℝ) : ‖digitPoly D θ‖ ≤ (D.card : ℝ) := by
  unfold digitPoly
  calc ‖∑ d ∈ D, ePhase (θ * (d : ℝ))‖
      ≤ ∑ d ∈ D, ‖ePhase (θ * (d : ℝ))‖ := norm_sum_le _ _
    _ = (D.card : ℝ) := by simp [norm_ePhase]

lemma F_set_digitBox {g : ℕ} (D : Finset ℕ) (hg : 0 < g) (hD : D ⊆ Finset.range g)
    (r : ℕ) (α : ℝ) :
    F_set (digitBox g D r) α = ∏ j ∈ Finset.range r, digitPoly D (((g ^ j : ℕ) : ℝ) * α) := by
  induction r generalizing α with
  | zero =>
    unfold F_set digitBox
    simp [ePhase_zero]
  | succ r ih =>
    rw [Finset.prod_range_succ']
    have hpow0 : (((g ^ 0 : ℕ) : ℝ) * α) = α := by simp
    rw [hpow0]
    have hsplit : F_set (digitBox g D (r + 1)) α =
        ∑ z ∈ digitBox g D r ×ˢ D, ePhase (α * ((z.2 + g * z.1 : ℕ) : ℝ)) := by
      unfold F_set
      refine Finset.sum_nbij' (fun n => (n / g, n % g)) (fun z => z.2 + g * z.1)
        (fun n hn => Finset.mem_product.mpr ((mem_digitBox_succ hg).mp hn))
        (fun z hz => ?_)
        (fun n _ => by simpa [add_comm] using Nat.div_add_mod n g)
        (fun z hz => ?_)
        (fun n _ => ?_)
      · obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
        have hlt : z.2 < g := Finset.mem_range.mp (hD hz2)
        rw [mem_digitBox_succ hg, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hlt, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        exact ⟨hz1, hz2⟩
      · obtain ⟨_, hz2⟩ := Finset.mem_product.mp hz
        have hlt : z.2 < g := Finset.mem_range.mp (hD hz2)
        apply Prod.ext
        · simp [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt hlt]
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      · congr 2
        exact_mod_cast (by simpa [add_comm] using (Nat.div_add_mod n g).symm)
    rw [hsplit, Finset.sum_product]
    have hfac : (∑ u ∈ digitBox g D r, ∑ d ∈ D, ePhase (α * ((d + g * u : ℕ) : ℝ))) =
        (∑ u ∈ digitBox g D r, ePhase (((g : ℝ) * α) * (u : ℝ))) *
          (∑ d ∈ D, ePhase (α * (d : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← ePhase_add]
      congr 1
      push_cast
      ring
    rw [hfac]
    change F_set (digitBox g D r) ((g : ℝ) * α) * digitPoly D α = _
    rw [ih ((g : ℝ) * α)]
    refine congrArg (· * digitPoly D α) (Finset.prod_congr rfl (fun j _ => ?_))
    congr 1
    push_cast [pow_succ']
    ring

lemma F_set_topBox {g b k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) (α : ℝ) :
    F_set (topBox g b k) α =
      (∏ j ∈ Finset.range (k - 1), digitPoly (digitSet g b) (((g ^ j : ℕ) : ℝ) * α)) *
        digitPoly (topDigitSet g b) (((g ^ (k - 1) : ℕ) : ℝ) * α) := by
  have hg0 : 0 < g := by omega
  have hgp : 0 < g ^ (k - 1) := pow_pos hg0 (k - 1)
  unfold F_set
  rw [topBox_eq_image_prod hg hk, Finset.sum_image]
  · rw [Finset.sum_product]
    have hfac : (∑ u ∈ digitBox g (digitSet g b) (k - 1),
        ∑ d ∈ topDigitSet g b, ePhase (α * ((u + d * g ^ (k - 1) : ℕ) : ℝ))) =
        F_set (digitBox g (digitSet g b) (k - 1)) α *
          digitPoly (topDigitSet g b) (((g ^ (k - 1) : ℕ) : ℝ) * α) := by
      unfold F_set digitPoly
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← ePhase_add]
      congr 1
      push_cast
      ring
    rw [hfac, F_set_digitBox _ hg0 (digitSet_subset_range g b)]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_product, digitBox, Finset.mem_filter,
      Finset.mem_range] at hx hy
    have hq : x.2 = y.2 := by
      have hx' := congrArg (fun t => t / g ^ (k - 1)) hxy
      simpa [Nat.add_mul_div_right _ _ hgp, Nat.div_eq_of_lt hx.1.1,
        Nat.div_eq_of_lt hy.1.1] using hx'
    have hr : x.1 = y.1 := by
      have hx' := congrArg (fun t => t % g ^ (k - 1)) hxy
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1.1,
        Nat.mod_eq_of_lt hy.1.1] using hx'
    exact Prod.ext hr hq

/-! ## Pointwise Geometric-Sum Bounds and Bin Majorants -/

lemma norm_sum_range_ePhase_le (g : ℕ) (θ : ℝ) (hθ : 0 < distInt θ) :
    ‖∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))‖ ≤ 1 / (2 * distInt θ) := by
  have hgeom : (ePhase θ - 1) * (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) =
      ePhase (θ * (g : ℝ)) - 1 := by
    induction g with
    | zero => simp [ePhase_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : (ePhase θ - 1) * ePhase (θ * (m : ℝ)) =
          ePhase (θ * ((m + 1 : ℕ) : ℝ)) - ePhase (θ * (m : ℝ)) := by
        rw [sub_mul, one_mul, ← ePhase_add]
        congr 2
        push_cast
        ring
      rw [h1]
      ring
  have hden : 4 * distInt θ ≤ ‖ePhase θ - 1‖ := norm_ePhase_sub_one_ge θ
  have hden_pos : 0 < ‖ePhase θ - 1‖ := lt_of_lt_of_le (by positivity) hden
  have hnum : ‖ePhase (θ * (g : ℝ)) - 1‖ ≤ 2 := by
    calc ‖ePhase (θ * (g : ℝ)) - 1‖
        ≤ ‖ePhase (θ * (g : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_ePhase]
  have hmul : 4 * distInt θ * ‖∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))‖ ≤ 2 := by
    calc 4 * distInt θ * ‖∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))‖
        ≤ ‖ePhase θ - 1‖ * ‖∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ = ‖(ePhase θ - 1) * (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ)))‖ := (norm_mul _ _).symm
      _ = ‖ePhase (θ * (g : ℝ)) - 1‖ := by rw [hgeom]
      _ ≤ 2 := hnum
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma norm_digitPoly_le_inv_distInt {g : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range g)
    (hmiss : (Finset.range g \ D).card ≤ 2) (θ : ℝ) (hθ : 0 < distInt θ) :
    ‖digitPoly D θ‖ ≤ 1 / (2 * distInt θ) + 2 := by
  have hsplit : (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) =
      digitPoly D θ + ∑ d ∈ Finset.range g \ D, ePhase (θ * (d : ℝ)) := by
    unfold digitPoly
    rw [add_comm, Finset.sum_sdiff hD]
  have hsub : digitPoly D θ =
      (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) -
        ∑ d ∈ Finset.range g \ D, ePhase (θ * (d : ℝ)) := by
    linear_combination -hsplit
  rw [hsub]
  have htail : ‖∑ d ∈ Finset.range g \ D, ePhase (θ * (d : ℝ))‖ ≤ 2 := by
    calc ‖∑ d ∈ Finset.range g \ D, ePhase (θ * (d : ℝ))‖
        ≤ ∑ d ∈ Finset.range g \ D, ‖ePhase (θ * (d : ℝ))‖ := norm_sum_le _ _
      _ = ((Finset.range g \ D).card : ℝ) := by simp [norm_ePhase]
      _ ≤ 2 := by exact_mod_cast hmiss
  calc ‖(∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) -
          ∑ d ∈ Finset.range g \ D, ePhase (θ * (d : ℝ))‖
      ≤ ‖∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))‖ +
          ‖∑ d ∈ Finset.range g \ D, ePhase (θ * (d : ℝ))‖ := norm_sub_le _ _
    _ ≤ 1 / (2 * distInt θ) + 2 := add_le_add (norm_sum_range_ePhase_le g θ hθ) htail

lemma distInt_ge_of_mem_Icc_unit {t a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ t) (hb1 : t ≤ 1 - a) :
    a ≤ distInt t := by
  unfold distInt
  have h0 : 0 ≤ t := ha0.trans ha1
  have h1 : t ≤ 1 := by linarith
  by_cases hlt : t < 1 / 2
  · have hfl : ⌊t + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [round_eq, hfl]
    simp [abs_of_nonneg h0, ha1]
  · have hge : 1 / 2 ≤ t := not_lt.mp hlt
    have hfl : ⌊t + 1 / 2⌋ = 1 := by
      rw [Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [round_eq, hfl]
    simp only [Int.cast_one]
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma binBound_nonneg (g m : ℕ) : 0 ≤ binBound g m := by
  unfold binBound
  split_ifs <;> positivity

lemma norm_digitPoly_le_binBound {g m : ℕ} {D : Finset ℕ} (hg : 10 ≤ g)
    (hD : D ⊆ Finset.range g) (hmiss : (Finset.range g \ D).card ≤ 2) (hm : m < g)
    {t : ℝ} (htlo : (m : ℝ) / (g : ℝ) ≤ t) (hthi : t ≤ ((m + 1 : ℕ) : ℝ) / (g : ℝ)) :
    ‖digitPoly D t‖ ≤ binBound g m := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  unfold binBound
  by_cases hcase1 : m ≤ 1 ∨ g ≤ m + 2
  · rw [if_pos hcase1]
    calc ‖digitPoly D t‖ ≤ (D.card : ℝ) := norm_digitPoly_le_card D t
      _ ≤ ((Finset.range g).card : ℝ) := by exact_mod_cast Finset.card_le_card hD
      _ = (g : ℝ) := by simp
  · rw [if_neg hcase1]
    push_neg at hcase1
    obtain ⟨hm2, hmhi⟩ := hcase1
    by_cases hcase2 : 2 * m + 1 ≤ g
    · rw [if_pos hcase2]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have ha_le_t : (m : ℝ) / (g : ℝ) ≤ t := htlo
      have ht_le_1a : t ≤ 1 - (m : ℝ) / (g : ℝ) := by
        have h1 : ((m + 1 : ℕ) : ℝ) / (g : ℝ) ≤ 1 - (m : ℝ) / (g : ℝ) := by
          rw [show (1 : ℝ) - (m : ℝ) / (g : ℝ) = ((g : ℝ) - (m : ℝ)) / (g : ℝ) by
            field_simp [hgpos.ne']]
          apply div_le_div_of_nonneg_right _ hgpos.le
          have hsum_le : m + 1 + m ≤ g := by omega
          have hR : ((m + 1 : ℕ) : ℝ) + (m : ℝ) ≤ (g : ℝ) := by exact_mod_cast hsum_le
          linarith
        exact hthi.trans h1
      have hdist : (m : ℝ) / (g : ℝ) ≤ distInt t :=
        distInt_ge_of_mem_Icc_unit (by positivity) ha_le_t ht_le_1a
      have hdist_pos : 0 < distInt t := lt_of_lt_of_le (by positivity) hdist
      calc ‖digitPoly D t‖ ≤ 1 / (2 * distInt t) + 2 :=
            norm_digitPoly_le_inv_distInt hD hmiss t hdist_pos
        _ ≤ 1 / (2 * ((m : ℝ) / (g : ℝ))) + 2 := by
            have hle : 2 * ((m : ℝ) / (g : ℝ)) ≤ 2 * distInt t := by linarith
            have hdiv := one_div_le_one_div_of_le (by positivity) hle
            linarith
        _ = (g : ℝ) / (2 * (m : ℝ)) + 2 := by
            field_simp [hgpos.ne', hmpos.ne']
    · rw [if_neg hcase2]
      set m' : ℕ := g - 1 - m
      have hm'_ge2 : 2 ≤ m' := by omega
      have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
      have h1a : 1 - (m' : ℝ) / (g : ℝ) = ((m + 1 : ℕ) : ℝ) / (g : ℝ) := by
        have hnat : m' + (m + 1) = g := by omega
        have hR : (m' : ℝ) + ((m + 1 : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast hnat
        field_simp [hgpos.ne']
        linarith
      have ha_le_t : (m' : ℝ) / (g : ℝ) ≤ t := by
        have h1 : (m' : ℝ) / (g : ℝ) ≤ (m : ℝ) / (g : ℝ) := by
          apply div_le_div_of_nonneg_right _ hgpos.le
          exact_mod_cast (show m' ≤ m by omega)
        exact h1.trans htlo
      have ht_le_1a : t ≤ 1 - (m' : ℝ) / (g : ℝ) := by rw [h1a]; exact hthi
      have hdist : (m' : ℝ) / (g : ℝ) ≤ distInt t :=
        distInt_ge_of_mem_Icc_unit (by positivity) ha_le_t ht_le_1a
      have hdist_pos : 0 < distInt t := lt_of_lt_of_le (by positivity) hdist
      calc ‖digitPoly D t‖ ≤ 1 / (2 * distInt t) + 2 :=
            norm_digitPoly_le_inv_distInt hD hmiss t hdist_pos
        _ ≤ 1 / (2 * ((m' : ℝ) / (g : ℝ))) + 2 := by
            have hle : 2 * ((m' : ℝ) / (g : ℝ)) ≤ 2 * distInt t := by linarith
            have hdiv := one_div_le_one_div_of_le (by positivity) hle
            linarith
        _ = (g : ℝ) / (2 * (m' : ℝ)) + 2 := by
            field_simp [hgpos.ne', hm'pos.ne']

lemma sum_binBound_le {g : ℕ} (hg : 10 ≤ g) :
    (∑ m ∈ Finset.range g, binBound g m) ≤ (g : ℝ) * (8 + Real.log (g : ℝ)) := by
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  let S1 := (Finset.range g).filter (fun m => m ≤ 1 ∨ g ≤ m + 2)
  let S2 := (Finset.range g).filter (fun m => ¬ (m ≤ 1 ∨ g ≤ m + 2) ∧ 2 * m + 1 ≤ g)
  let S3 := (Finset.range g).filter (fun m => ¬ (m ≤ 1 ∨ g ≤ m + 2) ∧ ¬ (2 * m + 1 ≤ g))
  have hpart : (∑ m ∈ Finset.range g, binBound g m) =
      (∑ m ∈ S1, binBound g m) + (∑ m ∈ S2, binBound g m) + (∑ m ∈ S3, binBound g m) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range g)
      (fun m => m ≤ 1 ∨ g ≤ m + 2) (fun m => binBound g m)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range g).filter (fun m => ¬ (m ≤ 1 ∨ g ≤ m + 2)))
      (fun m => 2 * m + 1 ≤ g) (fun m => binBound g m)).symm
    rw [h1, h2]
    simp only [S1, S2, S3, Finset.filter_filter]
    ring
  have hS1_card : S1.card ≤ 4 := by
    have hsub : S1 ⊆ {0, 1, g - 2, g - 1} := by
      intro m hm
      simp only [S1, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at hm ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by
      calc ({0, 1, g - 2, g - 1} : Finset ℕ).card
          ≤ ({1, g - 2, g - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({g - 2, g - 1} : Finset ℕ).card + 1 + 1 := by
            have := Finset.card_insert_le 1 ({g - 2, g - 1} : Finset ℕ); omega
        _ ≤ 4 := by have := Finset.card_le_two (a := g - 2) (b := g - 1); omega)
  have hS1 : (∑ m ∈ S1, binBound g m) ≤ 4 * (g : ℝ) := by
    have heq : (∑ m ∈ S1, binBound g m) = ∑ _m ∈ S1, (g : ℝ) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have h := (Finset.mem_filter.mp hm).2
      simp [binBound, h]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    have hR : (S1.card : ℝ) ≤ 4 := by exact_mod_cast hS1_card
    nlinarith
  have hharm : (∑ d ∈ Finset.Icc 1 g, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (g : ℝ) := by
    have h := harmonic_Icc_le g
    have hmax : max (1 : ℝ) (g : ℝ) = (g : ℝ) := max_eq_right (by exact_mod_cast (show 1 ≤ g by omega))
    rwa [hmax] at h
  have hS23_card : S2.card + S3.card ≤ g := by
    have hdisj : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro m hm2 hm3
      exact (Finset.mem_filter.mp hm3).2.2 (Finset.mem_filter.mp hm2).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : S2 ∪ S3 ⊆ Finset.range g := by
      intro m hm
      rcases Finset.mem_union.mp hm with h | h <;> exact (Finset.mem_filter.mp h).1
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range g)
  have hS2_exact : (∑ m ∈ S2, binBound g m) ≤
      ((g : ℝ) / 2) * (1 + Real.log (g : ℝ)) + 2 * (S2.card : ℝ) := by
    have heq : (∑ m ∈ S2, binBound g m) = ∑ m ∈ S2, ((g : ℝ) / (2 * (m : ℝ)) + 2) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      obtain ⟨_, hnot, hle⟩ := Finset.mem_filter.mp hm
      simp [binBound, hnot, hle]
    rw [heq, Finset.sum_add_distrib]
    have h1 : (∑ m ∈ S2, (g : ℝ) / (2 * (m : ℝ))) ≤ ((g : ℝ) / 2) * (1 + Real.log (g : ℝ)) := by
      have hrew : (∑ m ∈ S2, (g : ℝ) / (2 * (m : ℝ))) =
          ((g : ℝ) / 2) * ∑ m ∈ S2, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
      rw [hrew]
      have hsub : S2 ⊆ Finset.Icc 1 g := by
        intro m hm
        simp only [S2, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hharm)
        (by positivity)
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hS3_exact : (∑ m ∈ S3, binBound g m) ≤
      ((g : ℝ) / 2) * (1 + Real.log (g : ℝ)) + 2 * (S3.card : ℝ) := by
    have heq : (∑ m ∈ S3, binBound g m) =
        ∑ m ∈ S3, ((g : ℝ) / (2 * ((g - 1 - m : ℕ) : ℝ)) + 2) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      obtain ⟨_, hnot, hgt⟩ := Finset.mem_filter.mp hm
      simp [binBound, hnot, hgt]
    rw [heq, Finset.sum_add_distrib]
    have h1 : (∑ m ∈ S3, (g : ℝ) / (2 * ((g - 1 - m : ℕ) : ℝ))) ≤
        ((g : ℝ) / 2) * (1 + Real.log (g : ℝ)) := by
      have hrew : (∑ m ∈ S3, (g : ℝ) / (2 * ((g - 1 - m : ℕ) : ℝ))) =
          ((g : ℝ) / 2) * ∑ m ∈ S3, (1 : ℝ) / ((g - 1 - m : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
      rw [hrew]
      have hinj : Set.InjOn (fun m => g - 1 - m) (S3 : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        simp only [Finset.mem_coe, S3, Finset.mem_filter, Finset.mem_range] at hx hy; omega
      have himg : (∑ m ∈ S3, (1 : ℝ) / ((g - 1 - m : ℕ) : ℝ)) =
          ∑ d ∈ S3.image (fun m => g - 1 - m), (1 : ℝ) / (d : ℝ) :=
        (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ))
          (fun x hx y hy h => hinj hx hy h)).symm
      rw [himg]
      have hsub : S3.image (fun m => g - 1 - m) ⊆ Finset.Icc 1 g := by
        intro d hd
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
        simp only [S3, Finset.mem_filter, Finset.mem_range] at hm
        exact Finset.mem_Icc.mpr (by omega)
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hharm)
        (by positivity)
    simp only [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hS23R : (S2.card : ℝ) + (S3.card : ℝ) ≤ (g : ℝ) := by exact_mod_cast hS23_card
  rw [hpart]
  nlinarith

/-! ## Master Digit-Bin Product Bound (Continuous L1 and Discrete Farey L1) -/

def binProd (g L s : ℕ) : ℝ :=
  ∏ j ∈ Finset.range L, binBound g ((s / g ^ (L - 1 - j)) % g)

lemma binProd_nonneg (g L s : ℕ) : 0 ≤ binProd g L s :=
  Finset.prod_nonneg (fun _ _ => binBound_nonneg g _)

lemma sum_binProd_eq (g L : ℕ) (hg : 0 < g) :
    (∑ s ∈ Finset.range (g ^ L), binProd g L s) = (∑ m ∈ Finset.range g, binBound g m) ^ L := by
  induction L with
  | zero =>
    simp [binProd]
  | succ L ih =>
    have hgl : 0 < g ^ L := pow_pos hg L
    have hsplit : (∑ s ∈ Finset.range (g ^ (L + 1)), binProd g (L + 1) s) =
        ∑ ms ∈ Finset.range g ×ˢ Finset.range (g ^ L),
          binBound g ms.1 * binProd g L ms.2 := by
      refine Finset.sum_nbij' (fun s => (s / g ^ L, s % g ^ L)) (fun ms => ms.1 * g ^ L + ms.2)
        (fun s hs => ?_) (fun ms hms => ?_) (fun s _ => ?_) (fun ms hms => ?_) (fun s hs => ?_)
      · simp only [Finset.mem_range] at hs
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt s hgl)⟩
        rw [Nat.div_lt_iff_lt_mul hgl]
        simpa [pow_succ'] using hs
      · obtain ⟨hm, hs'⟩ := Finset.mem_product.mp hms
        simp only [Finset.mem_range] at hm hs' ⊢
        have h1 : (ms.1 + 1) * g ^ L ≤ g * g ^ L := Nat.mul_le_mul_right _ hm
        rw [pow_succ']
        nlinarith
      · rw [mul_comm]
        exact Nat.div_add_mod s (g ^ L)
      · obtain ⟨hm, hs'⟩ := Finset.mem_product.mp hms
        simp only [Finset.mem_range] at hm hs'
        apply Prod.ext
        · simp only
          rw [add_comm, Nat.add_mul_div_right _ _ hgl, Nat.div_eq_of_lt hs', zero_add]
        · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs']
      · unfold binProd
        rw [Finset.prod_range_succ']
        have h0 : (s / g ^ (L + 1 - 1 - 0)) % g = (s / g ^ L) % g := by
          have : L + 1 - 1 - 0 = L := by omega
          rw [this]
        have hs_lt : s / g ^ L < g := by
          rw [Nat.div_lt_iff_lt_mul hgl]
          simpa [pow_succ'] using Finset.mem_range.mp hs
        rw [h0, Nat.mod_eq_of_lt hs_lt, mul_comm]
        congr 1
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hjL : j < L := Finset.mem_range.mp hj
        have hexp : L + 1 - 1 - (j + 1) = L - 1 - j := by omega
        rw [hexp]
        congr 1
        set rs := s % g ^ L
        set qs := s / g ^ L
        have hpow : g ^ L = g ^ (L - 1 - j) * (g * g ^ j) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h1 : s = rs + g ^ L * qs := by
          dsimp only [rs, qs]; rw [add_comm]; exact (Nat.div_add_mod s (g ^ L)).symm
        conv_lhs => rw [h1, hpow]
        rw [show g ^ (L - 1 - j) * (g * g ^ j) * qs =
          g ^ (L - 1 - j) * (g * (g ^ j * qs)) by ring,
          Nat.add_mul_div_left _ _ (pow_pos hg _), Nat.add_mul_mod_self_left]
    rw [hsplit, Finset.sum_product, ← Finset.sum_mul_sum, ih, pow_succ']

lemma norm_prod_digitPoly_le_binProd {g L s : ℕ} (hg : 10 ≤ g)
    (Ds : ℕ → Finset ℕ) (hD : ∀ j < L, Ds j ⊆ Finset.range g)
    (hmiss : ∀ j < L, (Finset.range g \ Ds j).card ≤ 2)
    (hs : s < g ^ L) {α : ℝ}
    (hαlo : (s : ℝ) / ((g ^ L : ℕ) : ℝ) ≤ α)
    (hαhi : α ≤ ((s + 1 : ℕ) : ℝ) / ((g ^ L : ℕ) : ℝ)) :
    ‖∏ j ∈ Finset.range L, digitPoly (Ds j) (((g ^ j : ℕ) : ℝ) * α)‖ ≤ binProd g L s := by
  have hg0 : 0 < g := by omega
  induction L generalizing Ds s α with
  | zero =>
    simp [binProd]
  | succ L ih =>
    have hgl_pos : (0 : ℝ) < ((g ^ L : ℕ) : ℝ) := by exact_mod_cast pow_pos hg0 L
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg0
    set m : ℕ := s / g ^ L
    set s' : ℕ := s % g ^ L
    have hm_lt : m < g := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hg0 L)]
      simpa [pow_succ'] using hs
    have hs'_lt : s' < g ^ L := Nat.mod_lt s (pow_pos hg0 L)
    have hs_eq : s = m * g ^ L + s' := by
      dsimp only [m, s']; rw [mul_comm]; exact (Nat.div_add_mod s (g ^ L)).symm
    have hα_m_lo : (m : ℝ) / (g : ℝ) ≤ α := by
      have h1 : (m : ℝ) / (g : ℝ) ≤ (s : ℝ) / ((g ^ (L + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hg_pos (by positivity)]
        have hnat : m * g ^ (L + 1) ≤ s * g := by
          rw [pow_succ', hs_eq]
          nlinarith
        exact_mod_cast hnat
      exact h1.trans hαlo
    have hα_m_hi : α ≤ ((m + 1 : ℕ) : ℝ) / (g : ℝ) := by
      have h1 : ((s + 1 : ℕ) : ℝ) / ((g ^ (L + 1) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (g : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hg_pos]
        have hnat : (s + 1) * g ≤ (m + 1) * g ^ (L + 1) := by
          rw [pow_succ', hs_eq]
          nlinarith
        exact_mod_cast hnat
      exact hαhi.trans h1
    set u : ℝ := (g : ℝ) * α - (m : ℝ)
    have hu_lo : (s' : ℝ) / ((g ^ L : ℕ) : ℝ) ≤ u := by
      dsimp only [u]
      rw [div_le_iff₀ hgl_pos] at *
      have hgl1 : ((g ^ (L + 1) : ℕ) : ℝ) = (g : ℝ) * ((g ^ L : ℕ) : ℝ) := by
        push_cast [pow_succ']; ring
      have hlo' : (s : ℝ) ≤ α * ((g : ℝ) * ((g ^ L : ℕ) : ℝ)) := by
        rw [← hgl1]; exact (div_le_iff₀ (by positivity)).mp hαlo
      have hsR : (s : ℝ) = (m : ℝ) * ((g ^ L : ℕ) : ℝ) + (s' : ℝ) := by exact_mod_cast hs_eq
      linarith
    have hu_hi : u ≤ ((s' + 1 : ℕ) : ℝ) / ((g ^ L : ℕ) : ℝ) := by
      dsimp only [u]
      rw [le_div_iff₀ hgl_pos]
      have hgl1 : ((g ^ (L + 1) : ℕ) : ℝ) = (g : ℝ) * ((g ^ L : ℕ) : ℝ) := by
        push_cast [pow_succ']; ring
      have hhi' : α * ((g : ℝ) * ((g ^ L : ℕ) : ℝ)) ≤ ((s + 1 : ℕ) : ℝ) := by
        rw [← hgl1]; exact (le_div_iff₀ (by positivity)).mp hαhi
      have hsR : ((s + 1 : ℕ) : ℝ) = (m : ℝ) * ((g ^ L : ℕ) : ℝ) + ((s' + 1 : ℕ) : ℝ) := by
        have : s + 1 = m * g ^ L + (s' + 1) := by omega
        exact_mod_cast this
      linarith
    rw [Finset.prod_range_succ', norm_mul]
    have h0 : (((g ^ 0 : ℕ) : ℝ) * α) = α := by simp
    rw [h0]
    have hhead : ‖digitPoly (Ds 0) α‖ ≤ binBound g m :=
      norm_digitPoly_le_binBound hg (hD 0 (by omega)) (hmiss 0 (by omega)) hm_lt hα_m_lo hα_m_hi
    have htail_eq : (∏ j ∈ Finset.range L, digitPoly (Ds (j + 1)) (((g ^ (j + 1) : ℕ) : ℝ) * α)) =
        ∏ j ∈ Finset.range L, digitPoly (Ds (j + 1)) (((g ^ j : ℕ) : ℝ) * u) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      have harg : (((g ^ (j + 1) : ℕ) : ℝ) * α) =
          (((g ^ j : ℕ) : ℝ) * u) + ((((g ^ j * m : ℕ) : ℤ)) : ℝ) := by
        dsimp only [u]
        push_cast [pow_succ']
        ring
      rw [harg, digitPoly_add_int]
    rw [htail_eq]
    have htail : ‖∏ j ∈ Finset.range L, digitPoly (Ds (j + 1)) (((g ^ j : ℕ) : ℝ) * u)‖ ≤
        binProd g L s' :=
      ih (fun j => Ds (j + 1)) (fun j hj => hD (j + 1) (by omega))
        (fun j hj => hmiss (j + 1) (by omega)) hs'_lt hu_lo hu_hi
    have hbin_eq : binProd g (L + 1) s = binProd g L s' * binBound g m := by
      unfold binProd
      rw [Finset.prod_range_succ']
      have h0' : (s / g ^ (L + 1 - 1 - 0)) % g = m := by
        have : L + 1 - 1 - 0 = L := by omega
        rw [this]
        exact Nat.mod_eq_of_lt hm_lt
      rw [h0']
      congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjL : j < L := Finset.mem_range.mp hj
      have hexp : L + 1 - 1 - (j + 1) = L - 1 - j := by omega
      rw [hexp]
      congr 1
      have hpow : g ^ L = g ^ (L - 1 - j) * (g * g ^ j) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have h1 : s = s' + g ^ L * m := by rw [hs_eq]; ring
      conv_lhs => rw [h1, hpow]
      rw [show g ^ (L - 1 - j) * (g * g ^ j) * m =
        g ^ (L - 1 - j) * (g * (g ^ j * m)) by ring,
        Nat.add_mul_div_left _ _ (pow_pos hg0 _), Nat.add_mul_mod_self_left]
    rw [hbin_eq]
    exact mul_le_mul htail hhead (norm_nonneg _) (binProd_nonneg g L s')

lemma integral_norm_F_set_topBox_le {g b k : ℕ} (hg : 10 ≤ g) (hb : b < g) (hk : 1 ≤ k) (a : ℝ) :
    (∫ α in a..(a + 1), ‖F_set (topBox g b k) (-α)‖) ≤ (8 + Real.log (g : ℝ)) ^ k := by
  have hg0 : 0 < g := by omega
  have hper : Function.Periodic (fun α : ℝ => ‖F_set (topBox g b k) (-α)‖) 1 := by
    intro x
    simp only [norm_F_set_neg]
    exact congrArg norm (F_set_periodic (topBox g b k) x)
  have hshift := hper.intervalIntegral_add_eq a 0
  simp only [zero_add] at hshift
  rw [hshift]
  have hrew : (∫ α in (0 : ℝ)..1, ‖F_set (topBox g b k) (-α)‖) =
      ∫ α in (0 : ℝ)..1, ‖F_set (topBox g b k) α‖ :=
    intervalIntegral.integral_congr (fun α _ => norm_F_set_neg _ α)
  rw [hrew]
  set M : ℕ := g ^ k
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast pow_pos hg0 k
  have hcont : Continuous (fun α : ℝ => ‖F_set (topBox g b k) α‖) :=
    (continuous_F_set _).norm
  have hsplit : (∫ α in (0 : ℝ)..1, ‖F_set (topBox g b k) α‖) =
      ∑ s ∈ Finset.range M,
        ∫ α in ((s : ℝ) / (M : ℝ))..(((s + 1 : ℕ) : ℝ) / (M : ℝ)),
          ‖F_set (topBox g b k) α‖ := by
    have haux : ∀ m : ℕ, m ≤ M →
        (∫ α in (0 : ℝ)..((m : ℝ) / (M : ℝ)), ‖F_set (topBox g b k) α‖) =
          ∑ s ∈ Finset.range m,
            ∫ α in ((s : ℝ) / (M : ℝ))..(((s + 1 : ℕ) : ℝ) / (M : ℝ)),
              ‖F_set (topBox g b k) α‖ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmM
        rw [Finset.sum_range_succ, ← ih (by omega)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have := haux M le_rfl
    rwa [div_self hMpos.ne'] at this
  rw [hsplit]
  have hterm : ∀ s ∈ Finset.range M,
      (∫ α in ((s : ℝ) / (M : ℝ))..(((s + 1 : ℕ) : ℝ) / (M : ℝ)),
        ‖F_set (topBox g b k) α‖) ≤ binProd g k s / (M : ℝ) := by
    intro s hs
    have hsM : s < g ^ k := Finset.mem_range.mp hs
    have hle : (s : ℝ) / (M : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMpos.le
      exact_mod_cast Nat.le_succ s
    have hlen : ((s + 1 : ℕ) : ℝ) / (M : ℝ) - (s : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
      push_cast; field_simp [hMpos.ne']; ring
    let Ds : ℕ → Finset ℕ := fun j => if j = k - 1 then topDigitSet g b else digitSet g b
    have hD_sub : ∀ j < k, Ds j ⊆ Finset.range g := by
      intro j _; dsimp only [Ds]; split_ifs
      · exact topDigitSet_subset_range g b
      · exact digitSet_subset_range g b
    have hD_miss : ∀ j < k, (Finset.range g \ Ds j).card ≤ 2 := by
      intro j _; dsimp only [Ds]; split_ifs
      · exact card_range_sdiff_topDigitSet hb
      · exact card_range_sdiff_digitSet hb
    have hbound : ∀ α ∈ Set.Icc ((s : ℝ) / (M : ℝ)) (((s + 1 : ℕ) : ℝ) / (M : ℝ)),
        ‖F_set (topBox g b k) α‖ ≤ binProd g k s := by
      intro α hα
      have hF_eq : F_set (topBox g b k) α =
          ∏ j ∈ Finset.range k, digitPoly (Ds j) (((g ^ j : ℕ) : ℝ) * α) := by
        rw [F_set_topBox (by omega) hk α]
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl (fun j hj => ?_)
          have hjlt : j < k - 1 := Finset.mem_range.mp hj
          simp [Ds, show j ≠ k - 1 by omega]
        · simp [Ds]
      rw [hF_eq]
      exact norm_prod_digitPoly_le_binProd hg Ds hD_sub hD_miss hsM hα.1 hα.2
    calc (∫ α in ((s : ℝ) / (M : ℝ))..(((s + 1 : ℕ) : ℝ) / (M : ℝ)),
            ‖F_set (topBox g b k) α‖)
        ≤ ∫ _α in ((s : ℝ) / (M : ℝ))..(((s + 1 : ℕ) : ℝ) / (M : ℝ)), binProd g k s := by
          refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
            intervalIntegrable_const hbound
      _ = binProd g k s / (M : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
          ring
  calc (∑ s ∈ Finset.range M,
          ∫ α in ((s : ℝ) / (M : ℝ))..(((s + 1 : ℕ) : ℝ) / (M : ℝ)),
            ‖F_set (topBox g b k) α‖)
      ≤ ∑ s ∈ Finset.range M, binProd g k s / (M : ℝ) := Finset.sum_le_sum hterm
    _ = (∑ s ∈ Finset.range (g ^ k), binProd g k s) / ((g ^ k : ℕ) : ℝ) := by
        rw [Finset.sum_div]
    _ = ((∑ m ∈ Finset.range g, binBound g m) / (g : ℝ)) ^ k := by
        rw [sum_binProd_eq g k hg0, div_pow]
        push_cast
        rfl
    _ ≤ (8 + Real.log (g : ℝ)) ^ k := by
        refine pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => binBound_nonneg g _))
          (Nat.cast_nonneg g)) ?_ k
        rw [div_le_iff₀ (by exact_mod_cast hg0 : (0 : ℝ) < (g : ℝ))]
        linarith [sum_binBound_le hg]

lemma sum_ePhase_div_eq (d n : ℕ) (hd : 1 ≤ d) :
    (∑ r ∈ Finset.range d, ePhase (-((r : ℝ) * (n : ℝ) / (d : ℝ)))) =
      if d ∣ n then (d : ℂ) else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hdv : d ∣ n
  · rw [if_pos hdv]
    obtain ⟨m, rfl⟩ := hdv
    have h1 : ∀ r ∈ Finset.range d, ePhase (-((r : ℝ) * ((d * m : ℕ) : ℝ) / (d : ℝ))) = 1 := by
      intro r _
      have harg : -((r : ℝ) * ((d * m : ℕ) : ℝ) / (d : ℝ)) = (((-((r * m : ℕ) : ℤ)) : ℤ) : ℝ) := by
        push_cast; field_simp [hd_pos.ne']
      rw [harg, ePhase_int]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [if_neg hdv]
    let ζ : ℂ := ePhase (-((n : ℝ) / (d : ℝ)))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hdist : 4 * distInt (-((n : ℝ) / (d : ℝ))) ≤ ‖ζ - 1‖ := norm_ePhase_sub_one_ge _
      rw [h1, sub_self, norm_zero] at hdist
      have hdist0 : distInt (-((n : ℝ) / (d : ℝ))) = 0 :=
        le_antisymm (by linarith) (distInt_nonneg _)
      rw [distInt_neg] at hdist0
      unfold distInt at hdist0
      have hsub0 : (n : ℝ) / (d : ℝ) - (round ((n : ℝ) / (d : ℝ)) : ℝ) = 0 := abs_eq_zero.mp hdist0
      set q : ℤ := round ((n : ℝ) / (d : ℝ))
      have hnd : (n : ℝ) = (q : ℝ) * (d : ℝ) := by
        have hq : (n : ℝ) / (d : ℝ) = (q : ℝ) := sub_eq_zero.mp hsub0
        exact (div_eq_iff hd_pos.ne').mp hq
      have hq_nn : 0 ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) * (d : ℝ) := by rw [← hnd]; positivity
        have : (0 : ℝ) ≤ (q : ℝ) := nonneg_of_mul_nonneg_left this hd_pos
        exact_mod_cast this
      have hnat : n = d * q.toNat := by
        have hq_eq : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hq_nn]
        have h1 : (n : ℝ) = ((d * q.toNat : ℕ) : ℝ) := by
          rw [hnd, Nat.cast_mul, hq_eq, mul_comm]
        exact_mod_cast h1
      exact hdv ⟨q.toNat, hnat⟩
    have hpow : ζ ^ d = 1 := by
      have h1 : ∀ m : ℕ, ζ ^ m = ePhase (-((m : ℝ) * (n : ℝ) / (d : ℝ))) := by
        intro m
        induction m with
        | zero => simp [ePhase_zero]
        | succ m ih =>
          rw [pow_succ, ih, ← ePhase_add]
          congr 1; push_cast; ring
      rw [h1 d]
      have harg : -((d : ℝ) * (n : ℝ) / (d : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) := by
        push_cast; field_simp [hd_pos.ne']
      rw [harg, ePhase_int]
    have hsum : (∑ r ∈ Finset.range d, ePhase (-((r : ℝ) * (n : ℝ) / (d : ℝ)))) =
        ∑ r ∈ Finset.range d, ζ ^ r := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have h1 : ∀ m : ℕ, ζ ^ m = ePhase (-((m : ℝ) * (n : ℝ) / (d : ℝ))) := by
        intro m
        induction m with
        | zero => simp [ePhase_zero]
        | succ m ih =>
          rw [pow_succ, ih, ← ePhase_add]; congr 1; push_cast; ring
      exact (h1 r).symm
    rw [hsum]
    have hmul : (ζ - 1) * ∑ r ∈ Finset.range d, ζ ^ r = ζ ^ d - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ d
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne)

lemma F_set_filter_dvd (S : Finset ℕ) (d : ℕ) (hd : 1 ≤ d) (α : ℝ) :
    F_set (S.filter (fun n => d ∣ n)) α =
      ((d : ℂ))⁻¹ * ∑ r ∈ Finset.range d, F_set S (α - (r : ℝ) / (d : ℝ)) := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold F_set
  rw [Finset.sum_comm]
  have hinner : ∀ n ∈ S,
      (∑ r ∈ Finset.range d, ePhase ((α - (r : ℝ) / (d : ℝ)) * (n : ℝ))) =
        ePhase (α * (n : ℝ)) * (if d ∣ n then (d : ℂ) else 0) := by
    intro n _
    rw [← sum_ePhase_div_eq d n hd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← ePhase_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl hinner, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases hdv : d ∣ n
  · simp only [hdv, ite_true]
    rw [← mul_assoc, mul_comm ((d : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
  · simp [hdv]

lemma integral_norm_F_set_topBoxDiv_le {g b k d : ℕ} (hg : 10 ≤ g) (hb : b < g)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (a : ℝ) :
    (∫ α in a..(a + 1), ‖F_set (topBoxDiv g b k d) (-α)‖) ≤ (8 + Real.log (g : ℝ)) ^ k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcont : ∀ r ∈ Finset.range d,
      Continuous (fun α : ℝ => ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖) := by
    intro r _
    exact ((continuous_F_set _).comp (by fun_prop)).norm
  have hpt : ∀ α : ℝ,
      ‖F_set (topBoxDiv g b k d) (-α)‖ ≤
        (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖ := by
    intro α
    unfold topBoxDiv
    rw [F_set_filter_dvd _ d hd (-α), norm_mul, norm_inv, Complex.norm_natCast, one_div]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hle_int : (∫ α in a..(a + 1), ‖F_set (topBoxDiv g b k d) (-α)‖) ≤
      (1 / (d : ℝ)) * ∑ r ∈ Finset.range d,
        ∫ α in a..(a + 1), ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖ := by
    have h1 : (∫ α in a..(a + 1), ‖F_set (topBoxDiv g b k d) (-α)‖) ≤
        ∫ α in a..(a + 1),
          (1 / (d : ℝ)) * ∑ r ∈ Finset.range d, ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖ := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (((continuous_F_set _).comp continuous_neg).norm.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_sum_finset_aux _ _ hcont)).intervalIntegrable _ _)
        (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_sum_finset_aux _ _ _ _ hcont] at h1
    exact h1
  have hterm : ∀ r ∈ Finset.range d,
      (∫ α in a..(a + 1), ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖) ≤
        (8 + Real.log (g : ℝ)) ^ k := by
    intro r _
    have hsub : (∫ α in a..(a + 1), ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖) =
        ∫ u in (a + (r : ℝ) / (d : ℝ))..(a + (r : ℝ) / (d : ℝ) + 1),
          ‖F_set (topBox g b k) (-u)‖ := by
      have h := intervalIntegral.integral_comp_add_right
        (fun u : ℝ => ‖F_set (topBox g b k) (-u)‖) ((r : ℝ) / (d : ℝ)) (a := a) (b := a + 1)
      have harg : (fun x : ℝ => ‖F_set (topBox g b k) (-(x + (r : ℝ) / (d : ℝ)))‖) =
          fun x : ℝ => ‖F_set (topBox g b k) (-x - (r : ℝ) / (d : ℝ))‖ := by
        ext x; congr 2; ring
      rw [harg] at h
      rw [h]
      congr 1
      ring
    rw [hsub]
    exact integral_norm_F_set_topBox_le hg hb hk _
  calc (∫ α in a..(a + 1), ‖F_set (topBoxDiv g b k d) (-α)‖)
      ≤ (1 / (d : ℝ)) * ∑ r ∈ Finset.range d,
          ∫ α in a..(a + 1), ‖F_set (topBox g b k) (-α - (r : ℝ) / (d : ℝ))‖ := hle_int
    _ ≤ (1 / (d : ℝ)) * ∑ _r ∈ Finset.range d, (8 + Real.log (g : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (8 + Real.log (g : ℝ)) ^ k := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hd_pos.ne']

/-! ## Discrete Farey L1 Bound and Small-Modulus Pointwise Bounds -/

lemma sum_farey_norm_F_set_digitBox_le {g b R r : ℕ} (hg : 10 ≤ g) (hb : b < g)
    (hR : 2 ≤ R) (hLr : Nat.log g (R ^ 2) + 1 ≤ r) :
    let L := Nat.log g (R ^ 2) + 1
    (∑ q ∈ Finset.Ico (max 2 (R / 2)) R, ∑ a ∈ redRes q,
        ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) ≤
      ((g - 1 : ℝ) ^ r) * (10 + 2 * Real.log (g : ℝ)) ^ L := by
  dsimp only
  set L : ℕ := Nat.log g (R ^ 2) + 1
  have hg0 : 0 < g := by omega
  have hgL_gt : R ^ 2 < g ^ L := Nat.lt_pow_succ_log_self (by omega) (R ^ 2)
  have hgL_pos : (0 : ℝ) < ((g ^ L : ℕ) : ℝ) := by exact_mod_cast pow_pos hg0 L
  -- Factor F_set(digitBox r) into first L digits times remaining r - L digits
  have hfac : ∀ α : ℝ,
      ‖F_set (digitBox g (digitSet g b) r) (-α)‖ ≤
        ‖F_set (digitBox g (digitSet g b) L) α‖ * ((g - 1 : ℝ) ^ (r - L)) := by
    intro α
    rw [norm_F_set_neg, F_set_digitBox _ hg0 (digitSet_subset_range g b) r α,
      F_set_digitBox _ hg0 (digitSet_subset_range g b) L α]
    have hr_eq : r = L + (r - L) := by omega
    conv_lhs => rw [hr_eq, Finset.prod_range_add]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_prod]
    calc ∏ j ∈ Finset.range (r - L),
            ‖digitPoly (digitSet g b) (((g ^ (L + j) : ℕ) : ℝ) * α)‖
        ≤ ∏ _j ∈ Finset.range (r - L), ((g - 1 : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
          have h := norm_digitPoly_le_card (digitSet g b) (((g ^ (L + j) : ℕ) : ℝ) * α)
          rw [card_digitSet hb] at h
          have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rwa [hcast] at h
      _ = (g - 1 : ℝ) ^ (r - L) := by simp
  -- Index Farey points (q, a) injectively into bins s ∈ range (g ^ L)
  let I : Finset (ℕ × ℕ) :=
    (Finset.Ico (max 2 (R / 2)) R).biUnion (fun q => (redRes q).image (fun a => (q, a)))
  have hsum_I : (∑ q ∈ Finset.Ico (max 2 (R / 2)) R, ∑ a ∈ redRes q,
        ‖F_set (digitBox g (digitSet g b) L) ((a : ℝ) / (q : ℝ))‖) =
      ∑ x ∈ I, ‖F_set (digitBox g (digitSet g b) L) ((x.2 : ℝ) / (x.1 : ℝ))‖ := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.sum_image]
      intro a _ a' _ h
      exact (Prod.mk.inj h).2
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hx2
      exact hne (Prod.mk.inj h2).1.symm
  let binOf : ℕ × ℕ → ℕ := fun x => Nat.floor (((x.2 : ℝ) / (x.1 : ℝ)) * ((g ^ L : ℕ) : ℝ))
  have hbin_lt : ∀ x ∈ I, binOf x < g ^ L := by
    intro x hx
    obtain ⟨q, hq, hx_img⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx_img
    have ha_lt : a' < q := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have := (Finset.mem_Ico.mp hq).1; exact_mod_cast (show 0 < q by omega)
    have hfrac_lt : (a' : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha_lt)
    have hmul_lt : ((a' : ℝ) / (q : ℝ)) * ((g ^ L : ℕ) : ℝ) < ((g ^ L : ℕ) : ℝ) := by nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hmul_lt
  have hbin_inj : Set.InjOn binOf (I : Set (ℕ × ℕ)) := by
    intro x hx y hy hbin_eq
    have hx_mem : 2 ≤ x.1 ∧ x.1 < R ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
      obtain ⟨q, hq, hx_img⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx_img
      have hqI := Finset.mem_Ico.mp hq
      have haF := Finset.mem_filter.mp ha'
      exact ⟨le_trans (le_max_left 2 _) hqI.1, hqI.2, Finset.mem_range.mp haF.1, haF.2⟩
    have hy_mem : 2 ≤ y.1 ∧ y.1 < R ∧ y.2 < y.1 ∧ Nat.Coprime y.2 y.1 := by
      obtain ⟨q, hq, hy_img⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy_img
      have hqI := Finset.mem_Ico.mp hq
      have haF := Finset.mem_filter.mp ha'
      exact ⟨le_trans (le_max_left 2 _) hqI.1, hqI.2, Finset.mem_range.mp haF.1, haF.2⟩
    by_contra hxy
    have hne_cross : (x.2 : ℤ) * (y.1 : ℤ) ≠ (y.2 : ℤ) * (x.1 : ℤ) := by
      intro heq
      have hnat : x.2 * y.1 = y.2 * x.1 := by exact_mod_cast heq
      have h12 : x.1 ∣ y.1 :=
        (hx_mem.2.2.2.symm).dvd_of_dvd_mul_left ⟨y.2, by linarith⟩
      have h21 : y.1 ∣ x.1 :=
        (hy_mem.2.2.2.symm).dvd_of_dvd_mul_left ⟨x.2, by linarith⟩
      have hqeq : x.1 = y.1 := Nat.dvd_antisymm h12 h21
      have haeq : x.2 = y.2 := by
        have : x.2 * x.1 = y.2 * x.1 := by rw [← hqeq] at hnat; exact hnat
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x.1) this
      exact hxy (Prod.ext hqeq haeq)
    have hx1_pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (show 0 < x.1 by omega)
    have hy1_pos : (0 : ℝ) < (y.1 : ℝ) := by exact_mod_cast (show 0 < y.1 by omega)
    have hgap : 1 / ((x.1 : ℝ) * (y.1 : ℝ)) ≤ |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hne_cross)
      have h1R : (1 : ℝ) ≤ |(x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)| := by
        have := (show (1 : ℝ) ≤ ((|(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| : ℤ) : ℝ) by
          exact_mod_cast h1)
        simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using this
      have hrew : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
          ((x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)) / ((x.1 : ℝ) * (y.1 : ℝ)) := by
        field_simp [hx1_pos.ne', hy1_pos.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hx1_pos hy1_pos)]
      exact div_le_div_of_nonneg_right h1R (mul_pos hx1_pos hy1_pos).le
    have hxy_lt : (x.1 : ℝ) * (y.1 : ℝ) < ((g ^ L : ℕ) : ℝ) := by
      have hnat : x.1 * y.1 < g ^ L :=
        lt_of_lt_of_le (by rw [sq]; exact Nat.mul_lt_mul'' hx_mem.2.1 hy_mem.2.1) hgL_gt.le
      exact_mod_cast hnat
    have hprod_ge : 1 < |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| * ((g ^ L : ℕ) : ℝ) := by
      have h1 : 1 < ((g ^ L : ℕ) : ℝ) / ((x.1 : ℝ) * (y.1 : ℝ)) :=
        (one_lt_div (mul_pos hx1_pos hy1_pos)).mpr hxy_lt
      have h2 : ((g ^ L : ℕ) : ℝ) / ((x.1 : ℝ) * (y.1 : ℝ)) ≤
          |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| * ((g ^ L : ℕ) : ℝ) := by
        rw [show ((g ^ L : ℕ) : ℝ) / ((x.1 : ℝ) * (y.1 : ℝ)) =
          1 / ((x.1 : ℝ) * (y.1 : ℝ)) * ((g ^ L : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hgap hgL_pos.le
      linarith
    have hx_lo : (binOf x : ℝ) ≤ ((x.2 : ℝ) / (x.1 : ℝ)) * ((g ^ L : ℕ) : ℝ) :=
      Nat.floor_le (by positivity)
    have hx_hi : ((x.2 : ℝ) / (x.1 : ℝ)) * ((g ^ L : ℕ) : ℝ) < (binOf x : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hy_lo : (binOf y : ℝ) ≤ ((y.2 : ℝ) / (y.1 : ℝ)) * ((g ^ L : ℕ) : ℝ) :=
      Nat.floor_le (by positivity)
    have hy_hi : ((y.2 : ℝ) / (y.1 : ℝ)) * ((g ^ L : ℕ) : ℝ) < (binOf y : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hbin_eq] at hx_lo hx_hi
    have hdiff_lt : |((x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)) * ((g ^ L : ℕ) : ℝ)| < 1 := by
      rw [sub_mul, abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hgL_pos] at hdiff_lt
    linarith
  have hL_bound : (∑ x ∈ I, ‖F_set (digitBox g (digitSet g b) L) ((x.2 : ℝ) / (x.1 : ℝ))‖) ≤
      ((g : ℝ) * (8 + Real.log (g : ℝ))) ^ L := by
    have h1 : (∑ x ∈ I, ‖F_set (digitBox g (digitSet g b) L) ((x.2 : ℝ) / (x.1 : ℝ))‖) ≤
        ∑ x ∈ I, binProd g L (binOf x) := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      have hbx : binOf x < g ^ L := hbin_lt x hx
      have hlo : (binOf x : ℝ) / ((g ^ L : ℕ) : ℝ) ≤ (x.2 : ℝ) / (x.1 : ℝ) := by
        rw [div_le_iff₀ hgL_pos]
        exact Nat.floor_le (by positivity)
      have hhi : (x.2 : ℝ) / (x.1 : ℝ) ≤ ((binOf x + 1 : ℕ) : ℝ) / ((g ^ L : ℕ) : ℝ) := by
        rw [le_div_iff₀ hgL_pos]
        have hlt := Nat.lt_floor_add_one (((x.2 : ℝ) / (x.1 : ℝ)) * ((g ^ L : ℕ) : ℝ))
        rw [Nat.cast_add, Nat.cast_one]
        exact hlt.le
      rw [F_set_digitBox _ hg0 (digitSet_subset_range g b)]
      exact norm_prod_digitPoly_le_binProd hg (fun _ => digitSet g b)
        (fun _ _ => digitSet_subset_range g b)
        (fun _ _ => card_range_sdiff_digitSet hb) hbx hlo hhi
    have h2 : (∑ x ∈ I, binProd g L (binOf x)) = ∑ s ∈ I.image binOf, binProd g L s :=
      (Finset.sum_image (fun x hx y hy h => hbin_inj hx hy h)).symm
    have h3 : (∑ s ∈ I.image binOf, binProd g L s) ≤ ∑ s ∈ Finset.range (g ^ L), binProd g L s := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => binProd_nonneg g L _)
      intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_range.mpr (hbin_lt x hx)
    calc (∑ x ∈ I, ‖F_set (digitBox g (digitSet g b) L) ((x.2 : ℝ) / (x.1 : ℝ))‖)
        ≤ ∑ s ∈ Finset.range (g ^ L), binProd g L s := h1.trans (h2.le.trans h3)
      _ = (∑ m ∈ Finset.range g, binBound g m) ^ L := sum_binProd_eq g L hg0
      _ ≤ ((g : ℝ) * (8 + Real.log (g : ℝ))) ^ L :=
          pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => binBound_nonneg g _)) (sum_binBound_le hg) L
  have hbase : (g : ℝ) * (8 + Real.log (g : ℝ)) ≤ (g - 1 : ℝ) * (10 + 2 * Real.log (g : ℝ)) := by
    have hg10 : (10 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hlog_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by linarith)
    nlinarith
  have hstep : (∑ q ∈ Finset.Ico (max 2 (R / 2)) R, ∑ a ∈ redRes q,
        ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) ≤
      (∑ x ∈ I, ‖F_set (digitBox g (digitSet g b) L) ((x.2 : ℝ) / (x.1 : ℝ))‖) *
        ((g - 1 : ℝ) ^ (r - L)) := by
    rw [← hsum_I, Finset.sum_mul]
    refine Finset.sum_le_sum (fun q _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun a _ => hfac ((a : ℝ) / (q : ℝ)))
  have hg1_nn : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (10 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  calc (∑ q ∈ Finset.Ico (max 2 (R / 2)) R, ∑ a ∈ redRes q,
          ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)
      ≤ ((g : ℝ) * (8 + Real.log (g : ℝ))) ^ L * ((g - 1 : ℝ) ^ (r - L)) :=
        hstep.trans (mul_le_mul_of_nonneg_right hL_bound (pow_nonneg hg1_nn _))
    _ ≤ ((g - 1 : ℝ) * (10 + 2 * Real.log (g : ℝ))) ^ L * ((g - 1 : ℝ) ^ (r - L)) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg1_nn _)
        refine pow_le_pow_left₀ ?_ hbase L
        have hlog_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
        positivity
    _ = ((g - 1 : ℝ) ^ r) * (10 + 2 * Real.log (g : ℝ)) ^ L := by
        rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hLr]

lemma norm_F_set_digitBox_dvd_g3_le {g b r q a : ℕ} (hg : 2 ≤ g) (hb : b < g)
    (hr : 3 ≤ r) (hq : 2 ≤ q) (hdvd : q ∣ g ^ 3) (hcop : Nat.Coprime a q) :
    ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ ≤ (g - 1 : ℝ) ^ (r - 1) := by
  have hg0 : 0 < g := by omega
  have hq0 : 0 < q := by omega
  -- Find m ∈ {0, 1, 2} such that ¬ (q ∣ g ^ m) and q ∣ g ^ (m + 1)
  have hex : ∃ m < 3, ¬ (q ∣ g ^ m) ∧ q ∣ g ^ (m + 1) := by
    by_cases h1 : q ∣ g ^ 1
    · exact ⟨0, by omega, by simpa using (show ¬ (q ∣ 1) by
        intro h; have := Nat.le_of_dvd zero_lt_one h; omega), h1⟩
    · by_cases h2 : q ∣ g ^ 2
      · exact ⟨1, by omega, h1, h2⟩
      · exact ⟨2, by omega, h2, hdvd⟩
  obtain ⟨m, hm3, hndvd, hdvd1⟩ := hex
  have hmr : m < r := by omega
  rw [norm_F_set_neg, F_set_digitBox _ hg0 (digitSet_subset_range g b), norm_prod]
  -- At index j = m, digitPoly (digitSet g b) (g^m * a / q) has norm 1
  have hfm : ‖digitPoly (digitSet g b) (((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ = 1 := by
    have hsplit : (∑ d ∈ Finset.range g,
        ePhase ((((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * (d : ℝ))) =
        digitPoly (digitSet g b) (((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) +
          ePhase ((((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * (b : ℝ)) := by
      unfold digitPoly digitSet
      exact (Finset.sum_erase_add (Finset.range g) _ (Finset.mem_range.mpr hb)).symm
    have hsum0 : (∑ d ∈ Finset.range g,
        ePhase ((((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * (d : ℝ))) = 0 := by
      let θ : ℝ := ((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))
      let ζ : ℂ := ePhase θ
      have hζ_pow : ζ ^ g = 1 := by
        have h1 : ∀ t : ℕ, ζ ^ t = ePhase (θ * (t : ℝ)) := by
          intro t; induction t with
          | zero => simp [ePhase_zero]
          | succ t ih => rw [pow_succ, ih, ← ePhase_add]; congr 1; push_cast; ring
        rw [h1 g]
        obtain ⟨c, hc⟩ := hdvd1
        have harg : θ * (g : ℝ) = ((a * c : ℕ) : ℝ) := by
          dsimp only [θ]
          have hpow : (g ^ m : ℕ) * g = q * c := by rw [← pow_succ, hc]
          have hpowR : ((g ^ m : ℕ) : ℝ) * (g : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hpow
          have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
          rw [Nat.cast_mul]
          field_simp [hqR]
          nlinarith
        rw [harg, ePhase_nat]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        have hdist : 4 * distInt θ ≤ ‖ζ - 1‖ := norm_ePhase_sub_one_ge θ
        rw [h1, sub_self, norm_zero] at hdist
        have hdist0 : distInt θ = 0 := le_antisymm (by linarith) (distInt_nonneg _)
        unfold distInt at hdist0
        have hsub0 : θ - (round θ : ℝ) = 0 := abs_eq_zero.mp hdist0
        set k' : ℤ := round θ
        have hqR : (q : ℝ) > 0 := by exact_mod_cast hq0
        have hmul : ((g ^ m * a : ℕ) : ℝ) = (k' : ℝ) * (q : ℝ) := by
          have hθeq : θ = (k' : ℝ) := sub_eq_zero.mp hsub0
          dsimp only [θ] at hθeq
          have hdiv : ((g ^ m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ) = (k' : ℝ) := by
            rw [mul_div_assoc]; exact hθeq
          have hmul' := (div_eq_iff hqR.ne').mp hdiv
          rw [Nat.cast_mul]; exact hmul'
        have hk'_nn : 0 ≤ k' := by
          have : (0 : ℝ) ≤ (k' : ℝ) * (q : ℝ) := by rw [← hmul]; positivity
          exact_mod_cast nonneg_of_mul_nonneg_left this hqR
        have hnat : g ^ m * a = q * k'.toNat := by
          have hk_eq : ((k'.toNat : ℕ) : ℝ) = (k' : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hk'_nn]
          have h1 : ((g ^ m * a : ℕ) : ℝ) = ((q * k'.toNat : ℕ) : ℝ) := by
            rw [hmul, Nat.cast_mul, hk_eq, mul_comm]
          exact_mod_cast h1
        have hqdvd : q ∣ g ^ m * a := ⟨k'.toNat, hnat⟩
        exact hndvd (hcop.symm.dvd_of_dvd_mul_right hqdvd)
      have hsum_eq : (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) = ∑ d ∈ Finset.range g, ζ ^ d := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        have h1 : ∀ t : ℕ, ζ ^ t = ePhase (θ * (t : ℝ)) := by
          intro t; induction t with
          | zero => simp [ePhase_zero]
          | succ t ih => rw [pow_succ, ih, ← ePhase_add]; congr 1; push_cast; ring
        exact (h1 d).symm
      rw [hsum_eq]
      have hmul : (ζ - 1) * ∑ d ∈ Finset.range g, ζ ^ d = ζ ^ g - 1 := by
        simpa [mul_comm] using geom_sum_mul ζ g
      rw [hζ_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne)
    have heq : digitPoly (digitSet g b) (((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) =
        -ePhase ((((g ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) * (b : ℝ)) := by
      linear_combination -hsplit + hsum0
    rw [heq, norm_neg, norm_ePhase]
  rw [← Finset.mul_prod_erase (Finset.range r) _ (Finset.mem_range.mpr hmr), hfm, one_mul]
  calc ∏ j ∈ (Finset.range r).erase m,
          ‖digitPoly (digitSet g b) (((g ^ j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖
      ≤ ∏ _j ∈ (Finset.range r).erase m, (g - 1 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
        have h := norm_digitPoly_le_card (digitSet g b) (((g ^ j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))
        rw [card_digitSet hb] at h
        have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rwa [hcast] at h
    _ = (g - 1 : ℝ) ^ (r - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hmr),
          Finset.card_range]

lemma norm_F_set_digitBox_not_dvd_g3_le {g b r q a : ℕ} (hg : 16 ≤ g) (hb : b < g)
    (hq : 2 ≤ q) (hqle : (q : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 4)) (hcop : Nat.Coprime a q)
    (hp_ex : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ p ∣ g) :
    ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ ≤
      (g : ℝ) ^ ((r : ℝ) / 4) := by
  have hg0 : 0 < g := by omega
  have hq0 : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg0
  obtain ⟨p, hp, hpq, hpng⟩ := hp_ex
  rw [norm_F_set_neg, F_set_digitBox _ hg0 (digitSet_subset_range g b), norm_prod]
  have hfac : ∀ j ∈ Finset.range r,
      ‖digitPoly (digitSet g b) (((g ^ j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
        (g : ℝ) ^ ((1 : ℝ) / 4) := by
    intro j _
    let θ : ℝ := ((g ^ j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))
    have hndvd : ¬ (q ∣ g ^ j * a) := by
      intro hdvd
      have hp_dvd : p ∣ g ^ j * a := hpq.trans hdvd
      rcases hp.dvd_mul.mp hp_dvd with hpg | hpa
      · exact hpng (hp.dvd_of_dvd_pow hpg)
      · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpq)
    have hdist_ge : 1 / (q : ℝ) ≤ distInt θ := by
      unfold distInt
      set k' : ℤ := round θ
      have hne : ((g ^ j * a : ℕ) : ℤ) - k' * (q : ℤ) ≠ 0 := by
        intro h0
        have heq : ((g ^ j * a : ℕ) : ℤ) = k' * (q : ℤ) := sub_eq_zero.mp h0
        have hk'_nn : 0 ≤ k' := by
          have : (0 : ℤ) ≤ k' * (q : ℤ) := by rw [← heq]; positivity
          exact nonneg_of_mul_nonneg_left this (by exact_mod_cast hq0)
        have hnat : g ^ j * a = q * k'.toNat := by
          have : ((g ^ j * a : ℕ) : ℤ) = ((q * k'.toNat : ℕ) : ℤ) := by
            rw [heq]; push_cast; rw [Int.toNat_of_nonneg hk'_nn]; ring
          exact_mod_cast this
        exact hndvd ⟨k'.toNat, hnat⟩
      have h1 : (1 : ℤ) ≤ |((g ^ j * a : ℕ) : ℤ) - k' * (q : ℤ)| := Int.one_le_abs hne
      have h1R : (1 : ℝ) ≤ |((g ^ j * a : ℕ) : ℝ) - (k' : ℝ) * (q : ℝ)| := by
        have := (show (1 : ℝ) ≤ ((|((g ^ j * a : ℕ) : ℤ) - k' * (q : ℤ)| : ℤ) : ℝ) by
          exact_mod_cast h1)
        simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using this
      have hrew : θ - (k' : ℝ) = (((g ^ j * a : ℕ) : ℝ) - (k' : ℝ) * (q : ℝ)) / (q : ℝ) := by
        dsimp only [θ]; push_cast; field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right h1R hq_pos.le
    have hdist_pos : 0 < distInt θ := lt_of_lt_of_le (by positivity) hdist_ge
    have hpoly := norm_digitPoly_le_inv_distInt (digitSet_subset_range g b)
      (card_range_sdiff_digitSet hb) θ hdist_pos
    have hinv : 1 / (2 * distInt θ) ≤ (q : ℝ) / 2 := by
      have hle : 2 * (1 / (q : ℝ)) ≤ 2 * distInt θ := by linarith
      have hdiv := one_div_le_one_div_of_le (by positivity) hle
      calc 1 / (2 * distInt θ) ≤ 1 / (2 * (1 / (q : ℝ))) := hdiv
        _ = (q : ℝ) / 2 := by field_simp [hq_pos.ne']
    have hq_g : (g : ℝ) ^ ((1 : ℝ) / 4) ≥ 2 := by
      have h16 : (16 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have h2 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h2]
      exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have hpoly1 : ‖digitPoly (digitSet g b) θ‖ ≤ 1 / (2 * distInt θ) + 1 := by
      have hsplit : (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) =
          digitPoly (digitSet g b) θ + ePhase (θ * (b : ℝ)) := by
        unfold digitPoly digitSet
        exact (Finset.sum_erase_add (Finset.range g) _ (Finset.mem_range.mpr hb)).symm
      have hsub : digitPoly (digitSet g b) θ =
          (∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) - ePhase (θ * (b : ℝ)) := by
        linear_combination -hsplit
      rw [hsub]
      calc ‖(∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))) - ePhase (θ * (b : ℝ))‖
          ≤ ‖∑ d ∈ Finset.range g, ePhase (θ * (d : ℝ))‖ + ‖ePhase (θ * (b : ℝ))‖ :=
            norm_sub_le _ _
        _ ≤ 1 / (2 * distInt θ) + 1 := by
            rw [norm_ePhase]
            linarith [norm_sum_range_ePhase_le g θ hdist_pos]
    linarith
  calc ∏ j ∈ Finset.range r,
          ‖digitPoly (digitSet g b) (((g ^ j : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)))‖
      ≤ ∏ _j ∈ Finset.range r, (g : ℝ) ^ ((1 : ℝ) / 4) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
    _ = ((g : ℝ) ^ ((1 : ℝ) / 4)) ^ r := by simp
    _ = (g : ℝ) ^ ((r : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
        congr 1; ring

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
