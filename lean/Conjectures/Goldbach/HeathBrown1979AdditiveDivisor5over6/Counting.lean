import Mathlib
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

open Finset

noncomputable section

namespace HBAdditiveDivisor

def pairs (R : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 R ×ˢ Icc 1 R).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)

def countFloors (M g q u : ℕ) (d : ℤ) : ℤ :=
  let r := ((d : ZMod q) * (u : ZMod q)⁻¹).val
  ⌊((M : ℝ) / ((g : ℝ) * (u : ℝ)) - (r : ℝ)) / (q : ℝ)⌋ -
    ⌊((g : ℝ) * (u : ℝ) - (r : ℝ)) / (q : ℝ)⌋

def alignedCount (M g : ℕ) (d : ℤ) : ℝ :=
  ∑ p ∈ pairs (M.sqrt / g), (countFloors M g p.1 p.2 d : ℝ)

private def small (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun a => a ^ 2 < n

private def middle (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun a => a ^ 2 = n

private def large (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun a => n < a ^ 2

private lemma middle_card_le_one (n : ℕ) : (middle n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  by_contra h
  rcases lt_or_gt_of_ne h with hab | hba
  · exact (ne_of_lt (Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0))) (ha'.trans hb'.symm)
  · exact (ne_of_gt (Nat.pow_lt_pow_left hba (by decide : 2 ≠ 0))) (ha'.trans hb'.symm)

private lemma large_card_eq_small (n : ℕ) (hn : 0 < n) :
    (large n).card = (small n).card := by
  have hp (d : ℕ) (hd : d ∈ n.divisors) :
      n / d ∈ n.divisors ∧ n / d * d = n ∧ 0 < n / d ∧ 0 < d := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_mem_divisors hd
    have heq := Nat.div_mul_cancel hdvd
    have hp : 0 < n / d := by
      by_contra! h
      have hzero : n / d = 0 := Nat.eq_zero_of_le_zero h
      exact hn.ne' (by simpa [hzero] using heq.symm)
    refine ⟨Nat.mem_divisors.mpr ⟨⟨d, heq.symm⟩, hn.ne'⟩, heq, hp, hdpos⟩
  apply card_bij' (fun d _ => n / d) (fun d _ => n / d)
  · intro d hd
    obtain ⟨hd, h⟩ := mem_filter.mp hd
    obtain ⟨hq, heq, hqpos, hdpos⟩ := hp d hd
    have hlt : n / d < d := by
      by_contra! hle
      have hbound := Nat.mul_le_mul_right d hle
      rw [heq] at hbound
      exact (not_le.mpr h) (by simpa [pow_two] using hbound)
    exact mem_filter.mpr ⟨hq, by
      have := Nat.mul_lt_mul_of_pos_left hlt hqpos
      rw [heq] at this
      simpa [pow_two] using this⟩
  · intro d hd
    obtain ⟨hd, h⟩ := mem_filter.mp hd
    obtain ⟨hq, heq, hqpos, hdpos⟩ := hp d hd
    have hlt : d < n / d := by
      by_contra! hle
      have hbound := Nat.mul_le_mul_right d hle
      rw [heq] at hbound
      exact (not_le.mpr h) (by simpa [pow_two] using hbound)
    exact mem_filter.mpr ⟨hq, by
      have := Nat.mul_lt_mul_of_pos_left hlt hqpos
      rw [heq] at this
      simpa [pow_two] using this⟩
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn.ne'
  · intro d hd
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn.ne'

private lemma card_divisors_split (n : ℕ) (hn : 0 < n) :
    n.divisors.card = 2 * (small n).card + (middle n).card := by
  have h₁ := card_filter_add_card_filter_not (s := n.divisors) (fun a => a ^ 2 < n)
  have h₂ := card_filter_add_card_filter_not
    (s := n.divisors.filter fun a => ¬a ^ 2 < n) (fun a => a ^ 2 = n)
  have hm : (n.divisors.filter (fun a => ¬a ^ 2 < n)).filter (fun a => a ^ 2 = n) =
      middle n := by
    ext a
    simp only [mem_filter, middle]
    have h : a ^ 2 = n → ¬a ^ 2 < n := by omega
    tauto
  have hl : (n.divisors.filter (fun a => ¬a ^ 2 < n)).filter (fun a => ¬a ^ 2 = n) =
      large n := by
    ext a
    simp only [mem_filter, large]
    have h : (¬a ^ 2 < n ∧ ¬a ^ 2 = n) ↔ n < a ^ 2 := by omega
    tauto
  rw [hm, hl, large_card_eq_small n hn] at h₂
  change (small n).card + _ = _ at h₁
  omega

private def shiftedCorrelation (f M : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) * ((n + f).divisors.card : ℝ)

private def strictCorrelation (f M : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 M, ((small n).card : ℝ) * ((small (n + f)).card : ℝ)

private lemma small_card_le (n : ℕ) : (small n).card ≤ n.divisors.card :=
  card_le_card (filter_subset _ _)

private lemma middle_card_le (n : ℕ) : (middle n).card ≤ n.divisors.card :=
  card_le_card (filter_subset _ _)

private lemma middle_card_eq_zero (n : ℕ) (hn : n.sqrt ^ 2 ≠ n) :
    (middle n).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  have he := (mem_filter.mp hd).2
  exact hn (by have hs := Nat.sqrt_eq' (n := d); rw [← he, hs])


private lemma abs_sum_sub_le_support {ι : Type*} [DecidableEq ι]
    (I E : Finset ι) (v w : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ I, |v i - w i| ≤ B)
    (hsupport : ∀ i ∈ I, i ∉ E → v i = w i) :
    |(∑ i ∈ I, v i) - ∑ i ∈ I, w i| ≤ (E.card : ℝ) * B := by
  classical
  rw [← sum_sub_distrib]
  have heq : ∑ i ∈ I ∩ E, (v i - w i) = ∑ i ∈ I, (v i - w i) := by
    refine sum_subset (inter_subset_left) fun i hi hi' => ?_
    have hnot : i ∉ E := fun he => hi' (mem_inter.mpr ⟨hi, he⟩)
    rw [hsupport i hi hnot, sub_self]
  rw [← heq]
  calc
    _ ≤ ∑ i ∈ I ∩ E, |v i - w i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ I ∩ E, B := sum_le_sum fun i hi => hbound i (mem_inter.mp hi).1
    _ = ((I ∩ E).card : ℝ) * B := by simp
    _ ≤ (E.card : ℝ) * B := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card (inter_subset_right : I ∩ E ⊆ E)) hB

private lemma divisor_product_bound {B : ℝ} (hB : 1 ≤ B)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ (1 / 8 : ℝ))
    {n m M : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnM : n ≤ 2*M) (hmM : m ≤ 2*M) :
    (n.divisors.card : ℝ) * (m.divisors.card : ℝ) ≤
      (2*B)^2 * (M : ℝ) ^ (1/4 : ℝ) := by
  have hpow (k : ℕ) (hk : k ≤ 2*M) :
      (k : ℝ) ^ (1/8 : ℝ) ≤ 2 * (M : ℝ) ^ (1/8 : ℝ) := by
    calc
      _ ≤ (2 * (M : ℝ)) ^ (1/8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) (by norm_num)
      _ = (2 : ℝ) ^ (1/8 : ℝ) * (M : ℝ) ^ (1/8 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1/8 : ℝ) ≤ 1)
  have hb (k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ 2*M) :
      (k.divisors.card : ℝ) ≤ 2*B * (M : ℝ) ^ (1/8 : ℝ) := by
    calc
      _ ≤ B * (k : ℝ) ^ (1/8 : ℝ) := hτ k hk
      _ ≤ B * (2 * (M : ℝ) ^ (1/8 : ℝ)) := mul_le_mul_of_nonneg_left (hpow k hkM) (by linarith)
      _ = _ := by ring
  calc
    _ ≤ (2*B * (M : ℝ) ^ (1/8 : ℝ)) * (2*B * (M : ℝ) ^ (1/8 : ℝ)) :=
      mul_le_mul (hb n hn hnM) (hb m hm hmM) (by positivity) (by positivity)
    _ = (2*B)^2 * ((M : ℝ) ^ (1/8 : ℝ) * (M : ℝ) ^ (1/8 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add' (by positivity : 0 ≤ (M : ℝ)) (by norm_num)]; norm_num

private lemma sqrt_nat_le_twice_rpow {N M : ℕ} (hNM : N ≤ 2*M) :
    (N.sqrt : ℝ) ≤ 2 * (M : ℝ) ^ (1/2 : ℝ) := by
  calc
    _ ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
    _ ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hNM)
    _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)

private lemma square_reduction (f : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, f + 1 ≤ M →
      |shiftedCorrelation f M - 4 * strictCorrelation f M| ≤
        C * (M : ℝ) ^ (3/4 : ℝ) := by
  obtain ⟨B, hB, hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (1/8) (by norm_num)
  refine ⟨4 * (2*B)^2, by positivity, ?_⟩
  intro M hM
  let E₁ := (Icc 1 (M+f).sqrt).image fun a => a^2
  let E₂ := (Icc 1 (M+f).sqrt).image fun a => a^2 - f
  have hmem (n : ℕ) (hn : n ∈ Icc 1 M) :
      (n.sqrt ^ 2 = n → n ∈ E₁) ∧ ((n+f).sqrt ^ 2 = n+f → n ∈ E₂) := by
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    have hmpos : 0 < n + f := by omega
    constructor
    · intro he
      refine mem_image.mpr ⟨n.sqrt, mem_Icc.mpr ⟨?_, Nat.sqrt_le_sqrt (by omega)⟩, he⟩
      have hp := Nat.sqrt_eq_zero.not.mpr (by omega : n ≠ 0)
      omega
    · intro he
      refine mem_image.mpr ⟨(n+f).sqrt, mem_Icc.mpr ⟨?_, Nat.sqrt_le_sqrt (by omega)⟩, ?_⟩
      · have hp := Nat.sqrt_eq_zero.not.mpr (by omega : n+f ≠ 0)
        omega
      · rw [he, Nat.add_sub_cancel]
  unfold shiftedCorrelation strictCorrelation
  rw [mul_sum]
  refine (abs_sum_sub_le_support (Icc 1 M) (E₁ ∪ E₂) _ _
    (B := (2*B)^2 * (M : ℝ) ^ (1/4 : ℝ)) (by positivity) ?_ ?_).trans ?_
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    have hs : (2 : ℝ) * (small n).card ≤ n.divisors.card := by
      exact_mod_cast (show 2 * (small n).card ≤ n.divisors.card by
        rw [card_divisors_split n (by omega)]; omega)
    have ht : (2 : ℝ) * (small (n + f)).card ≤ (n+f).divisors.card := by
      exact_mod_cast (show 2 * (small (n + f)).card ≤ (n+f).divisors.card by
        rw [card_divisors_split (n+f) (by omega)]; omega)
    have hcmp := mul_le_mul hs ht (by positivity) (by positivity)
    have hnonneg : 0 ≤ (n.divisors.card : ℝ) * (n+f).divisors.card -
        4 * ((small n).card * ((small (n+f)).card : ℝ)) := by nlinarith only [hcmp]
    rw [abs_of_nonneg hnonneg]
    exact (sub_le_self _ (by positivity)).trans
      (divisor_product_bound hB hτ hn₁ (by omega) (by omega) (by omega))
  · intro n hn hE
    have hn₁ := (mem_Icc.mp hn).1
    have hp : n.sqrt ^ 2 ≠ n := fun h => hE (mem_union_left _ ((hmem n hn).1 h))
    have hq : (n+f).sqrt ^ 2 ≠ n+f := fun h => hE (mem_union_right _ ((hmem n hn).2 h))
    rw [card_divisors_split n (by omega), card_divisors_split (n+f) (by omega),
      middle_card_eq_zero n hp, middle_card_eq_zero (n+f) hq]
    push_cast
    ring
  · have hE : (E₁ ∪ E₂).card ≤ 2 * (M+f).sqrt := by
      have h₁ : E₁.card ≤ (M+f).sqrt := by
        simpa [E₁] using (card_image_le (s := Icc 1 (M+f).sqrt) (f := fun a => a^2))
      have h₂ : E₂.card ≤ (M+f).sqrt := by
        simpa [E₂] using (card_image_le (s := Icc 1 (M+f).sqrt) (f := fun a => a^2-f))
      have hu := card_union_le E₁ E₂
      omega
    have hb := sqrt_nat_le_twice_rpow (N := M+f) (M := M) (by omega)
    have hc : ((E₁ ∪ E₂).card : ℝ) ≤ 4 * (M : ℝ) ^ (1/2 : ℝ) := by
      have he : ((E₁ ∪ E₂).card : ℝ) ≤ 2 * ((M+f).sqrt : ℝ) := by exact_mod_cast hE
      linarith
    calc
      _ ≤ 4 * (M : ℝ) ^ (1/2 : ℝ) * ((2*B)^2 * (M : ℝ) ^ (1/4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (4 * (2*B)^2) * ((M : ℝ) ^ (1/2 : ℝ) * (M : ℝ) ^ (1/4 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add' (by positivity : 0 ≤ (M : ℝ)) (by norm_num)]; norm_num


private def strictRow (f n : ℕ) : Finset (ℕ × ℕ) :=
  small n ×ˢ small (n+f)

private def leftRow (f n : ℕ) : Finset (ℕ × ℕ) :=
  (strictRow f n).filter fun p => p.2 < p.1

private def rightRow (f n : ℕ) : Finset (ℕ × ℕ) :=
  (strictRow f n).filter fun p => p.1 < p.2

private def diagRow (f n : ℕ) : Finset (ℕ × ℕ) :=
  (strictRow f n).filter fun p => p.1 = p.2

private def reformRow (t : ℤ) (y : ℕ) : Finset (ℕ × ℕ) :=
  (small y ×ˢ Icc 1 y.sqrt).filter fun p => p.2 < p.1 ∧ (p.2 : ℤ) ∣ (y : ℤ) + t

private lemma strictRow_card (f n : ℕ) :
    (strictRow f n).card = (leftRow f n).card + (rightRow f n).card + (diagRow f n).card := by
  have h₁ := card_filter_add_card_filter_not
    (s := strictRow f n) (fun (p : ℕ × ℕ) => p.2 < p.1)
  have h₂ := card_filter_add_card_filter_not
    (s := (strictRow f n).filter fun p => ¬p.2 < p.1) (fun (p : ℕ × ℕ) => p.1 < p.2)
  have hR : ((strictRow f n).filter fun p => ¬p.2 < p.1).filter (fun p => p.1 < p.2) =
      rightRow f n := by
    ext p
    simp only [mem_filter, rightRow]
    have h : p.1 < p.2 → ¬p.2 < p.1 := by omega
    tauto
  have hD : ((strictRow f n).filter fun p => ¬p.2 < p.1).filter (fun p => ¬p.1 < p.2) =
      diagRow f n := by
    ext p
    simp only [mem_filter, diagRow]
    have h : (¬p.2 < p.1 ∧ ¬p.1 < p.2) ↔ p.1 = p.2 := by omega
    tauto
  change (leftRow f n).card + _ = _ at h₁
  rw [hR, hD] at h₂
  omega

private lemma strictCorrelation_split (f M : ℕ) :
    strictCorrelation f M =
      (∑ n ∈ Icc 1 M, ((leftRow f n).card : ℝ)) +
      (∑ n ∈ Icc 1 M, ((rightRow f n).card : ℝ)) +
      (∑ n ∈ Icc 1 M, ((diagRow f n).card : ℝ)) := by
  unfold strictCorrelation
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  exact_mod_cast (by simpa only [strictRow, card_product] using strictRow_card f n)

private lemma mem_small {a n : ℕ} :
    a ∈ small n ↔ a ∣ n ∧ n ≠ 0 ∧ a ^ 2 < n := by
  rw [small, mem_filter, Nat.mem_divisors, and_assoc]

private lemma mem_reformRow {t : ℤ} {y : ℕ} {p : ℕ × ℕ} :
    p ∈ reformRow t y ↔ p.1 ∈ small y ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧
      (p.2 : ℤ) ∣ (y : ℤ) + t := by
  simp only [reformRow, mem_filter, mem_product, mem_Icc]
  have h (hp : p.1 ∈ small y) (hba : p.2 < p.1) : p.2 ≤ y.sqrt := by
    have hpy := Nat.le_sqrt'.mpr (mem_small.mp hp).2.2.le
    omega
  tauto

private lemma leftRow_eq (f n : ℕ) : leftRow f n = reformRow (f : ℤ) n := by
  ext p
  simp only [leftRow, strictRow, mem_filter, mem_product, mem_reformRow]
  constructor
  · rintro ⟨⟨ha, hb⟩, hba⟩
    have hb' := mem_small.mp hb
    have hb₀ := Nat.pos_of_dvd_of_pos hb'.1 (Nat.pos_of_ne_zero hb'.2.1)
    exact ⟨ha, hb₀, hba, by exact_mod_cast hb'.1⟩
  · rintro ⟨ha, hb, hba, hbd⟩
    have ha' := mem_small.mp ha
    have hna : p.2 ^ 2 < n := (Nat.pow_lt_pow_left hba (by decide : 2 ≠ 0)).trans ha'.2.2
    have hbd' : p.2 ∣ n+f := by exact_mod_cast hbd
    exact ⟨⟨ha, mem_small.mpr ⟨hbd', by omega, by omega⟩⟩, hba⟩

private def rightInner (f y : ℕ) : Finset (ℕ × ℕ) :=
  (reformRow (-(f : ℤ)) y).filter fun p => 0 < y - f ∧ p.2 ^ 2 < y - f

private lemma rightRow_card_eq (f n : ℕ) (hn : 1 ≤ n) :
    (rightRow f n).card = (rightInner f (n+f)).card := by
  refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [rightRow, strictRow, mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    have ha' := mem_small.mp ha
    simp only [rightInner, mem_filter, mem_reformRow, Prod.fst_swap, Prod.snd_swap,
      Nat.add_sub_cancel]
    refine ⟨⟨hb, Nat.pos_of_dvd_of_pos ha'.1 (by omega), hab, ?_⟩, by omega, ha'.2.2⟩
    push_cast
    simp only [add_neg_cancel_right]
    exact_mod_cast ha'.1
  · intro p hp
    simp only [rightInner, mem_filter, mem_reformRow, Nat.add_sub_cancel] at hp
    obtain ⟨⟨ha, hb₀, hba, hbd⟩, hn₀, hn₂⟩ := hp
    simp only [rightRow, strictRow, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap]
    push_cast at hbd
    simp only [add_neg_cancel_right] at hbd
    exact ⟨⟨mem_small.mpr ⟨by exact_mod_cast hbd, hn₀.ne', hn₂⟩, ha⟩, hba⟩
  · simp
  · simp

private lemma reformRow_card_bound {t : ℤ} {y m : ℕ} (hm : 1 ≤ m)
    (ht : (y : ℤ) + t = (m : ℤ)) :
    (reformRow t y).card ≤ y.divisors.card * m.divisors.card := by
  rw [← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨ha, hb₁, hba, hbd⟩ := mem_reformRow.mp hp
  rw [ht] at hbd
  exact mem_product.mpr ⟨(mem_filter.mp ha).1, Nat.mem_divisors.mpr ⟨by exact_mod_cast hbd, by omega⟩⟩

private lemma reformRow_card_basic (t : ℤ) (y : ℕ) :
    (reformRow t y).card ≤ y^2 := by
  have h₁ := card_filter_le (p := fun (p : ℕ × ℕ) => p.2 < p.1 ∧ (p.2 : ℤ) ∣ (y : ℤ) + t)
    (s := small y ×ˢ Icc 1 y.sqrt)
  change (reformRow t y).card ≤ _ at h₁
  rw [card_product, Nat.card_Icc] at h₁
  simp only [Nat.add_sub_cancel] at h₁
  exact h₁.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul ((small_card_le y).trans (Nat.card_divisors_le_self y)) (Nat.sqrt_le_self y))

private lemma rightInner_subset (f y : ℕ) : rightInner f y ⊆ reformRow (-(f : ℤ)) y :=
  filter_subset _ _

private lemma sum_add_offset (f M : ℕ) (G : ℕ → ℝ) :
    (∑ n ∈ Icc 1 M, G (n+f)) = ∑ y ∈ Ioc f (M+f), G y := by
  apply sum_bij' (fun n _ => n+f) (fun y _ => y-f)
  · intro n hn
    obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro y hy
    obtain ⟨hy, hy'⟩ := mem_Ioc.mp hy
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · simp
  · intro y hy
    have hy := (mem_Ioc.mp hy).1
    omega
  · simp


set_option maxHeartbeats 2500000 in
private lemma aligned_right (f : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, f+1 ≤ M →
      |(∑ n ∈ Icc 1 M, ((rightRow f n).card : ℝ)) -
        (∑ y ∈ Icc 1 M, ((reformRow (-(f : ℤ)) y).card : ℝ))|
      ≤ C * (M : ℝ) ^ (3/4 : ℝ) := by
  obtain ⟨B, hB, hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (1/8) (by norm_num)
  have hB₀ : 0 < B := by linarith
  let K : ℝ := (f : ℝ)^2 + (2*B)^2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(2*(f:ℝ) + 2*((f:ℝ)+1)) * K, by positivity, ?_⟩
  intro M hM
  let I := Icc 1 (M+f)
  let E₁ := Icc 1 f ∪ Ioc M (M+f)
  let E₂ := (Icc 1 (M+f).sqrt ×ˢ Icc 0 f).image (fun p => p.1^2 + p.2)
  let v := fun y => if f < y then ((rightInner f y).card : ℝ) else 0
  let w := fun y => if y ≤ M then ((reformRow (-(f : ℤ)) y).card : ℝ) else 0
  have hs₁ : (∑ n ∈ Icc 1 M, ((rightRow f n).card : ℝ)) = ∑ y ∈ I, v y := by
    calc
      _ = ∑ n ∈ Icc 1 M, ((rightInner f (n+f)).card : ℝ) := by
        apply sum_congr rfl
        intro n hn
        exact_mod_cast rightRow_card_eq f n (mem_Icc.mp hn).1
      _ = ∑ y ∈ Ioc f (M+f), ((rightInner f y).card : ℝ) :=
        sum_add_offset f M (fun y => ((rightInner f y).card : ℝ))
      _ = ∑ y ∈ Ioc f (M+f), v y := by
        apply sum_congr rfl
        intro y hy
        simp only [v, ite_eq_left (mem_Ioc.mp hy).1]
      _ = ∑ y ∈ I, v y := by
        refine sum_subset (fun y hy => ?_) (fun y hy hy' => ?_)
        · obtain ⟨hy, hy'⟩ := mem_Ioc.mp hy
          exact mem_Icc.mpr ⟨by omega, hy'⟩
        · have hy' : ¬f < y := fun h => hy' (mem_Ioc.mpr ⟨h, (mem_Icc.mp hy).2⟩)
          simp [v, hy']
  have hs₂ : (∑ y ∈ Icc 1 M, ((reformRow (-(f : ℤ)) y).card : ℝ)) = ∑ y ∈ I, w y := by
    calc
      _ = ∑ y ∈ Icc 1 M, w y := by
        apply sum_congr rfl
        intro y hy
        simp only [w, ite_eq_left (mem_Icc.mp hy).2]
      _ = ∑ y ∈ I, w y := by
        refine sum_subset (fun y hy => ?_) (fun y hy hy' => ?_)
        · obtain ⟨hy, hy'⟩ := mem_Icc.mp hy
          exact mem_Icc.mpr ⟨hy, by omega⟩
        · have hy' : ¬y ≤ M := fun h => hy' (mem_Icc.mpr ⟨(mem_Icc.mp hy).1, h⟩)
          simp [w, hy']
  rw [hs₁, hs₂]
  refine (abs_sum_sub_le_support I (E₁ ∪ E₂) v w
    (B := K * (M : ℝ) ^ (1/4 : ℝ)) (by positivity) ?_ ?_).trans ?_
  · intro y hy
    obtain ⟨hy₀, hy₁⟩ := mem_Icc.mp hy
    have hrow : ((reformRow (-(f : ℤ)) y).card : ℝ) ≤ K * (M : ℝ) ^ (1/4 : ℝ) := by
      by_cases hfy : f < y
      · have hcast : (y : ℤ) + -(f : ℤ) = ((y-f : ℕ) : ℤ) := by
          rw [Int.natCast_sub (by omega)]
          ring
        have h₁ := reformRow_card_bound (by omega : 1 ≤ y-f) hcast
        have h₂ := divisor_product_bound hB hτ hy₀ (by omega : 1 ≤ y-f)
          (by omega : y ≤ 2*M) (by omega : y-f ≤ 2*M)
        refine (by exact_mod_cast h₁ :
          ((reformRow (-(f : ℤ)) y).card : ℝ) ≤
            (y.divisors.card : ℝ) * (y-f).divisors.card).trans (h₂.trans ?_)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [K]
        linarith [sq_nonneg (f : ℝ)]
      · have h₁ : (reformRow (-(f : ℤ)) y).card ≤ f^2 :=
          (reformRow_card_basic _ _).trans (Nat.pow_le_pow_left (by omega) _)
        refine (by exact_mod_cast h₁ : ((reformRow (-(f : ℤ)) y).card : ℝ) ≤ (f : ℝ)^2).trans ?_
        have hM₁ : (1 : ℝ) ≤ (M : ℝ) ^ (1/4 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
        calc
          _ ≤ K := by dsimp [K]; linarith [sq_nonneg (2*B)]
          _ ≤ _ := le_mul_of_one_le_right hK.le hM₁
    have hv : v y ≤ ((reformRow (-(f : ℤ)) y).card : ℝ) := by
      dsimp [v]
      split_ifs
      · exact_mod_cast card_le_card (rightInner_subset f y)
      · positivity
    have hw : w y ≤ ((reformRow (-(f : ℤ)) y).card : ℝ) := by
      dsimp [w]
      split_ifs
      · rfl
      · positivity
    have hv₀ : 0 ≤ v y := by dsimp [v]; split_ifs <;> positivity
    have hw₀ : 0 ≤ w y := by dsimp [w]; split_ifs <;> positivity
    exact abs_le.mpr ⟨by linarith [hw.trans hrow], by linarith [hv.trans hrow]⟩
  · intro y hy hE
    obtain ⟨hy₀, hy₁⟩ := mem_Icc.mp hy
    have hfy : f < y := by
      by_contra! h
      exact hE (mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hy₀,h⟩)))
    have hyM : y ≤ M := by
      by_contra! h
      exact hE (mem_union_left _ (mem_union_right _ (mem_Ioc.mpr ⟨h,hy₁⟩)))
    simp only [v, w, ite_eq_left hfy, ite_eq_left hyM]
    suffices rightInner f y = reformRow (-(f : ℤ)) y by rw [this]
    apply Subset.antisymm (rightInner_subset f y)
    intro p hp
    obtain ⟨ha, hb, hba, hbd⟩ := mem_reformRow.mp hp
    refine mem_filter.mpr ⟨hp, by omega, ?_⟩
    by_contra! hbad
    have ha' := mem_small.mp ha
    have hp₂ : p.2^2 < p.1^2 := Nat.pow_lt_pow_left hba (by decide : 2 ≠ 0)
    have hp₁ : p.1 ≤ (M+f).sqrt := Nat.le_sqrt'.mpr (by omega)
    have hp₀ : 1 ≤ p.1 := by omega
    have ht : y - p.1^2 ≤ f := by omega
    exact hE (mem_union_right _ (mem_image.mpr
      ⟨(p.1, y-p.1^2), mem_product.mpr ⟨mem_Icc.mpr ⟨hp₀, hp₁⟩,
        mem_Icc.mpr ⟨Nat.zero_le _, ht⟩⟩, by dsimp; omega⟩))
  · have hE₁ : E₁.card ≤ 2*f := by
      have h : E₁.card ≤ (Icc 1 f).card + (Ioc M (M+f)).card := card_union_le _ _
      simpa [Nat.card_Icc, Nat.card_Ioc, two_mul] using h
    have hE₂ : E₂.card ≤ (M+f).sqrt * (f+1) := by
      have h : E₂.card ≤ (Icc 1 (M+f).sqrt ×ˢ Icc 0 f).card := card_image_le
      simpa [card_product, Nat.card_Icc] using h
    have hE₁' : (E₁.card : ℝ) ≤ 2*(f:ℝ) := by exact_mod_cast hE₁
    have hE₂' : (E₂.card : ℝ) ≤ ((M+f).sqrt : ℝ) * ((f:ℝ)+1) := by exact_mod_cast hE₂
    have hu : ((E₁ ∪ E₂).card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) :=
      by exact_mod_cast card_union_le E₁ E₂
    have hsqrt := sqrt_nat_le_twice_rpow (N := M+f) (M := M) (by omega)
    have hM₁ : (1 : ℝ) ≤ (M : ℝ) ^ (1/2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
    have hb : ((E₁ ∪ E₂).card : ℝ) ≤ (2*(f:ℝ) + 2*((f:ℝ)+1)) * (M : ℝ) ^ (1/2 : ℝ) := by
      linarith only [hu, hE₁', hE₂',
        mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ (f:ℝ)+1),
        mul_le_mul_of_nonneg_left hM₁ (by positivity : 0 ≤ 2*(f:ℝ))]
    calc
      _ ≤ ((2*(f:ℝ) + 2*((f:ℝ)+1)) * (M : ℝ) ^ (1/2 : ℝ)) *
          (K * (M : ℝ) ^ (1/4 : ℝ)) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ((2*(f:ℝ) + 2*((f:ℝ)+1)) * K) *
          ((M : ℝ) ^ (1/2 : ℝ) * (M : ℝ) ^ (1/4 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add' (by positivity : 0 ≤ (M : ℝ)) (by norm_num)]; norm_num


private def residueRow (M g q u : ℕ) (d : ℤ) : Finset ℕ :=
  (Ioc (g*u) (M/(g*u))).filter fun k =>
    (k : ZMod q) = (d : ZMod q) * (u : ZMod q)⁻¹

private lemma residueRow_eq_floors {M g q u : ℕ} {d : ℤ}
    (hq : 0 < q) (hv : 0 < g*u) (hvM : (g*u)^2 ≤ M) :
    ((residueRow M g q u d).card : ℤ) = countFloors M g q u d := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let V := g*u
  let r := ((d : ZMod q) * (u : ZMod q)⁻¹).val
  let L : ℝ := ((V : ℝ) - r) / q
  let U : ℝ := ((M : ℝ) / V - r) / q
  have hVr : (0 : ℝ) < V := by exact_mod_cast hv
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hUL : L ≤ U := by
    dsimp only [L, U]
    apply div_le_div_of_nonneg_right _ hqr.le
    apply sub_le_sub_right
    apply (le_div_iff₀ hVr).mpr
    exact_mod_cast (show V*V ≤ M by simpa [pow_two] using hvM)
  have hequiv (k : ℕ) :
      k ∈ residueRow M g q u d ↔
        (V : ℝ) < (k : ℝ) ∧ (k : ℝ) ≤ (M : ℝ)/V ∧
          (q : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
    simp only [residueRow, mem_filter, mem_Ioc]
    have hlow : V < k ↔ (V : ℝ) < (k : ℝ) := by exact_mod_cast Iff.rfl
    have hhigh : k ≤ M/V ↔ (k : ℝ) ≤ (M : ℝ)/V := by
      rw [Nat.le_div_iff_mul_le hv, le_div_iff₀ hVr]
      exact_mod_cast Iff.rfl
    have hmod : (k : ZMod q) = (d : ZMod q) * (u : ZMod q)⁻¹ ↔
        (q : ℤ) ∣ (k : ℤ) - (r : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub (r : ℤ) (k : ℤ),
        Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact eq_comm
    tauto
  have htransport (j : ℤ) :
      j ∈ Ioc ⌊L⌋ ⌊U⌋ ↔
        (V : ℝ) < (r : ℝ) + (q : ℝ) * (j : ℝ) ∧
          (r : ℝ) + (q : ℝ) * (j : ℝ) ≤ (M : ℝ)/V := by
    simp only [mem_Ioc, Int.floor_lt, Int.le_floor, L, U, div_lt_iff₀ hqr, le_div_iff₀ hqr]
    constructor
    · intro h
      constructor <;> linarith only [h.1, h.2]
    · intro h
      constructor <;> linarith only [h.1, h.2]
  have hnonneg (j : ℤ) (hj : j ∈ Ioc ⌊L⌋ ⌊U⌋) : 0 ≤ (r : ℤ) + (q : ℤ)*j := by
    have : (0 : ℝ) ≤ (r : ℝ) + (q : ℝ)*(j : ℝ) :=
      (hVr.trans (htransport j |>.mp hj).1).le
    exact_mod_cast this
  have hcount : (residueRow M g q u d).card = (Ioc ⌊L⌋ ⌊U⌋).card := by
    refine card_bij'
      (fun k _ => ((k : ℤ) - (r : ℤ)) / (q : ℤ))
      (fun j _ => ((r : ℤ) + (q : ℤ)*j).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk₁,hk₂,hkd⟩ := hequiv k |>.mp hk
      have he : (q : ℤ) * (((k : ℤ) - (r : ℤ)) / (q : ℤ)) = (k : ℤ) - (r : ℤ) :=
        Int.mul_ediv_cancel' hkd
      have he' : (r : ℝ) + (q : ℝ) * (((((k : ℤ) - (r : ℤ)) / (q : ℤ)) : ℤ) : ℝ) = k := by
        have h : (r : ℤ) + (q : ℤ) * (((k : ℤ) - (r : ℤ)) / (q : ℤ)) = (k : ℤ) := by rw [he]; omega
        exact_mod_cast h
      exact (htransport _).mpr (he' ▸ ⟨hk₁,hk₂⟩)
    · intro j hj
      have h := (htransport j).mp hj
      have hcast := Int.toNat_of_nonneg (hnonneg j hj)
      apply (hequiv _).mpr
      have hr : ((((↑r + ↑q * j).toNat : ℕ) : ℝ)) = (r : ℝ) + (q : ℝ)*(j:ℝ) := by
        exact_mod_cast hcast
      refine ⟨by rw [hr]; exact h.1, by rw [hr]; exact h.2, ?_⟩
      rw [hcast]
      exact ⟨j, by ring⟩
    · intro k hk
      have hkd := (hequiv k |>.mp hk).2.2
      have he : (q : ℤ) * (((k : ℤ) - (r : ℤ)) / (q : ℤ)) = (k : ℤ) - (r : ℤ) :=
        Int.mul_ediv_cancel' hkd
      simp only [he]
      have h : (r : ℤ) + ((k : ℤ) - (r : ℤ)) = (k : ℤ) := by ring
      rw [h, Int.toNat_natCast]
    · intro j hj
      have hcast := Int.toNat_of_nonneg (hnonneg j hj)
      rw [hcast]
      have h : (r : ℤ) + (q : ℤ)*j - (r : ℤ) = (q : ℤ)*j := by ring
      rw [h, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq.ne')]
  rw [hcount, Int.card_Ioc_of_le _ _ (Int.floor_le_floor hUL)]
  simp only [countFloors, r, L, U, V, Nat.cast_mul]

private lemma coprime_residue {q u k : ℕ} (hqu : Nat.Coprime q u) (d : ℤ) :
    (q : ℤ) ∣ (u : ℤ) * (k : ℤ) - d ↔
      (k : ZMod q) = (d : ZMod q) * (u : ZMod q)⁻¹ := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, sub_eq_zero]
  have hunit := ZMod.coe_mul_inv_eq_one u hqu.symm
  constructor
  · intro h
    calc
      (k : ZMod q) = (k : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by rw [hunit, mul_one]
      _ = ((u : ZMod q) * (k : ZMod q)) * (u : ZMod q)⁻¹ := by ring
      _ = _ := by rw [h]
  · intro h
    rw [h]
    calc
      (u : ZMod q) * ((d : ZMod q) * (u : ZMod q)⁻¹) =
          (d : ZMod q) * ((u : ZMod q) * (u : ZMod q)⁻¹) := by ring
      _ = _ := by rw [hunit, mul_one]


private lemma mem_pairs {R q u : ℕ} :
    (q,u) ∈ pairs R ↔ 1 ≤ q ∧ u ≤ R ∧ q < u ∧ Nat.Coprime q u := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hq,hqR⟩,⟨hu,huR⟩⟩,hqu,hc⟩
    exact ⟨hq,huR,hqu,hc⟩
  · rintro ⟨hq,huR,hqu,hc⟩
    exact ⟨⟨⟨hq,by omega⟩,⟨by omega,huR⟩⟩,hqu,hc⟩

set_option maxHeartbeats 2500000 in
private lemma reform_sum_eq (M f : ℕ) (hf : f ≠ 0) (t : ℤ) (ht : t.natAbs = f)
    (d : ℕ → ℤ) (hd : ∀ g ∈ f.divisors, t = -(g : ℤ) * d g) :
    (∑ y ∈ Icc 1 M, ((reformRow t y).card : ℝ)) =
      ∑ g ∈ f.divisors, alignedCount M g (d g) := by
  let S := (Icc 1 M).sigma (reformRow t)
  let T := f.divisors.sigma (fun g => (pairs (M.sqrt/g)).sigma
    (fun p => residueRow M g p.1 p.2 (d g)))
  let toT (s : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ :=
    let g := s.2.2.gcd s.2.1
    ⟨g, ⟨(s.2.2/g, s.2.1/g), s.1/s.2.1⟩⟩
  let toS (t' : Σ _ : ℕ, Σ _ : ℕ × ℕ, ℕ) : Σ _ : ℕ, ℕ × ℕ :=
    ⟨(t'.1 * t'.2.1.2) * t'.2.2, (t'.1 * t'.2.1.2, t'.1 * t'.2.1.1)⟩
  have hcast (a : ℕ) : (a : ℤ) ≠ 0 ↔ a ≠ 0 := Int.natCast_ne_zero
  have hcoord (g u k : ℕ) :
      (((g*u)*k : ℕ) : ℤ) + -(g : ℤ)*d g =
        (g : ℤ)*((u : ℤ)*(k : ℤ) - d g) := by push_cast; ring
  have hcard : S.card = T.card := by
    refine card_bij' (fun s _ => toT s) (fun t' _ => toS t') ?_ ?_ ?_ ?_
    · rintro ⟨y, a, b⟩ hs
      obtain ⟨hy, hr⟩ := mem_sigma.mp hs
      change y ∈ Icc 1 M at hy
      change (a,b) ∈ reformRow t y at hr
      obtain ⟨ha, hb₀, hba, hbd⟩ := mem_reformRow.mp hr
      obtain ⟨hay, hy₀, ha₂⟩ := mem_small.mp ha
      let g := b.gcd a
      let q := b/g
      let u := a/g
      let k := y/a
      have hbpos : 0 < b := hb₀
      have hapos : 0 < a := by omega
      have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left a hbpos
      have hga : g ∣ a := Nat.gcd_dvd_right b a
      have hgb : g ∣ b := Nat.gcd_dvd_left b a
      have haq : g*u = a := Nat.mul_div_cancel' hga
      have hbq : g*q = b := Nat.mul_div_cancel' hgb
      have hyk : a*k = y := Nat.mul_div_cancel' hay
      have hgdy : (g : ℤ) ∣ (y : ℤ) := by exact_mod_cast dvd_trans hga hay
      have hgdt : (g : ℤ) ∣ t := by
        have hgd : (g : ℤ) ∣ (y : ℤ)+t := dvd_trans (by exact_mod_cast hgb) hbd
        simpa only [add_sub_cancel_left] using dvd_sub hgd hgdy
      have hgdf : g ∣ f := by
        rw [← ht, ← Int.natAbs_natCast g]
        exact Int.natAbs_dvd_natAbs.mpr hgdt
      have hg : g ∈ f.divisors := Nat.mem_divisors.mpr ⟨hgdf,hf⟩
      have hq₀ : 1 ≤ q := by
        refine Nat.one_le_iff_ne_zero.mpr fun hzero => hbpos.ne' ?_
        simpa only [hzero, mul_zero] using hbq.symm
      have hqu : q < u := by
        by_contra! h
        have h' := Nat.mul_le_mul_left g h
        rw [haq,hbq] at h'
        omega
      have hcop : Nat.Coprime q u := Nat.gcd_div_gcd_div_gcd_of_pos_left hbpos
      have hu : u ≤ M.sqrt/g := by
        apply (Nat.le_div_iff_mul_le hg₀).mpr
        rw [mul_comm, haq]
        exact Nat.le_sqrt'.mpr (ha₂.le.trans (mem_Icc.mp hy).2)
      have hk₁ : g*u < k := by
        rw [haq]
        have hmul : a*a < a*k := by simpa [pow_two, hyk] using ha₂
        exact (Nat.mul_lt_mul_left hapos).mp hmul
      have hk₂ : k ≤ M/(g*u) := by
        rw [haq]
        exact Nat.div_le_div_right (mem_Icc.mp hy).2
      have hmod' : (q : ℤ) ∣ (u : ℤ)*(k : ℤ) - d g := by
        have hl : (g : ℤ)*(q : ℤ) = (b : ℤ) := by exact_mod_cast hbq
        have hright : (((g*u)*k : ℕ) : ℤ) = (y : ℤ) := by rw [haq, hyk]
        rw [← hl, hd g hg, ← hright, hcoord] at hbd
        exact (mul_dvd_mul_iff_left ((hcast g).2 hg₀.ne')).mp hbd
      exact mem_sigma.mpr ⟨hg, mem_sigma.mpr
        ⟨mem_pairs.mpr ⟨hq₀,hu,hqu,hcop⟩,
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk₁,hk₂⟩, (coprime_residue hcop (d g)).mp hmod'⟩⟩⟩
    · rintro ⟨g,⟨q,u⟩,k⟩ ht'
      obtain ⟨hg, hp⟩ := mem_sigma.mp ht'
      obtain ⟨hp, hk⟩ := mem_sigma.mp hp
      change g ∈ f.divisors at hg
      change (q,u) ∈ pairs (M.sqrt/g) at hp
      change k ∈ residueRow M g q u (d g) at hk
      obtain ⟨hq₀,hu,hqu,hcop⟩ := mem_pairs.mp hp
      obtain ⟨hk,hmod⟩ := mem_filter.mp hk
      obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
      have hg₀ := Nat.pos_of_mem_divisors hg
      let a := g*u
      let b := g*q
      let y := a*k
      have hb : 0 < b := Nat.mul_pos hg₀ hq₀
      have ha : 0 < a := Nat.mul_pos hg₀ (by omega)
      have hba : b < a := Nat.mul_lt_mul_of_pos_left hqu hg₀
      have hy : 0 < y := Nat.mul_pos ha (by omega)
      have hyM : y ≤ M := by
        change a*k ≤ M
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le ha).mp hk₂
      have ha₂ : a^2 < y := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hk₁ ha
      have hmod' : (q : ℤ) ∣ (u : ℤ)*(k : ℤ) - d g := (coprime_residue hcop (d g)).mpr hmod
      have hbd : (b : ℤ) ∣ (y : ℤ) + t := by
        rw [hd g hg]
        change (((g*q : ℕ) : ℤ)) ∣ (((g*u)*k : ℕ) : ℤ) + -(g : ℤ)*d g
        rw [hcoord, Nat.cast_mul]
        exact mul_dvd_mul_left _ hmod'
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hy,hyM⟩, mem_reformRow.mpr
        ⟨mem_small.mpr ⟨dvd_mul_right _ _, hy.ne', ha₂⟩, hb, hba, hbd⟩⟩
    · rintro ⟨y,a,b⟩ hs
      obtain ⟨hy,hr⟩ := mem_sigma.mp hs
      obtain ⟨ha,hb,hba,hdvd⟩ := mem_reformRow.mp hr
      obtain ⟨hay,hy₀,ha₂⟩ := mem_small.mp ha
      simp only [toT, toS, Nat.mul_div_cancel' (Nat.gcd_dvd_right b a),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left b a), Nat.mul_div_cancel' hay]
    · rintro ⟨g,⟨q,u⟩,k⟩ ht'
      obtain ⟨hg,hp⟩ := mem_sigma.mp ht'
      obtain ⟨hp,hk⟩ := mem_sigma.mp hp
      obtain ⟨hq₀,hu,hqu,hcop⟩ := mem_pairs.mp hp
      have hg₀ := Nat.pos_of_mem_divisors hg
      have hgu : 0 < g*u := Nat.mul_pos hg₀ (by omega)
      have hgcd : (g*q).gcd (g*u) = g := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      simp only [toT, toS, hgcd, Nat.mul_div_cancel_left _ hg₀, Nat.mul_div_cancel_left _ hgu]
  calc
    _ = (S.card : ℝ) := by simp [S, card_sigma, Nat.cast_sum]
    _ = (T.card : ℝ) := by rw [hcard]
    _ = _ := by
      simp only [T, card_sigma, Nat.cast_sum, alignedCount]
      apply sum_congr rfl
      intro g hg
      apply sum_congr rfl
      intro p hp
      obtain ⟨q,u⟩ := p
      obtain ⟨hq,hu,hqu,hcop⟩ := mem_pairs.mp hp
      have hg₀ := Nat.pos_of_mem_divisors hg
      have hgu : 0 < g*u := Nat.mul_pos hg₀ (by omega)
      have hguM : (g*u)^2 ≤ M := Nat.le_sqrt'.mp (by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hg₀).mp hu)
      exact_mod_cast residueRow_eq_floors hq hgu hguM


private lemma diagonal_card (f n : ℕ) (hf : f ≠ 0) (hn : 1 ≤ n) :
    (diagRow f n).card = (f.divisors.filter fun g => g ∣ n ∧ g^2 < n).card := by
  refine card_bij' (fun p _ => p.1) (fun g _ => (g,g)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [diagRow, strictRow, mem_filter, mem_product, mem_small] at hp
    obtain ⟨⟨⟨h₁,hn₁,h₂⟩,⟨h₃,hn₃,h₄⟩⟩,hEq⟩ := hp
    rw [← hEq] at h₃
    have hdf : p.1 ∣ f := by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h₃ h₁
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdf,hf⟩, h₁,h₂⟩
  · intro g hg
    obtain ⟨hg,hgn,hg₂⟩ := mem_filter.mp hg
    simp only [diagRow, strictRow, mem_filter, mem_product, mem_small]
    exact ⟨⟨⟨hgn,by omega,hg₂⟩,⟨dvd_add hgn (Nat.dvd_of_mem_divisors hg),by omega,by omega⟩⟩,trivial⟩
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact Prod.ext rfl h
  · simp

private lemma diagonal_multiples {M g : ℕ} (hg : 0 < g) :
    ((Icc 1 M).filter fun n => g ∣ n ∧ g^2 < n).card = M/g - g := by
  rw [← Nat.card_Ioc]
  refine card_bij' (fun n _ => n/g) (fun k _ => g*k) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hgd,hn₂⟩ := mem_filter.mp hn
    have hgn := Nat.mul_div_cancel' hgd
    have hlt : g*g < g*(n/g) := by simpa [hgn, pow_two] using hn₂
    exact mem_Ioc.mpr ⟨(Nat.mul_lt_mul_left hg).mp hlt, Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
    have h : g*k ≤ M := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).mp hk₂
    have hlt : g^2 < g*k := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hk₁ hg
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg (by omega), h⟩, dvd_mul_right _ _, hlt⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2.1
  · intro k hk
    exact Nat.mul_div_cancel_left _ hg

private lemma diagonal_sum (f M : ℕ) (hf : f ≠ 0) :
    (∑ n ∈ Icc 1 M, ((diagRow f n).card : ℝ)) =
      ∑ g ∈ f.divisors, ((M/g - g : ℕ) : ℝ) := by
  calc
    _ = ∑ n ∈ Icc 1 M, ∑ g ∈ f.divisors, if g ∣ n ∧ g^2 < n then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [diagonal_card f n hf (mem_Icc.mp hn).1, ← sum_filter]
      simp
    _ = ∑ g ∈ f.divisors, ∑ n ∈ Icc 1 M, if g ∣ n ∧ g^2 < n then (1 : ℝ) else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro g hg
      rw [← sum_filter]
      simp [diagonal_multiples (Nat.pos_of_mem_divisors hg)]

private lemma diagonal_one_error {M g : ℕ} (hg : 0 < g) :
    |((M/g-g : ℕ) : ℝ) - (M : ℝ) / g| ≤ (g : ℝ) + 1 := by
  have hx : 0 ≤ (M : ℝ) / (g : ℝ) := by positivity
  have he : ⌊(M : ℝ) / (g : ℝ)⌋₊ = M/g := Nat.floor_div_eq_div M g
  have h₁ : ((M/g : ℕ) : ℝ) ≤ (M : ℝ) / g := by
    rw [← he]
    exact Nat.floor_le hx
  have h₂ : (M : ℝ) / g < ((M/g : ℕ) : ℝ) + 1 := by
    rw [← he]
    exact Nat.lt_floor_add_one _
  by_cases h : g ≤ M/g
  · rw [Nat.cast_sub h, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) g])]
    linarith
  · have h' : M/g-g = 0 := by omega
    have hg' : ((M/g : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : M/g ≤ g)
    rw [h', Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hx]
    linarith

private lemma diagonal_error (f M : ℕ) (hf : f ≠ 0) :
    |(∑ n ∈ Icc 1 M, ((diagRow f n).card : ℝ)) -
      (M : ℝ) * (∑ g ∈ f.divisors, (1 : ℝ)/g)| ≤
      ∑ g ∈ f.divisors, ((g : ℝ)+1) := by
  rw [diagonal_sum f M hf, mul_sum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun g hg => ?_)
  simpa only [mul_one_div] using (diagonal_one_error (M := M) (Nat.pos_of_mem_divisors hg))

set_option maxHeartbeats 1500000 in
theorem counting_reduction (f : ℕ) (hf : 1 ≤ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, f+1 ≤ M →
      |(∑ n ∈ Icc 1 M, (n.divisors.card : ℝ) * ((n + f).divisors.card : ℝ)) -
        4 * ((M : ℝ) * (∑ g ∈ f.divisors, (1 : ℝ)/g) +
          ∑ g ∈ f.divisors,
            (alignedCount M g (↑(f/g) : ℤ) + alignedCount M g (-(↑(f/g) : ℤ))))| ≤
      C * (M : ℝ) ^ (3/4 : ℝ) := by
  obtain ⟨Cs, hCs, hs⟩ := square_reduction f
  obtain ⟨Cr, hCr, hr⟩ := aligned_right f
  let D : ℝ := ∑ g ∈ f.divisors, ((g : ℝ)+1)
  have hD : 0 ≤ D := sum_nonneg fun g _ => by positivity
  refine ⟨Cs + 4*(Cr + D), by positivity, ?_⟩
  intro M hM
  change |shiftedCorrelation f M - _| ≤ _
  have hf₀ : f ≠ 0 := by omega
  have hsplit := strictCorrelation_split f M
  have hleft : (∑ n ∈ Icc 1 M, ((leftRow f n).card : ℝ)) =
      ∑ g ∈ f.divisors, alignedCount M g (-(↑(f/g) : ℤ)) := by
    simp only [leftRow_eq]
    refine reform_sum_eq M f hf₀ (f : ℤ) (by simp) _ (fun g hg => ?_)
    have hmul : (g : ℤ) * (↑(f / g) : ℤ) = (f : ℤ) :=
      by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
    rw [neg_mul_neg, hmul]
  have hright : (∑ y ∈ Icc 1 M, ((reformRow (-(f : ℤ)) y).card : ℝ)) =
      ∑ g ∈ f.divisors, alignedCount M g (↑(f/g) : ℤ) := by
    refine reform_sum_eq M f hf₀ (-(f : ℤ)) (by simp) _ (fun g hg => ?_)
    have hmul : (g : ℤ) * (↑(f / g) : ℤ) = (f : ℤ) :=
      by exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
    rw [neg_mul, hmul]
  let P := (M : ℝ) * (∑ g ∈ f.divisors, (1 : ℝ)/g)
  let B := ∑ g ∈ f.divisors, alignedCount M g (↑(f/g) : ℤ)
  let A := ∑ g ∈ f.divisors, alignedCount M g (-(↑(f/g) : ℤ))
  let L := ∑ n ∈ Icc 1 M, ((rightRow f n).card : ℝ)
  let G := ∑ n ∈ Icc 1 M, ((diagRow f n).card : ℝ)
  have heq : strictCorrelation f M = A + L + G := by rw [hsplit, hleft]
  have hr' : |L-B| ≤ Cr * (M : ℝ) ^ (3/4 : ℝ) := by simpa only [L, B, hright] using hr M hM
  have hd : |G-P| ≤ D := diagonal_error f M hf₀
  have hMpow : 1 ≤ (M : ℝ) ^ (3/4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
  have hd' : |G-P| ≤ D * (M : ℝ) ^ (3/4 : ℝ) := hd.trans (le_mul_of_one_le_right hD hMpow)
  have hsplit' : strictCorrelation f M - (P + (B+A)) = (L-B) + (G-P) := by rw [heq]; ring
  rw [sum_add_distrib]
  change |shiftedCorrelation f M - 4 * (P + (B+A))| ≤ _
  have hdecomp : shiftedCorrelation f M - 4*(P+(B+A)) =
      (shiftedCorrelation f M - 4*strictCorrelation f M) +
        4*(strictCorrelation f M - (P+(B+A))) := by ring
  rw [hdecomp]
  calc
    _ ≤ |shiftedCorrelation f M - 4*strictCorrelation f M| +
        |4*(strictCorrelation f M - (P+(B+A)))| := abs_add_le ..
    _ = |shiftedCorrelation f M - 4*strictCorrelation f M| +
        4 * |(L-B) + (G-P)| := by rw [hsplit', abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    _ ≤ Cs * (M : ℝ) ^ (3/4 : ℝ) + 4 * (|L-B| + |G-P|) := by
      exact add_le_add (hs M hM) (mul_le_mul_of_nonneg_left (abs_add_le (L-B) (G-P)) (by norm_num : (0:ℝ) ≤ 4))
    _ ≤ Cs * (M : ℝ) ^ (3/4 : ℝ) + 4 *
        (Cr * (M : ℝ) ^ (3/4 : ℝ) + D * (M : ℝ) ^ (3/4 : ℝ)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hr' hd') (by norm_num : (0:ℝ) ≤ 4))
    _ = _ := by ring

end HBAdditiveDivisor

