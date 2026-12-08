import Mathlib
import Conjectures.Goldbach.ChowlaReflectedExceptionalPairs
import Conjectures.Goldbach.KcOmegaTargetMobiusPair.Moebius4
import Conjectures.Goldbach.KcOmegaTargetMobiusPair.LiouvilleTop

/-
Adapted from Conjectures.Goldbach.BinaryChowlaMoebius, Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
(commit 3f6f61a2, author xilin3), Conjectures.Goldbach.ChowlaReflectedExceptionalPairs (commit b5245cfb,
author l1ssandra), and the odd-target doubling reduction of Conjectures.Goldbach.KcRadicalChowlaMoebius
(commit cad59ee5, author furdust02), all Apache-2.0.
-/


namespace KcPairParity
open Finset
open scoped Classical
noncomputable section

abbrev scale (ε : ℝ) (H : ℕ) : ℝ := (Real.log (H : ℝ)) ^ (ε / 8)

abbrev bandCount (ε : ℝ) (H : ℕ) : ℕ :=
  ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊

abbrev hits (ε : ℝ) (H j n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧ Real.exp ((2 : ℝ) ^ j * scale ε H) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * scale ε H)) ∧ p ∣ n

abbrev indices (ε : ℝ) (H n : ℕ) : Finset ℕ := (range (bandCount ε H)).filter (fun j => hits ε H j n)

abbrev typical (ε : ℝ) (H k n : ℕ) : Prop := 3 * k ≤ (indices ε H n).card

abbrev exceptional (ε : ℝ) (H k : ℕ) : Finset ℕ :=
  (Ioo 0 H).filter (fun n => ¬ typical ε H k n ∧ ¬ typical ε H k (H - n))

lemma log_double {H : ℕ} (hH : 4 ≤ H) :
    Real.log (H : ℝ) ≤ Real.log ((2 * H : ℕ) : ℝ) ∧
    Real.log ((2 * H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ H by exact_mod_cast (show 2 ≤ H by omega))
  push_cast
  rw [Real.log_mul (by norm_num) hpos.ne']
  constructor <;> linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma scale_double {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℕ} (hH : 4 ≤ H) :
    scale ε H ≤ scale ε (2 * H) ∧ scale ε (2 * H) ≤ 2 * scale ε H := by
  obtain ⟨hl, hu⟩ := log_double hH
  have hp : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  have hp' := hp.trans hl
  unfold scale
  constructor
  · exact Real.rpow_le_rpow hp hl (by linarith)
  · calc
      _ ≤ (2 * Real.log (H : ℝ)) ^ (ε / 8) := Real.rpow_le_rpow hp' hu (by linarith)
      _ = (2 : ℝ) ^ (ε / 8) * (Real.log (H : ℝ)) ^ (ε / 8) := Real.mul_rpow (by norm_num) hp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp _)
        calc _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
             _ = 2 := Real.rpow_one _

private lemma bands_double {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℕ} (hH : 4 ≤ H) :
    bandCount ε (2 * H) ≤ bandCount ε H + 1 := by
  obtain ⟨hl, hu⟩ := log_double hH
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : 1 ≤ Real.log (H : ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < H by omega))).2
    have hn : (4 : ℝ) ≤ H := by exact_mod_cast hH
    linarith [Real.exp_one_lt_d9]
  have hp : 0 < Real.log (H : ℝ) := by linarith
  have hll := Real.log_le_log (hp.trans_le hl) hu
  rw [Real.log_mul (by norm_num) hp.ne'] at hll
  let c : ℝ := 1 / 2 - ε / 4
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have h : c * Real.log (Real.log ((2 * H : ℕ) : ℝ)) / Real.log 2 ≤
      c * Real.log (Real.log (H : ℝ)) / Real.log 2 + 1 := by
    apply (div_le_iff₀ h2).2
    rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul]
    have hmul : c * Real.log (Real.log ((2 * H : ℕ) : ℝ)) ≤
        c * (Real.log 2 + Real.log (Real.log (H : ℝ))) :=
      mul_le_mul_of_nonneg_left hll hc0
    have hc2 : c * Real.log 2 ≤ Real.log 2 := by nlinarith
    linarith
  have hbase : 0 ≤ c * Real.log (Real.log (H : ℝ)) / Real.log 2 :=
    div_nonneg (mul_nonneg hc0 (Real.log_nonneg h1)) h2.le
  simpa only [bandCount, Nat.floor_add_one hbase] using Nat.floor_mono h

private lemma hits_double {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H j n : ℕ} (hH : 4 ≤ H)
    (hit : hits ε (2 * H) j (2 * n)) :
    hits ε H j n ∨ hits ε H (j + 1) n := by
  obtain ⟨p, hp, hpH, hbot, htop, hpn⟩ := hit
  have hcop : ¬ p ∣ H := fun hd => hpH (dvd_mul_of_dvd_right hd _)
  have hn : p ∣ n := (hp.dvd_mul.mp hpn).resolve_left (fun hd => hpH (dvd_mul_of_dvd_left hd _))
  obtain ⟨sl, su⟩ := scale_double hε0 hε1 hH
  have hj : 0 ≤ (2 : ℝ) ^ j := by positivity
  by_cases hmid : (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * scale ε H))
  · exact Or.inl ⟨p, hp, hcop, (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left sl hj)).trans_lt hbot, hmid, hn⟩
  · right
    refine ⟨p, hp, hcop, ?_, htop.trans (Real.exp_le_exp.mpr ?_), hn⟩
    · convert lt_of_not_ge hmid using 2
      rw [pow_succ]
      ring
    · rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left su hj]

private lemma index_count_double {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H n : ℕ} (hH : 4 ≤ H) :
    (indices ε (2 * H) (2 * n)).card ≤ 2 * (indices ε H n).card + 2 := by
  let A := indices ε H n
  let b := bandCount ε H
  have cover : indices ε (2 * H) (2 * n) ⊆ (A ∪ A.image (fun i => i - 1)) ∪ {b - 1, b} := by
    intro j hj
    obtain ⟨hj, hit⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj
    have hb := bands_double hε0 hε1 hH
    by_cases hjb : j + 1 < b
    · apply mem_union_left
      rcases hits_double hε0 hε1 hH hit with hold | hnext
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega : j < b), hold⟩)
      · apply mem_union_right
        exact mem_image.mpr ⟨j + 1, mem_filter.mpr ⟨mem_range.mpr hjb, hnext⟩, by omega⟩
    · apply mem_union_right
      simp only [mem_insert, mem_singleton]
      dsimp [b] at *
      omega
  have hc := card_le_card cover
  have hu := card_union_le (A ∪ A.image (fun i => i - 1)) ({b - 1, b} : Finset ℕ)
  have ha := card_union_le A (A.image (fun i => i - 1))
  have hi : (A.image (fun i => i - 1)).card ≤ A.card := card_image_le
  have ht : ({b - 1, b} : Finset ℕ).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le (b - 1) ({b} : Finset ℕ)
  change _ ≤ 2 * A.card + 2
  omega

private lemma typical_descends {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H k n : ℕ} (hH : 4 ≤ H)
    (h : typical ε (2 * H) (2 * k + 2) (2 * n)) : typical ε H k n := by
  unfold typical at *
  have hc := index_count_double hε0 hε1 (n := n) hH
  omega

theorem exceptional_card_double {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {H : ℕ} (hH : 4 ≤ H) (k : ℕ) :
    (exceptional ε H k).card ≤ (exceptional ε (2 * H) (2 * k + 2)).card := by
  have hi : Function.Injective (fun n : ℕ => 2 * n) := by
    intro u v huv
    change 2 * u = 2 * v at huv
    omega
  rw [← card_image_of_injective (exceptional ε H k) hi]
  apply card_le_card
  intro m hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  obtain ⟨hn, h₁, h₂⟩ := mem_filter.mp hn
  obtain ⟨hn0, hnH⟩ := mem_Ioo.mp hn
  apply mem_filter.mpr
  refine ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, fun h => h₁ (typical_descends hε0 hε1 hH h), ?_⟩
  rw [← Nat.mul_sub]
  exact fun h => h₂ (typical_descends hε0 hε1 hH h)

private lemma sum_Ioo_involution {H : ℕ} (f : ℕ → ℝ) (P : ℕ → Prop) :
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P n), f n * f (H - n)) =
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n) := by
  refine Finset.sum_bij (fun n _ => H - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.sub_sub_self (le_of_lt hn.1.2)] using hn.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    refine ⟨H - m, ?_, Nat.sub_sub_self (le_of_lt hm.1.2)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
    rw [Nat.sub_sub_self (le_of_lt hn.1.2), mul_comm]

lemma three_way_reflected_bound {H : ℕ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (P : ℕ → Prop) {B₁ B₂ B₃ : ℝ}
    (h1 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n)| ≤ B₁)
    (h2 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| ≤ B₂)
    (h3 : (((Finset.Ioo 0 H).filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) ≤ B₃) :
    |∑ n ∈ Finset.Ioo 0 H, f n * f (H - n)| ≤ B₁ + B₂ + B₃ := by
  let I := Finset.Ioo 0 H
  have hsplit1 :
      (∑ n ∈ I, f n * f (H - n)) =
        (∑ n ∈ I.filter P, f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not I P (fun n => f n * f (H - n))).symm
  have hsplit2 :
      (∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n)) =
        (∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)), f n * f (H - n)) +
          ∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not (I.filter (fun n => ¬ P n))
      (fun n => P (H - n)) (fun n => f n * f (H - n))).symm
  have hf2 :
      (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)) =
        I.filter (fun n => P (H - n) ∧ ¬ P n) := by
    ext n; simp only [Finset.mem_filter]; tauto
  have hf3 :
      (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)) =
        I.filter (fun n => ¬ P n ∧ ¬ P (H - n)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hsplit1, hsplit2, hf2, hf3, sum_Ioo_involution f P]
  have hterm3 :
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| ≤ B₃ := by
    calc
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|
          ≤ ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), |f n * f (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            have h1' := hf n
            have h2' := hf (H - n)
            nlinarith [abs_nonneg (f n), abs_nonneg (f (H - n))]
      _ = ((I.filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ B₃ := h3
  calc
    |(∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)) +
        ((∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n))|
        ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
            |(∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
              ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| :=
          abs_add_le _ _
    _ ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
          (|∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| +
            |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|) := by
          gcongr; exact abs_add_le _ _
    _ ≤ B₁ + (B₂ + B₃) := by linarith
    _ = B₁ + B₂ + B₃ := by ring

private lemma filter_eq_of_iff {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x ↔ q x) :
    s.filter p = s.filter q := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hp⟩; exact ⟨hx, (h x hx).mp hp⟩
  · rintro ⟨hx, hq⟩; exact ⟨hx, (h x hx).mpr hq⟩

private lemma log_gt_one_of_three_le {N : ℕ} (hN : 3 ≤ N) : (1 : ℝ) < Real.log (N : ℝ) := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3 : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le h1 h2
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact h3

lemma single_corr_all_N (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf1 : ∀ n, |(f n : ℝ)| ≤ 1)
    (hexc_even : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        (((Finset.Ioo 0 H).filter (fun n => ¬ typ n ∧ ¬ typ (H - n))).card : ℝ) ≤
          C * (H : ℝ) / L ^ (1 - ε))
    (htyp_all : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        ∀ b : Bool,
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => typ (H - n) ∧ (b = true → ¬ typ n)),
            (f n : ℝ) * (f (H - n) : ℝ)| ≤
            C * (H : ℝ) / L ^ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      ((|∑ n ∈ Finset.range N, f n * f (N - n)| : ℤ) : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  obtain ⟨k, hk, C₁, hC₁, H₁, hH₁, hbound₁⟩ := htyp_all ε' hε'0 hε'1 1 zero_lt_one
  obtain ⟨D, hD, H₂, hH₂, hbound₂⟩ := hexc_even ε' hε'0 hε'1 (2 * k + 2) (by omega)
  let H₀ : ℕ := max (max H₁ H₂) 4
  let C_big : ℝ := 2 * C₁ + 2 * D
  let C_all : ℝ := max C_big (Real.log (H₀ : ℝ) + 1)
  have hC_pos : 0 < C_all := lt_of_lt_of_le (by dsimp [C_big]; linarith) (le_max_left _ _)
  refine ⟨C_all, hC_pos, fun N hN3 => ?_⟩
  have hlogN1 : (1 : ℝ) < Real.log (N : ℝ) := log_gt_one_of_three_le hN3
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrpow_mono : (Real.log (N : ℝ)) ^ (1 - ε) ≤ (Real.log (N : ℝ)) ^ (1 - ε') :=
    Real.rpow_le_rpow_of_exponent_le hlogN1.le (by linarith)
  have hstep_eps : C_all * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε') ≤
      C_all * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogNpos _) hrpow_mono
  refine le_trans ?_ hstep_eps
  have hcast_lhs : ((|∑ n ∈ Finset.range N, f n * f (N - n)| : ℤ) : ℝ) =
      |∑ n ∈ Finset.range N, (f n : ℝ) * (f (N - n) : ℝ)| := by
    push_cast
    rfl
  rw [hcast_lhs]
  by_cases hNlarge : H₀ ≤ N
  · have hH1 : H₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNlarge
    have hH2 : H₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNlarge
    have hH4 : 4 ≤ N := le_trans (le_max_right _ _) hNlarge
    set L : ℝ := Real.log (N : ℝ)
    have hexc : ((exceptional ε' N k).card : ℝ) ≤ 2 * D * (N : ℝ) / L ^ (1 - ε') := by
      have h2N_even : Even (2 * N) := ⟨N, by ring⟩
      have h2N_ge : H₂ ≤ 2 * N := by omega
      have hraw := hbound₂ (2 * N) h2N_ge h2N_even
      have hraw' : ((exceptional ε' (2 * N) (2 * k + 2)).card : ℝ) ≤
          D * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ (1 - ε') := by
        refine le_trans (le_of_eq ?_) hraw
        exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (filter_eq_of_iff _ _ _ (fun n _ => by
          dsimp only [typical, indices, bandCount, hits, scale]
          rfl))
      have hcard : ((exceptional ε' N k).card : ℝ) ≤ ((exceptional ε' (2 * N) (2 * k + 2)).card : ℝ) := by
        exact_mod_cast exceptional_card_double hε'0 hε'1 hH4 k
      have h1 := hcard.trans hraw'
      have hlog_le : L ≤ Real.log ((2 * N : ℕ) : ℝ) := (log_double hH4).1
      have hrpow_le : L ^ (1 - ε') ≤ (Real.log ((2 * N : ℕ) : ℝ)) ^ (1 - ε') :=
        Real.rpow_le_rpow hlogNpos.le hlog_le (by linarith)
      have h2 : D * ((2 * N : ℕ) : ℝ) / (Real.log ((2 * N : ℕ) : ℝ)) ^ (1 - ε') ≤
          2 * D * (N : ℝ) / L ^ (1 - ε') := by
        have hcast : D * ((2 * N : ℕ) : ℝ) = 2 * D * (N : ℝ) := by push_cast; ring
        rw [hcast]
        exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogNpos _) hrpow_le
      exact h1.trans h2
    have hlog_rpow_le : L ^ (1 - ε') ≤ L ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlogN1.le (by linarith)
    have hC1_div : C₁ * (N : ℝ) / L ^ (1 : ℝ) ≤ C₁ * (N : ℝ) / L ^ (1 - ε') :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogNpos _) hlog_rpow_le
    have hraw_f := hbound₁ N hH1 false
    have hraw_t := hbound₁ N hH1 true
    have hf_f : |∑ n ∈ (Finset.Ioo 0 N).filter (fun n => typical ε' N k (N - n)),
        (f n : ℝ) * (f (N - n) : ℝ)| ≤ C₁ * (N : ℝ) / L ^ (1 - ε') := by
      refine le_trans (le_of_eq ?_) (hraw_f.trans hC1_div)
      apply congrArg abs
      refine Finset.sum_congr (filter_eq_of_iff _ _ _ (fun n _ => ?_)) (fun _ _ => rfl)
      dsimp only [typical, indices, bandCount, hits, scale, L]
      simp only [Bool.false_eq_true, false_implies, and_true]
    have hf_t : |∑ n ∈ (Finset.Ioo 0 N).filter (fun n => typical ε' N k (N - n) ∧ ¬ typical ε' N k n),
        (f n : ℝ) * (f (N - n) : ℝ)| ≤ C₁ * (N : ℝ) / L ^ (1 - ε') := by
      refine le_trans (le_of_eq ?_) (hraw_t.trans hC1_div)
      apply congrArg abs
      refine Finset.sum_congr (filter_eq_of_iff _ _ _ (fun n _ => ?_)) (fun _ _ => rfl)
      dsimp only [typical, indices, bandCount, hits, scale, L]
      simp only [true_implies]
    have h3way := three_way_reflected_bound (H := N) (fun n => (f n : ℝ)) hf1 (typical ε' N k)
      (by
        refine le_trans (le_of_eq ?_) hf_f
        apply congrArg abs
        exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) (fun _ _ => rfl))
      (by
        refine le_trans (le_of_eq ?_) hf_t
        apply congrArg abs
        exact Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) (fun _ _ => rfl))
      (by
        refine le_trans (le_of_eq ?_) hexc
        exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp only [exceptional, Finset.mem_filter]))
    have hrange : (∑ n ∈ Finset.range N, (f n : ℝ) * (f (N - n) : ℝ)) =
        ∑ n ∈ Finset.Ioo 0 N, (f n : ℝ) * (f (N - n) : ℝ) := by
      have hset : Finset.range N = insert 0 (Finset.Ioo 0 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h0 : (0 : ℕ) ∉ Finset.Ioo 0 N := by simp only [Finset.mem_Ioo]; omega
      rw [hset, Finset.sum_insert h0, hf0, Int.cast_zero, zero_mul, zero_add]
    rw [hrange]
    have hbig : C_big * (N : ℝ) / L ^ (1 - ε') ≤ C_all * (N : ℝ) / L ^ (1 - ε') :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le)
        (Real.rpow_pos_of_pos hlogNpos _).le
    calc |∑ n ∈ Finset.Ioo 0 N, (f n : ℝ) * (f (N - n) : ℝ)|
        ≤ C₁ * (N : ℝ) / L ^ (1 - ε') + C₁ * (N : ℝ) / L ^ (1 - ε') +
            2 * D * (N : ℝ) / L ^ (1 - ε') := h3way
      _ = C_big * (N : ℝ) / L ^ (1 - ε') := by dsimp [C_big]; ring
      _ ≤ C_all * (N : ℝ) / L ^ (1 - ε') := hbig
  · have hNlt : N ≤ H₀ := by omega
    have hsum_le : |∑ n ∈ Finset.range N, (f n : ℝ) * (f (N - n) : ℝ)| ≤ (N : ℝ) := by
      calc |∑ n ∈ Finset.range N, (f n : ℝ) * (f (N - n) : ℝ)|
          ≤ ∑ n ∈ Finset.range N, |(f n : ℝ) * (f (N - n) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            have h1 := hf1 n
            have h2 := hf1 (N - n)
            nlinarith [abs_nonneg (f n : ℝ), abs_nonneg (f (N - n) : ℝ)]
        _ = (N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hlog_le_H0 : Real.log (N : ℝ) ≤ Real.log (H₀ : ℝ) :=
      Real.log_le_log hNpos (by exact_mod_cast hNlt)
    have hrpow_le_C : (Real.log (N : ℝ)) ^ (1 - ε') ≤ C_all := by
      calc (Real.log (N : ℝ)) ^ (1 - ε')
          ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogN1.le (by linarith)
        _ = Real.log (N : ℝ) := Real.rpow_one _
        _ ≤ Real.log (H₀ : ℝ) + 1 := by linarith
        _ ≤ C_all := le_max_right _ _
    have hden : 0 < (Real.log (N : ℝ)) ^ (1 - ε') := Real.rpow_pos_of_pos hlogNpos _
    have hN_le : (N : ℝ) ≤ C_all * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε') := by
      rw [le_div_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_left hrpow_le_C hNpos.le
      linarith [hmul, show C_all * (N : ℝ) = (N : ℝ) * C_all by ring]
    exact hsum_le.trans hN_le

end
end KcPairParity

private lemma kc_pair_abs_moebius_le_one (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private lemma kc_pair_abs_liouville_le_one (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp

theorem Conjectures.Goldbach.KcOmegaTargetMobiusPair : (by
  classical
  exact
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ n ∈ Finset.range N, (ArithmeticFunction.moebius n : ℤ) * (ArithmeticFunction.moebius (N - n) : ℤ)| ≤
        C * (N:ℝ) / (Real.log (N:ℝ))^(1 - ε) ∧
      |∑ n ∈ Finset.range N, (ArithmeticFunction.liouville n : ℤ) * (ArithmeticFunction.liouville (N - n) : ℤ)| ≤
        C * (N:ℝ) / (Real.log (N:ℝ))^(1 - ε)) := by
  classical
  intro _ ε hε
  obtain ⟨C1, hC1, h1⟩ := KcPairParity.single_corr_all_N
    (fun n => (ArithmeticFunction.moebius n : ℤ)) (by simp) kc_pair_abs_moebius_le_one
    Conjectures.Goldbach.ChowlaReflectedExceptionalPairs
    ChowlaTop.kc_pair_moebius_all hε
  obtain ⟨C2, hC2, h2⟩ := KcPairParity.single_corr_all_N
    (fun n => (ArithmeticFunction.liouville n : ℤ)) (by simp) kc_pair_abs_liouville_le_one
    Conjectures.Goldbach.ChowlaReflectedExceptionalPairs
    ChowlaLiouvilleTop.kc_pair_liouville_all hε
  let C : ℝ := max C1 C2
  have hCpos : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hCpos, fun N hN3 => ?_⟩
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have h3 : (1 : ℝ) < Real.log (N : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    linarith
  have hden_pos : 0 < (Real.log (N : ℝ)) ^ (1 - ε) := Real.rpow_pos_of_pos hlog_pos _
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  constructor
  · exact le_trans (h1 N hN3)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN_nn) hden_pos.le)
  · exact le_trans (h2 N hN3)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_nn) hden_pos.le)
