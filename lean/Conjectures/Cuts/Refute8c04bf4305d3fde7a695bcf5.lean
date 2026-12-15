import Mathlib
-- Prime sieve and bit counting adapted from team109, Conjectures.Cuts.Refute2fd7e22374bd7d6ae2c1c2b6.
-- Reflected sieve adapted from the local Astra gn20 simple idempotent operation proof.
namespace StateCover
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

def sieve : ℕ → ℕ
  | 0 => 3
  | j+1 => let d := j+2
           sieve j ||| (pat d (18 - Nat.log 2 d) <<< (2*d))
def primes := (2^160001 - 1) ^^^ (sieve 399 &&& (2^160001-1))
lemma span (d : ℕ) (hd : 2 ≤ d) : 160121 ≤ d * 2^(18 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^18 := by decide
    _ ≤ 2^(Nat.log 2 d + (18 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma sieve_hit (p j : ℕ) (hp : p < 160001) :
    (sieve j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩
  | succ j ih =>
    simp only [sieve, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, pattern (j+2) _ _ (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|⟨h,-,he⟩)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h,(Nat.dvd_sub_iff_left h (dvd_mul_left _ _)).mp he⟩
    · rintro (h|⟨d,h,h',he,hv⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d
        have := span (j+2) (by omega)
        exact .inr ⟨he,by omega,(Nat.dvd_sub_iff_left he (dvd_mul_left _ _)).mpr hv⟩
      · exact .inl (.inr ⟨d,h,by omega,he,hv⟩)

lemma correct (p : ℕ) : primes.testBit p = true ↔ p < 160001 ∧ p.Prime := by
  simp only [primes, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 160001
  · simp [hp, ← Bool.not_eq_true, sieve_hit p 399 hp]
    constructor
    · rintro ⟨h, he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 160001 ≤ 400 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt];decide
      exact he d hd (by omega) (by omega) hv
    · intro a
      refine ⟨a.two_le, fun d hd _ h hv => ?_⟩
      have := a.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]

def rev : ℕ → ℕ
  | 0 => 0
  | j+1 => rev j ||| (pat (j+2) (18 - Nat.log 2 (j+2)) <<< (1055944 % (j+2)))

lemma rev_spec (p j : ℕ) (hp : p < 160121) :
    (rev j).testBit p = true ↔ ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ d ∣ 1055944-p := by
  induction j with
  | zero => simp [rev]; omega
  | succ j ih =>
    have := span (j+2) (by omega)
    simp only [rev,Nat.testBit_lor,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,pattern (j+2) _ _ (by omega)]
    constructor
    · rintro (⟨d,hd,hu,h⟩|⟨h,-,he⟩)
      · exact ⟨d,hd,by omega,h⟩
      · exact ⟨j+2,by omega,by omega,(Nat.modEq_iff_dvd' (show p ≤ 1055944 by omega)).mp
          (((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _))⟩
    · rintro ⟨d,hd,hu,hv⟩
      by_cases e : d = j+2
      · subst d
        have h := (Nat.modEq_iff_dvd' (show p ≤ 1055944 by omega)).mpr hv
        have e : p % (j+2) = 1055944 % (j+2) := h
        have he : 1055944 % (j+2) ≤ p := e ▸ Nat.mod_le p _
        exact .inr ⟨he,by omega,(Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
      · exact .inl ⟨d,hd,by omega,hv⟩

def back := (2^160121-1) ^^^ (rev 1027 &&& (2^160121-1))
lemma back_spec (p : ℕ) (hp : p < 160121) :
    back.testBit p = true ↔ Nat.Prime (1055944-p) := by
  simp [back,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hp,
    ← Bool.not_eq_true,rev_spec p 1027 hp]
  constructor
  · intro h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun d hd hl => h d hd ?_⟩
    have : Nat.sqrt (1055944-p) < 1029 := Nat.sqrt_lt.mpr (by omega)
    omega
  · intro h d hd hu hv
    have := h.eq_one_or_self_of_dvd d hv
    omega

def col (i : ℕ) := back >>> (120-6*i)
def others : ℕ → ℕ
  | 0 => 0
  | j+1 => others j ||| (if j = 5 then 0 else col j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem certificate :
    (((primes >>> 5) <<< 5) &&& col 5) ||| others 20 = others 20 := by
  decide +kernel

lemma other_spec (p j : ℕ) (h : (others j).testBit p = true) :
    ∃ i, i < j ∧ i ≠ 5 ∧ (col i).testBit p = true := by
  induction j with
  | zero => simp [others] at h
  | succ j ih =>
    rw [others,Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,a,b,c⟩ := ih h
      exact ⟨i,by omega,b,c⟩
    · by_cases he : j = 5
      · simp [he] at h
      · exact ⟨j,by omega,he,by simpa [he] using h⟩

def P := (Icc 5 160000).filter Nat.Prime
def H (i p : ℕ) := Nat.Prime (1055824+6*i-p)
instance (i p : ℕ) : Decidable (H i p) := inferInstanceAs (Decidable (Nat.Prime (1055824+6*i-p)))
def S := (range 20).erase 5
lemma cover (p : ℕ) (hp : p ∈ P) (hh : H 5 p) : ∃ i ∈ S, H i p := by
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  have spec (i : ℕ) (hi : i < 20) : (col i).testBit p = true ↔ H i p := by
    rw [col,Nat.testBit_shiftRight,back_spec _ (by omega),H,
      show 1055944-(120-6*i+p) = 1055824+6*i-p by omega]
  have hc := congrArg (fun a : ℕ => a.testBit p) certificate
  simp only [Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    show decide (p ≥ 5) = true from decide_eq_true hl,Nat.add_sub_of_le hl,(correct p).mpr ⟨by omega,hp'⟩,
    (spec 5 (by decide)).mpr hh,Bool.true_and,Bool.true_or] at hc
  obtain ⟨i,hi,hn,hb⟩ := other_spec p 20 hc.symm
  exact ⟨i,mem_erase.mpr ⟨hn,mem_range.mpr hi⟩,(spec i hi).mp hb⟩

open scoped Classical
lemma impossible (μ : ℕ → ℝ) (pos : ∀ p ∈ P, 0 ≤ μ p)
    (one : 20 * (∑ p ∈ P.filter (H 5), μ p) = 1)
    (two : ∀ i ∈ S, (20:ℝ)^2 * (∑ p ∈ P.filter (fun p => H 5 p ∧ H i p), μ p) = 1) :
    False := by
  have hle : (∑ p ∈ P.filter (H 5), μ p) ≤
      ∑ i ∈ S, ∑ p ∈ P.filter (fun p => H 5 p ∧ H i p), μ p := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun p hp => ?_
    have hn (i : ℕ) (_ : i ∈ S) : 0 ≤ if H 5 p ∧ H i p then μ p else 0 := by
      split <;> simp [pos p hp]
    split_ifs with he
    · obtain ⟨i,hi,hh⟩ := cover p hp he
      simpa only [ite_eq_left (And.intro he hh)] using single_le_sum hn hi
    · exact sum_nonneg hn
  have ht := sum_congr (rfl : S = S) two
  rw [← mul_sum,sum_const,show S.card = 19 by decide,nsmul_eq_mul] at ht
  norm_num at ht
  linarith only [one, ht, hle]
end StateCover

open StateCover Finset


theorem Conjectures.Cuts.Refute8c04bf4305d3fde7a695bcf5 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (k^4)).filter Nat.Prime
        let hit := fun j p : ℕ => Nat.Prime (n+6*j-p)
        let V := Finset.range k
        ∃ μ : ℕ → ℝ, (∑ p ∈ P, μ p) = 1 ∧
          (∀ p ∈ P, 0 ≤ μ p ∧ (P.card:ℝ)*μ p ≤ 64) ∧
          (∀ i ∈ V, (k:ℝ)*(∑ p ∈ P.filter (hit i), μ p) = 1) ∧
          (∀ i ∈ V, ∀ j ∈ V, i < j →
            (k:ℝ)^2*(∑ p ∈ P.filter (fun p => hit i p ∧ hit j p), μ p) = 1)) := by

  intro h
  obtain ⟨μ, -, hp, ha, hb⟩ := h 20 (by decide) 1055824 (by decide) (by decide) ⟨527912,rfl⟩
  apply impossible μ (fun p h => (hp p h).1)
  · simpa only [Nat.cast_ofNat] using! ha 5 (by decide)
  · intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have he : P.filter (fun p => H 5 p ∧ H i p) = P.filter (fun p => H i p ∧ H 5 p) := by
        ext p; simp only [mem_filter,and_comm]
      rw [he]
      simpa only [Nat.cast_ofNat] using! hb i hi 5 (by decide) hlt
    · simpa only [Nat.cast_ofNat] using! hb 5 (by decide) i hi hgt
