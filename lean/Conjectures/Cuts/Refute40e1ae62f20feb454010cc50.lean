import Mathlib
-- Sieve and bit counting adapted from the published FibMask proof at commit
-- 0c87a8d153c6a15539df48549991c3f48c6aa43a.
namespace PellCheck
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

def row (d : ℕ) : ℕ :=
  let w := pat d (17 - Nat.log 2 d)
  (w <<< (2*d)) ||| ((w <<< (70320 % d)) &&& (2^(70320-d)-1))
def bad : ℕ → ℕ
  | 0 => 137438953471
  | j+1 => bad j ||| row (j+2)
def bits := (2^70284 - 1) ^^^ ((bad 264) &&& (2^70284 - 1))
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

lemma span (d : ℕ) (hd : 2 ≤ d) : 70284 ≤ d * 2^(17 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^17 := by decide
    _ ≤ 2^(Nat.log 2 d + (17 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma hit (p d : ℕ) (hp : p < 70284) (hd : 2 ≤ d) :
    (row d).testBit p = true ↔ (2*d ≤ p ∧ d ∣ p) ∨ (d ∣ 70320-p ∧ d < 70320-p) := by
  have sp := span d hd
  simp only [row, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  apply or_congr
  · by_cases h : 2*d ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)];omega
    · omega
  · rw [Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    apply and_congr _ (by omega)
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
    rw [← Nat.modEq_iff_dvd' (by omega : p ≤ 70320)]
    constructor
    · rintro ⟨h, -, he⟩
      exact ((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)
    · intro h
      have e : p  %  d = 70320  %  d := h
      have he : 70320  %  d ≤ p := e ▸ Nat.mod_le p d
      exact ⟨he, by omega, (Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
lemma sieve (p j : ℕ) (hp : p < 70284) :
    (bad j).testBit p = true ↔ p < 37 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ ((2*d ≤ p ∧ d ∣ p) ∨ (d ∣ 70320-p ∧ d < 70320-p)) := by
  induction j with
  | zero =>
    rw [bad, show (137438953471:ℕ) = 2^37 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact iff_of_eq (propext ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩)
  | succ j ih =>
    rw [bad, Nat.testBit_lor, Bool.or_eq_true, ih, hit p _ hp (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|h)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h⟩
    · rintro (h|⟨d,h,h',he⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d; exact .inr he
      · exact .inl (.inr ⟨d,h,by omega,he⟩)

lemma correct (p : ℕ) : bits.testBit p = true ↔
    37 ≤ p ∧ p < 70284 ∧ p.Prime ∧ (70320-p).Prime := by
  simp only [bits, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 70284
  · simp [hp, ← Bool.not_eq_true, sieve p 264 hp]
    intro lo
    constructor
    · intro he
      refine ⟨?_,?_⟩
      · refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
        have hu := Nat.le_sqrt.mp hl
        have h2 := Nat.mul_le_mul_right d hd
        have h3 := Nat.sqrt_le_sqrt hp.le
        have h4 : Nat.sqrt 70284 ≤ 265 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
        exact (he d hd (by omega)).1 (by omega) hv
      · refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
        have h3 := Nat.sqrt_le_sqrt (Nat.sub_le 70320 p)
        have h4 : Nat.sqrt 70320 ≤ 265 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
        have h2 := Nat.mul_le_mul_right d hd
        have hu := Nat.le_sqrt.mp hl
        have := (he d hd (by omega)).2 hv;omega
    · rintro ⟨a,b⟩
      refine fun d hd hu => ⟨fun h hv => ?_,fun hv => ?_⟩
      · have := a.eq_one_or_self_of_dvd _ hv;omega
      · have := b.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]
def weight : ℕ → ℕ → ℕ → ℕ
  | 0, x, a => if x % 2 = 1 then a^2 else 0
  | k+1, x, a => if x = 0 then 0 else
    weight k (x % (2^(2^k))) a + weight k (x >>> (2^k)) (a+2^k)

lemma weigh (k x a : ℕ) : weight k x a =
    ∑ p ∈ range (2^k), if x.testBit p then (a+p)^2 else 0 := by
  induction k generalizing x a with
  | zero => simp [weight,Nat.testBit_zero]
  | succ k ih =>
    rw [weight]
    split
    · subst x; simp
    rw [ih,ih,pow_succ,mul_two,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
    · simp [Nat.testBit_shiftRight,add_comm,add_left_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma compute : weight 17 bits 0 = 4072373384280 := by decide +kernel

lemma value : (∑ p ∈ ((Ico 3 70284).filter Nat.Prime).filter (fun p => 70284+6*6-p ∈ ((Ico 3 70284).filter Nat.Prime)), p^2) = 4072373384280 := by
  have h := compute
  rw [weigh] at h
  simp only [zero_add, ← sum_filter] at h
  have e : (range (2^17)).filter (fun p => bits.testBit p) =
      ((Ico 3 70284).filter Nat.Prime).filter (fun p => 70284+6*6-p ∈ ((Ico 3 70284).filter Nat.Prime)) := by
    ext p
    simp only [mem_filter,mem_range,correct,mem_Ico,show (70284:ℕ)+6*6 = 70320 by decide]
    rw [show (2:ℕ)^17 = 131072 by decide]
    grind
  rw [e] at h
  exact h
lemma contradiction (D : ℕ) (hv : D = 4072373384280)
    (hh : ∀ x y : ℕ, 0 < y → x^2 = 1 + D*y^2 → D^2 + 1 < x) : False := by
  subst D
  exact (by decide : ¬ (4072373384280:ℕ)^2 + 1 < 693041237090186701239041)
    (hh 693041237090186701239041 343427668454090584 (by decide) (by decide))
end PellCheck





theorem Conjectures.Cuts.Refute40e1ae62f20feb454010cc50 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun i : ℕ => P.filter (fun p => n+6*i-p ∈ P)
      ∀ i ∈ Finset.range k,
        let D := ∑ p ∈ S i, p^2
        ∀ x y : ℕ, 0 < y → x^2 = 1 + D*y^2 → D^2 + 1 < x) := by
  intro h
  have hh := h 70284 (by decide) (by norm_num) 6 (by rw [Finset.mem_range];decide)
  refine PellCheck.contradiction _ ?_ hh
  exact PellCheck.value
