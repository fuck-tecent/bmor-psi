import Mathlib
namespace FibMask
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

def row (d : ℕ) : ℕ :=
  let w := pat d (18 - Nat.log 2 d)
  (w <<< (2*d)) ||| (w <<< (297064 % d))
def bad : ℕ → ℕ
  | 0 => 3
  | j+1 => bad j ||| row (j+2)
def bits := (2^148533 - 1) ^^^ ((bad 544) &&& (2^148533 - 1))
def count : ℕ → ℕ → ℕ
  | 0, x => x  %  2
  | k+1, x => if x = 0 then 0 else
    count k (x  %  (2^(2^k))) + count k (x >>> (2^k))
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

lemma span (d : ℕ) (hd : 2 ≤ d) : 148533 ≤ d * 2^(18 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^18 := by decide
    _ ≤ 2^(Nat.log 2 d + (18 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma hit (p d : ℕ) (hp : p < 148533) (hd : 2 ≤ d) :
    (row d).testBit p = true ↔ (2*d ≤ p ∧ d ∣ p) ∨ d ∣ 297064-p := by
  have sp := span d hd
  simp only [row, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  apply or_congr
  · by_cases h : 2*d ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)];omega
    · omega
  · rw [← Nat.modEq_iff_dvd' (by omega : p ≤ 297064)]
    constructor
    · rintro ⟨h, -, he⟩
      exact ((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)
    · intro h
      have e : p  %  d = 297064  %  d := h
      have he : 297064  %  d ≤ p := e ▸ Nat.mod_le p d
      exact ⟨he, by omega, (Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
lemma sieve (p j : ℕ) (hp : p < 148533) :
    (bad j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ ((2*d ≤ p ∧ d ∣ p) ∨ d ∣ 297064-p) := by
  induction j with
  | zero =>
    rw [bad, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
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
    p < 148533 ∧ p.Prime ∧ (297064-p).Prime := by
  simp only [bits, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 148533
  · simp [hp, ← Bool.not_eq_true, sieve p 544 hp]
    constructor
    · rintro ⟨h, he⟩
      constructor
      · refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
        have hu := Nat.le_sqrt.mp hl
        have h2 := Nat.mul_le_mul_right d hd
        have h3 := Nat.sqrt_le_sqrt hp.le
        have h4 : Nat.sqrt 148533 ≤ 545 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
        exact (he d hd (by omega)).1 (by omega) hv
      · refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
        have h3 := Nat.sqrt_le_sqrt (Nat.sub_le 297064 p)
        have h4 : Nat.sqrt 297064 ≤ 545 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
        exact (he d hd (by omega)).2 hv
    · rintro ⟨a,b⟩
      refine ⟨a.two_le, fun d hd hu => ⟨fun h hv => ?_,fun hv => ?_⟩⟩
      · have := a.eq_one_or_self_of_dvd _ hv;omega
      · have := b.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]
lemma pop (k x : ℕ) :
    count k x = ((range (2^k)).filter fun p => x.testBit p).card := by
  induction k generalizing x with
  | zero =>
    rw [count, pow_zero, range_one, filter_singleton]
    by_cases h : x % 2 = 1
    · simp [Nat.testBit_zero, h]
    · have e : x % 2 = 0 := by omega
      simp [Nat.testBit_zero, e]
  | succ k ih =>
    rw [count]
    split
    · subst x; simp
    rw [ih, ih]
    have aux (s : Finset ℕ) (f : ℕ → Bool) : (s.filter (fun i => f i)).card = ∑ i ∈ s, if f i then (1:ℕ) else 0 := by rw [sum_boole, Nat.cast_id]
    simp only [aux]
    rw [pow_succ, mul_two, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
    · simp [Nat.testBit_shiftRight]

def num (r : ℕ) := count 18 (bits &&& (pat 8 15 <<< r))
def pool := (range 148533).filter fun p => p.Prime ∧ (297064-p).Prime

lemma number (r : ℕ) (hr : r < 8) :
    num r = (pool.filter fun p => p % 8 = r).card := by
  unfold num
  rw [pop]
  apply congrArg Finset.card
  ext p
  simp only [pool, mem_filter, mem_range, Nat.testBit_land, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, correct, pattern 8 _ _ (by decide)]
  have e : p  %  8 = r ↔ r ≤ p ∧ 8 ∣ p-r := by
    constructor
    · intro he
      have l : r ≤ p := he ▸ Nat.mod_le p 8
      exact ⟨l, (Nat.modEq_iff_dvd' l).mp (he ▸ Nat.mod_modEq p 8)⟩
    · rintro ⟨l,h⟩
      exact Eq.trans (show p  %  8 = r  %  8 from ((Nat.modEq_iff_dvd' l).mpr h).symm) (Nat.mod_eq_of_lt hr)
  rw [e]
  norm_num
  grind

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma data8 : num 0 = 0 ∧ num 1 = 367 ∧ num 2 = 0 ∧ num 3 = 369 ∧
    num 4 = 0 ∧ num 5 = 367 ∧ num 6 = 0 ∧ num 7 = 369 := by decide +kernel

lemma zero (z : ℂ) (hz : z^2 = -1) :
    ∑ p ∈ pool, z^((p/2) % 16) = 0 := by
  have hm (a : ℕ) : z ^ (a % 4) = z ^ a := by
    have h : z^4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul, hz]; norm_num
    calc
      _ = z^(a % 4 + 4*(a/4)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have he : (∑ p ∈ pool, z^((p/2) % 16)) = ∑ r ∈ range 8, (num r : ℂ) * z^(r/2) := by
    rw [← sum_fiberwise_of_maps_to (s := pool) (t := range 8) (g := fun p => p % 8)
      (fun p _ => mem_range.mpr (Nat.mod_lt _ (by decide)))]
    refine sum_congr rfl fun r hr => ?_
    rw [number r (mem_range.mp hr), ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    have := (mem_filter.mp hp).2
    rw [← hm ((p/2) % 16), show (p/2) % 16 % 4 = r/2 by omega]
  rw [he]
  generalize hd : num = f
  have aux := data8
  rw [hd] at aux
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := aux
  norm_num [sum_range_succ, h0,h1,h2,h3,h4,h5,h6,h7,hz, show z^3 = -z by rw [pow_succ,hz];ring]
end FibMask
open FibMask


theorem Conjectures.Cuts.Refutefe6e6b8c0f53823987e564ef : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let h : ℕ := 2 ^ (Nat.log 2 k)
      let P := (Finset.range (n/2+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let F := fun z : ℂ => ∑ p ∈ P, z ^ ((p/2) % h)
      ∀ a b c d : ℂ, F a = 0 → F b = 0 → F c = 0 → F d = 0 →
        a*b = c*d → ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) := by

  intro h
  have h1 : Nat.log 2 297064 = 18 := (Nat.log_eq_iff (.inl (by decide))).mpr (by decide)
  have h2 : Nat.log 2 18 = 4 := (Nat.log_eq_iff (.inl (by decide))).mpr (by decide)
  specialize h 297064 (by decide) ⟨148532,rfl⟩
  simp only [h1,h2] at h
  have e := h Complex.I Complex.I (-Complex.I) (-Complex.I)
    (FibMask.zero _ Complex.I_sq) (FibMask.zero _ Complex.I_sq)
    (FibMask.zero _ (by rw [neg_sq, Complex.I_sq])) (FibMask.zero _ (by rw [neg_sq, Complex.I_sq]))
    (by ring)
  have ne : Complex.I ≠ -Complex.I := by
    intro he
    have := congrArg Complex.im he
    norm_num at this
  exact e.elim (fun a => ne a.1) (fun a => ne a.1)
