import Mathlib

/- For n = 17824 and t = 13 the common divisor is too large.
   A sieve is proved correct before the balanced sums and product are
   evaluated. All arithmetic is exact and checked in the kernel. -/

namespace Band

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

private def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

private theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

private def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n+1 =>
    let c := composites b n
    if c.testBit (n+2) then c else c ||| strike b (n+2)

private theorem composites_spec (b i n : ℕ) (hi : i < b) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n+1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i with
  | zero =>
    have hthree : (3:ℕ) = 2^2-1 := by decide
    rw [composites,hthree,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p,hp,_,_,h⟩;omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih i hi]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,hw⟩
        exact ⟨p,by omega,hw⟩
      · rintro ⟨p,hp,hle,hd,hp2⟩
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact ⟨p,by omega,hle,hd,hp2⟩
        have hlt := lt_of_le_of_lt (hle.trans (Nat.sqrt_le_self _)) hi
        obtain hbad|⟨q,hq,hqle,hqd,hq2⟩ := (ih _ hlt).mp h
        · omega
        · exact ⟨q,hq,(hqle.trans (Nat.sqrt_le_self _)).trans hle,dvd_trans hqd hd,hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true,ih i hi, strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h|⟨p,hp,h⟩)|⟨hs,hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p,by omega,h⟩
        · exact Or.inr ⟨n+2,le_rfl,hs,hd,by omega⟩
      · rintro (h|⟨p,hp,hs,hd,hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact Or.inl (Or.inr ⟨p,by omega,hs,hd,hp2⟩)
        · exact Or.inr ⟨hs,hd⟩

def primeMask (b : ℕ) : ℕ :=
  ((1 <<< b) - 1) ^^^ (composites b b.sqrt % (1 <<< b))

theorem is_prime (b i : ℕ) (hi : i < b) :
    (primeMask b).testBit i = true ↔ Nat.Prime i := by
  simp only [primeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and, Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,composites_spec b i b.sqrt hi,Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt),?_⟩
    intro m hm hmi hd
    exact h (Or.inr ⟨m,by have := Nat.sqrt_le_sqrt hi.le;omega,hmi,hd,hm⟩)
  · rintro ⟨hi',h⟩ (hl|⟨p,_,hle,hd,hp⟩)
    · omega
    · exact h p hp hle hd

theorem primeMask_lt (b : ℕ) : primeMask b < 2^b := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [primeMask,Nat.shiftLeft_eq,Nat.testBit_xor,not_lt_of_ge hi] at he

end Band

namespace Pole

def qBlock (a : ℕ) : ℕ → ℕ
  | 0 => if (Band.primeMask 17824).testBit a then a else 1
  | k + 1 => qBlock a k * qBlock (a + 2^k) k

def Q : ℕ := qBlock 8913 14

theorem qBlock_eq (a k : ℕ) :
    qBlock a k = ∏ q ∈ Finset.Ico a (a + 2^k),
      if (Band.primeMask 17824).testBit q then q else 1 := by
  induction k generalizing a with
  | zero => simp [qBlock]
  | succ k ih =>
    rw [qBlock, ih, ih, Finset.prod_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        pow_succ, mul_two, add_assoc]

theorem primeMask_zero {b i : ℕ} (h : ¬ i < b) : (Band.primeMask b).testBit i = false :=
  Nat.testBit_lt_two_pow ((Band.primeMask_lt b).trans_le
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))

theorem Q_eq : Q = ∏ q ∈ (Finset.Ioo 8912 17824).filter Nat.Prime, q := by
  rw [Q, qBlock_eq, ← Finset.prod_filter]
  have he : (Finset.Ico 8913 (8913 + 2^14)).filter
      (fun q : ℕ => (Band.primeMask 17824).testBit q) =
      (Finset.Ioo 8912 17824).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
    by_cases hq : q < 17824
    · rw [Band.is_prime _ _ hq]
      exact and_congr (by norm_num; omega) Iff.rfl
    · simp [hq,primeMask_zero hq]
  rw [he]

end Pole

namespace Pole

def block (t m : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x =>
    if x < m ∧ 3 ≤ x ∧ (Band.primeMask 17824).testBit x = true then
      (1, 17824+2*t-x)
    else (0, 1)
  | d+1, x =>
    let a := block t m d x
    let b := block t m d (x + 2^d)
    (a.1*b.2 + b.1*a.2, a.2*b.2)

def total (t m : ℕ) : ℚ :=
  let a := block t m 14 0
  (a.1 : ℚ) / (a.2 : ℚ)

private theorem combine (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (((a*d + c*b : ℕ) : ℚ) / ((b*d : ℕ) : ℚ)) =
      (a : ℚ) / b + (c : ℚ) / d := by
  push_cast
  rw [div_add_div (a : ℚ) (c : ℚ) (by positivity : (b : ℚ) ≠ 0) (by positivity : (d : ℚ) ≠ 0)]
  ring

private theorem block_eq (t d x : ℕ) :
    0 < (block t 8913 d x).2 ∧
    ((block t 8913 d x).1 : ℚ) / ((block t 8913 d x).2 : ℚ) =
      ∑ y ∈ Finset.Ico x (x + 2^d), if y < 8913 ∧ 3 ≤ y ∧ Nat.Prime y
        then ((1:ℚ) / ((17824+2*t-y : ℕ) : ℚ)) else 0 := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero, show Finset.Ico x (x+1) = {x} by ext i; simp, Finset.sum_singleton, block]
    have test : (x < 8913 ∧ 3 ≤ x ∧ (Band.primeMask 17824).testBit x = true) ↔
        (x < 8913 ∧ 3 ≤ x ∧ Nat.Prime x) := by
      exact and_congr_right fun h => and_congr_right fun _ => Band.is_prime _ _ (by omega)
    by_cases h : x < 8913 ∧ 3 ≤ x ∧ Nat.Prime x
    · rw [ite_eq_left (test.mpr h), ite_eq_left h]
      exact ⟨by dsimp; omega, by simp⟩
    · rw [ite_eq_right (mt test.mp h), ite_eq_right h]
      simp
  | succ d ih =>
    obtain ⟨ha, ea⟩ := ih x
    obtain ⟨hb, eb⟩ := ih (x + 2^d)
    rw [block]
    refine ⟨Nat.mul_pos ha hb, ?_⟩
    change (((_ * _ + _ * _ : ℕ) : ℚ) / ((_ * _ : ℕ) : ℚ)) = _
    rw [combine _ _ _ _ ha hb, ea, eb, Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      pow_succ, mul_two, ← add_assoc]

theorem total_eq (t : ℕ) : total t 8913 =
    ∑ p ∈ (Finset.Icc 3 8912).filter Nat.Prime, ((1:ℚ) / ((17824+2*t-p : ℕ) : ℚ)) := by
  unfold total
  rw [(block_eq t 14 0).2, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨_,h,h',hp⟩
    exact ⟨⟨h', by omega⟩, hp⟩
  · rintro ⟨⟨h,h'⟩, hp⟩
    exact ⟨⟨Nat.zero_le _, by norm_num; omega⟩, by omega, h, hp⟩

end Pole

namespace Pole
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem contradiction :
    let D := Nat.gcd Q (total 0 8913).den
    ¬ (Nat.gcd D (total 13 8913).den)^3 < D^2 := by decide +kernel

end Pole

namespace Pole
def event (q : ℕ) (a b : ℚ) : Prop :=
  let d := Nat.gcd q a.den
  (Nat.gcd d b.den)^3 < d^2
def state (n u t : ℕ) : Prop :=
  let P := (Finset.Icc 3 u).filter Nat.Prime
  let q := ∏ r ∈ (Finset.Ioo u n).filter Nat.Prime, r
  let T := fun j : ℕ => ∑ p ∈ P, ((1:ℚ) / ((n+2*j-p : ℕ) : ℚ))
  event q (T 0) (T t)
theorem move (n u t : ℕ) (hu : n/2 = u) (h : state n (n/2) t) : state n u t := hu ▸ h
end Pole

theorem Conjectures.Cuts.Refute0a5c484c6e6dc54473527d51 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.Icc 3 (n/2)).filter Nat.Prime
      let Q := ∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q
      let T := fun t : ℕ => ∑ p ∈ P, ((1:ℚ) / ((n+2*t-p : ℕ) : ℚ))
      let D := Nat.gcd Q (T 0).den
      ∀ t : ℕ, 1 ≤ t → t ≤ k →
        (Nat.gcd D (T t).den)^3 < D^2) := by
  intro claim
  have h1 (n t : ℕ) (hn : 16384 ≤ n) (he : Even n) (ht : 1 ≤ t) (ht' : t ≤ Nat.log 2 n) :
      Pole.state n (n/2) t := claim n hn he t ht ht'
  have h := Pole.move 17824 8912 13 (by decide)
    (h1 _ _ (by decide) ⟨8912, rfl⟩ (by decide) (by decide +kernel))
  unfold Pole.state at h
  dsimp only at h
  rw [← Pole.Q_eq, ← Pole.total_eq 0, ← Pole.total_eq 13] at h
  exact Pole.contradiction h
