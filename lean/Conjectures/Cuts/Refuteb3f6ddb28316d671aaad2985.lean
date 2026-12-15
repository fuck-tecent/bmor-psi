import Mathlib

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


set_option maxRecDepth 5000 in
private theorem lower (x : ℕ) (hx : Nat.Prime x ∧ Nat.Prime (66158-x)) : 130 ≤ x := by
  by_contra! h
  have test : ∀ i : Fin 130, ¬ ((Band.primeMask 66159).testBit i.val = true ∧ (Band.primeMask 66159).testBit (66158-i.val) = true) := by
    decide +kernel
  exact test ⟨x,h⟩ ⟨(Band.is_prime 66159 x (by omega)).mpr hx.1,
    (Band.is_prime 66159 (66158-x) (by omega)).mpr hx.2⟩

set_option maxRecDepth 5000 in
theorem Conjectures.Cuts.Refuteb3f6ddb28316d671aaad2985 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let R := fun m : ℕ => (Finset.range m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))
      ∀ e : ℕ, e ≤ 1 →
        ∀ z ∈ R (2*n+2*e), ∃ x ∈ R n, ∃ y ∈ R n, Nat.dist z (x+y) ≤ k^2) := by
  intro h
  have hit : 3 ∈ (Finset.range (2*66158+2*0)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (2*66158+2*0-p)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by decide, Nat.prime_three, (Band.is_prime 132314 _ (by decide)).mp (by decide +kernel)⟩
  obtain ⟨x,hx,y,hy,hd⟩ := h 66158 (by decide) ⟨33079,rfl⟩ 0 (by decide) 3 hit
  have lx := lower x (Finset.mem_filter.mp hx).2
  have ly := lower y (Finset.mem_filter.mp hy).2
  rw [Nat.dist, show Nat.log 2 66158 = 16 by decide +kernel] at hd
  omega
