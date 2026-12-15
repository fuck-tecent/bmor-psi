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


namespace Band

private def revProgression (p : ℕ) : ℕ :=
  (((1 <<< (p * (262198/p + 1))) - 1) / ((1 <<< p) - 1)) >>> (p - 262198 % p)

private theorem revProgression_spec (p i : ℕ) (hp : 0 < p) (hi : i < 131072) :
    (revProgression p).testBit i = true ↔ p ∣ 262198-i := by
  have he : i+(p-262198 % p)+(262198-i) = p*(262198/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 262198 p
    have := Nat.mod_lt 262198 hp
    omega
  have hd : p ∣ i+(p-262198 % p)+(262198-i) := he.symm ▸ dvd_mul_right p _
  simp only [revProgression,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (by omega),Nat.add_comm _ i]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private def revBad : ℕ → ℕ
  | 0 => 0
  | k+1 => revBad k ||| revProgression (k+2)

private theorem revBad_spec (k i : ℕ) (hi : i < 131072) :
    (revBad k).testBit i = true ↔ ∃ p, 2 ≤ p ∧ p ≤ k+1 ∧ p ∣ 262198-i := by
  induction k with
  | zero =>
    simp only [revBad,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h1,h2,_⟩
    omega
  | succ k ih =>
    rw [revBad,Nat.testBit_or,Bool.or_eq_true,ih,revProgression_spec _ _ (by omega) hi]
    constructor
    · rintro (⟨p,h1,h2,hd⟩|hd)
      · exact ⟨p,h1,by omega,hd⟩
      · exact ⟨k+2,by omega,le_rfl,hd⟩
    · rintro ⟨p,h1,h2,hd⟩
      rcases lt_or_eq_of_le h2 with h|rfl
      · exact Or.inl ⟨p,h1,by omega,hd⟩
      · exact Or.inr hd

def rev : ℕ := ((1 <<< 131072) - 1) ^^^ revBad 512

theorem rev_spec (i : ℕ) (hi : i < 131072) :
    rev.testBit i = true ↔ Nat.Prime (262198-i) := by
  simp only [rev,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      hi,decide_true,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,revBad_spec _ _ hi]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega,?_⟩
    intro p hp hq hd
    have hs := Nat.sqrt_le_sqrt (Nat.sub_le 262198 i)
    exact h ⟨p,hp,hq.trans (hs.trans (by exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))),hd⟩
  · rintro hp ⟨p,h1,h2,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

end Band

namespace Splice

def pairs := Band.primeMask 131072 &&& Band.rev

def pool := (((1 : ℕ) <<< (6 * 21846)) - 1) / 63 &&&
    ((pairs >>> 1) ||| (pairs >>> 3) ||| (pairs >>> 5))

def Eligible (z : ℕ) := ∃ u : ℕ, u < 65536 ∧ (2*u+1).Prime ∧ (262198-(2*u+1)).Prime ∧ (2*u+1)/6 = z

lemma covers {z : ℕ} (h : Eligible z) : 6*z < 131072 ∧ pool.testBit (6*z) = true := by
  obtain ⟨u,hu,hp,hq,e⟩ := h
  have hi : 2*u+1 < 131072 := by omega
  have hpq : pairs.testBit (2*u+1) = true := by
    rw [pairs,Nat.testBit_and,Bool.and_eq_true,Band.is_prime _ _ hi,Band.rev_spec _ hi]
    exact ⟨hp,hq⟩
  refine ⟨by omega,?_⟩
  rw [pool,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · have aux (m i : ℕ) (hi : i < 6*m) (hd : 6 ∣ i) :
        ((((1 : ℕ) <<< (6*m)) - 1) / 63).testBit i = true := by
      rw [Nat.shiftLeft_eq,one_mul]
      exact (Band.maskBits 6 m i (by decide) hi).mpr hd
    exact aux 21846 (6*z) (by omega) (dvd_mul_right _ _)
  · simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight]
    rcases (show 1+6*z = 2*u+1 ∨ 3+6*z = 2*u+1 ∨ 5+6*z = 2*u+1 by omega) with a|a|a
    · exact Or.inl (Or.inl (a.symm ▸ hpq))
    · exact Or.inl (Or.inr (a.symm ▸ hpq))
    · exact Or.inr (a.symm ▸ hpq)

def blocks (s m : ℕ) : ℕ :=
  (((1 <<< (s*2*m))-1) / ((1 <<< (s*2))-1)) * ((1 <<< s)-1)

lemma blocks_low (s m q r : ℕ) (hr : r < s) (hq : q < m) :
    (blocks s m).testBit (s*2*q+r) = true := by
  have hp : 0 < s*2 := by omega
  have hp' : 1 < 2 ^ (s*2) := Nat.one_lt_two_pow hp.ne'
  have hl : 2^s-1 < 2^(s*2) := by
    have hi : 2^s ≤ 2^(s*2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  induction m generalizing q with
  | zero => omega
  | succ m ih =>
    have step : blocks s (m+1) = 2^(s*2) * blocks s m + (2^s-1) := by
      obtain ⟨v,hv⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right (s*2) m)
      have hk : 2 ^ (s*2*m) = (2 ^ (s*2) - 1) * v + 1 := by
        rw [← hv, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (s*2 * (m + 1)) - 1 = (2 ^ (s*2) - 1) * (2 ^ (s*2) * v + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ (s*2) - 1 := by omega
      simp only [blocks,Nat.shiftLeft_eq,one_mul]
      rw [he,hv,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
      ring
    rw [step,Nat.testBit_two_pow_mul_add _ hl]
    cases q with
    | zero => simp [Nat.testBit_two_pow_sub_one,hr,show r < s*2 by omega]
    | succ q =>
      rw [Nat.mul_succ, ite_eq_right (by omega),show s*2*q+s*2+r-s*2 = s*2*q+r by omega]
      exact ih q (by omega)

def low (s : ℕ) := blocks s (131072 / (s*2) + 1)

def flip (s a : ℕ) := ((a &&& low s) <<< s) ||| ((a >>> s) &&& low s)

def paths : ℕ → ℕ → ℕ
  | 0 => fun d => if d = 0 then pool else 0
  | j+1 => fun d => if d = 0 then pool else
      paths j d ||| (pool &&& flip (6*2^j) (paths j (d-1)))

set_option maxRecDepth 12000 in
theorem checked : paths 16 4 = 0 := by decide +kernel

lemma flip_spec {s a q r : ℕ} (hr : r < s) (hb : s*2*q+r < 131072) :
    (a.testBit (s*2*q+r) = true → (flip s a).testBit (s*2*q+r+s) = true) ∧
    (a.testBit (s*2*q+r+s) = true → (flip s a).testBit (s*2*q+r) = true) := by
  have hq : q < 131072 / (s*2) + 1 := by
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm q]; omega))
  have h : (low s).testBit (s*2*q+r) = true := blocks_low _ _ _ _ hr hq
  constructor
  · intro ha
    rw [flip,Nat.testBit_or,Bool.or_eq_true]
    left
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel,
      Nat.testBit_and,Bool.and_eq_true]
    exact ⟨by omega,ha,h⟩
  · intro ha
    rw [flip,Nat.testBit_or,Bool.or_eq_true]
    right
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,Nat.add_comm s]
    exact ⟨ha,h⟩

def cut (x y j : ℕ) := x / 2^j * 2^j + y % 2^j

lemma splitCut (x y j : ℕ) :
    let t := 2^j
    let v := (6*t)*2*(x/(t*2))+6*(y % t)
    6*cut x y j = v + 6*t*(x/t % 2) ∧
    6*cut x y (j+1) = v + 6*t*(y/t % 2) := by
  dsimp only [cut]
  rw [pow_succ,Nat.mod_mul (x := y) (a := 2^j) (b := 2)]
  constructor
  · have e := Nat.mod_add_div (x / 2^j) 2
    rw [Nat.div_div_eq_div_mul] at e
    conv_lhs => rw [← e]
    ring
  · ring

def wt (n : ℕ) := (Nat.digits 2 n).sum

lemma weight (n : ℕ) : wt n = n % 2 + wt (n/2) := by
  by_cases hn : n = 0
  · simp [hn,wt]
  · unfold wt
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn,List.sum_cons]

lemma valid (x y j : ℕ) (hc : ∀ i, i ≤ j → Eligible (cut x y i))
    (d : ℕ) (hd : d + wt ((x ^^^ y) / 2^j) ≤ wt (x ^^^ y)) :
    (paths j d).testBit (6*cut x y j) = true := by
  induction j generalizing d with
  | zero =>
    simp only [pow_zero,Nat.div_one] at hd
    simp only [paths,show d = 0 by omega,ite_true]
    exact (covers (hc 0 le_rfl)).2
  | succ j ih =>
    have hn := covers (hc (j+1) le_rfl)
    simp only [paths]
    split
    · exact hn.2
    rename_i hd0
    rw [Nat.testBit_or,Bool.or_eq_true]
    have prev := covers (hc j (by omega))
    specialize ih (fun i hi => hc i (by omega))
    have w := weight ((x ^^^ y) / 2^j)
    rw [Nat.div_div_eq_div_mul,← pow_succ] at w
    have dif : ((x ^^^ y) / 2^j) % 2 = 1 ↔ ¬ (x / 2^j % 2 = 1 ↔ y / 2^j % 2 = 1) := by
      rw [Nat.xor_div_two_pow,Nat.xor_mod_two_eq_one]
    obtain ⟨e,f⟩ := splitCut x y j
    by_cases h : x / 2^j % 2 = y / 2^j % 2
    · left
      rw [f,← h,← e]
      exact ih d (by omega)
    right
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨hn.2,?_⟩
    have ha := ih (d-1) (by omega)
    have hr : 6*(y % 2^j) < 6*2^j :=
      Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (by decide)
    have hf := flip_spec (a := paths j (d-1)) (q := x / (2^j*2)) hr
      (by have := prev.1; omega)
    rw [e] at ha
    rw [f]
    rcases (show (x / 2^j % 2 = 0 ∧ y / 2^j % 2 = 1) ∨
        (x / 2^j % 2 = 1 ∧ y / 2^j % 2 = 0) by omega) with ⟨a,b⟩|⟨a,b⟩
    · rw [a,mul_zero,add_zero] at ha
      rw [b,mul_one]
      exact hf.1 ha
    · rw [a,mul_one] at ha
      rw [b,mul_zero,add_zero]
      exact hf.2 ha

end Splice
open Splice


theorem Conjectures.Cuts.Refutec75b70f4f6365ea7f9fe257a : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let b := k-2
      let X := (Finset.range (2^b)).filter (fun x => Nat.Prime (2*x+1) ∧ Nat.Prime (n-(2*x+1)))
      let Y := X.image (fun x => (2*x+1)/6)
      ∃ x ∈ Y, ∃ y ∈ Y,
        Nat.log 2 k ≤ (Nat.digits 2 (x ^^^ y)).sum ∧
        ∀ j : ℕ, j ≤ b → (x / 2^j)*2^j + y % 2^j ∈ Y) := by
  intro h
  have hlog : Nat.log 2 262198 = 18 := by decide +kernel
  have hgoal := h 262198 (by decide) ⟨131099,rfl⟩
  rw [hlog] at hgoal
  obtain ⟨x,hx,y,hy,hw,hcut⟩ := hgoal
  have hc : ∀ i, i ≤ 16 → Eligible (cut x y i) := by
    intro i hi
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (hcut i hi)
    obtain ⟨hu,hp,hq⟩ := Finset.mem_filter.mp hu
    exact ⟨u,Finset.mem_range.mp hu,hp,hq,he⟩
  have hx' : x < 2^16 := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hx
    have hu' : u < 65536 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    omega
  have hy' : y < 2^16 := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hy
    have hu' : u < 65536 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    omega
  have hv := valid x y 16 hc 4 (by
    rw [Nat.div_eq_of_lt (Nat.xor_lt_two_pow hx' hy'),show wt 0 = 0 by simp [wt],Nat.add_zero]
    rw [show Nat.log 2 18 = 4 by decide] at hw
    exact hw)
  rw [checked,Nat.zero_testBit] at hv
  exact Bool.false_ne_true hv
