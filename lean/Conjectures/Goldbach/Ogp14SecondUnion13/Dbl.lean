import Conjectures.Goldbach.Ogp14SecondUnion13.Part2Rank
import Conjectures.Goldbach.Ogp14FirstUnion13.Part6Lattice
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T42

-- Adapted from Ogp14FirstUnion13.Part3Saturation at 25b08373e for the second curve.
noncomputable section
namespace SecondUnion

def height (Q : E.Point) : ℝ := SixEnergy.ht (E := W.map (Int.castRingHom ℚ)) Q

def gram (P : Fin 6 → E.Point) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (height (P i + P j) - height (P i) - height (P j)) / 2

def regulator (P : Fin 6 → E.Point) : ℝ :=
  LinearMap.det (Matrix.toLin' (gram P))

lemma regulator_eq (P : Fin 6 → E.Point) : regulator P = (gram P).det :=
  LinearMap.det_toLin' (gram P)

end SecondUnion
end

namespace SecondUnion.Dbl

def A (a b : ℤ) := (a^2+1387*b^2)^2 - 544370*a*b^3
def B (a b : ℤ) := b*(4*a^3 - 5548*a*b^2 + 272185*b^3)

lemma disc_squarefree : Squarefree (1829517077483 : ℤ) := by
  have h₁ : Nat.Prime 3527 := by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2,41,43] }])
  have h₂ : Nat.Prime 518717629 := by
    primality (cert := .witnesses [
      .lucas { root := 10, primeFactors := [2,3,11,13,33587] },
      .lucas { root := 6, primeFactors := [2,7,2399] },
      .lucas { root := 11, primeFactors := [2,11,109] }])
  have hc : IsCoprime (3527 : ℤ) 518717629 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    decide
  rw [show (1829517077483 : ℤ) = 3527 * 518717629 by decide, squarefree_mul_iff]
  exact ⟨hc.isRelPrime, (Nat.prime_iff_prime_int.mp h₁).squarefree,
    (Nat.prime_iff_prime_int.mp h₂).squarefree⟩

lemma square_B {x y : ℚ} (h : E.Nonsingular x y) : ∃ k : ℤ, B x.num x.den = k^2 := by
  have he := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  norm_num [E, W, WeierstrassCurve.map, WeierstrassCurve.toAffine] at he
  have heq : ((2*y+1)*(x.den : ℚ)^2)^2 + (↑(0:ℤ):ℚ)*((2*y+1)*(x.den : ℚ)^2) =
      ↑(B x.num x.den) := by
    unfold B
    push_cast
    rw [← Rat.mul_den_eq_num x]
    linear_combination 4 * (x.den:ℚ)^4 * he
  obtain ⟨k,hk⟩ := SixEnergy.Denominator.integral _ _ _ heq
  rw [← hk, Int.cast_zero, zero_mul, add_zero] at heq
  exact ⟨k, by exact_mod_cast heq.symm⟩

-- A common prime divides b times the derivative, while B is a square.
-- The discriminant identity then forces the prime to divide b.
lemma coprime_of_square {a b : ℤ} (hab : IsCoprime a b)
    (hs : ∃ k : ℤ, B a b = k^2) : IsCoprime (A a b) (B a b) := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra h
  obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let p := (q : ℤ)
  have hp : Prime p := Nat.prime_iff_prime_int.mp hq
  have hA : p ∣ A a b := Int.natCast_dvd.mpr hqa
  have hB : p ∣ B a b := Int.natCast_dvd.mpr hqb
  have hBs : p^2 ∣ B a b := by
    obtain ⟨k,hk⟩ := hs
    rw [hk] at hB ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hB) _
  let g := b*(3*a^2-1387*b^2)
  have hg : p ∣ g := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [show g^2 = b*(b*A a b + 2*a*B a b) by unfold A B g; ring]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hA _)
      (dvd_mul_of_dvd_right hB _)) _
  have hd : p*p ∣ 1829517077483*b^8 := by
    rw [← sq, show 1829517077483*b^8 =
        27*b*(272185*b^3+4*a*(1387*b^2-a^2))*B a b + 16*(3*a^2-5548*b^2)*g^2 by
          unfold B g; ring]
    exact dvd_add (dvd_mul_of_dvd_right hBs _) (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd hg 2) _)
  have hb := hp.dvd_of_dvd_pow (Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right
    disc_squarefree hd)
  have ha : p ∣ a := by
    apply hp.dvd_of_dvd_pow (n := 4)
    rw [show a^4 = A a b - b*(2774*a^2*b + 1923769*b^3 - 544370*a*b^2) by unfold A; ring]
    exact dvd_sub hA (dvd_mul_of_dvd_left hb _)
  exact hp.not_isUnit (hab.isUnit_of_dvd' ha hb)

lemma coprime {x y : ℚ} (h : E.Nonsingular x y) : IsCoprime (A x.num x.den) (B x.num x.den) :=
  coprime_of_square (SixEnergy.Denominator.copr x) (square_B h)

end SecondUnion.Dbl

noncomputable section
open WeierstrassCurve Affine Filter Topology Real
namespace SecondUnion.Dbl

def ab : E.Point → ℤ × ℤ
  | .zero => (1,0)
  | .some x _ _ => (x.num,x.den)

def step (p : ℤ × ℤ) := (A p.1 p.2, B p.1 p.2)
def size (p : ℤ × ℤ) := max |p.1| p.2

set_option maxHeartbeats 1000000 in
lemma pair_double (Q : E.Point) : ab (Q+Q) = step (ab Q) := by
  cases Q with
  | zero => change ab ((0 : E.Point)+0) = _; rw [zero_add]; rfl
  | some x y h =>
    have he := (equation_iff x y).mp h.1
    norm_num [E,W,WeierstrassCurve.map,toAffine] at he
    have hn : 2*y+1 ≠ 0 := by
      intro e
      apply Descent.noRoot x
      unfold Descent.cubic
      linear_combination (2*y+1)*e - 4*he
    have hy : y ≠ E.negY x y := by
      norm_num [negY,E,W,WeierstrassCurve.map,toAffine]
      intro e
      apply hn
      linarith
    have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
    have hb : (B x.num x.den : ℚ) = (x.den:ℚ)^4 * (2*y+1)^2 := by
      unfold B
      push_cast
      rw [← Rat.mul_den_eq_num x]
      linear_combination -4*(x.den:ℚ)^4*he
    have hp : 0 < B x.num x.den := by
      exact_mod_cast (show (0:ℚ) < B x.num x.den from hb.symm ▸ by positivity)
    have hc := Int.isCoprime_iff_gcd_eq_one.mp (coprime h)
    have hx : E.addX x x (E.slope x x y y) = (A x.num x.den : ℚ) / B x.num x.den := by
      rw [slope_of_Y_ne rfl hy, hb, addX]
      norm_num [negY,E,W,WeierstrassCurve.map,toAffine,A]
      rw [← Rat.mul_den_eq_num x, show y - (-y - 1) = 2*y+1 by ring]
      field_simp
      linear_combination -8*x*he
    rw [Point.add_some (fun e => hy e.2)]
    simp only [ab, step, hx, Rat.num_div_eq_of_coprime hp hc, Rat.den_div_eq_of_coprime hp hc]

set_option maxHeartbeats 600000 in
lemma upper (a b : ℤ) (hb : 0 ≤ b) :
    size (step (a,b)) ≤ 2^22 * size (a,b)^4 := by
  let m := max |a| b
  have ha : |a| ≤ m := le_max_left _ _
  have h : b ≤ m := le_max_right _ _
  have hm := hb.trans h
  change max |A a b| (B a b) ≤ 2^22*m^4
  apply max_le
  · unfold A
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_pow, abs_of_nonneg hb,
      abs_of_pos (by decide : (0:ℤ) < 544370), ← sq_abs a]
    calc
      _ ≤ (m^2 + 1387*m^2)^2 + 544370*m*m^3 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ m^4 by positivity]
  · unfold B
    calc
      _ ≤ b*(4*|a|^3 + 5548*|a| *b^2 + 272185*b^3) := by
        apply mul_le_mul_of_nonneg_left _ hb
        rcases le_total 0 a with h | h
        · rw [abs_of_nonneg h]; linarith [show 0 ≤ a*b^2 by positivity]
        · rw [abs_of_nonpos h]; linarith [show a^3 ≤ 0 by simpa [show (-a)^3 = -(a^3) by ring] using
            (show 0 ≤ (-a)^3 by have := neg_nonneg.mpr h; positivity)]
      _ ≤ m*(4*m^3 + 5548*m*m^2 + 272185*m^3) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ m^4 by positivity]

set_option maxHeartbeats 800000 in
lemma lower (a b : ℤ) (hb : 0 ≤ b) :
    size (a,b)^4 ≤ 40 * size (step (a,b)) := by
  change (max |a| b)^4 ≤ 40 * max |A a b| (B a b)
  have hA := (le_abs_self (A a b)).trans (le_max_left |A a b| (B a b))
  have hB := le_max_right |A a b| (B a b)
  conv_lhs at hA => unfold A
  conv_lhs at hB => unfold B
  rcases le_total a 0 with ha | ha
  · have hh : 544370*a*b^3 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by decide) ha)
        (by positivity)
    have ht := mul_nonneg (sq_nonneg a) (sq_nonneg b)
    have hu : 0 ≤ b^4 := by positivity
    have hv : 0 ≤ a^4 := by positivity
    rw [abs_of_nonpos ha]
    rcases max_choice (-a) b with e | e <;> rw [e] <;> linarith only [hA,hh,ht,hu,hv]
  rw [abs_of_nonneg ha]
  rcases le_total a (50*b) with h | h
  · have ht : max a b ≤ 50*b := max_le h (by linarith)
    have hv := mul_nonneg (sq_nonneg (a-22*b)) (show 0 ≤ (a+44*b)*b by positivity)
    linarith only [hB,hv,show 0 ≤ a*b^3 by positivity,show 0 ≤ b^4 by positivity,
      pow_le_pow_left₀ (le_max_of_le_left ha) ht 4]
  rw [max_eq_left (by linarith : b ≤ a)]
  rcases le_total a (71*b) with h' | h'
  · have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
      (show 0 ≤ a*b by positivity)
    linarith only [hB,ht,mul_le_mul_of_nonneg_right h' (show 0 ≤ a^3 by positivity),
      show 0 ≤ a*b^3 by positivity, show 0 ≤ b^4 by positivity]
  · have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 3) ha
    have hu := mul_le_mul_of_nonneg_right h' (show 0 ≤ a*b^2 by positivity)
    linarith only [hA,ht,hu,show 0 ≤ a*b^3 by positivity, show 0 ≤ b^4 by positivity,
      show 0 ≤ a^2*b^2 by positivity]

lemma pos (Q : E.Point) : 0 < size (ab Q) := by
  cases Q with
  | zero => decide
  | some x y _ => exact lt_of_lt_of_le (Int.natCast_pos.mpr x.den_pos) (le_max_right _ _)

abbrev naive (Q : E.Point) := SixEnergy.hx (E := W.map (Int.castRingHom ℚ)) Q

lemma naive_eq (Q : E.Point) : naive Q = log (size (ab Q)) := by
  cases Q with
  | zero =>
    rw [show naive .zero = 0 from SixEnergy.hx_zero]
    norm_num [ab,size]
  | some x y h =>
    rw [naive, SixEnergy.hx_eq, Point.naiveHeight_eq_logHeight₁, Rat.logHeight₁_eq_log_max]
    simp [Point.xRep, ab, size, Nat.cast_max]

lemma jump (Q : E.Point) :
    4*naive Q - 3.70 ≤ naive (Q+Q) ∧ naive (Q+Q) ≤ 4*naive Q + 15.6 := by
  have hb : 0 ≤ (ab Q).2 := by cases Q <;> simp [ab]
  have hlo : (size (ab Q) : ℝ)^4 ≤ 40 * (size (ab (Q+Q)) : ℝ) := by
    rw [pair_double]
    exact_mod_cast lower (ab Q).1 (ab Q).2 hb
  have hhi : (size (ab (Q+Q)) : ℝ) ≤ (2:ℝ)^22 * (size (ab Q) : ℝ)^4 := by
    rw [pair_double]
    exact_mod_cast upper (ab Q).1 (ab Q).2 hb
  have hq : (0:ℝ) < size (ab Q) := by exact_mod_cast pos Q
  have hd : (0:ℝ) < size (ab (Q+Q)) := by exact_mod_cast pos (Q+Q)
  have h := log_le_log (by positivity) hlo
  have h' := log_le_log hd hhi
  have h40 := log_le_log (by norm_num) (show (40:ℝ)^3 ≤ 2^16 by norm_num)
  rw [log_pow, log_mul (by norm_num) hd.ne'] at h
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at h'
  rw [log_pow,log_pow] at h40
  push_cast at h h' h40
  simp only [naive_eq]
  constructor <;> linarith [log_two_lt_d9]

lemma curve : (W.map (Int.castRingHom ℚ)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  norm_num [WeierstrassCurve.map_Δ, W, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma twice (Q : E.Point) : height (Q+Q) = 4*height Q := by
  let := curve
  have h (P T : E.Point) : height (P+T) + height (P-T) = 2*(height P+height T) :=
    SixEnergy.ht_law P T
  have e := h 0 0
  rw [zero_add,sub_zero] at e
  have e' := h Q Q
  rw [sub_self] at e'
  linarith

lemma bounds (Q : E.Point) :
    naive Q / 2 - 37/60 ≤ height Q ∧ height Q ≤ naive Q / 2 + 13/5 := by
  let := curve
  obtain ⟨K,hK⟩ := SixEnergy.converges (W.map (Int.castRingHom ℚ))
  have h (n : ℕ) :
      4^n * (naive Q - 37/30) + 37/30 ≤ naive ((2^n : ℕ) • Q) ∧
      naive ((2^n : ℕ) • Q) ≤ 4^n * (naive Q + 26/5) - 26/5 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (2 : ℕ),mul_smul,two_smul,pow_succ]
      have hj := jump ((2^n : ℕ) • Q)
      constructor <;> linarith only [ih.1,ih.2,hj.1,hj.2]
  constructor
  · refine ge_of_tendsto' (hK Q).1 fun n => ?_
    change _ ≤ naive ((2^n : ℕ) • Q) / (2*4^n)
    rw [le_div_iff₀ (by positivity)]
    linarith only [(h n).1]
  · refine le_of_tendsto' (hK Q).1 fun n => ?_
    change naive ((2^n : ℕ) • Q) / (2*4^n) ≤ _
    rw [div_le_iff₀ (by positivity)]
    linarith only [(h n).2]

def iter : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n+1, p => iter n (step p)

lemma bracket (Q : E.Point) (n : ℕ) :
    log (size (iter n (ab Q))) / 2 - 37/60 ≤ 4^n * height Q ∧
    4^n * height Q ≤ log (size (iter n (ab Q))) / 2 + 13/5 := by
  induction n generalizing Q with
  | zero => simpa only [iter,pow_zero,one_mul,naive_eq] using bounds Q
  | succ n ih =>
    have e := ih (Q+Q)
    rw [pair_double,twice,← mul_assoc,← pow_succ] at e
    exact e

end SecondUnion.Dbl
end

namespace SecondUnion.Dbl

-- For b at least five, the first doubling alone makes the raw height
-- large enough for the coarse lower bound to finish the argument.
lemma from_denominator (a b : ℤ) (hb : 5 ≤ b) : 2^26 ≤ size (step (a,b)) := by
  have hb' : 0 ≤ b := by omega
  have hb4 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 5) hb 4
  change 2^26 ≤ max |A a b| (B a b)
  rcases le_total a 0 with ha | ha
  · apply le_max_of_le_left
    refine le_trans ?_ (le_abs_self _)
    unfold A
    have ht := mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hb' 3)
    linarith only [ht,hb4,mul_nonneg (sq_nonneg a) (sq_nonneg b),show 0 ≤ a^4 by positivity]
  · apply le_max_of_le_right
    unfold B
    have hs := mul_nonneg (sq_nonneg (a-22*b)) (show 0 ≤ (a+44*b)*b by positivity)
    linarith only [hb4, hs, show 0 ≤ a*b^3 by positivity]

lemma next_size (Q : E.Point) : size (ab Q)^4 ≤ 40 * size (ab (Q+Q)) := by
  rw [pair_double]
  exact lower (ab Q).1 (ab Q).2 (by cases Q <;> simp [ab])

lemma twice_more (Q : E.Point) (hq : 2^26 ≤ size (ab Q)) :
    2^375 ≤ size (iter 2 (ab Q)) := by
  simp only [iter, ← pair_double]
  have h₁ : 2^98 ≤ size (ab (Q+Q)) := by
    linarith only [next_size Q, pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2^26) hq 4]
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 40)
  exact (show (40 : ℤ)*2^375 ≤ (2^98)^4 by decide +kernel).trans
    ((pow_le_pow_left₀ (by decide) h₁ 4).trans (next_size (Q+Q)))

-- The four remaining denominator rows work even without screening for
-- a square ordinate or a reduced fraction.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma short_rows : ∀ i : Fin 513, ∀ j : Fin 4,
    2^375 ≤ size (iter 3 ((i.val : ℤ)-256,(j.val : ℤ)+1)) := by
  decide +kernel

lemma small {x y : ℚ} (h : E.Nonsingular x y) (hm : size (x.num,x.den) < 257) :
    2^375 ≤ size (iter 3 (x.num,x.den)) := by
  by_cases hb : 5 ≤ (x.den : ℤ)
  · let Q := WeierstrassCurve.Affine.Point.some x y h
    change 2^375 ≤ size (iter 2 (step (ab Q)))
    rw [← pair_double]
    apply twice_more
    rw [pair_double]
    exact from_denominator _ _ hb
  change max |x.num| (x.den : ℤ) < 257 at hm
  have hx := abs_lt.mp (max_lt_iff.mp hm).1
  have hy := x.den_pos
  let i : Fin 513 := ⟨(x.num+256).toNat,by omega⟩
  let j : Fin 4 := ⟨x.den-1,by omega⟩
  have hi : (i.val : ℤ)-256 = x.num := by dsimp [i]; omega
  have hj : (j.val : ℤ)+1 = x.den := by dsimp [j]; omega
  simpa only [hi,hj] using short_rows i j

end SecondUnion.Dbl

noncomputable section
namespace SecondUnion.Saturation

-- Eight bits suffice above the cutoff. For smaller inputs use three doublings.
open Dbl in
theorem minimum (Q : E.Point) (hne : Q ≠ 0) : 2.02 ≤ height Q := by
  suffices h : ∃ n k : ℕ, 2^k ≤ Dbl.size (iter n (ab Q)) ∧
      2.02 * (4:ℝ)^n + 37/60 ≤ (k:ℝ)*0.69314718/2 by
    obtain ⟨n,k,hk,hle⟩ := h
    have hm : (2:ℝ)^k ≤ Dbl.size (iter n (ab Q)) := by exact_mod_cast hk
    have he := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at he
    have hl := mul_le_mul_of_nonneg_left
      (show 0.69314718 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (show (0:ℝ) ≤ k by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^n by positivity)
    linarith only [he,hl,hle,(bracket Q n).1]
  by_cases hm : Dbl.size (ab Q) < 257
  · refine ⟨3,375,?_,by norm_num⟩
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y h => exact small h hm
  · exact ⟨0,8,show 2^8 ≤ Dbl.size (ab Q) by omega,by norm_num⟩

end SecondUnion.Saturation
end
