import Conjectures.Goldbach.Ogp14FirstUnion13.Part2Rank
import Conjectures.Goldbach.Ogp14FirstUnion13.Part6Lattice
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T42

noncomputable section
namespace FirstUnion

def height (Q : E.Point) : ℝ := SixEnergy.ht (E := W.map (Int.castRingHom ℚ)) Q

def gram (P : Fin 6 → E.Point) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (height (P i + P j) - height (P i) - height (P j)) / 2

def regulator (P : Fin 6 → E.Point) : ℝ :=
  LinearMap.det (Matrix.toLin' (gram P))

lemma regulator_eq (P : Fin 6 → E.Point) : regulator P = (gram P).det :=
  LinearMap.det_toLin' (gram P)

end FirstUnion
end

namespace FirstUnion.Dbl

def A (a b : ℤ) := (a^2+277*b^2)^2 - 36530*a*b^3
def B (a b : ℤ) := b*(4*a^3 - 1108*a*b^2 + 18265*b^3)

lemma disc_prime : Prime (7647224363 : ℤ) := by
  suffices h : Nat.Prime 7647224363 from Nat.prime_iff_prime_int.mp h
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2,10427,366703] },
    .lucas { root := 2, primeFactors := [2,13,401] },
    .lucas { root := 3, primeFactors := [2,3,7,8731] },
    .lucas { root := 2, primeFactors := [2,3,5,97] }])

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
  let g := b*(3*a^2-277*b^2)
  have hg : p ∣ g := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [show g^2 = b*(b*A a b + 2*a*B a b) by unfold A B g; ring]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hA _)
      (dvd_mul_of_dvd_right hB _)) _
  have hd : p*p ∣ 7647224363*b^8 := by
    rw [← sq, show 7647224363*b^8 =
        27*b*(18265*b^3+4*a*(277*b^2-a^2))*B a b + 16*(3*a^2-1108*b^2)*g^2 by
          unfold B g; ring]
    exact dvd_add (dvd_mul_of_dvd_right hBs _) (dvd_mul_of_dvd_right
      (pow_dvd_pow_of_dvd hg 2) _)
  have hb := hp.dvd_of_dvd_pow (Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right
    disc_prime.squarefree hd)
  have ha : p ∣ a := by
    apply hp.dvd_of_dvd_pow (n := 4)
    rw [show a^4 = A a b - b*(554*a^2*b + 76729*b^3 - 36530*a*b^2) by unfold A; ring]
    exact dvd_sub hA (dvd_mul_of_dvd_left hb _)
  exact hp.not_isUnit (hab.isUnit_of_dvd' ha hb)

lemma coprime {x y : ℚ} (h : E.Nonsingular x y) : IsCoprime (A x.num x.den) (B x.num x.den) :=
  coprime_of_square (SixEnergy.Denominator.copr x) (square_B h)

end FirstUnion.Dbl

noncomputable section
open WeierstrassCurve Affine Filter Topology Real
namespace FirstUnion.Dbl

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
    size (step (a,b)) ≤ 2^17 * size (a,b)^4 := by
  let m := max |a| b
  have ha : |a| ≤ m := le_max_left _ _
  have h : b ≤ m := le_max_right _ _
  have hm := hb.trans h
  change max |A a b| (B a b) ≤ 2^17*m^4
  apply max_le
  · unfold A
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_pow, abs_of_nonneg hb,
      abs_of_pos (by decide : (0:ℤ) < 36530), ← sq_abs a]
    calc
      _ ≤ (m^2 + 277*m^2)^2 + 36530*m*m^3 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ m^4 by positivity]
  · unfold B
    calc
      _ ≤ b*(4*|a|^3 + 1108*|a| *b^2 + 18265*b^3) := by
        apply mul_le_mul_of_nonneg_left _ hb
        rcases le_total 0 a with h | h
        · rw [abs_of_nonneg h]; linarith [show 0 ≤ a*b^2 by positivity]
        · rw [abs_of_nonpos h]; linarith [show a^3 ≤ 0 by simpa [show (-a)^3 = -(a^3) by ring] using
            (show 0 ≤ (-a)^3 by have := neg_nonneg.mpr h; positivity)]
      _ ≤ m*(4*m^3 + 1108*m*m^2 + 18265*m^3) := by gcongr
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
  · have hh : 36530*a*b^3 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by decide) ha)
        (by positivity)
    have ht := mul_nonneg (sq_nonneg a) (sq_nonneg b)
    have hu : 0 ≤ b^4 := by positivity
    have hv : 0 ≤ a^4 := by positivity
    rw [abs_of_nonpos ha]
    rcases max_choice (-a) b with e | e <;> rw [e] <;> linarith only [hA,hh,ht,hu,hv]
  rw [abs_of_nonneg ha]
  rcases le_total a (20*b) with h | h
  · have ht : max a b ≤ 20*b := max_le h (by linarith)
    have hv := mul_nonneg (sq_nonneg (a-10*b)) (show 0 ≤ (a+20*b)*b by positivity)
    linarith only [hB,hv,show 0 ≤ a*b^3 by positivity,show 0 ≤ b^4 by positivity,
      pow_le_pow_left₀ (le_max_of_le_left ha) ht 4]
  rw [max_eq_left (by linarith : b ≤ a)]
  rcases le_total a (40*b) with h' | h'
  · have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
      (show 0 ≤ a*b by positivity)
    linarith only [hB,ht,mul_le_mul_of_nonneg_right h' (show 0 ≤ a^3 by positivity),
      show 0 ≤ a*b^3 by positivity, show 0 ≤ b^4 by positivity]
  · have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 3) ha
    linarith only [hA,ht,show 0 ≤ a*b^3 by positivity, show 0 ≤ b^4 by positivity,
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
    4*naive Q - 3.70 ≤ naive (Q+Q) ∧ naive (Q+Q) ≤ 4*naive Q + 12 := by
  have hb : 0 ≤ (ab Q).2 := by cases Q <;> simp [ab]
  have hlo : (size (ab Q) : ℝ)^4 ≤ 40 * (size (ab (Q+Q)) : ℝ) := by
    rw [pair_double]
    exact_mod_cast lower (ab Q).1 (ab Q).2 hb
  have hhi : (size (ab (Q+Q)) : ℝ) ≤ (2:ℝ)^17 * (size (ab Q) : ℝ)^4 := by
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
    naive Q / 2 - 37/60 ≤ height Q ∧ height Q ≤ naive Q / 2 + 2 := by
  let := curve
  obtain ⟨K,hK⟩ := SixEnergy.converges (W.map (Int.castRingHom ℚ))
  have h (n : ℕ) :
      4^n * (naive Q - 37/30) + 37/30 ≤ naive ((2^n : ℕ) • Q) ∧
      naive ((2^n : ℕ) • Q) ≤ 4^n * (naive Q + 4) - 4 := by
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
    4^n * height Q ≤ log (size (iter n (ab Q))) / 2 + 2 := by
  induction n generalizing Q with
  | zero => simpa only [iter,pow_zero,one_mul,naive_eq] using bounds Q
  | succ n ih =>
    have e := ih (Q+Q)
    rw [pair_double,twice,← mul_assoc,← pow_succ] at e
    exact e

end FirstUnion.Dbl
end

namespace FirstUnion.Dbl

-- For b at least four, the first doubling alone makes the raw height
-- large enough for the coarse lower bound to finish the argument.
lemma from_denominator (a b : ℤ) (hb : 4 ≤ b) : 2^21 ≤ size (step (a,b)) := by
  have hb' : 0 ≤ b := by omega
  have hb4 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) hb 4
  change 2^21 ≤ max |A a b| (B a b)
  rcases le_total a 0 with ha | ha
  · apply le_max_of_le_left
    refine le_trans ?_ (le_abs_self _)
    unfold A
    have ht := mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hb' 3)
    linarith only [ht,hb4,mul_nonneg (sq_nonneg a) (sq_nonneg b),show 0 ≤ a^4 by positivity]
  · apply le_max_of_le_right
    unfold B
    have hs := mul_nonneg (sq_nonneg (a-10*b)) (show 0 ≤ (a+20*b)*b by positivity)
    linarith only [hb4, hs, show 0 ≤ a*b^3 by positivity]

lemma next_size (Q : E.Point) : size (ab Q)^4 ≤ 40 * size (ab (Q+Q)) := by
  rw [pair_double]
  exact lower (ab Q).1 (ab Q).2 (by cases Q <;> simp [ab])

lemma twice_more (Q : E.Point) (hq : 2^21 ≤ size (ab Q)) :
    2^290 ≤ size (iter 2 (ab Q)) := by
  simp only [iter, ← pair_double]
  have h₁ : 2^78 ≤ size (ab (Q+Q)) := by
    linarith only [next_size Q, pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2^21) hq 4]
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 40)
  exact (show (40 : ℤ)*2^290 ≤ (2^78)^4 by decide +kernel).trans
    ((pow_le_pow_left₀ (by decide) h₁ 4).trans (next_size (Q+Q)))

-- The three remaining denominator rows work even without screening for
-- a square ordinate or a reduced fraction.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma short_rows : ∀ i : Fin 129, ∀ j : Fin 3,
    2^290 ≤ size (iter 3 ((i.val : ℤ)-64,(j.val : ℤ)+1)) := by
  decide +kernel

lemma small {x y : ℚ} (h : E.Nonsingular x y) (hm : size (x.num,x.den) < 65) :
    2^290 ≤ size (iter 3 (x.num,x.den)) := by
  by_cases hb : 4 ≤ (x.den : ℤ)
  · let Q := WeierstrassCurve.Affine.Point.some x y h
    change 2^290 ≤ size (iter 2 (step (ab Q)))
    rw [← pair_double]
    apply twice_more
    rw [pair_double]
    exact from_denominator _ _ hb
  change max |x.num| (x.den : ℤ) < 65 at hm
  have hx := abs_lt.mp (max_lt_iff.mp hm).1
  have hy := x.den_pos
  let i : Fin 129 := ⟨(x.num+64).toNat,by omega⟩
  let j : Fin 3 := ⟨x.den-1,by omega⟩
  have hi : (i.val : ℤ)-64 = x.num := by dsimp [i]; omega
  have hj : (j.val : ℤ)+1 = x.den := by dsimp [j]; omega
  simpa only [hi,hj] using short_rows i j

end FirstUnion.Dbl

noncomputable section
namespace FirstUnion.Dbl
open Matrix Real WeierstrassCurve Affine

abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ

-- Rounded inverse Cholesky factor of the estimated Gram matrix, scaled by 100.
def T : Mat :=
  !![75,0,0,0,0,0; -17,80,0,0,0,0; -37,58,100,0,0,0;
     -1,-31,7,84,0,0; -1,15,67,41,100,0; -50,-26,2,59,71,123]

lemma detT : T.det = 619920000000 := by
  have hl : T.IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  rw [det_of_isLowerTriangular T hl]
  norm_num [Fin.prod_univ_succ,T]

lemma det_trace (M : Mat) (hm : M.PosSemidef) :
    M.det ≤ (M.trace / 6)^6 := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1)
    hm.isHermitian.eigenvalues (fun _ _ => le_rfl.trans zero_le_one)
      (by simp) (fun i _ => hm.eigenvalues_nonneg i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hd : M.det = ∏ i, hm.isHermitian.eigenvalues i := hm.isHermitian.det_eq_prod_eigenvalues
  have ht : M.trace = ∑ i, hm.isHermitian.eigenvalues i := hm.isHermitian.trace_eq_sum_eigenvalues
  rw [← hd, ← ht] at h
  have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hm.det_nonneg _) h 6
  rw [Real.rpow_inv_natCast_pow hm.det_nonneg (by decide : (6:ℕ) ≠ 0)] at h6
  simpa using h6

lemma scalar_bound (z : ℝ)
    (h : 619920000000 * z * 619920000000 ≤ (60000/6)^6) : z < 2.74 := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 619920000000 by norm_num)
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 619920000000 by norm_num)
  exact h.trans_lt (by norm_num)

lemma det_bound (M : Mat) (hm : M.PosSemidef) (ht : (T * M * Tᴴ).trace ≤ 60000) :
    619920000000 * M.det * 619920000000 ≤ (60000/6)^6 := by
  have hp := hm.mul_mul_conjTranspose_same T
  have h := (det_trace _ hp).trans (pow_le_pow_left₀
    (div_nonneg hp.trace_nonneg (by norm_num)) (div_le_div_of_nonneg_right ht
      (show (0:ℝ) ≤ 6 by norm_num)) 6)
  rw [det_mul, det_mul, det_conjTranspose, star_trivial, detT] at h
  exact h

def interval (Q : E.Point) (k : ℕ) : Prop :=
  k * 0.69314718 / 2 - 37/60 ≤ 1024*height Q ∧
  1024*height Q ≤ ((k:ℝ)+1) * 0.69314719 / 2 + 2

def checkBits (x : ℚ) (k : ℕ) : Bool :=
  let m := size (iter 5 (x.num,(x.den:ℤ)))
  decide (2^k ≤ m ∧ m ≤ 2^(k+1))

lemma given_x (Q : E.Point) (x : ℚ) (hx : ab Q = (x.num,(x.den:ℤ)))
    (k : ℕ) (hk : checkBits x k) : interval Q k := by
  let m := size (iter 5 (ab Q))
  have hc : 2^k ≤ m ∧ m ≤ 2^(k+1) := by
    unfold m
    rw [hx]
    exact of_decide_eq_true hk
  have hlo : (2:ℝ)^k ≤ m := by exact_mod_cast hc.1
  have hhi : (m:ℝ) ≤ 2^(k+1) := by exact_mod_cast hc.2
  have h1 := log_le_log (by positivity) hlo
  have h2 := log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
  rw [log_pow] at h1 h2
  push_cast at h2
  have hb : log (m:ℝ) / 2 - 37/60 ≤ 4^5 * height Q ∧
      4^5 * height Q ≤ log (m:ℝ) / 2 + 2 := bracket Q 5
  have hl := mul_le_mul_of_nonneg_left (show 0.69314718 ≤ log 2 by linarith [log_two_gt_d9])
    (show (0:ℝ) ≤ k by positivity)
  have hu := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.69314719 by linarith [log_two_lt_d9])
    (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
  constructor <;> linarith only [hl,hu,h1,h2,hb.1,hb.2]

def sumX (i j : Fin 6) : ℚ :=
  (((xy i).2 - (xy j).2) / ((xy i).1 - (xy j).1))^2 - (xy i).1 - (xy j).1

lemma given_point {P : Fin 6 → E.Point} (hP : coords P) (i : Fin 6) (k : ℕ)
    (hk : checkBits (xy i).1 k) : interval (P i) k := by
  obtain ⟨h,e⟩ := hP i
  exact given_x _ _ (by rw [e]; rfl) k hk

lemma given_sum {P : Fin 6 → E.Point} (hP : coords P) (i j : Fin 6) (k : ℕ)
    (hne : (xy i).1 ≠ (xy j).1) (hk : checkBits (sumX i j) k) :
    interval (P i + P j) k := by
  obtain ⟨h,e⟩ := hP i
  obtain ⟨h',e'⟩ := hP j
  apply given_x _ _ _ k hk
  rw [e,e',Point.add_some (fun t => hne t.1)]
  simp only [ab,slope_of_X_ne hne, addX]
  norm_num [E,W,WeierstrassCurve.map,toAffine,sumX]


-- Trace expansion, with the 21 independent entries grouped by height.
def U : Mat :=
  !![9785,-2190,-3874,-3075,-3650,-6150;
     -2190,11626,6536,-3523,-346,-3198;
     -3874,6536,14542,3453,6842,246;
     -3075,-3523,3453,12218,8289,7257;
     -3650,-346,6842,8289,15041,8733;
     -6150,-3198,246,7257,8733,15129]

set_option maxHeartbeats 2000000 in
lemma factor : Tᴴ * T = U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_succ, T, U]

-- Contract with the positive matrix Tᴴ T before applying scalar interval bounds.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma trace_formula (P : Fin 6 → E.Point) : (T * gram P * Tᴴ).trace =
    28724*height (P 0) + 14347*height (P 1) + 1339*height (P 2)
    - 183*height (P 3) - 4827*height (P 4) + 8241*height (P 5)
    - 2190*height (P 0 + P 1) - 3874*height (P 0 + P 2) - 3075*height (P 0 + P 3)
    - 3650*height (P 0 + P 4) - 6150*height (P 0 + P 5) + 6536*height (P 1 + P 2)
    - 3523*height (P 1 + P 3) - 346*height (P 1 + P 4) - 3198*height (P 1 + P 5)
    + 3453*height (P 2 + P 3) + 6842*height (P 2 + P 4) + 246*height (P 2 + P 5)
    + 8289*height (P 3 + P 4) + 7257*height (P 3 + P 5) + 8733*height (P 4 + P 5) := by
  rw [trace_mul_cycle, factor]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  norm_num [U]
  simp only [gram, of_apply, twice]
  rw [add_comm (P 1) (P 0)]
  rw [add_comm (P 2) (P 0)]
  rw [add_comm (P 3) (P 0)]
  rw [add_comm (P 4) (P 0)]
  rw [add_comm (P 5) (P 0)]
  rw [add_comm (P 2) (P 1)]
  rw [add_comm (P 3) (P 1)]
  rw [add_comm (P 4) (P 1)]
  rw [add_comm (P 5) (P 1)]
  rw [add_comm (P 3) (P 2)]
  rw [add_comm (P 4) (P 2)]
  rw [add_comm (P 5) (P 2)]
  rw [add_comm (P 4) (P 3)]
  rw [add_comm (P 5) (P 3)]
  rw [add_comm (P 5) (P 4)]
  ring

-- Each exponent gives the lower endpoint of a dyadic interval after five doublings.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma trace_bound (P : Fin 6 → E.Point) (hP : coords P) :
    (T * gram P * Tᴴ).trace ≤ 60000 := by
  rw [trace_formula]
  have h00 := (given_point hP 0 5204 (by decide +kernel)).2
  have h11 := (given_point hP 1 4793 (by decide +kernel)).2
  have h22 := (given_point hP 2 4740 (by decide +kernel)).2
  have h33 := (given_point hP 3 4992 (by decide +kernel)).1
  have h44 := (given_point hP 4 5071 (by decide +kernel)).1
  have h55 := (given_point hP 5 5111 (by decide +kernel)).2
  have h01 := (given_sum hP 0 1 12201 (by decide) (by decide +kernel)).1
  have h02 := (given_sum hP 0 2 12491 (by decide) (by decide +kernel)).1
  have h03 := (given_sum hP 0 3 10902 (by decide) (by decide +kernel)).1
  have h04 := (given_sum hP 0 4 8026 (by decide) (by decide +kernel)).1
  have h05 := (given_sum hP 0 5 15904 (by decide) (by decide +kernel)).1
  have h12 := (given_sum hP 1 2 4845 (by decide) (by decide +kernel)).2
  have h13 := (given_sum hP 1 3 13716 (by decide) (by decide +kernel)).1
  have h14 := (given_sum hP 1 4 9952 (by decide) (by decide +kernel)).1
  have h15 := (given_sum hP 1 5 10953 (by decide) (by decide +kernel)).1
  have h23 := (given_sum hP 2 3 7264 (by decide) (by decide +kernel)).2
  have h24 := (given_sum hP 2 4 5222 (by decide) (by decide +kernel)).2
  have h25 := (given_sum hP 2 5 13593 (by decide) (by decide +kernel)).2
  have h34 := (given_sum hP 3 4 7045 (by decide) (by decide +kernel)).2
  have h35 := (given_sum hP 3 5 8225 (by decide) (by decide +kernel)).2
  have h45 := (given_sum hP 4 5 4943 (by decide) (by decide +kernel)).2
  push_cast at h00 h11 h22 h33 h44 h55 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  linarith only [h00, h11, h22, h33, h44, h55, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

end FirstUnion.Dbl
end

noncomputable section
open Matrix MeasureTheory Finset Module Filter Topology
open scoped MatrixOrder
namespace FirstUnion
namespace Saturation

theorem parallelogram (P Q : E.Point) :
    height (P+Q) + height (P-Q) = 2 * (height P + height Q) := by
  let := Dbl.curve
  exact SixEnergy.ht_law P Q

theorem ht_zero : height 0 = 0 := by
  have h := parallelogram 0 0
  rw [zero_add,sub_zero] at h
  linarith

def pair (P : E.Point) : E.Point →+ ℝ where
  toFun Q := (height (P + Q) - height P - height Q) / 2
  map_zero' := by rw [add_zero, ht_zero]; ring
  map_add' Q R := by
    have h₁ := parallelogram (P + Q) R
    have h₂ := parallelogram (P + R) Q
    have h₃ := parallelogram P (Q - R)
    rw [add_assoc, add_sub_assoc] at h₁
    rw [add_assoc, add_comm R Q, show P + R - Q = P - (Q - R) by abel] at h₂
    linarith only [h₁,h₂,h₃,parallelogram Q R]

lemma pair_comm (P Q : E.Point) : pair P Q = pair Q P := by
  change (height (P + Q) - height P - height Q) / 2 =
    (height (Q + P) - height Q - height P) / 2
  rw [add_comm P Q]; ring

lemma pair_self (P : E.Point) : pair P P = height P := by
  have h := parallelogram P P
  rw [sub_self, ht_zero] at h
  change (height (P + P) - height P - height P) / 2 = _
  linarith

lemma height_smul (P : E.Point) (l : ℕ) : height (l • P) = (l : ℝ)^2 * height P := by
  rw [← pair_self, map_nsmul, pair_comm, map_nsmul, pair_self, nsmul_eq_mul, nsmul_eq_mul]
  ring

abbrev V := Fin 6 → ℝ
abbrev Z := Fin 6 → ℤ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ
def vec (a : Z) : V := fun i => a i

lemma gram_sum (P : Fin 6 → E.Point) (a : Z) :
    vec a ⬝ᵥ (gram P *ᵥ vec a) = height (∑ i, a i • P i) := by
  rw [← pair_self, map_sum]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, pair_comm, map_sum]
  congr 1
  change ∑ j, gram P i j * (a j : ℝ) = _
  simp only [map_zsmul, zsmul_eq_mul]
  refine sum_congr rfl fun j _ => mul_comm _ _

lemma height_nonnegative (Q : E.Point) : 0 ≤ height Q := by
  let := Dbl.curve
  obtain ⟨K,h⟩ := SixEnergy.converges (W.map (Int.castRingHom ℚ))
  refine ge_of_tendsto' (h Q).1 fun n => div_nonneg ?_ (by positivity)
  apply Real.sSup_nonneg
  rintro _ ⟨x,y,he,_,rfl⟩
  exact Real.log_nonneg (le_max_of_le_right (by exact_mod_cast x.den_pos))

-- Clear the denominators on rational vectors and use density for the real form.
lemma psd_of_z (A : Mat) (hs : A.IsHermitian)
    (hz : ∀ z : Z, 0 ≤ vec z ⬝ᵥ (A *ᵥ vec z)) : A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hs,fun x => ?_⟩
  simp only [star_trivial]
  have hd : DenseRange (fun y : Fin 6 → ℚ => fun i => (y i : ℝ)) :=
    DenseRange.piMap (X := fun _ => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
  refine hd.induction_on (p := fun v => 0 ≤ v ⬝ᵥ (A *ᵥ v)) x
    (isClosed_le continuous_const ?_) ?_
  · simp only [mulVec,dotProduct]
    fun_prop
  intro y
  let D := ∏ i, (y i).den
  have hD : 0 < D := prod_pos fun i _ => (y i).den_pos
  have h (i : Fin 6) : ∃ a : ℤ, (D : ℝ) * (y i : ℝ) = a := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun j => (y j).den) (mem_univ i)
    refine ⟨k * (y i).num,?_⟩
    have hi : ((y i).den : ℝ) * (y i : ℝ) = (y i).num := by
      exact_mod_cast (y i).den_mul_eq_num
    unfold D
    rw [hk]
    push_cast
    rw [← hi]
    ring
  choose z hz' using h
  have he : vec z = (D : ℝ) • (fun i => (y i : ℝ)) := funext fun i => (hz' i).symm
  have hb := hz z
  rw [he, mulVec_smul, smul_dotProduct, dotProduct_smul,smul_eq_mul,smul_eq_mul] at hb
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hb hp) hp

end Saturation
open Saturation in
theorem gram_psd (P : Fin 6 → E.Point) : (gram P).PosSemidef := by
  refine psd_of_z _ ?_ (fun z => by rw [gram_sum]; exact height_nonnegative _)
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  exact pair_comm _ _

namespace Saturation
open Metric WithLp
abbrev Euclid := EuclideanSpace ℝ (Fin 6)

-- Pull the open Euclidean ball back to the standard integer lattice.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma minkowski (A : Mat) (hA : A.det ≠ 0)
    (hn : ∀ z : Z, z ≠ 0 → 1.45 ≤ (A *ᵥ vec z) ⬝ᵥ (A *ᵥ vec z)) :
    Real.pi^3 * 1.45^3 ≤ 384 * |A.det| := by
  let S := ball (0 : Euclid) (Real.sqrt 1.45)
  let T := (@toLp 2 V) ⁻¹' S
  let U := (Matrix.toLin' A) ⁻¹' T
  let b := Pi.basisFun ℝ (Fin 6)
  have hvol : volume U ≤ volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ V := by
    by_contra! hc
    have hs : ∀ x ∈ U, -x ∈ U := by
      intro x hx
      simpa [U,T,S,mem_ball,mulVec_neg] using hx
    have hv : Convex ℝ U :=
      ((convex_ball (0 : Euclid) (Real.sqrt 1.45)).linear_preimage
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => ℝ)).symm.toLinearMap).linear_preimage _
    have : Countable (Submodule.span ℤ (Set.range ⇑b)).toAddSubgroup :=
      inferInstanceAs (Countable (Submodule.span ℤ (Set.range ⇑b)))
    obtain ⟨⟨x,hx⟩,h0,hu⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume) hs hv hc
    change x ∈ Submodule.span ℤ (Set.range ⇑b) at hx
    rw [Basis.mem_span_iff_repr_mem] at hx
    simp only [b,Pi.basisFun_repr,Set.mem_range,algebraMap_int_eq, Int.coe_castRingHom] at hx
    choose z hz using hx
    have he : vec z = x := funext hz
    have hz0 : z ≠ 0 := by
      intro h
      apply h0
      apply Subtype.ext
      change x = 0
      rw [← he,h]
      funext i
      simp [vec]
    have hn' := hn z hz0
    rw [he] at hn'
    change (toLp 2 (A *ᵥ x) : Euclid) ∈ S at hu
    unfold S at hu
    rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _),
      EuclideanSpace.norm_sq_eq] at hu
    simp only [Real.norm_eq_abs, sq_abs] at hu
    simp only [sq] at hu
    exact hn'.not_gt hu
  have hdim : finrank ℝ Euclid = 2 * 3 := by simp [Euclid]
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  unfold U T S at hvol
  rw [volume.addHaar_preimage_linearMap hdet, LinearMap.det_toLin',
    (PiLp.volume_preserving_toLp _).measure_preimage measurableSet_ball.nullMeasurableSet,
    InnerProductSpace.volume_ball_of_dim_even hdim, hdim, hF,
    show finrank ℝ V = 6 by simp [V]] at hvol
  apply ENNReal.toReal_mono (by finiteness) at hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (abs_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal
    (by positivity), pow_mul, Real.sq_sqrt (by norm_num),abs_inv] at hvol
  norm_num [Nat.factorial] at hvol
  have ha := abs_pos.mpr hA
  field_simp at hvol
  linarith

lemma sqrt_identity (A : Mat) (hA : A.PosSemidef) (x : V) :
    (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have hs : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.isSymm
  conv_lhs => lhs; rw [← vecMul_transpose,hs]
  rw [← dotProduct_mulVec, mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.nonneg]

-- Perturb the form by tI before taking a square root. The limit as t tends
-- to zero also handles a possibly singular real Gram matrix.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma minkowski_psd (G M : Mat) (hG : G.PosSemidef) (hM : M.det ≠ 0)
    (hn : ∀ z : Z, z ≠ 0 → 1.45 ≤ (M *ᵥ vec z) ⬝ᵥ (G *ᵥ (M *ᵥ vec z))) :
    Real.pi^3 * 1.45^3 ≤ 384 * (Real.sqrt G.det * |M.det|) := by
  let F (t : ℝ) := G + t • (1 : Mat)
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hFd : Continuous (fun t => (F t).det) := hF.matrix_det
  have hc : Continuous (fun t => 384 * (Real.sqrt (F t).det * |M.det|)) := by
    apply Continuous.mul continuous_const
    apply Continuous.mul _ continuous_const
    exact Real.continuous_sqrt.comp hFd
  have he : F 0 = G := by simp [F]
  conv_rhs => rw [← he]
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hc.tendsto 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hf : (F t).PosDef := Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul ht)
  have hd : (CFC.sqrt (F t)).det = Real.sqrt (F t).det := by
    rw [hf.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hf.det_pos.le]
    rfl
  have hdet : (CFC.sqrt (F t) * M).det ≠ 0 := by
    rw [det_mul,hd]
    exact mul_ne_zero (Real.sqrt_pos.mpr hf.det_pos).ne' hM
  have hk := minkowski _ hdet
  rw [det_mul,hd,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  refine hk fun z hz => (hn z hz).trans ?_
  rw [← mulVec_mulVec,sqrt_identity _ hf.posSemidef]
  unfold F
  rw [add_mulVec,dotProduct_add]
  apply le_add_of_nonneg_right
  have hpos := ((Matrix.PosSemidef.one (n := Fin 6) (R := ℝ)).smul ht.le).dotProduct_mulVec_nonneg
    (M *ᵥ vec z)
  simpa only [star_trivial] using hpos

lemma normalized (P : Fin 6 → E.Point) (l : ℕ) (hl : l.Prime)
    (a : Z) (Q : E.Point) (ha : (∑ i, a i • P i) = l • Q)
    (j : Fin 6) (hj : ¬ (l : ℤ) ∣ a j) :
    ∃ b : Z, ∃ R : E.Point, b j = 1 ∧ (∑ i, b i • P i) = l • R := by
  obtain ⟨u,v,huv⟩ := (Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.mpr hj
  refine ⟨fun i => (if i = j then u * l else 0) + v * a i, u • P j + v • Q,
    by simpa using huv,?_⟩
  simp only [add_zsmul, sum_add_distrib, ite_smul, zero_zsmul, sum_ite_eq', mem_univ,
    ite_true, mul_smul, ← Finset.smul_sum, ha, nsmul_add, natCast_zsmul]
  simp only [← natCast_zsmul]
  rw [smul_comm u (l : ℤ), smul_comm v (l : ℤ)]

-- Bézout gives b j = 1. Replacing the j-th basis vector by b/l
-- decreases the covolume by l, with multiples represented by cleared.
def overMatrix (j : Fin 6) (b : Z) (l : ℕ) : Mat :=
  (1 : Mat).updateCol j (fun i => b i / (l : ℝ))

lemma det_overMatrix (j : Fin 6) (b : Z) (hb : b j = 1) (l : ℕ) :
    (overMatrix j b l).det = (l : ℝ)⁻¹ := by
  let c : V := fun i => b i / (l : ℝ)
  have hc : (fun k => ∑ i, c i • (1 : Mat) k i) = c := by
    funext k
    simp [Matrix.one_apply]
  have hd := det_updateCol_sum (1 : Mat) j c
  rw [hc,det_one,smul_eq_mul,mul_one] at hd
  exact hd.trans (by simp [c,hb])

def omitIndex (j : Fin 6) (z : Z) : Z := fun i => if i = j then 0 else z i
def cleared (j : Fin 6) (b : Z) (l : ℕ) (z : Z) : Z :=
  fun i => l * omitIndex j z i + z j * b i

lemma vec_cleared (j : Fin 6) (b : Z) (l : ℕ) (hl : 0 < l) (z : Z) :
    vec (cleared j b l z) = (l : ℝ) • (overMatrix j b l *ᵥ vec z) := by
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  funext i
  simp only [vec, cleared, omitIndex, Pi.smul_apply,smul_eq_mul, mulVec, dotProduct, overMatrix]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have h : (∑ k ∈ univ.erase j, (1 : Mat).updateCol j (fun i => b i / (l : ℝ)) i k * (z k : ℝ)) =
      ∑ k ∈ univ.erase j, (1 : Mat) i k * (z k : ℝ) :=
    sum_congr rfl fun k hk => by rw [updateCol_apply, ite_eq_right (mem_erase.mp hk).1]
  rw [h, updateCol_apply, ite_eq_left rfl]
  simp only [Matrix.one_apply, ite_mul,one_mul,zero_mul,sum_ite_eq,mem_erase,mem_univ,and_true]
  by_cases he : i = j <;> simp [he] <;> field_simp

lemma cleared_ne (j : Fin 6) (b : Z) (hb : b j = 1) (l : ℕ) (hl : 0 < l)
    (z : Z) (hz : z ≠ 0) : cleared j b l z ≠ 0 := by
  intro h
  have hj : z j = 0 := by simpa [cleared,omitIndex,hb] using congrFun h j
  apply hz
  funext i
  by_cases he : i = j
  · simpa [he] using hj
  · simpa [cleared,omitIndex,hj,he,hl.ne'] using congrFun h i

lemma over_min (P : Fin 6 → E.Point) (hi : Independent P)
    (hmin : ∀ Q : E.Point, Q ≠ 0 → 1.45 ≤ height Q)
    (l : ℕ) (hl : 0 < l) (b : Z) (R : E.Point)
    (hR : (∑ i, b i • P i) = l • R) (j : Fin 6) (hb : b j = 1)
    (z : Z) (hz : z ≠ 0) :
    1.45 ≤ (overMatrix j b l *ᵥ vec z) ⬝ᵥ (gram P *ᵥ (overMatrix j b l *ᵥ vec z)) := by
  let T := (∑ i, omitIndex j z i • P i) + z j • R
  have he : (∑ i, cleared j b l z i • P i) = l • T := by
    simp only [cleared,add_zsmul,sum_add_distrib,mul_smul,← Finset.smul_sum,
      hR,natCast_zsmul,T,nsmul_add]
    simp only [← natCast_zsmul]
    rw [smul_comm (z j) (l : ℤ)]
  have ht : T ≠ 0 := by
    intro h
    rw [h,nsmul_zero] at he
    exact cleared_ne j b hb l hl z hz (funext (hi _ he))
  have hq := gram_sum P (cleared j b l z)
  rw [he, height_smul, vec_cleared j b l hl z, mulVec_smul, smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at hq
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  exact (hmin T ht).trans_eq (mul_left_cancel₀ (pow_ne_zero 2 hp.ne') hq.symm)

theorem packing (P : Fin 6 → E.Point) (hi : Independent P)
    (hmin : ∀ Q : E.Point, Q ≠ 0 → 1.45 ≤ height Q)
    (l : ℕ) (hl : l.Prime) (a : Fin 6 → ℤ) (Q : E.Point)
    (ha : (∑ i, a i • P i) = l • Q) (j : Fin 6) (hj : ¬ (l : ℤ) ∣ a j) :
    (l : ℝ) * Real.pi^3 * 1.45^3 ≤ 384 * Real.sqrt (regulator P) := by
  obtain ⟨b,R,hb,hR⟩ := normalized P l hl a Q ha j hj
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl.pos
  have hd := det_overMatrix j b hb l
  have hm := minkowski_psd (gram P) (overMatrix j b l) (gram_psd P)
    (hd.symm ▸ (inv_ne_zero hp.ne')) (over_min P hi hmin l hl.pos b R hR j hb)
  rw [hd,abs_of_pos (by positivity),← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hp] at hm
  rw [regulator_eq,mul_assoc,mul_comm (l : ℝ)]
  exact hm

end Saturation
end FirstUnion
end

noncomputable section
namespace FirstUnion.Saturation
open WeierstrassCurve Affine

-- Each row is a discrete logarithm after multiplying by a cofactor, based
-- at the first nonzero image. Computed using local scratch 6609, certificates.py.
abbrev Rows (l : ℕ) := Matrix (Fin 6) (Fin 6) (ZMod l)

def rows3 : Rows 3 :=
  !![1,0,0,0,0,2; 1,0,0,1,1,0; 0,1,2,0,1,1; 0,1,0,1,1,1; 1,0,2,2,0,0; 0,0,1,2,2,1]

def rows5 : Rows 5 :=
  !![1,2,0,1,3,4; 1,2,4,4,1,3; 1,1,4,2,3,4; 1,2,0,4,2,3; 1,0,2,1,1,2; 1,1,1,3,1,4]

def realize (P : Fin 6 → E.Point) {l : ℕ} (M : Rows l) : Prop :=
  ∀ i, ∃ f : E.Point →+ ZMod l, ∀ j, f (P j) = M i j

namespace Character

-- Use the good reduction homomorphism of the Tau Ceti contributors, as
-- in Ogp14Artin.Part6Division, here over the field of p-adic numbers.
open IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev O (p : ℕ) [Fact p.Prime] := (NormedField.valuation (K := ℚ_[p])).valuationSubring
abbrev k (p : ℕ) [Fact p.Prime] := ResidueField (O p)

lemma base_twice {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (W.baseChange A).map f = W.baseChange B := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

structure Reduction (p : ℕ) [Fact p.Prime] (C : WeierstrassCurve (k p)) where
  f : (W.baseChange ℚ_[p]).toAffine.Point →+ C.toAffine.Point
  onInt : ∀ x y : ℤ, ∀ h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y,
    ∃ h' : C.toAffine.Nonsingular x y, f (.some _ _ h) = .some _ _ h'

set_option maxHeartbeats 1000000 in
lemma reducePadic (hd : (W.Δ : ZMod p) ≠ 0) : Nonempty (Reduction p (W.baseChange (k p))) := by
  let v := NormedField.valuation (K := ℚ_[p])
  have : WeierstrassCurve.IsIntegral (O p) (W.baseChange ℚ_[p]) :=
    ⟨⟨W.baseChange (O p), (base_twice _).symm⟩⟩
  have hi : integralModel (O p) (W.baseChange ℚ_[p]) = W.baseChange (O p) := by
    apply WeierstrassCurve.map_injective (f := algebraMap (O p) ℚ_[p]) Subtype.val_injective
    exact (baseChange_integralModel_eq _ _).trans (base_twice _).symm
  have : (integralModel (O p) (W.baseChange ℚ_[p])).IsElliptic := by
    rw [hi]
    constructor
    rw [WeierstrassCurve.baseChange, map_Δ, algebraMap_int_eq, ← residue_ne_zero_iff_isUnit]
    change residue (O p) (W.Δ : O p) ≠ 0
    rw [map_intCast]
    let e : k p ≃+* ZMod p := PadicInt.residueField
    intro he
    exact hd (by simpa using congrArg e he)
  have eq : (integralModel (O p) (W.baseChange ℚ_[p])).map (residue (O p)) =
      W.baseChange (k p) := by rw [hi, base_twice]; rfl
  rw [← eq]
  have : (integralModel v.valuationSubring (W.baseChange ℚ_[p]).toAffine).IsElliptic := this
  refine ⟨Affine.Point.reductionHom v, ?_⟩
  intro x y h
  have hx : v x ≤ 1 := (v.mem_valuationSubring_iff _).mp (x : O p).2
  have h' := (Affine.some_mem_nonsingularReduction_iff v h hx).mp
    (by rw [Affine.nonsingularReduction_eq_top]; exact AddSubgroup.mem_top _)
  have he := Affine.Point.reductionHom_some_of_valuation_le_one v h hx h'
  change ((integralModel (O p) (W.baseChange ℚ_[p])).map (residue (O p))).toAffine.Nonsingular
    (residue (O p) (x : O p)) (residue (O p) (y : O p)) at h'
  rw [map_intCast, map_intCast] at h'
  refine ⟨h', he.trans ?_⟩
  apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
  exact ⟨map_intCast (residue (O p)) x, map_intCast (residue (O p)) y⟩

def extend {A B : Type} [Field A] [Field B] [DecidableEq A] [DecidableEq B]
    (f : A →+* B) :
    (W.baseChange A).toAffine.Point →+ (W.baseChange B).toAffine.Point :=
  Affine.Point.map (W' := W) f.toIntAlgHom

lemma extend_ns {A B : Type} [Field A] [Field B]
    (f : A →+* B) (x y : A) :
    (W.baseChange B).toAffine.Nonsingular (f x) (f y) ↔
      (W.baseChange A).toAffine.Nonsingular x y :=
  W.toAffine.baseChange_nonsingular f.toIntAlgHom.injective x y

set_option maxHeartbeats 1000000 in
lemma reduce (hd : (W.Δ : ZMod p) ≠ 0) :
    ∃ f : E.Point →+ Pt p, ∀ x y : ℤ, ∀ h : E.Nonsingular x y,
      ∃ h' : (red p).Nonsingular x y, f (.some _ _ h) = .some _ _ h' := by
  obtain ⟨R⟩ := reducePadic hd
  let i := algebraMap ℚ ℚ_[p]
  let e : k p →+* ZMod p := PadicInt.residueField.toRingHom
  let a := extend i
  let b := extend e
  refine ⟨b.comp (R.f.comp a), fun x y h => ?_⟩
  have h1 : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y := by
    simpa using (extend_ns i x y).mpr h
  have e1 : a (.some _ _ h) = .some _ _ h1 := by
    apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
    exact ⟨map_intCast i x, map_intCast i y⟩
  obtain ⟨h2,e2⟩ := R.onInt x y h1
  have h3 : (red p).Nonsingular x y := by
    have hs := (extend_ns e x y).mpr h2
    rw [map_intCast,map_intCast] at hs
    exact hs
  refine ⟨h3, ?_⟩
  change b (R.f (a (.some _ _ h))) = _
  rw [e1, e2]
  apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
  exact ⟨map_intCast e x, map_intCast e y⟩

-- The same two-ordinate injection as Ogp14Artin.Part2Height, keeping
-- the sharper constant before rounding.
lemma points_card (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (Pt p) ≤ 2*p+1 := by
  let T (x : ZMod p) := {y : ZMod p | (red p).Nonsingular x y}
  let y0 (x : ZMod p) : ZMod p := if h : (T x).Nonempty then h.choose else 0
  let f : Pt p → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x,decide (y = y0 x))
  have aux {x y : ZMod p} (h : (red p).Nonsingular x y) (e : y ≠ y0 x) :
      y = (red p).negY x (y0 x) := by
    have hn : (T x).Nonempty := ⟨y,h⟩
    have hh : (red p).Nonsingular x (y0 x) := by
      unfold y0
      rw [dite_eq_left hn]
      exact hn.choose_spec
    exact (Y_eq_of_X_eq h.1 hh.1 rfl).resolve_left e
  have inj : Function.Injective f := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) he <;> simp [f] at he ⊢
    obtain ⟨rfl,he⟩ := he
    refine ⟨rfl,?_⟩
    by_cases e : y = y0 x
    · exact e.trans (he.mp e).symm
    · exact (aux h e).trans (aux k (mt he.mpr e)).symm
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,Fintype.card_prod,
    ZMod.card,Fintype.card_bool] at h
  have := hp.out.pos
  omega

lemma dualOne (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (v : V) (hv : v ≠ 0) : ∃ f : V →+ K, f v = 1 := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hv
  exact ⟨φ.toAddMonoidHom,hφ⟩

lemma separate {V : Type} [AddCommGroup V] (l : ℕ) [Fact l.Prime]
    (h : ∀ x : V, l • x = 0) (v : V) (hv : v ≠ 0) :
    ∃ f : V →+ ZMod l, f v = 1 := by
  let : Module (ZMod l) V := AddCommGroup.zmodModule h
  exact dualOne (ZMod l) v hv

-- Splitting the image of multiplication by the prime-to-l part of
-- the group order only requires an upper bound on the group order.
lemma extract {G : Type} [AddCommGroup G] [Finite G] {l m : ℕ} [Fact l.Prime]
    (g b : G) (ho : addOrderOf g = m*l) (hc : Nat.card G < m*l*l)
    (hb : m • b ≠ 0) (ht : (m*l) • b = 0)
    (Q : Fin 6 → G) (r : Fin 6 → ZMod l)
    (hr : ∀ i, m • Q i = (r i).val • m • b) :
    ∃ f : G →+ ZMod l, ∀ i, f (Q i) = r i := by
  obtain ⟨d, hd⟩ := (show m*l ∣ Nat.card G by rw [← ho]; exact addOrderOf_dvd_natCard g)
  have hpos : 0 < Nat.card G := Nat.card_pos
  rw [hd] at hc hpos
  have hdl : d < l := lt_of_mul_lt_mul_left hc (Nat.zero_le _)
  have hdp : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hpos)
  let a := nsmulAddMonoidHom (α := G) (d*m)
  have kill (x : a.range) : l • x = 0 := by
    obtain ⟨x,y,e⟩ := x
    apply Subtype.ext
    change l • x = 0
    rw [← e]
    change l • (d*m) • y = 0
    rw [← mul_smul, show l*(d*m) = Nat.card G by rw [hd]; ring]
    exact card_nsmul_eq_zero'
  have ne : a.rangeRestrict b ≠ 0 := by
    intro e
    have he : (d*m) • b = 0 := congrArg Subtype.val e
    rw [mul_smul] at he
    have horder : addOrderOf (m • b) = l :=
      addOrderOf_eq_prime (by rw [← mul_smul, mul_comm, ht]) hb
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero he
    rw [horder] at hdiv
    exact hdl.not_ge (Nat.le_of_dvd hdp hdiv)
  obtain ⟨φ,hφ⟩ := separate l kill _ ne
  refine ⟨φ.comp a.rangeRestrict, fun i => ?_⟩
  have he : a.rangeRestrict (Q i) = (r i).val • a.rangeRestrict b := by
    apply Subtype.ext
    change (d*m) • Q i = (r i).val • (d*m) • b
    rw [mul_smul, hr, mul_smul, smul_comm]
  rw [AddMonoidHom.comp_apply,he,map_nsmul,hφ,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

def ys : Fin 6 → ℤ := ![33,65,57,78,89,95]

def point (p : ℕ) [Fact p.Prime] (j : Fin 6) : Pt p :=
  let x : ZMod p := Descent.xs j
  let y : ZMod p := ys j
  let : Decidable ((red p).Equation x y) :=
    decidable_of_iff _ (Affine.equation_iff (W := red p) x y).symm
  let : Decidable ((red p).Nonsingular x y) :=
    decidable_of_iff _ (Affine.nonsingular_iff' (W := red p) x y).symm
  if h : (red p).Nonsingular x y then .some _ _ h else 0

lemma images (P : Fin 6 → E.Point) (hP : coords P) (hd : (W.Δ : ZMod p) ≠ 0) :
    ∃ f : E.Point →+ Pt p, ∀ j, f (P j) = point p j := by
  obtain ⟨f,hf⟩ := reduce hd
  refine ⟨f, fun j => ?_⟩
  obtain ⟨h,e⟩ := hP j
  have hx : (xy j).1 = (Descent.xs j : ℚ) := by fin_cases j <;> norm_num [xy,Descent.xs]
  have hy : (xy j).2 = (ys j : ℚ) := by fin_cases j <;> norm_num [xy,ys]
  rw [hx,hy] at h
  have ep : P j = .some _ _ h := by rw [e,Point.some.injEq]; exact ⟨hx,hy⟩
  obtain ⟨h',he⟩ := hf _ _ h
  rw [ep,he]
  unfold point
  exact (dite_eq_left h').symm

lemma row (P : Fin 6 → E.Point) (hP : coords P) {l : ℕ} [Fact l.Prime]
    (r : Fin 6 → ZMod l) (p : ℕ) [Fact p.Prime] (m : ℕ) (g b : Fin 6)
    (hd : (W.Δ : ZMod p) ≠ 0)
    (hb : 2*p+1 < m*l*l)
    (hg : (m*l) • point p g = 0)
    (hq : ∀ q ∈ (m*l).primeFactors, (m*l / q) • point p g ≠ 0)
    (hn : m • point p b ≠ 0)
    (ht : (m*l) • point p b = 0)
    (hr : ∀ j, m • point p j = (r j).val • m • point p b) :
    ∃ f : E.Point →+ ZMod l, ∀ j, f (P j) = r j := by
  let := ptFinite p
  obtain ⟨u,hu⟩ := images P hP hd
  have ho : addOrderOf (point p g) = m*l := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul hg
    exact fun q hq' hq'' => hq _ (Nat.mem_primeFactors.mpr ⟨hq',hq'',by intro h; rw [h, zero_mul] at hb; omega⟩)
  obtain ⟨f,hf⟩ := extract _ _ ho ((points_card p).trans_lt hb) hn ht _ _ hr
  exact ⟨f.comp u, fun j => by rw [AddMonoidHom.comp_apply,hu,hf]⟩

end Character
open Character

-- Auxiliary primes 23, 41, 71, 83, 103, 131.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem test3 (P : Fin 6 → E.Point) (hP : coords P) : realize P rows3 := by
  intro i
  fin_cases i
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 0) 23 ⟨by norm_num⟩ 10 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 1) 41 ⟨by norm_num⟩ 17 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 2) 71 ⟨by norm_num⟩ 23 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 3) 83 ⟨by norm_num⟩ 31 1 1
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 4) 103 ⟨by norm_num⟩ 41 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 3 ⟨by norm_num⟩ (rows3 5) 131 ⟨by norm_num⟩ 46 3 2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

-- Auxiliary primes 5, 7, 13, 23, 59, 199.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem test5 (P : Fin 6 → E.Point) (hP : coords P) : realize P rows5 := by
  intro i
  fin_cases i
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 0) 5 ⟨by norm_num⟩ 2 5 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 1) 7 ⟨by norm_num⟩ 2 2 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 2) 13 ⟨by norm_num⟩ 2 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 3) 23 ⟨by norm_num⟩ 6 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 4) 59 ⟨by norm_num⟩ 14 2 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine @row P hP 5 ⟨by norm_num⟩ (rows5 5) 199 ⟨by norm_num⟩ 42 0 0
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

end FirstUnion.Saturation
end

noncomputable section
namespace FirstUnion

-- The transformed trace bounds the geometric mean of the six eigenvalues.
theorem regulator_bound (P : Fin 6 → E.Point) (hP : coords P) : regulator P < 2.74 := by
  rw [regulator_eq]
  have h := Dbl.det_bound (gram P) (gram_psd P) (Dbl.trace_bound P hP)
  generalize (gram P).det = z at h ⊢
  exact Dbl.scalar_bound z h

namespace Saturation

-- Six bits suffice above the cutoff. For smaller inputs use three doublings.
open Dbl in
theorem minimum (Q : E.Point) (hne : Q ≠ 0) : 1.45 ≤ height Q := by
  suffices h : ∃ n k : ℕ, 2^k ≤ Dbl.size (iter n (ab Q)) ∧
      1.45 * (4:ℝ)^n + 37/60 ≤ (k:ℝ)*0.69314718/2 by
    obtain ⟨n,k,hk,hle⟩ := h
    have hm : (2:ℝ)^k ≤ Dbl.size (iter n (ab Q)) := by exact_mod_cast hk
    have he := Real.log_le_log (by positivity) hm
    rw [Real.log_pow] at he
    have hl := mul_le_mul_of_nonneg_left
      (show 0.69314718 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (show (0:ℝ) ≤ k by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^n by positivity)
    linarith only [he,hl,hle,(bracket Q n).1]
  by_cases hm : Dbl.size (ab Q) < 65
  · refine ⟨3,290,?_,by norm_num⟩
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y h => exact small h hm
  · exact ⟨0,6,show 2^6 ≤ Dbl.size (ab Q) by omega,by norm_num⟩

lemma index_lt_seven (l : ℕ) (R : ℝ) (hR : R < 2.74)
    (h : (l : ℝ) * Real.pi^3 * 1.45^3 ≤ 384 * Real.sqrt R) : l < 7 := by
  have hroot : Real.sqrt R ≤ 1.656 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  have hpi : (3.14 : ℝ)^3 ≤ Real.pi^3 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le _
  by_contra! hn
  have hl : (7 : ℝ) ≤ l := by exact_mod_cast hn
  have hlow := mul_le_mul hl hpi (by norm_num) (by positivity)
  linarith only [hlow, hroot, h]

def left3 : Rows 3 :=
  !![0,0,2,1,1,0; 1,2,0,1,0,0; 1,1,2,1,1,1; 2,2,0,0,2,2; 1,2,1,2,0,1; 2,0,2,1,1,0]

def left5 : Rows 5 :=
  !![3,3,2,4,1,3; 1,3,3,2,0,1; 3,4,0,4,1,3; 3,2,4,1,1,4; 2,0,0,2,4,2; 3,1,2,0,4,0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma inverse3 : left3 * rows3 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert i j
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma inverse5 : left5 * rows5 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  revert i j
  decide +kernel

lemma test {P : Fin 6 → E.Point} {l : ℕ} {M L : Rows l}
    (h : realize P M) (inv : L * M = 1)
    (a : Fin 6 → ℤ) (Q : E.Point) (ha : (∑ i, a i • P i) = l • Q) (j : Fin 6) :
    (l : ℤ) ∣ a j := by
  let x : Fin 6 → ZMod l := fun i => a i
  have hx : M.mulVec x = 0 := by
    funext i
    obtain ⟨f, hf⟩ := h i
    have he := congrArg f ha
    simp only [map_sum, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, hf,
      ZMod.natCast_self, zero_mul] at he
    simpa only [Matrix.mulVec, dotProduct, x, Pi.zero_apply, mul_comm] using he
  have hz : x = 0 := by
    simpa only [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec, Matrix.mulVec_zero] using
      congrArg L.mulVec hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz j)

end Saturation

open Saturation in
theorem saturated (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) : Saturated P := by
  intro l hl a Q ha j
  by_contra hj
  have bound := index_lt_seven l _ (regulator_bound P hP) (packing P hi minimum l hl a Q ha j hj)
  have cases : l = 2 ∨ l = 3 ∨ l = 5 := by
    have h : ∀ n : Fin 7, Nat.Prime n.val → n.val = 2 ∨ n.val = 3 ∨ n.val = 5 := by decide
    exact h ⟨l,bound⟩ hl
  apply hj
  rcases cases with rfl | rfl | rfl
  · exact saturated_two P hP a Q ha j
  · exact test (test3 P hP) inverse3 a Q ha j
  · exact test (test5 P hP) inverse5 a Q ha j

end FirstUnion
end
