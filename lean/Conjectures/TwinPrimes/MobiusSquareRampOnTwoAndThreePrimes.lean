import Mathlib

theorem Conjectures.TwinPrimes.MobiusSquareRampOnTwoAndThreePrimes : (by
  classical
  exact
    let D := fun n : ℕ => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
     (max 0 (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)))^2
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    let t := Real.log (p:ℝ) / Real.log ((p*q:ℕ):ℝ)
    D (p*q) = 4*t*(1-t) ∧
    ∀ r : ℕ, r.Prime → q < r →
     let n := p*q*r
     let x := Real.log (p:ℝ)/Real.log (n:ℝ)
     let y := Real.log (q:ℝ)/Real.log (n:ℝ)
     let z := Real.log (r:ℝ)/Real.log (n:ℝ)
     D n = 8*x*y-2*(max 0 (1-2*z))^2 ∧
     4*x*(1-x)-D n = if (1:ℝ)/2 ≤ z then 4*x*(z-y) else 2*x^2+2*(z-y)^2) := by
  classical
  let L := fun n d : ℕ => Real.log (d : ℝ) / Real.log (n : ℝ)
  let W := fun n d : ℕ => (ArithmeticFunction.moebius d : ℝ) *
    (max 0 (1 - 2 * L n d))^2
  have expand {a b : ℕ} (ha : a ≠ 0) (hb : b.Prime) (hc : a.Coprime b)
      (f : ℕ → ℝ) :
      ∑ d ∈ (a*b).divisors, f d = ∑ d ∈ a.divisors, (f (d*b) + f d) := by
    let S := a.divisors.product b.divisors
    let g := fun u : ℕ × ℕ => u.1 * u.2
    have he : S.image g = (a*b).divisors := by
      ext d
      rw [Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨i,j⟩, hij, rfl⟩
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
        exact ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hi).1 (Nat.mem_divisors.mp hj).1,
          mul_ne_zero ha hb.ne_zero⟩
      · intro hd
        obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd.1
        exact ⟨(i,j), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hi,ha⟩, Nat.mem_divisors.mpr ⟨hj,hb.ne_zero⟩⟩, rfl⟩
    have hinj : Set.InjOn g ↑S := by
      apply Finset.card_image_iff.mp
      rw [he, hc.card_divisors_mul]
      exact (Finset.card_product _ _).symm
    rw [← he, Finset.sum_image hinj]
    refine Eq.trans (Finset.sum_product a.divisors b.divisors
      (fun u => f (u.1 * u.2))) ?_
    simp only [hb.sum_divisors, mul_one]
  have lm (n : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      L n (a*b) = L n a + L n b := by
    unfold L
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), add_div]
  have self (n : ℕ) (hn : 1 < n) : L n n = 1 :=
    div_self (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne'
  have wone (n : ℕ) : W n 1 = 1 := by
    have h : L n 1 = 0 := by simp [L]
    unfold W
    rw [h, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 2 * 0),
      ArithmeticFunction.moebius_apply_one]
    norm_num
  have wp (n : ℕ) {a : ℕ} (ha : a.Prime) :
      W n a = -(max 0 (1 - 2 * L n a))^2 := by
    simp only [W, ArithmeticFunction.moebius_apply_prime ha, Int.cast_neg, Int.cast_one,
      neg_one_mul]
  have wpair (n : ℕ) {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : a.Coprime b) :
      W n (a*b) = (max 0 (1 - 2 * (L n a + L n b)))^2 := by
    unfold W
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime ha, ArithmeticFunction.moebius_apply_prime hb,
      lm n ha.ne_zero hb.ne_zero]
    norm_num
  have wn (n : ℕ) (hn : 1 < n) : W n n = 0 := by
    unfold W
    rw [self n hn, max_eq_left (by norm_num : (1 : ℝ) - 2 * 1 ≤ 0)]
    norm_num
  simp only [mul_div_assoc]
  intro p q hp hq hpq
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have h2 : 1 < p*q := by nlinarith
  have mono (n : ℕ) (hn : 1 < n) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
      L n a < L n b :=
    div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast ha) (by exact_mod_cast hab))
      (Real.log_pos (by exact_mod_cast hn))
  constructor
  · change ∑ d ∈ (p*q).divisors, W (p*q) d = 4 * L (p*q) p * (1 - L (p*q) p)
    have hs := self (p*q) h2
    rw [lm _ hp.ne_zero hq.ne_zero] at hs
    have hlt := mono _ h2 hp.pos hpq
    rw [expand hp.ne_zero hq cpq, hp.sum_divisors, one_mul, wn _ h2, wone,
      wp _ hp, wp _ hq, max_eq_right (by linarith : 0 ≤ 1 - 2 * L (p*q) p),
      max_eq_left (by linarith : 1 - 2 * L (p*q) q ≤ 0)]
    ring
  intro r hr hqr
  let n := p*q*r
  let x := L n p
  let y := L n q
  let z := L n r
  let D := ∑ d ∈ n.divisors, W n d
  change D = 8*x*y - 2*(max 0 (1-2*z))^2 ∧
    4*x*(1-x)-D = if (1:ℝ)/2 ≤ z then 4*x*(z-y) else 2*x^2+2*(z-y)^2
  have cpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  have hc := Nat.coprime_mul_iff_left.mpr ⟨cpr,cqr⟩
  have hn : 1 < n := by
    unfold n
    nlinarith [hr.one_lt]
  have hs : x+y+z = 1 := by
    have h : L n (p*q*r) = 1 := self n hn
    rw [lm n (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      lm n hp.ne_zero hq.ne_zero] at h
    exact h
  have hxy : x < y := mono n hn hp.pos hpq
  have hyz : y < z := mono n hn hq.pos hqr
  have hx : 0 < x := div_pos (Real.log_pos (by exact_mod_cast hp1))
    (Real.log_pos (by exact_mod_cast hn))
  have hd : D = 8*x*y - 2*(max 0 (1-2*z))^2 := by
    change (∑ d ∈ (p*q*r).divisors, W n d) = _
    rw [expand (mul_ne_zero hp.ne_zero hq.ne_zero) hr hc, expand hp.ne_zero hq cpq,
      hp.sum_divisors, one_mul, one_mul, wn n hn, wone, wpair n hp hq cpq,
      wpair n hp hr cpr, wpair n hq hr cqr, wp n hp, wp n hq, wp n hr]
    change 0 + (max 0 (1-2*(x+y)))^2 +
        ((max 0 (1-2*(x+z)))^2 + -(max 0 (1-2*x))^2) +
        ((max 0 (1-2*(y+z)))^2 + -(max 0 (1-2*y))^2 +
          (-(max 0 (1-2*z))^2 + 1)) = _
    rw [max_eq_right (by linarith : 0 ≤ 1-2*x), max_eq_right (by linarith : 0 ≤ 1-2*y),
      max_eq_left (by linarith : 1-2*(x+z) ≤ 0), max_eq_left (by linarith : 1-2*(y+z) ≤ 0)]
    by_cases h : (1:ℝ)/2 ≤ z
    · rw [max_eq_left (by linarith : 1-2*z ≤ 0),
        max_eq_right (by linarith : 0 ≤ 1-2*(x+y))]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ 1-2*z),
        max_eq_left (by linarith : 1-2*(x+y) ≤ 0)]
      linear_combination 4 * (z - x - y) * hs
  refine ⟨hd, ?_⟩
  rw [hd]
  split
  · rw [max_eq_left (by linarith : 1-2*z ≤ 0)]
    linear_combination -4 * x * hs
  · rw [max_eq_right (by linarith : 0 ≤ 1-2*z)]
    linear_combination (-6*x - 2*y + 6*z - 2) * hs
