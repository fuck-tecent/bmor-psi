import Conjectures.OddPerfect.ZelinskyZ08.Base

namespace Zed08
namespace FC

def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, k => (a ^ k) % m
  | t + 1, a, k => a ^ (k % 2) * mpow m t (a*a % m) (k/2) % m

theorem mpow_eq (m t a k : ℕ) : mpow m t a k = (a ^ k) % m := by
  induction t generalizing a k with
  | zero => rfl
  | succ t ih =>
    rw [mpow, ih, ← Nat.pow_mod (a*a), Nat.mul_mod_mod, ← pow_two,
      ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem mpow_zmod (m a k : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ k = 1 ↔ mpow m 48 a k = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff, mpow_eq]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hm]

def checks (n w x : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ∣ x → mpow n 48 w ((n-1)/q) ≠ 1

theorem checks_next {n w p x : ℕ} (e : ℕ)
    (hp : Nat.Prime p) (h : mpow n 48 w ((n-1)/p) ≠ 1) (ht : checks n w x) :
    checks n w (p^e*x) := by
  intro q hq hd
  rcases hq.dvd_mul.mp hd with h1|h2
  · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
    exact he.symm ▸ h
  · exact ht q hq h2

theorem checks_one (n w : ℕ) : checks n w 1 := by
  intro q hq hd
  exact (hq.not_dvd_one hd).elim

theorem certify (n w : ℕ) (hn : 1 < n)
    (hpow : mpow n 48 w (n-1) = 1) (hc : checks n w (n-1)) : Nat.Prime n := by
  apply lucas_primality n (w : ZMod n) ((mpow_zmod n w (n-1) hn).mpr hpow)
  intro q hq h
  exact mt (mpow_zmod n w _ hn).mp (hc q hq h)

theorem pc3 : Nat.Prime 3 := by norm_num
theorem pc5 : Nat.Prime 5 := by norm_num
theorem pc7 : Nat.Prime 7 := by norm_num
theorem pc13 : Nat.Prime 13 := by norm_num
theorem pc17 : Nat.Prime 17 := by norm_num
theorem pc19 : Nat.Prime 19 := by norm_num
theorem pc2 : Nat.Prime 2 := by norm_num
theorem pc251 : Nat.Prime 251 :=
  certify 251 6 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 3 pc5 (by decide +kernel) (checks_one 251 6)))
theorem pc257 : Nat.Prime 257 :=
  certify 257 3 (by decide) (by decide +kernel)
    (checks_next 8 pc2 (by decide +kernel) (checks_one 257 3))
theorem pc11 : Nat.Prime 11 := by norm_num
theorem pc353 : Nat.Prime 353 :=
  certify 353 3 (by decide) (by decide +kernel)
    (checks_next 5 pc2 (by decide +kernel) (checks_next 1 pc11 (by decide +kernel) (checks_one 353 3)))
theorem pc29 : Nat.Prime 29 := by norm_num
theorem pc929 : Nat.Prime 929 :=
  certify 929 3 (by decide) (by decide +kernel)
    (checks_next 5 pc2 (by decide +kernel) (checks_next 1 pc29 (by decide +kernel) (checks_one 929 3)))
theorem pc65537 : Nat.Prime 65537 :=
  certify 65537 3 (by decide) (by decide +kernel)
    (checks_next 16 pc2 (by decide +kernel) (checks_one 65537 3))
theorem pc47 : Nat.Prime 47 := by norm_num
theorem pc659 : Nat.Prime 659 :=
  certify 659 2 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc7 (by decide +kernel) (checks_next 1 pc47 (by decide +kernel) (checks_one 659 2))))
theorem pc1319 : Nat.Prime 1319 :=
  certify 1319 13 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc659 (by decide +kernel) (checks_one 1319 13)))
theorem pc65951 : Nat.Prime 65951 :=
  certify 65951 13 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 2 pc5 (by decide +kernel) (checks_next 1 pc1319 (by decide +kernel) (checks_one 65951 13))))
theorem pc41 : Nat.Prime 41 := by norm_num
theorem pc821 : Nat.Prime 821 :=
  certify 821 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc41 (by decide +kernel) (checks_one 821 2))))
theorem pc43 : Nat.Prime 43 := by norm_num
theorem pc70607 : Nat.Prime 70607 :=
  certify 70607 5 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc43 (by decide +kernel) (checks_next 1 pc821 (by decide +kernel) (checks_one 70607 5))))
theorem pc283 : Nat.Prime 283 :=
  certify 283 3 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc3 (by decide +kernel) (checks_next 1 pc47 (by decide +kernel) (checks_one 283 3))))
theorem pc23 : Nat.Prime 23 := by norm_num
theorem pc117163 : Nat.Prime 117163 :=
  certify 117163 13 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 2 pc3 (by decide +kernel) (checks_next 1 pc23 (by decide +kernel) (checks_next 1 pc283 (by decide +kernel) (checks_one 117163 13)))))
theorem pc37181 : Nat.Prime 37181 :=
  certify 37181 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc11 (by decide +kernel) (checks_next 2 pc13 (by decide +kernel) (checks_one 37181 2)))))
theorem pc74363 : Nat.Prime 74363 :=
  certify 74363 2 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc37181 (by decide +kernel) (checks_one 74363 2)))
theorem pc148727 : Nat.Prime 148727 :=
  certify 148727 5 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc74363 (by decide +kernel) (checks_one 148727 5)))
theorem pc73 : Nat.Prime 73 := by norm_num
theorem pc9199 : Nat.Prime 9199 :=
  certify 9199 3 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 2 pc3 (by decide +kernel) (checks_next 1 pc7 (by decide +kernel) (checks_next 1 pc73 (by decide +kernel) (checks_one 9199 3)))))
theorem pc919901 : Nat.Prime 919901 :=
  certify 919901 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 2 pc5 (by decide +kernel) (checks_next 1 pc9199 (by decide +kernel) (checks_one 919901 2))))
theorem pc113 : Nat.Prime 113 :=
  certify 113 3 (by decide) (by decide +kernel)
    (checks_next 4 pc2 (by decide +kernel) (checks_next 1 pc7 (by decide +kernel) (checks_one 113 3)))
theorem pc16273 : Nat.Prime 16273 :=
  certify 16273 7 (by decide) (by decide +kernel)
    (checks_next 4 pc2 (by decide +kernel) (checks_next 2 pc3 (by decide +kernel) (checks_next 1 pc113 (by decide +kernel) (checks_one 16273 7))))
theorem pc10414721 : Nat.Prime 10414721 :=
  certify 10414721 3 (by decide) (by decide +kernel)
    (checks_next 7 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc16273 (by decide +kernel) (checks_one 10414721 3))))
theorem pc229 : Nat.Prime 229 :=
  certify 229 6 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc3 (by decide +kernel) (checks_next 1 pc19 (by decide +kernel) (checks_one 229 6))))
theorem pc53 : Nat.Prime 53 := by norm_num
theorem pc83623931 : Nat.Prime 83623931 :=
  certify 83623931 2 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc13 (by decide +kernel) (checks_next 2 pc53 (by decide +kernel) (checks_next 1 pc229 (by decide +kernel) (checks_one 83623931 2))))))
theorem pc1531 : Nat.Prime 1531 :=
  certify 1531 2 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 2 pc3 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc17 (by decide +kernel) (checks_one 1531 2)))))
theorem pc79 : Nat.Prime 79 := by norm_num
theorem pc104499937 : Nat.Prime 104499937 :=
  certify 104499937 5 (by decide) (by decide +kernel)
    (checks_next 5 pc2 (by decide +kernel) (checks_next 3 pc3 (by decide +kernel) (checks_next 1 pc79 (by decide +kernel) (checks_next 1 pc1531 (by decide +kernel) (checks_one 104499937 5)))))
theorem pc461 : Nat.Prime 461 :=
  certify 461 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc23 (by decide +kernel) (checks_one 461 2))))
theorem pc2767 : Nat.Prime 2767 :=
  certify 2767 3 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc3 (by decide +kernel) (checks_next 1 pc461 (by decide +kernel) (checks_one 2767 3))))
theorem pc11069 : Nat.Prime 11069 :=
  certify 11069 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc2767 (by decide +kernel) (checks_one 11069 2)))
theorem pc71 : Nat.Prime 71 := by norm_num
theorem pc1279 : Nat.Prime 1279 :=
  certify 1279 3 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 2 pc3 (by decide +kernel) (checks_next 1 pc71 (by decide +kernel) (checks_one 1279 3))))
theorem pc113258009 : Nat.Prime 113258009 :=
  certify 113258009 3 (by decide) (by decide +kernel)
    (checks_next 3 pc2 (by decide +kernel) (checks_next 1 pc1279 (by decide +kernel) (checks_next 1 pc11069 (by decide +kernel) (checks_one 113258009 3))))
theorem pc89 : Nat.Prime 89 := by norm_num
theorem pc179 : Nat.Prime 179 :=
  certify 179 2 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc89 (by decide +kernel) (checks_one 179 2)))
theorem pc37 : Nat.Prime 37 := by norm_num
theorem pc418600093 : Nat.Prime 418600093 :=
  certify 418600093 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc3 (by decide +kernel) (checks_next 1 pc23 (by decide +kernel) (checks_next 1 pc37 (by decide +kernel) (checks_next 1 pc179 (by decide +kernel) (checks_next 1 pc229 (by decide +kernel) (checks_one 418600093 2)))))))
theorem pc181 : Nat.Prime 181 :=
  certify 181 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 2 pc3 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_one 181 2))))
theorem pc22605091 : Nat.Prime 22605091 :=
  certify 22605091 11 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc3 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc23 (by decide +kernel) (checks_next 2 pc181 (by decide +kernel) (checks_one 22605091 11))))))
theorem pc4294967291 : Nat.Prime 4294967291 :=
  certify 4294967291 2 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc19 (by decide +kernel) (checks_next 1 pc22605091 (by decide +kernel) (checks_one 4294967291 2)))))
theorem pc157 : Nat.Prime 157 :=
  certify 157 5 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc3 (by decide +kernel) (checks_next 1 pc13 (by decide +kernel) (checks_one 157 5))))
theorem pc20411 : Nat.Prime 20411 :=
  certify 20411 6 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc5 (by decide +kernel) (checks_next 1 pc13 (by decide +kernel) (checks_next 1 pc157 (by decide +kernel) (checks_one 20411 6)))))
theorem pc40823 : Nat.Prime 40823 :=
  certify 40823 5 (by decide) (by decide +kernel)
    (checks_next 1 pc2 (by decide +kernel) (checks_next 1 pc20411 (by decide +kernel) (checks_one 40823 5)))
theorem pc18941873 : Nat.Prime 18941873 :=
  certify 18941873 3 (by decide) (by decide +kernel)
    (checks_next 4 pc2 (by decide +kernel) (checks_next 1 pc29 (by decide +kernel) (checks_next 1 pc40823 (by decide +kernel) (checks_one 18941873 3))))
theorem pc433 : Nat.Prime 433 :=
  certify 433 5 (by decide) (by decide +kernel)
    (checks_next 4 pc2 (by decide +kernel) (checks_next 3 pc3 (by decide +kernel) (checks_one 433 5)))
theorem pc137 : Nat.Prime 137 :=
  certify 137 3 (by decide) (by decide +kernel)
    (checks_next 3 pc2 (by decide +kernel) (checks_next 1 pc17 (by decide +kernel) (checks_one 137 3)))
theorem pc4494603392933 : Nat.Prime 4494603392933 :=
  certify 4494603392933 2 (by decide) (by decide +kernel)
    (checks_next 2 pc2 (by decide +kernel) (checks_next 1 pc137 (by decide +kernel) (checks_next 1 pc433 (by decide +kernel) (checks_next 1 pc18941873 (by decide +kernel) (checks_one 4494603392933 2)))))

abbrev Tab := List (ℕ × ℕ)

def number : Tab → ℕ
  | [] => 1
  | (p,e)::l => p^e * number l

def tot : Tab → ℕ
  | [] => 1
  | (p,e)::l => ((p^(e+1)-1)/(p-1)) * tot l

def baseRad : Tab → ℕ
  | [] => 1
  | (p,_)::l => p * baseRad l

def checkRow (R : ℕ) : Tab → Prop
  | [] => True
  | (p,e)::l => Nat.Prime p ∧ 0 < e ∧ p.Coprime (number l) ∧
    p ∣ R ∧ p^e ≤ R ∧ checkRow R l

theorem row_pos {R : ℕ} {l : Tab} (h : checkRow R l) : 0 < number l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons pe l ih =>
    rcases pe with ⟨p,e⟩
    simp only [number, checkRow] at *
    exact Nat.mul_pos (pow_pos h.1.pos e) (ih h.2.2.2.2.2)

theorem row_sig {R : ℕ} {l : Tab} (h : checkRow R l) : sig (number l) = tot l := by
  induction l with
  | nil => simp [sig, number, tot]
  | cons pe l ih =>
    rcases pe with ⟨p,e⟩
    rw [checkRow] at h
    rw [number, tot]
    have he := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime
      (h.2.2.1.pow_left e)
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow h.1,
      ArithmeticFunction.sigma_one_apply, Nat.geomSum_eq h.1.two_le] at he
    exact he.trans (congrArg (_ * ·) (ih h.2.2.2.2.2))

theorem row_rad {R : ℕ} {l : Tab} (h : checkRow R l) : rad (number l) = baseRad l := by
  induction l with
  | nil => simp [rad, number, baseRad]
  | cons pe l ih =>
    rcases pe with ⟨p,e⟩
    rw [checkRow] at h
    have nn := (row_pos h.2.2.2.2.2).ne'
    have np : p ∉ (number l).primeFactors :=
      fun hm => h.1.coprime_iff_not_dvd.mp h.2.2.1 (Nat.dvd_of_mem_primeFactors hm)
    rw [number, baseRad, rad, Nat.primeFactors_mul (pow_ne_zero e h.1.ne_zero) nn,
      Nat.primeFactors_prime_pow h.2.1.ne' h.1, Finset.singleton_union,
      Finset.prod_insert np]
    exact congrArg (p * ·) (ih h.2.2.2.2.2)

theorem row_dvd {R : ℕ} {l : Tab} (h : checkRow R l)
    {n : ℕ} (hn : 2 ≤ n) (hg : good n) (hr : rad n = R) : number l ∣ n := by
  induction l with
  | nil => exact one_dvd n
  | cons pe l ih =>
    rcases pe with ⟨p,e⟩
    rw [checkRow] at h
    rw [number]
    have hp : p ∈ n.primeFactors := by
      have hpr := h.1.mem_primeFactors h.2.2.2.1
        (Nat.ne_of_gt (lt_of_lt_of_le (pow_pos h.1.pos _) h.2.2.2.2.1))
      rw [← hr, rad, Nat.primeFactors_prod (fun _ hm => Nat.prime_of_mem_primeFactors hm)] at hpr
      exact hpr
    have ht : p^e < p^(n.factorization p+1) :=
      lt_of_le_of_lt (hr ▸ h.2.2.2.2.1 : p^e ≤ rad n) (hg p hp)
    apply (h.2.2.1.pow_left e).mul_dvd_of_dvd_of_dvd _ (ih h.2.2.2.2.2)
    exact (h.1.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)).mpr
      (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right h.1.one_lt).mp ht))


theorem tie {n R : ℕ} (l : Tab) (hn : 2 ≤ n) (hp : Prim n) (hg : good n)
    (hr : rad n = R) (h : checkRow R l) (ht : 2 * number l ≤ tot l) :
    n = number l := by
  have hd := row_dvd h hn hg hr
  have hl := Nat.le_of_dvd (show 0 < n by omega) hd
  rcases hl.eq_or_lt with he|lt
  · exact he.symm
  · rw [← row_sig h] at ht
    exact (not_lt_of_ge ht (hp.2 _ (Nat.mem_properDivisors.mpr ⟨hd,lt⟩))).elim

theorem discard {n R : ℕ} (l dl : Tab) (hn : 2 ≤ n) (hp : Prim n) (hg : good n)
    (hr : rad n = R) (h : checkRow R l) (ht : 2 * number l ≤ tot l)
    (h' : checkRow R dl) (ht' : 2 * number dl ≤ tot dl)
    (hne : number l ≠ number dl) : False :=
  hne ((tie l hn hp hg hr h ht).symm.trans (tie dl hn hp hg hr h' ht'))

theorem up {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (h : 2*d ≤ sig d) : 2*(k*d) ≤ sig (k*d) := by
  have hsub : d.divisors.image (k * ·) ⊆ (k*d).divisors := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp hx).1,
      (Nat.mul_pos hk hd).ne'⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun a : ℕ => a) hsub
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hk he), ← Finset.mul_sum] at hle
  rw [mul_left_comm]
  exact le_trans (Nat.mul_le_mul_left k h) hle

theorem prim_of_drop {n : ℕ} (hn : 0 < n) (hs : 2*n ≤ sig n)
    (h : ∀ p ∈ n.primeFactors, sig (n/p) < 2*(n/p)) : Prim n := by
  refine ⟨hs, ?_⟩
  intro d hd
  obtain ⟨hdn,hlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨m,hm⟩ := hdn
  have hm1 : m ≠ 1 := by intro e; rw [hm,e,mul_one] at hlt; exact lt_irrefl _ hlt
  obtain ⟨p,hp,q,hq⟩ := Nat.exists_prime_and_dvd hm1
  have he : n = p * (q*d) := by rw [hm,hq, mul_comm d, mul_assoc]
  have hpn := hp.mem_primeFactors (show p ∣ n from ⟨q*d, he⟩) hn.ne'
  have hpd : 0 < d := Nat.pos_of_dvd_of_pos (by rw [hm]; exact dvd_mul_right d m) hn
  have hpq : 0 < q := by by_contra! eq; rw [he, Nat.eq_zero_of_le_zero eq] at hn; simp at hn
  have hlt' := h p hpn
  rw [Nat.div_eq_of_eq_mul_right hp.pos he] at hlt'
  exact lt_of_not_ge (fun hj => not_le_of_gt hlt' (up hpd hpq hj))

theorem val_ex {n p : ℕ} (hp : Nat.Prime p) (e : ℕ) (hn : 0 < n)
    (hd : p^e ∣ n) (hu : ¬p^(e+1) ∣ n) : powP n p = p^(e+1) := by
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at hd hu
  rw [powP, show n.factorization p = e by omega]

theorem rad_pf {n : ℕ} : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod (fun _ hm => Nat.prime_of_mem_primeFactors hm)

theorem row_pf {R : ℕ} {l : Tab} (h : checkRow R l)
    {p : ℕ} (hp : p ∈ (number l).primeFactors) : p ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [number] at hp
  | cons pe l ih =>
    rcases pe with ⟨q,e⟩
    rw [checkRow] at h
    rw [number, Nat.primeFactors_mul (pow_ne_zero e h.1.ne_zero)
      (row_pos h.2.2.2.2.2).ne', Nat.primeFactors_prime_pow h.2.1.ne' h.1,
      Finset.mem_union, Finset.mem_singleton] at hp
    rw [List.map_cons, List.mem_cons]
    exact hp.imp_right (ih h.2.2.2.2.2)

theorem bound_drop {R n p : ℕ} (l : Tab)
    (h : checkRow R l) (he : n / p = number l) (ht : tot l < 2 * number l) :
    sig (n/p) < 2*(n/p) := by
  rw [he, row_sig h]
  exact ht

theorem row0 : checkRow 195 [(3,4), (5,3), (13,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩

theorem row0d3 : checkRow 195 [(3,3), (5,3), (13,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩

theorem nope0 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 195) : False :=
  discard _ _ hn hp hg hr row0 (by decide +kernel) row0d3 (by decide +kernel) (by decide +kernel)

theorem row1 : checkRow 5187 [(3,7), (7,4), (13,3), (19,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc19, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem row1d3 : checkRow 5187 [(3,6), (7,4), (13,3), (19,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc19, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem row1d7 : checkRow 5187 [(3,7), (7,3), (13,3), (19,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc19, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem row1d13 : checkRow 5187 [(3,7), (7,4), (13,2), (19,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc19, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem row1d19 : checkRow 5187 [(3,7), (7,4), (13,3), (19,1)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc13, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc19, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem na : a = number [(3,7), (7,4), (13,3), (19,2)] := by decide +kernel
theorem rada : rad a = 5187 := by
  rw [na, row_rad row1]
  decide +kernel
theorem pfa {p : ℕ} (hp : p ∈ Nat.primeFactors a) : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 19 := by
  rw [na] at hp
  simpa using row_pf row1 hp
theorem prima : Prim a := by
  apply prim_of_drop (by decide +kernel)
  · rw [na, row_sig row1]
    decide +kernel
  intro p hp
  rcases pfa hp with rfl|rfl|rfl|rfl
  · exact bound_drop _ row1d3 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row1d7 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row1d13 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row1d19 (by decide +kernel) (by decide +kernel)
theorem lowa : ∀ p ∈ Nat.primeFactors a, 6561 ≤ powP a p := by
  intro p hp
  rcases pfa hp with rfl|rfl|rfl|rfl
  · rw [val_ex (n := a) pc3 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := a) pc7 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := a) pc13 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := a) pc19 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
theorem gooda : good a := by
  intro p hp
  rw [rada]
  exact lt_of_lt_of_le (by decide +kernel) (lowa p hp)
theorem ata : 3 ∈ Nat.primeFactors a ∧ powP a 3 = 6561 := by
  refine ⟨pc3.mem_primeFactors (by decide +kernel) (by decide +kernel), ?_⟩
  rw [val_ex (n := a) pc3 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem row2 : checkRow 64005 [(3,10), (5,6), (17,3), (251,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc251, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem row2d3 : checkRow 64005 [(3,9), (5,6), (17,3), (251,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc251, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩

theorem nope2 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 64005) : False :=
  discard _ _ hn hp hg hr row2 (by decide +kernel) row2d3 (by decide +kernel) (by decide +kernel)

theorem row3 : checkRow 1141967133868035 [(3,31), (5,21), (17,12), (257,6), (117163,2), (148727,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row3d3 : checkRow 1141967133868035 [(3,30), (5,21), (17,12), (257,6), (117163,2), (148727,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row3d5 : checkRow 1141967133868035 [(3,31), (5,20), (17,12), (257,6), (117163,2), (148727,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row3d17 : checkRow 1141967133868035 [(3,31), (5,21), (17,11), (257,6), (117163,2), (148727,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row3d257 : checkRow 1141967133868035 [(3,31), (5,21), (17,12), (257,5), (117163,2), (148727,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row3d117163 : checkRow 1141967133868035 [(3,31), (5,21), (17,12), (257,6), (117163,1), (148727,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row3d148727 : checkRow 1141967133868035 [(3,31), (5,21), (17,12), (257,6), (117163,2), (148727,1)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc117163, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc148727, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem nb : b = number [(3,31), (5,21), (17,12), (257,6), (117163,2), (148727,2)] := by decide +kernel
theorem radb : rad b = 1141967133868035 := by
  rw [nb, row_rad row3]
  decide +kernel
theorem pfb {p : ℕ} (hp : p ∈ Nat.primeFactors b) : p = 3 ∨ p = 5 ∨ p = 17 ∨ p = 257 ∨ p = 117163 ∨ p = 148727 := by
  rw [nb] at hp
  simpa using row_pf row3 hp
theorem primb : Prim b := by
  apply prim_of_drop (by decide +kernel)
  · rw [nb, row_sig row3]
    decide +kernel
  intro p hp
  rcases pfb hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound_drop _ row3d3 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row3d5 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row3d17 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row3d257 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row3d117163 (by decide +kernel) (by decide +kernel)
  · exact bound_drop _ row3d148727 (by decide +kernel) (by decide +kernel)
theorem lowb : ∀ p ∈ Nat.primeFactors b, 1608316251049747 ≤ powP b p := by
  intro p hp
  rcases pfb hp with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [val_ex (n := b) pc3 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := b) pc5 21 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := b) pc17 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := b) pc257 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := b) pc117163 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [val_ex (n := b) pc148727 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    decide +kernel
theorem goodb : good b := by
  intro p hp
  rw [radb]
  exact lt_of_lt_of_le (by decide +kernel) (lowb p hp)
theorem atb : 117163 ∈ Nat.primeFactors b ∧ powP b 117163 = 1608316251049747 := by
  refine ⟨pc117163.mem_primeFactors (by decide +kernel) (by decide +kernel), ?_⟩
  rw [val_ex (n := b) pc117163 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem row4 : checkRow 6992962170388485 [(3,33), (5,22), (17,12), (353,6), (929,5), (83623931,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc353, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc929, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc83623931, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row4d3 : checkRow 6992962170388485 [(3,32), (5,22), (17,12), (353,6), (929,5), (83623931,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc353, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc929, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc83623931, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem nope4 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 6992962170388485) : False :=
  discard _ _ hn hp hg hr row4 (by decide +kernel) row4d3 (by decide +kernel) (by decide +kernel)

theorem row5 : checkRow 18446744047939747845 [(3,40), (5,27), (17,15), (257,7), (65537,3), (4294967291,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc65537, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc4294967291, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem row5d3 : checkRow 18446744047939747845 [(3,39), (5,27), (17,15), (257,7), (65537,3), (4294967291,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc65537, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc4294967291, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩

theorem nope5 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 18446744047939747845) : False :=
  discard _ _ hn hp hg hr row5 (by decide +kernel) row5d3 (by decide +kernel) (by decide +kernel)

theorem row6 : checkRow 482093278843953165107205 [(3,49), (5,33), (17,19), (257,9), (70607,4), (919901,3), (113258009,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc70607, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc919901, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc113258009, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩⟩

theorem row6d3 : checkRow 482093278843953165107205 [(3,48), (5,33), (17,19), (257,9), (70607,4), (919901,3), (113258009,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc70607, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc919901, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc113258009, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩⟩

theorem nope6 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 482093278843953165107205) : False :=
  discard _ _ hn hp hg hr row6 (by decide +kernel) row6d3 (by decide +kernel) (by decide +kernel)

theorem row7 : checkRow 3658018932844533311864835 [(3,51), (5,35), (17,19), (353,9), (929,8), (104499937,3), (418600093,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc353, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc929, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc104499937, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc418600093, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩⟩

theorem row7d5 : checkRow 3658018932844533311864835 [(3,51), (5,34), (17,19), (353,9), (929,8), (104499937,3), (418600093,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc353, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc929, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc104499937, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc418600093, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩⟩

theorem nope7 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 3658018932844533311864835) : False :=
  discard _ _ hn hp hg hr row7 (by decide +kernel) row7d5 (by decide +kernel) (by decide +kernel)

theorem row8 : checkRow 202317618492499837497376768005 [(3,61), (5,41), (17,23), (257,12), (65951,6), (10414721,4), (4494603392933,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc65951, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc10414721, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc4494603392933, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩⟩

theorem row8d3 : checkRow 202317618492499837497376768005 [(3,60), (5,41), (17,23), (257,12), (65951,6), (10414721,4), (4494603392933,2)] :=
  ⟨pc3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc17, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc257, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc65951, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc10414721, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨pc4494603392933, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trivial⟩⟩⟩⟩⟩⟩⟩

theorem nope8 {n : ℕ} (hn : 2 ≤ n) (hp : Prim n) (hg : good n) (hr : rad n = 202317618492499837497376768005) : False :=
  discard _ _ hn hp hg hr row8 (by decide +kernel) row8d3 (by decide +kernel) (by decide +kernel)

end FC

open FC

theorem finiteCases (n : ℕ) (hn : 2 ≤ n) (hp : Prim n) (hg : good n)
    (hl : Listed (rad n)) : n = a ∨ n = b := by
  simp only [Listed, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with h | h | h | h | h | h | h | h | h
  · exact (nope0 hn hp hg h).elim
  · exact (nope2 hn hp hg h).elim
  · exact Or.inl ((tie _ hn hp hg h row1 (by decide +kernel)).trans (by decide +kernel : number [(3,7), (7,4), (13,3), (19,2)] = a))
  · exact Or.inr ((tie _ hn hp hg h row3 (by decide +kernel)).trans (by decide +kernel : number [(3,31), (5,21), (17,12), (257,6), (117163,2), (148727,2)] = b))
  · exact (nope5 hn hp hg h).elim
  · exact (nope4 hn hp hg h).elim
  · exact (nope8 hn hp hg h).elim
  · exact (nope6 hn hp hg h).elim
  · exact (nope7 hn hp hg h).elim

theorem examplesAndBound (n : ℕ) (_hn : 2 ≤ n)
    (classify : Prim n → good n → n = a ∨ n = b) :
    ((Prim n ∧ good n) ↔ n = a ∨ n = b) ∧
    (Prim n →
      (∃ p ∈ n.primeFactors, powP n p * rad b ≤ 117163^3 * rad n) ∧
      ((∀ p ∈ n.primeFactors, 117163^3 * rad n ≤ powP n p * rad b) ↔ n = b)) := by
  constructor
  · constructor
    · exact fun h => classify h.1 h.2
    · rintro (rfl|rfl)
      · exact ⟨prima, gooda⟩
      · exact ⟨primb, goodb⟩
  intro hp
  by_cases he : n = b
  · subst n
    refine ⟨⟨117163, atb.1, ?_⟩, fun _ => rfl, ?_⟩
    · rw [atb.2, radb]
      decide +kernel
    · intro _ p h
      exact Nat.mul_le_mul_right _ (lowb p h)
  have hs : ∃ p ∈ n.primeFactors, powP n p * rad b < 117163^3 * rad n := by
    by_cases hg : good n
    · obtain rfl := (classify hp hg).resolve_right he
      refine ⟨3, ata.1, ?_⟩
      rw [ata.2, radb, rada]
      decide +kernel
    · simp only [good, not_forall, not_lt] at hg
      obtain ⟨p,hp',hlt⟩ := hg
      have hr : 0 < rad n :=
        Finset.prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
      refine ⟨p,hp', lt_of_le_of_lt (Nat.mul_le_mul_right _ hlt) ?_⟩
      rw [mul_comm (rad n), radb]
      exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) hr
  obtain ⟨p,hpm,hlt⟩ := hs
  exact ⟨⟨p,hpm,hlt.le⟩, fun h => (not_le_of_gt hlt (h p hpm)).elim, fun h => (he h).elim⟩

end Zed08
