import Conjectures.Erdos.Ms19PortraitGap.Fourier
import Mathlib.Algebra.Ring.Periodic

/-!
A linear difference that vanishes on every proper divisor period.
Its translates cannot form a nonzero geometric progression with a
rational ratio when n is at least three.
-/
namespace Portrait
open Finset Sieve

lemma shorten_prime {n d : ℕ} (hd : d ∣ n) (h : d < n) :
    ∃ p ∈ n.primeFactors, d ∣ n/p := by
  have he : n/d ≠ 1 := by
    intro hone
    have := Nat.mul_div_cancel' hd
    rw [hone,mul_one] at this
    omega
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
  have e := (Nat.dvd_div_iff_mul_dvd hd).mp hpd
  have hpn : p ∣ n := dvd_trans (dvd_mul_left _ _) e
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩,?_⟩
  rw [Nat.dvd_div_iff_mul_dvd hpn,mul_comm]
  exact e

section
variable {K : Type} [CommRing K]

def differences (n : ℕ) (s : Finset ℕ) (x : ℕ → K) (i : ℕ) : K :=
  ∑ t ∈ s.powerset, (-1:K)^t.card * x (i+offset n t)

def signal (n : ℕ) (x : ℕ → K) : ℕ → K := differences n n.primeFactors x

def combo (n : ℕ) (x : ℕ → K) (a b : ℤ) : K :=
  a * signal n x 0 + b * signal n x 1

lemma map_signal {L : Type} [CommRing L] (f : K →+* L) (n i : ℕ) (x : ℕ → K) :
    f (signal n x i) = signal n (f ∘ x) i := by simp [signal,differences,map_sum]

lemma map_combo {L : Type} [CommRing L] (f : K →+* L) (n : ℕ) (x : ℕ → K) (a b : ℤ) :
    f (combo n x a b) = combo n (f ∘ x) a b := by simp [combo,map_signal]

lemma insert_diff (n : ℕ) (x : ℕ → K) (i : ℕ) {p : ℕ} {s : Finset ℕ} (hp : p ∉ s) :
    differences n (insert p s) x i =
      differences n s x i - differences n s x (i+n/p) := by
  unfold differences
  rw [sum_powerset_insert hp,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have e : p ∉ t := fun h => hp ((mem_powerset.mp ht) h)
  rw [card_insert_of_notMem e,pow_succ,offset,sum_insert e,← Nat.add_assoc]
  unfold offset
  ring

lemma signal_diff {n p : ℕ} (hp : p ∈ n.primeFactors) (x : ℕ → K) (i : ℕ) :
    signal n x i =
      differences n (n.primeFactors.erase p) x i -
      differences n (n.primeFactors.erase p) x (i+n/p) := by
  simpa [signal,insert_erase hp] using
    insert_diff n x i (notMem_erase p n.primeFactors)

lemma periodic_diff {d : ℕ} {x : ℕ → K} (h : Function.Periodic x d)
    (n : ℕ) (s : Finset ℕ) : Function.Periodic (differences n s x) d := by
  intro i
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.add_right_comm, h (i+offset n t)]

lemma signal_zero {d n : ℕ} {x : ℕ → K} (h : Function.Periodic x d)
    (hd : d ∣ n) (hne : d < n) (i : ℕ) : signal n x i = 0 := by
  obtain ⟨p,hp,k,hk⟩ := shorten_prime hd hne
  rw [signal_diff hp,hk,Nat.mul_comm]
  have e := (periodic_diff h n (n.primeFactors.erase p)).nat_mul k i
  simp only [Nat.cast_id] at e
  rw [e,sub_self]

lemma sum_signal {n p : ℕ} (hp : p ∈ n.primeFactors) {x : ℕ → K}
    (hx : Function.Periodic x n) :
    ∑ k ∈ range p, signal n x (k*(n/p)) = 0 := by
  let a := differences n (n.primeFactors.erase p) x
  let f (k : ℕ) := a (k*(n/p))
  have h (k : ℕ) : signal n x (k*(n/p)) = -(f (k+1)-f k) := by
    rw [signal_diff hp,neg_sub]
    simp [a,f,Nat.succ_mul]
  simp_rw [h]
  rw [sum_neg_distrib,sum_range_sub]
  unfold f
  rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1,zero_mul]
  have e : a n = a 0 := by simpa using periodic_diff hx n (n.primeFactors.erase p) 0
  rw [e,sub_self,neg_zero]

end

lemma small_order {r : ℚ} {n : ℕ} (h : r^n = 1) (hn : 3 ≤ n) :
    orderOf r < n := by
  have h' : |r| ^ n = |(1:ℚ)| ^ n := by rw [← abs_pow,h,abs_one,one_pow]
  have h'' := (pow_left_inj₀ (abs_nonneg r) (abs_nonneg 1) (by omega : n ≠ 0)).mp h'
  have he : r^2 = 1 := by rw [← sq_abs,h'',abs_one,one_pow]
  have := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_iff_pow_eq_one.mpr he)
  omega

lemma no_ratio {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : 3 ≤ n) (x : ℕ → K)
    (hx : Function.Periodic x n) (h0 : signal n x 0 ≠ 0) (r : ℚ)
    (e : ∀ i, signal n x (i+1) = (r:K) * signal n x i) : False := by
  have u (i : ℕ) : signal n x i = (r:K)^i*signal n x 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [e,ih,pow_succ']; ring
  have hperiod : signal n x n = signal n x 0 := by
    simpa [signal] using periodic_diff hx n n.primeFactors 0
  have hpow : (r:K)^n = 1 :=
    mul_right_cancel₀ h0 ((u n).symm.trans (hperiod.trans (one_mul _).symm))
  have hrat : r^n = 1 := by exact_mod_cast hpow
  obtain ⟨p,hp,hd⟩ := shorten_prime (orderOf_dvd_iff_pow_eq_one.mpr hrat) (small_order hrat hn)
  have hdiv : (r:K)^(n/p) = 1 := by exact_mod_cast orderOf_dvd_iff_pow_eq_one.mp hd
  have eq (k : ℕ) : signal n x (k*(n/p)) = signal n x 0 := by
    rw [u,Nat.mul_comm,pow_mul,hdiv,one_pow,one_mul]
  have hsum := sum_signal hp hx
  simp_rw [eq] at hsum
  have hp' : (p:K) ≠ 0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
  simp [nsmul_eq_mul,hp',h0] at hsum

end Portrait
