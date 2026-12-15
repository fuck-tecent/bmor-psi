import Conjectures.Erdos.Oai14Nagell.Analysis
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace NagellAssembly

def repunit (x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, x^i

def Listed (x y n q : ℕ) : Prop :=
  (x,y,n,q) = (3,11,5,2) ∨
  (x,y,n,q) = (7,20,4,2) ∨
  (x,y,n,q) = (18,7,3,3)

def PrimeClassification : Prop :=
  ∀ x y n p : ℕ, 1 < x → 1 < y → 2 < n → p.Prime →
    repunit x n = y^p → Listed x y n p

theorem root_exponent_one (y m : ℕ) (hy : 1 < y) (hm : 1 ≤ m)
    (he : y^m = 7 ∨ y^m = 11 ∨ y^m = 20) : m = 1 := by
  have hu : y^m ≤ 20 := by rcases he with h|h|h <;> omega
  have y20 : y ≤ 20 := calc
    y = y^1 := by simp
    _ ≤ y^m := by gcongr <;> omega
    _ ≤ 20 := hu
  have m5 : m < 5 := by
    by_contra! hn
    have hh : (2 : ℕ)^5 ≤ y^m := by gcongr <;> omega
    norm_num at hh
    omega
  interval_cases m <;> interval_cases y <;> norm_num at *

theorem classify_of_prime (hprime : PrimeClassification)
    (x y n q : ℕ) (hx : 1 < x) (hy : 1 < y)
    (hn : 2 < n) (hq : 2 ≤ q) (he : repunit x n = y^q) :
    Listed x y n q := by
  obtain ⟨p,hp,hmul⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  obtain ⟨m,hqm⟩ := hmul
  have hm : 1 ≤ m := by
    by_contra! hm
    have hz : m = 0 := by omega
    simp [hz] at hqm
    omega
  have hyp : 1 < y^m := one_lt_pow₀ hy (by omega)
  have he' : repunit x n = (y^m)^p := by
    rw [← pow_mul, mul_comm m p, ← hqm]
    exact he
  have h := hprime x (y^m) n p hx hyp hn hp he'
  have roots : y^m = 7 ∨ y^m = 11 ∨ y^m = 20 := by
    unfold Listed at h
    rcases h with h|h|h <;> simp only [Prod.mk.injEq] at h
    · exact .inr (.inl h.2.1)
    · exact .inr (.inr h.2.1)
    · exact .inl h.2.1
  have m1 := root_exponent_one y m hy hm roots
  have qp : q = p := by simpa [m1] using hqm
  simpa [m1, qp] using h

theorem listed_satisfies (x y n q : ℕ) (h : Listed x y n q) :
    repunit x n = y^q := by
  unfold Listed at h
  rcases h with h|h|h <;> simp only [Prod.mk.injEq] at h
  all_goals
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    norm_num [repunit, Finset.sum_range_succ]

theorem equivalence_of_prime (hprime : PrimeClassification)
    (x y n q : ℕ) (hx : 1 < x) (hy : 1 < y)
    (hn : 2 < n) (hq : 2 ≤ q) :
    (repunit x n = y^q ↔ Listed x y n q) :=
  ⟨classify_of_prime hprime x y n q hx hy hn hq, listed_satisfies x y n q⟩

def RepunitWitness : Prop :=
  ∀ x n : ℕ, 2 ≤ x → 12 ≤ n →
    ∃ l : ℕ, l.Prime ∧
      ((repunit x n).factorization l = 1 ∨ (repunit x n).factorization l = 2)

theorem short_of_power (hrep : RepunitWitness)
    (x y n p : ℕ) (hx : 1 < x) (hp : 3 ≤ p)
    (he : repunit x n = y^p) : n < 12 := by
  by_contra! hn
  obtain ⟨l,hl,horder⟩ := hrep x n (by omega) hn
  rw [he, Nat.factorization_pow] at horder
  simp only [Finsupp.smul_apply, smul_eq_mul] at horder
  by_cases hzero : y.factorization l = 0
  · simp [hzero] at horder
  · have hk : 1 ≤ y.factorization l := Nat.one_le_iff_ne_zero.mpr hzero
    have hh : 3 ≤ p * y.factorization l := by nlinarith
    omega


def SquareClassification : Prop :=
  ∀ x y n : ℕ, 1 < x → 1 < y → 2 < n → repunit x n = y^2 →
    (x,y,n) = (3,11,5) ∨ (x,y,n) = (7,20,4)

def OddPrimeSmallClassification : Prop :=
  ∀ x y n p : ℕ, 1 < x → 1 < y → 2 < n → n < 12 →
    p.Prime → 3 ≤ p → repunit x n = y^p →
      (x,y,n,p) = (18,7,3,3)

theorem prime_of_cases (hrep : RepunitWitness)
    (hsquare : SquareClassification) (hsmall : OddPrimeSmallClassification) :
    PrimeClassification := by
  intro x y n p hx hy hn hp he
  by_cases hp2 : p = 2
  · subst p
    obtain h|h := hsquare x y n hx hy hn he
    · exact Or.inl (by simpa only [Prod.mk.injEq, and_true] using h)
    · exact Or.inr (Or.inl (by simpa only [Prod.mk.injEq, and_true] using h))
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hn12 := short_of_power hrep x y n p hx hp3 he
    exact Or.inr (Or.inr (hsmall x y n p hx hy hn hn12 hp hp3 he))

theorem complete_of_cases (hrep : RepunitWitness)
    (hsquare : SquareClassification) (hsmall : OddPrimeSmallClassification) :
    ∀ x y n q : ℕ, 1 < x → 1 < y → 2 < n → 2 ≤ q →
      (repunit x n = y^q ↔ Listed x y n q) :=
  equivalence_of_prime (prime_of_cases hrep hsquare hsmall)

end NagellAssembly



namespace NagellComposite

def repunit (x n : ℕ) : ℕ := ∑ i ∈ Finset.range n, x^i

theorem repunit_congr {x z m : ℕ} (h : Nat.ModEq m x z) (n : ℕ) :
    Nat.ModEq m (repunit x n) (repunit z n) := by
  induction n with
  | zero => simp [repunit, Nat.ModEq]
  | succ n ih =>
    simpa only [repunit, Finset.sum_range_succ] using ih.add (h.pow n)

theorem coprime_of_mod_prime {a b l : ℕ} (hl : l.Prime) (ha : ¬ l ∣ a)
    (hb : Nat.ModEq a b l) : a.Coprime b := by
  have hd : Nat.gcd a b ∣ l :=
    (hb.dvd_iff (Nat.gcd_dvd_left a b)).mp (Nat.gcd_dvd_right a b)
  rcases (Nat.dvd_prime hl).mp hd with h | h
  · exact h
  · exact False.elim (ha (h ▸ Nat.gcd_dvd_left a b))

theorem factor_of_power {a b y p : ℕ} (hcop : a.Coprime b)
    (he : a*b = y^p) : ∃ u : ℕ, a = u^p := by
  apply exists_eq_pow_of_mul_eq_pow ?_ he
  change IsUnit (Nat.gcd a b)
  rw [hcop.gcd_eq_one]
  exact isUnit_one

theorem large_root {a u p : ℕ} (ha : 1 < a) (he : a = u^p) : 1 < u := by
  by_contra! hu
  have hh : u^p ≤ (1:ℕ)^p := by gcongr
  simp only [one_pow] at hh
  omega

theorem odd_repunit_coprime (x m : ℕ) (hx : 1 < x) (hm : m=3 ∨ m=5) :
    (repunit x m).Coprime (x^m+1) := by
  have hpow : x^m = repunit x m*(x-1)+1 := by
    rcases hm with rfl|rfl
    all_goals
      have hx0 : x = (x-1)+1 := by omega
      conv_lhs => rw [hx0]
      conv_rhs => lhs; lhs; rw [hx0]
      norm_num [repunit, Finset.sum_range_succ]
      ring
  have hmod : Nat.ModEq (repunit x m) (x^m+1) 2 := by
    rw [hpow]
    have h : Nat.ModEq (repunit x m) (repunit x m*(x-1)+2) 2 := Nat.ModEq.modulus_mul_add
    simpa only [Nat.add_assoc, Nat.reduceAdd] using h
  apply coprime_of_mod_prime (by decide : Nat.Prime 2) ?_ hmod
  intro hd
  have hm2 := repunit_congr (Nat.mod_modEq x 2) m
  have hx2 : x % 2 < 2 := Nat.mod_lt x (by norm_num)
  rcases hm with rfl|rfl
  all_goals
    interval_cases hr : x % 2 <;>
      norm_num [hr, repunit, Finset.sum_range_succ, Nat.ModEq] at hm2
    all_goals
      have hz := Nat.mod_eq_zero_of_dvd hd
      norm_num [repunit, Finset.sum_range_succ] at hz
      omega

theorem no_cube_between (y a v : ℕ) (hlo : a^3 < v) (hhi : v < (a+1)^3)
    (he : y^3 = v) : False := by
  by_cases hy : y ≤ a
  · have hh : y^3 ≤ a^3 := by gcongr
    omega
  · have hh : (a+1)^3 ≤ y^3 := by gcongr <;> omega
    omega

def ThreeClassification : Prop :=
  ∀ x y p : ℕ, 1 < x → 1 < y → p.Prime → 3 ≤ p →
    repunit x 3 = y^p → (x,y,p) = (18,7,3)

def FiveExclusion : Prop :=
  ∀ x y p : ℕ, 1 < x → 1 < y → p.Prime → 3 ≤ p →
    repunit x 5 = y^p → False

theorem no_six (hthree : ThreeClassification)
    (x y p : ℕ) (hx : 1 < x) (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : repunit x 6 = y^p) : False := by
  have hprod : repunit x 3*(x^3+1) = y^p := by
    rw [← he]
    norm_num [repunit, Finset.sum_range_succ]
    ring
  obtain ⟨u,hu⟩ := factor_of_power (odd_repunit_coprime x 3 hx (Or.inl rfl)) hprod
  have hbig : 1 < repunit x 3 := by
    norm_num [repunit, Finset.sum_range_succ]
    nlinarith
  have hc := hthree x u p hx (large_root hbig hu) hp hp3 hu
  simp only [Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl, rfl⟩
  norm_num [repunit, Finset.sum_range_succ] at he
  exact no_cube_between y 126 2000719 (by norm_num) (by norm_num) he.symm

theorem no_ten (hfive : FiveExclusion)
    (x y p : ℕ) (hx : 1 < x) (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : repunit x 10 = y^p) : False := by
  have hprod : repunit x 5*(x^5+1) = y^p := by
    rw [← he]
    norm_num [repunit, Finset.sum_range_succ]
    ring
  obtain ⟨u,hu⟩ := factor_of_power (odd_repunit_coprime x 5 hx (Or.inr rfl)) hprod
  have hbig : 1 < repunit x 5 := by
    norm_num [repunit, Finset.sum_range_succ]
    nlinarith
  exact hfive x u p hx (large_root hbig hu) hp hp3 hu

theorem nine_mod (x : ℕ) (hx : x % 3=1) :
    Nat.ModEq 27 (repunit x 9) 9 := by
  have hfin : ∀ a : Fin 27, a.val % 3=1 → repunit a.val 9 % 27=9 := by decide +kernel
  have hx27 : (x % 27) % 3=1 := by omega
  have hh : repunit (x % 27) 9 % 27=9 := hfin ⟨x % 27, Nat.mod_lt x (by norm_num)⟩ hx27
  have hc := repunit_congr (Nat.mod_modEq x 27) 9
  change repunit (x % 27) 9 % 27 = repunit x 9 % 27 at hc
  change repunit x 9 % 27 = 9 % 27
  omega

theorem no_nine_ramified (x y p : ℕ) (hx : x % 3=1) (hp3 : 3≤ p)
    (he : repunit x 9=y^p) : False := by
  have hm := nine_mod x hx
  have h3 : 3 ∣ y^p := by
    rw [← he]
    exact (hm.dvd_iff (by norm_num : 3∣27)).mpr (by norm_num : 3∣9)
  have hy3 : 3∣y := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3
  have hy27 : 27∣y^3 := by
    obtain ⟨z,rfl⟩ := hy3
    exact ⟨z^3,by ring⟩
  have hp27 : 27∣y^p := dvd_trans hy27 (pow_dvd_pow y hp3)
  have hzero : y^p % 27=0 := Nat.mod_eq_zero_of_dvd hp27
  change repunit x 9 % 27=9 % 27 at hm
  rw [he] at hm
  omega

theorem nine_coprime (x : ℕ) (hx : 1< x) (hnot : x % 3≠1) :
    (repunit x 3).Coprime (repunit (x^3) 3) := by
  have hpow : x^3 = repunit x 3*(x-1)+1 := by
    have hx0 : x = (x-1)+1 := by omega
    conv_lhs => rw [hx0]
    conv_rhs => lhs; lhs; rw [hx0]
    norm_num [repunit, Finset.sum_range_succ]
    ring
  have hm : Nat.ModEq (repunit x 3) (x^3) 1 := by
    rw [hpow]
    exact Nat.ModEq.modulus_mul_add
  have hb := repunit_congr hm 3
  have hone : repunit 1 3 = 3 := by norm_num [repunit, Finset.sum_range_succ]
  rw [hone] at hb
  apply coprime_of_mod_prime (by decide : Nat.Prime 3) ?_ hb
  intro hd
  have hres := repunit_congr (Nat.mod_modEq x 3) 3
  have hr : x % 3 < 3 := Nat.mod_lt x (by norm_num)
  interval_cases ha : x % 3
  all_goals
    norm_num [ha, repunit, Finset.sum_range_succ, Nat.ModEq] at hres
    have hz := Nat.mod_eq_zero_of_dvd hd
    norm_num [repunit, Finset.sum_range_succ] at hz
    omega

theorem no_nine (hthree : ThreeClassification)
    (x y p : ℕ) (hx : 1 < x) (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : repunit x 9 = y^p) : False := by
  by_cases hx3 : x % 3=1
  · exact no_nine_ramified x y p hx3 hp3 he
  have hprod : repunit x 3 * repunit (x^3) 3 = y^p := by
    rw [← he]
    norm_num [repunit, Finset.sum_range_succ]
    ring
  obtain ⟨u,hu⟩ := factor_of_power (nine_coprime x hx hx3) hprod
  have hbig : 1 < repunit x 3 := by
    norm_num [repunit, Finset.sum_range_succ]
    nlinarith
  have hc := hthree x u p hx (large_root hbig hu) hp hp3 hu
  simp only [Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl,rfl⟩
  norm_num [repunit, Finset.sum_range_succ] at he
  exact no_cube_between y 2268 11668193551 (by norm_num) (by norm_num) he.symm

end NagellComposite

namespace NagellAssembly

def NoLength (m : ℕ) : Prop :=
  ∀ x y p : ℕ, 1 < x → 1 < y → p.Prime → 3 ≤ p →
    repunit x m = y^p → False

theorem small_from_branches
    (hthree : NagellComposite.ThreeClassification)
    (hfour : NoLength 4) (hfive : NoLength 5)
    (hseven : NoLength 7) (height : NoLength 8) (heleven : NoLength 11) :
    OddPrimeSmallClassification := by
  intro x y n p hx hy hn hn12 hp hp3 he
  interval_cases n
  · have hh := hthree x y p hx hy hp hp3 he
    simp only [Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl,rfl⟩
    rfl
  · exact False.elim (hfour x y p hx hy hp hp3 he)
  · exact False.elim (hfive x y p hx hy hp hp3 he)
  · exact False.elim (NagellComposite.no_six hthree x y p hx hp hp3 he)
  · exact False.elim (hseven x y p hx hy hp hp3 he)
  · exact False.elim (height x y p hx hy hp hp3 he)
  · exact False.elim (NagellComposite.no_nine hthree x y p hx hp hp3 he)
  · exact False.elim (NagellComposite.no_ten hfive x y p hx hp hp3 he)
  · exact False.elim (heleven x y p hx hy hp hp3 he)

theorem all_from_branches (hrep : RepunitWitness)
    (hsquare : SquareClassification)
    (hthree : NagellComposite.ThreeClassification)
    (hfour : NoLength 4) (hfive : NoLength 5)
    (hseven : NoLength 7) (height : NoLength 8) (heleven : NoLength 11) :
    ∀ x y n q : ℕ, 1 < x → 1 < y → 2 < n → 2 ≤ q →
      (repunit x n = y^q ↔ Listed x y n q) :=
  complete_of_cases hrep hsquare (small_from_branches hthree hfour hfive hseven height heleven)

end NagellAssembly
