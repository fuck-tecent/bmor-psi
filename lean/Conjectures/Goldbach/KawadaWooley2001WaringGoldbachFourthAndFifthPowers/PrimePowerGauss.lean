import Mathlib
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

section
namespace KawadaWooley.QuinticWeight
open Finset
noncomputable section

/-- Local correction to p^{-e/5} in the weight w₅ of (2.2). -/
def correction (p e : ℕ) : ℝ :=
  if e % 5 = 0 then 1 else if e % 5 = 1 then 5*(p:ℝ)^(-(3/10):ℝ)
  else (p:ℝ)^(((e % 5:ℕ):ℝ)/5-1)

def w5 (q : ℕ) : ℝ := (q:ℝ)^(-(1/5):ℝ)*q.factorization.prod correction

@[simp] theorem w5_one : w5 1=1 := by simp [w5]

theorem w5_coprime {a b : ℕ} (h : a.Coprime b) : w5 (a*b)=w5 a*w5 b := by
  rw [w5,w5,w5,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Nat.factorization_mul_of_coprime h,Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]
  ring

private theorem correction_nonneg (p e : ℕ) : 0 ≤ correction p e := by
  unfold correction
  split_ifs <;> positivity

theorem w5_nonneg (q : ℕ) : 0 ≤ w5 q := by
  rw [w5,Nat.prod_factorization_eq_prod_primeFactors]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (prod_nonneg fun p _ => correction_nonneg _ _)

/-- The prescribed values at every positive prime power. -/
theorem w5_prime_power {p : ℕ} (hp : p.Prime) (u v : ℕ) (hv : 1 ≤ v) (hv' : v ≤ 5) :
    w5 (p^(5*u+v)) = if v=1 then 5*(p:ℝ)^(-(u:ℝ)-1/2) else (p:ℝ)^(-(u:ℝ)-1) := by
  have he : 5*u+v ≠ 0 := by omega
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [w5,Nat.prod_factorization_eq_prod_primeFactors,Nat.primeFactors_prime_pow he hp,prod_singleton,
    Nat.factorization_pow_self hp,Nat.cast_pow,← Real.rpow_natCast_mul hpr.le]
  interval_cases v <;> simp only [correction,Nat.mul_add_mod_self_left,Nat.reduceMod,
    Nat.reduceEqDiff,ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one]
  · rw [←mul_assoc,mul_comm _ 5,mul_assoc,←Real.rpow_add hpr]
    congr 2
    ring
  · rw [←Real.rpow_add hpr]; congr 1 <;> ring
  · rw [←Real.rpow_add hpr]; congr 1 <;> ring
  · rw [←Real.rpow_add hpr]; congr 1 <;> ring
  · congr 1 <;> ring

private theorem corr_le (p e : ℕ) (hp : p.Prime) : correction p e ≤ if p<3125 then (5:ℝ) else 1 := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hp0 := zero_lt_one.trans_le hp1
  have hv : ((e % 5:ℕ):ℝ) ≤ 5 := by exact_mod_cast (Nat.mod_lt e (by decide : 0<5)).le
  have hother := Real.rpow_le_one_of_one_le_of_nonpos hp1 (show ((e % 5:ℕ):ℝ)/5-1 ≤ 0 by linarith)
  have hexp := Real.rpow_le_one_of_one_le_of_nonpos hp1 (show -(3/10:ℝ) ≤ 0 by norm_num)
  by_cases h : p<3125
  · rw [ite_eq_left h]
    unfold correction
    split_ifs <;> linarith
  · rw [ite_eq_right h]
    have hb : (5:ℝ)^5 ≤ p := by norm_num; exact_mod_cast le_of_not_gt h
    have hroot : 5 ≤ (p:ℝ)^(1/5:ℝ) := by
      apply (le_of_eq _).trans (Real.rpow_le_rpow (by norm_num) hb (by norm_num : (0:ℝ) ≤ 1/5))
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 5)]
      norm_num
    have hsmall : 5*(p:ℝ)^(-(3/10):ℝ) ≤ 1 := by
      rw [Real.rpow_neg hp0.le,←div_eq_mul_inv,div_le_one (Real.rpow_pos_of_pos hp0 _)]
      exact hroot.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
    unfold correction
    split_ifs <;> linarith

theorem w5_upper (q : ℕ) : w5 q ≤ 5^3125*(q:ℝ)^(-(1/5):ℝ) := by
  rw [w5,Nat.prod_factorization_eq_prod_primeFactors,mul_comm (5^3125)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  calc _ ≤ ∏ p ∈ q.primeFactors, if p<3125 then (5:ℝ) else 1 :=
         prod_le_prod₀ (fun _ _ => correction_nonneg _ _) fun p h => corr_le _ _ (Nat.prime_of_mem_primeFactors h)
       _ = 5^((q.primeFactors.filter fun p => p<3125).card) := by rw [←prod_filter]; simp
       _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((card_le_card (t:=range 3125)
         (fun p h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _))

end
end KawadaWooley.QuinticWeight
end

section
noncomputable section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical

/-- All prime divisors of n are at least z. The unit is rough at every cutoff. -/
def rough (z n : ℕ) : Prop := ∀ p : ℕ,p.Prime → p∣n → z ≤ p

def sift (z n : ℕ) (w : ℂ) := if rough z n then w else 0

def factorTerm (p n : ℕ) (w : ℂ) := if p∣n then sift p (n/p) w else 0

theorem rough_iff {z n : ℕ} : rough z n ↔ n=1 ∨ z ≤ n.minFac := Nat.le_minFac.symm

theorem rough_mono {a b n : ℕ} (h : a ≤ b) (hr : rough b n) : rough a n :=
  fun p hp hd => h.trans (hr p hp hd)

theorem rough_prime {p j : ℕ} (h : p ≤ j) (hj : j.Prime) : rough p j :=
  rough_iff.mpr (Or.inr (by simpa only [hj.minFac_eq] using h))

theorem least_at_factor {p n : ℕ} (hn : n≠1) (hp : p.Prime) (hd : p∣n) :
    rough p (n/p) ↔ n.minFac=p := by
  constructor
  · intro hr
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    have hq := Nat.minFac_prime hn
    have hdiv : n.minFac∣p*(n/p) := by rw [Nat.mul_div_cancel' hd];exact Nat.minFac_dvd _
    rcases (Nat.Prime.dvd_mul hq).mp hdiv with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm.le
    · exact hr _ hq h
  · intro he q hq hdiv
    rw [←he]
    apply Nat.minFac_le_of_dvd hq.two_le
    exact dvd_trans hdiv (Nat.div_dvd_of_dvd hd)

theorem factor_term_eq {n p : ℕ} (hn : n≠1) (hp : p.Prime) (w : ℂ) :
    factorTerm p n w=if p=n.minFac then w else 0 := by
  by_cases hd : p∣n
  · simp only [factorTerm,hd,↓reduceIte,sift,least_at_factor hn hp hd,eq_comm (a:=n.minFac) (b:=p)]
  · have h : p≠n.minFac := fun e => hd (e ▸ Nat.minFac_dvd n)
    simp [factorTerm,hd,h]

/-- Buchstab's identity with integer inclusive lower cutoff and strictly
exclusive upper cutoff, weighted by any fixed complex number. -/
theorem buchstab_step {n l u : ℕ} (hlu : l ≤ u) (w : ℂ) :
    sift u n w=sift l n w-
      ∑ p∈(Ico l u).filter Nat.Prime,factorTerm p n w := by
  by_cases h1 : n=1
  · subst n
    have hr (z : ℕ) : rough z 1 := rough_iff.mpr (Or.inl rfl)
    have hf (p : ℕ) (hp : p∈(Ico l u).filter Nat.Prime) : factorTerm p 1 w=0 := by
      have hnp := (mem_filter.mp hp).2
      have hd : ¬p∣1 := fun h => hnp.ne_one (Nat.dvd_one.mp h)
      simp [factorTerm,hd]
    rw [sum_eq_zero hf,sub_zero]
    simp [sift,hr]
  · have hc : (∑ p∈(Ico l u).filter Nat.Prime,factorTerm p n w)=
        if l ≤ n.minFac ∧ n.minFac<u then w else 0 := by
      calc
        _ = ∑ p∈(Ico l u).filter Nat.Prime,if p=n.minFac then w else 0 :=
          sum_congr rfl fun p hp => factor_term_eq h1 (mem_filter.mp hp).2 w
        _ = _ := by simp [Nat.minFac_prime h1]
    rw [hc]
    simp only [sift,rough_iff,h1,false_or]
    split_ifs <;> first | omega | abel

/-- For n in the original prime block, the top rough cutoff is exactly primality. -/
theorem rough_top_prime {n t : ℕ} (hn : 1<n) (ht : t ≤ n) (hmax : n<t^2) :
    rough t n ↔ n.Prime := by
  constructor
  · intro hr
    by_contra hc
    have hs := Nat.minFac_sq_le_self (by omega : 0<n) hc
    have hh := (rough_iff.mp hr).resolve_left (by omega)
    have hpow := Nat.pow_le_pow_left hh 2
    omega
  · exact fun hc => rough_prime ht hc

/-- If pj lies under the cube of the cutoff and j ≥ p exceeds that cutoff,
a rough j has to be prime. This gives the ordered large-factor branch. -/
theorem ordered_cofactor {p j t : ℕ} (hp : t<p) (hj : p ≤ j) (hn : p*j < (t+1)^3)
    (ht : 1 ≤ t) : rough p j ↔ rough (t+1) j := by
  refine ⟨rough_mono hp,?_⟩
  intro hr
  apply rough_prime hj
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega : 0<j) hc
  have hh := (rough_iff.mp hr).resolve_left (by omega)
  have hpow := (Nat.pow_le_pow_left hh 2).trans hs
  have hprod := Nat.mul_le_mul (show t+1 ≤ p by omega) hpow
  nlinarith

end KawadaWooley.QuarticKumchev
end
end

section
/- The translation average follows NinePrimeCubes.Local. We apply it to arbitrary
unit exponents at nonsingular primes and handle the quartic and quintic exceptional
primes separately. -/
namespace KawadaGauss
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def unitGaussChar (d : ℕ) {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ d)

def phase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

theorem stdAddChar_eq_phase {q : ℕ} [NeZero q] (m : ℤ) :
    ZMod.stdAddChar (m : ZMod q) = phase ((m : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe, phase]
  push_cast
  congr 1
  ring

private theorem unitGaussChar_eq_filter (m : ℕ) {q : ℕ} [NeZero q] (a : ZMod q) :
    unitGaussChar (m+1) a = ∑ x ∈ univ.filter IsUnit, ZMod.stdAddChar (a * x ^ (m+1)) := by
  classical
  unfold unitGaussChar
  refine sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro x hx
    exact ⟨(mem_filter.mp hx).2.unit, mem_univ _, (mem_filter.mp hx).2.unit_spec⟩

private theorem isUnit_iff_reduce_ne_zero {k : ℕ} (hk : 0 < k) (x : ZMod (p ^ k)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast,
    ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out hk, ne_eq, ZMod.natCast_eq_zero_iff]

private theorem stdAddChar_place {k : ℕ} (x : ZMod (p ^ (k + 1))) :
    ZMod.stdAddChar (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * x) =
      ZMod.stdAddChar (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul]
  have hphase {m : ℕ} [NeZero m] (j : ℕ) :
      ZMod.stdAddChar (j : ZMod m) = phase ((j : ℝ) / m) := by
    simpa only [Int.cast_natCast] using (stdAddChar_eq_phase (q := m) (j : ℤ))
  rw [hphase, hphase]
  push_cast
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [pow_succ (p : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hp)]

private theorem unitGaussChar_eq_zero_of_shift (m : ℕ) {k : ℕ}
    (a s c : ZMod (p ^ (k + 1))) (ha : IsUnit a)
    (hs : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) s = 0)
    (hc : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) c ≠ 0)
    (hbin : ∀ (j : ℕ) (x : ZMod (p ^ (k + 1))),
      (x + (j : ZMod (p ^ (k + 1))) * s) ^ (m+1) = x ^ (m+1) +
        ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((j : ZMod (p ^ (k + 1))) * c * x ^ m)) :
    unitGaussChar (m+1) a = 0 := by
  classical
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  let ψ := ZMod.stdAddChar (N := p ^ (k + 1))
  let S := (univ : Finset (ZMod (p ^ (k + 1)))).filter IsUnit
  let shift (j : ZMod p) : ZMod (p ^ (k + 1)) := (j.val : ZMod (p ^ (k + 1))) * s
  have hr (j : ZMod p) : red (shift j) = 0 := by
    change red ((j.val : ZMod (p ^ (k + 1))) * s) = 0
    rw [map_mul, hs, mul_zero]
  have hunit (j : ZMod p) (x : ZMod (p ^ (k + 1))) :
      IsUnit (x + shift j) ↔ IsUnit x := by
    rw [isUnit_iff_reduce_ne_zero (Nat.succ_pos k), isUnit_iff_reduce_ne_zero (Nat.succ_pos k), map_add]
    change red x + red (shift j) ≠ 0 ↔ red x ≠ 0
    rw [hr, add_zero]
  have htranslate (j : ZMod p) : (∑ x ∈ S, ψ (a * (x + shift j) ^ (m+1))) = unitGaussChar (m+1) a := by
    rw [unitGaussChar_eq_filter]
    refine sum_bij (fun x _ => x + shift j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (hunit j x).2 (mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      have he : y - shift j + shift j = y := sub_add_cancel _ _
      refine ⟨y - shift j, mem_filter.mpr ⟨mem_univ _, (hunit j _).1 ?_⟩, he⟩
      rw [he]
      exact (mem_filter.mp hy).2
  have hterm (x : ZMod (p ^ (k + 1))) (j : ZMod p) :
      ψ (a * (x + shift j) ^ (m+1)) = ψ (a * x ^ (m+1)) *
        ZMod.stdAddChar (j * (red a * red c * (red x) ^ m)) := by
    change ψ (a * (x + (j.val : ZMod (p ^ (k + 1))) * s) ^ (m+1)) = _
    rw [hbin, mul_add, AddChar.map_add_eq_mul]
    congr 1
    rw [show a * (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) *
      ((j.val : ZMod (p ^ (k + 1))) * c * x ^ m)) =
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((j.val : ZMod (p ^ (k + 1))) * (a * c * x ^ m)) by ring,
      stdAddChar_place]
    change ZMod.stdAddChar (red ((j.val : ZMod (p ^ (k + 1))) * (a * c * x ^ m))) = _
    apply congrArg (fun z : ZMod p => ZMod.stdAddChar z)
    simp only [map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
  have hzero (x : ZMod (p ^ (k + 1))) (hx : x ∈ S) :
      ∑ j : ZMod p, ψ (a * (x + shift j) ^ (m+1)) = 0 := by
    simp_rw [hterm]
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
      ite_eq_right (mul_ne_zero (mul_ne_zero ((isUnit_iff_reduce_ne_zero (Nat.succ_pos k) a).mp ha) hc)
        (pow_ne_zero _ ((isUnit_iff_reduce_ne_zero (Nat.succ_pos k) x).mp (mem_filter.mp hx).2))),
      Nat.cast_zero, mul_zero]
  have he : (p : ℂ) * unitGaussChar (m+1) a = 0 := by
    calc
      _ = ∑ _j : ZMod p, unitGaussChar (m+1) a := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ j : ZMod p, ∑ x ∈ S, ψ (a * (x + shift j) ^ (m+1)) := by simp_rw [htranslate]
      _ = ∑ x ∈ S, ∑ j : ZMod p, ψ (a * (x + shift j) ^ (m+1)) := sum_comm
      _ = 0 := sum_eq_zero hzero
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

private theorem pow_add_of_sq_zero {R : Type*} [CommRing R] (m : ℕ)
    (x z : R) (hz : z^2 = 0) :
    (x+z)^(m+1) = x^(m+1) + (m+1 : R)*x^m*z := by
  induction m with
  | zero => ring
  | succ m ih =>
    rw [pow_succ (x+z) (m+1), ih]
    push_cast
    linear_combination ((m+1 : R)*x^m)*hz

/-- Above twice the valuation of the exponent plus one, translation by a suitable
power of the prime cancels the primitive Gauss sum. Here the modulus is p^(j+1). -/
theorem prime_power_vanishing (m j v b : ℕ) (hj : 2*v+1 ≤ j)
    (hd : m+1=p^v*b) (hb : ¬p ∣ b)
    (a : ZMod (p^(j+1))) (ha : IsUnit a) : unitGaussChar (m+1) a = 0 := by
  let s : ZMod (p^(j+1)) := (p^(j-v) : ℕ)
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)
  have hs : red s = 0 := by
    change red ((p^(j-v) : ℕ) : ZMod (p^(j+1))) = 0
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self p (by omega)
  have hc : red (b : ℕ) ≠ 0 := by
    rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact hb
  have hs2 : s^2=0 := by
    dsimp [s]
    rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow _ (by omega)
  have hcoef : (m+1 : ZMod (p^(j+1)))*s = ((p^j : ℕ) : ZMod (p^(j+1))) * b := by
    change ((m : ZMod (p^(j+1))) + 1) * ((p^(j-v) : ℕ) : ZMod (p^(j+1))) = _
    have hn : (m+1)*p^(j-v) = p^j*b := by
      rw [hd,mul_right_comm,← pow_add,show v+(j-v) = j by omega]
    simpa using congrArg (fun t : ℕ => (t : ZMod (p^(j+1)))) hn
  apply unitGaussChar_eq_zero_of_shift m a s b ha hs hc
  intro l x
  rw [pow_add_of_sq_zero m _ _ (by rw [mul_pow,hs2,mul_zero])]
  linear_combination ((l : ZMod (p^(j+1)))*x^m)*hcoef

theorem nonsingular_prime_power (m j : ℕ) (hj : 1 ≤ j) (hd : ¬p ∣ m+1)
    (a : ZMod (p^(j+1))) (ha : IsUnit a) : unitGaussChar (m+1) a = 0 :=
  prime_power_vanishing m j 0 (m+1) hj (by simp) hd a ha

/-- For fourth powers, a uniform cutoff of 32 suffices at two. -/
theorem quartic_prime_power_zero (j : ℕ) (hj : 1 ≤ j) (h2 : p = 2 → 5 ≤ j)
    (a : ZMod (p^(j+1))) (ha : IsUnit a) : unitGaussChar 4 a = 0 := by
  by_cases hp : p = 2
  · subst p
    exact prime_power_vanishing 3 j 2 1 (h2 rfl) (by decide) (by decide) a ha
  · exact nonsingular_prime_power 3 j hj (fun h => hp
      (((Nat.dvd_prime Nat.prime_two).mp ((Fact.out : p.Prime).dvd_of_dvd_pow
        (show p ∣ 2^2 from h))).resolve_left (Fact.out : p.Prime).ne_one)) a ha

/-- For fifth powers, a uniform cutoff of 125 suffices at five. -/
theorem quintic_prime_power_zero (j : ℕ) (hj : 1 ≤ j) (h5 : p = 5 → 3 ≤ j)
    (a : ZMod (p^(j+1))) (ha : IsUnit a) : unitGaussChar 5 a = 0 := by
  by_cases hp : p = 5
  · subst p
    exact prime_power_vanishing 4 j 1 1 (h5 rfl) (by decide) (by decide) a ha
  · exact nonsingular_prime_power 4 j hj (fun h => hp
      (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left (Fact.out : p.Prime).ne_one)) a ha

end
end KawadaGauss
end
