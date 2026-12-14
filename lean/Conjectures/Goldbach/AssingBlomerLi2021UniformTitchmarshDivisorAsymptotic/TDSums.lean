import Mathlib

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

def primes (P : ℕ) := (Icc 2 P).filter Nat.Prime

def pf (m : ℕ) := (Icc 2 m).filter (fun p => Nat.Prime p ∧ p ∣ m)

def cf (P : ℕ) : ℝ := ∏ p ∈ primes P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))

def lf (P : ℕ) : ℝ := ∑ p ∈ primes P, Real.log p / ((p : ℝ)^2 - p + 1)

def bf (P : ℕ) : ℝ := 2 * Real.eulerMascheroniConstant - 1 - 2 * lf P

def hf (P : ℕ) : ℝ := (∑ k ∈ Icc 1 P, 1 / (k : ℝ)) - Real.log P

def coeff (C : ℝ) (m : ℕ) : ℝ :=
  C * ∏ p ∈ pf m, ((p : ℝ) - 1)^2 / ((p : ℝ)^2 - p + 1)

def eta (β : ℝ) (m : ℕ) : ℝ :=
  β + 2 * ∑ p ∈ pf m, ((p : ℝ)^2 * Real.log p) /
    (((p : ℝ) - 1) * ((p : ℝ)^2 - p + 1))

def mp (C β : ℝ) (m : ℕ) (H : ℝ) : ℝ :=
  coeff C m * (H * Real.log H + eta β m * H)

def factor (m p : ℕ) : ℝ :=
  if p ∣ m then -(1 / (p : ℝ)) else 1 / ((p : ℝ) * ((p : ℝ) - 1))

def wt (m : ℕ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, factor m p
def key (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def inner (T d : ℕ) : ℝ :=
  2 * ∑ k ∈ Icc 1 (T.sqrt / d), ((T : ℝ) - ((d * k : ℕ) : ℝ)^2) / k

def approx (T d : ℕ) : ℝ :=
  (T : ℝ) * (Real.log T + 2 * Real.eulerMascheroniConstant - 1 - 2 * Real.log d)

def main (T m : ℕ) : ℝ :=
  2 * ∑ q ∈ (Icc 1 T.sqrt).filter (fun q => q.Coprime m),
    ((T : ℝ) - (q : ℝ)^2) / (Nat.totient q : ℝ)

def Valid (b : Bool) (T m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ T ∧ (b = true → m = T)

def topN (b : Bool) (T m : ℕ) := if b then m else m + T
def lo (b : Bool) (m q : ℕ) := if b then 0 else m + q^2 - 1
def hi (b : Bool) (T m q : ℕ) := if b then m - q^2 else m + T

def target (b : Bool) (T m : ℕ) : ℝ :=
  if b then ∑ n ∈ Icc 1 (m - 1),
    ArithmeticFunction.vonMangoldt n * ((m - n).divisors.card : ℝ)
  else ∑ n ∈ Ioc m (m + T),
    ArithmeticFunction.vonMangoldt n * ((n - m).divisors.card : ℝ)

def prog (m q l u : ℕ) : ℝ :=
  ∑ n ∈ (Ioc l u).filter (fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - (m : ℤ)),
    ArithmeticFunction.vonMangoldt n

def mass (q l u : ℕ) : ℝ :=
  ∑ n ∈ (Ioc l u).filter (fun n => n.Coprime q), ArithmeticFunction.vonMangoldt n

def delta (m q l u : ℕ) : ℝ :=
  prog m q l u - 1 / (Nat.totient q : ℝ) * mass q l u

def qs (T m : ℕ) := (Icc 1 T.sqrt).filter (fun q => q.Coprime m)

def exactPart (b : Bool) (T m : ℕ) : ℝ :=
  2 * ∑ q ∈ qs T m, prog m q (lo b m q) (hi b T m q)

def principal (b : Bool) (T m : ℕ) : ℝ :=
  2 * ∑ q ∈ qs T m, 1 / (Nat.totient q : ℝ) * mass q (lo b m q) (hi b T m q)

def cost (T : ℕ) (A : ℝ) : ℝ := (T : ℝ) / (Real.log T) ^ A

def Tiny (F : Bool → ℕ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ (b : Bool) (m : ℕ), Valid b T m → |F b T m| ≤ C * cost T A

end TDiv
end
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

def band (T w i : ℕ) : Finset ℕ := (Icc 1 T.sqrt).filter (fun q => q^2 / w = i)
def refq (T w i : ℕ) : ℕ := if h : (band T w i).Nonempty then (band T w i).min' h else 1
def cells (T w : ℕ) := range (T / w + 1)
def frozen (b : Bool) (T m w q : ℕ) : ℝ :=
  delta m q (lo b m (refq T w (q^2 / w))) (hi b T m (refq T w (q^2 / w)))

def Rect (T m U : ℕ) (B : ℝ) : Prop :=
  ∀ u v l r : ℕ, 1 ≤ u → u ≤ v → v ≤ T.sqrt → l ≤ r → r ≤ U →
    |∑ q ∈ (Icc u v).filter (fun q => q.Coprime m), delta m q l r| ≤ B

def BandSum : Prop :=
  ∀ (b : Bool) (T m w : ℕ) (B : ℝ), Valid b T m → 0 < w → 0 ≤ B →
    Rect T m (topN b T m) B →
    |∑ q ∈ qs T m, frozen b T m w q| ≤ ((T / w : ℕ) + (1 : ℝ)) * B

def PointError : Prop :=
  ∀ (b : Bool) (T m w q : ℕ), Valid b T m → 0 < w → q ∈ qs T m →
    |delta m q (lo b m q) (hi b T m q) - frozen b T m w q| ≤
      (1 + 2 * (w : ℝ) / (Nat.totient q : ℝ)) * Real.log (2 * (T : ℝ))

def RectBound : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ (b : Bool) (m : ℕ), Valid b T m → Rect T m (topN b T m) (C * cost T A)

def InvBound : Prop :=
  ∀ᶠ T : ℕ in atTop, (∑ q ∈ Icc 1 T, 1 / (Nat.totient q : ℝ)) ≤ (Real.log T)^3

def Pay : Prop :=
  ∀ A : ℝ, 0 < A → ∃ D : ℝ, 0 < D ∧ ∀ C : ℝ, 0 < C →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop, ∃ w : ℕ, 0 < w ∧
      2 * ((((T / w : ℕ) : ℝ) + 1) * (C * cost T D) +
        ((T.sqrt : ℝ) + 2 * (w : ℝ) * (Real.log T)^3) * Real.log (2 * (T : ℝ))) ≤ K * cost T A

def PrincipalPay : Prop :=
  ∀ᶠ T : ℕ in atTop, ∀ q l u : ℕ,
    1 ≤ q → q ≤ T → l ≤ u → u ≤ 2*T →
    |mass q l u - ((u : ℝ) - l)| ≤ (T : ℝ)^(0.9 : ℝ)

def PBound (F : Bool → ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ T : ℕ in atTop, ∀ b m, Valid b T m → |F b T m| ≤ (T : ℝ)^(0.95 : ℝ)

end TDiv
end
end

section
/-! Uniform absolute moment for the squarefree expansion. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private def majorant (p : ℕ) : ℝ := 2 * (1 / (p:ℝ) ^ (3 / 2 : ℝ))

private theorem majorant_nonneg (p : ℕ) : 0 ≤ majorant p := by
  unfold majorant
  positivity

private theorem local_est (m p : ℕ) (hp : 2 ≤ p) :
    1 + |factor m p| * Real.sqrt p ≤ Real.exp (majorant p) * (if p ∣ m then 2 else 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  have hsq := Real.sq_sqrt h0.le
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr h0
  unfold factor
  by_cases hd : p ∣ m
  · rw [ite_eq_left hd, ite_eq_left hd, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (p:ℝ)),
      div_mul_eq_mul_div, one_mul]
    have h : Real.sqrt p ≤ (p:ℝ) := Real.sqrt_le_iff.mpr ⟨h0.le, by nlinarith⟩
    have he := (Real.one_le_exp_iff.mpr (majorant_nonneg p))
    linarith [(div_le_one h0).mpr h]
  · rw [ite_eq_right hd, ite_eq_right hd, mul_one,
      abs_of_nonneg (by positivity : 0 ≤ 1 / ((p:ℝ) * (p - 1))), add_comm]
    refine le_trans (add_le_add ?_ le_rfl) (Real.add_one_le_exp (majorant p))
    have hpow : (p:ℝ) ^ (3 / 2 : ℝ) = (p:ℝ) * Real.sqrt p := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [majorant, hpow]
    field_simp
    linarith

private theorem bad_prod (m P : ℕ) (hm : 1 ≤ m) :
    (∏ p ∈ primes P, if p ∣ m then (2:ℝ) else 1) ≤ (m.divisors.card : ℝ) := by
  have h0 : m ≠ 0 := by omega
  have hsub : ((primes P).filter (fun p => p ∣ m)) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp').2,hd,h0⟩
  have hpow : (2:ℕ) ^ m.primeFactors.card ≤ m.divisors.card := by
    rw [Nat.card_divisors h0, ← prod_const]
    apply Finset.prod_le_prod
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  rw [← prod_filter, prod_const]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card hsub)).trans
    (by exact_mod_cast hpow)

private theorem product (m P : ℕ) :
    ∑ S ∈ (primes P).powerset, |wt m S| * Real.sqrt (key S) =
      ∏ p ∈ primes P, (1 + |factor m p| * Real.sqrt p) := by
  rw [prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [wt, key, abs_prod, Nat.cast_prod, Real.sqrt_prod S (fun p _ => Nat.cast_nonneg p),
    prod_mul_distrib]

theorem abs_moment : ∃ K : ℝ, 0 < K ∧ ∀ m P : ℕ, 1 ≤ m →
    ∑ S ∈ (primes P).powerset, |wt m S| * Real.sqrt (key S) ≤ K * (m.divisors.card : ℝ) := by
  have hsum : Summable majorant :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3 / 2)).mul_left (2:ℝ)
  refine ⟨Real.exp (∑' p, majorant p), Real.exp_pos _, ?_⟩
  intro m P hm
  rw [product]
  calc
    _ ≤ ∏ p ∈ primes P, Real.exp (majorant p) * (if p ∣ m then 2 else 1) := by
      exact prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
        local_est m p (mem_Icc.mp (mem_filter.mp hp).1).1
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Real.exp_sum]
      exact mul_le_mul (Real.exp_le_exp.mpr
          (hsum.sum_le_tsum (primes P) (fun p _ => majorant_nonneg p)))
        (bad_prod m P hm) (prod_nonneg fun _ _ => by split <;> norm_num) (Real.exp_pos _).le

end TDiv
end
end

section
open Finset Filter
open scoped Classical

namespace TDiv

-- Squarefree products dividing q correspond to all subsets of its prime factors.
private theorem keys_dvd (q P : ℕ) (hq : 1 ≤ q) (hP : q ≤ P) :
    (primes P).powerset.filter (fun S => key S ∣ q) = q.primeFactors.powerset := by
  ext S
  rw [mem_filter, mem_powerset, mem_powerset]
  constructor
  · rintro ⟨hS, hd⟩ p hp
    have hpr := (mem_filter.mp (hS hp)).2
    exact hpr.mem_primeFactors ((dvd_prod_of_mem (fun n : ℕ => n) hp).trans hd) (Nat.ne_of_gt hq)
  · intro hS
    refine ⟨?_, (prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) hS).trans
      (Nat.prod_primeFactors_dvd q)⟩
    intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp (hS hp)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, (Nat.le_of_dvd hq hd).trans hP⟩, hpr⟩

private theorem totient_ratio (q : ℕ) (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (p : ℝ) / ↑(p-1 : ℕ)) = (q : ℝ) / Nat.totient q := by
  have hd : (∏ p ∈ q.primeFactors, (↑(p-1 : ℕ) : ℝ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun p hp => ?_
    exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt).ne'
  have ht : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  rw [prod_div_distrib, div_eq_div_iff hd ht, mul_comm _ (q.totient : ℝ)]
  have he := congrArg (fun a : ℕ => (a : ℝ)) (Nat.totient_mul_prod_primeFactors q)
  simpa only [Nat.cast_mul, Nat.cast_prod] using he

theorem wt_coeff (m P q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) (hP : q ≤ P) :
    (∑ S ∈ (primes P).powerset.filter (fun S => key S ∣ q),
      wt m S * (key S : ℝ)) =
      if q.Coprime m then (q : ℝ) / Nat.totient q else 0 := by
  rw [keys_dvd q P hq hP]
  simp only [wt, key, Nat.cast_prod, ← prod_mul_distrib]
  rw [← prod_one_add]
  have hd := Nat.disjoint_primeFactors (a := q) (b := m) (Nat.ne_of_gt hq) (Nat.ne_of_gt hm)
  by_cases hc : q.Coprime m
  · rw [ite_eq_left hc, ← totient_ratio q hq]
    refine prod_congr rfl fun p hp => ?_
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hn : ¬ p ∣ m := fun h => disjoint_left.mp (hd.mpr hc) hp (hpr.mem_primeFactors h (Nat.ne_of_gt hm))
    have hgt : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    rw [factor, ite_eq_right hn, Nat.cast_sub hpr.one_le, Nat.cast_one]
    field_simp
    ring
  · rw [ite_eq_right hc]
    obtain ⟨p, hp, hm'⟩ := not_disjoint_iff.mp (mt hd.mp hc)
    refine prod_eq_zero hp ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
    rw [factor, ite_eq_left (Nat.mem_primeFactors.mp hm').2.1, neg_mul,
      div_mul_cancel₀ _ hp0, add_neg_cancel]

end TDiv
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

/-- The logarithmic contribution from a prime, with its adjustment when it divides m. -/
private def correction (m p : ℕ) : ℝ :=
  Real.log p / ((p : ℝ)^2 - p + 1) -
    (if p ∣ m then ((p : ℝ)^2 * Real.log p) /
      (((p : ℝ) - 1) * ((p : ℝ)^2 - p + 1)) else 0)

private lemma local_identities (m p : ℕ) (hp : Nat.Prime p) :
    1 + factor m p = (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) *
      (if p ∣ m then ((p : ℝ) - 1)^2 / ((p : ℝ)^2 - p + 1) else 1) ∧
    (1 + factor m p) * correction m p = factor m p * Real.log p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hd : (0 : ℝ) < (p : ℝ)^2 - p + 1 := by nlinarith [sq_nonneg ((p : ℝ) - 1)]
  unfold correction factor
  split_ifs <;> constructor <;> field_simp <;> ring

/-- Inserting a prime shifts the constant term by B times its logarithm.
Varying A in the induction hypothesis accounts for both halves of the powerset. -/
private lemma weighted_sum (m : ℕ) (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (A B : ℝ) :
    (∑ S ∈ s.powerset, wt m S * (A + B * Real.log (key S))) =
      (∏ p ∈ s, (1 + factor m p)) * (A + B * ∑ p ∈ s, correction m p) := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [wt, key]
  | @insert p s hn ih =>
    have hpp := hp p (mem_insert_self ..)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hnew :
        (∑ S ∈ s.powerset, wt m (insert p S) * (A + B * Real.log (key (insert p S)))) =
          factor m p * (∑ S ∈ s.powerset, wt m S *
            ((A + B * Real.log p) + B * Real.log (key S))) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hin : p ∉ S := fun h => hn (mem_powerset.mp hS h)
      have hpos : 0 < key S := prod_pos fun q hq => (hs q (mem_powerset.mp hS hq)).pos
      have hkey : key (insert p S) = p * key S := prod_insert hin
      have hwt : wt m (insert p S) = factor m p * wt m S := prod_insert hin
      rw [hkey, hwt, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hpp.ne_zero)
        (Nat.cast_ne_zero.mpr hpos.ne')]
      ring
    rw [sum_powerset_insert hn, prod_insert hn, sum_insert hn, hnew, ih hs, ih hs]
    have hc := (local_identities m p hpp).2
    linear_combination -(∏ q ∈ s, (1 + factor m q)) * B * hc

/-- Finite Euler product expansion of the approximating sum, including the log term. -/
theorem expand_approx (T m P : ℕ) (hm : 1 ≤ m) (hP : m ≤ P) :
    ∑ S ∈ (primes P).powerset, wt m S * approx T (key S) = mp (cf P) (bf P) m T := by
  have hp : ∀ p ∈ primes P, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have filt : (primes P).filter (fun p => p ∣ m) = pf m := by
    ext p
    simp only [primes, pf, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp2, _⟩, hpr⟩, hd⟩
      exact ⟨⟨hp2, Nat.le_of_dvd hm hd⟩, hpr, hd⟩
    · rintro ⟨⟨hp2, hpm⟩, hpr, hd⟩
      exact ⟨⟨⟨hp2, hpm.trans hP⟩, hpr⟩, hd⟩
  have hprod : (∏ p ∈ primes P, (1 + factor m p)) = coeff (cf P) m := by
    unfold coeff cf
    rw [← filt, prod_filter, ← prod_mul_distrib]
    exact prod_congr rfl fun p h => (local_identities m p (hp p h)).1
  have hsum : (∑ p ∈ primes P, correction m p) = lf P -
      ∑ p ∈ pf m, ((p : ℝ)^2 * Real.log p) / (((p : ℝ) - 1) * ((p : ℝ)^2 - p + 1)) := by
    unfold correction lf
    rw [← filt, sum_filter, sum_sub_distrib]
  calc
    _ = ∑ S ∈ (primes P).powerset, wt m S *
        ((T : ℝ) * (Real.log T + 2 * Real.eulerMascheroniConstant - 1) +
          (-2 * (T : ℝ)) * Real.log (key S)) := by
      refine sum_congr rfl fun S _ => ?_
      unfold approx
      ring
    _ = _ := by
      rw [weighted_sum m _ hp, hprod, hsum, mp, eta, bf]
      ring

end TDiv
end
end

section
/-! Uniform estimate for the inner harmonic sum, including the empty range. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem inner_closed (T d : ℕ) :
    inner T d = 2 * (T : ℝ) * harmonic (T.sqrt / d) -
      (d : ℝ)^2 * (T.sqrt / d : ℕ) * ((T.sqrt / d : ℕ) + (1 : ℝ)) := by
  have hsum (n : ℕ) : (∑ k ∈ Icc 1 n, (k:ℝ)) = (n:ℝ) * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, Nat.cast_add_one]
      ring
  unfold inner
  have ht (k : ℕ) (hk : k ∈ Icc 1 (T.sqrt / d)) :
      ((T:ℝ) - ((d*k:ℕ):ℝ)^2) / k = (T:ℝ) * (k:ℝ)⁻¹ - (d:ℝ)^2 * k := by
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
    rw [Nat.cast_mul]
    field_simp
  rw [sum_congr rfl ht, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  ring

private theorem inner_interval {T d : ℕ} (hd : 1 ≤ d) :
    ((T.sqrt / d : ℕ) : ℝ) ≤ Real.sqrt T / d ∧
      Real.sqrt T / d ≤ ((T.sqrt / d : ℕ) : ℝ) + 1 := by
  have hdp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · rw [le_div_iff₀ hdp]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.le_sqrt'.mp (Nat.div_mul_le_self T.sqrt d))
  · rw [div_le_iff₀ hdp, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hs : T < (d * (T.sqrt / d + 1)) ^ 2 :=
      Nat.sqrt_lt'.mp (Nat.lt_mul_div_succ T.sqrt hd)
    rw [mul_comm]
    exact_mod_cast hs.le

private theorem inner_log {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hl : (n:ℝ) ≤ y) (hu : y ≤ n + 1) :
    |(harmonic n : ℝ) - Real.eulerMascheroniConstant - Real.log y| ≤
      2 / Real.sqrt y := by
  have hp := Real.sqrt_pos.mpr hy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add] at hu
    have htg := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv, Real.log_sqrt hy.le] at htg
    have hs := Real.sqrt_le_one.mpr hu
    have hi : 1 ≤ (Real.sqrt y)⁻¹ := by
      rw [← one_div, le_div_iff₀ hp, one_mul]
      exact hs
    rw [harmonic_zero, Rat.cast_zero, div_eq_mul_inv, abs_le]
    constructor
    · linarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.log_nonpos hy.le hu]
    · linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hdown := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hup := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq] at hdown
  simp only [Real.eulerMascheroniSeq', hn.ne', ↓reduceIte] at hup
  have hs : Real.sqrt y ≤ 2 * n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  refine le_trans (b := 1 / (n:ℝ)) ?_ ((div_le_div_iff₀ hn0 hp).mpr (by simpa using hs))
  have hg : Real.log ((n:ℝ)+1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [abs_le]
  constructor
  · linarith [Real.log_le_log hy hu]
  · linarith [Real.log_le_log hn0 hl]

private theorem inner_quad {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hl : (n:ℝ) ≤ y) (hu : y ≤ n + 1) :
    |1 - (n:ℝ) * (n+1) / y^2| ≤ 1 / Real.sqrt y := by
  have hp := Real.sqrt_pos.mpr hy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add] at hu
    simpa only [Nat.cast_zero, zero_mul, zero_div, sub_zero, abs_one,
      le_div_iff₀ hp, one_mul] using (Real.sqrt_le_one.mpr hu)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt y ≤ y := Real.sqrt_le_iff.mpr ⟨hy.le, by nlinarith⟩
  refine le_trans (b := 1 / y) ?_ (one_div_le_one_div_of_le hp hs)
  rw [abs_le]
  constructor
  · field_simp
    nlinarith [mul_le_mul hl (show (n:ℝ)+1 ≤ y+1 by linarith) (by positivity) hy.le]
  · field_simp
    nlinarith [mul_le_mul (show y-1 ≤ (n:ℝ) by linarith) hu hy.le (by positivity)]

private theorem inner_scale {T d : ℝ} (hT : 1 ≤ T) (hd : 0 < d) :
    T * (5 / Real.sqrt (Real.sqrt T / d)) ≤
      5 * T ^ (0.9:ℝ) * Real.sqrt d := by
  have hp := zero_lt_one.trans_le hT
  have ht : T / Real.sqrt (Real.sqrt T) = T ^ (0.75:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
      show (0.75:ℝ) = 1 - 1/2 * (1/2) by norm_num, Real.rpow_sub hp, Real.rpow_one]
  rw [Real.sqrt_div (Real.sqrt_nonneg _)]
  calc
    _ = 5 * (T / Real.sqrt (Real.sqrt T)) * Real.sqrt d := by field_simp
    _ ≤ _ := by
      rw [ht]
      gcongr
      norm_num

/-- The bound also holds when the indexing interval of the inner sum is empty. -/
theorem inner_est : ∃ K : ℝ, 0 < K ∧ ∀ T d : ℕ, 1 ≤ T → 1 ≤ d →
    |inner T d - approx T d| ≤ K * (T : ℝ) ^ (0.9 : ℝ) * Real.sqrt d := by
  refine ⟨5, by norm_num, ?_⟩
  intro T d hT hd
  let y := Real.sqrt (T:ℝ) / d
  let n := T.sqrt / d
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht' := zero_lt_one.trans_le ht
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hy : 0 < y := div_pos (Real.sqrt_pos.mpr ht') hd'
  have hlog : Real.log T - 2 * Real.log d = 2 * Real.log y := by
    unfold y
    rw [Real.log_div (by positivity) hd'.ne', Real.log_sqrt ht'.le]
    ring
  have hsq : (d:ℝ)^2 = (T:ℝ) / y^2 := by
    unfold y
    rw [div_pow, Real.sq_sqrt ht'.le]
    field_simp
  obtain ⟨hl, hu⟩ := inner_interval (T:=T) hd
  have h1 : |(harmonic n : ℝ) - Real.eulerMascheroniConstant - Real.log y|
      ≤ 2 / Real.sqrt y := inner_log hy hl hu
  have h2 : |1 - (n:ℝ)*(n+1)/y^2| ≤ 1 / Real.sqrt y := inner_quad hy hl hu
  have he : inner T d - approx T d = (T:ℝ) *
      (2 * ((harmonic n : ℝ) - Real.eulerMascheroniConstant - Real.log y)
        + (1 - (n:ℝ)*(n+1)/y^2)) := by
    rw [inner_closed, hsq, approx, show Real.log y = (Real.log T - 2 * Real.log d)/2 by linarith]
    unfold n
    ring
  rw [he, abs_mul, abs_of_pos ht']
  refine le_trans ?_ (inner_scale ht hd')
  apply mul_le_mul_of_nonneg_left _ ht'.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)) h2).trans_eq ?_
  change 2 * (2 / Real.sqrt y) + 1 / Real.sqrt y = 5 / Real.sqrt y
  ring

end TDiv
end
end

section
/-! Reindex the divisibility expansion of the principal sum by the complementary factor. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private theorem multiples (T d : ℕ) (hd : 0 < d) :
    (∑ q ∈ (Icc 1 T.sqrt).filter (fun q => d ∣ q),
      (d : ℝ) * (((T : ℝ) - (q : ℝ)^2) / q)) =
    ∑ k ∈ Icc 1 (T.sqrt / d), ((T : ℝ) - ((d * k : ℕ) : ℝ)^2) / k := by
  symm
  refine sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk₁,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hk₂⟩,
      dvd_mul_right d k⟩
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
    obtain ⟨k,rfl⟩ := hdq
    refine ⟨k,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr ?_⟩,rfl⟩
    · exact Nat.pos_of_mul_pos_left hq₁
    · rwa [mul_comm]
  · intro k _
    have hd' : (d:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul]
    field_simp

theorem swap (h : ∀ m P q : ℕ, 1 ≤ m → 1 ≤ q → q ≤ P →
    (∑ S ∈ (primes P).powerset.filter (fun S => key S ∣ q),
      wt m S * (key S : ℝ)) =
      if q.Coprime m then (q : ℝ) / Nat.totient q else 0)
    (T m P : ℕ) (hm : 1 ≤ m) (hP : T.sqrt ≤ P) :
    main T m = ∑ S ∈ (primes P).powerset, wt m S * inner T (key S) := by
  let B (q : ℕ) := ((T : ℝ) - (q : ℝ)^2) / q
  rw [main, sum_filter]
  calc
    _ = 2 * ∑ q ∈ Icc 1 T.sqrt, ∑ S ∈ (primes P).powerset,
        if key S ∣ q then wt m S * (key S : ℝ) * B q else 0 := by
      congr 1
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
      rw [← sum_filter, ← sum_mul, h m P q hm hq₁ (hq₂.trans hP)]
      split
      · have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq₁)
        rw [mul_comm, ← mul_div_assoc, show B q * (q:ℝ) = _ from div_mul_cancel₀ _ hq']
      · rw [zero_mul]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hd : 0 < key S := prod_pos fun p hp =>
        ((mem_filter.mp (mem_powerset.mp hS hp)).2).pos
      rw [← sum_filter, inner, mul_left_comm (wt m S), ← multiples T (key S) hd]
      congr 1
      rw [mul_sum]
      simp only [B, mul_assoc]

end TDiv
end
end

section
noncomputable section
open Finset Filter
open scoped Classical
namespace TDiv

private lemma log_step (x : ℝ) (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity : 0 < (x + 1) / x)).trans
    (by rw [add_div, div_self hx.ne']; linarith)

theorem harmonic_est (n : ℕ) (hn : 1 ≤ n) :
    |hf n - Real.eulerMascheroniConstant| ≤ 1 / (n : ℝ) := by
  have hm := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hp := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq] at hm
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega : n ≠ 0)] at hp
  have hh : hf n = (harmonic n : ℝ) - Real.log n := by
    simp only [hf, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hh, abs_of_nonneg (sub_nonneg.mpr hp.le)]
  linarith [log_step n (by positivity)]

private lemma truncation (f r : ℕ → ℝ) (hm : Monotone f)
    (hr : ∀ n, 2 ≤ n → 0 ≤ r n)
    (hstep : ∀ n, 2 ≤ n → f n + r n ≤ f 2 + r 2 →
      f (n+1) + r (n+1) ≤ f n + r n) :
    ∃ F : ℝ, Tendsto f atTop (nhds F) ∧ f 2 ≤ F ∧
      ∀ n, 2 ≤ n → f n ≤ F ∧ F ≤ f n + r n := by
  have hbound (n : ℕ) (hn : 2 ≤ n) : f n + r n ≤ f 2 + r 2 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hstep n hn ih).trans ih
  have hfix (n : ℕ) (hn : 2 ≤ n) (k : ℕ) : f k ≤ f n + r n := by
    rcases le_total k n with hk | hk
    · exact (hm hk).trans (le_add_of_nonneg_right (hr n hn))
    have hk' : f k + r k ≤ f n + r n := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ m hnm ih =>
        have h2 := hn.trans hnm
        exact (hstep m h2 (hbound m h2)).trans ih
    exact (le_add_of_nonneg_right (hr k (hn.trans hk))).trans hk'
  have hb : BddAbove (Set.range f) := by
    refine ⟨f 2 + r 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hfix 2 le_rfl k
  exact ⟨_, tendsto_atTop_ciSup hm hb, le_ciSup hb 2,
    fun n hn => ⟨le_ciSup hb n, ciSup_le (hfix n hn)⟩⟩

private lemma primes_succ (n : ℕ) :
    primes (n+1) = if (n+1).Prime then insert (n+1) (primes n) else primes n := by
  by_cases hp : (n+1).Prime
  · rw [ite_eq_left hp]
    ext k
    simp only [primes, mem_filter, mem_Icc, mem_insert]
    have h2 := hp.two_le
    by_cases he : k = n+1
    · subst k
      simp [hp, h2]
    · simp only [he, false_or]
      exact and_congr (and_congr_right (fun _ => by omega)) Iff.rfl
  · rw [ite_eq_right hp]
    ext k
    simp only [primes, mem_filter, mem_Icc]
    by_cases he : k = n+1
    · subst k
      simp [hp]
    · exact and_congr (and_congr_right (fun _ => by omega)) Iff.rfl

private lemma cf_succ (n : ℕ) :
    cf (n+1) = if (n+1).Prime then (1 + 1 / (((n:ℝ)+1) * n)) * cf n else cf n := by
  have hn : n+1 ∉ primes n := by simp [primes]
  unfold cf
  rw [primes_succ]
  split
  · rw [prod_insert hn]
    simp
  · rfl

private lemma lf_succ (n : ℕ) :
    lf (n+1) = if (n+1).Prime then
      Real.log ((n:ℝ)+1) / (((n:ℝ)+1)*n+1) + lf n else lf n := by
  have hn : n+1 ∉ primes n := by simp [primes]
  unfold lf
  rw [primes_succ]
  split
  · rw [sum_insert hn, Nat.cast_succ, show ((n:ℝ)+1)^2 - (n+1) + 1 = (n+1)*n+1 by ring]
  · rfl

private lemma cf_mono : Monotone cf := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cf_succ]
  split
  · have hc : 0 ≤ cf n := by
      unfold cf
      refine prod_nonneg fun p hp => ?_
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      have : 0 ≤ (p:ℝ) - 1 := by linarith
      positivity
    exact le_mul_of_one_le_left hc (le_add_of_nonneg_right (by positivity))
  · exact le_rfl

private lemma lf_mono : Monotone lf := by
  apply monotone_nat_of_le_succ
  intro n
  rw [lf_succ]
  split
  · have : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by simp)
    exact le_add_of_nonneg_left (by positivity)
  · exact le_rfl

private lemma cf_two : cf 2 = 3/2 := by
  have ht : primes 2 = {2} := by simp [primes, Nat.prime_two]
  norm_num [cf, ht]

private lemma cf_step (n : ℕ) (hn : 2 ≤ n) (hc : cf n + 3/(n:ℝ) ≤ cf 2 + 3/(2:ℕ)) :
    cf (n+1) + 3/((n+1:ℕ):ℝ) ≤ cf n + 3/(n:ℝ) := by
  have h : cf n ≤ 3 := by
    rw [cf_two] at hc
    norm_num at hc
    linarith [show 0 ≤ 3 / (n:ℝ) by positivity]
  rw [cf_succ, Nat.cast_succ]
  split
  · field_simp
    linarith
  · gcongr
    linarith

private lemma lf_step (n : ℕ) (hn : 2 ≤ n) :
    lf (n+1) + (Real.log (n+1:ℕ) + 2) / (n+1:ℕ) ≤
      lf n + (Real.log n + 2)/(n:ℝ) := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by positivity
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by simp)
  have hadd : lf (n+1) ≤ Real.log ((n:ℝ)+1) / (((n:ℝ)+1)*n) + lf n := by
    rw [lf_succ]
    split
    · gcongr
      linarith
    · exact le_add_of_nonneg_left (by positivity)
  rw [Nat.cast_succ]
  refine (add_le_add_left hadd _).trans ?_
  have ht : ((n:ℝ)+1) * (Real.log ((n:ℝ)+1) - Real.log n) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (log_step n hpos) (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
    field_simp
    linarith
  field_simp
  linarith

theorem constants : ∃ C β : ℝ, 1 < C ∧ Tendsto cf atTop (nhds C) ∧
    Tendsto bf atTop (nhds β) ∧
    (∀ P : ℕ, 3 ≤ P → |C - cf P| ≤ 6 / (P : ℝ)) ∧
    (∀ P : ℕ, 3 ≤ P → |β - (2 * hf P - 1 - 2 * lf P)| ≤ 10 * Real.log P / (P : ℝ)) := by
  obtain ⟨C, hC, hC2, hc⟩ := truncation cf (fun n => 3 / (n:ℝ)) cf_mono
    (fun _ _ => by positivity) cf_step
  have hpos : ∀ n : ℕ, 2 ≤ n → 0 ≤ (Real.log n + 2)/(n:ℝ) := by
    intro n hn
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    positivity
  obtain ⟨Y, hY, _, hy⟩ := truncation lf (fun n => (Real.log n + 2)/(n:ℝ)) lf_mono
    hpos (fun n hn _ => lf_step n hn)
  refine ⟨C, 2 * Real.eulerMascheroniConstant - 1 - 2 * Y, ?_, hC,
    (hY.const_mul 2).const_sub _, ?_, ?_⟩
  · linarith [cf_two]
  · intro P hP
    obtain ⟨hp, hh⟩ := hc P (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    exact (sub_le_iff_le_add'.mpr hh).trans (by gcongr; norm_num)
  · intro P hP
    obtain ⟨hp, hh⟩ := hy P (by omega)
    obtain ⟨hlo, hhi⟩ := abs_le.mp (harmonic_est P (by omega))
    have hP3 : (3:ℝ) ≤ P := by exact_mod_cast hP
    have hn : 1 ≤ Real.log P := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9]
    have hnum : 2 * (1 / (P:ℝ) + (Real.log P + 2) / P) ≤ 10 * Real.log P / P := by
      field_simp
      linarith
    have : 0 ≤ (Real.log P + 2) / (P:ℝ) := hpos P (by omega)
    rw [abs_le]
    constructor <;> linarith

end TDiv
end
end
