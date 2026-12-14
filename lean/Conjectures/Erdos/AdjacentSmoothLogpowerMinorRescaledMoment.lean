import Mathlib


noncomputable section

namespace AstraMinor

open scoped Classical

def largestPrime (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
def smoothIndicator (y : ℝ) (n : ℕ) : ℝ := if (largestPrime n : ℝ) ≤ y then 1 else 0
def cutoffU (X : ℝ) : ℝ := Real.log (Real.log X)
def graphScale (A : ℕ) (X : ℝ) : ℝ := (Real.log X) ^ (1 / (A : ℝ))
def AppendixWindow (A : ℕ) (X u Z : ℝ) (D : ℕ) : Prop :=
  u ∈ Set.Icc (1 : ℝ) (cutoffU X) ∧ 0 < Z ∧ 0 < D ∧
    |Real.log (Z/X)| ≤ 104 * graphScale A X ∧
    (1/2 : ℝ) * (graphScale A X) ^ (199/200 : ℝ) ≤ Real.log D ∧
    Real.log D ≤ 2 * graphScale A X
def shortOpen {R : Type} [AddCommMonoid R] (f : ℕ → R) (x h : ℝ) : R :=
  ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, f n
def frozenCenteredLabel (rho : ℝ → ℝ) (X u : ℝ) (n : ℕ) : ℝ :=
  smoothIndicator (X ^ (1/u)) n - rho u
def phase (t : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * (k : ℝ)) : ℂ) * Complex.I)
def dirichletCap (D : ℕ) : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-10 : ℝ)⌋₊
def Approximates (D : ℕ) (α : ℝ) (r : ℚ) : Prop :=
  r.den ≤ dirichletCap D ∧ |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * dirichletCap D)
def shortFourierIntegral (rho : ℝ → ℝ) (X u Z : ℝ) (D : ℕ) (α : ℝ) : ℝ :=
  (∫ t in Z..(2*Z), ‖shortOpen (fun n => (frozenCenteredLabel rho X u n : ℂ) * phase α n)
      t (D : ℝ)‖) / (Z * D)
def mertensInput (K : ℝ) : Prop :=
  ∀ x y : ℝ, 2 ≤ x → x ≤ y →
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - Real.log (Real.log x)| ≤ K ∧
    (∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x ≤ (p : ℝ)), (1 - (1 : ℝ) / p)) ≤
      K * Real.log x / Real.log y ∧
    (∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p) ≤
      Real.log (Real.log y / Real.log x) + K
def primesInDyadic (P : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * P)).filter (fun p => P ≤ p)
def selbergInput (K : ℝ) : Prop :=
  ∀ (P : ℕ), 2 ≤ P → ∀ j : ℤ,
    ((Fintype.piFinset (fun _ : Fin 4 => primesInDyadic P)).filter (fun p : Fin 4 → ℕ =>
      (p 0 : ℤ) + p 1 - p 2 - p 3 = j)).card ≤
      K * (P : ℝ)^3 / (Real.log P)^4
def minorArcGeometricBound (L α : ℝ) : ℝ :=
  if phase α 1 = 1 then L
  else min L (2 / ‖phase α 1 - 1‖)
def minorArcBandKernel (S : Finset ℕ) (α V : ℝ) : ℝ :=
  ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, ∑ p₄ ∈ S,
    minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))
def BandFourthRoot : Prop := ∀ (S : Finset ℕ) (P : ℕ)
    (_hS : ∀ p ∈ S, p ≤ 2 * P) (D : ℝ) (_hD : 0 < D) (_hL : 4 ≤ Real.log D)
    (_hPlo : Real.log D ^ 100 / 2 ≤ (P : ℝ)) (_hPhi : (P : ℝ) ≤ Real.sqrt D)
    (α V : ℝ) (_hV : 0 ≤ V) (_hVhi : V ≤ 2 * (D / (P : ℝ)))
    (a : ℤ) (q : ℕ) (_hq : 2 ≤ q)
    (_hqlo : Real.sqrt (Real.log D) < (q : ℝ)) (_hqhi : (q : ℝ) ≤ D / Real.log D ^ 10)
    (_hcop : IsCoprime (q : ℤ) a)
    (_happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (C : ℝ) (_hC : 0 ≤ C)
    (_hEnergy : (Finset.addEnergy S S : ℝ) ≤ C * (P : ℝ) ^ 3 / Real.log (P : ℝ) ^ 4),
    (minorArcBandKernel S α V / (D * (P : ℝ) ^ 3)) ^ (1 / 4 : ℝ) ≤
      ((4440 * C) ^ (1 / 4 : ℝ) / Real.log (P : ℝ)) *
        Real.log D ^ (-(1 / 8) : ℝ)

def cutoff (Z : ℝ) (D : ℕ) : ℕ := 2 * ⌊Z⌋₊ + 1 + D

def marks (D : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊Real.sqrt D⌋₊).filter (fun p => Real.log D ^ 100 ≤ (p : ℝ))

def slice (S : Finset ℕ) (P : ℕ) : Finset ℕ :=
  S.filter fun p => P ≤ p ∧ p < 2*P

def markCount (S : Finset ℕ) (n : ℕ) : ℕ := (S.filter fun p => p ∣ n).card

def ramare (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S.filter (fun p => p ∣ n), (1 : ℝ) / (1 + (markCount S (n / p) : ℝ))

structure Scales (D : ℕ) (Z y : ℝ) : Prop where
  hD : 0 < D
  hZ : 0 < Z
  hL : 1000 ≤ Real.log D
  hlog : 12 * Real.log (Real.log D) ≤ Real.log D
  hroot : Real.log D ^ 100 ≤ Real.sqrt D
  hbig : 2 * Real.log D ^ 2 ≤ Real.log Z
  hy : Real.sqrt D ≤ y
  hDZ : (D : ℝ) + 1 ≤ Z
  hY : (cutoff Z D : ℝ) ≤ 3 * Z

structure MovingWeight (D : ℕ) (Y : ℕ) (F : ℕ → ℂ) : Prop where
  bound : ∀ n, ‖F n‖ ≤ 1
  shift : ∀ n p : ℕ, ‖F (n+p) - F n‖ ≤ 2 * (p : ℝ) / D
  vanish : ∀ n, Y < n → F n = 0

def sieveCost (K : ℝ) : ℝ := 3 * (201*K + 2 + Real.exp (2*K))

def bandCost (C : ℝ) : ℝ := 7 * (4440*C) ^ (1/4 : ℝ)

def totalCost (K C : ℝ) : ℝ := 40 * (sieveCost K + 6 * bandCost C)

def bandTerm (Y : ℕ) (α : ℝ) (b F : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 Y, b m * phase α (p*m) * F (p*m)

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset
open scoped Classical

private def sifted (x : ℝ) (S : Finset ℕ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => ∀ p ∈ S, ¬p ∣ n

private theorem mark_insert {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {n p : ℕ} (hp : p ∈ S) (hd : p ∣ n) :
    (S.filter fun q => q ∣ n) = insert p (S.filter fun q => q ∣ n / p) := by
  ext q
  simp only [mem_insert, mem_filter]
  constructor
  · rintro ⟨hq, hqn⟩
    have hdiv : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hd]
    rcases (hs q hq).dvd_mul.mp hdiv with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (hs q hq) (hs p hp)).mp h)
    · exact Or.inr ⟨hq, h⟩
  · rintro (rfl | ⟨hq, h⟩)
    · exact ⟨hp, hd⟩
    · exact ⟨hq, h.trans (Nat.div_dvd_of_dvd hd)⟩

private theorem ramare_marked {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (n : ℕ) (hn : ∃ p ∈ S, p ∣ n) :
    ramare S n ≤ 1 ∧ ((∀ p ∈ S, ¬p ^ 2 ∣ n) → ramare S n = 1) := by
  let T := S.filter fun p => p ∣ n
  have hne : T.Nonempty := by
    obtain ⟨p, hp, hd⟩ := hn
    exact ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩
  have ht : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hsum : (∑ _p ∈ T, 1 / (T.card : ℝ)) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ ht.ne']
  constructor
  · refine le_trans ?_ hsum.le
    apply sum_le_sum
    intro p hp
    obtain ⟨hps, hd⟩ := mem_filter.mp hp
    have hle : T.card ≤ 1 + markCount S (n / p) := by
      unfold T markCount
      rw [mark_insert hs hps hd, Nat.add_comm]
      exact card_insert_le _ _
    exact one_div_le_one_div_of_le ht (by exact_mod_cast hle)
  · intro hsf
    refine Eq.trans ?_ hsum
    apply sum_congr rfl
    intro p hp
    obtain ⟨hps, hd⟩ := mem_filter.mp hp
    have hnot : p ∉ S.filter (fun q => q ∣ n / p) := by
      intro h
      apply hsf p hps
      rw [sq]
      exact (Nat.dvd_div_iff_mul_dvd hd).mp (mem_filter.mp h).2
    have heq : T.card = 1 + markCount S (n / p) := by
      unfold T markCount
      rw [mark_insert hs hps hd, card_insert_of_notMem hnot, Nat.add_comm]
    rw [heq, Nat.cast_add, Nat.cast_one]

private theorem ramare_pointwise {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    |1 - ramare S n| ≤ (if ∀ p ∈ S, ¬p ∣ n then (1 : ℝ) else 0) +
      ∑ p ∈ S, if p ^ 2 ∣ n then (1 : ℝ) else 0 := by
  rw [sum_boole]
  by_cases h : ∀ p ∈ S, ¬p ∣ n
  · have hzero : ramare S n = 0 := by
      have hset : (S.filter fun p => p ∣ n) = ∅ :=
        filter_eq_empty_iff.mpr h
      rw [ramare, hset, sum_empty]
    rw [ite_eq_left h, hzero, sub_zero, abs_one]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h, zero_add]
    push Not at h
    obtain ⟨hle, heq⟩ := ramare_marked hs n h
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    by_cases hsf : ∀ p ∈ S, ¬p ^ 2 ∣ n
    · rw [heq hsf, sub_self]
      positivity
    · push Not at hsf
      obtain ⟨p, hp, hd⟩ := hsf
      have hne : (S.filter fun q => q ^ 2 ∣ n).Nonempty := ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩
      have hpos : 0 ≤ ramare S n := sum_nonneg fun p _ => by positivity
      refine (sub_le_self _ hpos).trans ?_
      exact_mod_cast (show 1 ≤ (S.filter fun q => q ^ 2 ∣ n).card from card_pos.mpr hne)

private theorem ramare_hit_count (Y d : ℕ) :
    (∑ n ∈ Icc 1 Y, if d ∣ n then (1 : ℝ) else 0) ≤ (Y : ℝ) / d := by
  rw [sum_boole]
  have hset : ((Icc 1 Y).filter fun n => d ∣ n) =
      ((range Y.succ).filter fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨⟨hl, hu⟩, hd⟩
      exact ⟨Nat.lt_succ_of_le hu, Nat.ne_of_gt hl, hd⟩
    · rintro ⟨hu, h0, hd⟩
      exact ⟨⟨Nat.pos_of_ne_zero h0, Nat.le_of_lt_succ hu⟩, hd⟩
  rw [hset, Nat.card_multiples']
  exact Nat.cast_div_le

private theorem ramare_many_hits (Y : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :
    (∑ n ∈ Icc 1 Y, ∑ p ∈ S, if d p ∣ n then (1 : ℝ) else 0) ≤
      ∑ p ∈ S, (Y : ℝ) / d p := by
  calc
    _ = ∑ p ∈ S, ∑ n ∈ Icc 1 Y, if d p ∣ n then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ _ := sum_le_sum fun p _ => ramare_hit_count Y (d p)

private theorem ramare_square_count (Y : ℕ) (S : Finset ℕ) :
    (∑ n ∈ Icc 1 Y, ∑ p ∈ S, if p ^ 2 ∣ n then (1 : ℝ) else 0) ≤
      ∑ p ∈ S, (Y : ℝ) / (p : ℝ) ^ 2 := by
  refine (ramare_many_hits Y S (fun p => p ^ 2)).trans ?_
  exact le_of_eq (sum_congr rfl fun p _ => by rw [Nat.cast_pow])

private theorem ramare_unmarked_count (Y : ℕ) (S : Finset ℕ) :
    (∑ n ∈ Icc 1 Y, if ∀ p ∈ S, ¬p ∣ n then (1 : ℝ) else 0) = ((sifted Y S).card : ℝ) := by
  rw [sifted, Nat.floor_natCast, sum_boole]

private theorem ramare_total {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, |1 - ramare S n|) ≤
      ((sifted Y S).card : ℝ) + ∑ p ∈ S, (Y : ℝ) / (p : ℝ) ^ 2 := by
  have h := sum_le_sum (s := Icc 1 Y) fun n _ => ramare_pointwise hs n
  rw [sum_add_distrib, ramare_unmarked_count] at h
  exact h.trans (add_le_add le_rfl (ramare_square_count Y S))

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset
open scoped Classical

private def sieveDeviation (x : ℝ) (S : Finset ℕ) : ℝ :=
  ((sifted x S).card : ℝ) - x * ∏ p ∈ S, (1 - (1 : ℝ) / p)

private theorem sieve_strike (x : ℝ) {p : ℕ} {S : Finset ℕ}
    (hp : p ∉ S) (hp' : p.Prime) (hs : ∀ q ∈ S, Nat.Prime q) :
    ((sifted x S).filter fun n => p ∣ n) =
      (sifted (x / p) S).image fun m => p * m := by
  have hm (m : ℕ) : m ∈ sifted (x / p) S ↔ p * m ∈ sifted x S := by
    have hpos : 1 ≤ m ↔ 1 ≤ p * m := by
      constructor
      · exact fun h => Nat.mul_pos hp'.pos h
      · intro h
        by_contra! h0
        have hzero : m = 0 := by omega
        simp [hzero] at h
    have havoid : (∀ q ∈ S, ¬q ∣ m) ↔ (∀ q ∈ S, ¬q ∣ p * m) := by
      constructor
      · intro h q hq hd
        rcases (hs q hq).dvd_mul.mp hd with hqp | hqm
        · have e := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp').mp hqp
          exact hp (e ▸ hq)
        · exact h q hq hqm
      · exact fun h q hq hd => h q hq (dvd_mul_of_dvd_right hd p)
    simp only [sifted, Nat.floor_div_natCast, mem_filter, mem_Icc, Nat.le_div_iff_mul_le hp'.pos,
      Nat.mul_comm m p, hpos, havoid]
  ext n
  constructor
  · intro h
    obtain ⟨hn, hd⟩ := mem_filter.mp h
    obtain ⟨m, rfl⟩ := hd
    exact mem_image.mpr ⟨m, (hm m).mpr hn, rfl⟩
  · intro h
    obtain ⟨m, hm', rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(hm m).mp hm', dvd_mul_right _ _⟩

private theorem sieve_step (x : ℝ) {p : ℕ} {S : Finset ℕ}
    (hp : p ∉ S) (hp' : p.Prime) (hs : ∀ q ∈ S, Nat.Prime q) :
    sieveDeviation x (insert p S) = sieveDeviation x S - sieveDeviation (x / p) S := by
  have hkeep : ((sifted x S).filter fun n => ¬p ∣ n) = sifted x (insert p S) := by
    ext n
    simp only [sifted, mem_filter, forall_mem_insert]
    tauto
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun _ _ h => Nat.mul_left_cancel hp'.pos h
  have h := (sifted x S).card_filter_add_card_filter_not (fun n => p ∣ n)
  rw [sieve_strike x hp hp' hs, card_image_of_injective _ hinj, hkeep] at h
  have hc : ((sifted (x / p) S).card : ℝ) + (sifted x (insert p S)).card =
      (sifted x S).card := by exact_mod_cast h
  unfold sieveDeviation
  rw [prod_insert hp, ← hc]
  ring

private theorem sieve_zero (x : ℝ) (hx : 0 ≤ x) {S : Finset ℕ}
    (hs : ∀ q ∈ S, Nat.Prime q) : |sieveDeviation x S| ≤ x := by
  have hcard : (sifted x S).card ≤ ⌊x⌋₊ := by
    have h := card_le_card (show sifted x S ⊆ Icc 1 ⌊x⌋₊ from filter_subset _ _)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  have hle : ((sifted x S).card : ℝ) ≤ x := (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx)
  have hterm (p : ℕ) (hp : p ∈ S) : 0 ≤ 1 - (1 : ℝ) / p := by
    have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (hs p hp).one_le
    exact sub_nonneg.mpr ((div_le_one₀ (zero_lt_one.trans_le h1)).mpr h1)
  have hlo := prod_nonneg hterm
  have hhi := prod_le_one₀ hterm (fun p _ => sub_le_self _ (by positivity))
  unfold sieveDeviation
  apply abs_sub_le_iff.mpr
  exact ⟨(sub_le_self _ (mul_nonneg hx hlo)).trans hle,
    (sub_le_self _ (Nat.cast_nonneg _)).trans (mul_le_of_le_one_right hx hhi)⟩

private theorem sieve_cost_step (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    (a + 1) ^ (r + 1) + (a + 1) ^ r ≤ (a + 1 + 1) ^ (r + 1) := by
  calc
    _ = (a + 1) ^ r * (a + 1 + 1) := by ring
    _ ≤ (a + 1 + 1) ^ r * (a + 1 + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) r
    _ = _ := (pow_succ _ _).symm

private theorem sieve_estimate (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (x : ℝ) (hx : 0 ≤ x) (r : ℕ) :
    |sieveDeviation x S| ≤ ((S.card : ℝ) + 1) ^ r +
      x / 2 ^ r * ∏ p ∈ S, (1 + (2 : ℝ) / p) := by
  induction S using Finset.induction_on generalizing x r with
  | empty =>
    have hcard : (sifted x ∅).card = ⌊x⌋₊ := by simp [sifted]
    rw [sieveDeviation, hcard, prod_empty, mul_one, card_empty, Nat.cast_zero,
      zero_add, one_pow, prod_empty, mul_one]
    have hf := Nat.floor_le hx
    rw [abs_of_nonpos (sub_nonpos.mpr hf)]
    linarith [Nat.lt_floor_add_one x, show (0 : ℝ) ≤ x / 2 ^ r by positivity]
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self _ _)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    cases r with
    | zero =>
      rw [pow_zero, pow_zero, div_one]
      have hprod : 1 ≤ ∏ q ∈ insert p S, (1 + (2 : ℝ) / q) :=
        one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)
      exact (sieve_zero x hx hs).trans
        ((le_mul_of_one_le_right hx hprod).trans (le_add_of_nonneg_left zero_le_one))
    | succ r =>
      rw [sieve_step x hp hp' hS, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,
        prod_insert hp]
      have h1 := ih hS x hx (r + 1)
      have h2 := ih hS (x / p) (by positivity) r
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [add_add_add_comm]
      apply add_le_add (sieve_cost_step _ (by positivity) r)
      rw [pow_succ (2 : ℝ), div_mul_eq_div_div]
      exact le_of_eq (by ring)

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset
open scoped Classical

private theorem marks_prime {D p : ℕ} (hp : p ∈ marks D) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

private theorem sieve_floor_cost {D : ℕ} {Z y : ℝ} (sc : Scales D Z y) :
    (((marks D).card : ℝ) + 1) ^ ⌊Real.log D⌋₊ ≤ Z / Real.log D := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast sc.hD
  have hL : 0 < Real.log D := by linarith [sc.hL]
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D from sc.hD)
  have hsub : marks D ⊆ Icc 2 D := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    have hple := Nat.le_of_mem_primesLE hp'
    have hreal : (p : ℝ) ≤ D := (Nat.cast_le.mpr hple).trans
      ((Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hD1)))
    exact mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp', by exact_mod_cast hreal⟩
  have hcard : ((marks D).card : ℝ) + 1 ≤ D := by
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    have hD0 := sc.hD
    exact_mod_cast (show (marks D).card + 1 ≤ D by omega)
  have hlc := Real.log_le_log (by positivity) hcard
  have hlc0 : 0 ≤ Real.log (((marks D).card : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  have hmain := mul_le_mul (Nat.floor_le hL.le) hlc hlc0 hL.le
  apply (Real.log_le_log_iff (by positivity) (div_pos sc.hZ hL)).mp
  rw [Real.log_pow, Real.log_div sc.hZ.ne' hL.ne']
  have hsq : Real.log D ≤ Real.log D ^ 2 :=
    le_self_pow₀ (by linarith [sc.hL]) (by decide)
  nlinarith only [hmain, hsq, sc.hbig, Real.log_le_self hL.le]

private theorem sieve_depth {D : ℕ} {Z y : ℝ} (sc : Scales D Z y) :
    Real.log D ^ 3 ≤ (2 : ℝ) ^ ⌊Real.log D⌋₊ := by
  have hL : 0 < Real.log D := by linarith [sc.hL]
  have hR : Real.log D / 2 ≤ (⌊Real.log D⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.log D), sc.hL]
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul hR h2 (by norm_num) (Nat.cast_nonneg _)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow]
  norm_num
  linarith only [hmul, sc.hlog]

private theorem sieve_reciprocals {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hm : mertensInput K) :
    (∑ p ∈ marks D, (1 : ℝ) / p) ≤ Real.log (Real.log D) + K := by
  have hL : 0 < Real.log D := by linarith [sc.hL]
  have hpow : Real.log D ≤ Real.log D ^ 100 :=
    le_self_pow₀ (by linarith [sc.hL]) (by decide)
  have hs : 2 ≤ Real.sqrt D := by linarith [sc.hroot, sc.hL]
  have h := (hm (Real.sqrt D) (Real.sqrt D) hs le_rfl).1
  have hl : Real.log (Real.log (Real.sqrt D)) ≤ Real.log (Real.log D) := by
    rw [Real.log_sqrt (Nat.cast_nonneg _)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hsub : marks D ⊆ Nat.primesLE ⌊Real.sqrt D⌋₊ := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  linarith only [hl, (abs_le.mp h).2]

private theorem sieve_main_factor {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hm : mertensInput K) :
    (∏ p ∈ marks D, (1 - (1 : ℝ) / p)) ≤ 200 * K * Real.log (Real.log D) / Real.log D := by
  have hpow : Real.log D ≤ Real.log D ^ 100 :=
    le_self_pow₀ (by linarith [sc.hL]) (by decide)
  have h2 : 2 ≤ Real.log D ^ 100 := by linarith [sc.hL]
  refine (hm _ _ h2 sc.hroot).2.1.trans ?_
  rw [Real.log_pow, Real.log_sqrt (Nat.cast_nonneg _)]
  push_cast
  exact le_of_eq (by ring)

private theorem sieve_tail_factor {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hm : mertensInput K) :
    (∏ p ∈ marks D, (1 + (2 : ℝ) / p)) ≤ Real.exp (2 * K) * Real.log D ^ 2 := by
  have hL : 0 < Real.log D := by linarith [sc.hL]
  calc
    _ ≤ ∏ p ∈ marks D, Real.exp (2 * ((1 : ℝ) / p)) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p _
      rw [show 1 + (2 : ℝ) / p = 2 * (1 / (p : ℝ)) + 1 by ring]
      exact Real.add_one_le_exp _
    _ = Real.exp (2 * ∑ p ∈ marks D, (1 : ℝ) / p) := by rw [mul_sum, Real.exp_sum]
    _ ≤ Real.exp (2 * K + 2 * Real.log (Real.log D)) := by
      apply Real.exp_le_exp.mpr
      linarith only [sieve_reciprocals sc hm]
    _ = _ := by
      rw [Real.exp_add, two_mul (Real.log (Real.log D)), Real.exp_add, Real.exp_log hL, sq]

private theorem sieve_repeat {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hm : mertensInput K) (Y : ℕ) :
    (∑ p ∈ marks D, (Y : ℝ) / (p : ℝ) ^ 2) ≤
      (Y : ℝ) / Real.log D * (Real.log (Real.log D) + K) := by
  have hL : 0 < Real.log D := by linarith [sc.hL]
  have hpow : Real.log D ≤ Real.log D ^ 100 :=
    le_self_pow₀ (by linarith [sc.hL]) (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sieve_reciprocals sc hm)
    (by positivity : 0 ≤ (Y : ℝ) / Real.log D))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hlp : Real.log D ≤ (p : ℝ) := hpow.trans (mem_filter.mp hp).2
  rw [show (Y : ℝ) / (p : ℝ) ^ 2 = (Y : ℝ) / p * (1 / (p : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hL hlp)
    (by positivity)

private theorem sieve_tail_bound {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hm : mertensInput K) (Y : ℕ) :
    (Y : ℝ) / 2 ^ ⌊Real.log D⌋₊ * (∏ p ∈ marks D, (1 + (2 : ℝ) / p)) ≤
      (Y : ℝ) / Real.log D * Real.exp (2 * K) := by
  have hL : 0 < Real.log D := by linarith [sc.hL]
  calc
    _ ≤ (Y : ℝ) / Real.log D ^ 3 * (Real.exp (2 * K) * Real.log D ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (sieve_depth sc)) (sieve_tail_factor sc hm)
        (prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by field_simp

private theorem sieve_unmarked {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hm : mertensInput K) (Y : ℕ) :
    ((sifted Y (marks D)).card : ℝ) ≤
      (Y : ℝ) * (200 * K * Real.log (Real.log D) / Real.log D) +
        (Z / Real.log D + (Y : ℝ) / Real.log D * Real.exp (2 * K)) := by
  have h := sieve_estimate (marks D) (fun _ hp => marks_prime hp)
    Y (Nat.cast_nonneg _) ⌊Real.log D⌋₊
  have hδ := (le_abs_self _).trans h
  unfold sieveDeviation at hδ
  refine (sub_le_iff_le_add'.mp hδ).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (sieve_main_factor sc hm) (Nat.cast_nonneg _))
    (add_le_add (sieve_floor_cost sc) (sieve_tail_bound sc hm Y))

private theorem sieve_combine {Y Z L T K : ℝ} (hZ : 0 < Z) (hL : 0 < L)
    (hT : 1 ≤ T) (hK : 0 < K) (hY : Y ≤ 3 * Z) :
    Y * (200 * K * T / L) + (Z / L + Y / L * Real.exp (2 * K)) + Y / L * (T + K) ≤
      sieveCost K * Z * T / L := by
  have hT0 := zero_lt_one.trans_le hT
  have hZT : 3 * Z ≤ 3 * Z * T := le_mul_of_one_le_right (by positivity) hT
  have hTK : T + K ≤ T * (1 + K) := by nlinarith
  calc
    _ ≤ 3 * Z * (200 * K * T / L) +
        (3 * Z * T / L + 3 * Z * T / L * Real.exp (2 * K)) + 3 * Z / L * (T * (1 + K)) := by
      apply add_le_add
      · apply add_le_add (mul_le_mul_of_nonneg_right hY (by positivity))
        apply add_le_add
        · exact div_le_div_of_nonneg_right (by linarith only [hZT, hZ]) hL.le
        · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hY.trans hZT) hL.le)
            (Real.exp_pos _).le
      · exact mul_le_mul (div_le_div_of_nonneg_right hY hL.le) hTK (by positivity) (by positivity)
    _ = _ := by unfold sieveCost; ring

theorem ramare_error {D : ℕ} {Z y K : ℝ} (sc : Scales D Z y)
    (hK : 0 < K) (hm : mertensInput K) :
    (∑ n ∈ Finset.Icc 1 (cutoff Z D), |1 - ramare (marks D) n|) ≤
      sieveCost K * Z * Real.log (Real.log D) / Real.log D := by
  have hL : 0 < Real.log D := by linarith [sc.hL]
  have hT : 1 ≤ Real.log (Real.log D) :=
    (Real.le_log_iff_exp_le hL).mpr (by linarith [Real.exp_one_lt_d9, sc.hL])
  have h := ramare_total (S := marks D) (fun _ hp => marks_prime hp) (cutoff Z D)
  exact h.trans ((add_le_add (sieve_unmarked sc hm _) (sieve_repeat sc hm _)).trans
    (sieve_combine sc.hZ hL hT hK sc.hY))

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset
open scoped ComplexConjugate

lemma phase_norm (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp_mul_I]
  simp [Complex.mul_im]

private lemma phase_next (t : ℝ) (m n : ℕ) :
    phase t (m + (n + 1)) = phase t 1 * phase t (m+n) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma telescope (z w : ℕ → ℂ) (r : ℂ) (hz : ∀ i, z (i+1) = r * z i) (V : ℕ) :
    (∑ i ∈ range V, z i * w i) * (r-1) =
       z V * w V - z 0 * w 0 - ∑ i ∈ range V, z (i+1) * (w (i+1) - w i) := by
  induction V with
  | zero => simp
  | succ V ih =>
    rw [sum_range_succ, sum_range_succ, add_mul, ih, hz V]
    ring

private lemma geometric_aux {V : ℕ} {t R : ℝ} {z w : ℕ → ℂ}
    (hstep : ∀ i, z (i+1) = phase t 1 * z i) (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hd : ∀ i, ‖w (i+1) - w i‖ ≤ R)
    (hR : (V : ℝ) * R ≤ 16) :
    ‖∑ i ∈ range V, z i * w i‖ ≤ 9 * minorArcGeometricBound V t := by
  classical
  have hzw (i : ℕ) : ‖z i * w i‖ ≤ 1 := by rw [norm_mul, hz, one_mul]; exact hw i
  have hbase : ‖∑ i ∈ range V, z i * w i‖ ≤ (V : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range V, (1 : ℝ) := Finset.sum_le_sum fun i _ => hzw i
      _ = _ := by simp
  have hbasic : ‖∑ i ∈ range V, z i * w i‖ ≤ 9 * (V : ℝ) := by
    linarith only [hbase, Nat.cast_nonneg (α := ℝ) V]
  unfold minorArcGeometricBound
  split
  · exact hbasic
  rename_i hne
  have hp : 0 < ‖phase t 1 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdif : ‖∑ i ∈ range V, z (i+1) * (w (i+1) - w i)‖ ≤ 16 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range V, R := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, hz, one_mul]
        exact hd i
      _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; exact hR
  have hnum : ‖∑ i ∈ range V, z i * w i‖ * ‖phase t 1 - 1‖ ≤ 18 := by
    rw [← norm_mul, telescope z w _ hstep V]
    refine (norm_sub_le _ _).trans ?_
    have he := norm_sub_le (z V * w V) (z 0 * w 0)
    linarith only [he, hzw V, hzw 0, hdif]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9)]
  refine le_min hbasic ?_
  rw [← mul_div_assoc, le_div_iff₀ hp]
  norm_num
  exact hnum

def fourProd (a b c d : ℂ) : ℂ := (a * b) * conj (c * d)

private lemma norm_prod_le_one {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

private lemma norm_prod_diff {a b a' b' : ℂ} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  rw [show a * b - a' * b' = (a - a') * b' + a * (b - b') by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb')
    (mul_le_of_le_one_left (norm_nonneg _) ha)

private lemma fourProd_norm {a b c d : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖fourProd a b c d‖ ≤ 1 := by
  refine norm_prod_le_one (norm_prod_le_one ha hb) ?_
  rw [RCLike.norm_conj]
  exact norm_prod_le_one hc hd

private lemma fourProd_diff {a b c d a' b' c' d' : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hb' : ‖b'‖ ≤ 1) (hc' : ‖c'‖ ≤ 1) (hd' : ‖d'‖ ≤ 1) :
    ‖fourProd a b c d - fourProd a' b' c' d'‖ ≤
      (‖a - a'‖ + ‖b - b'‖) + (‖c - c'‖ + ‖d - d'‖) := by
  unfold fourProd
  have hconj : ‖conj (c' * d')‖ ≤ 1 := by
    rw [RCLike.norm_conj]
    exact norm_prod_le_one hc' hd'
  refine (norm_prod_diff (norm_prod_le_one ha hb) hconj).trans ?_
  rw [← map_sub, RCLike.norm_conj]
  exact add_le_add (norm_prod_diff ha hb') (norm_prod_diff hc hd')

private lemma fourProd_phase (α : ℝ) (a b c d m : ℕ) :
    fourProd (phase α (a*m)) (phase α (b*m)) (phase α (c*m)) (phase α (d*m)) =
      phase (α * ((a : ℝ) + b - c - d)) m := by
  unfold fourProd phase
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def weightedPhase (α : ℝ) (F : ℕ → ℂ) (m p : ℕ) : ℂ :=
  phase α (p*m) * F (p*m)

private lemma split_phase (α : ℝ) (F : ℕ → ℂ) (m a b c d : ℕ) :
    fourProd (weightedPhase α F m a) (weightedPhase α F m b)
      (weightedPhase α F m c) (weightedPhase α F m d) =
      phase (α * ((a : ℝ) + b - c - d)) m *
        fourProd (F (a*m)) (F (b*m)) (F (c*m)) (F (d*m)) := by
  rw [← fourProd_phase]
  unfold weightedPhase fourProd
  simp only [map_mul]
  ring

lemma fourth_entry {D Y P V : ℕ} {F : ℕ → ℂ}
    (hD : 0 < D) (hF : MovingWeight D Y F) (hV : (V : ℝ) * P ≤ D)
    (α : ℝ) (s a b c d : ℕ) (ha : a ≤ 2*P) (hb : b ≤ 2*P)
    (hc : c ≤ 2*P) (hd : d ≤ 2*P) :
    ‖∑ i ∈ range V, fourProd (weightedPhase α F (s+i) a) (weightedPhase α F (s+i) b)
      (weightedPhase α F (s+i) c) (weightedPhase α F (s+i) d)‖ ≤
        9 * minorArcGeometricBound V (α * ((a : ℝ) + b - c - d)) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let t := α * ((a : ℝ) + b - c - d)
  let w := fun i => fourProd (F (a*(s+i))) (F (b*(s+i))) (F (c*(s+i))) (F (d*(s+i)))
  let R : ℝ := 4 * P / (D : ℝ)
  have hdiff (p i : ℕ) (hp : p ≤ 2*P) :
      ‖F (p*(s+(i+1))) - F (p*(s+i))‖ ≤ R := by
    rw [← Nat.add_assoc, Nat.mul_succ]
    refine (hF.shift _ p).trans ?_
    refine div_le_div_of_nonneg_right ?_ hDr.le
    have hpr : (p : ℝ) ≤ 2*P := by exact_mod_cast hp
    linarith only [hpr]
  have hw (i : ℕ) : ‖w i‖ ≤ 1 :=
    fourProd_norm (hF.bound _) (hF.bound _) (hF.bound _) (hF.bound _)
  have hwd (i : ℕ) : ‖w (i+1) - w i‖ ≤ (R+R)+(R+R) := by
    unfold w
    refine (fourProd_diff (hF.bound _) (hF.bound _) (hF.bound _)
      (hF.bound _) (hF.bound _) (hF.bound _)).trans ?_
    exact add_le_add (add_le_add (hdiff a i ha) (hdiff b i hb))
      (add_le_add (hdiff c i hc) (hdiff d i hd))
  have hR : (V : ℝ) * ((R+R)+(R+R)) ≤ 16 := by
    unfold R
    field_simp
    linarith only [hV]
  simp_rw [split_phase]
  exact geometric_aux (phase_next t s) (fun i => phase_norm t (s+i)) hw hwd hR

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset
open scoped ComplexConjugate

private lemma fourth_power (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = fourProd z z z z := by
  rw [Complex.ofReal_pow, show (‖z‖ : ℂ) ^ 4 = ((‖z‖ : ℂ) ^ 2)^2 by ring,
    ← Complex.mul_conj']
  unfold fourProd
  rw [map_mul]
  ring

private lemma fourth_expand (S : Finset ℕ) (f : ℕ → ℂ) :
    ((‖∑ p ∈ S, f p‖ ^ 4 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, fourProd (f a) (f b) (f c) (f d) := by
  rw [fourth_power]
  unfold fourProd
  rw [sum_mul_sum]
  simp only [map_sum]
  simp only [sum_mul]
  simp only [mul_sum]

private lemma commute_four (S T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ i ∈ T, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, f i a b c d) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, ∑ i ∈ T, f i a b c d := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]

def response (S : Finset ℕ) (α : ℝ) (F : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ S, weightedPhase α F m p

lemma block_fourth {D Y P V : ℕ} {F : ℕ → ℂ}
    (hD : 0 < D) (hF : MovingWeight D Y F) (hV : (V : ℝ) * P ≤ D)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p ≤ 2*P) (α : ℝ) (s : ℕ) :
    (∑ i ∈ range V, ‖response S α F (s+i)‖ ^ 4) ≤ 9 * minorArcBandKernel S α V := by
  have hpos : 0 ≤ ∑ i ∈ range V, ‖response S α F (s+i)‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine le_trans (le_of_eq ?_) ?_ (b := ‖((∑ i ∈ range V, ‖response S α F (s+i)‖ ^ 4 : ℝ) : ℂ)‖)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  rw [Complex.ofReal_sum]
  unfold response minorArcBandKernel
  simp_rw [fourth_expand]
  rw [commute_four]
  simp_rw [mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  exact fourth_entry hD hF hV α s a b c d (hS a ha) (hS b hb) (hS c hc) (hS d hd)

private lemma pad_blocks (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (V M B : ℕ) (hpad : M ≤ B * V) {K : ℝ}
    (hblock : ∀ s : ℕ, (∑ i ∈ range V, f (s+i)) ≤ K) :
    (∑ m ∈ Icc 1 M, f m) ≤ (B : ℝ) * K := by
  have hfull (b : ℕ) : (∑ i ∈ range (b*V), f (1+i)) ≤ (b : ℝ) * K := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
      simp_rw [← Nat.add_assoc]
      exact add_le_add ih (hblock (1+b*V))
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpad)
    (fun i _ _ => hf (1+i))).trans (hfull B)

lemma fourth_to_first (f : ℕ → ℂ) (M V B : ℕ) (hpad : M ≤ B * V)
    {K : ℝ} (hblock : ∀ s : ℕ, (∑ i ∈ range V, ‖f (s+i)‖ ^ 4) ≤ K) :
    (∑ m ∈ Icc 1 M, ‖f m‖) ^ 4 ≤ (M : ℝ)^3 * (B * K) := by
  have hpow := pow_sum_le_card_mul_sum_pow (s := Icc 1 M) (f := fun m => ‖f m‖)
    (fun _ _ => norm_nonneg _) 3
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_left
    (pad_blocks (fun m => ‖f m‖ ^ 4) (fun _ => by positivity) V M B hpad hblock)
    (by positivity))

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset

private lemma block_param {D Y P : ℕ} {Z : ℝ}
    (hP : 0 < P) (hPD : P ≤ D) (hDZ : (D : ℝ) ≤ Z) (hY : (Y : ℝ) ≤ 3 * Z) :
    let V := D / P
    let M := Y / P
    let B := M / V + 1
    M ≤ B * V ∧ (V : ℝ) * P ≤ D ∧ (M : ℝ) * P ≤ 3 * Z ∧ (B : ℝ) * D ≤ 7 * Z := by
  intro V M B
  have hV : 0 < V := Nat.div_pos hPD hP
  have hpad : M < B * V := (Nat.div_lt_iff_lt_mul hV).mp (Nat.lt_succ_self _)
  have hupper : V * P ≤ D := Nat.div_mul_le_self _ _
  have hbound : D < (V+1)*P := (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self _)
  have hlower : D ≤ (2*V)*P :=
    hbound.le.trans (Nat.mul_le_mul_right P (by omega))
  have hm : M*P ≤ Y := Nat.div_mul_le_self _ _
  have hm' : (M / V)*V ≤ M := Nat.div_mul_le_self _ _
  have hb : (M / V)*D ≤ 2*Y := by
    calc
      _ ≤ (M / V)*((2*V)*P) := Nat.mul_le_mul_left _ hlower
      _ = 2*((M / V)*V*P) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right P hm').trans hm)
  refine ⟨hpad.le, by exact_mod_cast hupper, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast hm : (M : ℝ) * P ≤ Y) hY
  · have hb' : ((M / V : ℕ) : ℝ)*D ≤ 2*(Y : ℝ) := by exact_mod_cast hb
    unfold B
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hb', hY, hDZ]

private lemma rescale_fourth {A M P B D Z K : ℝ}
    (hP : 0 < P) (hD : 0 < D) (hZ : 0 < Z)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hMP : M * P ≤ 3 * Z)
    (hBD : B * D ≤ 7 * Z) (ha : A ^ 4 ≤ M ^ 3 * (B * (9*K))) :
    A ≤ 7 * Z * (K / (D * P^3)) ^ (1/4 : ℝ) := by
  have hroot : ((K / (D * P^3)) ^ (1/4 : ℝ)) ^ (4 : ℕ) = K / (D * P^3) := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (x := K / (D * P^3)) (by positivity) (by decide : (4 : ℕ) ≠ 0))
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, hroot, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (M ^ 3 * (B * (9*K))) * (D * P^3) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (M*P)^3 * (B*D) * (9*K) := by ring
    _ ≤ (M*P)^3 * (7*Z) * (9*K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBD (by positivity)) (by positivity)
    _ ≤ (3*Z)^3 * (7*Z) * (9*K) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMP 3)
          (by positivity)) (by positivity)
    _ = 1701 * (Z^4 * K) := by ring
    _ ≤ 2401 * (Z^4 * K) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

lemma kernel_nonneg (S : Finset ℕ) (α V : ℝ) (hv : 0 ≤ V) :
    0 ≤ minorArcBandKernel S α V := by
  unfold minorArcBandKernel
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  unfold minorArcGeometricBound
  split
  · exact hv
  · exact le_min hv (by positivity)

private lemma bandTerm_bound {P Y D : ℕ} {S : Finset ℕ} {b F : ℕ → ℂ} {α : ℝ}
    (hP : 0 < P) (hS : ∀ p ∈ S, P ≤ p)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hF : MovingWeight D Y F) :
    ‖∑ p ∈ S, bandTerm Y α b F p‖ ≤
      ∑ m ∈ Icc 1 (Y/P), ‖response S α F m‖ := by
  have hdrop (m : ℕ) (hmY : m ∈ Icc 1 Y) (hm : m ∉ Icc 1 (Y/P)) :
      (∑ p ∈ S, b m * phase α (p*m) * F (p*m)) = 0 := by
    have hmin : Y / P < m := by
      simp only [mem_Icc] at hm hmY
      omega
    have hmP : Y < m * P := (Nat.div_lt_iff_lt_mul hP).mp hmin
    refine Finset.sum_eq_zero fun p hp => ?_
    have hbig : Y < p * m := by
      rw [Nat.mul_comm p m]
      exact hmP.trans_le (Nat.mul_le_mul_left m (hS p hp))
    rw [hF.vanish _ hbig, mul_zero]
  unfold bandTerm
  rw [Finset.sum_comm, ← Finset.sum_subset
    (Finset.Icc_subset_Icc_right (Nat.div_le_self Y P)) hdrop]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have heq : (∑ p ∈ S, b m * phase α (p*m) * F (p*m)) = b m * response S α F m := by
    unfold response weightedPhase
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
  rw [heq, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb m)

lemma pre_band {D P : ℕ} {Z y α : ℝ} {S : Finset ℕ} {b F : ℕ → ℂ}
    (sc : Scales D Z y) (hP : 0 < P) (hPD : P ≤ D)
    (hlo : ∀ p ∈ S, P ≤ p) (hhi : ∀ p ∈ S, p ≤ 2*P)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hF : MovingWeight D (cutoff Z D) F) :
    ‖∑ p ∈ S, bandTerm (cutoff Z D) α b F p‖ ≤
      7 * Z * (minorArcBandKernel S α ((D / P : ℕ) : ℝ) / ((D : ℝ) * P^3)) ^ (1/4 : ℝ) := by
  have hDZ : (D : ℝ) ≤ Z := (le_add_of_nonneg_right zero_le_one).trans sc.hDZ
  obtain ⟨hpad, hV, hMP, hBD⟩ := block_param hP hPD hDZ sc.hY
  have hblocks := block_fourth sc.hD hF hV hhi α
  have hpow := fourth_to_first (response S α F) _ _ _ hpad hblocks
  refine (bandTerm_bound hP hlo hb hF).trans ?_
  exact rescale_fourth (Nat.cast_pos.mpr hP) (Nat.cast_pos.mpr sc.hD) sc.hZ
    (Nat.cast_nonneg _) (kernel_nonneg _ _ _ (Nat.cast_nonneg _)) hMP hBD hpow

end AstraMinor

end


noncomputable section

namespace AstraMinor

open Finset

private lemma energy_tuple (S : Finset ℕ) :
    Finset.addEnergy S S ≤
      ((Fintype.piFinset fun _ : Fin 4 => S).filter fun p : Fin 4 → ℕ =>
        (p 0 : ℤ) + p 1 - p 2 - p 3 = 0).card := by
  classical
  unfold Finset.addEnergy
  let f : (ℕ × ℕ) × (ℕ × ℕ) → Fin 4 → ℕ :=
    fun z => ![z.1.1, z.2.1, z.1.2, z.2.2]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    simp only [mem_coe, mem_filter, mem_product] at hz
    obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, heq⟩ := hz
    apply mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact h₁
      · exact h₃
      · exact h₂
      · exact h₄
    · change (z.1.1 : ℤ) + z.2.1 - z.1.2 - z.2.2 = 0
      omega
  · intro x _ y _ h
    exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 2))
      (Prod.ext (congrFun h 1) (congrFun h 3))

private lemma energy_slice {P D : ℕ} {C : ℝ} (hP : 2 ≤ P) (hsel : selbergInput C) :
    (Finset.addEnergy (slice (marks D) P) (slice (marks D) P) : ℝ) ≤
      C * (P : ℝ)^3 / (Real.log P)^4 := by
  have hsub : slice (marks D) P ⊆ primesInDyadic P := by
    intro p hp
    obtain ⟨hmark, hlo, hhi⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp hmark).1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hhi.le, hprime⟩, hlo⟩
  have hcard := (Finset.addEnergy_mono hsub hsub).trans (energy_tuple (primesInDyadic P))
  exact (Nat.cast_le.mpr hcard).trans (hsel P hP 0)

private lemma approx_bounds {D : ℕ} {α : ℝ} {r : ℚ}
    (hL : 1000 ≤ Real.log D) (happ : Approximates D α r)
    (hq : Real.sqrt (Real.log D) < (r.den : ℝ)) :
    2 ≤ r.den ∧ (r.den : ℝ) ≤ (D : ℝ) / Real.log D ^ 10 ∧
    |α - (r.num : ℝ) / (r.den : ℝ)| ≤ 1 / (r.den : ℝ) ^ 2 := by
  have hL' : 0 < Real.log D := by linarith only [hL]
  have hden : 2 ≤ r.den := by
    have h2 : 2 ≤ Real.sqrt (Real.log D) :=
      Real.le_sqrt_of_sq_le (by linarith only [hL])
    exact_mod_cast (h2.trans hq.le)
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hcap : (r.den : ℝ) ≤ dirichletCap D := Nat.cast_le.mpr happ.1
  refine ⟨hden, ?_, ?_⟩
  · unfold dirichletCap at hcap
    refine hcap.trans ((Nat.floor_le (by positivity)).trans ?_)
    rw [Real.rpow_neg hL'.le, Real.rpow_ofNat, div_eq_mul_inv]
  · rw [← Rat.cast_def]
    refine happ.2.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hcap hp.le

private lemma slice_bounds {P D : ℕ} (hne : (slice (marks D) P).Nonempty) :
    Real.log D ^ 100 / 2 ≤ (P : ℝ) ∧ (P : ℝ) ≤ Real.sqrt D := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hmark, hlo, hhi⟩ := mem_filter.mp hp
  obtain ⟨hroot, hlow⟩ := mem_filter.mp hmark
  have hhi' : (p : ℝ) < 2 * P := by exact_mod_cast hhi
  have hroot' := Nat.le_of_mem_primesLE hroot
  exact ⟨by linarith only [hlow, hhi'],
    (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (hlo.trans hroot')⟩

theorem single_band {D : ℕ} {Z y C α : ℝ} {r : ℚ} (sc : Scales D Z y)
    (hC : 0 < C) (hsel : selbergInput C) (hband : BandFourthRoot)
    (happ : Approximates D α r) (hq : Real.sqrt (Real.log D) < (r.den : ℝ))
    (b F : ℕ → ℂ) (hb : ∀ m, ‖b m‖ ≤ 1) (hF : MovingWeight D (cutoff Z D) F)
    (P : ℕ) (hP : 2 ≤ P) (hne : (slice (marks D) P).Nonempty) :
    ‖∑ p ∈ slice (marks D) P, bandTerm (cutoff Z D) α b F p‖ ≤
      bandCost C * Z * Real.log D ^ (-(1/8) : ℝ) / Real.log P := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr sc.hD
  have hP0 : 0 < P := lt_of_lt_of_le (by decide : 0 < 2) hP
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP0
  have hlo (p : ℕ) (hp : p ∈ slice (marks D) P) : P ≤ p := (mem_filter.mp hp).2.1
  have hhi (p : ℕ) (hp : p ∈ slice (marks D) P) : p ≤ 2 * P := (mem_filter.mp hp).2.2.le
  obtain ⟨hPL, hPU⟩ := slice_bounds hne
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from sc.hD)
  have hPD : P ≤ D := Nat.cast_le.mp (hPU.trans (Real.sqrt_le_self_iff.mpr (Or.inr hD1)))
  have hV : ((D / P : ℕ) : ℝ) ≤ 2 * ((D : ℝ) / P) := by
    have hV' : ((D / P : ℕ) : ℝ) ≤ (D : ℝ) / P := by
      rw [le_div_iff₀ hPr]
      exact_mod_cast Nat.div_mul_le_self D P
    exact hV'.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨hq2, hqhi, ha⟩ := approx_bounds sc.hL happ hq
  have hfour := hband (slice (marks D) P) P hhi D hD
    (le_trans (by norm_num : (4 : ℝ) ≤ 1000) sc.hL)
    hPL hPU α ((D / P : ℕ) : ℝ) (Nat.cast_nonneg _) hV r.num r.den
    hq2 hq hqhi r.isCoprime_num_den.symm ha C hC.le (energy_slice hP hsel)
  refine (pre_band sc hP0 hPD hlo hhi hb hF).trans ?_
  refine (mul_le_mul_of_nonneg_left hfour (mul_nonneg (by norm_num) sc.hZ.le)).trans ?_
  unfold bandCost
  exact le_of_eq (by ring)

end AstraMinor

end


namespace AstraMinor

open Real Filter

private theorem minorStart (A : ℕ) (hA : 10000 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, 1000 ≤ t ∧ 100000 * t ≤ exp t ∧
      0 < X ∧ graphScale A X = exp (100 * t) ∧
      cutoffU X ≤ exp t ∧ exp (20001 * t) ≤ log X := by
  have hA' : (10000 : ℝ) ≤ A := by exact_mod_cast hA
  have ha : 0 < (A : ℝ) := by linarith only [hA']
  let s : ℝ → ℝ := fun X => log (log X) / (100 * (A : ℝ))
  have hs : Tendsto s atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const (by positivity)
  have hratio := ((tendsto_exp_div_pow_atTop 1).comp hs).eventually_ge_atTop (100 * (A : ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hs.eventually_ge_atTop 1000,
      hratio] with X hX ht hratio'
  let t := s X
  have ht0 : 0 < t := by change 1000 ≤ t at ht; linarith only [ht]
  change 100 * (A : ℝ) ≤ exp t / t ^ 1 at hratio'
  rw [pow_one, le_div_iff₀ ht0] at hratio'
  have htA := mul_le_mul_of_nonneg_right hA' ht0.le
  have hg : 100000 * t ≤ exp t := by linarith only [hratio', htA, ht0]
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hlogX : 0 < log X := log_pos hX
  have heq : log (log X) = 100 * (A : ℝ) * t := by
    dsimp only [t, s]
    field_simp
  refine ⟨t, ht, hg, hX0, ?_, heq.trans_le hratio', ?_⟩
  · rw [graphScale, rpow_def_of_pos hlogX, heq]
    congr 1
    field_simp
  · apply (le_log_iff_exp_le hlogX).mp
    linarith only [htA, ht0, heq]

private theorem minorGain {a x y : ℝ} (h : a ≤ y - x + 1) :
    a * exp x ≤ exp y := by
  rw [← le_div_iff₀ (exp_pos x), ← exp_sub]
  exact h.trans (add_one_le_exp _)

private theorem minorRoot (n : ℕ) {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (h : (n : ℝ) * log L ≤ log D / 2) : L ^ n ≤ sqrt D := by
  refine (log_le_log_iff (pow_pos hL n) (sqrt_pos.mpr hD)).mp ?_
  rw [log_pow, log_sqrt hD.le]
  exact h

private theorem minorWindow {D t : ℝ} (ht : 1000 ≤ t)
    (hg : 100000 * t ≤ exp t) (hD : 0 < D)
    (hl : (1/2 : ℝ) * exp (100 * t) ^ (199/200 : ℝ) ≤ log D)
    (hu : log D ≤ 2 * exp (100 * t)) :
    1000 ≤ log D ∧ 12 * log (log D) ≤ log D ∧ log D ^ 100 ≤ sqrt D ∧
      log D ≤ exp (101 * t) := by
  rw [rpow_def_of_pos (exp_pos _), log_exp] at hl
  have hlow : exp (99 * t) ≤ log D := by
    have h : 2 * exp (99 * t) ≤ exp (100 * t * (199/200)) :=
      minorGain (by linarith only [ht])
    linarith only [hl, h]
  have hupp : log D ≤ exp (101 * t) := hu.trans (minorGain (by linarith only [ht]))
  have hL : 0 < log D := (exp_pos _).trans_le hlow
  have hlog := (log_le_iff_le_exp hL).mpr hupp
  have hbudget : 100000 * t ≤ log D :=
    hg.trans ((exp_le_exp.mpr (by linarith only [ht])).trans hlow)
  refine ⟨by linarith only [ht, hbudget], by linarith only [ht, hbudget, hlog], ?_, hupp⟩
  refine minorRoot 100 hL hD ?_
  norm_num
  linarith only [ht, hbudget, hlog]

private theorem minorSize {X Z D u t : ℝ} (ht : 1000 ≤ t) (hX : 0 < X)
    (hZ : 0 < Z) (hD : 0 < D) (hl : 1000 ≤ log D) (hL : log D ≤ exp (101 * t))
    (hu : 1 ≤ u) (hu' : u ≤ exp t) (hmax : exp (20001 * t) ≤ log X)
    (hclose : |log (Z/X)| ≤ 104 * exp (100 * t)) :
    2 * log D ^ 2 ≤ log Z ∧ sqrt D ≤ X ^ (1/u) ∧ D + 1 ≤ Z := by
  have hroom : 200 * exp (202 * t) ≤ log X :=
    (minorGain (a := 200) (x := 202 * t) (y := 20001 * t) (by linarith only [ht])).trans hmax
  have hG : exp (100 * t) ≤ exp (202 * t) := exp_le_exp.mpr (by linarith only [ht])
  have hpos : 0 < log D := by linarith only [hl]
  have hL2 : log D ^ 2 ≤ exp (202 * t) := by
    calc
      _ ≤ exp (101 * t) ^ 2 := pow_le_pow_left₀ hpos.le hL 2
      _ = _ := by rw [pow_two, ← exp_add]; congr 1; ring
  rw [log_div hZ.ne' hX.ne'] at hclose
  have hbig : 2 * log D ^ 2 ≤ log Z := by
    linarith only [hroom, hG, hL2, (abs_le.mp hclose).1, exp_pos (202 * t)]
  refine ⟨hbig, ?_, ?_⟩
  · have hu0 := zero_lt_one.trans_le hu
    apply (log_le_log_iff (sqrt_pos.mpr hD) (rpow_pos_of_pos hX _)).mp
    rw [log_sqrt hD.le, log_rpow hX, one_div, ← div_eq_inv_mul, le_div_iff₀ hu0]
    calc
      _ ≤ exp (101 * t) * exp t := mul_le_mul (by linarith only [hpos, hL])
        hu' hu0.le (exp_pos _).le
      _ ≤ exp (20001 * t) := by rw [← exp_add, exp_le_exp]; linarith only [ht]
      _ ≤ _ := hmax
  · have htwo : 2 * D ≤ Z := by
      apply (log_le_log_iff (by positivity : 0 < 2 * D) hZ).mp
      rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hD.ne']
      nlinarith only [hl, hbig, log_two_lt_d9]
    linarith only [htwo, hl, log_le_self hD.le]

theorem eventually_scales (A : ℕ) (hA : 10000 ≤ A) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ (u Z : ℝ) (D : ℕ), AppendixWindow A X u Z D →
      Scales D Z (X ^ (1/u)) := by
  filter_upwards [minorStart A hA] with X hx
  obtain ⟨t, ht, hg, hX, hgraph, hll, hmax⟩ := hx
  intro u Z D hw
  obtain ⟨⟨hu, hu'⟩, hZ, hD, hclose, hl, hr⟩ := hw
  rw [hgraph] at hclose hl hr
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  obtain ⟨hL, hlog, hroot, hupper⟩ := minorWindow ht hg hD' hl hr
  obtain ⟨hbig, hy, hDZ⟩ := minorSize ht hX hZ hD' hL hupper hu (hu'.trans hll) hmax hclose
  refine ⟨hD, hZ, hL, hlog, hroot, hbig, hy, hDZ, ?_⟩
  unfold cutoff
  push_cast
  linarith only [Nat.floor_le hZ.le, hDZ]

private theorem markLevel {D p : ℕ} (hp : p ∈ marks D) :
    Nat.log 2 p ∈ Finset.Icc 1 ⌊2 * log D⌋₊ := by
  obtain ⟨hpmax, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.log_pos (by decide) hprime.two_le, Nat.le_floor ?_⟩
  have hp' : (p : ℝ) ≤ sqrt D :=
    (Nat.cast_le.mpr hpmax).trans (Nat.floor_le (sqrt_nonneg _))
  have hpow : (2 : ℝ) ^ Nat.log 2 p ≤ p := by
    exact_mod_cast Nat.pow_log_le_self 2 hprime.ne_zero
  have h := log_le_log (by positivity) (hpow.trans hp')
  rw [log_pow, log_sqrt (Nat.cast_nonneg D)] at h
  have hj : 0 ≤ (Nat.log 2 p : ℝ) := Nat.cast_nonneg _
  have hhalf : (1/2 : ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  linarith only [h, hj, mul_le_mul_of_nonneg_left hhalf hj]

private theorem markFiber (D j : ℕ) (hj : 1 ≤ j) :
    ((marks D).filter fun p => Nat.log 2 p = j) = slice (marks D) (2 ^ j) := by
  ext p
  have hiff : Nat.log 2 p = j ↔ 2 ^ j ≤ p ∧ p < 2 * 2 ^ j := by
    rw [Nat.log_eq_iff (Or.inl (Nat.ne_of_gt hj)), pow_succ, mul_comm (2 ^ j) 2]
  simp only [slice, Finset.mem_filter, hiff]

private theorem minorHarmonic {L : ℝ} (hL : 1000 ≤ L) :
    (∑ j ∈ Finset.Icc 1 ⌊2 * L⌋₊, (j : ℝ)⁻¹) ≤ 3 * log L := by
  have h := harmonic_floor_le_one_add_log (2 * L) (by linarith only [hL])
  have hp : 0 < L := by linarith only [hL]
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne'] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  have hlow := log_le_log (by norm_num : (0 : ℝ) < 2 * 2)
    (show 2 * 2 ≤ L by linarith only [hL])
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hlow
  linarith only [h, hlow, log_two_gt_d9]

private theorem minorDyadicBound {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (v : ℕ → ℂ) (hv : ∀ P : ℕ, 2 ≤ P → (slice (marks D) P).Nonempty →
      ‖∑ p ∈ slice (marks D) P, v p‖ ≤ B / log P) (j : ℕ) (hj : 1 ≤ j) :
    ‖∑ p ∈ slice (marks D) (2 ^ j), v p‖ ≤ 2 * B * (j : ℝ)⁻¹ := by
  by_cases hn : (slice (marks D) (2 ^ j)).Nonempty
  · have hpow : 2 ≤ 2 ^ j := Nat.le_self_pow (Nat.ne_of_gt hj) _
    have h := hv _ hpow hn
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hlog : 0 < log 2 := by linarith only [log_two_gt_d9]
    apply h.trans
    rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hj' hlog) hj']
    have hhalf : (1/2 : ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hhalf (mul_nonneg hB hj'.le)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, norm_zero]
    positivity

theorem sum_dyadic {D : ℕ} {Z y C : ℝ} (sc : Scales D Z y) (hC : 0 < C)
    (v : ℕ → ℂ)
    (hv : ∀ P : ℕ, 2 ≤ P → (slice (marks D) P).Nonempty →
      ‖∑ p ∈ slice (marks D) P, v p‖ ≤
        bandCost C * Z * Real.log D ^ (-(1/8) : ℝ) / Real.log P) :
    ‖∑ p ∈ marks D, v p‖ ≤
      6 * bandCost C * Z * Real.log D ^ (-(1/8) : ℝ) * Real.log (Real.log D) := by
  let J := Finset.Icc 1 ⌊2 * log D⌋₊
  let B := bandCost C * Z * log D ^ (-(1/8) : ℝ)
  have hB : 0 ≤ B := by
    have hL : 0 < log D := by linarith only [sc.hL]
    have hZ := sc.hZ
    unfold B bandCost
    positivity
  have hmap : ∀ p ∈ marks D, Nat.log 2 p ∈ J := fun _ hp => markLevel hp
  have heq : (∑ j ∈ J, ∑ p ∈ slice (marks D) (2 ^ j), v p) = ∑ p ∈ marks D, v p := by
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hmap v)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [markFiber D j (Finset.mem_Icc.mp hj).1]
  rw [← heq]
  calc
    _ ≤ ∑ j ∈ J, ‖∑ p ∈ slice (marks D) (2 ^ j), v p‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ J, 2 * B * (j : ℝ)⁻¹ := Finset.sum_le_sum fun j hj =>
      minorDyadicBound hB v hv j (Finset.mem_Icc.mp hj).1
    _ ≤ 2 * B * (3 * log (log D)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (minorHarmonic sc.hL) (by positivity)
    _ = _ := by unfold B; ring

private theorem minorAbsorbLog {L : ℝ} (hL : 1 ≤ L) :
    log L / L ≤ 40 * L ^ (-1/10 : ℝ) ∧
      L ^ (-(1/8) : ℝ) * log L ≤ 40 * L ^ (-1/10 : ℝ) := by
  have hp := zero_lt_one.trans_le hL
  have hl : log L ≤ 40 * L ^ (1/40 : ℝ) := by
    have h := log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/40)
    linarith only [h]
  constructor
  · calc
      _ ≤ 40 * L ^ (1/40 : ℝ) / L := div_le_div_of_nonneg_right hl hp.le
      _ = 40 * L ^ ((1/40 : ℝ) - 1) := by rw [rpow_sub_one hp.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
  · calc
      _ ≤ L ^ (-(1/8) : ℝ) * (40 * L ^ (1/40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (rpow_pos_of_pos hp _).le
      _ = 40 * (L ^ (-(1/8) : ℝ) * L ^ (1/40 : ℝ)) := by ring
      _ = _ := by rw [← rpow_add hp, show -(1/8 : ℝ) + 1/40 = -1/10 by norm_num]

theorem absorb {D : ℕ} {Z y K C : ℝ} (sc : Scales D Z y) (hK : 0 < K) (hC : 0 < C) :
    (sieveCost K * Z * Real.log (Real.log D) / Real.log D +
      6 * bandCost C * Z * Real.log D ^ (-(1/8) : ℝ) * Real.log (Real.log D)) / Z ≤
      totalCost K C * Real.log D ^ (-1/10 : ℝ) := by
  have hl : 1 ≤ log D := by linarith only [sc.hL]
  have hp := zero_lt_one.trans_le hl
  have hZ := sc.hZ
  have hs : 0 ≤ sieveCost K := by unfold sieveCost; positivity
  have hb : 0 ≤ 6 * bandCost C := by unfold bandCost; positivity
  obtain ⟨hsieve, hband⟩ := minorAbsorbLog hl
  calc
    _ = sieveCost K * (log (log D) / log D) +
        6 * bandCost C * (log D ^ (-(1/8) : ℝ) * log (log D)) := by
      field_simp
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hsieve hs)
      (mul_le_mul_of_nonneg_left hband hb)).trans_eq (by unfold totalCost; ring)

end AstraMinor


noncomputable section

namespace AstraMinor

open Finset

private lemma label_abs {rho : ℝ → ℝ} {u : ℝ} (hc : rho u ∈ Set.Icc (0 : ℝ) 1)
    (X : ℝ) (n : ℕ) : ‖(frozenCenteredLabel rho X u n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  unfold frozenCenteredLabel smoothIndicator
  split <;> constructor <;> linarith only [hc.1, hc.2]

private lemma label_mul {D p : ℕ} {X Z u : ℝ} (rho : ℝ → ℝ)
    (sc : Scales D Z (X ^ (1/u))) (hp : p ∈ marks D) (m : ℕ) (hm : 0 < m) :
    frozenCenteredLabel rho X u (p*m) = frozenCenteredLabel rho X u m := by
  have hmem := (mem_filter.mp hp).1
  have hpr := Nat.prime_of_mem_primesLE hmem
  have hy : (p : ℝ) ≤ X ^ (1/u) :=
    ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (Nat.le_of_mem_primesLE hmem)).trans sc.hy
  have hiff : (largestPrime (p*m) : ℝ) ≤ X ^ (1/u) ↔ (largestPrime m : ℝ) ≤ X ^ (1/u) := by
    unfold largestPrime
    rw [Nat.primeFactors_mul hpr.ne_zero hm.ne', hpr.primeFactors, Finset.sup_union,
      Finset.sup_singleton, id_eq]
    change ((max 1 (max p (m.primeFactors.sup id)) : ℕ) : ℝ) ≤ X ^ (1/u) ↔
      ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) ≤ X ^ (1/u)
    simp only [Nat.cast_max, max_le_iff, and_iff_right hy]
  unfold frozenCenteredLabel smoothIndicator
  simp only [hiff]

private lemma cofactor_sum (p Y : ℕ) (hp : 0 < p) (f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 Y).filter (fun n => p ∣ n), f n) =
      ∑ m ∈ (Icc 1 Y).filter (fun m => p*m ≤ Y), f (p*m) := by
  refine Finset.sum_bij' (fun n _ => n/p) (fun m _ => p*m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hmem, hdvd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnY⟩ := mem_Icc.mp hmem
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hp,
      (Nat.div_le_self n p).trans hnY⟩, ?_⟩
    rwa [Nat.mul_div_cancel' hdvd]
  · intro m hm
    obtain ⟨hmem, hmY⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (mem_Icc.mp hmem).1, hmY⟩,
      dvd_mul_right p m⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _
    exact Nat.mul_div_cancel_left _ hp
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

private def cofactorWeight (S : Finset ℕ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  Complex.ofReal ((1 : ℝ) / (1 + (markCount S m : ℝ))) * a m

private lemma cofactorWeight_bound {S : Finset ℕ} {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1)
    (m : ℕ) : ‖cofactorWeight S a m‖ ≤ 1 := by
  unfold cofactorWeight
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (ha m)
  exact (div_le_one₀ (by positivity)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))

private lemma ramare_identity {D Y : ℕ} {S : Finset ℕ} {a F : ℕ → ℂ}
    (hpos : ∀ p ∈ S, 0 < p) (ha : ∀ p ∈ S, ∀ m : ℕ, 0 < m → a (p*m) = a m)
    (hF : MovingWeight D Y F) (α : ℝ) :
    (∑ n ∈ Icc 1 Y, (ramare S n : ℂ) * (a n * phase α n * F n)) =
      ∑ p ∈ S, bandTerm Y α (cofactorWeight S a) F p := by
  unfold ramare
  simp_rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp := hpos p hp
  rw [← Finset.sum_filter, cofactor_sum p Y hpp]
  unfold bandTerm
  have hdel :
      ∀ m ∈ Icc 1 Y, m ∉ (Icc 1 Y).filter (fun m => p*m ≤ Y) →
        cofactorWeight S a m * phase α (p*m) * F (p*m) = 0 := by
    intro m hm hout
    have hbig : Y < p*m := lt_of_not_ge fun h => hout (mem_filter.mpr ⟨hm, h⟩)
    rw [hF.vanish _ hbig, mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset (fun m => p*m ≤ Y) (Icc 1 Y)) hdel]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  rw [Nat.mul_div_cancel_left m hpp, ha p hp m hm0, cofactorWeight]
  ring

private lemma weighted_loss {S : Finset ℕ} {Y : ℕ} {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 Y, z n‖ - ‖∑ n ∈ Icc 1 Y, (ramare S n : ℂ) * z n‖ ≤
      ∑ n ∈ Icc 1 Y, |1 - ramare S n| := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz n)

theorem ramare_transfer {D : ℕ} {X Z u K α : ℝ} {rho : ℝ → ℝ}
    (sc : Scales D Z (X ^ (1/u))) (hc : rho u ∈ Set.Icc (0 : ℝ) 1)
    (hErr : (∑ n ∈ Finset.Icc 1 (cutoff Z D), |1 - ramare (marks D) n|) ≤
      sieveCost K * Z * Real.log (Real.log D) / Real.log D)
    (F : ℕ → ℂ) (hF : MovingWeight D (cutoff Z D) F) :
    ∃ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ 1) ∧
      ‖∑ n ∈ Finset.Icc 1 (cutoff Z D), (frozenCenteredLabel rho X u n : ℂ) * phase α n * F n‖ ≤
        sieveCost K * Z * Real.log (Real.log D) / Real.log D +
          ‖∑ p ∈ marks D, bandTerm (cutoff Z D) α b F p‖
    := by
  let a := fun n => (frozenCenteredLabel rho X u n : ℂ)
  let S := marks D
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := label_abs hc X n
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
  have hinv (p : ℕ) (hp : p ∈ S) (m : ℕ) (hm : 0 < m) : a (p*m) = a m :=
    congrArg Complex.ofReal (label_mul rho sc hp m hm)
  refine ⟨cofactorWeight S a, cofactorWeight_bound ha, ?_⟩
  have hz (n : ℕ) : ‖a n * phase α n * F n‖ ≤ 1 := by
    rw [norm_mul, norm_mul, phase_norm, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans (hF.bound n)
  rw [← ramare_identity hpos hinv hF α]
  exact sub_le_iff_le_add.mp ((weighted_loss hz).trans hErr)

end AstraMinor

end


noncomputable section

namespace AstraMinor

open MeasureTheory Filter
open scoped ComplexConjugate

private def activeStarts (J : Finset ℕ) (D n : ℕ) : Finset ℕ :=
  J.filter fun s => s < n ∧ n ≤ s + D

private def localMean (J : Finset ℕ) (D : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ s ∈ activeStarts J D n, g s) / (D : ℂ)

private theorem normSumOfCard {g : ℕ → ℂ} (hg : ∀ s, ‖g s‖ ≤ 1)
    {S : Finset ℕ} {p : ℕ} (h : S.card ≤ p) : ‖∑ s ∈ S, g s‖ ≤ p := by
  calc
    _ ≤ ∑ s ∈ S, ‖g s‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ S, (1 : ℝ) := Finset.sum_le_sum fun s _ => hg s
    _ ≤ _ := by simpa using (Nat.cast_le.mpr h : (S.card : ℝ) ≤ p)

private theorem localMeanMoving {D Y : ℕ} {J : Finset ℕ} {g : ℕ → ℂ}
    (hD : 0 < D) (hJ : ∀ s ∈ J, s + D ≤ Y) (hg : ∀ s, ‖g s‖ ≤ 1) :
    MovingWeight D Y (localMean J D g) := by
  constructor
  · intro n
    have hs : activeStarts J D n ⊆ Finset.Ico (n - D) n := by
      intro s hs
      obtain ⟨_, hs1, hs2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_Ico.mpr ⟨by omega, hs1⟩
    have hcard : (activeStarts J D n).card ≤ D := by
      refine (Finset.card_le_card hs).trans ?_
      rw [Nat.card_Ico]
      omega
    rw [localMean, norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr hD)]
    exact normSumOfCard hg hcard
  · intro n p
    have hu : activeStarts J D (n+p) \ activeStarts J D n ⊆ Finset.Ico n (n+p) := by
      intro s hs
      simp only [activeStarts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      obtain ⟨⟨hs, hs1, hs2⟩, hnot⟩ := hs
      exact ⟨le_of_not_gt (fun h => hnot ⟨hs, h, by omega⟩), hs1⟩
    have hl : activeStarts J D n \ activeStarts J D (n+p) ⊆
        Finset.Ico (n-D) (n+p-D) := by
      intro s hs
      simp only [activeStarts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      obtain ⟨⟨hs, hs1, hs2⟩, hnot⟩ := hs
      exact ⟨by omega, lt_of_not_ge (fun h => hnot ⟨hs, by omega, by omega⟩)⟩
    have hcu : (activeStarts J D (n+p) \ activeStarts J D n).card ≤ p := by
      refine (Finset.card_le_card hu).trans ?_
      rw [Nat.card_Ico]
      omega
    have hcl : (activeStarts J D n \ activeStarts J D (n+p)).card ≤ p := by
      refine (Finset.card_le_card hl).trans ?_
      rw [Nat.card_Ico]
      omega
    rw [localMean, localMean, ← sub_div, norm_div, Complex.norm_natCast,
      ← Finset.sum_sdiff_sub_sum_sdiff]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (normSumOfCard hg hcu) (normSumOfCard hg hcl))
  · intro n hn
    have hs : activeStarts J D n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs, _, hsn⟩ := Finset.mem_filter.mp hs
      exact hn.not_ge (hsn.trans (hJ s hs))
    rw [localMean, hs, Finset.sum_empty, zero_div]

private def dualUnit (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

private theorem dualUnit_bound (z : ℂ) : ‖dualUnit z‖ ≤ 1 := by
  rw [dualUnit, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z)]
  exact div_self_le_one ‖z‖

private theorem dualUnit_mul (z : ℂ) : dualUnit z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [dualUnit, div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_cancel_right₀ _ hn]

private def discreteBlock (c : ℕ → ℂ) (D s : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc s (s + D), c n

private theorem shortCell (c : ℕ → ℂ) (D k : ℕ) :
    IntervalIntegrable (fun t => ‖shortOpen c t D‖) volume (k : ℝ) ↑(k+1) ∧
    (∫ t in (k : ℝ)..↑(k+1), ‖shortOpen c t D‖) = ‖discreteBlock c D k‖ := by
  have hk : (k : ℝ) ≤ ↑(k+1) := by exact_mod_cast Nat.le_succ k
  have heq : Set.EqOn (fun t => ‖shortOpen c t D‖) (fun _ => ‖discreteBlock c D k‖)
      (Set.Ico (k : ℝ) ↑(k+1)) := by
    intro t ht
    have ht0 := (Nat.cast_nonneg k).trans ht.1
    have hfloor : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, by simpa using ht.2⟩
    dsimp only [shortOpen, discreteBlock]
    rw [Nat.floor_add_natCast ht0, hfloor]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hk, integrableOn_congr_fun heq measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  · rw [intervalIntegral.integral_of_le hk, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico heq, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hk, intervalIntegral.integral_const]
    simp

private theorem shortIntegralBound {Z : ℝ} (hZ : 0 < Z) (c : ℕ → ℂ) (D : ℕ) :
    (∫ t in Z..(2*Z), ‖shortOpen c t D‖) ≤
      ∑ s ∈ Finset.Icc ⌊Z⌋₊ (2 * ⌊Z⌋₊ + 1), ‖discreteBlock c D s‖ := by
  let m := ⌊Z⌋₊
  let n := 2 * m + 1
  have hmn : m ≤ n + 1 := by unfold n; omega
  have hlast : 2 * Z ≤ ↑(n + 1) := by
    unfold n m
    push_cast
    linarith only [Nat.lt_floor_add_one Z]
  have hcell : ∀ k ∈ Set.Ico m (n + 1),
      IntervalIntegrable (fun t => ‖shortOpen c t D‖) volume (k : ℝ) ↑(k+1) :=
    fun k _ => (shortCell c D k).1
  have hint := IntervalIntegrable.trans_iterate_Ico (a := fun k => (k : ℝ)) hmn hcell
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k => (k : ℝ)) hmn hcell
  refine (intervalIntegral.integral_mono_interval (Nat.floor_le hZ.le)
    (show Z ≤ 2 * Z by linarith only [hZ]) hlast
    (Eventually.of_forall fun _ => norm_nonneg _) hint).trans_eq ?_
  rw [← hsum, Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_congr rfl fun s _ => (shortCell c D s).2

private theorem dualSwap {D Y : ℕ} {J : Finset ℕ}
    (hJ : ∀ s ∈ J, s + D ≤ Y) (c g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 Y, c n * ∑ s ∈ activeStarts J D n, g s) =
      ∑ s ∈ J, g s * discreteBlock c D s := by
  simp only [activeStarts, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hfilter : ((Finset.Icc 1 Y).filter fun n => s < n ∧ n ≤ s + D) =
      Finset.Ioc s (s + D) := by
    ext n
    have h := hJ s hs
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_filter, hfilter, discreteBlock, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

private theorem dualExact {D Y : ℕ} {J : Finset ℕ}
    (hJ : ∀ s ∈ J, s + D ≤ Y) (c : ℕ → ℂ) :
    let g := fun s => dualUnit (discreteBlock c D s)
    ‖∑ n ∈ Finset.Icc 1 Y, c n * localMean J D g n‖ =
      (∑ s ∈ J, ‖discreteBlock c D s‖) / (D : ℝ) := by
  intro g
  have heq : (∑ n ∈ Finset.Icc 1 Y, c n * localMean J D g n) =
      ((∑ s ∈ J, ‖discreteBlock c D s‖ : ℝ) : ℂ) / (D : ℂ) := by
    simp_rw [localMean, ← mul_div_assoc]
    rw [← Finset.sum_div, dualSwap hJ c g, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => dualUnit_mul _
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

theorem reduction {D : ℕ} {X Z u K α : ℝ} {rho : ℝ → ℝ}
    (sc : Scales D Z (X ^ (1/u))) (hc : rho u ∈ Set.Icc (0 : ℝ) 1)
    (hErr : (∑ n ∈ Finset.Icc 1 (cutoff Z D), |1 - ramare (marks D) n|) ≤
      sieveCost K * Z * Real.log (Real.log D) / Real.log D) :
    ∃ b F : ℕ → ℂ, (∀ m, ‖b m‖ ≤ 1) ∧ MovingWeight D (cutoff Z D) F ∧
      shortFourierIntegral rho X u Z D α ≤
        (sieveCost K * Z * Real.log (Real.log D) / Real.log D +
          ‖∑ p ∈ marks D, bandTerm (cutoff Z D) α b F p‖) / Z := by
  let c : ℕ → ℂ := fun n => (frozenCenteredLabel rho X u n : ℂ) * phase α n
  let J := Finset.Icc ⌊Z⌋₊ (2 * ⌊Z⌋₊ + 1)
  let g : ℕ → ℂ := fun s => dualUnit (discreteBlock c D s)
  let F := localMean J D g
  have hJ : ∀ s ∈ J, s + D ≤ cutoff Z D := fun s hs =>
    Nat.add_le_add_right (Finset.mem_Icc.mp hs).2 D
  have hF : MovingWeight D (cutoff Z D) F :=
    localMeanMoving sc.hD hJ (fun _ => dualUnit_bound _)
  obtain ⟨b, hb, htransfer⟩ := ramare_transfer (α := α) sc hc hErr F hF
  refine ⟨b, F, hb, hF, ?_⟩
  have hblock : (∫ t in Z..(2*Z), ‖shortOpen c t D‖) / (D : ℝ) ≤
      ‖∑ n ∈ Finset.Icc 1 (cutoff Z D), c n * F n‖ := by
    exact (div_le_div_of_nonneg_right (shortIntegralBound sc.hZ c D) (Nat.cast_nonneg D)).trans_eq
      (dualExact hJ c).symm
  unfold shortFourierIntegral
  rw [mul_comm Z (D : ℝ), ← div_div]
  exact div_le_div_of_nonneg_right (hblock.trans htransfer) sc.hZ.le

end AstraMinor

end


open AstraMinor

set_option maxHeartbeats 1200000 in
theorem Conjectures.Erdos.AdjacentSmoothLogpowerMinorRescaledMoment : (by
  classical
  exact ∀ (rho : ℝ → ℝ) (A : ℕ), 10000 ≤ A →
    (∀ u, rho u ∈ Set.Icc (0 : ℝ) 1) →
    let largestPrime (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
    let smoothIndicator (y : ℝ) (n : ℕ) : ℝ := if (largestPrime n : ℝ) ≤ y then 1 else 0
    let cutoffU (X : ℝ) : ℝ := Real.log (Real.log X)
    let graphScale (A : ℕ) (X : ℝ) : ℝ := (Real.log X) ^ (1 / (A : ℝ))
    let AppendixWindow (A : ℕ) (X u Z : ℝ) (D : ℕ) : Prop :=
      u ∈ Set.Icc (1 : ℝ) (cutoffU X) ∧ 0 < Z ∧ 0 < D ∧
        |Real.log (Z/X)| ≤ 104 * graphScale A X ∧
        (1/2 : ℝ) * (graphScale A X) ^ (199/200 : ℝ) ≤ Real.log D ∧
        Real.log D ≤ 2 * graphScale A X
    let shortOpen {R : Type} [AddCommMonoid R] (f : ℕ → R) (x h : ℝ) : R :=
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, f n
    let frozenCenteredLabel (X u : ℝ) (n : ℕ) : ℝ :=
      smoothIndicator (X ^ (1/u)) n - rho u
    let phase (t : ℝ) (k : ℕ) : ℂ :=
      Complex.exp (((2 * Real.pi * t * (k : ℝ)) : ℂ) * Complex.I)
    let dirichletCap (D : ℕ) : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-10 : ℝ)⌋₊
    let Approximates (D : ℕ) (α : ℝ) (r : ℚ) : Prop :=
      r.den ≤ dirichletCap D ∧ |α - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * dirichletCap D)
    let shortFourierIntegral (X u Z : ℝ) (D : ℕ) (α : ℝ) : ℝ :=
      (∫ t in Z..(2*Z), ‖shortOpen (fun n => (frozenCenteredLabel X u n : ℂ) * phase α n)
          t (D : ℝ)‖) / (Z * D)
    let ArcRate (A : ℕ) (denominator : ℕ → ℕ → Prop) : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ (u Z : ℝ) (D : ℕ), AppendixWindow A X u Z D →
        ∀ (α : ℝ) (r : ℚ), Approximates D α r → denominator D r.den →
          shortFourierIntegral X u Z D α ≤ K * (Real.log D) ^ (-1/10 : ℝ)
    let MinorArcRate (A : ℕ) : Prop := ArcRate A (fun D q => Real.sqrt (Real.log D) < (q : ℝ))
    let PrimeMertensBounds : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - Real.log (Real.log x)| ≤ K ∧
        (∏ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x ≤ (p : ℝ)), (1 - (1 : ℝ) / p)) ≤
          K * Real.log x / Real.log y ∧
        (∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p) ≤
          Real.log (Real.log y / Real.log x) + K
    let primesInDyadic (P : ℕ) : Finset ℕ :=
      (Nat.primesLE (2 * P)).filter (fun p => P ≤ p)
    let FourPrimeSelbergBound : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ (P : ℕ), 2 ≤ P → ∀ j : ℤ,
        ((Fintype.piFinset (fun _ : Fin 4 => primesInDyadic P)).filter (fun p : Fin 4 → ℕ =>
          (p 0 : ℤ) + p 1 - p 2 - p 3 = j)).card ≤
          K * (P : ℝ)^3 / (Real.log P)^4
    let minorArcGeometricBound (L α : ℝ) : ℝ :=
      if phase α 1 = 1 then L
      else min L (2 / ‖phase α 1 - 1‖)
    let minorArcBandKernel (S : Finset ℕ) (α V : ℝ) : ℝ :=
      ∑ p₁ ∈ S, ∑ p₂ ∈ S, ∑ p₃ ∈ S, ∑ p₄ ∈ S,
        minorArcGeometricBound V (α * ((p₁ : ℝ) + p₂ - p₃ - p₄))
    let BandFourthRoot : Prop := ∀ (S : Finset ℕ) (P : ℕ)
        (hS : ∀ p ∈ S, p ≤ 2 * P) (D : ℝ) (hD : 0 < D) (hL : 4 ≤ Real.log D)
        (hPlo : Real.log D ^ 100 / 2 ≤ (P : ℝ)) (hPhi : (P : ℝ) ≤ Real.sqrt D)
        (α V : ℝ) (hV : 0 ≤ V) (hVhi : V ≤ 2 * (D / (P : ℝ)))
        (a : ℤ) (q : ℕ) (hq : 2 ≤ q)
        (hqlo : Real.sqrt (Real.log D) < (q : ℝ)) (hqhi : (q : ℝ) ≤ D / Real.log D ^ 10)
        (hcop : IsCoprime (q : ℤ) a)
        (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
        (C : ℝ) (hC : 0 ≤ C)
        (hEnergy : (Finset.addEnergy S S : ℝ) ≤ C * (P : ℝ) ^ 3 / Real.log (P : ℝ) ^ 4),
        (minorArcBandKernel S α V / (D * (P : ℝ) ^ 3)) ^ (1 / 4 : ℝ) ≤
          ((4440 * C) ^ (1 / 4 : ℝ) / Real.log (P : ℝ)) *
            Real.log D ^ (-(1 / 8) : ℝ)
    BandFourthRoot → PrimeMertensBounds → FourPrimeSelbergBound → MinorArcRate A) := by
  classical
  intro rho A hA hrho
  refine fun hband hm hs => ?_
  change BandFourthRoot at hband
  change (∃ K : ℝ, 0 < K ∧ mertensInput K) at hm
  change (∃ C : ℝ, 0 < C ∧ selbergInput C) at hs
  obtain ⟨K, hK, hm⟩ := hm
  obtain ⟨C, hC, hs⟩ := hs
  refine ⟨totalCost K C, ?_, ?_⟩
  · unfold totalCost sieveCost bandCost
    positivity
  filter_upwards [eventually_scales A hA] with X hsc
  intro u Z D hwin α r happ hq
  have sc := hsc u Z D hwin
  obtain ⟨b, F, hb, hF, hred⟩ := reduction (α := α) sc (hrho u) (ramare_error sc hK hm)
  have hbnd := sum_dyadic sc hC (bandTerm (cutoff Z D) α b F)
    (single_band sc hC hs hband happ hq b F hb hF)
  exact hred.trans ((div_le_div_of_nonneg_right
    (add_le_add le_rfl hbnd) sc.hZ.le).trans (absorb sc hK hC))
