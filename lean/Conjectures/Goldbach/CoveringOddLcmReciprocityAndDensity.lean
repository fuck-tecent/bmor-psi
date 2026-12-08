import Mathlib

namespace CoveringPeriod

theorem period {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    let Q := Finset.univ.lcm m
    (∀ n : ℤ, ∃ i, (m i : ℤ) ∣ n - a i) ↔
      ∀ n ∈ Finset.range Q, ∃ i, (m i : ℤ) ∣ (n : ℤ) - a i := by
  intro Q
  constructor
  · intro h n _
    exact h n
  · intro h n
    have hpos : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (hm i).ne'))
    have hz : (0 : ℤ) < Q := by exact_mod_cast hpos
    have hr := Int.emod_nonneg n hz.ne'
    have hlt := Int.emod_lt_of_pos n hz
    obtain ⟨i, hi⟩ := h (n % (Q : ℤ)).toNat (Finset.mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg hr] at hi
    refine ⟨i, ?_⟩
    have hd : (m i : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ i))
    have heq := Int.emod_add_mul_ediv n (Q : ℤ)
    convert dvd_add hi (hd.mul_right (n / (Q : ℤ))) using 1
    omega

theorem blocks {S : Type*} [AddCommMonoid S] (M q : ℕ) (f : ℕ → S) :
    ∑ n ∈ Finset.range (M * q), f n =
      ∑ r ∈ Finset.range q, ∑ t ∈ Finset.range M, f (r + t * q) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Finset.sum_add_distrib]
    simp [Nat.add_comm]

theorem count_blocks (M q : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (M * q)).filter P).card =
      ∑ r ∈ Finset.range q, ((Finset.range M).filter fun t => P (r + t * q)).card := by
  simpa only [Finset.sum_boole, Nat.cast_id] using blocks M q (fun n => if P n then (1 : ℕ) else 0)

theorem count_class (Q m : ℕ) (a : ℤ) (hm : 0 < m) (hd : m ∣ Q) :
    ((Finset.range Q).filter (fun n : ℕ => (m : ℤ) ∣ (n : ℤ) - a)).card = Q / m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let r := (a : ZMod m).val
  have hc (n : ℕ) : (m : ℤ) ∣ (n : ℤ) - a ↔ n ≡ r [MOD m] := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      sub_eq_zero, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [Finset.filter_congr (fun n _ => hc n), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card _ hm, Nat.mod_eq_zero_of_dvd hd]
  simp

theorem density {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (hc : ∀ n : ℤ, ∃ i, (m i : ℤ) ∣ n - a i) :
    1 ≤ ∑ i, (1 : ℝ) / m i := by
  classical
  let Q := Finset.univ.lcm m
  have hQ : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (hm i).ne'))
  let A (i : Fin k) := (Finset.range Q).filter fun n : ℕ => (m i : ℤ) ∣ (n : ℤ) - a i
  have hsub : Finset.range Q ⊆ Finset.univ.biUnion A := by
    intro n hn
    obtain ⟨i, hi⟩ := hc n
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hn, hi⟩⟩
  have hsum := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Finset.card_range] at hsum
  have heq (i : Fin k) : (A i).card = Q / m i :=
    count_class Q (m i) (a i) (hm i) (Finset.dvd_lcm (Finset.mem_univ i))
  simp_rw [heq] at hsum
  have hreal : (Q : ℝ) ≤ ∑ i, ((Q / m i : ℕ) : ℝ) := by exact_mod_cast hsum
  have hdiv (i : Fin k) : ((Q / m i : ℕ) : ℝ) = (Q : ℝ) * (1 / m i) := by
    rw [Nat.cast_div (Finset.dvd_lcm (Finset.mem_univ i)) (by exact_mod_cast (hm i).ne')]
    ring
  simp_rw [hdiv] at hreal
  rw [← Finset.mul_sum] at hreal
  exact (le_mul_iff_one_le_right (by exact_mod_cast hQ : (0 : ℝ) < Q)).mp hreal

theorem fourier_class (z : ℂ) (Q m : ℕ) (a : ℤ) (hm : 0 < m) (hd : m ∣ Q) :
    ∃ r : ℕ, (∑ n ∈ Finset.range Q, if (m : ℤ) ∣ (n : ℤ) - a then z ^ n else 0) =
      z ^ r * ∑ t ∈ Finset.range (Q / m), (z ^ m) ^ t := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let r := (a : ZMod m).val
  have hr : r < m := ZMod.val_lt _
  have hc (n : ℕ) : (m : ℤ) ∣ (n : ℤ) - a ↔ n % m = r := by
    calc
      _ ↔ n ≡ r [MOD m] := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          sub_eq_zero, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      _ ↔ _ := by rw [Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hb := blocks (Q / m) m (fun n => if (m : ℤ) ∣ (n : ℤ) - a then z ^ n else 0)
  rw [Nat.div_mul_cancel hd] at hb
  refine ⟨r, hb.trans ?_⟩
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [ite_eq_left ((hc _).mpr (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]))]
    rw [pow_add, mul_comm t m, pow_mul]
  · intro b hb hbr
    apply Finset.sum_eq_zero
    intro t _
    apply ite_eq_right
    rw [hc]
    simpa only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using hbr

theorem exact_of_density_one {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (hc : ∀ n : ℤ, ∃ i, (m i : ℤ) ∣ n - a i) (hone : (∑ i, (1 : ℝ) / m i) = 1) :
    ∀ n ∈ Finset.range (Finset.univ.lcm m),
      (Finset.univ.filter (fun i => (m i : ℤ) ∣ (n : ℤ) - a i)).card = 1 := by
  classical
  let Q := Finset.univ.lcm m
  let c (n : ℕ) := (Finset.univ.filter (fun i => (m i : ℤ) ∣ (n : ℤ) - a i)).card
  have hpos (n : ℕ) : 1 ≤ c n := by
    obtain ⟨i, hi⟩ := hc n
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have htotal : (∑ n ∈ Finset.range Q, (c n : ℝ)) = Q := by
    calc
      _ = ∑ n ∈ Finset.range Q, ∑ i : Fin k, if (m i : ℤ) ∣ (n : ℤ) - a i then (1 : ℝ) else 0 := by
        simp [c]
      _ = ∑ i : Fin k, ∑ n ∈ Finset.range Q, if (m i : ℤ) ∣ (n : ℤ) - a i then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ i : Fin k, (Q : ℝ) * (1 / m i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hd : m i ∣ Q := Finset.dvd_lcm (Finset.mem_univ i)
        rw [Finset.sum_boole, count_class Q (m i) (a i) (hm i) hd,
          Nat.cast_div hd (by exact_mod_cast (hm i).ne')]
        ring
      _ = Q := by rw [← Finset.mul_sum, hone, mul_one]
  intro n hn
  change c n = 1
  by_contra h
  have hgt : 1 < c n := lt_of_le_of_ne (hpos n) (Ne.symm h)
  have hlt : (∑ _j ∈ Finset.range Q, (1 : ℝ)) < ∑ j ∈ Finset.range Q, (c j : ℝ) :=
    Finset.sum_lt_sum (fun j _ => by exact_mod_cast hpos j) ⟨n, hn, by exact_mod_cast hgt⟩
  simp [htotal] at hlt

theorem strict_density {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (hc : ∀ n : ℤ, ∃ i, (m i : ℤ) ∣ n - a i) (hinj : Function.Injective m) :
    1 < ∑ i, (1 : ℝ) / m i := by
  classical
  have hmpos (i) := Nat.zero_lt_of_lt (hm i)
  apply lt_of_le_of_ne (density a m hmpos hc)
  intro hone
  have hex := exact_of_density_one a m hmpos hc hone.symm
  obtain ⟨w, _⟩ := hc 0
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ m ⟨w, Finset.mem_univ _⟩
  let Q := Finset.univ.lcm m
  have hd (i : Fin k) : m i ∣ Q := Finset.dvd_lcm (Finset.mem_univ i)
  have hQ : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (hmpos i).ne'))
  let z := Complex.exp (2 * Real.pi * Complex.I / m j)
  have hz : IsPrimitiveRoot z (m j) := Complex.isPrimitiveRoot_exp _ (hmpos j).ne'
  have hzQ : z ^ Q = 1 := (hz.pow_eq_one_iff_dvd _).mpr (hd j)
  let F (i : Fin k) := ∑ n ∈ Finset.range Q, if (m i : ℤ) ∣ (n : ℤ) - a i then z ^ n else 0
  have total : ∑ i, F i = 0 := by
    calc
      _ = ∑ n ∈ Finset.range Q, ∑ i, if (m i : ℤ) ∣ (n : ℤ) - a i then z ^ n else 0 :=
        Finset.sum_comm
      _ = ∑ n ∈ Finset.range Q, z ^ n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Finset.sum_filter, Finset.sum_const, hex n hn, one_nsmul]
      _ = 0 := by
        have hmul := geom_sum_mul z Q
        rw [hzQ, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hz.ne_one (hm j)))
  have hoff (i : Fin k) (hij : i ≠ j) : F i = 0 := by
    have hlt : m i < m j := lt_of_le_of_ne (hj i (Finset.mem_univ _)) (fun h => hij (hinj h))
    have hne := hz.pow_ne_one_of_pos_of_lt (hmpos i).ne' hlt
    obtain ⟨r, hr⟩ := fourier_class z Q (m i) (a i) (hmpos i) (hd i)
    have hmul := geom_sum_mul (z ^ m i) (Q / m i)
    rw [← pow_mul, Nat.mul_div_cancel' (hd i), hzQ, sub_self] at hmul
    have hzero := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
    change (∑ n ∈ Finset.range Q, _) = 0
    rw [hr, hzero, mul_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij => hoff i hij)] at total
  obtain ⟨r, hr⟩ := fourier_class z Q (m j) (a j) (hmpos j) (hd j)
  change (∑ n ∈ Finset.range Q, _) = 0 at total
  rw [hr, hz.pow_eq_one] at total
  have hquot : 0 < Q / m j := Nat.div_pos (Nat.le_of_dvd hQ (hd j)) (hmpos j)
  simp [(hz.ne_zero (hmpos j).ne'), hquot.ne'] at total

end CoveringPeriod

/-! Fixed-threshold arithmetic for Theorem 7.1 of Balister et al.,
On the Erdős covering problem: the density of the uncovered set,
arXiv:1811.03547. This file isolates the consequences of their second moment
inequality for δ = 1/5. No estimates for logarithms of primes are required. -/
namespace CoveringDistortion

/-- Cleared-denominator recurrence. On entry x and exit y bound the
respective distortion parameters. -/
def Den (q x : ℝ) := 16*q^2 - 25*x
def Num (q x : ℝ) := x*(16*q^2 + 20*(3*q+2))

theorem tail_step {i q x : ℝ} (hi : 1 ≤ i) (hq : 19*i ≤ 4*q)
    (hx : x ≤ 3*(i-1)) :
    0 < Den q x ∧ Num q x ≤ 3*i * Den q x := by
  have hi0 : 0 ≤ i := by linarith
  have hq0 : 0 ≤ q := by linarith
  let t := 4*q - 19*i
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hqt : 4*q = t + 19*i := by dsimp [t]; ring
  have hcoef : 0 ≤ 16*q^2 + 20*(3*q+2) + 75*i := by positivity
  have hmul := mul_le_mul_of_nonneg_right hx hcoef
  constructor
  · unfold Den
    nlinarith [mul_nonneg ht (show 0 ≤ 4*q + 19*i by positivity),
      mul_nonneg (sub_nonneg.mpr hi) hi0]
  · unfold Num Den
    have hcert : 16*q^2 - (i-1)*(60*q+40+75*i) =
        t^2 + 23*i*t + i^2 + 15*t + 320*i + 40 := by dsimp [t]; ring
    nlinarith [sq_nonneg t, mul_nonneg hi0 ht, sq_nonneg i]

/-- Fixed-point bounds in hundredths. Each step rounds up and checks the
denominator before updating. -/
def advance (p u : ℕ) : Option ℕ :=
  let q := p-1
  let d := 1600*q^2 - 25*u
  if d = 0 then none else
    some ((100*u*(16*q^2+20*(3*q+2)) + d - 1) / d)

/-- Only used up to 6500. Testing these factors classifies a number exactly,
since a composite in this range has a prime factor at most 80. -/
def trialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

theorem small_primes : ∀ j : Fin 81, j.val.Prime → j.val ∈ trialDivisors := by decide +kernel
theorem trial_prime : ∀ j ∈ trialDivisors, Nat.Prime j := by decide +kernel

def trial (p : ℕ) : Bool :=
  decide (2 ≤ p) && trialDivisors.all (fun q => decide (p = q ∨ p % q ≠ 0))

theorem trial_spec {p : ℕ} (hsmall : p ≤ 6500) : trial p = true ↔ p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hp, hf⟩
    by_contra hn
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hlt : p.minFac < 81 := by nlinarith
    have hfprime := Nat.minFac_prime (by omega : p ≠ 1)
    have hmem := small_primes ⟨p.minFac, hlt⟩ hfprime
    rcases hf _ hmem with he | he
    · exact hn (he ▸ hfprime)
    · exact he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  · intro hp
    refine ⟨hp.two_le, fun q hq => ?_⟩
    by_cases h : p % q = 0
    · have hd := Nat.dvd_of_mod_eq_zero h
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq (trial_prime _ hq) hp).mp hd).symm
    · exact Or.inr h

def primeTest (p : ℕ) : Bool := if p ≤ 6500 then trial p else decide p.Prime

@[simp] theorem primeTest_eq (p : ℕ) : primeTest p = true ↔ p.Prime := by
  by_cases h : p ≤ 6500 <;> simp [primeTest, h, trial_spec]

/-- Scans the half-open interval from a to a + len. The state records
the number of primes seen and the rounded upper bound in hundredths. -/
def scan (a : ℕ) : ℕ → (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, s => some s
  | l+1, s => do
    let (k,u) ← scan a l s
    if primeTest (a+l) then
      let v ← advance (a+l) u
      return (k+1,v)
    else return (k,u)

theorem scan_join {a b c : ℕ} {s t v : ℕ × ℕ}
    (h : scan a b s = some t) (h' : scan (a+b) c t = some v) :
    scan a (b+c) s = some v := by
  have join : ∀ n, scan a (b+n) s = scan (a+b) n t := by
    intro n
    induction n with
    | zero => simpa [scan] using h
    | succ n ih => rw [show b+(n+1) = (b+n)+1 from rfl, scan, scan, ih, Nat.add_assoc]
  exact (join c).trans h'

theorem scan_count {a len : ℕ} {s v : ℕ × ℕ}
    (h : scan a len s = some v) : v.1 = s.1 + Nat.count (fun j => Nat.Prime (a+j)) len := by
  induction len generalizing v with
  | zero => simp [scan] at h; simp [← h]
  | succ n ih =>
    cases hprev : scan a n s with
    | none => simp [scan, hprev] at h
    | some t =>
      have ht := ih hprev
      by_cases hp : Nat.Prime (a+n)
      · cases hstep : advance (a+n) t.2 with
        | none => simp [scan, hprev, hp, hstep] at h
        | some u =>
          simp [scan, hprev, hp, hstep] at h
          rw [← h]
          simp [Nat.count_succ, hp, ht, Nat.add_assoc]
      · simp [scan, hprev, hp] at h
        rw [← h]
        simp [Nat.count_succ, hp, ht]

theorem advance_sound {p u v : ℕ} (h : advance p u = some v) :
    let q : ℝ := (p - 1 : ℕ)
    let x : ℝ := (u : ℝ)/100
    0 < Den q x ∧ Num q x ≤ ((v : ℝ)/100)*Den q x := by
  intro q x
  let d := 1600*(p-1)^2 - 25*u
  change (if d = 0 then none else some ((100*u*(16*(p-1)^2+20*(3*(p-1)+2)) + d - 1)/d)) = some v at h
  split at h
  · contradiction
  rename_i hn
  have hd : 0 < d := Nat.pos_of_ne_zero hn
  have hsub : 25*u ≤ 1600*(p-1)^2 := by dsimp [d] at hd; omega
  have hdc : (d : ℝ) = 1600*q^2-25*(u : ℝ) := by
    dsimp [d,q]; rw [Nat.cast_sub hsub]; push_cast; ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let w := 100*u*(16*(p-1)^2+20*(3*(p-1)+2))
  have hv : w ⌈/⌉ d = v := Option.some.inj h
  have hwd := (ceilDiv_le_iff_le_mul hd).mp hv.le
  have hwdR : (w : ℝ) ≤ (d : ℝ)*v := by exact_mod_cast hwd
  have hw : (w : ℝ) = 100*u*(16*q^2+20*(3*q+2)) := by dsimp [w,q]; push_cast; ring
  rw [hw, hdc] at hwdR
  dsimp [Den, Num, x]
  constructor
  · linarith [hdc]
  · nlinarith only [hwdR]

theorem surviving_step {A μ loss q x y : ℝ} (hq : 0 < q) (hμ : 0 < μ) (hy : 0 ≤ y)
    (hA : A ≤ x*μ) (hloss : 16*q^2*loss ≤ 25*A)
    (hbound : 0 < Den q x ∧ Num q x ≤ y*Den q x) :
    0 < μ-loss ∧ A*(1+5*(3*q+2)/(4*q^2)) ≤ y*(μ-loss) := by
  have hslack : μ*Den q x ≤ (μ-loss)*(16*q^2) := by
    unfold Den
    nlinarith only [hloss, hA]
  have hspos : 0 < μ-loss := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos hμ hbound.1) hslack) (by positivity : 0 ≤ 16*q^2)
  refine ⟨hspos, ?_⟩
  have hscale : (0:ℝ) < 16*q^2 := by positivity
  apply (mul_le_mul_iff_left₀ hscale).mp
  calc
    (A*(1+5*(3*q+2)/(4*q^2)))*(16*q^2) = A*(16*q^2+20*(3*q+2)) := by field_simp; ring
    _ ≤ (x*μ)*(16*q^2+20*(3*q+2)) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = μ*Num q x := by unfold Num; ring
    _ ≤ μ*(y*Den q x) := mul_le_mul_of_nonneg_left hbound.2 hμ.le
    _ = y*(μ*Den q x) := by ring
    _ ≤ y*((μ-loss)*(16*q^2)) := mul_le_mul_of_nonneg_left hslack hy
    _ = (y*(μ-loss))*(16*q^2) := by ring

private theorem chunk4 : scan 4 128 (2, 100) = some (32, 13387) := by decide +kernel
private theorem chunk132 : scan 132 128 (32, 13387) = some (55, 25645) := by decide +kernel
private theorem chunk260 : scan 260 128 (55, 25645) = some (76, 36335) := by decide +kernel
private theorem chunk388 : scan 388 128 (76, 36335) = some (97, 46376) := by decide +kernel
private theorem chunk516 : scan 516 128 (97, 46376) = some (117, 55253) := by decide +kernel
private theorem chunk644 : scan 644 128 (117, 55253) = some (136, 63324) := by decide +kernel
private theorem chunk772 : scan 772 128 (136, 63324) = some (154, 70527) := by decide +kernel
private theorem chunk900 : scan 900 128 (154, 70527) = some (172, 77356) := by decide +kernel
private theorem chunk1028 : scan 1028 128 (172, 77356) = some (191, 84311) := by decide +kernel
private theorem chunk1156 : scan 1156 128 (191, 84311) = some (208, 90222) := by decide +kernel
private theorem chunk1284 : scan 1284 128 (208, 90222) = some (223, 95266) := by decide +kernel
private theorem chunk1412 : scan 1412 128 (223, 95266) = some (242, 101367) := by decide +kernel
private theorem chunk1540 : scan 1540 128 (242, 101367) = some (262, 107605) := by decide +kernel
private theorem chunk1668 : scan 1668 128 (262, 107605) = some (278, 112420) := by decide +kernel
private theorem chunk1796 : scan 1796 128 (278, 112420) = some (293, 116774) := by decide +kernel
private theorem chunk1924 : scan 1924 128 (293, 116774) = some (309, 121269) := by decide +kernel
private theorem chunk2052 : scan 2052 128 (309, 121269) = some (327, 126200) := by decide +kernel
private theorem chunk2180 : scan 2180 128 (327, 126200) = some (342, 130170) := by decide +kernel
private theorem chunk2308 : scan 2308 128 (342, 130170) = some (360, 134837) := by decide +kernel
private theorem chunk2436 : scan 2436 128 (360, 134837) = some (375, 138623) := by decide +kernel
private theorem chunk2564 : scan 2564 128 (375, 138623) = some (391, 142532) := by decide +kernel
private theorem chunk2692 : scan 2692 128 (391, 142532) = some (410, 147113) := by decide +kernel
private theorem chunk2820 : scan 2820 128 (410, 147113) = some (424, 150414) := by decide +kernel
private theorem chunk2948 : scan 2948 128 (424, 150414) = some (439, 153867) := by decide +kernel
private theorem chunk3076 : scan 3076 128 (439, 153867) = some (453, 157005) := by decide +kernel
private theorem chunk3204 : scan 3204 128 (453, 157005) = some (470, 160732) := by decide +kernel
private theorem chunk3332 : scan 3332 128 (470, 160732) = some (483, 163535) := by decide +kernel
private theorem chunk3460 : scan 3460 128 (483, 163535) = some (502, 167550) := by decide +kernel
private theorem chunk3588 : scan 3588 128 (502, 167550) = some (518, 170872) := by decide +kernel
private theorem chunk3716 : scan 3716 128 (518, 170872) = some (532, 173730) := by decide +kernel
private theorem chunk3844 : scan 3844 128 (532, 173730) = some (549, 177140) := by decide +kernel
private theorem chunk3972 : scan 3972 128 (549, 177140) = some (565, 180294) := by decide +kernel
private theorem chunk4100 : scan 4100 128 (565, 180294) = some (578, 182811) := by decide +kernel
private theorem chunk4228 : scan 4228 128 (578, 182811) = some (594, 185867) := by decide +kernel
private theorem chunk4356 : scan 4356 128 (594, 185867) = some (609, 188678) := by decide +kernel
private theorem chunk4484 : scan 4484 128 (609, 188678) = some (623, 191257) := by decide +kernel
private theorem chunk4612 : scan 4612 128 (623, 191257) = some (639, 194163) := by decide +kernel
private theorem chunk4740 : scan 4740 128 (639, 194163) = some (651, 196310) := by decide +kernel
private theorem chunk4868 : scan 4868 128 (651, 196310) = some (668, 199300) := by decide +kernel
private theorem chunk4996 : scan 4996 128 (668, 199300) = some (685, 202256) := by decide +kernel
private theorem chunk5124 : scan 5124 128 (685, 202256) = some (697, 204309) := by decide +kernel
private theorem chunk5252 : scan 5252 128 (697, 204309) = some (708, 206167) := by decide +kernel
private theorem chunk5380 : scan 5380 128 (708, 206167) = some (728, 209500) := by decide +kernel
private theorem chunk5508 : scan 5508 128 (728, 209500) = some (739, 211313) := by decide +kernel
private theorem chunk5636 : scan 5636 128 (739, 211313) = some (757, 214241) := by decide +kernel
private theorem chunk5764 : scan 5764 128 (757, 214241) = some (775, 217129) := by decide +kernel
private theorem chunk5892 : scan 5892 128 (775, 217129) = some (785, 218717) := by decide +kernel
private theorem chunk6020 : scan 6020 128 (785, 218717) = some (801, 221221) := by decide +kernel
private theorem chunk6148 : scan 6148 128 (801, 221221) = some (816, 223542) := by decide +kernel
private theorem chunk6276 : scan 6276 128 (816, 223542) = some (834, 226300) := by decide +kernel
private theorem chunk6404 : scan 6404 97 (834, 226300) = some (842, 227512) := by decide +kernel

theorem finite_start : scan 4 6497 (2,100) = some (842,227512) := by
  apply scan_join (a := 4) (b := 128) (c := 6369) chunk4
  apply scan_join (a := 132) (b := 128) (c := 6241) chunk132
  apply scan_join (a := 260) (b := 128) (c := 6113) chunk260
  apply scan_join (a := 388) (b := 128) (c := 5985) chunk388
  apply scan_join (a := 516) (b := 128) (c := 5857) chunk516
  apply scan_join (a := 644) (b := 128) (c := 5729) chunk644
  apply scan_join (a := 772) (b := 128) (c := 5601) chunk772
  apply scan_join (a := 900) (b := 128) (c := 5473) chunk900
  apply scan_join (a := 1028) (b := 128) (c := 5345) chunk1028
  apply scan_join (a := 1156) (b := 128) (c := 5217) chunk1156
  apply scan_join (a := 1284) (b := 128) (c := 5089) chunk1284
  apply scan_join (a := 1412) (b := 128) (c := 4961) chunk1412
  apply scan_join (a := 1540) (b := 128) (c := 4833) chunk1540
  apply scan_join (a := 1668) (b := 128) (c := 4705) chunk1668
  apply scan_join (a := 1796) (b := 128) (c := 4577) chunk1796
  apply scan_join (a := 1924) (b := 128) (c := 4449) chunk1924
  apply scan_join (a := 2052) (b := 128) (c := 4321) chunk2052
  apply scan_join (a := 2180) (b := 128) (c := 4193) chunk2180
  apply scan_join (a := 2308) (b := 128) (c := 4065) chunk2308
  apply scan_join (a := 2436) (b := 128) (c := 3937) chunk2436
  apply scan_join (a := 2564) (b := 128) (c := 3809) chunk2564
  apply scan_join (a := 2692) (b := 128) (c := 3681) chunk2692
  apply scan_join (a := 2820) (b := 128) (c := 3553) chunk2820
  apply scan_join (a := 2948) (b := 128) (c := 3425) chunk2948
  apply scan_join (a := 3076) (b := 128) (c := 3297) chunk3076
  apply scan_join (a := 3204) (b := 128) (c := 3169) chunk3204
  apply scan_join (a := 3332) (b := 128) (c := 3041) chunk3332
  apply scan_join (a := 3460) (b := 128) (c := 2913) chunk3460
  apply scan_join (a := 3588) (b := 128) (c := 2785) chunk3588
  apply scan_join (a := 3716) (b := 128) (c := 2657) chunk3716
  apply scan_join (a := 3844) (b := 128) (c := 2529) chunk3844
  apply scan_join (a := 3972) (b := 128) (c := 2401) chunk3972
  apply scan_join (a := 4100) (b := 128) (c := 2273) chunk4100
  apply scan_join (a := 4228) (b := 128) (c := 2145) chunk4228
  apply scan_join (a := 4356) (b := 128) (c := 2017) chunk4356
  apply scan_join (a := 4484) (b := 128) (c := 1889) chunk4484
  apply scan_join (a := 4612) (b := 128) (c := 1761) chunk4612
  apply scan_join (a := 4740) (b := 128) (c := 1633) chunk4740
  apply scan_join (a := 4868) (b := 128) (c := 1505) chunk4868
  apply scan_join (a := 4996) (b := 128) (c := 1377) chunk4996
  apply scan_join (a := 5124) (b := 128) (c := 1249) chunk5124
  apply scan_join (a := 5252) (b := 128) (c := 1121) chunk5252
  apply scan_join (a := 5380) (b := 128) (c := 993) chunk5380
  apply scan_join (a := 5508) (b := 128) (c := 865) chunk5508
  apply scan_join (a := 5636) (b := 128) (c := 737) chunk5636
  apply scan_join (a := 5764) (b := 128) (c := 609) chunk5764
  apply scan_join (a := 5892) (b := 128) (c := 481) chunk5892
  apply scan_join (a := 6020) (b := 128) (c := 353) chunk6020
  apply scan_join (a := 6148) (b := 128) (c := 225) chunk6148
  apply scan_join (a := 6276) (b := 128) (c := 97) chunk6276
  exact chunk6404

theorem count_after_scan {a l : ℕ} {s t : ℕ × ℕ}
    (hb : Nat.count Nat.Prime a = s.1) (hr : scan a l s = some t) :
    Nat.count Nat.Prime (a+l) = t.1 := by
  rw [Nat.count_add, hb]
  exact (scan_count hr).symm

theorem count6500 : Nat.primeCounting 6500 = 842 :=
  count_after_scan (a := 4) (l := 6497) (s := (2,100)) (t := (842,227512))
    (by decide) finite_start

private theorem wheel_arithmetic (n y : ℕ) (h : y ≤ 842 + 480*(n/2310+1)) :
    19*y ≤ 4*(6500+n-1) := by omega

/-- At and beyond 6500, the wheel of modulus 2310 gives the needed linear
bound. π includes its right endpoint. -/
theorem prime_count_bound {p : ℕ} (hp : 6500 ≤ p) :
    19 * p.primeCounting ≤ 4 * (p - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hb := Nat.primeCounting_add_le (a := 2310) (k := 6500) (by decide) (by decide) n
  have ht : Nat.totient 2310 = 480 := by
    change Nat.totient (210*11) = 480
    rw [Nat.totient_mul (by decide : Nat.Coprime 210 11), Nat.totient_prime (by decide : Nat.Prime 11)]
    change Nat.totient (30*7) * (11-1) = 480
    rw [Nat.totient_mul (by decide : Nat.Coprime 30 7), Nat.totient_prime (by decide : Nat.Prime 7)]
    decide
  have hbound := hb.trans_eq (congrArg₂ (· + ·) count6500 (congrArg (fun t : ℕ => t*(n/2310+1)) ht))
  exact wheel_arithmetic _ _ hbound

/-- A stage property indexed by an upper bound can be propagated over every
successful chunk. This is useful with positivity of the remaining mass and
an upper bound on the distortion parameter divided by that mass. -/
theorem scan_propagates {P : ℕ → ℝ → Prop}
    (skip : ∀ p x, 4 ≤ p → ¬p.Prime → P p x → P (p+1) x)
    (step : ∀ (p : ℕ) (x y : ℝ), 4 ≤ p → p.Prime → P p x → 0 ≤ y →
      0 < Den (p-1 : ℕ) x → Num (p-1 : ℕ) x ≤ y*Den (p-1 : ℕ) x → P (p+1) y)
    {a len : ℕ} (ha : 4 ≤ a) {s t : ℕ × ℕ}
    (hs : P a ((s.2 : ℝ)/100)) (hout : scan a len s = some t) :
    P (a+len) ((t.2 : ℝ)/100) := by
  induction len generalizing t with
  | zero => simpa [scan] using (show P a ((t.2 : ℝ)/100) from (Option.some.inj hout) ▸ hs)
  | succ l ih =>
    cases hprev : scan a l s with
    | none => simp [scan, hprev] at hout
    | some v =>
      have hv := ih hprev
      by_cases hp : (a+l).Prime
      · cases hnext : advance (a+l) v.2 with
        | none => simp [scan, hprev, hp, hnext] at hout
        | some z =>
          simp [scan, hprev, hp, hnext] at hout
          rw [← hout]
          have hz := advance_sound hnext
          exact step _ _ _ (ha.trans (Nat.le_add_right a l)) hp hv (by positivity) hz.1 hz.2
      · simp [scan, hprev, hp] at hout
        rw [← hout]
        exact skip _ _ (ha.trans (Nat.le_add_right a l)) hp hv

theorem all_large_stages {P : ℕ → ℝ → Prop}
    (start : P 4 1)
    (mono : ∀ n x y, P n x → x ≤ y → P n y)
    (skip : ∀ p x, 4 ≤ p → ¬p.Prime → P p x → P (p+1) x)
    (step : ∀ (p : ℕ) (x y : ℝ), 4 ≤ p → p.Prime → P p x → 0 ≤ y →
      0 < Den (p-1 : ℕ) x → Num (p-1 : ℕ) x ≤ y*Den (p-1 : ℕ) x → P (p+1) y) :
    ∀ n, 6501 ≤ n → P n (3 * (n.primeCounting' : ℝ)) := by
  have h0 : P 4 (((100 : ℕ) : ℝ)/100) := by norm_num; exact start
  have h1 := scan_propagates (s := (2,100)) (t := (842,227512)) (len := 6497) skip step (by decide : 4 ≤ 4) h0 finite_start
  have hcount : Nat.primeCounting' 6501 = 842 := count6500
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    apply mono _ _ _ h1
    rw [hcount]
    norm_num
  | succ n hn ih =>
    by_cases hp : n.Prime
    · have hc' : (n+1).primeCounting' = n.primeCounting' + 1 :=
        Nat.count_succ_eq_succ_count hp
      have hcnt := prime_count_bound (show 6500 ≤ n by omega)
      change 19 * (n+1).primeCounting' ≤ 4*(n-1) at hcnt
      have ht := tail_step (i := ((n+1).primeCounting' : ℝ)) (q := ((n-1 : ℕ) : ℝ))
        (x := 3*(n.primeCounting' : ℝ)) (by rw [hc']; exact_mod_cast (Nat.le_add_left 1 n.primeCounting'))
        (by exact_mod_cast hcnt) (by rw [hc']; push_cast; linarith)
      exact step _ _ _ (by omega) hp ih (by positivity) ht.1 ht.2
    · have hc' : (n+1).primeCounting' = n.primeCounting' := Nat.count_succ_eq_count hp
      rw [hc']
      exact skip _ _ (by omega) hp ih

/-- Given the BBMST per-prime loss and Euler-product estimates, positive
uncovered mass survives to every sufficiently large stage. Indices give the
first integer not yet sieved. -/
theorem positive_mass_of_second_moment
    (A μ : ℕ → ℝ)
    (base : 0 < μ 4 ∧ A 4 ≤ μ 4)
    (skip : ∀ n, 4 ≤ n → ¬n.Prime → A (n+1) = A n ∧ μ (n+1) = μ n)
    (stage : ∀ n, 4 ≤ n → n.Prime →
      let q : ℝ := (n-1 : ℕ)
      16*q^2*(μ n-μ (n+1)) ≤ 25*A n ∧
        A (n+1) ≤ A n*(1+5*(3*q+2)/(4*q^2))) :
    ∀ n, 6501 ≤ n → 0 < μ n := by
  let P (n : ℕ) (x : ℝ) := 0 < μ n ∧ A n ≤ x*μ n
  have hstart : P 4 1 := by simpa [P] using base
  intro z hz
  refine (all_large_stages (P := P) hstart ?_ ?_ ?_ z hz).1
  · intro n x y hx hxy
    exact ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hxy hx.1.le)⟩
  · intro n x hn hp hx
    obtain ⟨ha, hm⟩ := skip n hn hp
    simpa [P, ha, hm] using hx
  · intro n x y hn hp hx hy hden hnum
    obtain ⟨hloss, hA⟩ := stage n hn hp
    have hq : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
    have hs := surviving_step hq hx.1 hy hx.2 hloss ⟨hden,hnum⟩
    rw [sub_sub_cancel] at hs
    exact ⟨hs.1,hA.trans hs.2⟩

/-- The exact number of pairs of exponents whose maximum is k is 2k+1. -/
theorem sum_max_exponents (g : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), g (max a b) =
    ∑ k ∈ Finset.range (n+1), (2*(k : ℝ)+1)*g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun k => (2*(k : ℝ)+1)*g k)]
    have hrow (a) (ha : a ∈ Finset.range (n+1)) :
        (∑ b ∈ Finset.range (n+1+1), g (max a b)) =
          (∑ b ∈ Finset.range (n+1), g (max a b)) + g (n+1) := by
      rw [Finset.sum_range_succ, max_eq_right (Finset.mem_range.mp ha).le]
    have hcol (b) (hb : b ∈ Finset.range (n+1+1)) : g (max (n+1) b) = g (n+1) := by
      rw [max_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hb))]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ih, Finset.sum_congr rfl hcol]
    simp [nsmul_eq_mul]
    ring

/-- Uniform in the prime-power exponent. This is the local factor of the
pair-of-divisors second moment with one distortion factor 5/4. -/
theorem euler_factor (p : ℝ) (hp : 1 < p) (n : ℕ) :
    ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1),
      (if max a b = 0 then (1 : ℝ) else (5/4) / p^(max a b)) ≤
      1 + 5*(3*p-1)/(4*(p-1)^2) := by
  let g (k : ℕ) : ℝ := if k = 0 then 1 else (5/4) / p^k
  let rem (k : ℕ) : ℝ :=
    (5/4) * ((3*p-1)/(p-1)^2 + 2*(k:ℝ)/(p-1)) / p^k
  change (∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), g (max a b)) ≤ _
  rw [sum_max_exponents]
  have hq : 0 < p-1 := sub_pos.mpr hp
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have heq (k : ℕ) : (∑ j ∈ Finset.range (k+1), (2*(j:ℝ)+1)*g j) + rem k =
      1 + 5*(3*p-1)/(4*(p-1)^2) := by
    induction k with
    | zero => simp [g, rem]; field_simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, add_assoc]
      congr 1
      simp only [g, Nat.succ_ne_zero, ite_false, rem, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hq.ne', hp0.ne']
      ring
  have hn : 0 ≤ rem n := by
    dsimp [rem]
    have : 0 < 3*p-1 := by linarith
    positivity
  linarith [heq n]

theorem clipped_loss (α : ℝ) :
    (if α ≤ 1/5 then (0 : ℝ) else (α-1/5)/(1-1/5)) ≤ (25/16)*α^2 := by
  split_ifs
  · positivity
  · norm_num
    nlinarith [sq_nonneg (5*α-2)]


/- The coprime factorization arguments below are adapted from the verified
CoveringHoughDistortionAndLocalLemma, commit e2e56d799, with the fixed
distortion constant changed to 5/4. -/
noncomputable def divisorMoment (N : ℕ) : ℝ := ∑ d ∈ N.divisors, ∑ e ∈ N.divisors,
  (5/4 : ℝ) ^ (Nat.lcm d e).primeFactors.card / (Nat.lcm d e : ℝ)
theorem phi_f_mul (x y : ℕ) (hxy : Nat.Coprime x y) :
    (5/4 : ℝ) ^ (x * y).primeFactors.card / ((x * y : ℕ) : ℝ) =
      ((5/4 : ℝ) ^ x.primeFactors.card / (x : ℝ)) * ((5/4 : ℝ) ^ y.primeFactors.card / (y : ℝ)) := by
  rw [Nat.Coprime.primeFactors_mul hxy,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hxy), pow_add, Nat.cast_mul,
    mul_div_mul_comm]

theorem phi_lcm_mul {a b d1 e1 d2 e2 : ℕ} (hab : Nat.Coprime a b) (hd1 : d1 ∣ a) (he1 : e1 ∣ a)
    (hd2 : d2 ∣ b) (he2 : e2 ∣ b) :
    Nat.lcm (d1 * d2) (e1 * e2) = Nat.lcm d1 e1 * Nat.lcm d2 e2 := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · exact Nat.mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
    · exact Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  · have hc : Nat.Coprime (Nat.lcm d1 e1) (Nat.lcm d2 e2) :=
      Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd hd1 he1)
        (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd hd2 he2) hab)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hc
    · exact Nat.lcm_dvd (dvd_trans (Nat.dvd_mul_right d1 d2) (Nat.dvd_lcm_left _ _))
        (dvd_trans (Nat.dvd_mul_right e1 e2) (Nat.dvd_lcm_right _ _))
    · exact Nat.lcm_dvd (dvd_trans (Nat.dvd_mul_left d2 d1) (Nat.dvd_lcm_left _ _))
        (dvd_trans (Nat.dvd_mul_left e2 e1) (Nat.dvd_lcm_right _ _))

theorem phi_sum_divisors_mul {a b : ℕ} (hab : Nat.Coprime a b) (F : ℕ → ℝ) :
    ∑ d ∈ (a * b).divisors, F d = ∑ d1 ∈ a.divisors, ∑ d2 ∈ b.divisors, F (d1 * d2) := by
  rw [Nat.Coprime.divisors_mul hab, Finset.sum_map]
  exact (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => F (p.1 * p.2))).trans
    (Finset.sum_product _ _ _)

theorem divisorMoment_mul {a b : ℕ} (hab : Nat.Coprime a b) : divisorMoment (a * b) = divisorMoment a * divisorMoment b := by
  unfold divisorMoment
  simp only [phi_sum_divisors_mul hab]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun d1 hd1 => Finset.sum_congr rfl (fun d2 hd2 => ?_))
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun e1 he1 => Finset.sum_congr rfl (fun e2 he2 => ?_))
  have hd1' : d1 ∣ a := Nat.dvd_of_mem_divisors hd1
  have hd2' : d2 ∣ b := Nat.dvd_of_mem_divisors hd2
  have he1' : e1 ∣ a := Nat.dvd_of_mem_divisors he1
  have he2' : e2 ∣ b := Nat.dvd_of_mem_divisors he2
  have hc : Nat.Coprime (Nat.lcm d1 e1) (Nat.lcm d2 e2) :=
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd hd1' he1')
      (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd hd2' he2') hab)
  rw [phi_lcm_mul hab hd1' he1' hd2' he2', phi_f_mul _ _ hc]

theorem divisorMoment_nonneg (N : ℕ) : 0 ≤ divisorMoment N := by
  unfold divisorMoment
  apply Finset.sum_nonneg
  intro d _
  apply Finset.sum_nonneg
  intro d' _
  positivity

theorem phi_lcm_pow (q a b : ℕ) : Nat.lcm (q ^ a) (q ^ b) = q ^ max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact Nat.lcm_eq_right (Nat.pow_dvd_pow q h)
  · rw [max_eq_left h, Nat.lcm_comm]
    exact Nat.lcm_eq_right (Nat.pow_dvd_pow q h)


theorem divisorMoment_primePower (p γ : ℕ) (hp : p.Prime) :
    divisorMoment (p^γ) ≤ 1+5*(3*(p:ℝ)-1)/(4*((p:ℝ)-1)^2) := by
  have hform (c : ℕ) : (5/4 : ℝ) ^ (p^c).primeFactors.card / ((p^c : ℕ) : ℝ) =
      if c = 0 then 1 else (5/4 : ℝ)/(p:ℝ)^c := by
    split_ifs with hc
    · simp [hc]
    · rw [Nat.primeFactors_prime_pow hc hp, Finset.card_singleton, pow_one, Nat.cast_pow]
  unfold divisorMoment
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  convert euler_factor (p : ℝ) (by exact_mod_cast hp.one_lt) γ using 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Function.Embedding.coeFn_mk, phi_lcm_pow, hform]

theorem divisorMoment_le (N : ℕ) (hN : 0 < N) :
    divisorMoment N ≤ ∏ p ∈ N.primeFactors, (1+5*(3*(p:ℝ)-1)/(4*((p:ℝ)-1)^2)) := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton]
    exact divisorMoment_primePower p k hp
  | zero => omega
  | one => simp [divisorMoment]
  | coprime a b ha hb hab iha ihb =>
    rw [divisorMoment_mul hab, Nat.Coprime.primeFactors_mul hab,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
    apply mul_le_mul (iha (by omega)) (ihb (by omega)) (divisorMoment_nonneg b)
    apply Finset.prod_nonneg
    intro p h
    have hp : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
    have hnum : 0 < 3*(p:ℝ)-1 := by linarith
    positivity

end CoveringDistortion

/-! Adapted from CHD's staged prime-power distortion and counting proof in
CoveringHoughDistortionAndLocalLemma, verified commit e2e56d799. The kernel
and second moment constants here are those of BBMST at threshold 1/5. -/
open Finset
noncomputable section
open Classical
namespace CoveringRestricted
/-- the lcm of the moduli -/
def Qm {k : ℕ} (m : Fin k → ℕ) : ℕ := Finset.univ.lcm m

/-- radix of stage n: n ^ v_n(Q) for prime n, else 1 -/
def rad {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : ℕ :=
  if n.Prime then n ^ (Qm m).factorization n else 1

/-- running modulus Qs n = prod over j ≤ n of rad j -/
def Qs {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : ℕ := ∏ j ∈ Finset.range (n + 1), rad m j

/-- stage of a modulus: its largest prime factor -/
def stage {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ := (m i).primeFactors.sup id

/-- exponent of the stage prime in m i -/
def ee {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ := (m i).factorization (stage m i)

/-- the part of m i below its stage -/
def dt {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ := m i / stage m i ^ ee m i

/-- bad set of stage n -/
def Bad {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n y : ℕ) : Prop :=
  ∃ i : Fin k, stage m i = n ∧ (m i : ℤ) ∣ ((y : ℤ) - a i)

/-- fraction of bad points in the fiber above x -/
def alpha (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) : ℝ :=
  (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) / (r : ℝ)

/-- The clipped probability on a single fiber at threshold 1/5. -/
def kern (Q' r : ℕ) (B : ℕ → Prop) (x t : ℕ) : ℝ :=
  if (alpha Q' r B x) ≤ 1/5 then
    if B (x+Q'*t) then 0 else (1/(1-(alpha Q' r B x)))/(r:ℝ)
  else
    if B (x+Q'*t) then ((5*(alpha Q' r B x)-1)/(4*(alpha Q' r B x)))/(r:ℝ) else (5/4)/(r:ℝ)

/-- one stage: y = x + Q' t with x < Q', t < r -/
def step (Q' r : ℕ) (B : ℕ → Prop) (P' : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y < Q' * r then P' (y % Q') * kern Q' r B (y % Q') (y / Q') else 0

/-- the stage measures -/
def Pm {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) : ℕ → ℕ → ℝ
  | 0 => fun y => if y = 0 then 1 else 0
  | n + 1 => step (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n)

/-- bad mass of stage n -/
def badMass {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (Qs m n), Pm a m n y * (if Bad a m n y then 1 else 0)

abbrev Phi := CoveringDistortion.divisorMoment

theorem step_alpha_nonneg (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) : 0 ≤ alpha Q' r B x := by
  unfold alpha
  positivity

theorem step_alpha_eq (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) :
    alpha Q' r B x * (r : ℝ) = (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) ∨
      r = 0 := by
  rcases Nat.eq_zero_or_pos r with h | h
  · exact Or.inr h
  · left
    unfold alpha
    have hr : (r : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

theorem step_card_good (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) :
    ((((Finset.range r).filter (fun t => ¬ B (x + Q' * t))).card : ℕ) : ℝ) =
      (r : ℝ) - (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range r)
    (fun t => B (x + Q' * t))
  rw [Finset.card_range] at h
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_add] at h'
  linarith

theorem step_sum_good (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) (K : ℝ) :
    ∑ t ∈ Finset.range r, (if B (x + Q' * t) then (0 : ℝ) else K) =
      ((r : ℝ) - (((Finset.range r).filter (fun t => B (x + Q' * t))).card : ℝ)) * K := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    step_card_good]

theorem kern_nonneg (Q' r : ℕ) (B : ℕ → Prop) (x t : ℕ) : 0 ≤ kern Q' r B x t := by
  unfold kern
  split_ifs with h b b
  · rfl
  · have : 0 < 1 - alpha Q' r B x := by linarith
    positivity
  · have : 0 < 5*alpha Q' r B x - 1 := by linarith
    have : 0 < alpha Q' r B x := by linarith
    positivity
  · positivity

theorem kern_le (Q' r : ℕ) (B : ℕ → Prop) (x t : ℕ) :
    kern Q' r B x t ≤ (5/4) / (r : ℝ) := by
  by_cases hr0 : r = 0
  · simp [hr0, kern]
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
  unfold kern
  split_ifs with h b b
  · positivity
  ·
      have hpos : 0 < 1 - alpha Q' r B x := by linarith
      have hle : (1:ℝ) / (1-alpha Q' r B x) ≤ 5/4 := by
        apply (div_le_iff₀ hpos).2
        linarith
      exact div_le_div_of_nonneg_right hle hr.le
  · apply div_le_div_of_nonneg_right _ hr.le
    have hpos : 0 < 4*alpha Q' r B x := by linarith
    apply (div_le_iff₀ hpos).2
    linarith
  · rfl

theorem kern_sum (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) (hr : 0 < r) :
    ∑ t ∈ Finset.range r, kern Q' r B x t = 1 := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha := (step_alpha_eq Q' r B x).resolve_right hr.ne'
  unfold kern
  by_cases h : alpha Q' r B x ≤ 1/5
  · simp only [h, ite_true]
    rw [step_sum_good, ← ha]
    have hpos : 1-alpha Q' r B x ≠ 0 := by linarith
    field_simp
  · simp only [h, ite_false]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      step_card_good, ← ha]
    have hpos : alpha Q' r B x ≠ 0 := by linarith
    field_simp
    ring

theorem kern_bad_le (Q' r : ℕ) (B : ℕ → Prop) (x : ℕ) (hr : 0 < r) :
    ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) ≤
      (25/16) * alpha Q' r B x ^ 2 := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have ha := (step_alpha_eq Q' r B x).resolve_right hr.ne'
  by_cases h : alpha Q' r B x ≤ 1/5
  · have hz : ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      simp only [kern,h,ite_true]
      split_ifs <;> simp
    rw [hz]
    positivity
  · have hs : ∑ t ∈ Finset.range r, kern Q' r B x t * (if B (x + Q' * t) then 1 else 0) =
          (alpha Q' r B x-1/5)/(1-1/5) := by
      have hpos : alpha Q' r B x ≠ 0 := by linarith
      simp only [kern,h,ite_false, mul_ite, mul_one, mul_zero,
        Finset.sum_ite, Finset.sum_const, add_zero, nsmul_eq_mul]
      simp only [Finset.filter_filter, and_self, and_not_self, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
      rw [← ha]
      field_simp
      ring
    rw [hs]
    simpa only [h, ite_false] using CoveringDistortion.clipped_loss (alpha Q' r B x)
theorem step_decomp (Q' r : ℕ) (B : ℕ → Prop) (P' : ℕ → ℝ) (hQ : 0 < Q') (F : ℕ → ℝ) :
    ∑ y ∈ Finset.range (Q' * r), step Q' r B P' y * F y =
      ∑ x ∈ Finset.range Q', P' x * ∑ t ∈ Finset.range r, kern Q' r B x t * F (x + Q' * t) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product (s := Finset.range Q') (t := Finset.range r)
    (f := fun p : ℕ × ℕ => P' p.1 * (kern Q' r B p.1 p.2 * F (p.1 + Q' * p.2)))]
  apply Finset.sum_nbij' (fun y => (y % Q', y / Q')) (fun p => p.1 + Q' * p.2)
  · intro y hy
    simp only [Finset.mem_range, Finset.mem_product] at hy ⊢
    refine ⟨Nat.mod_lt _ hQ, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hQ]
    linarith
  · intro p hp
    simp only [Finset.mem_range, Finset.mem_product] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    have : Q' * p.2 + Q' ≤ Q' * r := by
      have := Nat.mul_le_mul_left Q' (Nat.succ_le_of_lt h2)
      rw [Nat.mul_succ] at this
      exact this
    omega
  · intro y _
    exact Nat.mod_add_div y Q'
  · intro p hp
    simp only [Finset.mem_range, Finset.mem_product] at hp
    obtain ⟨h1, h2⟩ := hp
    have e1 : (p.1 + Q' * p.2) % Q' = p.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have e2 : (p.1 + Q' * p.2) / Q' = p.2 := by
      rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt h1, zero_add]
    simp only [e1, e2]
  · intro y hy
    simp only [Finset.mem_range] at hy
    unfold step
    rw [ite_eq_left hy, Nat.mod_add_div y Q', mul_assoc]

-- @@ qs
theorem qs_dvd_Qs_of {k : ℕ} (m : Fin k → ℕ) (hQ : Qm m ≠ 0) (n d : ℕ) (hd : d ≠ 0)
    (hdQ : d ∣ Qm m) (hp : ∀ p ∈ d.primeFactors, p ≤ n) : d ∣ Qs m n := by
  have hle := (Nat.factorization_le_iff_dvd hd hQ).2 hdQ
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := Nat.prod_primeFactors_pow_factorization hd
    _ ∣ ∏ p ∈ d.primeFactors, rad m p := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hpd
        rw [rad, ite_eq_left (Nat.prime_of_mem_primeFactors hpd)]
        exact pow_dvd_pow p (hle p)
    _ ∣ ∏ p ∈ Finset.range (n + 1), rad m p := by
        apply Finset.prod_dvd_prod_of_subset
        intro p hpd
        rw [Finset.mem_range]
        have := hp p hpd
        omega
    _ = Qs m n := rfl

theorem Qm_pos {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) : 0 < Qm m := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Qm, Finset.lcm_eq_zero_iff] at h
  obtain ⟨x, -, hx⟩ := h
  exact (hm x).ne' hx

theorem rad_pos {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : 0 < rad m n := by
  unfold rad
  split_ifs with h
  · exact pow_pos h.pos _
  · exact Nat.one_pos

theorem Qs_zero {k : ℕ} (m : Fin k → ℕ) : Qs m 0 = 1 := by
  show ∏ j ∈ Finset.range 1, rad m j = 1
  rw [Finset.prod_range_one, rad, ite_eq_right Nat.not_prime_zero]

theorem Qs_succ {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : Qs m (n + 1) = Qs m n * rad m (n + 1) := by
  unfold Qs
  exact Finset.prod_range_succ _ _

theorem Qs_pos {k : ℕ} (m : Fin k → ℕ) (n : ℕ) : 0 < Qs m n := by
  unfold Qs
  exact Finset.prod_pos fun j _ => rad_pos m j

theorem Qs_dvd {k : ℕ} (m : Fin k → ℕ) {j n : ℕ} (h : j ≤ n) : Qs m j ∣ Qs m n := by
  unfold Qs
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 (by omega))

theorem primeFactors_Qs {k : ℕ} (m : Fin k → ℕ) (n q : ℕ) (hq : q ∈ (Qs m n).primeFactors) :
    q ≤ n := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ ∏ j ∈ Finset.range (n + 1), rad m j := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨j, hj, hqj⟩ := (Nat.Prime.prime hqp).exists_mem_finset_dvd hqd
  rw [Finset.mem_range] at hj
  unfold rad at hqj
  split_ifs at hqj with hjp
  · have := (Nat.prime_dvd_prime_iff_eq hqp hjp).1 (hqp.dvd_of_dvd_pow hqj)
    omega
  · exact absurd (Nat.dvd_one.1 hqj) hqp.one_lt.ne'

theorem coprime_Qs_rad {k : ℕ} (m : Fin k → ℕ) (n : ℕ) :
    Nat.Coprime (Qs m n) (rad m (n + 1)) := by
  unfold rad
  split_ifs with hp
  · apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := primeFactors_Qs m n (n + 1) (Nat.mem_primeFactors.2 ⟨hp, hd, (Qs_pos m n).ne'⟩)
    omega
  · exact Nat.coprime_one_right _

theorem Qs_eq_Qm {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) {N : ℕ} (hN : Qm m ≤ N) :
    Qs m N = Qm m := by
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  calc Qs m N = ∏ p ∈ (Qm m).primeFactors, rad m p := by
        unfold Qs
        symm
        apply Finset.prod_subset
        · intro p hp
          rw [Finset.mem_range]
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) (Nat.dvd_of_mem_primeFactors hp)
          omega
        · intro p _ hp
          unfold rad
          split_ifs with hpp
          · have h0 : (Qm m).factorization p = 0 := by
              rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
              exact hp
            rw [h0, pow_zero]
          · rfl
    _ = ∏ p ∈ (Qm m).primeFactors, p ^ (Qm m).factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [rad, ite_eq_left (Nat.prime_of_mem_primeFactors hp)]
    _ = Qm m := (Nat.prod_primeFactors_pow_factorization hQ).symm

theorem stage_spec {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hm : 1 < m i) :
    (stage m i).Prime ∧ stage m i ∣ m i ∧ 1 ≤ ee m i ∧ (∀ q ∈ (m i).primeFactors, q ≤ stage m i) ∧
      stage m i ≤ m i := by
  have hne : (m i).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hm
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have hs : stage m i = p := hpeq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hm0 : m i ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact hpp
  · rw [hs]; exact hpd
  · show 1 ≤ (m i).factorization (stage m i)
    rw [hs]; exact hpp.factorization_pos_of_dvd hm0 hpd
  · intro q hq
    exact Finset.le_sup (f := id) hq
  · rw [hs]; exact Nat.le_of_dvd (by omega) hpd

theorem m_eq_dt_mul {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hm : 1 < m i) :
    m i = dt m i * stage m i ^ ee m i ∧ Nat.Coprime (dt m i) (stage m i) := by
  have hsp := (stage_spec m i hm).1
  have hm0 : m i ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · show m i = m i / stage m i ^ (m i).factorization (stage m i) *
      stage m i ^ (m i).factorization (stage m i)
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self (m i) (stage m i)).symm
  · exact (Nat.coprime_ordCompl hsp hm0).symm

theorem dvd_Qs_stage {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (i : Fin k) (hmi : 1 < m i) :
    m i ∣ Qs m (stage m i) := by
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  exact qs_dvd_Qs_of m hQ _ _ (hm i).ne' (Finset.dvd_lcm (Finset.mem_univ i))
    (stage_spec m i hmi).2.2.2.1

theorem dt_dvd_Qs {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (i : Fin k) (hmi : 1 < m i) :
    dt m i ∣ Qs m (stage m i - 1) := by
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  obtain ⟨hsp, -, -, hle, -⟩ := stage_spec m i hmi
  obtain ⟨heq, hcop⟩ := m_eq_dt_mul m i hmi
  have hdt0 : dt m i ≠ 0 := by
    intro h
    rw [h, zero_mul] at heq
    exact (hm i).ne' heq
  have hdtm : dt m i ∣ m i := ⟨_, heq⟩
  apply qs_dvd_Qs_of m hQ _ _ hdt0 (hdtm.trans (Finset.dvd_lcm (Finset.mem_univ i)))
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h1 : p ≤ stage m i := hle p (Nat.mem_primeFactors.2 ⟨hpp, hpd.trans hdtm, (hm i).ne'⟩)
  have h2 : p ≠ stage m i := by
    intro hps
    rw [hps] at hpd
    have h3 := Nat.Coprime.eq_one_of_dvd hcop.symm hpd
    exact hsp.one_lt.ne' h3
  omega

theorem rad_stage {k : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (n : ℕ) (hp : (n + 1).Prime) :
    ∃ γ, rad m (n + 1) = (n + 1) ^ γ ∧ ∀ i, stage m i = n + 1 → 1 < m i → ee m i ≤ γ := by
  refine ⟨(Qm m).factorization (n + 1), by rw [rad, ite_eq_left hp], ?_⟩
  intro i hs _
  have hQ : Qm m ≠ 0 := (Qm_pos m hm).ne'
  have hle := (Nat.factorization_le_iff_dvd (hm i).ne' hQ).2 (Finset.dvd_lcm (Finset.mem_univ i))
  show (m i).factorization (stage m i) ≤ _
  rw [hs]
  exact hle (n + 1)

-- @@ prob
theorem prob_Qs_zero {k : ℕ} (m : Fin k → ℕ) : Qs m 0 = 1 := by
  simp only [Qs, rad, zero_add, Finset.prod_range_one, Nat.not_prime_zero, ite_false]

theorem Pm_nonneg {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n y : ℕ) : 0 ≤ Pm a m n y := by
  induction n generalizing y with
  | zero =>
    simp only [Pm]
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  | succ n ih =>
    simp only [Pm, step]
    split_ifs
    · exact mul_nonneg (ih _) (kern_nonneg _ _ _ _ _)
    · exact le_refl 0

theorem Pm_push {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) {j n : ℕ} (h : j ≤ n) (F : ℕ → ℝ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y * F (y % Qs m j) =
      ∑ x ∈ Finset.range (Qs m j), Pm a m j x * F x := by
  induction n with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp h
    subst hj
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp hlt
      have hd : Qs m j ∣ Qs m n := Qs_dvd m hjn
      rw [Qs_succ m n]
      show ∑ y ∈ Finset.range (Qs m n * rad m (n + 1)),
          step (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) y * F (y % Qs m j) = _
      rw [step_decomp (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) (Qs_pos m n)
        (fun y => F (y % Qs m j))]
      rw [← ih hjn]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have h1 : ∀ t, (x + Qs m n * t) % Qs m j = x % Qs m j := by
        intro t
        obtain ⟨c, hc⟩ := hd
        rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
      simp only [h1]
      rw [← Finset.sum_mul, kern_sum _ _ _ _ (rad_pos m (n + 1)), one_mul]
    · have hj : j = n + 1 := le_antisymm h hge
      subst hj
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]

theorem Pm_total {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n : ℕ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y = 1 := by
  have h := Pm_push a m (Nat.zero_le n) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, prob_Qs_zero, Finset.sum_range_one]
  simp only [Pm, ite_true]

-- @@ fiber
theorem fiber_iff (Q' M x t0 : ℕ) (c : ℤ) (hcopM : Nat.Coprime Q' M) [NeZero M]
    (ht0 : (t0 : ZMod M) =
      ((ZMod.unitOfCoprime Q' hcopM)⁻¹ : (ZMod M)ˣ) * ((c : ZMod M) - (x : ZMod M)))
    (t : ℕ) :
    ((M : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) ↔ t ≡ t0 [MOD M] := by
  rw [← ZMod.natCast_eq_natCast_iff, ht0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hvQ : ((ZMod.unitOfCoprime Q' hcopM : (ZMod M)ˣ) : ZMod M) = (Q' : ZMod M) := rfl
  push_cast
  constructor
  · intro h
    rw [Units.eq_inv_mul_iff_mul_eq, hvQ]
    linear_combination h
  · intro h
    rw [Units.eq_inv_mul_iff_mul_eq, hvQ] at h
    linear_combination h

/-- for p ∤ Q', the t in [0, p^γ) with p^e ∣ x + Q' t - c number exactly p^(γ-e) -/
theorem fiber_count (Q' p γ e x : ℕ) (c : ℤ) (hp : p.Prime) (hcop : Nat.Coprime Q' p)
    (he : e ≤ γ) :
    ((Finset.range (p ^ γ)).filter
      (fun t => ((p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c))).card = p ^ (γ - e) := by
  have hM : 0 < p ^ e := pow_pos hp.pos e
  have hcopM : Nat.Coprime Q' (p ^ e) := Nat.Coprime.pow_right e hcop
  have : NeZero (p ^ e) := ⟨hM.ne'⟩
  set t0 : ℕ := ((((ZMod.unitOfCoprime Q' hcopM)⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
    ((c : ZMod (p ^ e)) - (x : ZMod (p ^ e)))).val with ht0def
  have ht0 : (t0 : ZMod (p ^ e)) = ((ZMod.unitOfCoprime Q' hcopM)⁻¹ : (ZMod (p ^ e))ˣ) *
      ((c : ZMod (p ^ e)) - (x : ZMod (p ^ e))) := by
    rw [ht0def, ZMod.natCast_zmod_val]
  rw [Finset.filter_congr (fun t _ => fiber_iff Q' (p ^ e) x t0 c hcopM ht0 t),
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hM]
  have hpow : p ^ γ = p ^ e * p ^ (γ - e) := (pow_mul_pow_sub p he).symm
  rw [hpow, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hM]
  simp only [Nat.not_lt_zero, ite_false, add_zero]

-- @@ dist
theorem dist_dvd_split (d1 f : ℕ) (hcop : Nat.Coprime d1 f) (z : ℤ) :
    ((d1 * f : ℕ) : ℤ) ∣ z ↔ (d1 : ℤ) ∣ z ∧ (f : ℤ) ∣ z := by
  simp only [Int.natCast_dvd]
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  · rintro ⟨h1, h2⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

theorem dist_dvd_shift (d Q : ℕ) (hd : d ∣ Q) (c : ℤ) (x t : ℕ) :
    (d : ℤ) ∣ (((x + Q * t : ℕ) : ℤ) - c) ↔ (d : ℤ) ∣ ((x : ℤ) - c) := by
  have e : (((x + Q * t : ℕ) : ℤ) - c) = ((x : ℤ) - c) + (Q : ℤ) * (t : ℤ) := by
    push_cast
    ring
  rw [e]
  exact dvd_add_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hd) _)

theorem dist_inner_one (Q' r : ℕ) (B : ℕ → Prop) (d : ℕ) (hd : d ∣ Q') (hr : 0 < r) (c : ℤ)
    (x : ℕ) :
    ∑ t ∈ Finset.range r, kern Q' r B x t *
        (if (d : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) then (1 : ℝ) else 0) =
      if (d : ℤ) ∣ ((x : ℤ) - c) then 1 else 0 := by
  simp only [dist_dvd_shift d Q' hd c x]
  rw [← Finset.sum_mul, kern_sum Q' r B x hr, one_mul]

theorem dist_inner_pow (Q' p γ e d1 : ℕ) (B : ℕ → Prop) (c : ℤ) (hp : p.Prime)
    (hcop : Nat.Coprime Q' p) (he : e ≤ γ) (hd1 : d1 ∣ Q') (hdc : Nat.Coprime d1 (p ^ e))
    (x : ℕ) :
    ∑ t ∈ Finset.range (p ^ γ), kern Q' (p ^ γ) B x t *
        (if ((d1 * p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) then (1 : ℝ) else 0) ≤
      (if (d1 : ℤ) ∣ ((x : ℤ) - c) then (1 : ℝ) else 0) * ((5/4) / (p : ℝ) ^ e) := by
  simp only [dist_dvd_split d1 (p ^ e) hdc, dist_dvd_shift d1 Q' hd1 c x]
  by_cases h : (d1 : ℤ) ∣ ((x : ℤ) - c)
  · simp only [h, true_and, ite_true, one_mul]
    calc _ ≤ ∑ t ∈ Finset.range (p ^ γ), ((5/4) / ((p ^ γ : ℕ) : ℝ)) *
            (if ((p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro t _
          apply mul_le_mul_of_nonneg_right (kern_le Q' (p ^ γ) B x t)
          split_ifs <;> norm_num
      _ = ((5/4) / ((p ^ γ : ℕ) : ℝ)) * (((Finset.range (p ^ γ)).filter
            (fun t => ((p ^ e : ℕ) : ℤ) ∣ (((x + Q' * t : ℕ) : ℤ) - c))).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = (5/4) / (p : ℝ) ^ e := by
          rw [fiber_count Q' p γ e x c hp hcop he]
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          have hsplit : (p : ℝ) ^ γ = (p : ℝ) ^ (γ - e) * (p : ℝ) ^ e := by
            rw [← pow_add, Nat.sub_add_cancel he]
          push_cast
          rw [hsplit]
          field_simp
  · simp only [h, false_and, ite_false, mul_zero, Finset.sum_const_zero, zero_mul, le_refl]

theorem dist_omega (d1 p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hdc : Nat.Coprime d1 (p ^ e)) :
    (d1 * p ^ e).primeFactors.card = d1.primeFactors.card + 1 := by
  rw [Nat.Coprime.primeFactors_mul hdc,
    Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hdc),
    Nat.primeFactors_prime_pow he hp, Finset.card_singleton]
/-- distortion: P_n(y ≡ c mod d) ≤ 2^ω(d)/d for d ∣ Qs n -/
theorem distortion {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n d : ℕ) (hd : d ∣ Qs m n) (c : ℤ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y * (if (d : ℤ) ∣ ((y : ℤ) - c) then 1 else 0) ≤
      (5/4 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  induction n generalizing d c with
  | zero =>
    rw [Qs_zero, Nat.dvd_one] at hd
    subst hd
    rw [Qs_zero, Finset.sum_range_one]
    simp [Pm]
  | succ n ih =>
    have hQ : 0 < Qs m n := Qs_pos m n
    have hr : 0 < rad m (n + 1) := rad_pos m (n + 1)
    have hcop : Nat.Coprime (Qs m n) (rad m (n + 1)) := coprime_Qs_rad m n
    rw [Qs_succ] at hd ⊢
    have hstep := step_decomp (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) hQ
      (fun y => if (d : ℤ) ∣ ((y : ℤ) - c) then (1 : ℝ) else 0)
    have hPm : Pm a m (n + 1) = step (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) (Pm a m n) :=
      rfl
    rw [hPm, hstep]
    obtain ⟨d1, hd1⟩ : ∃ d1, d1 = Nat.gcd d (Qs m n) := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, f = Nat.gcd d (rad m (n + 1)) := ⟨_, rfl⟩
    have hdf : d = d1 * f := by
      rw [hd1, hf, ← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd]
    have hd1Q : d1 ∣ Qs m n := hd1 ▸ Nat.gcd_dvd_right _ _
    have hfr : f ∣ rad m (n + 1) := hf ▸ Nat.gcd_dvd_right _ _
    by_cases hf1 : f = 1
    · rw [hf1, mul_one] at hdf
      rw [hdf]
      simp only [dist_inner_one (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) d1 hd1Q hr c]
      exact ih d1 hd1Q c
    · have hp : (n + 1).Prime := by
        by_contra hnp
        apply hf1
        have h1 : rad m (n + 1) = 1 := by
          rw [rad, ite_eq_right hnp]
        rw [h1] at hfr
        exact Nat.dvd_one.1 hfr
      obtain ⟨γ, hγ⟩ : ∃ γ, rad m (n + 1) = (n + 1) ^ γ := ⟨_, by rw [rad, ite_eq_left hp]⟩
      rw [hγ] at hfr hcop
      obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow hp).1 hfr
      have he0 : e ≠ 0 := by
        rintro rfl
        exact hf1 (pow_zero _)
      have hγ0 : γ ≠ 0 := by omega
      have hcopp : Nat.Coprime (Qs m n) (n + 1) :=
        Nat.Coprime.coprime_dvd_right (dvd_pow_self _ hγ0) hcop
      have hdc : Nat.Coprime d1 ((n + 1) ^ e) :=
        Nat.Coprime.coprime_dvd_left hd1Q (Nat.Coprime.coprime_dvd_right (pow_dvd_pow _ he) hcop)
      rw [hdf, hγ]
      calc _ ≤ ∑ x ∈ Finset.range (Qs m n), Pm a m n x *
            ((if (d1 : ℤ) ∣ ((x : ℤ) - c) then (1 : ℝ) else 0) * ((5/4) / ((n + 1 : ℕ) : ℝ) ^ e)) := by
            apply Finset.sum_le_sum
            intro x _
            exact mul_le_mul_of_nonneg_left
              (dist_inner_pow (Qs m n) (n + 1) γ e d1 (Bad a m (n + 1)) c hp hcopp he hd1Q hdc x)
              (Pm_nonneg a m n x)
        _ = (∑ x ∈ Finset.range (Qs m n), Pm a m n x *
              (if (d1 : ℤ) ∣ ((x : ℤ) - c) then (1 : ℝ) else 0)) *
              ((5/4) / ((n + 1 : ℕ) : ℝ) ^ e) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            ring
        _ ≤ (5/4 : ℝ) ^ d1.primeFactors.card / (d1 : ℝ) * ((5/4) / ((n + 1 : ℕ) : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_right (ih d1 hd1Q c) (by positivity)
        _ = _ := by
            rw [dist_omega d1 (n + 1) e hp he0 hdc]
            push_cast
            ring

theorem distortion2 {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (n d₁ d₂ : ℕ) (h₁ : d₁ ∣ Qs m n)
    (h₂ : d₂ ∣ Qs m n) (c₁ c₂ : ℤ) :
    ∑ y ∈ Finset.range (Qs m n), Pm a m n y *
      (if (d₁ : ℤ) ∣ ((y : ℤ) - c₁) ∧ (d₂ : ℤ) ∣ ((y : ℤ) - c₂) then 1 else 0) ≤
      (5/4 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / (Nat.lcm d₁ d₂ : ℝ) := by
  by_cases hex : ∃ y0 : ℤ, (d₁ : ℤ) ∣ (y0 - c₁) ∧ (d₂ : ℤ) ∣ (y0 - c₂)
  · obtain ⟨y0, hy1, hy2⟩ := hex
    have hL : Nat.lcm d₁ d₂ ∣ Qs m n := Nat.lcm_dvd h₁ h₂
    have key : ∀ y : ℕ, ((d₁ : ℤ) ∣ ((y : ℤ) - c₁) ∧ (d₂ : ℤ) ∣ ((y : ℤ) - c₂)) ↔
        ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((y : ℤ) - y0) := by
      intro y
      have e1 : (y : ℤ) - c₁ = ((y : ℤ) - y0) + (y0 - c₁) := by ring
      have e2 : (y : ℤ) - c₂ = ((y : ℤ) - y0) + (y0 - c₂) := by ring
      rw [e1, e2, dvd_add_left hy1, dvd_add_left hy2]
      simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
    calc _ = ∑ y ∈ Finset.range (Qs m n), Pm a m n y *
          (if ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((y : ℤ) - y0) then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro y _
          simp only [key y]
      _ ≤ _ := distortion a m n (Nat.lcm d₁ d₂) hL y0
  · have hz : ∀ y ∈ Finset.range (Qs m n), Pm a m n y *
        (if (d₁ : ℤ) ∣ ((y : ℤ) - c₁) ∧ (d₂ : ℤ) ∣ ((y : ℤ) - c₂) then (1 : ℝ) else 0) = 0 := by
      intro y _
      rw [ite_eq_right (fun h => hex ⟨(y : ℤ), h⟩), mul_zero]
    rw [Finset.sum_eq_zero hz]
    positivity

-- @@ alpha
/-- the bad fraction above x is at most the sum of the single-modulus fractions -/
theorem alpha_le {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n x : ℕ)
    (hp : (n + 1).Prime) :
    alpha (Qs m n) (rad m (n + 1)) (Bad a m (n + 1)) x ≤
      ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / ((n + 1 : ℕ) : ℝ) ^ ee m i := by
  have hm0 : ∀ j, 0 < m j := fun j => by have := hm j; omega
  obtain ⟨γ, hrad, hγ⟩ := rad_stage m hm0 n hp
  have hcop : Nat.Coprime (Qs m n) (n + 1) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hmem : n + 1 ∈ (Qs m n).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd, (Qs_pos m n).ne'⟩
    have := primeFactors_Qs m n (n + 1) hmem
    omega
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
      ((Finset.range (rad m (n + 1))).filter
        (fun t => (m i : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i))).card ≤
      (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then (n + 1) ^ (γ - ee m i) else 0) := by
    intro i hi
    have hst : stage m i = n + 1 := (Finset.mem_filter.mp hi).2
    obtain ⟨hmeq, _⟩ := m_eq_dt_mul m i (hm i)
    have hdtQ : dt m i ∣ Qs m n := by
      have := dt_dvd_Qs m hm0 i (hm i)
      rw [hst] at this
      simpa using this
    have hdtQ' : (dt m i : ℤ) ∣ (Qs m n : ℤ) := Int.natCast_dvd_natCast.mpr hdtQ
    have hdtm : (dt m i : ℤ) ∣ (m i : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨stage m i ^ ee m i, hmeq⟩
    have hpm : (((n + 1) ^ ee m i : ℕ) : ℤ) ∣ (m i : ℤ) := by
      apply Int.natCast_dvd_natCast.mpr
      rw [← hst]
      exact ⟨dt m i, by rw [mul_comm]; exact hmeq⟩
    split_ifs with h
    · rw [hrad]
      calc _ ≤ ((Finset.range ((n + 1) ^ γ)).filter
            (fun t => (((n + 1) ^ ee m i : ℕ) : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i))).card := by
            apply Finset.card_le_card
            intro t ht
            rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, dvd_trans hpm ht.2⟩
        _ = _ := fiber_count (Qs m n) (n + 1) γ (ee m i) x (a i) hp hcop (hγ i hst (hm i))
    · apply le_of_eq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ hdvd
      apply h
      have h1 : (dt m i : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i) := dvd_trans hdtm hdvd
      have h2 : (dt m i : ℤ) ∣ (Qs m n : ℤ) * (t : ℤ) := dvd_mul_of_dvd_left hdtQ' _
      have h3 : ((x : ℤ) - a i) = (((x + Qs m n * t : ℕ) : ℤ) - a i) - (Qs m n : ℤ) * (t : ℤ) := by
        push_cast; ring
      rw [h3]
      exact dvd_sub h1 h2
  have hcard : ((Finset.range (rad m (n + 1))).filter
      (fun t => Bad a m (n + 1) (x + Qs m n * t))).card ≤
      ∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then (n + 1) ^ (γ - ee m i) else 0) := by
    calc _ ≤ ((Finset.univ.filter (fun i => stage m i = n + 1)).biUnion
          (fun i => (Finset.range (rad m (n + 1))).filter
            (fun t => (m i : ℤ) ∣ (((x + Qs m n * t : ℕ) : ℤ) - a i)))).card := by
          apply Finset.card_le_card
          intro t ht
          rw [Finset.mem_filter] at ht
          obtain ⟨htr, i, hi, hdvd⟩ := ht
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, Finset.mem_filter.mpr ⟨htr, hdvd⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum hterm
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold alpha
  rw [hrad, div_le_iff₀ (by positivity), Finset.sum_mul]
  rw [hrad] at hcard
  calc (((Finset.range ((n + 1) ^ γ)).filter
        (fun t => Bad a m (n + 1) (x + Qs m n * t))).card : ℝ)
      ≤ ((∑ i ∈ Finset.univ.filter (fun i => stage m i = n + 1),
        (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then (n + 1) ^ (γ - ee m i) else 0 : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = _ := by
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        have hst : stage m i = n + 1 := (Finset.mem_filter.mp hi).2
        have hle : ee m i ≤ γ := hγ i hst (hm i)
        split_ifs with h
        · have hne : ((n : ℝ) + 1) ^ ee m i ≠ 0 := by positivity
          rw [← pow_sub_mul_pow ((n : ℝ) + 1) hle]
          field_simp
        · simp

-- @@ bad
theorem bad1_bad_false {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n y : ℕ)
    (hn : ¬ n.Prime) : ¬ Bad a m n y := by
  rintro ⟨i, hi, -⟩
  exact hn (hi ▸ (stage_spec m i (hm i)).1)

theorem bad1_badMass_eq_zero {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n : ℕ)
    (hn : ¬ n.Prime) : badMass a m n = 0 := by
  unfold badMass
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · exact absurd h (bad1_bad_false a m hm n y hn)
  · rw [mul_zero]

theorem badMass_zero {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) :
    badMass a m 0 = 0 := by
  exact bad1_badMass_eq_zero a m hm 0 Nat.not_prime_zero

theorem badMass_nonprime {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i) (n : ℕ)
    (hp : ¬ (n + 1).Prime) : badMass a m (n + 1) = 0 := by
  exact bad1_badMass_eq_zero a m hm (n + 1) hp

theorem bad2_ind (A B : Prop) [Decidable A] [Decidable B] (u v : ℝ) :
    ((if A then 1 else 0) / u) * ((if B then 1 else 0) / v) =
      (1 / u) * (1 / v) * (if A ∧ B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem bad2_geom (n γ : ℕ) (hn : 1 ≤ n) :
    ∑ e ∈ Finset.Icc 1 γ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ e ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ g : ℕ, ∑ e ∈ Finset.Icc 1 g, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ e
      = (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ g) / (n : ℝ) := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hn' : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      push_cast
      field_simp
      ring
  rw [key, div_le_div_iff_of_pos_right hnpos]
  have h1 : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ γ := by positivity
  linarith

theorem bad2_factor (D E : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ u ∈ D ×ˢ E, ∑ v ∈ D ×ˢ E, w u.2 * w v.2 * f u.1 v.1 =
      (∑ d ∈ D, ∑ d' ∈ D, f d d') * (∑ e ∈ E, w e) ^ 2 := by
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d' _ => ?_)
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  ring

theorem badMass_le_second {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (n : ℕ) (hp : (n + 1).Prime) :
    badMass a m (n + 1) ≤ (25/16) * Phi (Qs m n) / (n : ℝ) ^ 2 := by
  obtain ⟨γ, -, hγle⟩ := rad_stage m (fun j => by have := hm j; omega) n hp
  have hn : 1 ≤ n := by have := hp.two_le; omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set P : ℝ := ((n + 1 : ℕ) : ℝ) with hP
  have hPpos : (0 : ℝ) < P := by positivity
  set S := Finset.univ.filter (fun i => stage m i = n + 1) with hS
  set Q := Qs m n with hQ
  set r := rad m (n + 1) with hr
  set B := Bad a m (n + 1) with hB
  set w : ℕ → ℝ := fun e => 1 / P ^ e with hw
  set f : ℕ → ℕ → ℝ := fun d d' =>
    (5/4 : ℝ) ^ (Nat.lcm d d').primeFactors.card / (Nat.lcm d d' : ℝ) with hf
  set g : Fin k → ℕ → ℝ := fun i x =>
    (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) then 1 else 0) / P ^ ee m i with hg
  have hwnn : ∀ e, 0 ≤ w e := fun e => by positivity
  have hfnn : ∀ d d', 0 ≤ f d d' := fun d d' => by positivity
  -- step 1: kernel bound
  have h1 : badMass a m (n + 1) ≤
      ∑ x ∈ Finset.range Q, Pm a m n x * ((25/16) * alpha Q r B x ^ 2) := by
    unfold badMass
    rw [Qs_succ, show Pm a m (n + 1) = step Q r B (Pm a m n) from rfl,
      step_decomp Q r B (Pm a m n) (Qs_pos m n) (fun y => if B y then 1 else 0)]
    refine Finset.sum_le_sum (fun x _ => ?_)
    exact mul_le_mul_of_nonneg_left (kern_bad_le Q r B x (rad_pos m (n + 1)))
      (Pm_nonneg a m n x)
  -- step 2: alpha bound, expand square
  have h2 : ∀ x, Pm a m n x * ((25/16) * alpha Q r B x ^ 2) ≤
      (25/16) * ∑ i ∈ S, ∑ j ∈ S, Pm a m n x * (g i x * g j x) := by
    intro x
    have ha0 : 0 ≤ alpha Q r B x := by unfold alpha; positivity
    have ha1 : alpha Q r B x ≤ ∑ i ∈ S, g i x := alpha_le a m hm n x hp
    have hsq : alpha Q r B x ^ 2 ≤ (∑ i ∈ S, g i x) ^ 2 := pow_le_pow_left₀ ha0 ha1 2
    rw [sq (∑ i ∈ S, g i x), Finset.sum_mul_sum] at hsq
    have hP0 := Pm_nonneg a m n x
    calc Pm a m n x * ((25/16) * alpha Q r B x ^ 2)
        ≤ Pm a m n x * ((25/16) * ∑ i ∈ S, ∑ j ∈ S, g i x * g j x) := by
          apply mul_le_mul_of_nonneg_left _ hP0; linarith
      _ = (25/16) * ∑ i ∈ S, ∑ j ∈ S, Pm a m n x * (g i x * g j x) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  -- step 3: distortion2
  have h3 : ∀ i ∈ S, ∀ j ∈ S,
      ∑ x ∈ Finset.range Q, Pm a m n x * (g i x * g j x) ≤
        w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := by
    intro i hi j hj
    have hdi : dt m i ∣ Q := by
      have := dt_dvd_Qs m (fun j => by have := hm j; omega) i (hm i)
      rw [(Finset.mem_filter.mp hi).2] at this
      simpa using this
    have hdj : dt m j ∣ Q := by
      have := dt_dvd_Qs m (fun j => by have := hm j; omega) j (hm j)
      rw [(Finset.mem_filter.mp hj).2] at this
      simpa using this
    have hd2 := distortion2 a m n (dt m i) (dt m j) hdi hdj (a i) (a j)
    have heq : ∀ x, Pm a m n x * (g i x * g j x) = w (ee m i) * w (ee m j) *
        (Pm a m n x * (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) ∧ (dt m j : ℤ) ∣ ((x : ℤ) - a j)
          then 1 else 0)) := by
      intro x
      rw [show g i x * g j x = w (ee m i) * w (ee m j) *
          (if (dt m i : ℤ) ∣ ((x : ℤ) - a i) ∧ (dt m j : ℤ) ∣ ((x : ℤ) - a j) then 1 else 0)
          from bad2_ind ((dt m i : ℤ) ∣ ((x : ℤ) - a i)) ((dt m j : ℤ) ∣ ((x : ℤ) - a j))
            (P ^ ee m i) (P ^ ee m j)]
      ring
    rw [Finset.sum_congr rfl (fun x _ => heq x), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hd2 (mul_nonneg (hwnn _) (hwnn _))
  -- combine steps 1-3
  have hS_le : badMass a m (n + 1) ≤
      (25/16) * ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := by
    calc badMass a m (n + 1)
        ≤ ∑ x ∈ Finset.range Q, Pm a m n x * ((25/16) * alpha Q r B x ^ 2) := h1
      _ ≤ ∑ x ∈ Finset.range Q, (25/16) * ∑ i ∈ S, ∑ j ∈ S, Pm a m n x * (g i x * g j x) :=
          Finset.sum_le_sum (fun x _ => h2 x)
      _ = (25/16) * ∑ i ∈ S, ∑ j ∈ S, ∑ x ∈ Finset.range Q, Pm a m n x * (g i x * g j x) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
      _ ≤ (25/16) * ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => h3 i hi j hj))
  -- step 4: injectivity of i to (dt i, ee i)
  have hinjφ : ∀ i ∈ S, ∀ j ∈ S, (dt m i, ee m i) = (dt m j, ee m j) → i = j := by
    intro i hi j hj hij
    simp only [Prod.mk.injEq] at hij
    apply hinj
    rw [(m_eq_dt_mul m i (hm i)).1, (m_eq_dt_mul m j (hm j)).1, (Finset.mem_filter.mp hi).2,
      (Finset.mem_filter.mp hj).2, hij.1, hij.2]
  set T := Q.divisors ×ˢ Finset.Icc 1 γ with hT
  have hsub : S.image (fun i => (dt m i, ee m i)) ⊆ T := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hst := (Finset.mem_filter.mp hi).2
    rw [hT, Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
    refine ⟨⟨?_, (Qs_pos m n).ne'⟩, (stage_spec m i (hm i)).2.2.1, hγle i hst (hm i)⟩
    have := dt_dvd_Qs m (fun j => by have := hm j; omega) i (hm i)
    rw [hst] at this
    simpa using this
  have hpair : ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) ≤
      Phi Q * (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2 := by
    have e1 : ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) =
        ∑ u ∈ S.image (fun i => (dt m i, ee m i)), ∑ v ∈ S.image (fun i => (dt m i, ee m i)),
          w u.2 * w v.2 * f u.1 v.1 := by
      rw [Finset.sum_image hinjφ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_image hinjφ]
    have e2 : Phi Q * (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2 =
        ∑ u ∈ T, ∑ v ∈ T, w u.2 * w v.2 * f u.1 v.1 := by
      rw [hT, bad2_factor]
      rfl
    rw [e1, e2]
    calc ∑ u ∈ S.image (fun i => (dt m i, ee m i)), ∑ v ∈ S.image (fun i => (dt m i, ee m i)),
          w u.2 * w v.2 * f u.1 v.1
        ≤ ∑ u ∈ S.image (fun i => (dt m i, ee m i)), ∑ v ∈ T, w u.2 * w v.2 * f u.1 v.1 :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun v _ _ => mul_nonneg (mul_nonneg (hwnn _) (hwnn _)) (hfnn _ _)))
      _ ≤ ∑ u ∈ T, ∑ v ∈ T, w u.2 * w v.2 * f u.1 v.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Finset.sum_nonneg
            (fun v _ => mul_nonneg (mul_nonneg (hwnn _) (hwnn _)) (hfnn _ _)))
  -- step 5: geometric series
  have hsumw : ∑ e ∈ Finset.Icc 1 γ, w e ≤ 1 / (n : ℝ) := bad2_geom n γ hn
  have hsumw0 : 0 ≤ ∑ e ∈ Finset.Icc 1 γ, w e := Finset.sum_nonneg (fun e _ => hwnn e)
  have hPhi0 : 0 ≤ Phi Q := by
    unfold Phi
    exact Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun d' _ => by positivity))
  have hsq : (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hsumw0 hsumw 2
  calc badMass a m (n + 1)
      ≤ (25/16) * ∑ i ∈ S, ∑ j ∈ S, w (ee m i) * w (ee m j) * f (dt m i) (dt m j) := hS_le
    _ ≤ (25/16) * (Phi Q * (∑ e ∈ Finset.Icc 1 γ, w e) ^ 2) :=
        mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ (25/16) * (Phi Q * (1 / (n : ℝ)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hsq hPhi0
    _ = (25/16) * Phi Q / (n : ℝ) ^ 2 := by
        field_simp

theorem asm_uncov {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm1 : ∀ i, 1 < m i) (y : ℕ)
    (hy : ∀ n ∈ Finset.range (Qm m + 1), ¬ Bad a m n (y % Qs m n)) :
    ∀ i, ¬ ((m i : ℤ) ∣ ((y : ℤ) - a i)) := by
  intro i hdiv
  have hm0 : ∀ j, 0 < m j := fun j => lt_trans zero_lt_one (hm1 j)
  have hQ := Qm_pos m hm0
  have hs := stage_spec m i (hm1 i)
  have hmiN : m i ≤ Qm m := Nat.le_of_dvd hQ (Finset.dvd_lcm (Finset.mem_univ i))
  apply hy (stage m i) (Finset.mem_range.mpr (by omega))
  refine ⟨i, rfl, ?_⟩
  have hq := dvd_Qs_stage m hm0 i (hm1 i)
  have hmd := Nat.mod_add_div y (Qs m (stage m i))
  have h' : ((y % Qs m (stage m i) : ℕ) : ℤ) + (Qs m (stage m i) : ℤ) *
      ((y / Qs m (stage m i) : ℕ) : ℤ) = (y : ℤ) := by exact_mod_cast hmd
  have heq : ((y % Qs m (stage m i) : ℕ) : ℤ) - a i =
      ((y : ℤ) - a i) - (Qs m (stage m i) : ℤ) * ((y / Qs m (stage m i) : ℕ) : ℤ) := by
    linarith
  rw [heq]
  exact dvd_sub hdiv (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr hq) _)


def weight (p : ℕ) : ℝ := 1+5*(3*(p:ℝ)-1)/(4*((p:ℝ)-1)^2)
def budget (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range n).filter (fun p => 3<p ∧ p.Prime), weight p

theorem budget_succ (n : ℕ) : budget (n+1) =
    if 3 < n ∧ n.Prime then budget n * weight n else budget n := by
  classical
  by_cases h : 3 < n ∧ n.Prime <;> simp [budget, Finset.range_add_one, Finset.filter_insert, h, mul_comm]

theorem weight_one_le {p : ℕ} (hp : p.Prime) : 1 ≤ weight p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hh : 0 < 3*(p:ℝ)-1 := by linarith
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

theorem moment_budget {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (h2 : ∀ i, ¬2 ∣ m i) (h3 : ∀ i, ¬3 ∣ m i) (n : ℕ) :
    Phi (Qs m n) ≤ budget (n+1) := by
  apply (CoveringDistortion.divisorMoment_le _ (Qs_pos m n)).trans
  change (∏ p ∈ (Qs m n).primeFactors, weight p) ≤ _
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hbig : 3 < p := by
      have hmpos i := Nat.zero_lt_of_lt (hm i)
      have hdiv : Qs m n ∣ Qm m := by
        have hd := Qs_dvd m (le_max_left n (Qm m))
        rwa [Qs_eq_Qm m hmpos (le_max_right n (Qm m))] at hd
      have hprod : Qm m ∣ ∏ i, m i :=
        Finset.lcm_dvd (fun i _ => Finset.dvd_prod_of_mem m (Finset.mem_univ i))
      have hpd := (Nat.dvd_of_mem_primeFactors hp).trans (hdiv.trans hprod)
      obtain ⟨i, _, hi⟩ := hprime.prime.exists_mem_finset_dvd hpd
      have ht := hprime.two_le
      by_contra hn
      rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
      · exact h2 i hi
      · exact h3 i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (primeFactors_Qs m n p hp)), hbig, hprime⟩
  · intro p hp
    exact zero_le_one.trans (weight_one_le (Nat.prime_of_mem_primeFactors hp))
  · intro p hp _
    exact weight_one_le (Finset.mem_filter.mp hp).2.2

theorem uncovered {k : ℕ} (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (h2 : ∀ i, ¬2 ∣ m i) (h3 : ∀ i, ¬3 ∣ m i) :
    ∃ y : ℕ, ∀ i, ¬ ((m i : ℤ) ∣ ((y : ℤ) - a i)) := by
  let μ (n : ℕ) := 1 - ∑ j ∈ Finset.range n, badMass a m j
  have hlow (n : ℕ) (hn : n < 4) : badMass a m n = 0 := by
    have hempty (y) : ¬Bad a m n y := by
      rintro ⟨i, hs, _⟩
      obtain ⟨hp, hd, _⟩ := stage_spec m i (hm i)
      rw [hs] at hp hd
      have := hp.two_le
      rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
      · exact h2 i hd
      · exact h3 i hd
    simp [badMass, hempty]
  have hμ4 : μ 4 = 1 := by
    change 1 - _ = 1
    rw [Finset.sum_eq_zero (fun j hj => hlow j (Finset.mem_range.mp hj)), sub_zero]
  have hA4 : budget 4 = 1 := by
    have h : ((Finset.range 4).filter (fun p => 3 < p ∧ p.Prime)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn hp
      have := Finset.mem_range.mp hn
      omega
    simp [budget, h]
  have hremaining (n : ℕ) : μ n - μ (n+1) = badMass a m n := by
    dsimp [μ]
    rw [Finset.sum_range_succ]
    ring
  have hlarge := CoveringDistortion.positive_mass_of_second_moment budget μ
    (by rw [hμ4,hA4]; norm_num)
    (by
      intro n hn hnp
      rw [budget_succ, ite_eq_right (fun h => hnp h.2)]
      refine ⟨rfl, ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        have hzero := badMass_nonprime a m hm n hnp
        linarith [hremaining (n+1)])
    (by
      intro p hp4 hp
      cases p with
      | zero => omega
      | succ n =>
        dsimp only
        rw [hremaining]
        constructor
        · have hsq : 0 < (n:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast (show 0 < n by omega))
          have hl := badMass_le_second a m hm hinj n hp
          have hb := moment_budget m hm h2 h3 n
          have hc := (le_div_iff₀ hsq).mp hl
          simp only [Nat.add_sub_cancel]
          nlinarith only [hc,hb]
        · rw [budget_succ, ite_eq_left ⟨by omega,hp⟩]
          unfold weight
          push_cast
          apply le_of_eq
          congr 1
          ring)
  let N := max 6501 (Qm m+1)
  have hμN := hlarge N (le_max_left _ _)
  have hsumlt : ∑ j ∈ Finset.range N, badMass a m j < 1 := by
    dsimp [μ] at hμN
    linarith
  have hS : ∑ j ∈ Finset.range (Qm m+1), badMass a m j < 1 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (le_max_right _ _)) ?_) hsumlt
    intro n _ _
    unfold badMass
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (Pm_nonneg a m n y) (by split_ifs <;> norm_num)
  have hex : ∃ y ∈ Finset.range (Qs m (Qm m)),
      ∀ n ∈ Finset.range (Qm m + 1), ¬ Bad a m n (y % Qs m n) := by
    by_contra hcon0
    have hcon : ∀ y ∈ Finset.range (Qs m (Qm m)),
        ∃ n ∈ Finset.range (Qm m + 1), Bad a m n (y % Qs m n) := by
      intro y hy
      by_contra h
      exact hcon0 ⟨y, hy, fun n hn hb => h ⟨n, hn, hb⟩⟩
    have h1 : ∀ y ∈ Finset.range (Qs m (Qm m)), Pm a m (Qm m) y ≤
        ∑ n ∈ Finset.range (Qm m + 1),
          Pm a m (Qm m) y * (if Bad a m n (y % Qs m n) then 1 else 0) := by
      intro y hy
      obtain ⟨n, hn, hb⟩ := hcon y hy
      have h := Finset.single_le_sum
        (f := fun n => Pm a m (Qm m) y * (if Bad a m n (y % Qs m n) then (1 : ℝ) else 0))
        (fun n _ => mul_nonneg (Pm_nonneg a m (Qm m) y) (by split_ifs <;> norm_num)) hn
      simp only [hb, ↓reduceIte, mul_one] at h
      exact h
    have h2 := Finset.sum_le_sum h1
    rw [Pm_total, Finset.sum_comm] at h2
    have h3 : ∀ n ∈ Finset.range (Qm m + 1), ∑ y ∈ Finset.range (Qs m (Qm m)),
        Pm a m (Qm m) y * (if Bad a m n (y % Qs m n) then (1 : ℝ) else 0) = badMass a m n := by
      intro n hn
      exact Pm_push a m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        (fun x => if Bad a m n x then (1 : ℝ) else 0)
    rw [Finset.sum_congr rfl h3] at h2
    linarith
  obtain ⟨y, _, hy⟩ := hex
  exact ⟨y, asm_uncov a m hm y hy⟩

theorem hough_nielsen (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ) (hm : ∀ i, 1 < m i)
    (hinj : Function.Injective m) (hc : ∀ n : ℤ, ∃ i, (m i : ℤ) ∣ n - a i) :
    ∃ i, 2 ∣ m i ∨ 3 ∣ m i := by
  by_contra h
  obtain ⟨y,hy⟩ := uncovered a m hm hinj (fun i hi => h ⟨i,Or.inl hi⟩) (fun i hi => h ⟨i,Or.inr hi⟩)
  obtain ⟨i,hi⟩ := hc y
  exact hy i hi

end CoveringRestricted
end

theorem Conjectures.Goldbach.CoveringOddLcmReciprocityAndDensity : (by
  classical
  exact ((∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, 0 < m i) → let Q : ℕ := Finset.univ.lcm m; ((∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) ↔ (∀ n ∈ Finset.range Q, ∃ i : Fin k, (m i : ℤ) ∣ ((n : ℤ) - a i)))) ∧ (∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, 1 < m i) → (∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) → (1 : ℝ) ≤ ∑ i : Fin k, (1 : ℝ) / (m i : ℝ) ∧ (Function.Injective m → (1 : ℝ) < ∑ i : Fin k, (1 : ℝ) / (m i : ℝ))) ∧ (∀ (k p e Q' : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), Nat.Prime p → ¬ p ∣ Q' → 0 < Q' → (∀ i, 0 < m i) → Finset.univ.lcm m = p ^ e * Q' → let Q : ℕ := p ^ e * Q'; ((Finset.range Q).filter (fun n : ℕ => ∀ i : Fin k, ¬ ((m i : ℤ) ∣ ((n : ℤ) - a i)))).card = ∑ r ∈ Finset.range Q', ((Finset.range (p ^ e)).filter (fun t : ℕ => ∀ i : Fin k, ¬ ((m i : ℤ) ∣ (((r + t * Q' : ℕ) : ℤ) - a i)))).card) ∧ (∀ (k : ℕ) (a : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, 1 < m i) → Function.Injective m → (∀ n : ℤ, ∃ i : Fin k, (m i : ℤ) ∣ (n - a i)) → ∃ i : Fin k, 2 ∣ m i ∨ 3 ∣ m i))) := by
  classical
  refine ⟨fun k a m hm => CoveringPeriod.period a m hm, ?_, ?_, CoveringRestricted.hough_nielsen⟩
  · intro k a m hm hc
    exact ⟨CoveringPeriod.density a m (fun i => Nat.zero_lt_of_lt (hm i)) hc,
      CoveringPeriod.strict_density a m hm hc⟩
  · intro k p e q a m _ _ _ _ _
    exact CoveringPeriod.count_blocks (p ^ e) q _
