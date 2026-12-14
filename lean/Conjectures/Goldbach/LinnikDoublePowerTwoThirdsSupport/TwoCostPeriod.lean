import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SteppedParseval
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps

/- TwoDefs -/
section

/-! A signed witness supported on a prime plus two positive powers of two.
The inner shift alone belongs to the support by doubling an equal pair. -/
namespace Lin2

open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Classical

noncomputable section

def represented (m : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ m = p + 2^(a+1) + 2^(b+1)

def jump (i : ℕ) : ℕ := 2 ^ (i + 1)

def pad (N L : ℕ) : ℕ := N + 2 * 2 ^ L

def cap (N L : ℕ) : ℕ := N + 4 * 2 ^ L

def prime (N n : ℕ) : ℝ :=
  if n ≤ N ∧ Odd n ∧ n.Prime then Real.log (N : ℝ) / 2 else 0

def P (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ i ∈ Icc 1 L, f (n - jump i)

def weighted (W : ℕ → ℝ) (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  W n * P L f n

def signed (t : ℝ) (L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1+t) * P L f n - t * f n

def signal (W : ℕ → ℝ) (t : ℝ) (N L : ℕ) : ℕ → ℝ :=
  signed t L (weighted W L (prime N))

def mean (N B : ℕ) (f : ℕ → ℝ) : ℝ :=
  2 / (N : ℝ) * ∑ n ∈ Icc 1 B, f n

def mass (N B : ℕ) (f : ℕ → ℝ) : ℝ :=
  mean N B (fun n => f n ^ 2)

def z (L : ℕ) (θ : ℝ) : ℂ :=
  (L : ℂ)⁻¹ * ∑ i ∈ Icc 1 L, phase ((jump i : ℝ) * θ)

def tilt (t : ℝ) (L : ℕ) (θ : ℝ) : ℂ := (1 + (t : ℂ)) * z L θ - (t : ℂ)

def energy (N : ℕ) (A : Set ℝ) (F : ℝ → ℂ) : ℝ :=
  2 / (N : ℝ) * ∫ θ in A, ‖F θ‖ ^ 2

def line : Set ℝ := Set.Ioc 0 1

def wave (W : ℕ → ℝ) (N L : ℕ) (f : ℕ → ℝ) : ℝ → ℂ :=
  sharpSum (pad N L) (weighted W L f)

def Small (B : ℕ) (f : ℕ → ℝ) : Prop := f 0 = 0 ∧ ∀ n > B, f n = 0

end
end Lin2

end

/- TwoWheelDefs -/
section

/-! Finite arithmetic averages at a fixed wheel modulus.  The model has
mean one on all classes.  The factor 1/2 in a pair comes from restricting
the output to odd integers with the prime weights divided by two. -/
namespace Lin2.Wheel
open Finset Filter LinnikK3Outside.SteppedVariance
noncomputable section

variable (H : ℕ) [NeZero H]

def one (W : ℕ → ℝ) (i : ℕ) : ℝ :=
  (H:ℝ)⁻¹ * ∑ x : ZMod H, W x.val * model H (x - jump i).val

def pair (W : ℕ → ℝ) (i j : ℕ) : ℝ :=
  1/2 * ((H:ℝ)⁻¹ * ∑ x : ZMod H,
    W x.val ^ 2 * model H (x - jump i).val * model H (x - jump j).val)

def diag (W : ℕ → ℝ) (L : ℕ) : ℝ :=
  (L:ℝ)⁻¹ * ∑ i ∈ Icc 1 L, one H (fun n => W n ^ 2) i

def joint (W : ℕ → ℝ) (L : ℕ) : ℝ :=
  (L:ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, pair H W i j

def full (Y : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ H

def Fits (W : ℕ → ℝ) : Prop :=
  Function.Periodic W H ∧ Squarefree H ∧ 2 ∣ H ∧
  (∀ i, one H W i = 1) ∧ (∀ i, one H (fun n => W n ^ 2) i ≤ 1.35) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, joint H W L ≤ 1.0272 + ε

end
end Lin2.Wheel

end

/- TwoCostDefs -/
section

/-! Auxiliary functions for the arithmetic comparison. The first coordinate
has modulus 105. The remaining weights factor when that coordinate is fixed. -/
namespace Lin2.Wheel
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def atom (m i x : ℕ) : ℝ := model m (((x : ZMod m) - jump i).val)

def cell (m : ℕ) (W : ℕ → ℝ) (i : ℕ) (j : Option ℕ) : ℝ :=
  (m:ℝ)⁻¹ * ∑ x ∈ range m, W x * atom m i x * (match j with
      | none => 1
      | some k => atom m k x)

def suppPrimes : Finset ℕ := {11,13,17,19,31,37,41,73,61,109,151,241}

def per (p : ℕ) : ℕ :=
  match p with
  | 3 => 2 | 5 => 4 | 7 => 3 | 11 => 10 | 13 => 12 | 17 => 8
  | 19 => 18 | 31 => 5 | 37 => 36 | 41 => 20 | 73 => 9
  | 61 => 60 | 109 => 36 | 151 => 15 | 241 => 24 | _ => p - 1

def valid (x i : ℕ) : Prop := Nat.Coprime (x + 105 - jump i % 105) 105

instance (x i : ℕ) : Decidable (valid x i) := by unfold valid; infer_instance

def shape (x : ℕ) : ℕ :=
  2 * (([4,2,2,3,2,2,3,1,2,3,2,1,3,1,1] : List ℕ)[x % 15]?.getD 1 - 1) +
    ([1,0,0,1,0,1,1] : List ℕ)[x % 7]?.getD 0

def nr (q : ℕ) : ℕ := q / 2 + 1
def ns (q : ℕ) : ℕ := q % 2 + 2

def count (q l : ℕ) : ℕ :=
  let r := nr q
  let s := ns q
  let m := if r = 1 then 4 else if r = 2 then 6 else if r = 3 then 4 else 1
  let n := if s = 2 then 3 else 4
  let u := if r = 1 then (if 4 ∣ l then 1 else 0)
           else if r = 2 then (if 2 ∣ l then 2 else 0)
           else if r = 3 then 2 + (if 4 ∣ l then 1 else 0) else 4
  let v := if s = 2 then 1 + (if 3 ∣ l then 1 else 0) else 3
  m * n * u * v / 12

def proj (q g : ℕ) : ℕ :=
  let r := nr q
  let s := ns q
  let e := if r ≥ 3 then 2 else 1
  match g with
  | 1 => 1 | 2 => e | 3 => s | 4 => r | 6 => s*e | _ => r*s

def slots (q p : ℕ) : ℕ :=
  let h := per p
  let g := Nat.gcd h 12
  h / g * proj q g

def places (p x : ℕ) : Finset ℕ :=
  let h := per p
  let g := Nat.gcd h 12
  let A := ((range 12).filter (valid x)).image (fun i => i % g)
  ((range h).filter (fun j => j % g ∈ A)).image (fun j => jump j % p)

def adjust (p x y : ℕ) : ℝ :=
  let a := (slots (shape x) p : ℝ)
  ((p:ℝ)-1)/p * (a/(a - if y ∈ places p x then 1 else 0))

def factor (p a l : ℕ) : ℝ :=
  (((p:ℝ) * ((a:ℝ)-1)^2 + (if per p ∣ l then (a:ℝ)^2 else 0)) - a) /
    ((p:ℝ) * ((a:ℝ)-1)^2)

def rawFactor (p i j : ℕ) : ℝ :=
  (p:ℝ) * ((p:ℝ)-2 + (if jump i % p = jump j % p then 1 else 0)) / ((p:ℝ)-1)^2

def baseWeight (q : ℕ) : ℝ :=
  2974997025 / (128260721 * (4 * (nr q:ℝ) * (ns q:ℝ) + 1))

def W (n : ℕ) : ℝ :=
  baseWeight (shape (n % 105)) * ∏ p ∈ suppPrimes, adjust p (n % 105) (n % p)

end
end Lin2.Wheel

end

/- TwoCostTable -/
section

/-! Integral lower bounds for the 24 classes of differences.
Each unit of the table represents one billionth. -/
namespace Lin2.Wheel
open Finset

def lagPrice (g : ℕ) : ℕ :=
  match g with
  | 1 => 629204737 | 2 => 876916890 | 3 => 714312030 | 4 => 709195883
  | 5 => 646481970 | 6 => 917096557 | 8 => 590883842 | 9 => 722720845
  | 10 => 966502444 | 12 => 484481413 | 15 => 737433672 | 18 => 966106460
  | 20 => 739158214 | 24 => 241246999 | 30 => 1003278762 | 36 => 476471468
  | 40 => 581892133 | 45 => 746070176 | 60 => 417835364 | 72 => 192563580
  | 90 => 1054746912 | 120 => 91654457 | 180 => 384567431 | 360 => 4605150
  | _ => 0

noncomputable def lag (g : ℕ) : ℝ := (lagPrice g : ℝ) / 1000000000

theorem lag_nonneg (g : ℕ) : 0 ≤ lag g := by unfold lag; positivity

theorem supp_info : ∀ p ∈ suppPrimes, p.Prime ∧ 2 < p ∧ p.Coprime 105 ∧
    per p ∣ 360 ∧ ∀ q ∈ range 8, 2 ≤ slots q p := by
  decide +kernel

theorem supp_disjoint : Disjoint suppPrimes {2,3,5,7} := by
  decide +kernel

end Lin2.Wheel

end

/- TwoCostPeriod -/
section

/-! Enlarging the period of the fixed weight by extra prime coordinates. -/
namespace Lin2.Wheel
open Finset

structure Extras (E : Finset ℕ) : Prop where
  primes : ∀ p ∈ E, p.Prime ∧ 7 < p
  disj : Disjoint suppPrimes E

def farther (Y : ℕ) : Finset ℕ :=
  (range (max Y 360 + 1)).filter (fun p => p.Prime ∧ 7 < p ∧ p ∉ suppPrimes)

def pool (E : Finset ℕ) : Finset ℕ := suppPrimes ∪ insert 2 E

def ambient (E : Finset ℕ) : ℕ := 105 * ∏ p ∈ pool E, p

theorem farther_extras (Y : ℕ) : Extras (farther Y) := by
  constructor
  · intro p hp
    exact ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2.1⟩
  · exact disjoint_left.mpr fun _ hp he => (mem_filter.mp he).2.2.2 hp

variable {E : Finset ℕ}

theorem Extras.two (h : Extras E) : 2 ∉ E :=
  fun h2 => (by decide : ¬7 < 2) (h.primes 2 h2).2

theorem Extras.disj' (h : Extras E) : Disjoint suppPrimes (insert 2 E) := by
  refine disjoint_left.mpr fun p hp he => ?_
  rcases mem_insert.mp he with h2|hE
  · exact (supp_info p hp).2.1.ne h2.symm
  exact disjoint_left.mp h.disj hp hE

theorem Extras.pool_info (h : Extras E) :
    ∀ p ∈ pool E, p.Prime ∧ p.Coprime 105 := by
  intro p hp
  rcases mem_union.mp hp with hs|hs
  · exact ⟨(supp_info p hs).1, (supp_info p hs).2.2.1⟩
  rcases mem_insert.mp hs with rfl|hp
  · decide
  obtain ⟨hp',hgt⟩ := h.primes p hp
  have hb : ∀ q ∈ ({3,5,7} : Finset ℕ), p.Coprime q := by
    intro q hq
    apply hp'.coprime_iff_not_dvd.mpr
    simp only [mem_insert,mem_singleton] at hq
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact ⟨hp', show p.Coprime (3*5*7) from
    ((hb 3 (by decide)).mul_right (hb 5 (by decide))).mul_right (hb 7 (by decide))⟩

private theorem sqPool (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hnot ih =>
    have hp := hs p (mem_insert_self p S)
    have h' : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    rw [prod_insert hnot, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right ?_, hp.prime.squarefree, ih h'⟩
    intro q hq
    apply hp.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_prime (h' q hq)]
    exact fun h => h.elim hp.ne_one fun he => hnot (he ▸ hq)

theorem Extras.sq (h : Extras E) : Squarefree (ambient E) := by
  rw [ambient,Nat.squarefree_mul_iff]
  exact ⟨Nat.Coprime.prod_right fun p hp => (h.pool_info p hp).2.symm, by decide +kernel,
    sqPool _ fun p hp => (h.pool_info p hp).1⟩

theorem pool_dvd {p : ℕ} (hp : p ∈ pool E) : p ∣ ambient E :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) hp) 105

theorem two_dvd_ambient (E : Finset ℕ) : 2 ∣ ambient E :=
  pool_dvd (mem_union_right _ (mem_insert_self _ _))

theorem farther_full (Y : ℕ) : full (ambient (farther Y)) Y := by
  intro p hp hY
  by_cases h : p ≤ 7
  · have low : ∀ q ∈ range 8, q.Prime → q = 2 ∨ q ∣ 105 := by decide +kernel
    rcases low p (mem_range.mpr (by omega)) hp with h2|h105
    · exact h2.symm ▸ two_dvd_ambient _
    · exact dvd_mul_of_dvd_left h105 _
  apply pool_dvd
  by_cases hs : p ∈ suppPrimes
  · exact mem_union_left _ hs
  exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_range.mpr (by omega),hp,lt_of_not_ge h,hs⟩))

private theorem same_weight (n m : ℕ) (h : n % 105 = m % 105)
    (hs : ∀ p ∈ suppPrimes, n % p = m % p) : W n = W m := by
  unfold W
  rw [h]
  refine congrArg (fun z => baseWeight (shape (m % 105)) * z) ?_
  refine prod_congr rfl fun p hp => ?_
  exact congrArg (adjust p (m % 105)) (hs p hp)

theorem period_W (E : Finset ℕ) : Function.Periodic W (ambient E) := by
  intro n
  have hp {p : ℕ} (hd : p ∣ ambient E) : (n + ambient E) % p = n % p := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero,Nat.mod_mod]
  exact same_weight _ _ (hp (p:=105) (dvd_mul_right _ _))
    (fun _ hs => hp (pool_dvd (mem_union_left _ hs)))

end Lin2.Wheel

end
