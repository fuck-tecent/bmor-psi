import Mathlib

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Sieve.Bonferroni
/-! # Even Bonferroni truncations for a block of primes

The only counting variable here is the number of divisors in one block.
The exponential remainder bound applies jointly to a finite family of
integers, without any assumption about independence between them.
-/

noncomputable section
noncomputable section

open Finset
namespace Chowla.Sieve

/-- Inclusion-exclusion through degree `2 * r`. -/
def trunc (r n : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), (-1 : ℝ) ^ a * (n.choose a : ℝ)

@[simp] theorem trunc_zero (r : ℕ) : trunc r 0 = 1 := by
  unfold trunc
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp

theorem trunc_succ (r n : ℕ) : trunc r (n + 1) = (n.choose (2 * r) : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * r))
  push_cast at h
  simpa [trunc, pow_mul] using h

theorem trunc_nonneg (r n : ℕ) : 0 ≤ trunc r n := by
  cases n with
  | zero => simp
  | succ n => rw [trunc_succ]; positivity

theorem trunc_le (r n : ℕ) : trunc r n ≤ (2 : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ]
    exact_mod_cast (Nat.choose_le_two_pow n (2 * r)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))

theorem trunc_eq_indicator {r n : ℕ} (h : n ≤ 2 * r) :
    trunc r n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ, Nat.choose_eq_zero_of_lt (show n < 2 * r by omega)]
    simp

variable {ι : Type*}

theorem trunc_prod_le (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    (∏ i ∈ S, trunc r (n i)) ≤ (2 : ℝ) ^ (∑ i ∈ S, n i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => trunc_nonneg _ _) (fun i _ => trunc_le _ _)

theorem trunc_prod_indicator (S : Finset ι) (n : ι → ℕ) (r : ℕ)
    (h : ∑ i ∈ S, n i ≤ 2 * r) :
    (∏ i ∈ S, trunc r (n i)) = if ∑ i ∈ S, n i = 0 then 1 else 0 := by
  split
  next h0 =>
    exact prod_eq_one fun i hi =>
      by rw [show n i = 0 from Nat.eq_zero_of_le_zero
        ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h0.le), trunc_zero]
  next h0 =>
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
    refine prod_eq_zero hi ?_
    rw [trunc_eq_indicator ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h)]
    simp [hne]

/-- The numerator error is zero below the truncation threshold. Above
it a factor of two per hit absorbs the entire product. -/
theorem trunc_prod_error (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    |(∏ i ∈ S, trunc r (n i)) - (if ∑ i ∈ S, n i = 0 then 1 else 0)|
      ≤ (4 : ℝ) ^ (∑ i ∈ S, n i) / 2 ^ (2 * r) := by
  by_cases h : ∑ i ∈ S, n i ≤ 2 * r
  · rw [trunc_prod_indicator S n r h, sub_self, abs_zero]
    positivity
  have hn : ∑ i ∈ S, n i ≠ 0 := by omega
  rw [ite_eq_right hn, sub_zero, abs_of_nonneg (prod_nonneg fun i _ => trunc_nonneg _ _)]
  refine (trunc_prod_le S n r).trans ?_
  rw [le_div_iff₀ (by positivity), ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Cylinder
/-! # From cylinder discrepancy to divisor polynomials

A cylinder of modulus Q uses only the coordinates indexed by the
prime divisors of Q. Its discrepancy is at most δ Q. A finite sum
of products of these tests inherits this bound with an explicit
cost obtained by addition and multiplication of moduli. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

variable {κ V : Type*}

/-- The test only reads the indicated coordinates. -/
def Reads (S : Finset κ) (f : (κ → V) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, x p = y p) → f x = f y

/-- A proof of a finite expansion costing at most c. -/
inductive Expansion (q : κ → ℕ) : ((κ → V) → ℝ) → ℝ → Prop
  | atom (S : Finset κ) (f : (κ → V) → ℝ)
      (hdep : Reads S f) (hbd : ∀ x, |f x| ≤ 1) :
      Expansion q f (∏ p ∈ S, (q p : ℝ))
  | add {f g : (κ → V) → ℝ} {a b : ℝ}
      (hf : Expansion q f a) (hg : Expansion q g b) :
      Expansion q (fun x => f x + g x) (a + b)
  | scale (b : ℝ) {f : (κ → V) → ℝ} {a : ℝ} (hf : Expansion q f a) :
      Expansion q (fun x => b * f x) (|b| * a)
  | mono {f : (κ → V) → ℝ} {a b : ℝ} (hf : Expansion q f a) (hle : a ≤ b) :
      Expansion q f b

namespace Expansion
variable {q : κ → ℕ} {f g : (κ → V) → ℝ} {a b : ℝ}

lemma nonneg (hf : Expansion q f a) : 0 ≤ a := by
  induction hf with
  | atom S f hdep hbd => exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  | add _ _ ih jh => exact add_nonneg ih jh
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | mono _ h ih => exact ih.trans h

lemma one (q : κ → ℕ) : Expansion q (fun _ : κ → V => (1 : ℝ)) 1 := by
  simpa using atom (q := q) ∅ (fun _ : κ → V => (1 : ℝ))
    (fun _ _ _ => rfl) (by simp)

lemma zero (q : κ → ℕ) : Expansion q (fun _ : κ → V => (0 : ℝ)) 0 := by
  simpa using scale (0 : ℝ) (one (V := V) q)

lemma mul_atom (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a)
    (S : Finset κ) (hdep : Reads S g) (hbd : ∀ x, |g x| ≤ 1) :
    Expansion q (fun x => f x * g x) (a * ∏ p ∈ S, (q p : ℝ)) := by
  classical
  induction hf with
  | atom T f hdep' hbd' =>
    refine (atom (q := q) (T ∪ S) (fun x => f x * g x) ?_ ?_).mono ?_
    · intro x y h
      dsimp only
      rw [hdep' x y (fun i hi => h i (mem_union_left S hi)),
        hdep x y (fun i hi => h i (mem_union_right T hi))]
    · intro x
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hbd' x)).trans (hbd x)
    · rw [← prod_union_inter]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        (one_le_prod₀ fun i _ => by exact_mod_cast hq i)
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh
  | scale b _ ih =>
    simpa only [mul_assoc] using ih.scale b
  | mono _ h ih =>
    exact ih.mono (mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => Nat.cast_nonneg _))

lemma mul (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a) (hg : Expansion q g b) :
    Expansion q (fun x => f x * g x) (a * b) := by
  induction hg with
  | atom S g hdep hbd => exact hf.mul_atom hq S hdep hbd
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | scale b _ ih => simpa only [mul_left_comm b, mul_left_comm |b|] using ih.scale b
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h hf.nonneg)

lemma sum {ι : Type*} (S : Finset ι) (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (V := V) q
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {ι : Type*} (hq : ∀ p, 1 ≤ q p) (S : Finset ι)
    (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∏ i ∈ S, f i x) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one (V := V) q
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact mul hq (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Comparison by testing the two linear functionals on cylinders. -/
lemma compare (hf : Expansion q f a) (A B : ((κ → V) → ℝ) → ℝ)
    (hA : ∀ f g, A (fun x => f x + g x) = A f + A g)
    (hB : ∀ f g, B (fun x => f x + g x) = B f + B g)
    (mA : ∀ (c : ℝ) f, A (fun x => c * f x) = c * A f)
    (mB : ∀ (c : ℝ) f, B (fun x => c * f x) = c * B f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ S f, Reads S f → (∀ x, |f x| ≤ 1) →
      |A f - B f| ≤ δ * ∏ p ∈ S, (q p : ℝ)) :
    |A f - B f| ≤ δ * a := by
  induction hf with
  | atom S f hdep hbd => exact h S f hdep hbd
  | add hf hg ih jh =>
    rw [hA, hB, add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih jh)
  | scale c hf ih =>
    rw [mA, mB, ← mul_sub, abs_mul, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono hf hle ih => exact ih.trans (mul_le_mul_of_nonneg_left hle hδ)

end Expansion
end Chowla.Sieve
end
end

-- Chowla.Sieve.Model
/-! # The block sieve and its divisor expansion -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Sieve

variable {κ ι J : Type*} [DecidableEq ι] [Fintype J]

/-- Fraction of residues that avoid the primes of the block in one coordinate. -/
def density (q : κ → ℕ) (B : Finset κ) : ℝ :=
  ∏ p ∈ B, (1 - (q p : ℝ)⁻¹)

lemma density_pos {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    0 < density q B := by
  refine prod_pos fun p _ => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
  exact_mod_cast show 1 < q p from hq p

/-- Number of hits at the vertex i in the block B. -/
def hits (B : Finset κ) (x : κ → Finset ι) (i : ι) : ℕ :=
  (B.filter fun p => i ∈ x p).card

/-- The block product evaluated on a table of divisibility events. -/
def block (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι)
    (x : κ → Finset ι) : ℝ :=
  (density q B ^ S.card)⁻¹ * ∏ i ∈ S, trunc r (hits B x i)

/-- The real majorant on natural arguments. A row uses ordinary divisibility. -/
def majorant (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (n : ℕ) : ℝ :=
  ∏ j, (density q (B j))⁻¹ * trunc (r j) ((B j).filter fun p => q p ∣ n).card

lemma majorant_nonneg {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : J → Finset κ)
    (r : J → ℕ) (n : ℕ) : 0 ≤ majorant q B r n := by
  exact prod_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (density_pos hq _).le) (trunc_nonneg _ _)

lemma majorant_eq_of_avoids {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ) {n : ℕ}
    (h : ∀ j, ∀ p ∈ B j, ¬ q p ∣ n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  rw [majorant, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [filter_eq_empty_iff.mpr (h j)]
  simp

lemma majorant_prime {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ)
    (hq : ∀ p, 2 ≤ q p) {n : ℕ} (hn : n.Prime)
    (h : ∀ j, ∀ p ∈ B j, q p < n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  apply majorant_eq_of_avoids
  intro j p hp hd
  rcases (Nat.dvd_prime hn).mp hd with h1 | h2
  · have := hq p
    omega
  · exact (h j p hp).ne h2

lemma prod_majorant_eq {q : κ → ℕ} {B : J → Finset κ} {r : J → ℕ}
    (S : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ S, majorant q B r (n i)) =
    ∏ j, block q (B j) (r j) S (fun p => S.filter fun i => q p ∣ n i) := by
  simp only [majorant]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [block, prod_mul_distrib, prod_const, inv_pow]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [hits, hi]

/-- The size of a divisor expansion weighted by the modulus of each term. -/
def cost (q : κ → ℕ) (B : Finset κ) (r : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), ∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)

lemma cost_nonneg (q : κ → ℕ) (B : Finset κ) (r : ℕ) : 0 ≤ cost q B r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _

private lemma geom_le {w : ℝ} (hw : 0 ≤ w) (d : ℕ) :
    (∑ a ∈ range (d+1), w ^ a) ≤ (1 + w) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ (1+w), pow_succ w]
    have hpow := pow_le_pow_left₀ hw (show w ≤ 1 + w by linarith) d
    have hh := mul_le_mul_of_nonneg_right hpow hw
    linarith

lemma cost_le {q : κ → ℕ} {B : Finset κ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p ∈ B, (q p : ℝ) ≤ L) (r : ℕ) :
    cost q B r ≤ (1 + B.card * L) ^ (2 * r) := by
  refine le_trans ?_ (geom_le (w := B.card * L) (by positivity) (2*r))
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _ ∈ B.powersetCard a, L ^ a := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hcard⟩ := mem_powersetCard.mp hT
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => h p (ht hp))
    _ = ((B.card.choose a : ℕ) : ℝ) * L ^ a := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow B.card a)
        (pow_nonneg hL _)

lemma hits_choose (B : Finset κ) (x : κ → Finset ι) (i : ι) (a : ℕ) :
    ((hits B x i).choose a : ℝ) =
      ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hits, ← card_powersetCard]
  congr 2
  ext T
  simp only [mem_filter, mem_powersetCard, subset_iff]
  grind

theorem expansion_trunc (q : κ → ℕ) (B : Finset κ) (r : ℕ) (i : ι) :
    Expansion q (fun x => trunc r (hits B x i)) (cost q B r) := by
  classical
  simp only [trunc, hits_choose, cost]
  refine Expansion.sum _ (fun a x => (-1 : ℝ) ^ a *
    ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
  intro a _
  have ht : Expansion q
      (fun x : κ → Finset ι => ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0)
      (∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)) := by
    refine Expansion.sum _ (fun T x => if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
    intro T _
    refine Expansion.atom T _ ?_ ?_
    · intro x y h
      dsimp only
      have hi : (∀ p ∈ T, i ∈ x p) ↔ ∀ p ∈ T, i ∈ y p :=
        forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
      simp only [hi]
    · intro x
      split <;> simp
  simpa only [abs_pow, abs_neg, abs_one, one_pow, one_mul] using ht.scale ((-1 : ℝ)^a)

theorem expansion_block {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Expansion q (block q B r S) ((density q B ^ S.card)⁻¹ * cost q B r ^ S.card) := by
  have he := Expansion.prod (q := q) (fun p => (show 1 ≤ 2 by decide).trans (hq p)) S
    (fun i x => trunc r (hits B x i)) (fun _ => cost q B r)
    (fun i _ => expansion_trunc q B r i)
  have hp := density_pos hq B
  unfold block
  simpa only [prod_const, abs_of_pos (show 0 < (density q B ^ S.card)⁻¹ by positivity)]
    using he.scale ((density q B ^ S.card)⁻¹)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Local
/-! # One prime in the independent residue experiment

A first and a second moment for the number of hits suffice.
No independence between three or more forms is required. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

def hit (i : ι) (A : Finset ι) : ℝ := if i ∈ A then 1 else 0

def number (S A : Finset ι) : ℕ := (S.filter fun i => i ∈ A).card

def miss (S A : Finset ι) : ℝ := if number S A = 0 then 1 else 0

lemma number_le (S A : Finset ι) : number S A ≤ S.card := card_filter_le _ _

lemma number_eq (S A : Finset ι) : (number S A : ℝ) = ∑ i ∈ S, hit i A := by
  unfold number hit
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma number_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (A : Finset ι) :
    (number (insert i S) A : ℝ) = hit i A + number S A := by
  rw [number_eq, sum_insert hi, number_eq]

lemma hit_sq (i : ι) (A : Finset ι) : hit i A ^ 2 = hit i A := by
  unfold hit
  split <;> simp

lemma miss_bounds (S A : Finset ι) :
    1 - (number S A : ℝ) ≤ miss S A ∧
    miss S A ≤ 1 - (number S A : ℝ) + number S A * ((number S A : ℝ) - 1) := by
  unfold miss
  cases number S A with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · nlinarith [sq_nonneg (n : ℝ)]

lemma bernoulli_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    1 - n * u ≤ (1-u)^n ∧ (1-u)^n ≤ 1 - n * u + (n : ℝ)^2 * u^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := sub_nonneg.mpr hu'
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg u)]
    · have hn := Nat.cast_nonneg (α := ℝ) n
      nlinarith [mul_le_mul_of_nonneg_right ih.2 h,
        mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg hu 3), mul_nonneg hn (sq_nonneg u),
        sq_nonneg u]

section
variable {S : Finset ι} {X : Ω → Finset ι} {u : ℝ}

lemma expect_number (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (number S (X x) : ℝ)) = S.card * u := by
  simp only [number_eq]
  rw [expect_sum_comm]
  exact (sum_congr rfl h1).trans (by rw [sum_const, nsmul_eq_mul])

lemma expect_number_pairs (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    (𝔼 x, (number S (X x) : ℝ) * ((number S (X x) : ℝ) - 1)) =
      S.card * ((S.card : ℝ) - 1) * u ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [number]
  | @insert i S hi ih =>
    have hp : (𝔼 x, hit i (X x) * (number S (X x) : ℝ)) = S.card * u ^ 2 := by
      simp only [number_eq, mul_sum]
      rw [expect_sum_comm]
      have hij : ∀ j ∈ S, (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2 :=
        fun j hj => h2 i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun h => hi (h.symm ▸ hj))
      rw [sum_congr rfl hij, sum_const, nsmul_eq_mul]
    have he (x : Ω) :
        (number (insert i S) (X x) : ℝ) * ((number (insert i S) (X x) : ℝ) - 1) =
        number S (X x) * ((number S (X x) : ℝ) - 1) +
          2 * (hit i (X x) * number S (X x)) := by
      rw [number_insert hi]
      nlinarith [hit_sq i (X x)]
    simp only [he]
    rw [expect_add_distrib, ← mul_expect, hp, ih, card_insert_of_notMem hi, Nat.cast_succ]
    · ring
    · exact fun j hj k hk => h2 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)

variable [Nonempty Ω]

theorem miss_error (hu : 0 ≤ u) (hu' : u ≤ 1) (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u)
    (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    |(𝔼 x, miss S (X x)) - (1-u)^S.card| ≤ (S.card : ℝ)^2 * u^2 := by
  have hle := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).1
  have hge := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).2
  rw [expect_sub_distrib, Fintype.expect_const, expect_number h1] at hle
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    expect_number h1, expect_number_pairs h2] at hge
  obtain ⟨hl, hr⟩ := bernoulli_bounds hu hu' S.card
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg u)]

theorem exponential_moment (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (4 : ℝ) ^ number S (X x)) ≤ 1 + 4 ^ S.card * (S.card * u) := by
  rw [← expect_number h1, mul_expect, ← Fintype.expect_const (ι := Ω) (1 : ℝ),
    ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h : number S (X x) = 0
  · simp [h]
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (number_le S (X x))
  have hn : (1 : ℝ) ≤ number S (X x) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact hpow.trans ((le_mul_of_one_le_right (by positivity) hn).trans
    (le_add_of_nonneg_left zero_le_one))

end
end Chowla.Sieve
end
end

-- Chowla.Sieve.Independent
/-! # Finite independence over distinct prime moduli -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι Ω V J : Type*} [Fintype Ω] [Nonempty Ω]

/-- Independence of arbitrary functions on disjoint blocks of primes. -/
def Independent (X : Ω → κ → V) : Prop :=
  ∀ (S T : Finset κ), Disjoint S T → ∀ (f g : (κ → V) → ℝ), Reads S f → Reads T g →
    (𝔼 x, f (X x) * g (X x)) = (𝔼 x, f (X x)) * (𝔼 x, g (X x))

lemma Independent.prod {X : Ω → κ → V} (hX : Independent X)
    (S : Finset J) (B : J → Finset κ) (f : J → (κ → V) → ℝ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hf : ∀ i, Reads (B i) (f i)) :
    (𝔼 x, ∏ i ∈ S, f i (X x)) = ∏ i ∈ S, 𝔼 x, f i (X x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd : Disjoint (B i) (S.biUnion B) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hp'
      exact disjoint_left.mp (hdis i j fun h => hi (h.symm ▸ hj)) hp hjp
    have hr : Reads (S.biUnion B) (fun x => ∏ j ∈ S, f j x) :=
      fun x y h => prod_congr rfl fun j hj =>
        hf j x y fun p hp => h p (mem_biUnion.mpr ⟨j, hj, hp⟩)
    simp only [prod_insert hi]
    exact (hX _ _ hd _ _ (hf i) hr).trans (congrArg ((𝔼 x, f i (X x)) * ·) ih)

lemma Independent.coord_prod {X : Ω → κ → V} (hX : Independent X)
    (B : Finset κ) (f : κ → V → ℝ) :
    (𝔼 x, ∏ p ∈ B, f p (X x p)) = ∏ p ∈ B, 𝔼 x, f p (X x p) := by
  classical
  exact hX.prod B (fun p => {p}) (fun p y => f p (y p))
    (fun i j hij => by simp [hij]) (fun p x y h => congrArg _ (h p (by simp)))

/-- Unit-size factors allow an additive telescoping error. -/
lemma prod_diff_le_sum (S : Finset J) (f g a : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ i, |f i - g i| ≤ a i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hf' : |∏ i ∈ S, f i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hf j
    have he (u v x y : ℝ) : u*x-v*y = (u-v)*x + v*(x-y) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hf').trans (h i))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

/-- For factors close to one, the error is multiplicative. -/
lemma prod_diff_one (S : Finset J) (f a : J → ℝ)
    (h : ∀ i, |f i - 1| ≤ a i) :
    |(∏ i ∈ S, f i) - 1| ≤ (∏ i ∈ S, (1 + a i)) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hf : |∏ i ∈ S, f i| ≤ ∏ i ∈ S, (1 + a i) := by
      have ht := abs_add_le (∏ i ∈ S, f i - 1) 1
      rw [sub_add_cancel, abs_one] at ht
      linarith
    have he (u x : ℝ) : u*x-1 = (u-1)*x + (x-1) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht := mul_le_mul (h i) hf (abs_nonneg _) ((abs_nonneg _).trans (h i))
    linarith

variable [DecidableEq ι]

lemma block_reads (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Reads B (block q B r S) := by
  intro x y h
  unfold block
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have he : hits B x i = hits B y i := by
    unfold hits
    rw [filter_congr (show ∀ p ∈ B, i ∈ x p ↔ i ∈ y p from fun p hp => by rw [h p hp])]
  rw [he]

lemma total_hits (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    ∑ i ∈ S, hits B x i = ∑ p ∈ B, number S (x p) := by
  simp only [hits, number, card_filter]
  rw [sum_comm]

lemma no_hit_prod (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    (if ∑ i ∈ S, hits B x i = 0 then (1 : ℝ) else 0) = ∏ p ∈ B, miss S (x p) := by
  rw [total_hits]
  split
  next h =>
    symm
    refine prod_eq_one fun p hp => ?_
    have hz := (single_le_sum (f := fun p => number S (x p)) (fun _ _ => Nat.zero_le _) hp)
    simp [miss, Nat.eq_zero_of_le_zero (hz.trans h.le)]
  next h =>
    obtain ⟨p, hp, hp'⟩ := exists_ne_zero_of_sum_ne_zero h
    symm
    exact prod_eq_zero hp (by simp [miss, hp'])

/-- The first two moments at each prime, and independence over different primes. -/
structure ResidueLaw (q : κ → ℕ) (S : Finset ι) (X : Ω → κ → Finset ι) : Prop where
  indep : Independent X
  single : ∀ p, ∀ i ∈ S, (𝔼 x, hit i (X x p)) = (q p : ℝ)⁻¹
  pair : ∀ p, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x p) * hit j (X x p)) = ((q p : ℝ)⁻¹) ^ 2

end Chowla.Sieve
end
end

-- Chowla.Sieve.Euler
/-! # Finite Euler-product lower bounds

Remove multiples of one prime at a time from the harmonic sum.
Division by that prime injects the removed integers into the preceding
sifted set, with an exact change of their reciprocal weights.
No infinite product or asymptotic prime distribution is involved. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def survivors (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun a => ∀ p ∈ T, ¬ p ∣ a

lemma mem_survivors {n a : ℕ} {T : Finset ℕ} :
    a ∈ survivors n T ↔ (1 ≤ a ∧ a ≤ n) ∧ ∀ p ∈ T, ¬ p ∣ a := by
  simp [survivors]

lemma removed_sum (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (∑ a ∈ survivors n T with p ∣ a, (a : ℝ)⁻¹) ≤
      (p : ℝ)⁻¹ * ∑ a ∈ survivors n T, (a : ℝ)⁻¹ := by
  let M := (survivors n T).filter fun a => p ∣ a
  have he (a : ℕ) (ha : a ∈ M) : p * (a / p) = a :=
    Nat.mul_div_cancel' (mem_filter.mp ha).2
  have hin : Set.InjOn (fun a => a / p) M := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (p * ·) hab).trans (he b hb))
  have hsub : M.image (fun a => a / p) ⊆ survivors n T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ha1, ha2⟩ := mem_survivors.mp (mem_filter.mp ha).1
    refine mem_survivors.mpr ⟨⟨?_, (Nat.div_le_self _ _).trans ha1.2⟩, ?_⟩
    · by_contra! h
      have hz : a / p = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      have := he a ha
      rw [hz, mul_zero] at this
      omega
    · intro q hq hd
      apply ha2 q hq
      exact (he a ha) ▸ dvd_mul_of_dvd_right hd p
  calc
    _ = (p : ℝ)⁻¹ * ∑ b ∈ M.image (fun a => a / p), (b : ℝ)⁻¹ := by
      rw [sum_image hin, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_inv, ← Nat.cast_mul, he a ha]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)

def siftMass (n : ℕ) (T : Finset ℕ) : ℝ := ∑ a ∈ survivors n T, (a : ℝ)⁻¹

lemma sift_insert (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (1 - (p : ℝ)⁻¹) * siftMass n T ≤ siftMass n (insert p T) := by
  have h : survivors n (insert p T) = (survivors n T).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem_survivors, mem_filter, forall_mem_insert]
    tauto
  have hsplit := sum_filter_add_sum_filter_not (survivors n T) (fun a => p ∣ a)
    (fun a => (a : ℝ)⁻¹)
  have hrem := removed_sum n p hp T
  unfold siftMass
  rw [h]
  linarith

lemma sift_density (n : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    density id T * (harmonic n : ℝ) ≤ siftMass n T := by
  induction T using Finset.induction_on with
  | empty =>
    simp [density, siftMass, survivors, harmonic_eq_sum_Icc]
  | @insert p T hpt ih =>
    have h := hp p (mem_insert_self _ _)
    have h1 : (p : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega))
    unfold density
    rw [prod_insert hpt, id_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun q hq => hp q (mem_insert_of_mem hq))
      (sub_nonneg.mpr h1)).trans (sift_insert n p (by omega) T)

theorem euler_lower (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ (density id (Nat.primesLE n))⁻¹ := by
  have h2 : ∀ p ∈ Nat.primesLE n, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
  have hd : 0 < density id (Nat.primesLE n) :=
    prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast show 1 < id p from h2 p hp))
  have h : survivors n (Nat.primesLE n) = {1} := by
    ext a
    rw [mem_survivors, mem_singleton]
    constructor
    · rintro ⟨⟨ha, ha'⟩, h⟩
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hd).trans ha', hp⟩) hd
    · rintro rfl
      refine ⟨⟨le_rfl, hn⟩, fun p hp hdiv => ?_⟩
      exact (Nat.prime_of_mem_primesLE hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
  have hmass := sift_density n (Nat.primesLE n) h2
  rw [siftMass, h, sum_singleton, Nat.cast_one, inv_one] at hmass
  have hh : Real.log n ≤ (harmonic n : ℝ) := by
    refine (Real.log_le_log (Nat.cast_pos.mpr hn) ?_).trans (log_add_one_le_harmonic n)
    exact_mod_cast Nat.le_succ n
  rw [← one_div, le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_left hh hd.le).trans hmass

end Chowla.Sieve
end
end

-- Chowla.Sieve.Bounds
/-! # Quantitative moments of the sieve

All constants are explicit. The comparison theorem takes as input a
cylinder discrepancy between the true sample and a residue experiment.
It allows one common cutoff independent of the tested cylinder. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι Ω J Δ : Type*} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Error for one block and t distinct forms. -/
def blockError (q : κ → ℕ) (B : Finset κ) (r t : ℕ) : ℝ :=
  (density q B ^ t)⁻¹ *
    ((∏ p ∈ B, (1 + (4 : ℝ)^t * (t * (q p : ℝ)⁻¹))) / 2 ^ (2 * r) +
      ∑ p ∈ B, (t : ℝ)^2 * ((q p : ℝ)⁻¹)^2)

variable {q : κ → ℕ} {S : Finset ι} {X : Ω → κ → Finset ι}

lemma ResidueLaw.no_hit (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    |(𝔼 x, ∏ p ∈ B, miss S (X x p)) - density q B ^ S.card| ≤
      ∑ p ∈ B, (S.card : ℝ)^2 * ((q p : ℝ)⁻¹)^2 := by
  have hu (p : κ) : (q p : ℝ)⁻¹ ≤ 1 :=
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast show 1 < q p from hq p)).le
  rw [hX.indep.coord_prod B (fun _ => miss S), density, ← prod_pow]
  refine prod_diff_le_sum B _ _ _ ?_ ?_ ?_
  · intro p
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro x _
    unfold miss
    split <;> simp
  · intro p
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hu p)) _)]
    exact pow_le_one₀ (sub_nonneg.mpr (hu p)) (sub_le_self _ (by positivity))
  · intro p
    exact miss_error (X := fun x => X x p) (by positivity) (hu p)
      (hX.single p) (hX.pair p)

lemma ResidueLaw.moment (hX : ResidueLaw q S X) (B : Finset κ) :
    (𝔼 x, (4 : ℝ) ^ (∑ i ∈ S, hits B (X x) i)) ≤
      ∏ p ∈ B, (1 + (4 : ℝ)^S.card * (S.card * (q p : ℝ)⁻¹)) := by
  simp only [total_hits, ← prod_pow_eq_pow_sum]
  rw [hX.indep.coord_prod B (fun _ A => (4 : ℝ) ^ number S A)]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by positivity)
    fun p _ => exponential_moment (X := fun x => X x p) (hX.single p)

lemma ResidueLaw.truncation (hX : ResidueLaw q S X) (B : Finset κ) (r : ℕ) :
    |(𝔼 x, ∏ i ∈ S, trunc r (hits B (X x) i)) - (𝔼 x, ∏ p ∈ B, miss S (X x p))| ≤
      (∏ p ∈ B, (1 + (4 : ℝ)^S.card * (S.card * (q p : ℝ)⁻¹))) / 2 ^ (2*r) := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (hX.moment B) (by positivity : 0 ≤ (2 : ℝ)^(2*r)))
  rw [div_eq_mul_inv, expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [← no_hit_prod, ← div_eq_mul_inv]
  exact trunc_prod_error S (hits B (X x)) r

theorem ResidueLaw.error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) :
    |(𝔼 x, block q B r S (X x)) - 1| ≤ blockError q B r S.card := by
  have hd : 0 < density q B ^ S.card := pow_pos (density_pos hq B) _
  simp only [block, blockError]
  conv_lhs => rw [← mul_expect, ← inv_mul_cancel₀ hd.ne', ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hd)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hd).le
  exact (abs_sub_le _ _ _).trans (add_le_add (hX.truncation B r) (hX.no_hit hq B))

variable [Fintype J]

/-- Error coming from the independent residue model. -/
def modelError (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  (∏ j, (1 + blockError q (B j) (r j) t)) - 1

/-- Sum of the absolute coefficients of the expansion weighted by modulus. -/
def expansionCost (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  ∏ j, (density q (B j) ^ t)⁻¹ * cost q (B j) (r j) ^ t

theorem ResidueLaw.mixed_error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    |(𝔼 x, ∏ j, block q (B j) (r j) S (X x)) - 1| ≤ modelError q B r S.card := by
  rw [hX.indep.prod univ B (fun j => block q (B j) (r j) S) hdis
    (fun j => block_reads q (B j) (r j) S)]
  exact prod_diff_one univ _ _ (fun j => hX.error hq (B j) (r j))

variable [Fintype Δ]

/-- A weighted observation of the actual divisibility table agrees
with the ideal model on every cylinder, to error δ times the modulus. -/
def Discrepancy (q : κ → ℕ) (Y : Δ → κ → Finset ι) (w : Δ → ℝ)
    (X : Δ → Ω → κ → Finset ι) (δ : ℝ) : Prop :=
  ∀ T f, Reads T f → (∀ x, |f x| ≤ 1) →
    |(𝔼 y, w y * f (Y y)) - (𝔼 y, w y * (𝔼 x, f (X y x)))| ≤
      δ * ∏ p ∈ T, (q p : ℝ)

theorem mixed_moment {X : Δ → Ω → κ → Finset ι} (hX : ∀ y, ResidueLaw q S (X y)) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (n : Δ → ι → ℕ) (w : Δ → ℝ) (hw : ∀ y, |w y| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    [Nonempty Δ] (h : Discrepancy q (fun y p => S.filter fun i => q p ∣ n y i) w X δ) :
    |(𝔼 y, w y * ∏ i ∈ S, majorant q B r (n y i)) - (𝔼 y, w y)| ≤
      δ * expansionCost q B r S.card + modelError q B r S.card := by
  let Y : Δ → κ → Finset ι := fun y p => S.filter fun i => q p ∣ n y i
  let A : ((κ → Finset ι) → ℝ) → ℝ := fun f => 𝔼 y, w y * f (Y y)
  let C : ((κ → Finset ι) → ℝ) → ℝ := fun f => (𝔼 y, w y * (𝔼 x, f (X y x)))
  let F : (κ → Finset ι) → ℝ := fun x => ∏ j, block q (B j) (r j) S x
  have hex : Expansion q F (expansionCost q B r S.card) :=
    Expansion.prod (fun p => (show 1 ≤ 2 by decide).trans (hq p)) univ
      (fun j => block q (B j) (r j) S) _ (fun j _ => expansion_block hq _ _ _)
  have hcomp : |A F - C F| ≤ δ * expansionCost q B r S.card := by
    apply hex.compare A C _ _ _ _ hδ h
    · intro f g
      simp only [A, mul_add, expect_add_distrib]
    · intro f g
      simp only [C, expect_add_distrib, mul_add]
    · intro c f
      simp only [A, mul_left_comm _ c, mul_expect]
    · intro c f
      simp only [C, ← mul_expect, mul_left_comm _ c]
  have hid : |C F - (𝔼 y, w y)| ≤ modelError q B r S.card := by
    unfold C
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro y _
    rw [← mul_sub_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw y)).trans
      ((hX y).mixed_error hq B r hdis)
  simp only [prod_majorant_eq]
  exact (abs_sub_le _ (C F) _).trans (add_le_add hcomp hid)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Dyadic
/-! # A uniform reciprocal-prime bound on a band from x to its square -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def recip (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

lemma recip_sub {a b : ℕ} (h : a ≤ b) :
    recip b - recip a = ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, (p : ℝ)⁻¹ := by
  unfold recip
  rw [← sum_sdiff (Nat.primesLE_mono h), add_sub_cancel_right]

lemma dyadic_recip {m : ℕ} (hm : 0 < m) :
    recip (2^(m+1)) - recip (2^m) ≤ 4 / m := by
  let T := Nat.primesLE (2^(m+1)) \ Nat.primesLE (2^m)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h2 : (0 : ℝ) < 2^m := by positivity
  rw [recip_sub (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ m))]
  rw [← mul_le_mul_iff_right₀ (mul_pos (mul_pos h2 hm') hlog), mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
      have hlt : 2^m < p := lt_of_not_ge (fun hle =>
        hp2 (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp1⟩))
      have hle : (2 : ℝ)^m ≤ p := by exact_mod_cast hlt.le
      have hpl : (0 : ℝ) < p := h2.trans_le hle
      calc
        _ ≤ (p : ℝ) * m * Real.log 2 * (p : ℝ)⁻¹ := by gcongr
        _ = Real.log ((2 : ℝ)^m) := by rw [Real.log_pow]; field_simp
        _ ≤ _ := Real.log_le_log h2 hle
    _ ≤ ∑ p ∈ Nat.primesLE (2^(m+1)), Real.log p := by
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    _ = Chebyshev.theta ((2^(m+1) : ℕ) : ℝ) :=
      (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * ((2^(m+1) : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = _ := by
      push_cast
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, pow_succ]
      push_cast
      field_simp

lemma recip_band_aux {m : ℕ} (hm : 0 < m) (d : ℕ) :
    recip (2^(m+d)) - recip (2^m) ≤ d * (4 / (m : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := dyadic_recip (m := m+d) (by omega)
    have h' : (4 : ℝ) / (↑(m+d) : ℝ) ≤ 4 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.le_add_right m d)
    rw [← add_assoc, Nat.cast_succ]
    linarith

theorem recip_band {m : ℕ} (hm : 0 < m) :
    recip (2^(2*m)) - recip (2^m) ≤ 4 := by
  rw [two_mul]
  refine (recip_band_aux hm m).trans ?_
  field_simp
  exact le_rfl

lemma recip_prefix (m : ℕ) :
    recip (2^(m+1)) ≤ 1 + 4 * (harmonic m : ℝ) := by
  induction m with
  | zero =>
    have h : Nat.primesLE 2 = {2} := by decide
    norm_num [recip, h]
  | succ m ih =>
    have h := dyadic_recip (m := m+1) (Nat.succ_pos m)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [div_eq_mul_inv] at h
    linarith

lemma inv_density_bound {κ : Type*} (q : κ → ℕ) (B : Finset κ)
    (hq : ∀ p ∈ B, 2 ≤ q p) :
    (density q B)⁻¹ ≤ Real.exp (2 * ∑ p ∈ B, (q p : ℝ)⁻¹) := by
  rw [density, ← prod_inv_distrib, mul_sum]
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum B
    (f := fun p => 2 * (q p : ℝ)⁻¹) (fun _ => by positivity))
  have hhalf (p : κ) (hp : p ∈ B) : (q p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
         (show (2 : ℝ) ≤ q p by exact_mod_cast hq p hp)
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h := hhalf p hp
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have h := hhalf p hp
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (q p : ℝ)⁻¹)]
    nlinarith [show (0 : ℝ) ≤ (q p : ℝ)⁻¹ by positivity]

theorem inv_density_prefix {R : ℕ} (hR : 0 < R) :
    (density id (Nat.primesLE (2^R)))⁻¹ ≤ Real.exp 10 * (R : ℝ)^8 := by
  have h1 := recip_prefix R
  have h2 : recip (2^R) ≤ recip (2^(R+1)) :=
    sum_le_sum_of_subset_of_nonneg
      (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ R)))
      (fun _ _ _ => by positivity)
  refine (inv_density_bound id _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).two_le)).trans ?_
  change Real.exp (2 * recip (2^R)) ≤ _
  calc
    _ ≤ Real.exp (10 + (8 : ℕ) * Real.log (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [harmonic_le_one_add_log R]
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

end Chowla.Sieve
end
end

-- Chowla.Sieve.CRT
/-! # The full-modulus residue model

A CRT idempotent permits one to translate the first block of residues
independently of a disjoint second block. For a system of additive
forms, surjectivity of each pair then identifies the local moments.
The ambient modulus may be arbitrarily large. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

variable {G H κ ι : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma expect_translate (f : G → ℝ) (y : G) :
    (𝔼 x, f (x + y)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

lemma expect_hom (L : G →+ H) (hL : Function.Surjective L) (f : H → ℝ) :
    (𝔼 x, f (L x)) = 𝔼 y, f y := by
  have h (y : H) : (𝔼 x, f (L x + y)) = 𝔼 x, f (L x) := by
    obtain ⟨z, rfl⟩ := hL y
    simp only [← map_add]
    exact expect_translate (fun x => f (L x)) z
  calc
    _ = 𝔼 y, 𝔼 x, f (L x + y) := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (L x + y) := expect_comm _ _ _
    _ = _ := by
      have ht (x : G) : (𝔼 y, f (L x + y)) = 𝔼 y, f y :=
        Fintype.expect_equiv (Equiv.addLeft (L x)) _ _ (fun _ => rfl)
      simp only [ht, Fintype.expect_const]

lemma expect_hom_value [DecidableEq H] (L : G →+ H) (hL : Function.Surjective L) (b : H) :
    (𝔼 x, if L x = b then (1 : ℝ) else 0) = (Fintype.card H : ℝ)⁻¹ := by
  rw [expect_hom L hL (fun y => if y = b then (1 : ℝ) else 0)]
  simp

/-- A coordinate switch equal to 1 on S and 0 on T. -/
lemma crt_switch {q : κ → ℕ} (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (S T : Finset κ) (hd : Disjoint S T) :
    ∃ d : ℕ, (∀ p ∈ S, (d : ZMod (q p)) = 1) ∧
      (∀ p ∈ T, (d : ZMod (q p)) = 0) := by
  have h : (∏ p ∈ S, q p).Coprime (∏ p ∈ T, q p) := by
    refine Nat.coprime_prod_left_iff.mpr fun i hi => Nat.coprime_prod_right_iff.mpr fun j hj =>
      hc i j (fun h => disjoint_left.mp hd hi (h.symm ▸ hj))
  obtain ⟨d, hd1, hd0⟩ := Nat.chineseRemainder h 1 0
  refine ⟨d, fun p hp => ?_, fun p hp => ?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff d 1 (q p)).mpr
      (hd1.of_dvd (dvd_prod_of_mem q hp))
  · simpa using (ZMod.natCast_eq_natCast_iff d 0 (q p)).mpr
      (hd0.of_dvd (dvd_prod_of_mem q hp))

variable [DecidableEq ι]

/-- Recording a zero set separately at each prime. -/
def record {q : κ → ℕ} (S : Finset ι) (L : ∀ p, ι → G →+ ZMod (q p))
    (b : ∀ p, ι → ZMod (q p)) (x : G) (p : κ) : Finset ι :=
  S.filter fun i => L p i x = b p i

omit [DecidableEq ι] in
lemma record_independent {q : κ → ℕ} (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (V : Finset ι) (L : ∀ p, ι → G →+ ZMod (q p)) (b : ∀ p, ι → ZMod (q p)) :
    Independent (record V L b) := by
  intro S T hd f g hf hg
  obtain ⟨d, h1, h0⟩ := crt_switch hc S T hd
  have hf' (x y : G) : f (record V L b (x + d • y)) = f (record V L b (x + y)) := by
    apply hf
    intro p hp
    simp only [record, map_add, map_nsmul, nsmul_eq_mul, h1 p hp, one_mul]
  have hg' (x y : G) : g (record V L b (x + d • y)) = g (record V L b x) := by
    apply hg
    intro p hp
    simp only [record, map_add, map_nsmul, nsmul_eq_mul, h0 p hp, zero_mul, add_zero]
  have h (y : G) :
      (𝔼 x, f (record V L b (x + y)) * g (record V L b x)) =
        𝔼 x, f (record V L b x) * g (record V L b x) := by
    have hh := expect_translate (fun x => f (record V L b x) * g (record V L b x)) (d • y)
    simpa only [hf', hg'] using hh
  calc
    _ = 𝔼 y, 𝔼 x, f (record V L b (x + y)) * g (record V L b x) := by
      simp only [h, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (record V L b (x + y)) * g (record V L b x) := expect_comm _ _ _
    _ = _ := by
      have ht (x : G) : (𝔼 y, f (record V L b (x + y))) = 𝔼 y, f (record V L b y) :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

theorem record_law {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (hc : ∀ i j, i ≠ j → (q i).Coprime (q j)) (V : Finset ι)
    (L : ∀ p, ι → G →+ ZMod (q p)) (b : ∀ p, ι → ZMod (q p))
    (hs : ∀ p, ∀ i ∈ V, Function.Surjective (L p i))
    (hp : ∀ p, ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Function.Surjective ((L p i).prod (L p j))) :
    ResidueLaw q V (record V L b) := by
  refine ⟨record_independent hc V L b, ?_, ?_⟩
  · intro p i hi
    have : NeZero (q p) := ⟨by have := hq p; omega⟩
    simpa only [record, hit, mem_filter, hi, true_and, ZMod.card] using!
      expect_hom_value (L p i) (hs p i hi) (b p i)
  · intro p i hi j hj hij
    have : NeZero (q p) := ⟨by have := hq p; omega⟩
    have he (x : G) : hit i (record V L b x p) * hit j (record V L b x p) =
        if ((L p i).prod (L p j)) x = (b p i, b p j) then (1 : ℝ) else 0 := by
      simp only [record, hit, mem_filter, hi, hj, true_and, AddMonoidHom.prod_apply,
        Prod.mk.injEq]
      by_cases hi' : L p i x = b p i <;> simp [hi']
    simp only [he, expect_hom_value _ (hp p i hi j hj hij), Fintype.card_prod, ZMod.card,
      Nat.cast_mul, mul_inv, sq]

variable {Q : ℕ} [NeZero Q]

/-- A full residue experiment on a group projecting onto every residue pair. -/
theorem residue_law {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (hc : ∀ i j, i ≠ j → (q i).Coprime (q j)) (hd : ∀ p, q p ∣ Q)
    (V : Finset ι) (L : ι → G →+ ZMod Q) (a : ι → ℕ)
    (hs : ∀ i ∈ V, Function.Surjective (L i))
    (hp : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Function.Surjective ((L i).prod (L j))) :
    ResidueLaw q V (fun x p => V.filter fun i => q p ∣ (L i x).val + a i) := by
  let C (p : κ) := ZMod.castHom (hd p) (ZMod (q p))
  let A (p : κ) (i : ι) := (C p).toAddMonoidHom.comp (L i)
  let b (p : κ) (i : ι) := -(a i : ZMod (q p))
  have h (x : G) (p : κ) : V.filter (fun i => q p ∣ (L i x).val + a i) = record V A b x p := by
    refine filter_congr fun i _ => ?_
    change q p ∣ (L i x).val + a i ↔ C p (L i x) = -(a i : ZMod (q p))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← eq_neg_iff_add_eq_zero]
    simp only [C, ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [h]
  apply record_law hq hc V A b
  · intro p i hi
    exact (ZMod.castHom_surjective (hd p)).comp (hs i hi)
  · intro p i hi j hj hij z
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective (hd p) z.1
    obtain ⟨b, hb⟩ := ZMod.castHom_surjective (hd p) z.2
    obtain ⟨x, hx⟩ := hp i hi j hj hij (a, b)
    simp only [AddMonoidHom.prod_apply, Prod.mk.injEq] at hx
    exact ⟨x, Prod.ext (by change C p (L i x) = z.1; rw [hx.1]; exact ha)
      (by change C p (L j x) = z.2; rw [hx.2]; exact hb)⟩

end Chowla.Sieve
end
end

-- Chowla.Sieve.Bands
/-! # Disjoint prime bands, increasing by repeated squaring -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def edge (R j : ℕ) : ℕ := 2 ^ (R * 2^j)

lemma edge_pos (R j : ℕ) : 0 < edge R j := by unfold edge; positivity

lemma edge_mono (R : ℕ) : Monotone (edge R) := by
  intro a b hab
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left R (Nat.pow_le_pow_right
    (by decide) hab))

@[simp] lemma edge_zero (R : ℕ) : edge R 0 = 2^R := by simp [edge]

lemma edge_succ (R j : ℕ) : edge R (j+1) = 2 ^ (2 * (R * 2^j)) := by
  unfold edge
  rw [pow_succ]
  congr 1
  ring

abbrev PrimesTo (z : ℕ) := ↥(Nat.primesLE z)

variable {R k j z : ℕ}

lemma index_prime (p : PrimesTo z) : Nat.Prime p.val := Nat.prime_of_mem_primesLE p.property

lemma index_coprime (p q : PrimesTo z) (h : p ≠ q) : p.val.Coprime q.val :=
  (Nat.coprime_primes (index_prime p) (index_prime q)).mpr (fun h' => h (Subtype.ext h'))

def band (R z j : ℕ) : Finset (PrimesTo z) :=
  univ.filter fun p => edge R j < p.val ∧ p.val ≤ edge R (j+1)

lemma mem_band (p : PrimesTo z) :
    p ∈ band R z j ↔ edge R j < p.val ∧ p.val ≤ edge R (j+1) := by simp [band]

lemma image_band (h : edge R (j+1) ≤ z) :
    (band R z j).image Subtype.val =
    Nat.primesLE (edge R (j+1)) \ Nat.primesLE (edge R j) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hl, hr⟩ := (mem_band _).mp ha
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hr, index_prime a⟩,
      fun h' => hl.not_ge (Nat.mem_primesLE.mp h').1⟩
  · intro hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hp'⟩ := Nat.mem_primesLE.mp h₁
    let a : PrimesTo z := ⟨p, Nat.mem_primesLE.mpr ⟨hle.trans h, hp'⟩⟩
    refine mem_image.mpr ⟨a, (mem_band _).mpr ⟨?_, hle⟩, rfl⟩
    exact lt_of_not_ge fun ha => h₂ (Nat.mem_primesLE.mpr ⟨ha, hp'⟩)

lemma band_disjoint {a b : ℕ} (R z : ℕ) (h : a ≠ b) :
    Disjoint (band R z a) (band R z b) := by
  refine disjoint_left.mpr fun p ha hb => ?_
  obtain ⟨hal, har⟩ := (mem_band _).mp ha
  obtain ⟨hbl, hbr⟩ := (mem_band _).mp hb
  rcases lt_or_gt_of_ne h with hab | hba
  · exact hbl.not_ge (har.trans (edge_mono R hab))
  · exact hal.not_ge (hbr.trans (edge_mono R hba))

lemma card_band_le (R z j : ℕ) : (band R z j).card ≤ edge R (j+1) := by
  calc
    _ = ((band R z j).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Icc 1 (edge R (j+1))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact mem_Icc.mpr ⟨(index_prime a).one_le, ((mem_band _).mp ha).2⟩
    _ = _ := by simp

lemma band_recip (hR : 0 < R) (h : edge R (j+1) ≤ z) :
    (∑ p ∈ band R z j, (p.val : ℝ)⁻¹) ≤ 4 := by
  rw [← sum_image (f := fun p : ℕ => (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h,
    ← recip_sub (edge_mono R (Nat.le_succ j)), edge_succ]
  exact recip_band (m := R * 2^j) (by positivity)

lemma band_density (h : edge R (j+1) ≤ z) :
    density Subtype.val (band R z j) * density id (Nat.primesLE (edge R j)) =
      density id (Nat.primesLE (edge R (j+1))) := by
  unfold density
  rw [← prod_image (f := fun p : ℕ => 1 - (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h]
  exact prod_sdiff (Nat.primesLE_mono (edge_mono R (Nat.le_succ j)))

lemma band_density_prod (h : edge R k ≤ z) :
    (∏ j ∈ range k, density Subtype.val (band R z j)) * density id (Nat.primesLE (2^R)) =
      density id (Nat.primesLE (edge R k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm _ (density _ (band R z k)), mul_assoc,
      ih ((edge_mono R (Nat.le_succ k)).trans h), band_density h]

/-- The blocks are indexed upwards from the small-prime end. -/
def bands (R k : ℕ) (i : Fin k) : Finset (PrimesTo (edge R k)) := band R (edge R k) i.val

def depth (R k : ℕ) (i : Fin k) : ℕ := R + (k - 1 - i.val)

def sieve (R k : ℕ) : ℕ → ℝ := majorant Subtype.val (bands R k) (depth R k)

lemma bands_disjoint (R k : ℕ) (i j : Fin k) (h : i ≠ j) :
    Disjoint (bands R k i) (bands R k j) :=
  band_disjoint _ _ (fun he => h (Fin.ext he))

lemma sieve_nonneg (R k n : ℕ) : 0 ≤ sieve R k n :=
  majorant_nonneg (fun p => (index_prime p).two_le) _ _ _

/-- Explicit domination in terms of the top prime cut-off. -/
theorem sieve_prime {n : ℕ} (hR : 0 < R) (hp : n.Prime) (hn : edge R k < n) :
    Real.log (edge R k) ≤ sieve R k n * (Real.exp 10 * (R : ℝ)^8) := by
  have he : sieve R k n = (∏ i : Fin k, density Subtype.val (bands R k i))⁻¹ :=
    majorant_prime _ (fun p => (index_prime p).two_le) hp
      (fun _ p _ => (Nat.le_of_mem_primesLE p.property).trans_lt hn)
  have hd : (∏ i : Fin k, density Subtype.val (bands R k i)) *
      density id (Nat.primesLE (2^R)) = density id (Nat.primesLE (edge R k)) := by
    unfold bands
    rw [Fin.prod_univ_eq_prod_range (fun i => density Subtype.val (band R (edge R k) i))]
    exact band_density_prod le_rfl
  refine (euler_lower _ (edge_pos R k)).trans ?_
  rw [← hd, mul_inv, ← he]
  exact mul_le_mul_of_nonneg_left (inv_density_prefix hR) (sieve_nonneg R k n)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Boundary
/-! # Boundary cost for a bounded translation

Each coordinate of a cube is uniform. Moving it forward by at most
D can cross either endpoint of the support or the cyclic wrap point
only within D residues of that point. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {N : ℕ} [NeZero N] {ι G : Type*} [AddCommGroup G] [Fintype G]

def crossing (u D z : ℕ) : ℝ := if z ∈ Ico (u-D) u then 1 else 0

lemma crossing_nonneg (u D z : ℕ) : 0 ≤ crossing u D z := by
  unfold crossing
  split <;> simp

lemma crossing_bound (u D : ℕ) :
    (𝔼 z : ZMod N, crossing u D z.val) ≤ (D : ℝ) / N := by
  let R := univ.filter fun z : ZMod N => z.val ∈ Ico (u-D) u
  have h : R.card ≤ D := by
    calc
      _ = (R.image ZMod.val).card := (card_image_of_injective _ (ZMod.val_injective N)).symm
      _ ≤ (Ico (u-D) u).card := by
        apply card_le_card
        intro z hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp ha).2
      _ ≤ D := by rw [Nat.card_Ico]; omega
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold crossing
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

def boundary (N A B D z : ℕ) : ℝ :=
  crossing N D z + crossing A D z + crossing B D z

lemma boundary_nonneg (A B D N z : ℕ) : 0 ≤ boundary N A B D z :=
  (add_nonneg) (add_nonneg (crossing_nonneg _ _ _) (crossing_nonneg _ _ _))
    (crossing_nonneg _ _ _)

lemma boundary_bound (A B D : ℕ) (L : G →+ ZMod N) (hs : Function.Surjective L) :
    (𝔼 x, boundary N A B D (L x).val) ≤ 3 * ((D : ℝ) / N) := by
  rw [expect_hom L hs (fun z => boundary N A B D z.val)]
  simp only [boundary, expect_add_distrib]
  linarith [crossing_bound (N := N) N D, crossing_bound (N := N) A D,
    crossing_bound (N := N) B D]

lemma safe_add {D A B a : ℕ} (z : ZMod N) (ha : a ≤ D)
    (hs : boundary N A B D z.val < 1) :
    (z + a).val = z.val + a ∧
      ((z + a).val ∈ Ico A B ↔ z.val ∈ Ico A B) := by
  have hs' : z.val ∉ Ico (N-D) N ∧ z.val ∉ Ico (A-D) A ∧ z.val ∉ Ico (B-D) B := by
    unfold boundary crossing at hs
    split_ifs at hs <;> first | linarith | tauto
  simp only [mem_Ico] at hs' ⊢
  have hN := z.val_lt
  have han : a < N := by omega
  have hl : z.val + (a : ZMod N).val < N := by rw [ZMod.val_natCast_of_lt han]; omega
  rw [ZMod.val_add_of_lt hl, ZMod.val_natCast_of_lt han]
  omega

def window (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) : ℝ :=
  if ∀ i ∈ U, (L i x).val ∈ Ico A B then 1 else 0

omit [Fintype G] [NeZero N] in
lemma abs_window_le (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) :
    |window U A B L x| ≤ 1 := by
  unfold window
  split <;> simp

end Chowla.Sieve
end
end

-- Chowla.Sieve.BandError
/-! # Summing the model error over all bands

The truncation depth grows towards the smaller primes. Its error
and the local two-form errors give two geometric series in opposite
orders. The resulting bound is uniform in the number of bands. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {R k m t : ℕ}

lemma bands_recip (hR : 0 < R) (i : Fin k) :
    (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) ≤ 4 :=
  band_recip hR (edge_mono R i.isLt)

lemma bands_inv_density (hR : 0 < R) (i : Fin k) :
    (density Subtype.val (bands R k i))⁻¹ ≤ (2 : ℝ)^16 := by
  refine (inv_density_bound Subtype.val _ (fun p _ => (index_prime p).two_le)).trans ?_
  calc
    _ ≤ Real.exp ((8 : ℕ) * (1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [bands_recip hR i]
    _ = Real.exp 1 ^ 8 := Real.exp_nat_mul _ _
    _ ≤ (4 : ℝ)^8 := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by norm_num

lemma bands_mgf (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∏ p ∈ bands R k i, (1 + (4 : ℝ)^t * (t * (p.val : ℝ)⁻¹))) ≤
      Real.exp (4^m * (m * (4 : ℝ))) := by
  refine (Real.prod_one_add_le_exp_sum _ (f := fun p : PrimesTo (edge R k) => (4 : ℝ)^t *
    (t * (p.val : ℝ)⁻¹)) (fun p => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [← mul_sum, ← mul_sum]
  have hs := bands_recip hR i
  have hns : 0 ≤ ∑ p ∈ bands R k i, (p.val : ℝ)⁻¹ :=
    sum_nonneg (fun _ _ => by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
    (mul_le_mul (by exact_mod_cast ht) hs hns (by positivity)) (by positivity) (by positivity)

lemma exp_index (hR : 0 < R) (j : ℕ) : R + j ≤ R * 2^j := by
  have h := Nat.mul_le_mul_left R (show j+1 ≤ 2^j from j.lt_two_pow_self)
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' : j ≤ R * j := Nat.le_mul_of_pos_left _ hR
  omega

lemma bands_second (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∑ p ∈ bands R k i, (t : ℝ)^2 * ((p.val : ℝ)⁻¹)^2) ≤
      (m : ℝ)^2 * 4 * (2⁻¹ : ℝ)^(R+i.val) := by
  have hhalf (p) (hp : p ∈ bands R k i) :
      (p.val : ℝ)⁻¹ ≤ (2⁻¹ : ℝ)^(R+i.val) := by
    rw [inv_pow]
    apply (inv_le_inv₀ (by have := (index_prime p).pos; positivity) (by positivity)).mpr
    exact_mod_cast (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (exp_index hR i.val)).trans ((mem_band p).mp hp).1.le
  calc
    _ ≤ ∑ p ∈ bands R k i, (m : ℝ)^2 * (p.val : ℝ)⁻¹ * (2⁻¹ : ℝ)^(R+i.val) := by
      refine sum_le_sum fun p hp => ?_
      rw [sq ((p.val : ℝ)⁻¹), ← mul_assoc]
      gcongr
      exact hhalf p hp
    _ = (m : ℝ)^2 * (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) * (2⁻¹ : ℝ)^(R+i.val) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by gcongr; exact bands_recip hR i

/-- A constant depending only on the number of vertices. -/
def localConstant (m : ℕ) : ℝ :=
  (2 : ℝ)^(16*m) * (Real.exp (4^m * (m * (4 : ℝ))) + m^2 * 4)

lemma localConstant_nonneg (m : ℕ) : 0 ≤ localConstant m := by unfold localConstant; positivity

lemma bands_error (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    blockError Subtype.val (bands R k i) (depth R k i) t ≤
      localConstant m * ((2⁻¹ : ℝ)^(depth R k i) + (2⁻¹ : ℝ)^(R+i.val)) := by
  let D := density Subtype.val (bands R k i)
  have hD : 0 < D := density_pos (fun p => (index_prime p).two_le) _
  have hpow : (D ^ t)⁻¹ ≤ (2 : ℝ)^(16*m) := by
    rw [← inv_pow, pow_mul]
    exact (pow_le_pow_left₀ (inv_pos.mpr hD).le (bands_inv_density hR i) t).trans
      (pow_le_pow_right₀ (by norm_num) ht)
  unfold blockError localConstant
  rw [mul_assoc ((2 : ℝ)^(16*m))]
  refine mul_le_mul hpow ?_ ?_ (by positivity)
  · rw [div_eq_mul_inv, ← inv_pow]
    have hhalf : (2⁻¹ : ℝ)^(2*depth R k i) ≤ (2⁻¹ : ℝ)^(depth R k i) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have he := mul_le_mul (bands_mgf hR ht i) hhalf (by positivity) (Real.exp_pos _).le
    refine (add_le_add he (bands_second hR ht i)).trans ?_
    rw [add_mul, mul_add, mul_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  · exact add_nonneg (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
      (sum_nonneg fun _ _ => by positivity)

lemma half_sum (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ)^(R+i.val)) ≤ 2 * (2⁻¹ : ℝ)^R := by
  simp only [pow_add]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (2⁻¹ : ℝ)^j), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [geom_sum_mul_neg (2⁻¹ : ℝ) k, show 0 ≤ (2⁻¹ : ℝ)^k by positivity]

lemma half_sum_rev (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ)^(depth R k i)) ≤ 2 * (2⁻¹ : ℝ)^R := by
  have he := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k))
    (fun i => (2⁻¹ : ℝ)^(R+i.val))
  have hd (i : Fin k) : depth R k i = R + (Fin.revPerm i).val := by
    show R + (k - 1 - i.val) = R + (Fin.rev i).val
    rw [Fin.val_rev]
    omega
  simp only [hd]
  exact he.le.trans (half_sum R k)

lemma total_error (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    (∑ i : Fin k, blockError Subtype.val (bands R k i) (depth R k i) t) ≤
      4 * localConstant m * (2⁻¹ : ℝ)^R := by
  refine (sum_le_sum (fun i _ => bands_error hR ht i)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (half_sum_rev R k) (half_sum R k))
    (localConstant_nonneg m)
  linarith

lemma blockError_nonneg {κ : Type*} {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r t : ℕ) : 0 ≤ blockError q B r t := by
  unfold blockError
  have := density_pos hq B
  exact mul_nonneg (by positivity) (add_nonneg
    (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
    (sum_nonneg fun _ _ => by positivity))

def modelConstant (m : ℕ) : ℝ := 4 * localConstant m * Real.exp (4 * localConstant m)

theorem model_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    modelError Subtype.val (bands R k) (depth R k) t ≤ modelConstant m * (2⁻¹ : ℝ)^R := by
  let C := 4 * localConstant m
  let a := (2⁻¹ : ℝ)^R
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (localConstant_nonneg _)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h1 := Real.prod_one_add_le_exp_sum univ
    (fun i : Fin k => blockError_nonneg (fun p => (index_prime p).two_le)
      (bands R k i) (depth R k i) t)
  have h2 := h1.trans (Real.exp_le_exp.mpr (total_error hR ht k))
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C*a))) (Real.exp_pos (C*a)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC ha')) (mul_nonneg hC ha)
  unfold modelError
  change _ ≤ C * Real.exp C * a
  change _ ≤ Real.exp (C*a) at h2
  linarith

end Chowla.Sieve
end
end

-- Chowla.Sieve.Transfer
/-! # Transferring joint moments from a full residue experiment

Every cylinder is tested by moving the starting point by a small
representative of an ideal residue vector. Affine offsets at the ideal
vertices depend on the starting point. This accounts for wraparound
already present in the original cube before it is translated. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι G H J : Type*} [DecidableEq ι] [AddCommGroup G] [AddCommGroup H]
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- Every ideal shift lifts on the tested cylinder with small integer increments. -/
def SmallLifts (q : κ → ℕ) (U : Finset ι) (L : ι → G →+ ZMod N)
    (M : ι → H →+ ZMod Q) (d : ℕ) : Prop :=
  ∀ (T : Finset κ) (y : H), ∃ t : G, ∀ i ∈ U, ∃ a : ℕ, a ≤ d * ∏ p ∈ T, q p ∧
    L i t = a ∧ ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))

variable {q : κ → ℕ} {U S : Finset ι} {L : ι → G →+ ZMod N} {M : ι → H →+ ZMod Q}

/- Discrepancy of the test at one sample, allowing for a possible boundary crossing. -/
omit [NeZero Q] [DecidableEq ι] in
lemma translation_error (A B D : ℕ) (hsub : S ⊆ U) (T : Finset κ)
    (f : (κ → Finset ι) → ℝ) (hf : Reads T f) (hf' : ∀ x, |f x| ≤ 1)
    (x t : G) (y : H) (ht : ∀ i ∈ U, ∃ a : ℕ, a ≤ D ∧ L i t = a ∧
      ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))) :
    |window U A B L (x+t) * f (fun p => S.filter fun i => q p ∣ (L i (x+t)).val) -
      window U A B L x * f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)|
      ≤ 2 * ∑ i ∈ U, boundary N A B D (L i x).val := by
  by_cases h : ∀ i ∈ U, boundary N A B D (L i x).val < 1
  · have hw : window U A B L (x+t) = window U A B L x := by
      have hw' (i) (hi : i ∈ U) : (L i (x+t)).val ∈ Ico A B ↔ (L i x).val ∈ Ico A B := by
        obtain ⟨a, ha, he, _⟩ := ht i hi
        rw [map_add, he]
        exact (safe_add (L i x) ha (h i hi)).2
      unfold window
      simp only [show (∀ i ∈ U, (L i (x+t)).val ∈ Ico A B) ↔ ∀ i ∈ U, (L i x).val ∈ Ico A B
        from forall_congr' fun i => forall_congr' fun hi => hw' i hi]
    have he : f (fun p => S.filter fun i => q p ∣ (L i (x+t)).val) =
        f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val) := by
      apply hf
      intro p hp
      refine filter_congr fun i hi => ?_
      obtain ⟨a, ha, he, hres⟩ := ht i (hsub hi)
      rw [map_add, he, (safe_add (L i x) ha (h i (hsub hi))).1, add_comm (L i x).val,
        ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_add, hres p hp]
    rw [hw, he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => boundary_nonneg _ _ _ _ _)
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    have hsum : 1 ≤ ∑ i ∈ U, boundary N A B D (L i x).val :=
      h.trans (single_le_sum (f := fun i => boundary N A B D (L i x).val)
        (fun _ _ => boundary_nonneg _ _ _ _ _) hi)
    have hterm (z : G) (u) : |window U A B L z * f u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_window_le _ _ _ _ _)).trans (hf' _)
    refine (abs_sub _ _).trans ((add_le_add (hterm _ _) (hterm _ _)).trans ?_)
    linarith

variable [Fintype G] [Fintype H]

omit [NeZero Q] [DecidableEq ι] in
theorem SmallLifts.discrepancy {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i)) (hsub : S ⊆ U) (A B : ℕ) :
    Discrepancy q (fun x p => S.filter fun i => q p ∣ (L i x).val) (window U A B L)
      (fun x y p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
      (6 * U.card * d / (N : ℝ)) := by
  intro T f hf hf'
  let g (x : G) := window U A B L x * f (fun p => S.filter fun i => q p ∣ (L i x).val)
  let k (x : G) (y : H) := window U A B L x *
    f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
  let D := d * ∏ p ∈ T, q p
  have hy (y : H) : |(𝔼 x, g x) - (𝔼 x, k x y)| ≤
      6 * U.card * d / (N : ℝ) * ∏ p ∈ T, (q p : ℝ) := by
    obtain ⟨t, ht⟩ := hl T y
    rw [← expect_translate g t, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans ?_
    calc
      _ ≤ 𝔼 x, 2 * ∑ i ∈ U, boundary N A B D (L i x).val :=
        expect_le_expect fun x _ => translation_error A B D hsub T f hf hf' x t y ht
      _ = 2 * ∑ i ∈ U, 𝔼 x, boundary N A B D (L i x).val := by
        rw [← mul_expect, expect_sum_comm]
      _ ≤ 2 * ∑ _i ∈ U, 3 * ((D : ℝ) / N) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
          boundary_bound A B D (L i) (hs i hi)) (by norm_num)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        simp only [D, Nat.cast_mul, Nat.cast_prod]
        ring
  have hc := (abs_expect_le univ (fun y => (𝔼 x, g x) - (𝔼 x, k x y))).trans
    (expect_le univ_nonempty (fun y _ => hy y))
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm] at hc
  simp only [k, ← mul_expect] at hc
  exact hc

variable [Fintype J]

theorem SmallLifts.mixed {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i))
    (hs' : ∀ i ∈ U, Function.Surjective (M i))
    (hp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Function.Surjective ((M i).prod (M j)))
    (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hd : ∀ p, q p ∣ Q) (hsub : S ⊆ U) (A B : ℕ)
    (bands : J → Finset κ) (r : J → ℕ)
    (hdis : ∀ i j, i ≠ j → Disjoint (bands i) (bands j)) :
    |(𝔼 x, window U A B L x * ∏ i ∈ S, majorant q bands r (L i x).val) -
      (𝔼 x, window U A B L x)| ≤
      6 * U.card * d / (N : ℝ) * expansionCost q bands r S.card +
        modelError q bands r S.card := by
  exact mixed_moment (fun x => residue_law hq hc hd S M (fun i => (L i x).val)
    (fun i hi => hs' i (hsub hi))
    (fun i hi j hj => hp i (hsub hi) j (hsub hj))) hq bands r hdis
    (fun x i => (L i x).val) _ (abs_window_le U A B L) (by positivity)
    (hl.discrepancy hs hsub A B)

end Chowla.Sieve
end
end

-- Chowla.Sieve.BandCost
/-! # Quantitative cost of the CRT comparison

A truncation of degree 2r at a band ending at 2^(2L) costs
at most 2^(10 L r), including the modulus factor. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {R k m t : ℕ}

lemma bands_cost (hR : 0 < R) (i : Fin k) :
    cost Subtype.val (bands R k i) (depth R k i) ≤
      (2 : ℝ) ^ (10 * (R * 2^i.val) * depth R k i) := by
  let L := R * 2^i.val
  let x := (2 : ℝ) ^ (2 * L)
  have hL : 1 ≤ L := show 0 < L by unfold L; positivity
  have he : (edge R (i.val+1) : ℝ) = x := by rw [edge_succ]; push_cast; rfl
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hcard : ((bands R k i).card : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast card_band_le _ _ _
  have hp (p) (hp : p ∈ bands R k i) : (p.val : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast ((mem_band p).mp hp).2
  have hb : 1 + (bands R k i).card * x ≤ (2 : ℝ) ^ (5 * L) := by
    calc
      _ ≤ x*x + x*x := add_le_add (one_le_mul_of_one_le_of_one_le hx hx)
        (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hx))
      _ = (2 : ℝ) ^ (2*L + 2*L + 1) := by
        unfold x
        rw [pow_succ, pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (1 + (bands R k i).card * x) ^ (2 * depth R k i) :=
      cost_le (zero_le_one.trans hx) hp _
    _ ≤ ((2 : ℝ)^(5*L)) ^ (2 * depth R k i) :=
      pow_le_pow_left₀ (by unfold x; positivity) hb _
    _ = _ := by rw [← pow_mul]; congr 1; unfold L; ring

lemma bands_cost_normalized (hR : 0 < R) (i : Fin k) (t : ℕ) :
    (density Subtype.val (bands R k i) ^ t)⁻¹ *
        cost Subtype.val (bands R k i) (depth R k i) ^ t ≤
      (2 : ℝ) ^ ((16 + 10 * (R * 2^i.val) * depth R k i) * t) := by
  rw [← inv_pow, ← mul_pow, pow_mul, pow_add]
  have hD := density_pos (fun p => (index_prime p).two_le) (bands R k i)
  have hc := cost_nonneg Subtype.val (bands R k i) (depth R k i)
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hD).le hc)
    (mul_le_mul (bands_inv_density hR i) (bands_cost hR i) hc (by positivity)) t

lemma geom_two (k : ℕ) : ∑ i ∈ range k, 2^i ≤ (2:ℕ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

lemma weighted_depth_range (R k : ℕ) :
    (∑ i ∈ range k, 2^i * (R + (k - 1 - i))) ≤ 2^k * (R+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : ℕ) (hi : i ∈ range k) :
        2^i * (R + (k + 1 - 1 - i)) = 2^i * (R + (k - 1 - i)) + 2^i := by
      rw [← Nat.mul_succ]
      congr 1
      have := mem_range.mp hi
      omega
    rw [sum_range_succ, sum_congr rfl he, sum_add_distrib]
    calc
      _ ≤ 2^k * (R+1) + 2^k + 2^k * (R + (k+1-1-k)) :=
        Nat.add_le_add_right (add_le_add ih (geom_two k)) _
      _ = _ := by simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero, pow_succ]; ring

lemma total_depth (hR : 0 < R) (k : ℕ) :
    (∑ i : Fin k, (16 + 10 * (R * 2^i.val) * depth R k i)) ≤
      (R * 2^k) * (26 * (R+1)) := by
  have hsum : (∑ i : Fin k, 2^i.val * depth R k i) ≤ 2^k * (R+1) := by
    unfold depth
    rw [Fin.sum_univ_eq_sum_range (fun j => 2^j * (R + (k - 1 - j)))]
    exact weighted_depth_range R k
  have hle : k ≤ R * 2^k * (R+1) :=
    k.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_left _ hR).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  calc
    _ = k * 16 + 10 * R * (∑ i : Fin k, 2^i.val * depth R k i) := by
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ (R * 2^k * (R+1)) * 16 + 10 * R * (2^k * (R+1)) := by gcongr
    _ = _ := by ring

theorem expansion_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    expansionCost Subtype.val (bands R k) (depth R k) t ≤
      (edge R k : ℝ) ^ (26 * (R+1) * m) := by
  have hd (i : Fin k) : 0 < density Subtype.val (bands R k i) :=
    density_pos (fun p => (index_prime p).two_le) _
  refine (prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.mpr (pow_pos (hd i) t)).le
    (pow_nonneg (cost_nonneg _ _ _) t)) (fun i _ => bands_cost_normalized hR i t)).trans ?_
  rw [prod_pow_eq_pow_sum, ← sum_mul, edge, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (total_depth hR k) ht)

end Chowla.Sieve
end
end

-- Chowla.Sieve.Scale
/-! # Choosing the sieve scale

Use the largest endpoint z obtained by repeated squaring from 2^R
with z to the power 26(R+1)2^s + 1 at most P. The exponent exceeds
the expense of the mixed divisor expansion by one. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def level (s R : ℕ) : ℕ := 26 * (R+1) * 2^s + 1

def threshold (s R : ℕ) : ℕ := 2 ^ (R * level s R)

/-- Number of candidate bands used at scale P. -/
def height (s R P : ℕ) : ℕ := Nat.log 2 (Nat.log (threshold s R) P)

/-- The weight used at order s and truncation parameter R. -/
def weight (s R P : ℕ) : ℕ → ℝ := sieve R (height s R P)

/-- Loss in comparing the logarithmic prime weight to the nonnegative weight. -/
def loss (s R : ℕ) : ℝ := 2 * level s R * (Real.exp 10 * (R : ℝ)^8)

variable {s R P N t : ℕ}

lemma level_gt (s R : ℕ) : 1 < level s R := by
  unfold level
  have : 0 < 26 * (R+1) * 2^s := by positivity
  omega

lemma threshold_gt (s : ℕ) (hR : 0 < R) : 1 < threshold s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  exact one_lt_pow₀ (by decide : (1:ℕ) < 2) (by positivity)

lemma edge_gt (hR : 0 < R) (k : ℕ) : 1 < edge R k :=
  one_lt_pow₀ (by decide : (1:ℕ) < 2) (by positivity)

lemma threshold_pow (s R k : ℕ) :
    threshold s R ^ (2^k) = edge R k ^ level s R := by
  rw [threshold, edge, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma in_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) ^ level s R ≤ P ∧ P < edge R (height s R P) ^ (2 * level s R) := by
  let a := threshold s R
  let n := Nat.log a P
  let k := Nat.log 2 n
  have ha : 1 < a := threshold_gt s hR
  have hn : 0 < n := Nat.log_pos ha hP
  have hP' : 0 < P := (Nat.zero_lt_one.trans ha).trans_le hP
  constructor
  · rw [← threshold_pow]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
      (Nat.pow_log_le_self 2 hn.ne')).trans (Nat.pow_log_le_self a hP'.ne')
  · have h : P < a ^ (2 ^ (k+1)) :=
      (Nat.lt_pow_succ_log_self ha P).trans_le (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
        (Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) n))
    have he : a ^ (2 ^ (k+1)) = edge R k ^ (2 * level s R) := by
      rw [pow_succ, pow_mul, show a = threshold s R from rfl, threshold_pow, ← pow_mul,
        mul_comm (level s R) 2]
    rw [he] at h
    exact h

lemma edge_lt_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) < P := by
  have h := pow_lt_pow_right₀ (edge_gt hR (height s R P)) (level_gt s R)
  rw [pow_one] at h
  exact h.trans_le (in_scale hR hP).1

lemma weight_nonneg (s R P n : ℕ) : 0 ≤ weight s R P n := sieve_nonneg _ _ _

lemma loss_pos (s : ℕ) (hR : 0 < R) : 0 < loss s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  unfold loss
  positivity

/-- Domination at every prime above P. -/
theorem prime_le_weight (hR : 0 < R) (hP : threshold s R ≤ P) {n : ℕ}
    (hp : n.Prime) (hn : P ≤ n) :
    Real.log P ≤ loss s R * weight s R P n := by
  have he := edge_lt_scale hR hP
  have htop := (in_scale hR hP).2
  have hP0 : 0 < P := (edge_pos _ _).trans he
  have hp' := sieve_prime hR hp (he.trans_le hn)
  calc
    _ ≤ Real.log (((edge R (height s R P) ^ (2*level s R) : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hP0) (by exact_mod_cast htop.le)
    _ = 2 * level s R * Real.log (edge R (height s R P)) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      rfl
    _ ≤ 2 * level s R * (sieve R (height s R P) n * (Real.exp 10 * (R : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by unfold weight loss; ring

theorem cost_at_scale (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (ht : t ≤ 2^s) :
    expansionCost Subtype.val (bands R (height s R P)) (depth R (height s R P)) t
      ≤ (N : ℝ) * (2⁻¹ : ℝ)^R := by
  let k := height s R P
  let e := 26 * (R+1) * 2^s
  refine (expansion_bound hR ht k).trans ?_
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : edge R k ^ e * 2^R ≤ N := by
    have hz : 2^R ≤ edge R k := by simpa using edge_mono R (Nat.zero_le k)
    refine (Nat.mul_le_mul_left (edge R k ^ e) hz).trans ?_
    rw [← pow_succ]
    exact (in_scale hR hP).1.trans hN
  exact_mod_cast he

end Chowla.Sieve
end
end
