import Mathlib

/-! ## Foundation -/
section
/-! Shared finite objects for GN01. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

/-- Set of prime divisors used in a small-prime sieve. -/
def primes (z : ℕ) := (Finset.range (z+1)).filter Nat.Prime

/-- Residue count of a finite set of integer shifts. -/
def occ (b : Finset ℤ) (r : ℕ) : ℕ :=
  (b.image fun a => a % (r : ℤ)).card

def roughFactor (b : Finset ℤ) (z : ℕ) : ℝ :=
  ∏ r ∈ primes z, (1 - (occ b r : ℝ) / (r : ℝ))

def sing (b : Finset ℤ) (z : ℕ) : ℝ :=
  ∏ r ∈ primes z, ((1 - (occ b r : ℝ) / (r : ℝ)) / (1 - 1 / (r : ℝ))^b.card)

def sifted (X z : ℕ) (b : Finset ℤ) : Finset ℕ :=
  (Finset.range X).filter fun n => ∀ r ∈ primes z, ∀ a ∈ b, ¬ (r : ℤ) ∣ (n : ℤ) + a

abbrev Lab (H : ℕ) := Fin H × Fin H × Fin 9

def dx {H : ℕ} (x : Lab H) : Fin 3 → ℤ :=
  ![(x.1.val : ℤ)+1, (x.2.1.val : ℤ)+1,
      2*((x.2.1.val : ℤ)+1) - ((x.1.val : ℤ)+1) + (x.2.2.val : ℤ) - 4]

def t (i : Fin 3) : ℤ := 2*((i.val : ℤ)+1)

def shift {H : ℕ} (right : Bool) (x : Lab H) (i : Fin 3) : ℤ :=
  if right then t i - dx x i else dx x i

def shifts {H j : ℕ} (right : Bool) (u : Fin j → Lab H) : Finset ℤ :=
  insert 0 (Finset.univ.image fun p : Fin j × Fin 3 => shift right (u p.1) p.2)

def Legal {H : ℕ} (x : Lab H) : Prop := ∀ i, 2 ≤ dx x i ∧ dx x i ≤ (H : ℤ)

def Regular {H : ℕ} (x : Lab H) : Prop :=
  Legal x ∧ (∀ i, 20 < dx x i) ∧
    ∀ i k, i ≠ k → 20 < |dx x i - dx x k|

def Sep {H j : ℕ} (u : Fin j → Lab H) : Prop :=
  (∀ a, Regular (u a)) ∧
    ∀ a b, a ≠ b → ∀ i k, 20 < |dx (u a) i - dx (u b) k|

variable {U V W : Type} [Fintype U]

abbrev Vec (U : Type) (j : ℕ) := Fin j → U

def cell [DecidableEq V] (c : U → V) (x : U) : Finset U :=
  Finset.univ.filter fun y => c y = c x

def proj [DecidableEq V] (c : U → V) (f : U → ℝ) (x : U) : ℝ :=
  𝔼 y ∈ cell c x, f y

def labelVec {j : ℕ} (c : U → V) (u : Vec U j) : Vec V j := fun i => c (u i)

def refines (d : U → W) (c : U → V) : Prop :=
  ∀ x y, d x = d y → c x = c y

def balanced [DecidableEq V] (c : U → V) (γ : ℝ) : Prop :=
  ∀ x, γ * (Fintype.card U : ℝ) ≤ ((cell c x).card : ℝ)

def cutSmall {j : ℕ} (g : Vec U j → ℝ) (δ : ℝ) : Prop :=
  ∀ h : Fin j → U → ℝ, (∀ i x, |h i x| ≤ 1) →
    |𝔼 u, g u * ∏ i, h i (u i)| ≤ δ

def sq (f : U → ℝ) : ℝ := 𝔼 x, (f x)^2

def ip (f g : U → ℝ) : ℝ := 𝔼 x, f x * g x

end GN01BoundedBend
end
end

/-! ## Sample -/
section
/-! Finite averages used to pass from prime tuples to the intersection problem. -/
open Finset Filter
noncomputable section
namespace GN01BoundedBend
open scoped Classical BigOperators

variable {U P Q : Type} [Fintype U] [Fintype P] [Fintype Q]

def ind (b : Prop) : ℝ := if b then 1 else 0

def fullK (a : P → U → ℝ) (E : P → Prop) (j : ℕ) (x : Vec U j) : ℝ :=
  𝔼 p, ind (E p) * ∏ i, a p (x i)

abbrev Mask (U : Type) := (j : ℕ) → Vec U j → Prop

def sepK (m : Mask U) (a : P → U → ℝ) (E : P → Prop) (j : ℕ)
    (x : Vec U j) : ℝ := ind (m j x) * fullK a E j x

def mass (f : U → ℝ) : ℝ := 𝔼 x, f x

def loss (m : Mask U) (a : P → U → ℝ) (j : ℕ) : ℝ :=
  mass (fullK a (fun _ => True) j - sepK m a (fun _ => True) j)

def lam (c : U → ℕ) (a b : U → ℝ) : ℝ := ip (proj c a) b

def growth (C j : ℕ) : ℝ := ((C : ℝ)*(j+1))^(C*j)

def simple (c : U → ℕ) (b : ℕ) : Prop := ∀ x, c x < b

def sized (c : U → ℕ) (b : ℕ) : Prop :=
  simple c b ∧ balanced c (1 / (b : ℝ))

@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_nonneg (b : Prop) : 0 ≤ ind b := by unfold ind; split <;> norm_num
theorem ind_le (b : Prop) : ind b ≤ 1 := by unfold ind; split <;> norm_num

end GN01BoundedBend
end
end

/-! ## Model -/
section
/-! Finite hypotheses for the intersection argument. All quantifiers are finite-order. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

variable {U P Q : Type} [Fintype U] [Fintype P] [Fintype Q]

def tiny (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem tiny_pos (N : ℕ) : 0 < tiny N := by unfold tiny; positivity

theorem tiny_anti {n m : ℕ} (h : n ≤ m) : tiny m ≤ tiny n := by
  unfold tiny
  gcongr

theorem tiny_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, tiny n ≤ ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds he))

theorem growth_one {C : ℕ} (h : 1 ≤ C) (j : ℕ) : 1 ≤ growth C j := by
  have hc : (1:ℝ) ≤ C := by exact_mod_cast h
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc (by simp))

/-- No assumptions on the hidden sample space other than the listed finite bounds. -/
structure Side (m : Mask U) (a : P → U → ℝ) (C N : ℕ) : Prop where
  pos : 1 ≤ C
  nn : ∀ p x, 0 ≤ a p x
  bound : ∀ p, mass (a p) ≤ C
  two : ∀ j, 1 ≤ j → j ≤ N → sq (sepK m a (fun _ => True) j) ≤ growth C j
  four : ∀ j, 1 ≤ j → j ≤ N →
    (𝔼 x, (sepK m a (fun _ => True) j x)^4) ≤ growth C j
  bad : ∀ j, 1 ≤ j → j ≤ N → loss m a j ≤ tiny N

def pairAvg (v : P → Q → ℝ) : ℝ := 𝔼 p, 𝔼 q, v p q

def rectAvg (E : P → Prop) (F : Q → Prop) (v : P → Q → ℝ) : ℝ :=
  pairAvg fun p q => ind (E p) * ind (F q) * v p q

structure Joint (m : Mask U) (a : P → U → ℝ) (b : Q → U → ℝ)
    (z : P → Q → ℕ) (C N : ℕ) : Prop where
  left : Side m a C N
  right : Side m b C N
  pair : ∀ j, 1 ≤ j → j ≤ N → ∀ (E : P → Prop) (F : Q → Prop),
    |rectAvg E F (fun p q => ((z p q).descFactorial j : ℝ)) -
      ip (sepK m a E j) (sepK m b F j)| ≤ tiny N

variable {m : Mask U} {a : P → U → ℝ} {b : Q → U → ℝ} {z : P → Q → ℕ}
  {C N : ℕ}

theorem Side.weaken (h : Side m a C N) {n : ℕ} (hn : n ≤ N) : Side m a C n where
  pos := h.pos
  nn := h.nn
  bound := h.bound
  two j hj hjn := h.two j hj (hjn.trans hn)
  four j hj hjn := h.four j hj (hjn.trans hn)
  bad j hj hjn := (h.bad j hj (hjn.trans hn)).trans (tiny_anti hn)

theorem Joint.weaken (h : Joint m a b z C N) {n : ℕ} (hn : n ≤ N) :
    Joint m a b z C n where
  left := h.left.weaken hn
  right := h.right.weaken hn
  pair j hj hjn E F := (h.pair j hj (hjn.trans hn) E F).trans (tiny_anti hn)

theorem Side.full_nn (h : Side m a C N) (E : P → Prop) (j : ℕ) (x : Vec U j) :
    0 ≤ fullK a E j x := by
  exact expect_nonneg fun p _ => mul_nonneg (ind_nonneg _) (prod_nonneg fun i _ => h.nn p _)

theorem Side.sep_nn (h : Side m a C N) (E : P → Prop) (j : ℕ) (x : Vec U j) :
    0 ≤ sepK m a E j x := mul_nonneg (ind_nonneg _) (h.full_nn E j x)

theorem Side.full_mono (h : Side m a C N) (E : P → Prop) (j : ℕ) (x : Vec U j) :
    fullK a E j x ≤ fullK a (fun _ => True) j x := by
  apply expect_le_expect
  intro p _
  exact mul_le_mul_of_nonneg_right (by rw [ind_true]; exact ind_le _)
    (prod_nonneg fun i _ => h.nn p _)

theorem Side.sep_mono (h : Side m a C N) (E : P → Prop) (j : ℕ) (x : Vec U j) :
    sepK m a E j x ≤ sepK m a (fun _ => True) j x :=
  mul_le_mul_of_nonneg_left (h.full_mono E j x) (ind_nonneg _)

theorem Side.sep_le (h : Side m a C N) (E : P → Prop) (j : ℕ) (x : Vec U j) :
    sepK m a E j x ≤ fullK a E j x :=
  mul_le_of_le_one_left (h.full_nn E j x) (ind_le _)

theorem Side.loss_le (h : Side m a C N) (E : P → Prop) {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ N) :
    mass (fullK a E j - sepK m a E j) ≤ tiny N := by
  refine le_trans ?_ (h.bad j hj hn)
  apply expect_le_expect
  intro x _
  simp only [Pi.sub_apply, sepK, ← one_sub_mul]
  exact mul_le_mul_of_nonneg_left (h.full_mono E j x) (sub_nonneg.mpr (ind_le _))

theorem Side.sep_sq (h : Side m a C N) (E : P → Prop) {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ N) :
    sq (sepK m a E j) ≤ growth C j := by
  refine le_trans ?_ (h.two j hj hn)
  exact expect_le_expect fun x _ => pow_le_pow_left₀ (h.sep_nn E j x) (h.sep_mono E j x) 2

theorem Side.sep_four (h : Side m a C N) (E : P → Prop) {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ N) :
    (𝔼 x, (sepK m a E j x)^4) ≤ growth C j := by
  refine le_trans ?_ (h.four j hj hn)
  exact expect_le_expect fun x _ => pow_le_pow_left₀ (h.sep_nn E j x) (h.sep_mono E j x) 4

end GN01BoundedBend
end
end

/-! ## PrimeModel -/
section
/-! An integer scale. The width is exactly the largest possible frozen width
for two endpoints strictly below the cutoff. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

def topX (n : ℕ) : ℕ := 2^(64*n)
def lowX (n : ℕ) : ℕ := 2^(32*n)
def width (n : ℕ) : ℕ := (64*n)^3
def sizeK (n : ℕ) : ℝ := 3 * (width n : ℝ)
abbrev Universe (n : ℕ) := Lab (width n)

def sepMask (n : ℕ) : Mask (Universe n) := fun _ u => Sep u

def primeAt (p : ℕ) (a : ℤ) : Prop := Nat.Prime ((p:ℤ) + a).toNat

def primeAll (p : ℕ) (b : Finset ℤ) : Prop := ∀ a ∈ b, primeAt p a

def hits {H : ℕ} (right : Bool) (p : ℕ) (x : Lab H) : Prop :=
  ∀ i, primeAt p (shift right x i)

def ok (n : ℕ) (right : Bool) (p : ℕ) (x : Universe n) : Prop :=
  Regular x ∧ hits right p x

def labels (n : ℕ) (right : Bool) (p : ℕ) : Finset (Universe n) :=
  univ.filter (ok n right p)

def values (n : ℕ) (right : Bool) (p : ℕ) (x : Universe n) : ℝ :=
  sizeK n * ind (ok n right p x)

def weights (n : ℕ) (right : Bool) (A : Finset ℕ) (p : ↥A) : Universe n → ℝ :=
  values n right p.val

def overlap (n : ℕ) (A B : Finset ℕ) (p : ↥A) (q : ↥B) : ℕ :=
  (labels n false p.val ∩ labels n true q.val).card

def fringe (n p q : ℕ) : Prop :=
  ∃ x : Universe n, Legal x ∧ ¬Regular x ∧ hits false p x ∧ hits true q x

structure Pool (n d : ℕ) (A : Finset ℕ) : Prop where
  lo : ∀ p ∈ A, lowX n < p
  hi : ∀ p ∈ A, p < topX n
  prime : ∀ p ∈ A, Nat.Prime p
  many : topX n ≤ d * n * A.card

def freq (A : Finset ℕ) (b : Finset ℤ) : ℝ :=
  𝔼 p : ↥A, ind (primeAll p.val b)

theorem topX_pos (n : ℕ) : 0 < topX n := by unfold topX; positivity
theorem width_pos {n : ℕ} (hn : 0 < n) : 0 < width n := by unfold width; positivity
theorem sizeK_pos {n : ℕ} (hn : 0 < n) : 0 < sizeK n := by
  have := width_pos hn
  unfold sizeK
  positivity

theorem Pool.nonempty {n d : ℕ} {A : Finset ℕ} (h : Pool n d A) : A.Nonempty := by
  have hp := h.many
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, mul_zero] at hp
  exact (topX_pos n).not_ge hp

theorem Pool.mono {n d e : ℕ} {A : Finset ℕ} (h : Pool n d A) (he : d ≤ e) :
    Pool n e A := ⟨h.lo,h.hi,h.prime,h.many.trans (by gcongr)⟩

theorem card_universe (n : ℕ) : (Fintype.card (Universe n) : ℝ) = sizeK n ^ 2 := by
  simp [Universe, Lab, Fintype.card_prod, sizeK]
  ring

end GN01BoundedBend
end
end
