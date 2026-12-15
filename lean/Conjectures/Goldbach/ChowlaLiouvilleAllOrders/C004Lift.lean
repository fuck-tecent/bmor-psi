import Mathlib

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Lift.Basic
/-! # Arithmetic of scalar frequencies and coprime lifts -/

noncomputable section

namespace Chowla.Lift

/-- A bound for the distance of a real representative to zero in ℝ/ℤ. -/
def Near (x ε : ℝ) : Prop := ∃ n : ℤ, |x - n| ≤ ε

namespace Near

variable {x y ε η : ℝ}

theorem of_abs (h : |x| ≤ ε) : Near x ε :=
  ⟨0, by simpa using h⟩

theorem of_eq (k : ℤ) (h : x = k) : Near x 0 :=
  ⟨k, by simp [h]⟩

theorem nonneg (h : Near x ε) : 0 ≤ ε := by
  obtain ⟨_, he⟩ := h
  exact (abs_nonneg _).trans he

theorem mono (h : Near x ε) (he : ε ≤ η) : Near x η := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans he⟩

theorem neg (h : Near x ε) : Near (-x) ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
  exact hk

theorem add (h : Near x ε) (h' : Near y η) : Near (x + y) (ε + η) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  refine ⟨k + l, ?_⟩
  rw [Int.cast_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hk hl)

theorem sub (h : Near x ε) (h' : Near y η) : Near (x - y) (ε + η) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem nat_mul (h : Near x ε) (m : ℕ) : Near (m * x) (m * ε) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨m * k, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

theorem pow_mul (h : Near x ε) (m d : ℕ) : Near ((m : ℝ)^d * x) ((m : ℝ)^d * ε) := by
  simpa only [Nat.cast_pow] using h.nat_mul (m ^ d)

theorem exact_iff : Near x 0 ↔ ∃ k : ℤ, x = k := by
  simp [Near, sub_eq_zero]

theorem int_eq_of_abs_lt {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := by
  rw [← Int.cast_abs] at h
  have : |k| < 1 := by exact_mod_cast h
  have := abs_lt.mp this
  omega

/-- Two accurate congruences with coprime multipliers fix one branch. -/
theorem coprime {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    (h : Near (m * x) ε) (h' : Near (n * x) η)
    (hsmall : n * ε + m * η < 1) : Near x (ε / m) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  have he : (n : ℤ) * k - (m : ℤ) * l = 0 := by
    apply int_eq_of_abs_lt
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [show (n : ℝ) * k - m * l =
      n * (k - m * x) + m * (n * x - l) by ring]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) hsmall
    rw [abs_mul (n : ℝ), abs_mul (m : ℝ), abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), abs_sub_comm (k : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have hbez : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  let j := m.gcdA n * k + m.gcdB n * l
  have hmk : (m : ℤ) * j = k := by
    dsimp [j]
    linear_combination k * hbez - m.gcdB n * he
  refine ⟨j, ?_⟩
  rw [← hmk, Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at hk
  exact (le_div_iff₀' (by positivity : 0 < (m : ℝ))).mpr hk

end Near
end Chowla.Lift
end

-- Chowla.Lift.Graph
/-! # Labelled edges and fresh choices of prime pairs -/

noncomputable section

namespace Chowla.Lift

open Finset

abbrev Edges (α : Type*) := α → α → Finset (ℕ × ℕ)
abbrev State (α : Type*) := α × ℕ × ℕ

variable {α : Type*} [DecidableEq α]

/-- The labelled triples adjacent to x, keeping only endpoints in V. -/
def row (E : Edges α) (V : Finset α) (x : α) : Finset (State α) :=
  V.biUnion (fun y => (E x y).image (fun t => (y, t)))

variable {E : Edges α} {V : Finset α} {x y : α} {p q : ℕ}

@[simp] theorem mem_row : (y,p,q) ∈ row E V x ↔ y ∈ V ∧ (p,q) ∈ E x y := by
  simp [row]

theorem row_card (E : Edges α) (V : Finset α) (x : α) :
    (row E V x).card = ∑ y ∈ V, (E x y).card := by
  rw [row, card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ (Prod.mk_right_injective _)
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro z hi hj
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    obtain ⟨v, _, he⟩ := mem_image.mp hj
    exact hij (congrArg Prod.fst he.symm)

/-- Both projections from an edge of fixed label are injective. -/
structure Labelling (E : Edges α) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime
  labels : ∀ {x y p q}, (p,q) ∈ E x y → p ∈ P ∧ q ∈ P
  target : ∀ {x y z p q}, (p,q) ∈ E x y → (p,q) ∈ E x z → y = z
  source : ∀ {x y z p q}, (p,q) ∈ E x y → (p,q) ∈ E z y → x = z

variable {P : Finset ℕ}

omit [DecidableEq α] in
theorem Labelling.of_location {X : α → ℝ} {Q : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : 0 < Q) (hband : ∀ p ∈ P, Q ≤ p)
    (hsep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|)
    (hl : ∀ {x y p q}, (p,q) ∈ E x y → p ∈ P ∧ q ∈ P)
    (he : ∀ {x y p q}, (p,q) ∈ E x y → |p * X x - q * X y| ≤ Q / 10) :
    Labelling E P := by
  refine ⟨hP, hl, ?_, ?_⟩
  · intro x y z p q hxy hxz
    by_contra hyz
    have hle : Q ≤ |q * X y - q * X z| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (hband _ (hl hxy).2).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (hsep y z hyz))
    have h1 := he hxy
    rw [abs_sub_comm] at h1
    linarith [abs_sub_le (q * X y) (p * X x) (q * X z), he hxz]
  · intro x y z p q hxy hzy
    by_contra hxz
    have hle : Q ≤ |p * X x - p * X z| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (hband _ (hl hxy).1).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (hsep x z hxz))
    have h2 := he hzy
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le (p * X x) (q * X y) (p * X z), he hxy]

theorem Labelling.row_inj (h : Labelling E P) (V : Finset α) (x : α) :
    Set.InjOn Prod.snd (↑(row E V x) : Set (State α)) := by
  rintro ⟨y, p, q⟩ ha ⟨z, p', q'⟩ hb he
  change (p,q) = (p',q') at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [h.target (mem_row.mp ha).2 (mem_row.mp hb).2]

theorem Labelling.row_le (h : Labelling E P) (V : Finset α) (x : α) :
    (row E V x).card ≤ P.card ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn Prod.snd _ (h.row_inj V x)
  rintro ⟨y,p,q⟩ hy
  exact mem_product.mpr (h.labels (mem_row.mp hy).2)

/-- A single coordinate can be excluded at a cost of at most one row label per
value of the other coordinate. -/
theorem Labelling.delete_cost (h : Labelling E P) (V : Finset α) (x : α)
    (A B : Finset ℕ) (diag : Bool)
    (s : Finset (State α)) (hsub : s ⊆ row E V x)
    (hbad : ∀ z ∈ s, z.2.1 ∈ A ∨ z.2.2 ∈ B ∨ (diag = true ∧ z.2.1 = z.2.2)) :
    s.card ≤ (A.card + B.card + diag.toNat) * P.card := by
  let D := if diag then P.image (fun p => (p,p)) else ∅
  have hD : D.card ≤ diag.toNat * P.card := by
    cases diag <;> simp [D, card_image_le]
  have hle : s.card ≤ ((A ×ˢ P) ∪ (P ×ˢ B) ∪ D).card := by
    apply card_le_card_of_injOn Prod.snd _ ((h.row_inj V x).mono hsub)
    rintro ⟨y,p,q⟩ hy
    obtain ⟨hp,hq⟩ := h.labels (mem_row.mp (hsub hy)).2
    rcases hbad _ hy with ha | hb | ⟨hd, he⟩
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨ha,hq⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hp,hb⟩))
    · change p = q at he
      subst q
      apply mem_union_right
      simp [D, hd, hp]
  apply hle.trans
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hD).trans ?_)
  rw [card_product, card_product]
  exact le_of_eq (by ring)

end Chowla.Lift
end

-- Chowla.Lift.Median
/-! # Median concentration from a four-step reachability bound -/

noncomputable section

namespace Chowla.Lift

open Finset

variable {α : Type*} {U V : Finset α} {E : Edges α} {τ : ℝ}

/-- A labelled step whose endpoints are both in the specified graph. -/
def Link (E : Edges α) (V : Finset α) (x y : α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ (E x y).Nonempty

/-- The part of the four-step lemma used at the last scale. Here τ is measured
in vertices, before dividing by the ambient length. -/
def Reaches (E : Edges α) (V U : Finset α) (τ : ℝ) : Prop :=
  ∀ S ⊆ U, ∀ T ⊆ U, τ ≤ S.card → τ ≤ T.card →
    ∃ x ∈ S, ∃ a b c y, y ∈ T ∧ Link E V x a ∧ Link E V a b ∧
      Link E V b c ∧ Link E V c y

/-- A weak median, allowing either strict tail to have tied boundary values. -/
theorem median (f : α → ℝ) (hτ : 0 < τ) (hU : 2 * τ ≤ U.card) :
    ∃ u : ℝ, τ ≤ ((U.filter (fun x => f x ≤ u)).card : ℝ) ∧
      τ ≤ ((U.filter (fun x => u ≤ f x)).card : ℝ) := by
  classical
  let L (u : ℝ) := U.filter fun x => f x ≤ u
  let A := U.filter fun x => τ ≤ ((L (f x)).card : ℝ)
  have hu0 : (0 : ℝ) < U.card := by linarith
  obtain ⟨m,hm,hmax⟩ := exists_max_image U f (card_pos.mp (by exact_mod_cast hu0))
  have hlm : L (f m) = U := filter_true_of_mem hmax
  have hA : A.Nonempty := ⟨m, mem_filter.mpr ⟨hm, by rw [hlm]; linarith⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image A f hA
  refine ⟨f x,(mem_filter.mp hx).2,?_⟩
  let B := U.filter fun y => f y < f x
  have hb : (B.card : ℝ) < τ := by
    by_contra! hle
    have hc : 0 < B.card := by exact_mod_cast hτ.trans_le hle
    obtain ⟨y,hy,hmy⟩ := exists_max_image B f (card_pos.mp hc)
    have hsub : B ⊆ L (f y) := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1,hmy _ hz⟩
    have hya : y ∈ A := mem_filter.mpr
      ⟨(mem_filter.mp hy).1, hle.trans (Nat.cast_le.mpr (card_le_card hsub))⟩
    exact (mem_filter.mp hy).2.not_ge (hmin _ hya)
  let C := U.filter fun y => f x ≤ f y
  have hsub : U ⊆ B ∪ C := by
    intro y hy
    rcases lt_or_ge (f y) (f x) with hl | hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,hl⟩)
  have hc : (U.card : ℝ) ≤ B.card + (C.card : ℝ) :=
    by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change τ ≤ (C.card : ℝ)
  linarith

/-- A one-step inequality for either sign of a displacement from the center. -/
def Propagates (E : Edges α) (V : Finset α) (f : α → ℝ) (u : ℝ)
    (r : ℕ → ℝ) : Prop :=
  ∀ ⦃x y⦄, Link E V x y → ∀ s : ℝ, |s| = 1 → ∀ i : ℕ,
    s * (f x - u) ≤ r i → s * (f y - u) ≤ r (i+1)

theorem Reaches.tail_bound (h : Reaches E V U τ) {f : α → ℝ} {u s : ℝ} {r : ℕ → ℝ}
    (hp : Propagates E V f u r) (hr : 0 ≤ r 0) (hs : |s| = 1)
    (hS : τ ≤ ((U.filter fun x => s * (f x - u) ≤ 0).card : ℝ)) :
    ((U.filter fun y => r 4 < s * (f y - u)).card : ℝ) < τ := by
  by_contra! ht
  obtain ⟨x,hx,a,b,c,y,hy,h1,h2,h3,h4⟩ :=
    h _ (filter_subset _ _) _ (filter_subset _ _) hS ht
  have ha := hp h1 s hs 0 ((mem_filter.mp hx).2.trans hr)
  have hb := hp h2 s hs 1 ha
  have hc := hp h3 s hs 2 hb
  exact (mem_filter.mp hy).2.not_ge (hp h4 s hs 3 hc)

theorem Reaches.concentrate [DecidableEq α] (h : Reaches E V U τ) {f : α → ℝ}
    {r : ℝ → ℕ → ℝ} (hp : ∀ u, Propagates E V f u (r u))
    (hr : ∀ u, 0 ≤ r u 0) (hτ : 0 < τ) (hU : 2 * τ ≤ U.card) :
    ∃ u : ℝ, (U.card : ℝ) - 2*τ ≤ ((U.filter fun x => |f x - u| ≤ r u 4).card : ℝ) := by
  obtain ⟨u,hl,hh⟩ := median f hτ hU
  let A := U.filter fun x => r u 4 < 1 * (f x - u)
  let B := U.filter fun x => r u 4 < (-1) * (f x - u)
  let S := U.filter fun x => |f x - u| ≤ r u 4
  have ha : (A.card : ℝ) < τ := h.tail_bound (hp u) (hr u) (s := 1) (by norm_num)
    (by simpa [sub_nonpos] using hl)
  have hb : (B.card : ℝ) < τ := h.tail_bound (hp u) (hr u) (s := -1) (by norm_num)
    (by simpa [sub_nonpos] using hh)
  have hsub : U ⊆ S ∪ (A ∪ B) := by
    intro x hx
    by_cases hab : |f x - u| ≤ r u 4
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hab⟩)
    rw [abs_le] at hab
    push Not at hab
    apply mem_union_right
    rcases le_or_gt (-(r u 4)) (f x - u) with hle | hlt
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, by simpa using hab hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, by linarith⟩)
  have hc : (U.card : ℝ) ≤ S.card + (A.card + (B.card : ℝ)) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  exact ⟨u,by change (U.card : ℝ) - 2*τ ≤ (S.card : ℝ); linarith⟩

end Chowla.Lift
end

-- Chowla.Lift.Arithmetic
/-! # Closing a scalar frequency loop -/

noncomputable section

namespace Chowla.Lift

namespace Near
variable {x ε : ℝ}

/-- Small displacement forces an exact congruence for a rational point. -/
theorem exact_of_denom {b : ℕ} (hb : 0 < b) (hx : Near (b * x) 0)
    (h : Near x ε) (hsmall : b * ε < 1) : Near x 0 := by
  obtain ⟨j, hj⟩ := exact_iff.mp hx
  obtain ⟨k, hk⟩ := h
  have eq : j - (b : ℤ) * k = 0 := by
    apply int_eq_of_abs_lt
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hj, ← mul_sub,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans_lt hsmall
  apply of_eq k
  rw [sub_eq_zero.mp eq, Int.cast_mul, Int.cast_natCast] at hj
  exact mul_left_cancel₀ (by positivity : (b : ℝ) ≠ 0) hj

theorem abs_le_of_small (h : Near x ε) (hsmall : |x| + ε < 1) : |x| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  have eq : k = 0 := by
    apply int_eq_of_abs_lt
    calc
      |(k : ℝ)| = |x + ((k : ℝ) - x)| := by congr 1; ring
      _ ≤ |x| + |(k : ℝ) - x| := abs_add_le _ _
      _ ≤ |x| + ε := by rw [abs_sub_comm]; exact add_le_add le_rfl hk
      _ < 1 := hsmall
  simpa [eq] using hk

/-- Rational approximation from a single nonzero return to the origin. -/
theorem approx {m : ℕ} (hm : 0 < m) (h : Near (m * x) ε) :
    ∃ a : ℚ, a.den ≤ m ∧ |x - a| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Rat.divInt k m, Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp
    (Rat.den_dvd k m)), ?_⟩
  rw [Rat.cast_divInt, Int.cast_natCast]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (abs_nonneg _) hm1).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    ← abs_mul, mul_sub, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    mul_div_cancel₀ _ (by positivity)]
  exact hk

theorem rat_den (a : ℚ) : (a.den : ℝ) * a = a.num := by
  have hd := a.den_pos
  rw [Rat.cast_def, mul_div_cancel₀ _ (by positivity)]

/-- The two components of a small displacement decouple after clearing denominators. -/
theorem split {a b : ℚ} {m n : ℕ} {y D : ℝ}
    (h : Near (m * x - n * y) ε)
    (hxy : |m * (x - a) - n * (y - b)| ≤ D)
    (hsmall : (a.den : ℝ) * b.den * (ε + D) < 1) :
    Near (m * (a : ℝ) - n * (b : ℝ)) 0 ∧ |m * (x - a) - n * (y - b)| ≤ ε := by
  let z : ℝ := m * (a : ℝ) - n * (b : ℝ)
  have hd1 : (1 : ℝ) ≤ a.den * (b.den : ℝ) := by
    exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  have hz : Near z 0 := by
    apply exact_of_denom (Nat.mul_pos a.den_pos b.den_pos) _ _ (ε := ε + D)
    · rw [Nat.cast_mul]
      exact hsmall
    · apply of_eq ((b.den : ℤ) * m * a.num - (a.den : ℤ) * n * b.num)
      push_cast
      simp only [← rat_den a, ← rat_den b, z]
      ring
    · have g := h.sub (of_abs hxy)
      convert g using 1
      dsimp [z]
      ring
  refine ⟨hz, ?_⟩
  have g : Near (m * (x - a) - n * (y - b)) ε := by
    have g := h.sub hz
    rw [add_zero] at g
    convert g using 1
    dsimp [z]
    ring
  apply g.abs_le_of_small
  have hD := (abs_nonneg _).trans hxy
  have hE := h.nonneg
  linarith [le_mul_of_one_le_left (add_nonneg hE hD) hd1]

/-- The denominator at one end of a rational edge divides the other denominator
when its own multiplier is coprime to it. -/
theorem den_dvd {a b : ℚ} {m n : ℕ}
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) (hm : m.Coprime a.den) :
    a.den ∣ b.den := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have hdiv : (a.den : ℤ) ∣ (m : ℤ) * a.num * b.den := by
    refine ⟨k * b.den + n * b.num, ?_⟩
    suffices hh : (m : ℝ) * a.num * b.den =
        (a.den : ℝ) * (k * b.den + n * (b.num : ℝ)) by exact_mod_cast hh
    rw [← rat_den a, ← rat_den b]
    linear_combination (a.den : ℝ) * b.den * hk
  apply (hm.mul_left a.reduced).symm.dvd_of_dvd_mul_left
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv

theorem num_unit (a : ℚ) : IsUnit (a.num : ZMod a.den) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact a.reduced.symm

/-- Integer congruence after the two denominators have been identified. -/
theorem numerator_eq {a b : ℚ} {m n t : ℕ} (ha : a.den = t) (hb : b.den = t)
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) :
    (b.num : ZMod t) * n = a.num * m := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have h1 := rat_den a
  have h2 := rat_den b
  rw [ha] at h1
  rw [hb] at h2
  have he : a.num * (m : ℤ) - b.num * n = (t : ℤ) * k := by
    suffices hh : (a.num : ℝ) * m - b.num * n = (t : ℝ) * k by exact_mod_cast hh
    rw [← h1, ← h2]
    linear_combination (t : ℝ) * hk
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub (b.num * n) (a.num * m) t).mpr ⟨k, he⟩
  push_cast at he'
  exact he'

end Near

end Chowla.Lift
end

-- Chowla.Lift.Fresh
/-! # Growth of states with coprime prime products -/

noncomputable section

namespace Chowla.Lift

open Finset

variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {P : Finset ℕ} {V : Finset α} {x y : α} {p q i : ℕ}

/-- A state reached in i steps records the endpoint and the products of the
first and second edge labels along the path. -/
structure Valid (V : Finset α) (i : ℕ) (u : State α) : Prop where
  vertex : u.1 ∈ V
  left_pos : 0 < u.2.1
  right_pos : 0 < u.2.2
  coprime : u.2.1.Coprime u.2.2
  left_size : u.2.1.primeFactors.card ≤ i
  right_size : u.2.2.primeFactors.card ≤ i

omit [DecidableEq α] in
theorem valid_initial (hx : x ∈ V) : Valid V 0 (x,1,1) := by
  constructor <;> simp [hx]

def fresh (E : Edges α) (V : Finset α) (u : State α) : Finset (State α) :=
  (row E V u.1).filter fun z =>
    z.2.1 ∉ u.2.2.primeFactors ∧ z.2.2 ∉ u.2.1.primeFactors ∧ z.2.1 ≠ z.2.2

@[simp] theorem mem_fresh {u : State α} :
    (y,p,q) ∈ fresh E V u ↔ y ∈ V ∧ (p,q) ∈ E u.1 y ∧
      p ∉ u.2.2.primeFactors ∧ q ∉ u.2.1.primeFactors ∧ p ≠ q := by
  simp [fresh, and_assoc]

def advance (u z : State α) : State α := (z.1, u.2.1 * z.2.1, u.2.2 * z.2.2)

theorem valid_advance (hE : Labelling E P) {u z : State α}
    (hu : Valid V i u) (hz : z ∈ fresh E V u) :
    Valid V (i + 1) (advance u z) := by
  obtain ⟨y,p,q⟩ := z
  obtain ⟨hy,he,hp,hq,hne⟩ := mem_fresh.mp hz
  obtain ⟨hp',hq'⟩ := hE.labels he
  have pp := hE.primes _ hp'
  have pq := hE.primes _ hq'
  have hpc : p.Coprime u.2.2 :=
    pp.coprime_iff_not_dvd.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨pp,h,hu.right_pos.ne'⟩)
  have hqc : q.Coprime u.2.1 :=
    pq.coprime_iff_not_dvd.mpr fun h => hq (Nat.mem_primeFactors.mpr ⟨pq,h,hu.left_pos.ne'⟩)
  refine ⟨hy, Nat.mul_pos hu.left_pos pp.pos, Nat.mul_pos hu.right_pos pq.pos,
    (hu.coprime.mul_right hqc.symm).mul_left (hpc.mul_right
      ((Nat.coprime_primes pp pq).mpr hne)), ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.primeFactors_mul hu.left_pos.ne' pp.ne_zero, pp.primeFactors]
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hu.left_size 1)
  · dsimp [advance]
    rw [Nat.primeFactors_mul hu.right_pos.ne' pq.ne_zero, pq.primeFactors]
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hu.right_size 1)

theorem fresh_card (hE : Labelling E P) {u : State α}
    (hu : Valid V i u) :
    (row E V u.1).card ≤ (fresh E V u).card + (i + i + 1) * P.card := by
  have hs : fresh E V u ⊆ row E V u.1 := filter_subset _ _
  have hc := hE.delete_cost V u.1 u.2.2.primeFactors u.2.1.primeFactors true
    (row E V u.1 \ fresh E V u) sdiff_subset (by
      intro z hz
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hz
      simpa [fresh, hr, Classical.or_iff_not_imp_left] using hn)
  rw [← card_sdiff_add_card_eq_card hs, Nat.add_comm]
  refine Nat.add_le_add_left ?_ _
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add hu.right_size hu.left_size) 1))

/-- We require only a power lower bound for the number of different states.
A last edge can be recovered from its two prime divisor labels. -/
def extensions (E : Edges α) (V : Finset α) (s : Finset (State α)) :=
  s.sigma fun u => fresh E V u

abbrev Ext (α : Type*) := (_u : State α) × State α

def endState (u : Ext α) : State α := advance u.1 u.2

theorem size_fibre (hE : Labelling E P) {s : Finset (State α)}
    (hs : ∀ u ∈ s, Valid V i u) (t : State α)
    (ht : t ∈ (extensions E V s).image endState) :
    ((extensions E V s).filter (fun z => endState z = t)).card ≤ (i + 1)^2 := by
  have ht' : Valid V (i + 1) t := by
    obtain ⟨⟨u,z⟩, h, rfl⟩ := mem_image.mp ht
    exact valid_advance hE (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2
  apply le_trans (b := (t.2.1.primeFactors ×ˢ t.2.2.primeFactors).card)
  · apply card_le_card_of_injOn (fun z : Ext α => z.2.2)
    · rintro ⟨u, y, p, q⟩ h
      obtain ⟨hm, ht⟩ := mem_filter.mp h
      have he := (mem_fresh.mp (mem_sigma.mp hm).2).2.1
      obtain ⟨hp,hq⟩ := hE.labels he
      subst t
      exact mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hE.primes p hp, dvd_mul_left _ _,ht'.left_pos.ne'⟩,
         Nat.mem_primeFactors.mpr ⟨hE.primes q hq, dvd_mul_left _ _,ht'.right_pos.ne'⟩⟩
    · rintro ⟨⟨x,a,b⟩, y,p,q⟩ h ⟨⟨x',a',b'⟩, y',p',q'⟩ h' heq
      change (p,q) = (p',q') at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨hm, ht⟩ := mem_filter.mp h
      obtain ⟨hm', ht''⟩ := mem_filter.mp h'
      have he : (p,q) ∈ E x y := (mem_fresh.mp (mem_sigma.mp hm).2).2.1
      have he' : (p,q) ∈ E x' y' := (mem_fresh.mp (mem_sigma.mp hm').2).2.1
      obtain ⟨hp,hq⟩ := hE.labels he
      have eq : (y,a*p,b*q) = (y',a'*p,b'*q) := ht.trans ht''.symm
      obtain ⟨rfl, hprod⟩ := Prod.mk.inj eq
      obtain ⟨ha,hb⟩ := Prod.mk.inj hprod
      have hxx := hE.source he he'
      have haa := Nat.eq_of_mul_eq_mul_right (hE.primes _ hp).pos ha
      have hbb := Nat.eq_of_mul_eq_mul_right (hE.primes _ hq).pos hb
      subst x' a' b'
      rfl
  · rw [card_product, sq]
    exact Nat.mul_le_mul ht'.left_size ht'.right_size

/-- The degree threshold suffices for a factor of N growth even after deleting
old labels and identifying all paths with the same endpoint and ratio. -/
def capacity (l N : ℕ) : ℕ := ((l + 1)^2 + (l + l + 1)) * N

theorem grow (hE : Labelling E P) {l : ℕ}
    (hdeg : ∀ x ∈ V, capacity l P.card ≤ (row E V x).card)
    {s : Finset (State α)} (hs : ∀ u ∈ s, Valid V i u) (hi : i ≤ l) :
    s.card * P.card ≤ ((extensions E V s).image endState).card := by
  have lower : (i + 1)^2 * (s.card * P.card) ≤ (extensions E V s).card := by
    rw [extensions, card_sigma, show (i+1)^2 * (s.card * P.card) =
      ∑ _u ∈ s, (i + 1)^2 * P.card by simp; ring]
    refine sum_le_sum ?_
    intro u hu
    have vu := hs u hu
    have hm : capacity i P.card ≤ capacity l P.card := by unfold capacity; gcongr
    have hb := hm.trans ((hdeg _ vu.vertex).trans (fresh_card hE vu))
    rw [capacity, add_mul] at hb
    exact Nat.le_of_add_le_add_right hb
  have upper := card_le_mul_card_image (extensions E V s) ((i+1)^2) (size_fibre hE hs)
  exact Nat.le_of_mul_le_mul_left (lower.trans upper) (by positivity)

omit [DecidableEq α] in
theorem collision {l : ℕ} (hsize : V.card < P.card ^ l)
    {s : Finset (State α)} (hs : ∀ u ∈ s, Valid V l u) (hle : P.card ^ l ≤ s.card) :
    ∃ u ∈ s, ∃ v ∈ s, u.1 = v.1 ∧ u.2.1 * v.2.2 ≠ v.2.1 * u.2.2 := by
  obtain ⟨u,hu,v,hv,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := Prod.fst) (hsize.trans_le hle) (fun z hz => (hs z hz).vertex)
  refine ⟨u,hu,v,hv,he,?_⟩
  intro eq
  have h1 := (hs u hu).coprime
  have h2 := (hs v hv).coprime
  have ha : u.2.1 = v.2.1 := Nat.dvd_antisymm
    (h1.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right u.2.1 v.2.2))
    (h2.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right v.2.1 u.2.2))
  rw [ha] at eq
  have hb := Nat.eq_of_mul_eq_mul_left (hs v hv).left_pos eq
  exact hne (Prod.ext he (Prod.ext ha hb.symm))

end Chowla.Lift
end

-- Chowla.Lift.Walk
/-! # Unequal-product loops and rational approximations at every vertex -/

noncomputable section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d i l : ℕ} {M ε : ℝ} {φ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {x : α}

/-- Congruences along the retained edge set. Real representatives of all
frequencies may be chosen independently. -/
def Phase (E : Edges α) (φ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    Near ((q : ℝ)^d * φ x - (p : ℝ)^d * φ y) ε

/-- Product bounds and the accumulated congruence of one path. -/
structure Record (V : Finset α) (φ : α → ℝ) (d : ℕ) (ε M : ℝ)
    (x : α) (i : ℕ) (u : State α) : Prop extends Valid V i u where
  first : (u.2.1 : ℝ)^d ≤ M^i
  second : (u.2.2 : ℝ)^d ≤ M^i
  phase : Near ((u.2.2 : ℝ)^d * φ x - (u.2.1 : ℝ)^d * φ u.1) (i * M^i * ε)

theorem record_initial (hx : x ∈ V) : Record V φ d ε M x 0 (x,1,1) := by
  refine ⟨valid_initial hx, ?_, ?_, Near.of_abs ?_⟩ <;> simp

section Finite
variable [DecidableEq α]

theorem record_advance (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    {u z : State α} (hu : Record V φ d ε M x i u) (hz : z ∈ fresh E V u) :
    Record V φ d ε M x (i+1) (advance u z) := by
  obtain ⟨y,p,q⟩ := z
  have he := (mem_fresh.mp hz).2.1
  obtain ⟨hp',hq'⟩ := hE.labels he
  have h1 := hp p hp'
  have h2 := hp q hq'
  have hM0 : 0 ≤ M := by linarith
  refine ⟨valid_advance hE hu.toValid hz, ?_, ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.first h1 (by positivity) (by positivity)
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.second h2 (by positivity) (by positivity)
  · have h := (hu.phase.pow_mul q d).add ((hφ he).pow_mul u.2.1 d)
    dsimp [advance]
    rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow]
    refine Near.mono ?_ ?_ (ε := (q : ℝ)^d * (i * M^i * ε) + (u.2.1 : ℝ)^d * ε)
    · convert h using 1
      ring
    · rw [Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        _ ≤ M * (i * M^i * ε) + M^i * (M * ε) := by
          exact add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
            (mul_le_mul hu.first (le_mul_of_one_le_left hε hM) hε (by positivity))
        _ = _ := by ring

theorem many_records (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hx : x ∈ V)
    (hi : i ≤ l) : ∃ s : Finset (State α), P.card^i ≤ s.card ∧
      ∀ u ∈ s, Record V φ d ε M x i u := by
  induction i with
  | zero =>
    refine ⟨{(x,1,1)}, by simp, ?_⟩
    simp only [mem_singleton, forall_eq]
    exact record_initial hx
  | succ i ih =>
    obtain ⟨s,hsize,hs⟩ := ih (by omega)
    refine ⟨(extensions E V s).image endState, ?_, ?_⟩
    · rw [pow_succ]
      exact (Nat.mul_le_mul_right _ hsize).trans
        (grow hE hdeg (fun u hu => (hs u hu).toValid) (by omega))
    · intro z hz
      obtain ⟨⟨u,t⟩,h,rfl⟩ := mem_image.mp hz
      exact record_advance hE hφ hε hM hp (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2

end Finite

theorem approx_diff {a b : ℕ} {x C : ℝ} (hab : a ≠ b)
    (ha : (a : ℝ) ≤ C) (hb : (b : ℝ) ≤ C)
    (h : Near (((a : ℝ) - b) * x) ε) :
    ∃ r : ℚ, (r.den : ℝ) ≤ C ∧ |x - r| ≤ ε := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h' : Near (((b-a : ℕ) : ℝ) * x) ε := by
      rw [Nat.cast_sub hlt.le]
      convert h.neg using 1
      ring
    obtain ⟨r,hr,hx⟩ := h'.approx (Nat.sub_pos_of_lt hlt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans hb, hx⟩
  · rw [← Nat.cast_sub hgt.le] at h
    obtain ⟨r,hr,hx⟩ := h.approx (Nat.sub_pos_of_lt hgt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans ha, hx⟩

theorem close_loop (hd : 0 < d) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {u v : State α} (hu : Record V φ d ε M x l u) (hv : Record V φ d ε M x l v)
    (he : u.1 = v.1) (hne : u.2.1 * v.2.2 ≠ v.2.1 * u.2.2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M^l)^2 ∧
      |φ x - r| ≤ 2 * l * (M^l)^2 * ε := by
  have hne' : (u.2.1 * v.2.2)^d ≠ (v.2.1 * u.2.2)^d :=
    fun h => hne ((pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hd.ne').mp h)
  apply approx_diff hne'
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hu.first hv.second (by positivity) (by positivity)
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hv.first hu.second (by positivity) (by positivity)
  · have h := (hv.phase.pow_mul u.2.1 d).sub (hu.phase.pow_mul v.2.1 d)
    rw [he] at h
    have hle : (u.2.1 : ℝ)^d * (l * M^l * ε) + (v.2.1 : ℝ)^d * (l * M^l * ε)
        ≤ 2 * l * (M^l)^2 * ε := by
      calc
        _ ≤ M^l * (l * M^l * ε) + M^l * (l * M^l * ε) :=
          (add_le_add) (mul_le_mul_of_nonneg_right hu.first (by positivity))
            (mul_le_mul_of_nonneg_right hv.first (by positivity))
        _ = _ := by ring
    convert h.mono hle using 1
    push_cast
    ring

/-- The unequal-product loop estimate. Counting states loses at most (i+1)^2
per step, without explicitly enumerating the (i!)^2 orderings of a pair of
products. -/
theorem rational_of_walks [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hx : x ∈ V) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M^l)^2 ∧
      |φ x - r| ≤ 2 * l * (M^l)^2 * ε := by
  obtain ⟨s,hn,hs⟩ := many_records hE hφ hε hM hp hdeg hx le_rfl
  obtain ⟨u,hu,v,hv,he,hne⟩ := collision hsize (fun z hz => (hs z hz).toValid) hn
  exact close_loop hd hε (by linarith) (hs _ hu) (hs _ hv) he hne

end Chowla.Lift
end

-- Chowla.Lift.Split
/-! # Exact and real edge relations on the last lift -/

noncomputable section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d l : ℕ} {M ε R : ℝ} {φ ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {a : α → ℚ}

/-- A rational solution of all the edge equations. -/
def ExactEdges (E : Edges α) (V : Finset α) (a : α → ℚ) (d : ℕ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    Near ((q : ℝ)^d * (a x : ℝ) - (p : ℝ)^d * (a y : ℝ)) 0

/-- The real error left after removing the rational solution. -/
def RealEdges (E : Edges α) (V : Finset α) (ρ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    |(q : ℝ)^d * ρ x - (p : ℝ)^d * ρ y| ≤ ε

theorem split_edges (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (ha : ∀ x ∈ V, ((a x).den : ℝ) ≤ R ∧ |φ x - (a x : ℝ)| ≤ 2 * l * R * ε)
    (hsmall : R^2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ExactEdges E V a d ∧ RealEdges E V (fun x => φ x - a x) d ε := by
  have both : ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
      Near ((q : ℝ)^d * (a x : ℝ) - (p : ℝ)^d * (a y : ℝ)) 0 ∧
      |(q : ℝ)^d * (φ x - a x) - (p : ℝ)^d * (φ y - a y)| ≤ ε := by
    intro x y hx hy p q he
    have hx' := ha _ hx
    have hy' := ha _ hy
    have hR := (Nat.cast_nonneg _).trans hx'.1
    obtain ⟨hp',hq'⟩ := hE.labels he
    have hφ' := hφ he
    rw [← Nat.cast_pow, ← Nat.cast_pow] at hφ' ⊢
    apply Near.split (D := 2 * M * (2 * l * R * ε)) hφ'
    · rw [Nat.cast_pow, Nat.cast_pow, two_mul, add_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)^d),
        abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)^d)]
      exact add_le_add (mul_le_mul (hp _ hq') hx'.2 (abs_nonneg _) hM)
        (mul_le_mul (hp _ hp') hy'.2 (abs_nonneg _) hM)
    · refine lt_of_le_of_lt ?_ hsmall
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hx'.1 hy'.1 (by positivity) hR) (by positivity)
  exact ⟨fun _ _ hx hy _ _ he => (both hx hy he).1, fun _ _ hx hy _ _ he => (both hx hy he).2⟩

/-- At a sufficiently high lift, the closed walks give a rational solution on
every retained vertex and the real residual has the original sharp error. -/
theorem decompose [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hR : (M^l)^2 ≤ R) (hsmall : R^2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ∃ (a : α → ℚ) (ρ : α → ℝ), (∀ x, φ x = (a x : ℝ) + ρ x) ∧
      (∀ x ∈ V, ((a x).den : ℝ) ≤ R) ∧ ExactEdges E V a d ∧ RealEdges E V ρ d ε := by
  have h : ∀ x, ∃ r : ℚ, x ∈ V → (r.den : ℝ) ≤ R ∧ |φ x - r| ≤ 2 * l * R * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨r,hr,hx'⟩ := rational_of_walks hE hφ hd hε hM hp hdeg hsize hx
      exact ⟨r,fun _ => ⟨hr.trans hR,hx'.trans (by gcongr)⟩⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose a ha using h
  exact ⟨a, fun x => φ x - a x, fun x => by ring, fun x hx => (ha x hx).1,
    split_edges hE hφ hε (zero_le_one.trans hM) hp ha hsmall⟩

theorem ExactEdges.transfer (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y)
    (hq : q.Coprime (a x).den) : (a x).den ∣ (a y).den := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh (hq.pow_left _)

theorem ExactEdges.edge_congr (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y)
    {b : ℕ} (ha : (a x).den = b) (hb : (a y).den = b) :
    ((a y).num : ZMod b) * (p : ZMod b)^d = (a x).num * (q : ZMod b)^d := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  simpa only [Nat.cast_pow] using Near.numerator_eq ha hb hh

end Chowla.Lift
end

-- Chowla.Lift.Transport
/-! # Transport of real residuals to a common center -/

noncomputable section

namespace Chowla.Lift

noncomputable section

variable {α : Type*} {d : ℕ} {Y Q D ε : ℝ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V U : Finset α}

/-- Geometric conditions on the vertices and the labelled edges. -/
structure Positions (E : Edges α) (X : α → ℝ) (P : Finset ℕ) (Y Q : ℝ) : Prop where
  hY : 1 ≤ Y
  hQ : 1 ≤ Q
  scale : ∀ x, Y ≤ X x ∧ X x ≤ 2 * Y
  sep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|
  primes : ∀ p ∈ P, Nat.Prime p
  band : ∀ p ∈ P, Q ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Q
  labels : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → p ∈ P ∧ q ∈ P
  loc : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → |p * X x - q * X y| ≤ Q / 10

theorem Positions.labelling (h : Positions E X P Y Q) : Labelling E P :=
  Labelling.of_location h.primes (zero_lt_one.trans_le h.hQ) (fun p hp => (h.band p hp).1)
    h.sep (fun he => h.labels he) (fun he => h.loc he)

theorem Positions.ypos (h : Positions E X P Y Q) : 0 < Y := zero_lt_one.trans_le h.hY
theorem Positions.qpos (h : Positions E X P Y Q) : 0 < Q := zero_lt_one.trans_le h.hQ

theorem Positions.xpos (h : Positions E X P Y Q) (x : α) : 0 < X x :=
  h.ypos.trans_le (h.scale x).1

def cost (d : ℕ) : ℝ := 2^d * (d + (1 : ℝ))

theorem cost_pos (d : ℕ) : 1 ≤ cost d := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem pow_le_cost (d : ℕ) : (2 : ℝ)^d ≤ cost d := by
  unfold cost
  exact le_mul_of_one_le_right (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

def weight (X ρ : α → ℝ) (Y : ℝ) (d : ℕ) (x : α) : ℝ := (X x / Y)^d * ρ x

def radius (d : ℕ) (Y D u : ℝ) (i : ℕ) : ℝ := (2 * cost d)^i * (D + |u| / Y)

theorem radius_nonneg (hY : 0 < Y) (hD : 0 ≤ D) (d : ℕ) (u : ℝ) (i : ℕ) :
    0 ≤ radius d Y D u i := by unfold radius cost; positivity

theorem radius_mono (hY : 0 < Y) (hD : 0 ≤ D) (d : ℕ) (u : ℝ)
    {i j : ℕ} (hij : i ≤ j) : radius d Y D u i ≤ radius d Y D u j := by
  unfold radius
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by linarith [cost_pos d]) hij

theorem Positions.ratio (h : Positions E X P Y Q) {x y : α} {p q : ℕ} (he : (p,q) ∈ E x y) :
    0 ≤ (q * X y) / (p * X x) ∧ |(q * X y) / (p * X x) - 1| ≤ 1 / Y := by
  have h1 := h.xpos x
  have h2 := h.xpos y
  have hQ := h.qpos
  have hY := h.ypos
  have hp := (h.band p (h.labels he).1).1
  have hp0 := hQ.trans_le hp
  refine ⟨by positivity,?_⟩
  rw [div_sub_one (by positivity : (p : ℝ) * X x ≠ 0), abs_div,
    abs_of_pos (by positivity : (0:ℝ) < p * X x), abs_sub_comm]
  rw [div_le_div_iff₀ (by positivity) hY, one_mul]
  exact mul_le_mul ((h.loc he).trans (by linarith)) (h.scale x).1 hY.le hp0.le

theorem ratio_power {r : ℝ} (hY : 1 ≤ Y) (hr0 : 0 ≤ r) (hr : |r - 1| ≤ 1/Y) (d : ℕ) :
    r^d ≤ cost d ∧ |r^d - 1| ≤ cost d / Y := by
  have hy := zero_lt_one.trans_le hY
  have hr2 : r ≤ 2 := by
    linarith [(abs_le.mp hr).2, one_div_le_one_div_of_le zero_lt_one hY]
  refine ⟨(pow_le_pow_left₀ hr0 hr2 d).trans (pow_le_cost _),?_⟩
  have h1 := abs_pow_sub_pow_le r 1 d
  rw [one_pow, abs_of_nonneg hr0, abs_one] at h1
  calc
    _ ≤ _ := h1
    _ ≤ (1/Y) * d * (2:ℝ)^d := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity)) _ (by positivity)
        (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (max_le hr2 (by norm_num)) _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
    _ ≤ cost d / Y := by
      rw [cost]
      field_simp
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]

/-- The first-order transport law, retaining the positive multiplier explicitly. -/
theorem Positions.edge_law (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) {x y : α} (hl : Link E V x y) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ cost d ∧ |m - 1| ≤ cost d / Y ∧
      |weight X ρ Y d y - m * weight X ρ Y d x| ≤ cost d * (ε / Q^d) := by
  obtain ⟨hx,hy,⟨p,q⟩,he⟩ := hl
  have hp := (h.band _ (h.labels he).1).1
  have hp0 := h.qpos.trans_le hp
  have hQ := h.qpos
  have hY := h.ypos
  have hx0 := h.xpos x
  have hy0 := h.xpos y
  have ⟨hr0,hr⟩ := h.ratio he
  have ⟨hm1,hm2⟩ := ratio_power h.hY hr0 hr d
  refine ⟨_, pow_nonneg hr0 d, hm1, hm2, ?_⟩
  have eq : weight X ρ Y d y - ((q * X y) / (p * X x))^d * weight X ρ Y d x =
      (X y / Y)^d * ((p : ℝ)^d * ρ y - (q : ℝ)^d * ρ x) / (p : ℝ)^d := by
    unfold weight
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    field_simp
  rw [eq, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (X y / Y)^d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)^d), abs_sub_comm, ← mul_div_assoc]
  apply div_le_div₀ (mul_nonneg (zero_le_one.trans (cost_pos d)) hε) _ (by positivity)
    (pow_le_pow_left₀ hQ.le hp _)
  refine mul_le_mul ?_ (hρ hx hy he) (abs_nonneg _) (zero_le_one.trans (cost_pos d))
  have h2 := (div_le_iff₀ hY).mpr (h.scale y).2
  exact (pow_le_pow_left₀ (by positivity) h2 d).trans (pow_le_cost _)

theorem Positions.propagates (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (u : ℝ) :
    Propagates E V (weight X ρ Y d) u (radius d Y (ε / Q^d) u) := by
  intro x y hl s hs i hi
  obtain ⟨m,hm0,hm,hm1,herr⟩ := h.edge_law hρ hε hl
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q^d := by positivity
  have hcost := zero_le_one.trans (cost_pos d)
  have h1 := mul_le_mul_of_nonneg_left hi hm0
  have h2 : s * (weight X ρ Y d y - m * weight X ρ Y d x) ≤ cost d * (ε / Q^d) := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hs, one_mul]
  have h3 : s * ((m-1) * u) ≤ cost d * (|u| / Y) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul, abs_mul, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right hm (radius_nonneg hY hD d u i)
  have hr := radius_mono hY hD d u (Nat.zero_le i)
  rw [radius, pow_zero, one_mul] at hr
  have h5 := mul_le_mul_of_nonneg_left hr hcost
  have hsuc : radius d Y (ε / Q^d) u (i+1) =
      2 * cost d * radius d Y (ε / Q^d) u i := by
    unfold radius
    rw [pow_succ']
    ring
  rw [hsuc]
  linarith only [h1,h2,h3,h4,h5]

end
end Chowla.Lift
end

-- Chowla.Lift.Packing
/-! # Packing bounds for separated and reciprocal positions -/

noncomputable section

namespace Chowla.Lift

open Finset
variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q B : ℝ} {X v : α → ℝ}

/-- At most 1+L separated points lie in an interval of diameter L. -/
theorem separated_count (S : Finset α) (X : α → ℝ)
    (hsep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|) (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |X x - X y| ≤ B) : (S.card : ℝ) ≤ B + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  obtain ⟨x,hx,hmin⟩ := exists_min_image S X hs
  let index := fun y => ⌊X y - X x⌋₊
  have hin : Set.MapsTo index (S : Set α) (range (⌊B⌋₊ + 1) : Set ℕ) := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono ((abs_le.mp (hdiam _ hy _ hx)).2)))
  have inj : Set.InjOn index (S : Set α) := by
    intro y hy z hz hidx
    by_contra hne
    have hy1 := Nat.floor_le (sub_nonneg.mpr (hmin y hy))
    have hz1 := Nat.floor_le (sub_nonneg.mpr (hmin z hz))
    have hy2 := Nat.lt_floor_add_one (X y - X x)
    have hz2 := Nat.lt_floor_add_one (X z - X x)
    dsimp [index] at hidx
    rw [hidx] at hy1 hy2
    exact (hsep y z hne).not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h := card_le_card_of_injOn _ hin inj
  rw [card_range] at h
  exact (Nat.cast_le.mpr h).trans (by push_cast; linarith [Nat.floor_le hB])

theorem Positions.card_bound (h : Positions E X P Y Q) (S : Finset α) :
    (S.card : ℝ) ≤ 2 * Y := by
  apply (separated_count S X h.sep h.ypos.le _).trans (by linarith [h.hY])
  intro x _ y _
  rw [abs_sub_le_iff]
  constructor <;> linarith [(h.scale x).1,(h.scale x).2,(h.scale y).1,(h.scale y).2]

theorem Positions.unit_bound (h : Positions E X P Y Q) (S : Finset α) (z : ℝ) :
    ((S.filter fun x => z ≤ X x ∧ X x ≤ z + 1).card : ℝ) ≤ 2 := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply separated_count _ X h.sep zero_le_one
  intro x hx y hy
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨_,h3,h4⟩ := mem_filter.mp hy
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem Positions.inverse_dist (h : Positions E X P Y Q) (x y : α) :
    |X x - X y| ≤ 4 * |Y^2 / X x - Y^2 / X y| := by
  have hx := h.xpos x
  have hy := h.xpos y
  have hY := h.ypos
  have eq : Y^2 / X x - Y^2 / X y = Y^2 / (X x * X y) * (X y - X x) := by
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < Y^2/(X x*X y)),
    abs_sub_comm (X y), ← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rw [← mul_div_assoc, one_le_div (by positivity)]
  exact (mul_le_mul (h.scale x).2 (h.scale y).2 hy.le (by positivity)).trans
    (le_of_eq (by ring))

theorem Positions.inverse_unit_bound (h : Positions E X P Y Q)
    (S : Finset α) (hB : 0 ≤ B) (hv : ∀ x ∈ S, |v x - Y^2 / X x| ≤ B) (z : ℝ) :
    ((S.filter fun x => z ≤ v x ∧ v x ≤ z + 1).card : ℝ) ≤ 4 * (2 * B + 1) + 1 := by
  apply separated_count _ X h.sep (by positivity)
  intro x hx y hy
  obtain ⟨hx,h1,h2⟩ := mem_filter.mp hx
  obtain ⟨hy,h3,h4⟩ := mem_filter.mp hy
  apply (h.inverse_dist x y).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  obtain ⟨hx1,hx2⟩ := abs_sub_le_iff.mp (hv x hx)
  obtain ⟨hy1,hy2⟩ := abs_sub_le_iff.mp (hv y hy)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Chowla.Lift
end

-- Chowla.Lift.Denominator
/-! # Bounding the largest rational denominator on the last graph -/

noncomputable section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d b : ℕ} {a : α → ℚ} {V : Finset α}
  {E : Edges α} {P : Finset ℕ} {R A t η Q : ℝ}

/-- Number of labelled edges, cast to the reals for the density estimates. -/
noncomputable def countEdges (E : Edges α) (S T : Finset α) : ℝ :=
  ((∑ x ∈ S, ∑ y ∈ T, (E x y).card : ℕ) : ℝ)

theorem count_rows [DecidableEq α] (E : Edges α) (S T : Finset α) :
    countEdges E S T = ∑ x ∈ S, ((row E T x).card : ℝ) := by
  simp only [countEdges, Nat.cast_sum, row_card]

/-- The upper bound used for the rational part of the last graph.
The constants in this formulation already absorb the local multiplicity
of the positions and an upper bound for the mass of the ambient vertex set. -/
def TwistedMix (E : Edges α) (V : Finset α) (P : Finset ℕ) (d : ℕ)
    (R η A : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R → ∀ S ⊆ V, ∀ (f : α → ZMod b) (E' : Edges α),
    (∀ i ∈ S, IsUnit (f i)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E' x y →
      (p,q) ∈ E x y ∧ p.Coprime b ∧ q.Coprime b ∧
      f y * (p : ZMod b)^d = f x * (q : ZMod b)^d) →
    countEdges E' S S ≤ (η + A / Real.sqrt b) * S.card * (P.card : ℝ)^2

def clean (E : Edges α) (b : ℕ) : Edges α :=
  fun x y => (E x y).filter (fun z => z.1.Coprime b ∧ z.2.Coprime b)

@[simp] theorem mem_clean {x y : α} {p q : ℕ} :
    (p,q) ∈ clean E b x y ↔ (p,q) ∈ E x y ∧ p.Coprime b ∧ q.Coprime b := by
  simp [clean]

theorem few_factors (hb : 0 < b) : 2^b.primeFactors.card ≤ b := by
  calc
    2^b.primeFactors.card = ∏ _ ∈ b.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ b.primeFactors, p :=
      prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ b := Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)

/-- Delete both prime labels dividing b. Each surviving row loses at most
twice the number of prime factors of b times the size of the prime set. -/
theorem clean_cost [DecidableEq α] (hE : Labelling E P) (hb : 0 < b) (x : α) :
    (row E V x).card ≤ (row (clean E b) V x).card +
      (b.primeFactors.card + b.primeFactors.card) * P.card := by
  have sub : row (clean E b) V x ⊆ row E V x := by
    rintro ⟨y,p,q⟩ hz
    exact mem_row.mpr ⟨(mem_row.mp hz).1, (mem_clean.mp (mem_row.mp hz).2).1⟩
  rw [← card_sdiff_add_card_eq_card sub, Nat.add_comm]
  apply Nat.add_le_add_left
  have h := hE.delete_cost V x b.primeFactors b.primeFactors false
    (row E V x \ row (clean E b) V x) sdiff_subset
  simp only [Bool.toNat_false, Nat.add_zero] at h
  refine h ?_
  rintro ⟨y,p,q⟩ hz
  obtain ⟨he,hn⟩ := mem_sdiff.mp hz
  obtain ⟨hy,hxy⟩ := mem_row.mp he
  obtain ⟨hp,hq⟩ := hE.labels hxy
  have pp := hE.primes _ hp
  have pq := hE.primes _ hq
  by_cases hpb : p ∣ b
  · exact .inl (Nat.mem_primeFactors.mpr ⟨pp,hpb,hb.ne'⟩)
  by_cases hqb : q ∣ b
  · exact .inr (.inl (Nat.mem_primeFactors.mpr ⟨pq,hqb,hb.ne'⟩))
  exact (hn (mem_row.mpr ⟨hy, mem_clean.mpr ⟨hxy,pp.coprime_iff_not_dvd.mpr hpb,
    pq.coprime_iff_not_dvd.mpr hqb⟩⟩)).elim

/-- All maximal denominator vertices form a closed set for the cleaned edges. -/
theorem row_max [DecidableEq α] (he : ExactEdges E V a d) (hb : ∀ y ∈ V, (a y).den ≤ b)
    {x : α} (hx : x ∈ V) (hxb : (a x).den = b) :
    row (clean E b) (V.filter fun y => (a y).den = b) x = row (clean E b) V x := by
  ext ⟨y,p,q⟩
  rw [mem_row, mem_row, mem_filter, mem_clean]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hy, hxy, hp, hq⟩
    have hd := he.transfer hx hy hxy (by rw [hxb]; exact hq)
    rw [hxb] at hd
    exact ⟨⟨hy, le_antisymm (hb y hy) (Nat.le_of_dvd (a y).den_pos hd)⟩,hxy,hp,hq⟩

theorem ExactEdges.max_bound [DecidableEq α]
    (h : ExactEdges E V a d) (hE : Labelling E P)
    (hv : V.Nonempty) (hp : 0 < P.card) (ht : 0 < t)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card)
    (hR : ∀ x ∈ V, ((a x).den : ℝ) ≤ R)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t/4) * P.card)
    (hmix : TwistedMix E V P d R η A) (hη : η ≤ t/4) :
    ∀ x ∈ V, ((a x).den : ℝ) ≤ (2*A/t)^2 := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image V (fun x => (a x).den) hv
  let b := (a x).den
  have hb : 0 < b := (a x).den_pos
  have hb' : (b : ℝ) ≤ R := hR x hx
  let S := V.filter fun y => (a y).den = b
  have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hm := hmix b hb hb' S (filter_subset _ _) (fun y => ((a y).num : ZMod b))
    (clean E b) (fun i hi => by
      have hden : (a i).den = b := (mem_filter.mp hi).2
      rw [← hden]
      exact Near.num_unit _)
    (by
      intro i hi j hj p q he
      obtain ⟨hi,hbi⟩ := mem_filter.mp hi
      obtain ⟨hj,hbj⟩ := mem_filter.mp hj
      obtain ⟨he,hp,hq⟩ := mem_clean.mp he
      exact ⟨he,hp,hq,h.edge_congr hi hj he hbi hbj⟩)
  have hl : 3*t/4 * (S.card : ℝ) * (P.card : ℝ)^2 ≤ countEdges (clean E b) S S := by
    rw [count_rows, mul_right_comm _ (S.card : ℝ), mul_comm _ (S.card : ℝ),
      ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro y hy
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    rw [show row (clean E b) S y = _ from row_max h hmax hy hby]
    have hc : ((row E V y).card : ℝ) ≤ (row (clean E b) V y).card +
        (b.primeFactors.card + (b.primeFactors.card : ℝ)) * P.card :=
      by exact_mod_cast clean_cost (V := V) hE hb y
    linarith [hdeg y hy, mul_le_mul_of_nonneg_right (hfac b hb hb') (Nat.cast_nonneg P.card)]
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hle := le_of_mul_le_mul_right
    (le_of_mul_le_mul_right (hl.trans hm) (by positivity)) hS'
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : Real.sqrt b ≤ 2 * A / t := by
    have h0 : t / 2 ≤ A / Real.sqrt b := by linarith
    have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hb0)).mp h0
    exact (le_div_iff₀ ht).mpr (by linarith)
  intro y hy
  have hsmall : ((a y).den : ℝ) ≤ b := Nat.cast_le.mpr (hmax y hy)
  exact hsmall.trans ((Real.sq_sqrt hb0.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2))

/-- Once all denominators are below the prime band, they agree along every edge. -/
theorem ExactEdges.equal_den (h : ExactEdges E V a d) (hE : Labelling E P)
    (hl : ∀ p ∈ P, Q ≤ (p : ℝ))
    (hsmall : ∀ x ∈ V, ((a x).den : ℝ) < Q)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y) :
    (a x).den = (a y).den := by
  have hcop : ∀ p ∈ P, ∀ x ∈ V, p.Coprime (a x).den := by
    intro p hp x hx
    apply (hE.primes p hp).coprime_iff_not_dvd.mpr
    intro hd
    exact (hsmall x hx).not_ge ((hl p hp).trans (Nat.cast_le.mpr
      (Nat.le_of_dvd (a x).den_pos hd)))
  obtain ⟨hp,hq⟩ := hE.labels he
  refine Nat.dvd_antisymm (h.transfer hx hy he (hcop q hq x hx)) ?_
  have hh := (h hx hy he).neg
  rw [neg_sub, ← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh ((hcop p hp y hy).pow_left _)

end Chowla.Lift
end

-- Chowla.Lift.Reciprocal
/-! # Reciprocal positions from a large real residual -/

noncomputable section

namespace Chowla.Lift

noncomputable section
variable {α : Type*} {Y Q u ε D A : ℝ} {d : ℕ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {x y : α}

/-- Inverting a positive power when one argument is bounded away from zero. -/
theorem inverse_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hd : 0 < d) :
    |a - b| ≤ |a^d - b^d| := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hb0 := zero_le_one.trans hb
  rw [pow_succ, pow_succ]
  have h1 := one_le_pow₀ hb (n := d)
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_trans ?_ (neg_le_abs _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]

theorem inverse_pow_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 1/4 ≤ b) (hd : 0 < d) :
    |a - b| ≤ 4^d * |a^d - b^d| := by
  have h := inverse_pow (by positivity : 0 ≤ 4*a) (by linarith : 1 ≤ 4*b) hd
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    mul_pow, mul_pow, ← mul_sub, abs_mul (4^d : ℝ), abs_of_pos (by positivity : 0 < (4:ℝ)^d)] at h
  linarith [abs_nonneg (a-b)]

def width (d : ℕ) : ℝ := 2 * (2 * cost d)^5

theorem width_pos (d : ℕ) : 0 < width d := by unfold width cost; positivity

/-- At large center, the relative error of the weighted residual
is on the scale of one unit of vertex separation. -/
theorem relative_error (hY : 0 < Y) (hu : Y * D < |u|) (hD : 0 ≤ D)
    {z : ℝ} (he : |z-u| ≤ radius d Y D u 5) :
    |z/u - 1| ≤ width d / Y := by
  have hu0 := (mul_nonneg hY.le hD).trans_lt hu
  have hune := abs_pos.mp hu0
  have hh : D ≤ |u|/Y := (le_div_iff₀' hY).mpr hu.le
  rw [div_sub_one hune, abs_div, div_le_iff₀ hu0]
  apply he.trans
  unfold radius width
  calc
    _ ≤ (2 * cost d)^5 * (|u|/Y + |u|/Y) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by unfold cost; positivity)
    _ = _ := by ring

/-- The d-th root is taken after dividing by the center. The two signs
of the center are treated identically. -/
def normalized (X ρ : α → ℝ) (Y u : ℝ) (d : ℕ) (x : α) : ℝ :=
  (Y / X x) * ((weight X ρ Y d x / u) ^ ((d:ℝ)⁻¹))

theorem Positions.normalized_facts (h : Positions E X P Y Q) (hd : 0 < d)
    (hlarge : 2 * width d ≤ Y)
    (herr : |weight X ρ Y d x / u - 1| ≤ width d / Y) :
    (normalized X ρ Y u d x)^d = ρ x/u ∧
    1/4 ≤ normalized X ρ Y u d x ∧ normalized X ρ Y u d x ≤ 2 ∧
    |Y * normalized X ρ Y u d x - Y^2 / X x| ≤ width d := by
  let a := weight X ρ Y d x / u
  let w := a ^ ((d:ℝ)⁻¹)
  have hY := h.ypos
  have hx := h.xpos x
  have hh : width d / Y ≤ 1/2 := (div_le_iff₀ hY).mpr (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp herr).1]
  have hw : 0 ≤ w := Real.rpow_nonneg ha _
  have hp : w^d = a := Real.rpow_inv_natCast_pow ha hd.ne'
  have hdist : |w-1| ≤ width d / Y := by
    have h1 := inverse_pow hw (le_refl 1) hd
    rw [hp,one_pow] at h1
    exact h1.trans herr
  have hw1 : 1/2 ≤ w := by linarith [(abs_le.mp hdist).1]
  have hw2 : w ≤ 2 := by linarith [(abs_le.mp hdist).2]
  have hr1 : 1/2 ≤ Y / X x := (le_div_iff₀ hx).mpr (by linarith [(h.scale x).2])
  have hr2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  change (Y / X x * w)^d = _ ∧ 1/4 ≤ Y / X x * w ∧ Y / X x * w ≤ 2 ∧
      |Y * (Y / X x * w) - Y^2 / X x| ≤ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow, hp]
    dsimp [a,weight]
    rw [div_pow, div_pow]
    field_simp
  · exact (by norm_num : (1:ℝ)/4 = 1/2*(1/2)).le.trans
      (mul_le_mul hr1 hw1 (by norm_num) (by positivity))
  · exact (mul_le_of_le_one_left hw hr2).trans hw2
  · rw [show Y * (Y / X x * w) - Y^2 / X x = Y * (Y / X x * (w-1)) by ring,
      abs_mul, abs_mul, abs_of_pos hY, abs_of_pos (by positivity : 0 < Y/X x)]
    exact (le_div_iff₀' hY).mp
      ((mul_le_of_le_one_left (abs_nonneg _) hr2).trans hdist)

/-- The edge is now read with the primes interchanged. -/
theorem Positions.normalized_edge (h : Positions E X P Y Q)
    {p q : ℕ} (he : (p,q) ∈ E x y) (hd : 0 < d)
    (hx : (normalized X ρ Y u d x)^d = ρ x/u)
    (hy : (normalized X ρ Y u d y)^d = ρ y/u)
    (hx1 : 1/4 ≤ normalized X ρ Y u d x) (hy1 : 1/4 ≤ normalized X ρ Y u d y)
    (hρ : |(q:ℝ)^d * ρ x - (p:ℝ)^d * ρ y| ≤ ε) :
    |q * (Y * normalized X ρ Y u d x) - p * (Y * normalized X ρ Y u d y)| ≤
      (4^d * Y * (ε/Q^d) / |u|) * Q := by
  let a := normalized X ρ Y u d x
  let b := normalized X ρ Y u d y
  have hY := h.ypos
  have hQ := h.qpos
  have hp := (h.band _ (h.labels he).1).1
  have hp1 := (one_le_div hQ).mpr hp
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb' : 1/4 ≤ p/Q * b := hy1.trans (le_mul_of_one_le_left hb hp1)
  have h1 := inverse_pow_quarter (by positivity : 0 ≤ q/Q * a) hb' hd
  have heq : (q/Q * a)^d - (p/Q * b)^d =
      ((q:ℝ)^d * ρ x - (p:ℝ)^d * ρ y) / Q^d / u := by
    rw [mul_pow, mul_pow, div_pow, div_pow, hx, hy]
    ring
  rw [heq, abs_div, abs_div, abs_of_pos (pow_pos hQ d)] at h1
  change |q * (Y * a) - p * (Y * b)| ≤ _
  rw [show q * (Y * a) - p * (Y * b) = Y * Q * (q/Q*a - p/Q*b) by
    field_simp, abs_mul, abs_of_pos (by positivity : 0 < Y*Q)]
  calc
    _ ≤ Y*Q * (4^d * (ε/Q^d/|u|)) := by
      exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
    _ = _ := by ring

end
end Chowla.Lift
end

-- Chowla.Lift.Core
/-! # A single denominator and a common residual on many edges -/

noncomputable section

namespace Chowla.Lift

open Finset
noncomputable section
variable {α : Type*} {d : ℕ} {Y Q ε τ B t : ℝ} {X ρ : α → ℝ}
  {a : α → ℚ} {E : Edges α} {P : Finset ℕ} {V U : Finset α}

theorem popular_denominator (a : α → ℚ) (S : Finset α) (hS : S.Nonempty)
    (hB : ∀ x ∈ S, ((a x).den : ℝ) ≤ B) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ∧ (S.card : ℝ) ≤
      B * ((S.filter fun x => (a x).den = b).card : ℝ) := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => (a x).den) hS
  let D := Icc 1 (a x).den
  let f := fun x => (a x).den
  have hmap : Set.MapsTo f (S : Set α) (D : Set ℕ) :=
    fun y hy => mem_Icc.mpr ⟨(a y).den_pos,hmax y hy⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image D (fun k => (S.filter fun y => f y = k).card)
    ⟨f x,hmap hx⟩
  have hcard : D.card = (a x).den := by simp [D, Nat.card_Icc]
  have hcount : S.card ≤ D.card * (S.filter fun y => f y = b).card := by
    rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hm
  rw [hcard] at hcount
  refine ⟨b,(mem_Icc.mp hb).1,(Nat.cast_le.mpr (mem_Icc.mp hb).2).trans (hB _ hx),?_⟩
  exact (Nat.cast_le.mpr hcount).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hB _ hx) (by positivity))

theorem abs_propagate {f : α → ℝ} {u : ℝ} {r : ℕ → ℝ} {x y : α} {i : ℕ}
    (hp : Propagates E V f u r) (he : Link E V x y)
    (hx : |f x - u| ≤ r i) : |f y - u| ≤ r (i+1) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have h3 := hp he 1 (by norm_num) i (by simpa using h2)
  have h4 := hp he (-1) (by norm_num) i (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An induced subgraph with many labelled edges, one denominator and one
residual center. The fifth step includes the neighbors of the selected vertices. -/
theorem common_core [DecidableEq α]
    (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε)
    (ha : ExactEdges E V a d) (hB : ∀ x ∈ V, ((a x).den : ℝ) ≤ B)
    (hb0 : 0 < B) (hbq : B < Q) (ht : 0 < t) (hτ : 0 < τ)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card) :
    ∃ (u : ℝ) (b : ℕ) (T : Finset α), 0 < b ∧ (b : ℝ) ≤ B ∧ T ⊆ V ∧
      (∀ x ∈ T, (a x).den = b ∧
        |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) ∧
      (t^2/B) * Y * (P.card : ℝ)^2 ≤ countEdges E T T := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q^d := by positivity
  obtain ⟨u,hcount⟩ := hreach.concentrate (h.propagates hρ hε)
    (fun u => radius_nonneg hY hD d u 0) hτ (by linarith [mul_pos ht hY])
  let S := U.filter fun x => |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 4
  have hS : t * Y ≤ (S.card : ℝ) := (by linarith : t*Y ≤ (U.card : ℝ) - 2*τ).trans hcount
  have hsV : S ⊆ V := (filter_subset _ _).trans hu
  have hs0 : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos ht hY).trans_le hS)
  obtain ⟨b,hb1,hb2,hb⟩ := popular_denominator a S hs0 (fun x hx => hB x (hsV hx))
  let R := S.filter fun x => (a x).den = b
  let T := V.filter fun x => (a x).den = b ∧
    |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5
  have hR : t*Y/B ≤ (R.card : ℝ) := (div_le_iff₀' hb0).mpr (hS.trans hb)
  have hrT : R ⊆ T := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsV hx,hb,(mem_filter.mp hx).2.trans
      (radius_mono hY hD _ _ (show 4 ≤ 5 by decide))⟩
  have hrow : ∀ x ∈ R, row E V x ⊆ row E T x := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rintro ⟨y,p,q⟩ hy
    obtain ⟨hy,he⟩ := mem_row.mp hy
    have hden := ha.equal_den h.labelling (fun p hp => (h.band p hp).1)
      (fun z hz => (hB z hz).trans_lt hbq) (hsV hx) hy he
    have hl : Link E V x y := ⟨hsV hx,hy,⟨(p,q),he⟩⟩
    exact mem_row.mpr ⟨mem_filter.mpr ⟨hy,hden.symm.trans hb,
      abs_propagate (h.propagates hρ hε u) hl (mem_filter.mp hx).2⟩,he⟩
  refine ⟨u,b,T,hb1,hb2,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
  calc
    _ = (t*Y/B) * (t * (P.card : ℝ)^2) := by ring
    _ ≤ R.card * (t * (P.card : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ countEdges E T T := by
      rw [count_rows, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum (s := R) (g := fun x => ((row E T x).card : ℝ)) fun x hx =>
        (hdeg x (hsV (mem_filter.mp hx).1)).trans (Nat.cast_le.mpr
          (card_le_card (hrow x hx)))).trans
          (sum_le_sum_of_subset_of_nonneg hrT (fun _ _ _ => by positivity))

end
end Chowla.Lift
end

-- Chowla.Lift.Magnitude
/-! # The coefficient bound by reversed location mixing -/

noncomputable section

namespace Chowla.Lift

open Finset
noncomputable section

variable {α : Type*} {X ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S : Finset α} {Y Q u μ D η A ε : ℝ} {d : ℕ}

/-- Location mixing applied to a bounded perturbation of the reciprocal
configuration, with the prime labels reversed. -/
def SpatialMix (E : Edges α) (V : Finset α) (X : α → ℝ) (P : Finset ℕ)
    (Y Q D η A : ℝ) : Prop :=
  ∀ S ⊆ V, ∀ (v : α → ℝ) (s : ℝ), Y⁻¹ ≤ s → s ≤ 1 →
    (∀ x ∈ S, Y/10 ≤ v x ∧ v x ≤ 10*Y ∧ |v x - Y^2 / X x| ≤ D) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y → |q * v x - p * v y| ≤ s * Q) →
    countEdges E S S ≤ (η + A * s) * Y * (P.card : ℝ)^2

def gain (d : ℕ) (A μ : ℝ) : ℝ := (1 + 2 * A / μ) * 4^d

theorem gain_ge (hA : 0 ≤ A) (hμ : 0 < μ) (d : ℕ) : 1 ≤ gain d A μ := by
  unfold gain
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [show 0 ≤ 2 * A / μ by positivity])
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))

theorem Positions.magnitude (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (hd : 0 < d) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ/2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card) (hS : S ⊆ V)
    (hedges : μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) :
    |u| ≤ gain d A μ * Y * (ε/Q^d) := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε/Q^d := by positivity
  have hbase : Y * (ε/Q^d) ≤ gain d A μ * Y * (ε/Q^d) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hY.le (gain_ge hA hμ _)) hD
  by_cases hub : |u| ≤ Y * (ε/Q^d)
  · exact hub.trans hbase
  have hbig := lt_of_not_ge hub
  have hup := (mul_nonneg hY.le hD).trans_lt hbig
  let f := normalized X ρ Y u d
  let v := fun x => Y * f x
  let k := (4:ℝ)^d * Y * (ε/Q^d)
  let s := max Y⁻¹ (k/|u|)
  have hk : 0 ≤ k := by unfold k; positivity
  have hfinal : gain d A μ * Y * (ε/Q^d) = (1 + 2*A/μ) * k := by
    unfold gain k; ring
  have hlow : 1 ≤ 1 + 2*A/μ := by linarith [show 0 ≤ 2*A/μ by positivity]
  by_cases hs : 1 < k/|u|
  · rw [hfinal]
    have hlt : |u| < k := by simpa using (lt_div_iff₀ hup).mp hs
    exact hlt.le.trans (le_mul_of_one_le_left hk hlow)
  have hle : s ≤ 1 := max_le (inv_le_one_of_one_le₀ h.hY) (le_of_not_gt hs)
  have facts : ∀ x ∈ S, (f x)^d = ρ x / u ∧ 1/4 ≤ f x ∧ f x ≤ 2 ∧
      |v x - Y^2 / X x| ≤ width d :=
    fun x hx => h.normalized_facts hd hlarge (relative_error hY hbig hD (hu x hx))
  have hm := hmix S hS v s (le_max_left _ _) hle
    (fun x hx => by
      obtain ⟨_,h1,h2,h3⟩ := facts x hx
      refine ⟨?_,?_,h3⟩
      · unfold v; nlinarith
      · unfold v; nlinarith)
    (by
      intro x hx y hy p q he
      obtain ⟨h1,h2,_⟩ := facts x hx
      obtain ⟨h3,h4,_⟩ := facts y hy
      exact (h.normalized_edge he hd h1 h3 h2 h4 (hρ (hS hx) (hS hy) he)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le))
  have hmin : μ ≤ η + A*s :=
    le_of_mul_le_mul_right (le_of_mul_le_mul_right (hedges.trans hm) (by positivity)) hY
  have hsum : A*s ≤ A/Y + A*(k/|u|) := by
    rw [div_eq_mul_inv A Y, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hA
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  have hlast : μ/2 ≤ A * k / |u| := by rw [mul_div_assoc]; linarith
  rw [hfinal, add_mul, one_mul]
  apply le_add_of_nonneg_of_le hk
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr (by linarith [(le_div_iff₀ hup).mp hlast])

end
end Chowla.Lift
end

-- Chowla.Lift.Last
/-! # Return from the terminal graph to the original lift scale -/

noncomputable section

namespace Chowla.Lift

open Finset
noncomputable section

variable {α : Type*} {d l : ℕ} {X φ ψ ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S U : Finset α} {Y Q u μ D η A B C ε t R M τ : ℝ}

/-- A common small denominator and a common real phase on an induced subgraph.
The scale parameter ε is the upper bound on the original edge error. -/
def Synchronized (E : Edges α) (V : Finset α) (X φ : α → ℝ) (P : Finset ℕ)
    (d : ℕ) (Y Q ε B C μ : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (z : ℝ), 0 < b ∧ (b : ℝ) ≤ B ∧ S ⊆ V ∧
    μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S ∧
    |z| ≤ C * Y^(d+1) * (ε / Q^d) ∧
    ∀ x ∈ S, ∃ a : ℤ,
      |φ x - ((a : ℝ) / b + z / (X x)^d)| ≤ C * (ε / Q^d)

/-- An integer change of scale multiplies both the phase error and the real
coefficient by the same factor, and preserves the denominator. -/
theorem Synchronized.return_scale {m : ℕ}
    (h : Synchronized E V X φ P d Y Q ε B C μ)
    (hψ : ∀ x ∈ V, Near (m * φ x - ψ x) 0) :
    Synchronized E V X ψ P d Y Q (m * ε) B C μ := by
  obtain ⟨S,b,z,hb,hB,hS,hedge,hz,hφ⟩ := h
  refine ⟨S,b,m*z,hb,hB,hS,hedge,?_,?_⟩
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  intro x hx
  obtain ⟨a,ha⟩ := hφ x hx
  obtain ⟨k,hk⟩ := Near.exact_iff.mp (hψ x (hS hx))
  refine ⟨m*a-k*b, ?_⟩
  have eq : ψ x - (((m*a-k*b : ℤ) : ℝ) / b + m*z/(X x)^d) =
      m * (φ x - (a / (b : ℝ) + z / (X x)^d)) := by
    push_cast
    rw [← hk, sub_div, mul_div_cancel_right₀ _ (by positivity : (b : ℝ) ≠ 0)]
    ring
  rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

def errorCost (d : ℕ) (A μ : ℝ) : ℝ := (2 * cost d)^5 * (1 + gain d A μ)

theorem Positions.weight_error (h : Positions E X P Y Q)
    {x : α}
    (hu : |u| ≤ gain d A μ * Y * D)
    (he : |weight X ρ Y d x - u| ≤ radius d Y D u 5) :
    |ρ x - u*Y^d/(X x)^d| ≤ errorCost d A μ * D := by
  have hY := h.ypos
  have hx := h.xpos x
  have h1 : |u|/Y ≤ gain d A μ * D := (div_le_iff₀ hY).mpr
    (hu.trans (le_of_eq (by ring)))
  have h2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  have eq : ρ x - u * Y^d/(X x)^d = (Y / X x)^d * (weight X ρ Y d x - u) := by
    unfold weight
    rw [div_pow, div_pow]
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < (Y / X x)^d)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) h2)).trans
    (he.trans ?_)
  unfold radius errorCost
  calc
    _ ≤ (2 * cost d)^5 * (D + gain d A μ * D) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h1 _) (by unfold cost; positivity)
    _ = _ := by ring

theorem Positions.synchronize (h : Positions E X P Y Q) (hd : 0 < d)
    {a : α → ℚ} {b : ℕ} (hb : 0 < b) (hbB : (b : ℝ) ≤ B) (hS : S ⊆ V)
    (hφ : ∀ x, φ x = (a x : ℝ) + ρ x)
    (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ/2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card)
    (hedges : μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, (a x).den = b ∧
      |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A μ) μ := by
  have hY := h.ypos
  have hQ := h.qpos
  have hbound := h.magnitude hρ hε hd hlarge hμ hA hη hmix hP hS hedges
    (fun x hx => (hu x hx).2)
  refine ⟨S,b,u*Y^d,hb,hbB,hS,hedges,?_,?_⟩
  · have hgain : gain d A μ ≤ errorCost d A μ := by
      have hg := gain_ge hA hμ d
      have hc : 1 ≤ (2 * cost d)^5 := one_le_pow₀ (by linarith [cost_pos d])
      exact (by linarith : gain d A μ ≤ 1 + gain d A μ).trans
        (le_mul_of_one_le_left (by linarith) hc)
    rw [abs_mul, abs_of_pos (pow_pos hY d), pow_succ]
    exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans
      ((le_of_eq (by ring : gain d A μ * Y * (ε/Q^d) * Y^d =
        gain d A μ * (Y^d * Y) * (ε/Q^d))).trans (by gcongr))
  intro x hx
  obtain ⟨hden,hx'⟩ := hu x hx
  refine ⟨(a x).num, ?_⟩
  rw [hφ, Rat.cast_def, hden, add_sub_add_left_eq_sub]
  exact h.weight_error hbound hx'

/-- Finitary last-scale theorem. Mixing is used twice, once on the cleaned maximal
denominator graph and once on the reversed reciprocal locations. -/
theorem Positions.high_lift [DecidableEq α] {η₁ η₂ A₁ A₂ : ℝ}
    (h : Positions E X P Y Q) (hd : 0 < d) (hP : 0 < P.card)
    (hphase : Phase E φ d ε) (hε : 0 ≤ ε)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hR : (((2*Q)^d)^l)^2 ≤ R)
    (hsmall : R^2 * (ε + 2 * (2*Q)^d * (2 * l * R * ε)) < 1)
    (ht : 0 < t) (hmin : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card) (hτ : 0 < τ)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t/4) * P.card)
    (htwist : TwistedMix E V P d R η₁ A₁) (hη₁ : η₁ ≤ t/4)
    (hb0 : 0 < B) (hb : (2*A₁/t)^2 ≤ B) (hbq : B < Q)
    (hlarge : 2 * width d ≤ Y) (hA : 0 ≤ A₂)
    (hη₂ : η₂ + A₂ / Y ≤ (t^2/B)/2)
    (hspace : SpatialMix E V X P Y Q (width d) η₂ A₂) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A₂ (t^2/B)) (t^2/B) := by
  have hM : 1 ≤ (2*Q)^d := one_le_pow₀ (by linarith [h.hQ])
  have hp : ∀ p ∈ P, (p : ℝ)^d ≤ (2*Q)^d :=
    fun p h' => pow_le_pow_left₀ (Nat.cast_nonneg _) (h.band _ h').2 _
  obtain ⟨a,ρ,hφ,ha,he,hρ⟩ := decompose h.labelling hphase hd hε hM hp hdeg hsize hR hsmall
  have hU0 : (0:ℝ) < U.card := by linarith [mul_pos ht h.ypos]
  have hv : V.Nonempty := (card_pos.mp (by exact_mod_cast hU0 : 0 < U.card)).mono hu
  have hB := he.max_bound h.labelling hv hP ht hmin ha hfac htwist hη₁
  obtain ⟨u,b,S,hb1,hb2,hS,hc,hcount⟩ :=
    common_core h hρ hε he (fun x hx => (hB x hx).trans hb) hb0 hbq ht hτ hreach hu hU hmin
  exact h.synchronize hd hb1 hb2 hS hφ hρ hε hlarge (by positivity) hA hη₂ hspace hP
    hcount hc

end
end Chowla.Lift
end

-- Chowla.Lift.Log
/-! # A Taylor estimate for log on symmetric real intervals -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def partialLog : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d+1, u => partialLog d u + (-1:ℝ)^d * u^(d+1) / (d+1:ℝ)

def remainder (d : ℕ) (u : ℝ) := Real.log (1+u) - partialLog d u

@[simp] theorem partial_zero (d : ℕ) : partialLog d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [partialLog,ih]

@[simp] theorem remainder_zero (d : ℕ) : remainder d 0 = 0 := by simp [remainder]

theorem remainder_deriv (d : ℕ) {u : ℝ} (hu : 0 < 1+u) :
    HasDerivAt (remainder d) ((-u)^d / (1+u)) u := by
  induction d with
  | zero =>
    have h := ((hasDerivAt_id' u).const_add (1:ℝ)).log hu.ne'
    show HasDerivAt (fun x => Real.log (1+x) - partialLog 0 x) _ _
    simpa [partialLog] using h
  | succ d ih =>
    have hdiff : remainder (d+1) = fun x =>
        remainder d x - (-1:ℝ)^d * x^(d+1) / (d+1:ℝ) := by
      funext x; unfold remainder; rw [partialLog,sub_add_eq_sub_sub]
    have h := (((hasDerivAt_id' u).pow (d+1)).const_mul ((-1:ℝ)^d)).div_const (d+1:ℝ)
    rw [hdiff]
    convert ih.sub h using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    rw [pow_succ (-u),neg_pow]
    field_simp
    ring

theorem remainder_bound (d : ℕ) {u : ℝ} (hu : |u| ≤ 1/2) :
    |remainder d u| ≤ 2 * |u|^(d+1) := by
  let S := Set.Icc (-|u|) |u|
  have h1 (x) (hx : x ∈ S) : 0 < 1+x := by linarith [hx.1]
  have hd (x) (hx : x ∈ S) := (remainder_deriv d (h1 x hx)).hasDerivWithinAt (s := S)
  have hn (x) (hx : x ∈ S) : ‖(-x)^d / (1+x)‖ ≤ 2 * |u|^d := by
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_pos (h1 x hx),
      div_le_iff₀ (h1 x hx)]
    have hxu : |x| ≤ |u| := abs_le.mpr hx
    have hpow := pow_le_pow_left₀ (abs_nonneg x) hxu d
    have hhalf : 1/2 ≤ 1+x := by linarith [hx.1]
    linarith [mul_le_mul_of_nonneg_left hhalf (pow_nonneg (abs_nonneg u) d)]
  have h0 : 0 ∈ S := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hu' : u ∈ S := abs_le.mp le_rfl
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hn (convex_Icc _ _) h0 hu'
  simpa only [remainder_zero,sub_zero,Real.norm_eq_abs,pow_succ,mul_assoc] using h

end Poly
end
end Chowla.Lift
end

-- Chowla.Lift.Jet
/-! # The polynomial logarithmic correction -/

noncomputable section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def jet (z : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | d+1 => jet z d + C ((-1:ℝ)^d / ((d+1:ℝ)*z^(d+1))) * (X - C z)^(d+1)

theorem jet_degree (z : ℝ) (d : ℕ) : (jet z d).natDegree ≤ d := by
  induction d with
  | zero => simp [jet]
  | succ d ih =>
    rw [jet]
    apply (natDegree_add_le _ _).trans
    exact max_le (ih.trans (Nat.le_succ d))
      ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem jet_top (z : ℝ) (d : ℕ) :
    (jet z (d+1)).coeff (d+1) = (-1:ℝ)^d / ((d+1:ℝ)*z^(d+1)) := by
  rw [jet,coeff_add,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (jet_degree z d)),
    zero_add,coeff_C_mul]
  have hm := ((monic_X_sub_C z).pow (d+1)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  rw [hm,mul_one]

theorem jet_eval (z t : ℝ) (d : ℕ) : (jet z d).eval t = partialLog d ((t-z)/z) := by
  induction d with
  | zero => simp [jet,partialLog]
  | succ d ih =>
    rw [jet,partialLog,eval_add,ih,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,div_pow,div_mul_eq_div_div]
    ring

theorem jet_error {z t : ℝ} (hz : 0 < z) (d : ℕ) (h : |(t-z)/z| ≤ 1/2) :
    |(jet z d).eval t - Real.log (t/z)| ≤ 2 * |(t-z)/z|^(d+1) := by
  rw [abs_sub_comm,jet_eval]
  have hcos : t/z = 1 + (t-z)/z := by field_simp; ring
  rw [hcos]
  exact remainder_bound d h

end Poly
end
end Chowla.Lift
end
