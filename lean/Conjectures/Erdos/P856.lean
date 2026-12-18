import Mathlib

/-!
# A strict upper bound for the harmonic LCM problem

We show that the exponent 0.888 suffices for Erdős problem 856.

The weighted set-system formulation is motivated by Tang and Zhang
(arXiv:2512.20055) and by the work of Chojecki and of Luo, Yang and Zhu
(arXiv:2609.07268). The polynomial method for sunflowers is due to
Naslund and Sawin (arXiv:1606.09575).

Here we give each present element two colors and use a three-letter
tensor. The number of colored sets on a ground set of size n is at
most 2 times 2.76^n on each uniform layer. Summing over layers and
over restrictions then gives a prime factor of 1 + 0.885/p. The last
step uses an elementary bound for an Euler product near one.
-/

namespace Erdos856
open Finset Module
open scoped Classical

/-! ## The diagonal bound for a common kernel -/

section Rank

variable {X I : Type} [Fintype X] [Fintype I]

def moments (v : I → X → ℝ) : (X → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f i := ∑ x, v i x * f x
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intros
    ring

def pairWith (d f : X → ℝ) (W : Submodule ℝ (X → ℝ)) :
    W →ₗ[ℝ] Dual ℝ (X → ℝ) where
  toFun g :=
    { toFun := fun h => ∑ x, d x * f x * g.val x * h x
      map_add' := by
        intros
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := by
        intros
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl
        intros
        ring }
  map_add' g h := by
    apply LinearMap.ext
    intro b
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_add, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' c g := by
    apply LinearMap.ext
    intro b
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intros
    ring

/-- A vector with maximal support makes the weighted product injective
on the whole subspace. -/
lemma exists_inj (d : X → ℝ) (hd : ∀ x, d x ≠ 0)
    (W : Submodule ℝ (X → ℝ)) :
    ∃ f ∈ W, Function.Injective (pairWith d f W) := by
  let supp (f : X → ℝ) := univ.filter fun x => f x ≠ 0
  let C := univ.filter fun s : Finset X => ∃ f ∈ W, supp f = s
  have mem (f) (hf : f ∈ W) : supp f ∈ C :=
    mem_filter.mpr ⟨mem_univ _, f, hf, rfl⟩
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image card ⟨_, mem 0 W.zero_mem⟩
  obtain ⟨f, hf, rfl⟩ := (mem_filter.mp hs).2
  refine ⟨f, hf, LinearMap.ker_eq_bot.mp ?_⟩
  apply eq_bot_iff.mpr
  intro g hg
  have hfg (x : X) : f x = 0 ∨ g.val x = 0 := by
    have e := LinearMap.congr_fun (LinearMap.mem_ker.mp hg)
      (fun y : X => if y = x then (1:ℝ) else 0)
    change (∑ y, d y * f y * g.val y * (if y = x then (1:ℝ) else 0)) = 0 at e
    simpa [mul_ite, hd] using e
  have hs' : supp f ⊆ supp (f + g.val) := by
    intro x hx
    have hfx := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [Pi.add_apply, (hfg x).resolve_left hfx, add_zero]
      exact hfx⟩
  have he := eq_of_subset_of_card_le hs' (hmax _ (mem _ (W.add_mem hf g.property)))
  change g = 0
  apply Subtype.ext
  ext x
  change g.val x = 0
  by_contra h
  have hz := (hfg x).resolve_right h
  have hx : x ∈ supp (f + g.val) :=
    mem_filter.mpr ⟨mem_univ _, by rwa [Pi.add_apply, hz, zero_add]⟩
  rw [← he] at hx
  exact (mem_filter.mp hx).2 hz

/-- A diagonal trilinear form which vanishes on three copies of the
same kernel bounds the cardinality of its index set. -/
lemma diagonal_bound (v : I → X → ℝ) (d : X → ℝ) (hd : ∀ x, d x ≠ 0)
    (h : ∀ f ∈ (moments v).ker, ∀ g ∈ (moments v).ker, ∀ b ∈ (moments v).ker,
      ∑ x, d x * f x * g x * b x = 0) :
    Fintype.card X ≤ 2 * Fintype.card I := by
  let W := (moments v).ker
  obtain ⟨f, hf, hi⟩ := exists_inj d hd W
  have hr : (pairWith d f W).range ≤ W.dualAnnihilator := by
    rintro _ ⟨g, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    exact fun b hb => h f hf g.val g.property b hb
  have hdim := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hi] at hdim
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hv := (moments v).finrank_range_add_finrank_ker
  have hv' := Submodule.finrank_le (moments v).range
  rw [Module.finrank_pi] at he hv hv'
  change finrank ℝ (moments v).range + finrank ℝ W = Fintype.card X at hv
  omega

end Rank

/-! ## A tensor on the three letters -/

section Letter

/- The three letters are absence and two colors for presence.
   Put u = X + Y + Z, v = Y - Z, w = X - 2Y - 2Z.
   The cubic 3 u^2 w - 18 u v^2 has no terms X^2 Y or X^2 Z,
   and on X = 0 it equals -24 (Y^3 + Z^3).
   Its symmetric tensor uses only triples of total degree two
   when the three linear forms are given degrees zero, one and two. -/

def form (i a : Fin 3) : ℝ :=
  if i = 0 then 1
  else if i = 1 then (if a = 0 then 0 else if a = 1 then 1 else -1)
  else if a = 0 then 1 else -2

def leftDeg : Fin 6 → Fin 3 := ![2, 0, 0, 0, 1, 1]
def midDeg : Fin 6 → Fin 3 := ![0, 2, 0, 1, 0, 1]
def rightDeg : Fin 6 → Fin 3 := ![0, 0, 2, 1, 1, 0]
def coeff (i : Fin 6) : ℝ := if i.val < 3 then 1 else -6

lemma term_degree (i : Fin 6) :
    (leftDeg i).val + (midDeg i).val + (rightDeg i).val = 2 := by
  fin_cases i <;> rfl

def letter (a b c : Fin 3) : ℝ :=
  ∑ i : Fin 6, coeff i * form (leftDeg i) a * form (midDeg i) b * form (rightDeg i) c

lemma letter_diag (a : Fin 3) : letter a a a ≠ 0 := by
  fin_cases a <;>
    norm_num [letter, Fin.sum_univ_succ, coeff, form, leftDeg, midDeg, rightDeg]

set_option maxHeartbeats 1200000 in
lemma letter_ne {a b c : Fin 3} (h : letter a b c ≠ 0) :
    ((a ≠ 0 ∨ b ≠ 0) ↔ (a ≠ 0 ∨ c ≠ 0)) ∧
    ((a ≠ 0 ∨ b ≠ 0) ↔ (b ≠ 0 ∨ c ≠ 0)) ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 → a = b ∧ a = c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | decide | norm_num [letter, Fin.sum_univ_succ, coeff, form, leftDeg, midDeg, rightDeg] at h

variable {P : Type} [Fintype P]

def tensor (a b c : P → Fin 3) : ℝ := ∏ p, letter (a p) (b p) (c p)

lemma tensor_diag (a : P → Fin 3) : tensor a a a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => letter_diag _

lemma tensor_ne {a b c : P → Fin 3} (h : tensor a b c ≠ 0) (p : P) :
    letter (a p) (b p) (c p) ≠ 0 := fun hz => h (prod_eq_zero (mem_univ p) hz)

end Letter

/-! ## Counting the monomials of low degree -/

section Degree

variable {P : Type} [Fintype P]

def degree (u : P → Fin 3) : ℕ := ∑ p, (u p).val

noncomputable def low (P : Type) [Fintype P] : Finset (P → Fin 3) :=
  univ.filter fun u => 3 * degree u ≤ 2 * Fintype.card P

lemma on_low (r : P → Fin 6) : (leftDeg ∘ r) ∈ low P ∨
    (midDeg ∘ r) ∈ low P ∨ (rightDeg ∘ r) ∈ low P := by
  have h : degree (leftDeg ∘ r) + degree (midDeg ∘ r) +
      degree (rightDeg ∘ r) = 2 * Fintype.card P := by
    unfold degree
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp only [Function.comp_apply, term_degree, sum_const, card_univ, smul_eq_mul, mul_comm]
  simp only [low, mem_filter, mem_univ, true_and]
  omega

lemma term_lower {u : P → Fin 3} (h : u ∈ low P) :
    ((49:ℝ) / 69) ^ Fintype.card P ≤ ((3:ℝ) / 5) ^ degree u := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm _ 3, Nat.mul_comm _ 3]
  calc
    _ = (((49:ℝ) / 69) ^ 3) ^ Fintype.card P := by rw [pow_mul]
    _ ≤ (((3:ℝ) / 5) ^ 2) ^ Fintype.card P :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp h).2

lemma weight_sum (P : Type) [Fintype P] :
    ∑ u : P → Fin 3, ((3:ℝ) / 5) ^ degree u = ((49:ℝ) / 25) ^ Fintype.card P := by
  have h : ∑ i : Fin 3, ((3:ℝ)/5)^i.val = 49/25 := by
    norm_num [Fin.sum_univ_succ]
  calc
    _ = ∑ u : P → Fin 3, ∏ p, ((3:ℝ)/5)^(u p).val := by
      simp only [degree, prod_pow_eq_pow_sum]
    _ = ∏ _p : P, ∑ i : Fin 3, ((3:ℝ)/5)^i.val :=
      (Fintype.prod_sum (κ := fun _ : P => Fin 3)
        (fun (_ : P) (i : Fin 3) => ((3:ℝ)/5)^i.val)).symm
    _ = _ := by simp only [h, prod_const, card_univ]

lemma low_card (P : Type) [Fintype P] :
    ((low P).card : ℝ) ≤ ((69:ℝ) / 25) ^ Fintype.card P := by
  apply le_of_mul_le_mul_right _ (show 0 < ((49:ℝ)/69) ^ Fintype.card P by positivity)
  calc
    _ = ∑ _u ∈ low P, ((49:ℝ) / 69) ^ Fintype.card P := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ low P, ((3:ℝ) / 5) ^ degree u :=
      sum_le_sum fun _ hu => term_lower hu
    _ ≤ ∑ u : P → Fin 3, ((3:ℝ) / 5) ^ degree u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [weight_sum, ← mul_pow]; norm_num

end Degree

/-! ## Tensor powers on a set of words -/

section Tensor

variable {X P : Type} [Fintype X] [Fintype P]

def monomial (M : X → P → Fin 3) (u : P → Fin 3) (x : X) : ℝ :=
  ∏ p, form (u p) (M x p)

omit [Fintype X] in
lemma tensor_expand (M : X → P → Fin 3) (x y z : X) :
    tensor (M x) (M y) (M z) =
      ∑ r : P → Fin 6, (∏ p, coeff (r p)) *
        monomial M (leftDeg ∘ r) x * monomial M (midDeg ∘ r) y *
        monomial M (rightDeg ∘ r) z := by
  unfold tensor letter
  rw [Fintype.prod_sum (κ := fun _ : P => Fin 6)]
  simp only [prod_mul_distrib, monomial, Function.comp_apply]

lemma move_sum {R : Type} [Fintype R] (F : X → X → X → R → ℝ) :
    (∑ x, ∑ y, ∑ z, ∑ r, F x y z r) = ∑ r, ∑ x, ∑ y, ∑ z, F x y z r := by
  have h₁ (x y : X) : (∑ z, ∑ r, F x y z r) = ∑ r, ∑ z, F x y z r := sum_comm
  have h₂ (x : X) : (∑ y, ∑ r, ∑ z, F x y z r) = ∑ r, ∑ y, ∑ z, F x y z r := sum_comm
  simp_rw [h₁, h₂]
  exact sum_comm

def features (M : X → P → Fin 3) (u : ↥(low P)) : X → ℝ := monomial M u.val

lemma moment_zero {M : X → P → Fin 3} {f : X → ℝ}
    (h : f ∈ (moments (features M)).ker) {u : P → Fin 3} (hu : u ∈ low P) :
    ∑ x, monomial M u x * f x = 0 :=
  congrFun (LinearMap.mem_ker.mp h) (⟨u, hu⟩ : ↥(low P))

lemma tensor_zero (M : X → P → Fin 3) {f g b : X → ℝ}
    (hf : f ∈ (moments (features M)).ker)
    (hg : g ∈ (moments (features M)).ker)
    (hb : b ∈ (moments (features M)).ker) :
    ∑ x, ∑ y, ∑ z, tensor (M x) (M y) (M z) * f x * g y * b z = 0 := by
  simp_rw [tensor_expand, sum_mul]
  rw [move_sum]
  apply sum_eq_zero
  intro r _
  let a := ∏ p, coeff (r p)
  let u := monomial M (leftDeg ∘ r)
  let v := monomial M (midDeg ∘ r)
  let w := monomial M (rightDeg ∘ r)
  trans a * (∑ z, w z * b z) * (∑ y, v y * g y) * (∑ x, u x * f x)
  · simp only [mul_sum, sum_mul]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    dsimp [a, u, v, w]
    ring
  rcases on_low r with hu | hv | hw
  · rw [show (∑ x, u x * f x) = 0 from moment_zero hf hu]
    ring
  · rw [show (∑ y, v y * g y) = 0 from moment_zero hg hv]
    ring
  rw [show (∑ z, w z * b z) = 0 from moment_zero hb hw]
  ring

lemma word_bound (M : X → P → Fin 3)
    (h : ∀ x y z, tensor (M x) (M y) (M z) ≠ 0 → x = y ∧ x = z) :
    (Fintype.card X : ℝ) ≤ 2 * ((69:ℝ) / 25) ^ Fintype.card P := by
  let d := fun x => tensor (M x) (M x) (M x)
  have he : Fintype.card X ≤ 2 * Fintype.card ↥(low P) := by
    apply diagonal_bound (features M) d (fun x => tensor_diag (M x))
    intro f hf g hg b hb
    rw [← tensor_zero M hf hg hb]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single x]
    · rw [sum_eq_single x]
      · intro z _ hz
        rw [show tensor (M x) (M x) (M z) = 0 by
          by_contra hh
          exact hz (h _ _ _ hh).2.symm]
        ring
      simp
    · intro y _ hy
      apply sum_eq_zero
      intro z _
      rw [show tensor (M x) (M y) (M z) = 0 by
        by_contra hh
        exact hy (h _ _ _ hh).1.symm]
      ring
    simp
  rw [Fintype.card_coe] at he
  exact le_trans (by exact_mod_cast he : (Fintype.card X : ℝ) ≤ 2 * (low P).card)
    (mul_le_mul_of_nonneg_left (low_card P) (by norm_num))

end Tensor

/-! ## Families with no three equal pairwise unions -/

section Colors

abbrev Family := Finset (Finset ℕ)

def Free (F : Family) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B = A ∪ C → A ∪ B = B ∪ C →
    A = B ∨ A = C ∨ B = C

variable {P : Finset ℕ} {F : Family}

lemma Free.subset {G : Family} (h : Free F) (hs : G ⊆ F) : Free G :=
  fun _ ha _ hb _ hc => h _ (hs ha) _ (hs hb) _ (hs hc)

lemma Free.uniform (h : Free F) (k : ℕ) (hu : ∀ s ∈ F, s.card = k)
    {A B C : Finset ℕ} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (he : A ∪ B = A ∪ C) (he' : A ∪ B = B ∪ C) :
    A = B ∧ A = C := by
  have ha' := hu _ ha
  have hb' := hu _ hb
  have hc' := hu _ hc
  rcases h _ ha _ hb _ hc he he' with rfl | rfl | rfl
  · refine ⟨rfl, Eq.symm (eq_of_subset_of_card_le ?_ (by omega))⟩
    intro p hp
    have hx : p ∈ A ∪ C := mem_union_right _ hp
    rwa [← he, union_idempotent] at hx
  · have hba : B ⊆ A := by
      intro p hp
      have hx : p ∈ A ∪ B := mem_union_right _ hp
      rwa [he, union_idempotent] at hx
    exact ⟨(eq_of_subset_of_card_le hba (by omega)).symm, rfl⟩
  have hab : A ⊆ B := by
    intro p hp
    have hx : p ∈ A ∪ B := mem_union_left _ hp
    rwa [he', union_idempotent] at hx
  have := eq_of_subset_of_card_le hab (by omega)
  exact ⟨this, this⟩

/-- Only the elements of the chosen set carry a color. -/
abbrev Painted (F : Family) := Σ s : ↥F, ↥s.val → Bool

def paint (P : Finset ℕ) (x : Painted F) (p : ↥P) : Fin 3 :=
  if h : p.val ∈ x.1.val then if x.2 ⟨p.val, h⟩ then 1 else 2 else 0

lemma paint_ne (x : Painted F) {p : ℕ} (hp : p ∈ P) :
    paint P x ⟨p, hp⟩ ≠ 0 ↔ p ∈ x.1.val := by
  by_cases h : p ∈ x.1.val
  · rw [paint, dite_eq_left h]
    split <;> simp [h]
  simp [paint, h]

lemma paint_injective (hs : ∀ A ∈ F, A ⊆ P) :
    Function.Injective (paint (F := F) P) := by
  rintro ⟨s, c⟩ ⟨t, d⟩ he
  have hst : s = t := by
    apply Subtype.ext
    ext p
    by_cases hp : p ∈ P
    · exact (paint_ne (F := F) ⟨s, c⟩ hp).symm.trans
        (by rw [he]; exact paint_ne _ _)
    exact iff_of_false (fun h => hp (hs s.val s.property h))
      (fun h => hp (hs t.val t.property h))
  subst t
  have hcd : c = d := by
    funext p
    have h := congrFun he ⟨p.val, hs _ s.property p.property⟩
    simp only [paint, dite_eq_left p.property] at h
    cases hc : c p <;> cases hd : d p <;> simp_all
  rw [hcd]

lemma color_diag (hs : ∀ A ∈ F, A ⊆ P) (h : Free F)
    (k : ℕ) (hu : ∀ s ∈ F, s.card = k) (x y z : Painted F)
    (ht : tensor (paint P x) (paint P y) (paint P z) ≠ 0) :
    x = y ∧ x = z := by
  have hloc (p : ℕ) (hp : p ∈ P) :
      (p ∈ x.1.val ∪ y.1.val ↔ p ∈ x.1.val ∪ z.1.val) ∧
      (p ∈ x.1.val ∪ y.1.val ↔ p ∈ y.1.val ∪ z.1.val) := by
    have hl := letter_ne (tensor_ne ht ⟨p, hp⟩)
    simpa only [mem_union, paint_ne] using And.intro hl.1 hl.2.1
  have hsets (p : ℕ) :
      (p ∈ x.1.val ∪ y.1.val ↔ p ∈ x.1.val ∪ z.1.val) ∧
      (p ∈ x.1.val ∪ y.1.val ↔ p ∈ y.1.val ∪ z.1.val) := by
    by_cases hp : p ∈ P
    · exact hloc p hp
    have hx : p ∉ x.1.val := fun h => hp (hs _ x.1.property h)
    have hy : p ∉ y.1.val := fun h => hp (hs _ y.1.property h)
    have hz : p ∉ z.1.val := fun h => hp (hs _ z.1.property h)
    simp [hx, hy, hz]
  obtain ⟨hxy, hxz⟩ := h.uniform k hu x.1.property y.1.property z.1.property
    (Finset.ext fun p => (hsets p).1) (Finset.ext fun p => (hsets p).2)
  have he (p : ↥P) :
      paint P x p = paint P y p ∧ paint P x p = paint P z p := by
    by_cases hx : p.val ∈ x.1.val
    · apply (letter_ne (tensor_ne ht p)).2.2
      · exact (paint_ne x p.property).mpr hx
      · exact (paint_ne y p.property).mpr (hxy ▸ hx)
      exact (paint_ne z p.property).mpr (hxz ▸ hx)
    have hy : p.val ∉ y.1.val := hxy ▸ hx
    have hz : p.val ∉ z.1.val := hxz ▸ hx
    simp only [paint, dite_eq_right hx, dite_eq_right hy, dite_eq_right hz, and_self]
  exact ⟨paint_injective hs (funext fun p => (he p).1),
         paint_injective hs (funext fun p => (he p).2)⟩

lemma uniform_bound (hs : ∀ A ∈ F, A ⊆ P) (h : Free F)
    (k : ℕ) (hu : ∀ s ∈ F, s.card = k) :
    ∑ s ∈ F, (2:ℝ) ^ s.card ≤ 2 * ((69:ℝ) / 25) ^ P.card := by
  have hc : Fintype.card (Painted F) = ∑ s ∈ F, (2:ℕ)^s.card := by
    simp only [Painted, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact F.sum_attach (fun s => (2:ℕ)^s.card)
  have hb := word_bound (paint P) (color_diag hs h k hu)
  rw [hc, Fintype.card_coe] at hb
  push_cast at hb
  exact hb

end Colors

/-! ## Combining the uniform layers -/

section Pressure

variable {P : Finset ℕ} {F : Family}

lemma by_layers (hs : ∀ A ∈ F, A ⊆ P) (h : Free F) :
    ∑ s ∈ F, (2:ℝ) ^ s.card ≤ ((P.card:ℝ) + 1) * (2 * ((69:ℝ)/25) ^ P.card) := by
  have hm : ∀ s ∈ F, s.card ∈ range (P.card + 1) :=
    fun s hsf => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (hs _ hsf)))
  rw [← sum_fiberwise_of_maps_to (g := card) hm]
  calc
    _ ≤ ∑ _k ∈ range (P.card + 1), 2 * ((69:ℝ)/25) ^ P.card := by
      apply sum_le_sum
      intro k _
      exact uniform_bound (fun s hsf => hs s (mem_filter.mp hsf).1)
        (h.subset (filter_subset _ _)) k (fun _ hsf => (mem_filter.mp hsf).2)
    _ = _ := by simp [nsmul_eq_mul]

lemma absorb (n : ℕ) :
    ((n:ℝ) + 1) * (2 * ((69:ℝ)/25) ^ n) ≤ 552 * ((277:ℝ)/100) ^ n := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/276 by norm_num) n
  calc
    _ ≤ 552 * (1 + 1 / 276 : ℝ)^n * ((69:ℝ)/25)^n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Weighted bound for families with no three distinct sets having equal
pairwise unions. -/
lemma pressure (hs : ∀ A ∈ F, A ⊆ P) (h : Free F) :
    ∑ s ∈ F, (2:ℝ) ^ s.card ≤ 552 * ((277:ℝ)/100) ^ P.card :=
  (by_layers hs h).trans (absorb _)

end Pressure

/-! ## Averaging over subsets of primes -/

section Average

def value (S : Finset ℕ) := ∏ p ∈ S, p
def Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p

variable {P S : Finset ℕ} {F : Family}

lemma Primes.subset (h : Primes P) (hs : S ⊆ P) : Primes S :=
  fun _ hp => h _ (hs hp)

lemma Primes.value_pos (h : Primes P) : 0 < value P :=
  prod_pos (fun p hp => (h p hp).pos)

def miss (p : ℕ) : ℝ := 2 * p - 1

lemma missing_sum (h : S ⊆ P) :
    ∑ R ∈ P.powerset, (if S ⊆ P \ R then ∏ p ∈ R, miss p else 0) =
      ∏ p ∈ P \ S, (2 * (p : ℝ)) := by
  have he : P.powerset.filter (fun R => S ⊆ P \ R) = (P \ S).powerset := by
    ext R
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hR, hS⟩ p hp
      exact mem_sdiff.mpr ⟨hR hp, fun hs => (mem_sdiff.mp (hS hs)).2 hp⟩
    intro hR
    exact ⟨fun p hp => (mem_sdiff.mp (hR hp)).1, fun p hp =>
      mem_sdiff.mpr ⟨h hp, fun hr => (mem_sdiff.mp (hR hr)).2 hp⟩⟩
  rw [← sum_filter, he]
  simpa [miss] using (prod_add miss (fun _ => (1:ℝ)) (P \ S)).symm

lemma average_term (hP : Primes P) (h : S ⊆ P) :
    ∑ R ∈ P.powerset, (∏ p ∈ R, miss p) *
        (if S ⊆ P \ R then (2:ℝ)^S.card else 0) =
      (∏ p ∈ P, (2 * (p : ℝ))) * (value S : ℝ)⁻¹ := by
  calc
    _ = (∑ R ∈ P.powerset, if S ⊆ P \ R then ∏ p ∈ R, miss p else 0) *
          (2:ℝ)^S.card := by
      rw [sum_mul]
      apply sum_congr rfl
      intro R _
      split <;> simp
    _ = _ := by
      rw [missing_sum h, ← prod_sdiff (f := fun p : ℕ => 2 * (p : ℝ)) h]
      have hv : (value S : ℝ) ≠ 0 := by exact_mod_cast (hP.subset h).value_pos.ne'
      have he : (∏ p ∈ S, 2 * (p : ℝ)) = (2:ℝ)^S.card * (value S : ℝ) := by
        rw [prod_mul_distrib, prod_const, value, Nat.cast_prod]
      rw [he, mul_assoc, mul_assoc, mul_inv_cancel₀ hv, mul_one]

noncomputable def factor (p : ℕ) : ℝ := 1 + (177:ℝ) / 200 / p

lemma average_upper (hP : Primes P) :
    (∑ R ∈ P.powerset, (∏ p ∈ R, miss p) * (552 * ((277:ℝ)/100) ^ (P \ R).card)) =
      (∏ p ∈ P, 2 * (p : ℝ)) * (552 * ∏ p ∈ P, factor p) := by
  calc
    _ = 552 * ∏ p ∈ P, (miss p + (277:ℝ)/100) := by
      rw [prod_add miss (fun _ => (277:ℝ)/100), mul_sum]
      apply sum_congr rfl
      intro R _
      rw [prod_const]
      ring
    _ = _ := by
      rw [mul_left_comm (∏ p ∈ P, 2 * (p:ℝ)) 552, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro p hp
      have h : (p:ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
      unfold miss factor
      field_simp
      ring

/-- Sum the bound over restrictions, giving each omitted prime p
a factor 2p - 1. After normalization each p is kept with probability
1/(2p), cancelling its two colors. -/
lemma average (hP : Primes P) (hs : ∀ S ∈ F, S ⊆ P) (h : Free F) :
    ∑ S ∈ F, (value S : ℝ)⁻¹ ≤ 552 * ∏ p ∈ P, factor p := by
  have hm : 0 < ∏ p ∈ P, 2 * (p : ℝ) :=
    prod_pos fun p hp => mul_pos (by norm_num) (by exact_mod_cast (hP p hp).pos)
  apply le_of_mul_le_mul_left _ hm
  rw [mul_sum, ← average_upper hP]
  rw [sum_congr (rfl : F = F) (show ∀ S ∈ F, (∏ p ∈ P, 2 * (p : ℝ)) * (value S : ℝ)⁻¹ =
      ∑ R ∈ P.powerset, (∏ p ∈ R, miss p) *
        (if S ⊆ P \ R then (2:ℝ)^S.card else 0) from fun S hS =>
          (average_term hP (hs S hS)).symm)]
  rw [sum_comm]
  apply sum_le_sum
  intro R hR
  rw [← mul_sum, ← sum_filter]
  have hmiss : 0 ≤ ∏ p ∈ R, miss p := by
    apply prod_nonneg
    intro p hp
    have hp' : 2 ≤ (p : ℝ) := by
      exact_mod_cast (hP p (mem_powerset.mp hR hp)).two_le
    unfold miss
    linarith
  exact mul_le_mul_of_nonneg_left
    (pressure (fun _ hS => (mem_filter.mp hS).2) (h.subset (filter_subset _ _))) hmiss

end Average

/-! ## Pairwise least common multiples and the squarefree part -/

section Sieve

variable {P S T A : Finset ℕ}

lemma value_lcm (hS : Primes S) (hT : Primes T) :
    Nat.lcm (value S) (value T) = value (S ∪ T) := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      (prod_dvd_prod_of_subset _ _ _ subset_union_left)
      (prod_dvd_prod_of_subset _ _ _ subset_union_right)
  have hn := Nat.lcm_ne_zero hS.value_pos.ne' hT.value_pos.ne'
  have hd := Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hn
  have he := Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hn
  rw [show (value S).primeFactors = S from Nat.primeFactors_prod hS] at hd
  rw [show (value T).primeFactors = T from Nat.primeFactors_prod hT] at he
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ (union_subset hd he))
    (Nat.prod_primeFactors_dvd _)

def Good (A : Finset ℕ) : Prop :=
  ¬ ∃ S : Finset ℕ, S ⊆ A ∧ S.card = 3 ∧
    ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

lemma Good.collision (h : Good A) {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (he : Nat.lcm a b = Nat.lcm a c) (he' : Nat.lcm a b = Nat.lcm b c) :
    a = b ∨ a = c ∨ b = c := by
  by_contra! hn
  obtain ⟨hab, hac, hbc⟩ := hn
  refine h ⟨{a, b, c}, ?_, ?_, Nat.lcm a b, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · simp [hab, hac, hbc]
  intro x hx y hy hxy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | rfl | exact he.symm | exact he'.symm |
      exact Nat.lcm_comm _ _ | exact (Nat.lcm_comm _ _).trans he.symm |
      exact (Nat.lcm_comm _ _).trans he'.symm

def layer (P A : Finset ℕ) (m : ℕ) : Family :=
  P.powerset.filter fun S => m ^ 2 * value S ∈ A

lemma layer_sub (P A : Finset ℕ) (m : ℕ) :
    ∀ S ∈ layer P A m, S ⊆ P :=
  fun _ hs => mem_powerset.mp (mem_filter.mp hs).1

lemma layer_free (hP : Primes P) (hA : Good A) {m : ℕ} (hm : 0 < m) :
    Free (layer P A m) := by
  intro X hx Y hy Z hz e e'
  have hs : ∀ U ∈ layer P A m, Primes U :=
    fun _ hu => hP.subset (layer_sub _ _ _ _ hu)
  have hi {U V : Finset ℕ} (hu : U ∈ layer P A m) (hv : V ∈ layer P A m)
      (he : m^2 * value U = m^2 * value V) : U = V := by
    have hh := Nat.eq_of_mul_eq_mul_left (show 0 < m^2 by positivity) he
    rw [← Nat.primeFactors_prod (hs _ hu), ← Nat.primeFactors_prod (hs _ hv)]
    exact congrArg Nat.primeFactors hh
  have he := hA.collision (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  simp only [Nat.lcm_mul_left, value_lcm (hs _ hx) (hs _ hy), value_lcm (hs _ hx) (hs _ hz),
    value_lcm (hs _ hy) (hs _ hz)] at he
  rcases he (congrArg _ (congrArg value e)) (congrArg _ (congrArg value e')) with h | h | h
  · exact Or.inl (hi hx hy h)
  · exact Or.inr (Or.inl (hi hx hz h))
  exact Or.inr (Or.inr (hi hy hz h))

def primes (N : ℕ) := (range (N+1)).filter Nat.Prime

lemma primes_prime (N : ℕ) : Primes (primes N) := fun _ hp => (mem_filter.mp hp).2

def recover (x : Σ _ : ℕ, Finset ℕ) : ℕ := x.1^2 * value x.2

lemma covers {N : ℕ} (h : A ⊆ Icc 1 N) :
    A ⊆ ((Icc 1 N).sigma (layer (primes N) A)).image recover := by
  intro n hn
  obtain ⟨hn₀, hnN⟩ := mem_Icc.mp (h hn)
  obtain ⟨m, a, he, ha⟩ := exists_sq_mul_squarefree n
  have hmn : m ∣ n := by rw [← he, sq, mul_assoc]; exact dvd_mul_right _ _
  have han : a ∣ n := by rw [← he]; exact dvd_mul_left _ _
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmn hn₀
  have hmN := (Nat.le_of_dvd hn₀ hmn).trans hnN
  have haN := (Nat.le_of_dvd hn₀ han).trans hnN
  have hs : a.primeFactors ⊆ primes N := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hp).trans haN)), Nat.prime_of_mem_primeFactors hp⟩
  have hv : m^2 * value a.primeFactors = n := by
    rw [value, Nat.prod_primeFactors_of_squarefree ha, he]
  refine mem_image.mpr ⟨⟨m, a.primeFactors⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm, hmN⟩, ?_⟩, hv⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr hs, hv.symm ▸ hn⟩

end Sieve

/-! ## Bounding the harmonic sum by a finite product -/

section Harmonic

variable {A : Finset ℕ} {N : ℕ}

noncomputable def sqSum : ℝ := ∑' m : ℕ, ((m:ℝ)^2)⁻¹

lemma sqSum_nonneg : 0 ≤ sqSum :=
  tsum_nonneg (fun _ => by positivity)

lemma factor_pos (p : ℕ) : 0 < factor p := by unfold factor; positivity

lemma each_layer (hA : Good A) {m : ℕ} (hm : 0 < m) :
    ∑ S ∈ layer (primes N) A m, ((m^2 * value S : ℕ):ℝ)⁻¹ ≤
      ((m:ℝ)^2)⁻¹ * (552 * ∏ p ∈ primes N, factor p) := by
  have h := average (primes_prime N) (layer_sub (primes N) A m)
    (layer_free (primes_prime N) hA hm)
  simp only [Nat.cast_mul, Nat.cast_pow, mul_inv, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Decompose each integer as a square times a squarefree integer.
It is enough to cover every summand at least once. -/
lemma harmonic_bound (ha : A ⊆ Icc 1 N) (hA : Good A) :
    ∑ n ∈ A, (n : ℝ)⁻¹ ≤ sqSum * (552 * ∏ p ∈ primes N, factor p) := by
  let D := (Icc 1 N).sigma (layer (primes N) A)
  calc
    _ ≤ ∑ n ∈ D.image recover, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (covers ha) (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ D, (recover x : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ ≤ ∑ m ∈ Icc 1 N, ((m:ℝ)^2)⁻¹ * (552 * ∏ p ∈ primes N, factor p) := by
      unfold D
      rw [sum_sigma]
      exact sum_le_sum (fun _ hm => each_layer hA (mem_Icc.mp hm).1)
    _ ≤ _ := by
      rw [← sum_mul]
      have hsum : Summable (fun m : ℕ => ((m:ℝ)^2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by decide)
      exact mul_le_mul_of_nonneg_right
        (hsum.sum_le_tsum _ (fun _ _ => by positivity))
        (mul_nonneg (by norm_num) (prod_nonneg fun p _ => (factor_pos p).le))

end Harmonic

/-! ## An Euler product estimate -/

section Zeta

noncomputable def invPow (s : ℝ) : ℕ →* ℝ where
  toFun n := ((n:ℝ)^s)⁻¹
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), mul_inv]

lemma invPow_nonneg (s : ℝ) (n : ℕ) : 0 ≤ invPow s n := by
  change 0 ≤ ((n:ℝ)^s)⁻¹
  positivity

lemma invPow_summable {s : ℝ} (hs : 1 < s) : Summable (invPow s) :=
  Real.summable_nat_rpow_inv.mpr hs

lemma odd_le_even {s : ℝ} (hs : 1 < s) :
    ∑' k : ℕ, invPow s (2*k+1) ≤ 1 + ∑' k : ℕ, invPow s (2*k) := by
  have h := invPow_summable hs
  have he : Summable (fun k : ℕ => invPow s (2*k)) :=
    h.comp_injective (i := fun k => 2*k) (by intro a b; dsimp; omega)
  have ho : Summable (fun k : ℕ => invPow s (2*k+1)) :=
    h.comp_injective (i := fun k => 2*k+1) (by intro a b; dsimp; omega)
  rw [ho.tsum_eq_zero_add, he.tsum_eq_zero_add, Nat.mul_zero, zero_add, map_one]
  apply add_le_add_right
  refine le_trans ?_ (le_add_of_nonneg_left (invPow_nonneg s 0))
  refine Summable.tsum_le_tsum ?_
    (ho.comp_injective (i := Nat.succ) Nat.succ_injective)
    (he.comp_injective (i := Nat.succ) Nat.succ_injective)
  intro k
  change ((((2*(k+1)+1 : ℕ) : ℝ)^s)⁻¹ ≤ (((2*(k+1) : ℕ):ℝ)^s)⁻¹)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ _) (by linarith)

/-- An elementary estimate by pairing the odd and even terms. -/
lemma series_le {t : ℝ} (ht : 0 < t) :
    ∑' n, invPow (1+t) n ≤ 1 + 1 / (Real.log 2 * t) := by
  have hs : 1 < 1+t := by linarith
  let f := invPow (1+t)
  let z := ∑' n, f n
  have h : Summable f := invPow_summable hs
  have he : Summable (fun k : ℕ => f (2*k)) :=
    h.comp_injective (i := fun k => 2*k) (by intro a b; dsimp; omega)
  have ho : Summable (fun k : ℕ => f (2*k+1)) :=
    h.comp_injective (i := fun k => 2*k+1) (by intro a b; dsimp; omega)
  have h₁ : z ≤ 1 + 2 * (f 2 * z) := by
    have heq : ∑' k, f (2*k) = f 2 * z := by
      simp_rw [map_mul]
      exact h.tsum_mul_left _
    have ho' : ∑' k, f (2*k+1) ≤ 1 + ∑' k, f (2*k) := odd_le_even hs
    have hsum : (∑' k, f (2*k)) + (∑' k, f (2*k+1)) = z := tsum_even_add_odd he ho
    linarith
  have hz : 0 ≤ z := tsum_nonneg (invPow_nonneg _)
  let a := Real.log 2 * t
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) ht
  have h₂ : 2 * f 2 ≤ 1 / (1 + a) := by
    change 2 * (((2:ℕ):ℝ) ^ (1+t))⁻¹ ≤ _
    rw [Nat.cast_ofNat, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_def_of_pos (by norm_num)]
    have he : 1 + a ≤ Real.exp (Real.log 2 * t) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hz' : z ≤ 1 + 1 / (1+a) * z := by nlinarith [mul_le_mul_of_nonneg_right h₂ hz]
  change z ≤ 1 + 1 / a
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hz'
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith

lemma euler_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) {t : ℝ} (ht : 0 < t) :
    ∏ p ∈ P, (1 - invPow (1+t) p)⁻¹ ≤ 1 + 1 / (Real.log 2 * t) := by
  have h := invPow_summable (show 1 < 1+t by linarith)
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers h P
  rw [filter_true_of_mem hP] at he
  rw [he]
  exact (h.tsum_subtype_le _ (Nat.factoredNumbers P) (invPow_nonneg _)).trans (series_le ht)

end Zeta

/-! ## Comparison of prime factors -/

section Product

variable {p N : ℕ} {t : ℝ}

lemma euler_pos (hp : Nat.Prime p) (ht : 0 < t) :
    0 < 1 - invPow (1+t) p := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpow := Real.one_lt_rpow hp' (show 0 < 1+t by linarith)
  change 0 < 1 - ((p:ℝ)^(1+t))⁻¹
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)

lemma small_power (hp : Nat.Prime p) (hpN : p ≤ N) (ht : 0 < t)
    (htN : Real.log N * t ≤ 1/1000) :
    (p:ℝ)^t ≤ 1000/999 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log hp' (show (p:ℝ) ≤ N by exact_mod_cast hpN)
  rw [Real.rpow_def_of_pos hp']
  calc
    _ ≤ Real.exp (1/1000) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlog ht.le).trans htN)
    _ ≤ 1 / (1 - (1:ℝ)/1000) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ = _ := by norm_num

lemma compare_term (hp : Nat.Prime p) (hpN : p ≤ N) (ht : 0 < t)
    (htN : Real.log N * t ≤ 1/1000) :
    (177:ℝ)/200/p ≤ (887:ℝ)/1000 * invPow (1+t) p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  change (177:ℝ)/200/p ≤ (887:ℝ)/1000 * ((p:ℝ)^(1+t))⁻¹
  rw [← div_eq_mul_inv, Real.rpow_add hp', Real.rpow_one]
  apply (div_le_div_iff₀ hp' (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (small_power hp hpN ht htN) hp'.le
  linarith

lemma compare_factor (hp : Nat.Prime p) (hpN : p ≤ N) (ht : 0 < t)
    (htN : Real.log N * t ≤ 1/1000) :
    factor p ≤ ((1 - invPow (1+t) p)⁻¹) ^ ((887:ℝ)/1000) := by
  have hh := euler_pos hp ht
  apply (Real.log_le_log_iff (factor_pos p) (by positivity)).mp
  rw [Real.log_rpow (by positivity), Real.log_inv]
  have h₁ := Real.log_le_sub_one_of_pos (factor_pos p)
  unfold factor at h₁
  have h₂ := Real.log_le_sub_one_of_pos hh
  unfold factor
  linarith [compare_term hp hpN ht htN]

lemma compare_product (ht : 0 < t) (htN : Real.log N * t ≤ 1/1000) :
    ∏ p ∈ primes N, factor p ≤ (1 + 1 / (Real.log 2 * t)) ^ ((887:ℝ)/1000) := by
  have h₀ (p) (hp : p ∈ primes N) : 0 ≤ (1 - invPow (1+t) p)⁻¹ :=
    (inv_pos.mpr (euler_pos (primes_prime N p hp) ht)).le
  calc
    _ ≤ ∏ p ∈ primes N, ((1 - invPow (1+t) p)⁻¹) ^ ((887:ℝ)/1000) := by
      apply prod_le_prod₀ (fun p _ => (factor_pos p).le)
      intro p hp
      have hpN := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      exact compare_factor (primes_prime N p hp) hpN ht htN
    _ ≤ _ := by
      rw [Real.finsetProd_rpow _ _ h₀]
      exact Real.rpow_le_rpow (prod_nonneg h₀) (euler_le (primes N) (primes_prime N) ht)
        (by norm_num)

lemma product_bound (hN : 1 ≤ Real.log N) :
    ∏ p ∈ primes N, factor p ≤ (2001 * Real.log N) ^ ((887:ℝ)/1000) := by
  have hL : 0 < Real.log N := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := 1 / (1000 * Real.log N)
  have ht : 0 < t := by unfold t; positivity
  have htN : Real.log N * t ≤ 1/1000 := by
    unfold t
    apply le_of_eq
    field_simp
  apply (compare_product ht htN).trans
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have h : 1 / (Real.log 2 * t) ≤ 2000 * Real.log N := by
    rw [div_le_iff₀ (by positivity)]
    unfold t
    field_simp
    linarith [Real.log_two_gt_d9]
  linarith

end Product

/-! ## Absorbing constants and comparing the exponents -/

section Limit

open Filter

lemma exponent_lt :
    (888:ℝ)/1000 < 3 / (2:ℝ)^((2:ℝ)/3) - 1 := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num)]
  norm_num [Real.rpow_two]

lemma eventual_bound :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → Good A →
      ∑ n ∈ A, (n:ℝ)⁻¹ ≤ Real.log (N:ℝ) ^ ((888:ℝ)/1000) := by
  let K := sqSum * 552 * (2001:ℝ) ^ ((887:ℝ)/1000)
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun N : ℕ => Real.log (N:ℝ) ^ ((1:ℝ)/1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 1000)).comp ht
  filter_upwards [ht.eventually_ge_atTop 1, ht'.eventually_ge_atTop K] with N hN hK
  intro A ha hA
  have hp : 0 < Real.log N := by linarith
  calc
    _ ≤ sqSum * (552 * ∏ p ∈ primes N, factor p) := harmonic_bound ha hA
    _ ≤ sqSum * (552 * (2001 * Real.log N) ^ ((887:ℝ)/1000)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (product_bound hN) (by norm_num)) sqSum_nonneg
    _ = K * Real.log N ^ ((887:ℝ)/1000) := by
      rw [Real.mul_rpow (by norm_num) hp.le]
      unfold K
      ring
    _ ≤ Real.log N ^ ((1:ℝ)/1000) * Real.log N ^ ((887:ℝ)/1000) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

end Limit

end Erdos856

theorem Conjectures.Erdos.P856 : ((
letI := Classical.propDecidable;
let HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧
    ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L;
let f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹};
∃ c : ℝ, 0 < c ∧ c < 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) - 1 ∧
  ∀ᶠ N : ℕ in Filter.atTop, f 3 N ≤ Real.log (N : ℝ) ^ c
)) := by
  refine ⟨(888:ℝ)/1000, by norm_num, Erdos856.exponent_lt, ?_⟩
  filter_upwards [Erdos856.eventual_bound] with N hN
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, by simp⟩
    rintro ⟨S, hS, hc, _⟩
    have he := Finset.card_le_card hS
    simp [hc] at he
  rintro _ ⟨A, ha, hA, rfl⟩
  exact hN A ha hA
