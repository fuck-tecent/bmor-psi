import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportLocal
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportWeights

/- MomentSplit -/
namespace Chowla02

open Finset

variable {ι : Type*} {G : Finset ι} {d : ι → ℕ} {m : ℕ}

/-- In case C one can exceed half the budget strictly. Remove entries
while the sum of the remaining entries still exceeds m. At the final
step either the last entry or the remaining sum exceeds m/2. -/
theorem moment_split_strict (ht : m < ∑ i ∈ G, d i) (hd : ∀ i ∈ G, d i ≤ m) :
    ∃ J ⊆ G, m < 2 * (∑ i ∈ J, d i) ∧ (∑ i ∈ J, d i) ≤ m := by
  classical
  induction G using Finset.induction_on with
  | empty => simp at ht
  | @insert i G hi ih =>
    rw [sum_insert hi] at ht
    have hdi := hd i (mem_insert_self i G)
    by_cases htail : m < ∑ j ∈ G, d j
    · obtain ⟨J, hJ, hlo, hhi⟩ := ih htail (fun j hj => hd j (mem_insert_of_mem hj))
      exact ⟨J, hJ.trans (subset_insert _ _), hlo, hhi⟩
    by_cases hhalf : m < 2 * d i
    · exact ⟨{i}, singleton_subset_iff.mpr (mem_insert_self i G),
        by rw [sum_singleton]; exact hhalf, by rw [sum_singleton]; exact hdi⟩
    exact ⟨G, subset_insert _ _, by omega, by omega⟩

theorem moment_split (ht : m < ∑ i ∈ G, d i) (hd : ∀ i ∈ G, d i ≤ m) :
    ∃ J ⊆ G, m ≤ 2 * (∑ i ∈ J, d i) ∧ (∑ i ∈ J, d i) ≤ m := by
  obtain ⟨J, hJ, hlo, hhi⟩ := moment_split_strict ht hd
  exact ⟨J, hJ, hlo.le, hhi⟩

/-- The total fits, one term alone exceeds the budget, or a proper
nonempty collection uses between half and all of the budget. -/
theorem moment_trichotomy (G : Finset ι) (d : ι → ℕ) (m : ℕ) :
    (∑ i ∈ G, d i) ≤ m ∨
    (∃ i ∈ G, m < d i) ∨
    (m < (∑ i ∈ G, d i) ∧ (∀ i ∈ G, d i ≤ m) ∧
      ∃ J ⊆ G, J.Nonempty ∧ J ≠ G ∧
        m < 2 * (∑ i ∈ J, d i) ∧ (∑ i ∈ J, d i) ≤ m) := by
  classical
  rcases le_or_gt (∑ i ∈ G, d i) m with h | ht
  · exact Or.inl h
  right
  by_cases h : ∃ i ∈ G, m < d i
  · exact Or.inl h
  have hd : ∀ i ∈ G, d i ≤ m := fun i hi => le_of_not_gt fun he => h ⟨i, hi, he⟩
  obtain ⟨J, hJ, hlo, hhi⟩ := moment_split_strict ht hd
  refine Or.inr ⟨ht, hd, J, hJ, ?_, ?_, hlo, hhi⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at hlo
  · intro he
    rw [he] at hhi
    exact ht.not_ge hhi

end Chowla02

/- MomentPairs -/
namespace Chowla02

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {n r : ℕ}

/-- A value in an even-multiplicity tuple occurs at least twice. -/
theorem even_tuple_support (a : Fin (2 * r) → X)
    (ha : ∀ y : X, Even ((univ.filter fun i => a i = y).card)) :
    (univ.image a).card ≤ r := by
  have h : (univ.image a).card * 2 ≤ 2 * r := by
    calc
      (univ.image a).card * 2 = ∑ _y ∈ univ.image a, 2 := by
        rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨i, hi, he⟩ := mem_image.mp hy
        have hp : 0 < (univ.filter fun j => a j = y).card :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
        obtain ⟨k, hk⟩ := ha y
        omega
      _ = 2 * r := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  omega

/-- Encode a tuple with at most r different values by n labels and a table
of r values. A first entry fills unused slots, so X need not be inhabited. -/
theorem tuple_card_of_small_support [Fintype X] (hn : 0 < n)
    (S : Finset (Fin n → X)) (hs : ∀ a ∈ S, (univ.image a).card ≤ r) :
    S.card ≤ r^n * (Fintype.card X)^r := by
  let decode := fun z : (Fin n → Fin r) × (Fin r → X) => z.2 ∘ z.1
  have hsub : S ⊆ univ.image decode := by
    intro a ha
    let T := univ.image a
    have hT : Fintype.card T ≤ Fintype.card (Fin r) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hs a ha
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hT
    let f := fun i : Fin n => (⟨a i, mem_image_of_mem a (mem_univ i)⟩ : T)
    let base := fun _ : Fin r => a ⟨0, hn⟩
    let g : Fin r → X := Function.extend e Subtype.val base
    refine mem_image.mpr ⟨(e ∘ f, g), mem_univ _, ?_⟩
    funext i
    exact e.injective.extend_apply Subtype.val base (f i)
  calc
    S.card ≤ (univ.image decode).card := card_le_card hsub
    _ ≤ (univ : Finset ((Fin n → Fin r) × (Fin r → X))).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

/-- Short support alone suffices for the moment count, including r = 0. -/
theorem moment_support_card (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X => (univ.image a).card ≤ r)).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  by_cases h : r = 0
  · subst r
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · refine tuple_card_of_small_support (by omega) _ ?_
    exact fun _ ha => (mem_filter.mp ha).2

/-- Diagonal tuples in the 2r-th moment, with the sharper label count r^(2r). -/
theorem moment_pairs_card_sharp (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X =>
      ∀ y : X, Even ((univ.filter fun i => a i = y).card))).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  refine le_trans (card_le_card ?_) (moment_support_card X r)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, even_tuple_support a (mem_filter.mp ha).2⟩

theorem moment_pairs_card (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X =>
      ∀ y : X, Even ((univ.filter fun i => a i = y).card))).card ≤
        (2 * r)^(2 * r) * (Fintype.card X)^r :=
  (moment_pairs_card_sharp X r).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : r ≤ 2 * r) _))

end Chowla02

/- MomentLift -/
namespace Chowla02

open Finset
open scoped Classical

/-- Lift a tuple count through a map whose fibers have at most K elements.
Only labels actually occurring in the image of π need to be counted. -/
theorem moment_lift_card {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {r K : ℕ} (π : X → Y) (hπ : ∀ y : Y, (univ.filter fun x => π x = y).card ≤ K)
    (S : Finset (Fin (2*r) → X))
    (hs : ∀ a ∈ S, (univ.image (π ∘ a)).card ≤ r) :
    S.card ≤ r^(2*r) * (univ.image π).card^r * K^(2*r) := by
  let T := univ.image π
  let B := univ.filter (fun b : Fin (2*r) → T => (univ.image b).card ≤ r)
  let lifts := fun b : Fin (2*r) → T =>
    Fintype.piFinset (fun i => univ.filter (fun x : X => π x = (b i).val))
  have hsub : S ⊆ B.biUnion lifts := by
    intro a ha
    let b := fun i => (⟨π (a i), mem_image_of_mem π (mem_univ _)⟩ : T)
    have hb : (univ.image b).card ≤ r := by
      rw [← card_image_of_injective _ (Subtype.val_injective (p := fun y => y ∈ T)),
        image_image]
      exact hs a ha
    refine mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩, ?_⟩
    exact Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have hcount : B.card ≤ r^(2*r) * T.card^r := by
    rw [← Fintype.card_coe T]
    exact moment_support_card T r
  refine (card_le_card hsub).trans
    ((card_biUnion_le_card_mul B lifts (K^(2*r)) ?_).trans (Nat.mul_le_mul_right _ hcount))
  intro b _
  unfold lifts
  rw [Fintype.card_piFinset]
  exact (prod_le_pow_card _ _ K fun i _ => hπ (b i).val).trans_eq
    (by rw [card_univ, Fintype.card_fin])

end Chowla02

/- MomentOrbit -/
namespace Chowla02
open Finset
open scoped Classical

variable {X Y F ι : Type} [DecidableEq Y] [DecidableEq F] [Fintype ι] [Nonempty ι]
    {r : ℕ}

/-- Each row consists of distinct shifts. Coincidences between rows imply
equal labels. Thus a fully paired grid has no label occurring in just one row. -/
theorem grid_support (π : X → Y) (w : X → ι → F)
    (hin : ∀ x, Function.Injective (w x))
    (heq : ∀ x x' j j', w x j = w x' j' → π x = π x')
    (a : Fin (2*r) → X)
    (hp : ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        w (a ij.1) ij.2 = y).card)) :
    (univ.image (π ∘ a)).card ≤ r := by
  let f := π ∘ a
  have hr (y : Y) (hy : y ∈ univ.image f) :
      2 ≤ (univ.filter fun i => f i = y).card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    obtain ⟨j⟩ := ‹Nonempty ι›
    have htwo : ∃ i' : Fin (2*r), i' ≠ i ∧ f i' = f i := by
      by_contra! hu
      have hs : (univ.filter fun ij : Fin (2*r) × ι =>
          w (a ij.1) ij.2 = w (a i) j) = {(i, j)} := by
        ext ⟨k,l⟩
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
        constructor
        · intro h
          have hk : k = i := by
            by_contra hki
            exact hu k hki (heq _ _ _ _ h)
          subst k
          exact ⟨rfl, hin _ h⟩
        · rintro ⟨rfl,rfl⟩
          rfl
      have he := hp (w (a i) j)
      rw [hs, card_singleton] at he
      exact Nat.not_even_one he
    obtain ⟨k, hki, hk⟩ := htwo
    have hsub : ({k,i} : Finset _) ⊆ univ.filter (fun u => f u = f i) := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [*]
    exact (card_pair hki).symm.le.trans (card_le_card hsub)
  have hc : (univ.image f).card * 2 ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ univ.image f, 2 := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image f, (univ.filter fun i => f i = y).card := sum_le_sum hr
      _ = _ := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  change (univ.image f).card ≤ r
  omega


/-- Project rows modulo a subgroup containing the shifts. Pairings can
connect different shifts and need not give equal row parameters. -/
theorem grid_paired_card [Fintype X] [AddCommGroup F] [Fintype F] {K : ℕ}
    (φ : X → F) (hφ : ∀ y, (univ.filter fun x => φ x = y).card ≤ K)
    (H : AddSubgroup F) [Fintype H] (s : ι → F) (hs : Function.Injective s)
    (hm : ∀ j, s j ∈ H) (S : Finset (Fin (2*r) → X))
    (hp : ∀ a ∈ S, ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        φ (a ij.1) + s ij.2 = y).card)) :
    S.card ≤ r^(2*r) * (univ.image φ).card^r * (Fintype.card H * K)^(2*r) := by
  let q : F → F ⧸ H := QuotientAddGroup.mk
  let _ : Fintype (F ⧸ H) := Fintype.ofSurjective q QuotientAddGroup.mk_surjective
  let π := q ∘ φ
  have heq (x x' : X) (j j' : ι) (he : φ x + s j = φ x' + s j') : π x = π x' := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [show φ x - φ x' = s j' - s j from sub_eq_sub_iff_add_eq_add.mpr
      (by rw [add_comm (s j')]; exact he)]
    exact H.sub_mem (hm j') (hm j)
  have hπ (y : F ⧸ H) : (univ.filter fun x => π x = y).card ≤ Fintype.card H * K := by
    obtain ⟨z, rfl⟩ := (show Function.Surjective q from QuotientAddGroup.mk_surjective) y
    let T := fun h : H => univ.filter (fun x => φ x = h.val + z)
    have hsub : (univ.filter fun x => π x = q z) ⊆ univ.biUnion T := by
      intro x hx
      have hh : φ x - z ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨⟨_, hh⟩, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, (sub_add_cancel (φ x) z).symm⟩⟩
    rw [← card_univ (α := H)]
    exact (card_le_card hsub).trans (card_biUnion_le_card_mul univ T K (fun h _ => hφ _))
  have hcount := moment_lift_card π hπ S (fun a ha =>
    grid_support π (fun x j => φ x + s j) (fun _ _ _ h => hs (add_left_cancel h)) heq a (hp a ha))
  have hcard : (univ.image π).card ≤ (univ.image φ).card := by
    unfold π
    rw [← image_image]
    exact card_image_le
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _)))

end Chowla02

/- MomentShifts -/
namespace Chowla02

open Finset
open scoped Classical

/-- The additive subgroup spanned over the prime field by the increments.
Its size depends on the number of increments, even when all subset sums
are used as shifts. -/
theorem moment_shift_subgroup {F J : Type*} [Field F] [Fintype J]
    (hF : ringChar F = 3) (h : J → F) :
    ∃ H : AddSubgroup F, Nat.card H ≤ 3^(Fintype.card J) ∧
      ∀ S : Finset J, (∑ j ∈ S, h j) ∈ H := by
  let : CharP F 3 := ringChar.of_eq hF
  let c : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  let f : (J → ZMod 3) →+ F :=
    { toFun := fun v => ∑ j, c (v j) * h j
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib] }
  refine ⟨f.range, ?_, ?_⟩
  · have hc := Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    rw [Nat.card_eq_fintype_card (α := J → ZMod 3), Fintype.card_fun, ZMod.card] at hc
    exact hc
  · intro S
    refine ⟨(fun j => if j ∈ S then 1 else 0), ?_⟩
    change (∑ j, c (if j ∈ S then 1 else 0) * h j) = ∑ j ∈ S, h j
    simp [apply_ite, ite_mul]

/-- Combine the subgroup size with the orbit count. Any choice of distinct
subset sums is allowed, in particular the full grid of binary shifts. -/
theorem grid_subset_sum_paired_card {F J X ι : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype J] [Fintype X] [Fintype ι] [Nonempty ι] {r K : ℕ}
    (hF : ringChar F = 3) (h : J → F) (E : ι → Finset J)
    (hs : Function.Injective (fun i => ∑ j ∈ E i, h j))
    (φ : X → F) (hφ : ∀ y, (univ.filter fun x => φ x = y).card ≤ K)
    (S : Finset (Fin (2*r) → X))
    (hp : ∀ a ∈ S, ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
      φ (a ij.1) + (∑ j ∈ E ij.2, h j) = y).card)) :
    S.card ≤ r^(2*r) * (univ.image φ).card^r * (3^(Fintype.card J) * K)^(2*r) := by
  obtain ⟨H, hc, hm⟩ := moment_shift_subgroup hF h
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hc
  have hgrid := grid_paired_card φ hφ H (fun i => ∑ j ∈ E i, h j) hs
    (fun i => hm (E i)) S hp
  exact hgrid.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right K hc) _))

end Chowla02

/- MomentLocal -/
namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- The roots of the factors x + a i are the negatives of the shifts. -/
def momentMultiplicity (a : Fin (2 * r) → F) (y : F) : ℕ :=
  (univ.filter fun i => -a i = y).card

noncomputable def momentOddRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => ¬ Even (momentMultiplicity a y)

noncomputable def momentEvenRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => 0 < momentMultiplicity a y ∧ Even (momentMultiplicity a y)

theorem momentOddRoots_empty_iff (a : Fin (2 * r) → F) :
    momentOddRoots a = ∅ ↔ ∀ y : F, Even ((univ.filter fun i => a i = y).card) := by
  constructor
  · intro he y
    have h : Even (momentMultiplicity a (-y)) := by
      by_contra hn
      have hm : -y ∈ momentOddRoots a := mem_filter.mpr ⟨mem_univ _, hn⟩
      rw [he] at hm
      exact (notMem_empty _ hm).elim
    simpa only [momentMultiplicity, neg_inj] using h
  · intro he
    apply eq_empty_of_forall_notMem
    intro y hy
    apply (mem_filter.mp hy).2
    simpa only [momentMultiplicity, neg_eq_iff_eq_neg] using he (-y)

theorem momentMultiplicity_sum (a : Fin (2 * r) → F) :
    ∑ y : F, momentMultiplicity a y = 2 * r := by
  simpa only [momentMultiplicity, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin]
    using sum_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun _ => (1 : ℕ))

theorem moment_root_cards (a : Fin (2 * r) → F) :
    (momentOddRoots a).card ≤ 2 * r ∧ (momentEvenRoots a).card ≤ r := by
  have count (s : Finset F) (m : ℕ) (hm : ∀ y ∈ s, m ≤ momentMultiplicity a y) :
      s.card * m ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ s, m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ s, momentMultiplicity a y := sum_le_sum hm
      _ ≤ ∑ y : F, momentMultiplicity a y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = _ := momentMultiplicity_sum a
  have hu := count (momentOddRoots a) 1 (by
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [Nat.even_iff] at h
    omega)
  have he := count (momentEvenRoots a) 2 (by
    intro y hy
    obtain ⟨hp, hh⟩ := (mem_filter.mp hy).2
    rw [Nat.even_iff] at hh
    omega)
  omega

/-- At a positive even multiplicity the square retains the zero at the
root. Odd multiplicities can be replaced by one, including at zero. -/
private theorem quad_power_restrict (z : F) (m : ℕ) :
    quadraticChar F (z ^ m) =
      quadraticChar F ((if ¬ Even m then z else 1) *
        (if 0 < m ∧ Even m then z else 1) ^ 2) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases he : Even m
  · rw [ite_eq_right (not_not.mpr he), ite_eq_left (And.intro (Nat.pos_of_ne_zero hm) he), one_mul]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) := by rw [Nat.even_iff] at he; omega
    rw [h, pow_mul, map_pow, quadraticChar_sq_one' hz, one_pow]
  · rw [ite_eq_left he, ite_eq_right (fun h => he h.2), one_pow, mul_one]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) + 1 := by rw [Nat.even_iff] at he; omega
    rw [h, pow_succ, pow_mul, map_mul, map_pow, quadraticChar_sq_one' hz, one_pow, one_mul]

theorem moment_char_factor (a : Fin (2 * r) → F) (x : F) :
    quadraticChar F (∏ i, (x + a i)) =
      quadraticChar F ((∏ y ∈ momentOddRoots a, (x - y)) *
        (∏ y ∈ momentEvenRoots a, (x - y)) ^ 2) := by
  have hg : (∏ i, (x + a i)) = ∏ y : F, (x - y) ^ momentMultiplicity a y := by
    simpa only [momentMultiplicity, prod_const, sub_neg_eq_add] using
      (prod_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun y => x - y)).symm
  rw [hg, momentOddRoots, momentEvenRoots, prod_filter, prod_filter,
    ← prod_pow, ← prod_mul_distrib, map_prod, map_prod]
  exact prod_congr rfl fun y _ => quad_power_restrict (x - y) (momentMultiplicity a y)

/-- Distinct odd roots enter the Stepanov estimate. The loss from even
multiplicities is at most one per distinct positive even root. -/
theorem moment_local_roots (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (hU : (momentOddRoots a).Nonempty) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      16 * ((momentOddRoots a).card : ℝ) * Real.sqrt (Fintype.card F) +
        (momentEvenRoots a).card := by
  have hsq := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le
    (by omega : ringChar F ≠ 2) hU
  simp_rw [moment_char_factor a]
  let g (x : F) := ∏ y ∈ momentEvenRoots a, (x - y)
  have hg (x : F) (hx : g x = 0) : x ∈ momentEvenRoots a := by
    obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hx
    exact (sub_eq_zero.mp he).symm ▸ hy
  exact (quad_remove_square (fun x => ∏ y ∈ momentOddRoots a, (x - y))
    g (momentEvenRoots a) hg).trans (add_le_add hsq le_rfl)

theorem moment_local (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun i => a i = y).card)) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      33 * (r : ℝ) * Real.sqrt (Fintype.card F) := by
  have hu := nonempty_iff_ne_empty.mpr (mt (momentOddRoots_empty_iff a).mp ha)
  obtain ⟨ho, he⟩ := moment_root_cards a
  have ho' : ((momentOddRoots a).card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast ho
  have he' : ((momentEvenRoots a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast he
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fintype.card_pos (α := F)))
  refine (moment_local_roots hF a hu).trans ?_
  calc
    _ ≤ 16 * (2 * (r : ℝ)) * Real.sqrt (Fintype.card F) +
        (r : ℝ) * Real.sqrt (Fintype.card F) :=
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho' (by norm_num))
        (Real.sqrt_nonneg _)) (he'.trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hs)))
    _ = _ := by ring

theorem moment_local_nonempty (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (hU : (momentOddRoots a).Nonempty) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      33 * (r : ℝ) * Real.sqrt (Fintype.card F) :=
  moment_local hF a (fun he => hU.ne_empty ((momentOddRoots_empty_iff a).mpr he))

/-- On the all-even diagonal the character is exactly the indicator
of the complement of the positive even root set. -/
theorem moment_local_even (a : Fin (2 * r) → F)
    (ha : ∀ y : F, Even ((univ.filter fun i => a i = y).card)) :
    (∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)) =
      (Fintype.card F : ℝ) - (momentEvenRoots a).card := by
  have hU := (momentOddRoots_empty_iff a).mpr ha
  calc
    _ = ∑ x : F, ((1 : ℝ) - if x ∈ momentEvenRoots a then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rw [moment_char_factor a, hU, prod_empty, one_mul]
      by_cases hx : x ∈ momentEvenRoots a
      · have hz : ∏ y ∈ momentEvenRoots a, (x - y) = 0 :=
          prod_eq_zero_iff.mpr ⟨x, hx, sub_self x⟩
        simp [hx, hz]
      · have hn : ∏ y ∈ momentEvenRoots a, (x - y) ≠ 0 := by
          intro hz
          obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hz
          exact hx ((sub_eq_zero.mp he).symm ▸ hy)
        simp [hx, quadraticChar_sq_one' hn]
    _ = _ := by
      rw [sum_sub_distrib, sum_ite_mem_eq (momentEvenRoots a) (fun _ => (1 : ℝ))]
      simp

theorem moment_local_trivial (a : Fin (2 * r) → F) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤ (Fintype.card F : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul univ
    (fun x : F => |(quadraticChar F (∏ i, (x + a i)) : ℝ)|) 1
    (fun _ _ => quad_abs_le_one _)

theorem moment_local_cases (hF : ringChar F = 3) (a : Fin (2 * r) → F) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      if (∀ y : F, Even ((univ.filter fun i => a i = y).card)) then
        (Fintype.card F : ℝ) else 33 * (r : ℝ) * Real.sqrt (Fintype.card F) := by
  split
  · exact moment_local_trivial a
  · exact moment_local hF a ‹_›

end Chowla02

/- MomentGrid -/
namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ι : Type*} [Fintype ι] {r : ℕ}

omit [Field F] [Fintype F] in
/-- Reindexing does not change the multiplicity of any shift. -/
private theorem moment_grid_mult (a : Fin (2 * r) → ι → F)
    (e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι))) (y : F) :
    (univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card =
      (univ.filter fun k => a (e.symm k).1 (e.symm k).2 = y).card := by
  calc
    _ = ∑ ij : Fin (2 * r) × ι, if a ij.1 ij.2 = y then (1 : ℕ) else 0 := by simp
    _ = ∑ k, if a (e.symm k).1 (e.symm k).2 = y then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ fun ij => by simp only [e.symm_apply_apply]
    _ = _ := by simp

private theorem moment_grid_sum (a : Fin (2 * r) → ι → F)
    (e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι))) :
    (∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)) =
      ∑ x : F, (quadraticChar F (∏ k, (x + a (e.symm k).1 (e.symm k).2)) : ℝ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [map_prod, Int.cast_prod, ← Fintype.prod_prod_type'
    (fun i j => (quadraticChar F (x + a i j) : ℝ))]
  exact Fintype.prod_equiv e _ _ fun ij => by simp only [e.symm_apply_apply]

theorem moment_grid (hF : ringChar F = 3) (a : Fin (2 * r) → ι → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card)) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤
      33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card F) := by
  let e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, mul_assoc])
  rw [moment_grid_sum a e, mul_assoc (33 : ℝ) (r : ℝ), ← Nat.cast_mul]
  apply moment_local hF (fun k => a (e.symm k).1 (e.symm k).2)
  intro he
  apply ha
  intro y
  rw [moment_grid_mult a e y]
  exact he y

theorem moment_grid_trivial (a : Fin (2 * r) → ι → F) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤ (Fintype.card F : ℝ) := by
  let e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, mul_assoc])
  rw [moment_grid_sum a e]
  exact moment_local_trivial (fun k => a (e.symm k).1 (e.symm k).2)

theorem moment_grid_cases (hF : ringChar F = 3) (a : Fin (2 * r) → ι → F) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤
      if (∀ y : F, Even ((univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card))
      then (Fintype.card F : ℝ) else
        33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card F) := by
  split
  · exact moment_grid_trivial a
  · exact moment_grid hF a ‹_›

end Chowla02

/- MomentExpand -/
namespace Chowla02

open Finset

variable {A : Type*} [Fintype A]

/-- Each ordered tuple occurs once, with repeated entries allowed. -/
theorem moment_expand_eq {X : Type*} [Fintype X] (f : X → A → ℝ) (p : ℕ) :
    ∑ x : X, |∑ a : A, f x a| ^ (2 * p) =
      ∑ u : Fin (2 * p) → A, ∑ x : X, ∏ i, f x (u i) := by
  simp_rw [pow_abs_two_mul, Fintype.sum_pow]
  rw [Finset.sum_comm]

/-- Take absolute values only after the complete sum in x. -/
theorem moment_expand_le {X : Type*} [Fintype X] (f : X → A → ℝ) (p : ℕ) :
    ∑ x : X, |∑ a : A, f x a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, |∑ x : X, ∏ i, f x (u i)| := by
  rw [moment_expand_eq]
  exact sum_le_sum fun _ _ => le_abs_self _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- After CRT identifies the complete residue space with its local
coordinates, independent factors separate exactly. -/
theorem moment_crt_factor (f : (i : ι) → X i → ℝ) :
    (∑ x : (i : ι) → X i, ∏ i, f i (x i)) = ∏ i, ∑ y : X i, f i y :=
  (Fintype.prod_sum f).symm

omit [Fintype A] in
theorem moment_crt_term (f : (i : ι) → X i → A → ℝ) {n : ℕ} (u : Fin n → A) :
    (∑ x : (i : ι) → X i, ∏ j, ∏ i, f i (x i) (u j)) =
      ∏ i, ∑ y : X i, ∏ j, f i y (u j) := by
  calc
    _ = ∑ x : (i : ι) → X i, ∏ i, ∏ j, f i (x i) (u j) :=
      sum_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := moment_crt_factor (fun i y => ∏ j, f i y (u j))

/-- The tuple u is shared across the local factors. -/
theorem moment_crt_eq (f : (i : ι) → X i → A → ℝ) (p : ℕ) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) =
      ∑ u : Fin (2 * p) → A, ∏ i, ∑ y : X i, ∏ j, f i y (u j) := by
  rw [moment_expand_eq (fun x : (i : ι) → X i => fun a => ∏ i, f i (x i) a)]
  exact sum_congr rfl fun u _ => moment_crt_term f u

theorem moment_crt_le (f : (i : ι) → X i → A → ℝ) (p : ℕ) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, ∏ i, |∑ y : X i, ∏ j, f i y (u j)| := by
  rw [moment_crt_eq]
  refine sum_le_sum fun u _ => ?_
  rw [← Finset.abs_prod]
  exact le_abs_self _

/-- Local estimates may depend on the entire tuple, including its
individual collision pattern in the i-th residue space. -/
theorem moment_crt_bound (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (B : ι → (Fin (2 * p) → A) → ℝ)
    (hB : ∀ i u, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i u) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, ∏ i, B i u := by
  refine (moment_crt_le f p).trans (sum_le_sum fun u _ => ?_)
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB i u)

/-- On exceptional tuples the individual summands are only bounded by one.
Every other tuple receives the supplied local complete-sum bounds. -/
theorem moment_crt_exceptional (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (S : Finset (Fin (2 * p) → A)) (B : ι → ℝ)
    (hf : ∀ i y a, |f i y a| ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hgood : ∀ u : Fin (2 * p) → A, u ∉ S →
      ∀ i, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      (S.card : ℝ) * (∏ i, (Fintype.card (X i) : ℝ)) +
      (Fintype.card A : ℝ) ^ (2 * p) * (∏ i, B i) := by
  classical
  refine (moment_crt_le f p).trans ?_
  rw [← sum_add_sum_compl S]
  apply add_le_add
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u _ =>
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _y : X i, (1 : ℝ) := by
        refine sum_le_sum fun y _ => ?_
        rw [Finset.abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf i y (u j))
      _ = _ := by simp
  · calc
      _ ≤ ∑ _u ∈ Sᶜ, ∏ i, B i :=
        sum_le_sum fun u hu => prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => hgood u (mem_compl.mp hu) i)
      _ ≤ ∑ _u : Fin (2 * p) → A, ∏ i, B i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          prod_nonneg fun i _ => hB i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

/-- The normalized moment pays for the exceptional set in proportion
to its density in the space of ordered tuples. -/
theorem moment_crt_average [Nonempty A] (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (S : Finset (Fin (2 * p) → A)) (B : ι → ℝ)
    (hf : ∀ i y a, |f i y a| ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hgood : ∀ u : Fin (2 * p) → A, u ∉ S →
      ∀ i, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i) :
    ∑ x : (i : ι) → X i,
      |(Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      (S.card : ℝ) / (Fintype.card A : ℝ) ^ (2 * p) * (∏ i, (Fintype.card (X i) : ℝ)) +
      ∏ i, B i := by
  have ha : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [abs_mul, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow, ← Finset.mul_sum]
  apply (inv_mul_le_iff₀ (pow_pos ha (2 * p))).mpr
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (pow_pos ha (2 * p)).ne']
  exact moment_crt_exceptional f p S B hf hB hgood

end Chowla02

/- MomentHolder -/
namespace Chowla02

open Finset

variable {X : Type*} [Fintype X]

/-- Jensen moves the p-th power inside a probability average. Squaring
then separates the collision probability from the complete moment. -/
theorem moment_holder (ν f : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1)
    (p : ℕ) (hp : 0 < p) :
    (∑ x, ν x * |f x|) ^ (2 * p) ≤ (∑ x, ν x ^ 2) * ∑ x, |f x| ^ (2 * p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) (q + 1)).map_sum_le
    (w := ν) (p := fun x => |f x|) (fun x _ => hν x) hm (fun x _ => abs_nonneg (f x))
  simp only [smul_eq_mul] at hj
  have hpos : 0 ≤ ∑ x, ν x * |f x| :=
    sum_nonneg fun x _ => mul_nonneg (hν x) (abs_nonneg _)
  rw [Nat.mul_comm 2 (q + 1)]
  simp only [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hpos (q + 1)) hj 2).trans
    (sum_mul_sq_le_sq_mul_sq univ ν (fun x => |f x| ^ (q + 1)))

theorem moment_holder_bound (ν f : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1)
    {p : ℕ} (hp : 0 < p) {C B : ℝ}
    (hc : (∑ x, ν x ^ 2) ≤ C) (hb : (∑ x, |f x| ^ (2 * p)) ≤ B) :
    (∑ x, ν x * |f x|) ^ (2 * p) ≤ C * B :=
  (moment_holder ν f hν hm p hp).trans
    (mul_le_mul hc hb (sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
      ((sum_nonneg fun x _ => sq_nonneg (ν x)).trans hc))

end Chowla02

/- MomentBox -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {B : ℕ} [Fintype (V3 B)] {P : R3}

/-- A nonempty fiber of reduction modulo P consists of one translate of
the multiples P*q with q of degree less than B - deg P. Truncated natural
subtraction handles B ≤ deg P, when the only choice of q is zero. -/
theorem moment_box_fiber_eq (hP : P ≠ 0) (x : V3 B) :
    (univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = AdjoinRoot.mk P x.val).card =
      3 ^ (B - P.natDegree) := by
  let _ := boxFintype (B - P.natDegree)
  let S := univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = AdjoinRoot.mk P x.val
  let g : V3 (B - P.natDegree) → R3 := fun q => x.val + P * q.val
  have hg : Function.Injective g := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ hP (add_left_cancel he))
  have he : S.image (fun v => v.val) = univ.image g := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      have hd : P ∣ v.val - x.val := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hv).2
      obtain ⟨q, hq⟩ := hd
      have hmem : q ∈ degreeLT (ZMod 3) (B - P.natDegree) := by
        by_cases hz : q = 0
        · rw [hz]
          exact Submodule.zero_mem _
        have hsub := (degreeLT (ZMod 3) B).sub_mem v.property x.property
        rw [hq, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hP hz),
          natDegree_mul hP hz] at hsub
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
        omega
      refine mem_image.mpr ⟨⟨q, hmem⟩, mem_univ _, ?_⟩
      change x.val + P * q = v.val
      rw [← hq, add_sub_cancel]
    · intro hu
      obtain ⟨q, _, rfl⟩ := mem_image.mp hu
      have hm : P * q.val ∈ degreeLT (ZMod 3) B := by
        by_cases hz : q.val = 0
        · rw [hz, mul_zero]
          exact Submodule.zero_mem _
        have hqd : q.val.natDegree < B - P.natDegree :=
          (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp q.property)
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hP hz),
          natDegree_mul hP hz]
        omega
      let v : V3 B := ⟨g q, (degreeLT (ZMod 3) B).add_mem x.property hm⟩
      refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      change AdjoinRoot.mk P (x.val + P * q.val) = AdjoinRoot.mk P x.val
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hcard := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ hg,
    card_univ, degreeLT_card_three] at hcard
  exact hcard

theorem moment_box_fiber_card (B : ℕ) [Fintype (V3 B)] (hP : Irreducible P)
    (y : AdjoinRoot P) :
    (univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = y).card ≤
      3 ^ (B - P.natDegree) := by
  let S := univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = y
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · change S.card ≤ _
    rw [he, card_empty]
    exact Nat.zero_le _
  have hy : AdjoinRoot.mk P v.val = y := (mem_filter.mp hv).2
  rw [← hy]
  exact (moment_box_fiber_eq hP.ne_zero v).le

theorem moment_box_image_eq (B : ℕ) [Fintype (V3 B)] (hP : P ≠ 0) :
    (univ.image fun v : V3 B => AdjoinRoot.mk P v.val).card = 3 ^ min B P.natDegree := by
  let f : V3 B → AdjoinRoot P := fun v => AdjoinRoot.mk P v.val
  have htotal : (univ.image f).card * 3 ^ (B - P.natDegree) = 3 ^ B := by
    calc
      _ = ∑ _y ∈ univ.image f, 3 ^ (B - P.natDegree) := by rw [sum_const, smul_eq_mul]
      _ = ∑ y ∈ univ.image f, (univ.filter fun v => f v = y).card := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨v, _, rfl⟩ := mem_image.mp hy
        exact (moment_box_fiber_eq hP v).symm
      _ = (univ : Finset (V3 B)).card := (card_eq_sum_card_image f univ).symm
      _ = _ := by rw [card_univ, degreeLT_card_three]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 ^ (B - P.natDegree) by positivity)
  rw [← pow_add, show min B P.natDegree + (B - P.natDegree) = B by omega]
  exact htotal

theorem moment_box_image_card (B : ℕ) [Fintype (V3 B)] (hP : Irreducible P) :
    (univ.image fun v : V3 B => AdjoinRoot.mk P v.val).card ≤ 3 ^ min B P.natDegree :=
  (moment_box_image_eq B hP.ne_zero).le

end Chowla02

/- MomentBound -/
namespace Chowla02
open Finset
open scoped Classical

variable {I X ι : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  [Fintype ι] [Nonempty ι] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, DecidableEq (F i)]

/-- Complete moments for products of quadratic characters after differencing.
For each local field the shifts are distinct and contained in a small subgroup.
The first term charges all tuples fully paired at at least one local field.
The second term uses Stepanov in every local field. -/
theorem shifted_moment_bound (r : ℕ) (hF : ∀ i, ringChar (F i) = 3)
    (φ : X → (i : I) → F i) (K : I → ℕ)
    (hφ : ∀ i y, (univ.filter fun x => φ x i = y).card ≤ K i)
    (H : ∀ i, AddSubgroup (F i)) [∀ i, Fintype (H i)]
    (s : ∀ i, ι → F i) (hs : ∀ i, Function.Injective (s i))
    (hm : ∀ i j, s i j ∈ H i) :
    ∑ x : (i : I) → F i,
      |(Fintype.card X : ℝ)⁻¹ * ∑ a : X, ∏ i, ∏ j,
        (quadraticChar (F i) (x i + (φ a i + s i j)) : ℝ)| ^ (2 * r) ≤
      (↑(∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
        (Fintype.card (H i) * K i)^(2*r)) : ℝ) / (Fintype.card X : ℝ)^(2*r) *
        (∏ i, (Fintype.card (F i) : ℝ)) +
      ∏ i, 33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card (F i)) := by
  let T (i : I) := univ.filter fun a : Fin (2*r) → X =>
    ∀ y : F i, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        φ (a ij.1) i + s i ij.2 = y).card)
  let S := univ.biUnion T
  have hc : S.card ≤ ∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
      (Fintype.card (H i) * K i)^(2*r) := by
    refine (card_biUnion_le).trans (sum_le_sum fun i _ => ?_)
    exact grid_paired_card (fun a => φ a i) (hφ i) (H i) (s i) (hs i) (hm i)
      (T i) fun a ha => (mem_filter.mp ha).2
  let f (i : I) (y : F i) (a : X) :=
    ∏ j, (quadraticChar (F i) (y + (φ a i + s i j)) : ℝ)
  let B (i : I) := 33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card (F i))
  have hf (i : I) (y : F i) (a : X) : |f i y a| ≤ 1 := by
    unfold f
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => quad_abs_le_one _
  have hb (i : I) : 0 ≤ B i := by unfold B; positivity
  have hg (u : Fin (2*r) → X) (hu : u ∉ S) (i : I) :
      |∑ y : F i, ∏ j, f i y (u j)| ≤ B i := by
    refine moment_grid (hF i) (fun k l => φ (u k) i + s i l) ?_
    intro he
    exact hu (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  refine (moment_crt_average f r S B hf hb hg).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hc) (by positivity)) (by positivity)

end Chowla02

/- MomentSave -/
namespace Chowla02
open Finset
open scoped Classical

theorem paired_budget {Y K H C D A : ℕ} (r : ℕ)
    (ha : Y * K ≤ A) (hd : D * K ≤ A) (hh : H ≤ C) :
    r^(2*r) * Y^r * (H*K)^(2*r) * D^r ≤ (r*C)^(2*r) * A^(2*r) := by
  calc
    _ = (r*H)^(2*r) * ((Y*K)*(D*K))^r := by simp only [mul_pow, pow_mul, pow_two]; ring
    _ ≤ (r*C)^(2*r) * (A*A)^r := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul ha hd) _)
    _ = _ := by rw [← sq A, ← pow_mul]

theorem density_sqrt {N A D : ℕ} {Q C : ℝ} (r : ℕ)
    (ha : 0 < A) (hq : 0 ≤ Q) (hd : Q ≤ (D : ℝ)^(2*r))
    (hc : (N : ℝ) * (D : ℝ)^r ≤ C * (A : ℝ)^(2*r)) :
    (N : ℝ) / (A : ℝ)^(2*r) * Q ≤ C * Real.sqrt Q := by
  have hroot : Real.sqrt Q ≤ (D : ℝ)^r := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by rw [← pow_mul, mul_comm r 2]; exact hd⟩
  have h1 : (N : ℝ) / (A : ℝ)^(2*r) * Real.sqrt Q ≤ C := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (A : ℝ)^(2*r))).mpr
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans hc
  simpa only [mul_assoc, Real.mul_self_sqrt hq] using
    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Q)

variable {I X ι : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  [Fintype ι] [Nonempty ι] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, DecidableEq (F i)]

/-- Square-root growth of the unnormalized complete moment sum. Every
coordinate projection has at least D effective values, and the moment
order is chosen so D^(2*r) covers the complete modulus. -/
theorem shifted_sqrt_moment (r : ℕ) (hF : ∀ i, ringChar (F i) = 3)
    (φ : X → (i : I) → F i) (K : I → ℕ)
    (hφ : ∀ i y, (univ.filter fun x => φ x i = y).card ≤ K i)
    (H : ∀ i, AddSubgroup (F i)) [∀ i, Fintype (H i)]
    (s : ∀ i, ι → F i) (hs : ∀ i, Function.Injective (s i))
    (hm : ∀ i j, s i j ∈ H i) (C D : ℕ)
    (ha : ∀ i, (univ.image fun a => φ a i).card * K i ≤ Fintype.card X)
    (hd : ∀ i, D * K i ≤ Fintype.card X) (hh : ∀ i, Fintype.card (H i) ≤ C)
    (hq : (∏ i, (Fintype.card (F i) : ℝ)) ≤ (D : ℝ)^(2*r)) :
    ∑ x : (i : I) → F i,
      |(Fintype.card X : ℝ)⁻¹ * ∑ a : X, ∏ i, ∏ j,
        (quadraticChar (F i) (x i + (φ a i + s i j)) : ℝ)| ^ (2 * r) ≤
      ((Fintype.card I : ℝ) * ((r : ℝ)*C)^(2*r) +
        (33 * (r : ℝ) * Fintype.card ι)^Fintype.card I) *
          Real.sqrt (∏ i, (Fintype.card (F i) : ℝ)) := by
  have hc : (∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
          (Fintype.card (H i) * K i)^(2*r)) * D^r ≤
      Fintype.card I * (r*C)^(2*r) * (Fintype.card X)^(2*r) := by
    rw [sum_mul, mul_assoc, ← card_univ (α := I), ← Nat.nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => paired_budget r (ha i) (hd i) (hh i)
  refine (shifted_moment_bound r hF φ K hφ H s hs hm).trans ?_
  rw [add_mul]
  apply add_le_add
  · exact density_sqrt r Fintype.card_pos (by positivity) hq (by exact_mod_cast hc)
  · rw [prod_mul_distrib, prod_const, card_univ, Real.sqrt_prod univ (fun i _ => Nat.cast_nonneg _)]

end Chowla02

/- MomentCollision -/
namespace Chowla02
open Finset
open scoped Classical

variable {J F : Type} [Fintype J] [DecidableEq J] [AddCommGroup F] [DecidableEq F]
  {X : J → Type} [∀ j, Fintype (X j)]
  (v : ∀ j, X j → F) (D : ℕ)
  (hv : ∀ j y, (univ.filter fun x => v j x = y).card * D ≤ Fintype.card (X j))
include hv

private theorem collisionLeft (S T : Finset J) (i : J) (hi : i ∈ S) (ht : i ∉ T) :
    (univ.filter fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)).card * D ≤
      Fintype.card (∀ j, X j) := by
  let e := Equiv.piSplitAt i X
  let R := (j : {j : J // j ≠ i}) → X j.val
  let P := fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)
  have hslice (b : R) :
      (univ.filter fun z : X i => P (e.symm (z,b))).card * D ≤ Fintype.card (X i) := by
    let g : J → F := fun j => if h : j = i then 0 else v j (b ⟨j,h⟩)
    have hother (U : Finset J) (hu : i ∉ U) (z : X i) :
        (∑ j ∈ U, v j (e.symm (z,b) j)) = ∑ j ∈ U, g j := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; exact hu hj
      simp [e, Equiv.piSplitAt, g, hji]
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      (hv i ((∑ j ∈ T, g j) - ∑ j ∈ S.erase i, g j))
    intro z hz
    have he := (mem_filter.mp hz).2
    unfold P at he
    rw [← add_sum_erase S _ hi, hother _ (notMem_erase _ _) z, hother T ht z] at he
    refine mem_filter.mpr ⟨mem_univ _, eq_sub_iff_add_eq.mpr ?_⟩
    simpa [e, Equiv.piSplitAt] using he
  have hcount : (univ.filter P).card = ∑ b : R, (univ.filter fun z : X i => P (e.symm (z,b))).card := by
    simp only [card_filter]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  change (univ.filter P).card * D ≤ _
  rw [hcount, sum_mul, Fintype.card_congr e, Fintype.card_prod]
  refine le_trans (sum_le_sum (fun b _ => hslice b)) ?_
  rw [sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm]

theorem moment_collision_card (S T : Finset J) (hne : S ≠ T) :
    (univ.filter fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)).card * D ≤
      Fintype.card (∀ j, X j) := by
  by_cases h : S ⊆ T
  · have ht : ¬ T ⊆ S := fun h' => hne (Subset.antisymm h h')
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp ht
    refine le_trans (Nat.mul_le_mul_right D (card_le_card ?_)) (collisionLeft v D hv T S i hi hj)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.symm⟩
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
    exact collisionLeft v D hv S T i hi hj

theorem moment_collision_union_card :
    (univ.filter fun x : ∀ j, X j =>
      ¬ Function.Injective (fun S : Finset J => ∑ j ∈ S, v j (x j))).card * D ≤
      4 ^ Fintype.card J * Fintype.card (∀ j, X j) := by
  let L := (univ : Finset (Finset J × Finset J)).filter (fun z => z.1 ≠ z.2)
  let B := fun z : Finset J × Finset J => univ.filter (fun x : ∀ j, X j =>
     (∑ j ∈ z.1, v j (x j)) = ∑ j ∈ z.2, v j (x j))
  have hsub : (univ.filter fun x : ∀ j, X j =>
      ¬ Function.Injective (fun S : Finset J => ∑ j ∈ S, v j (x j))) ⊆ L.biUnion B := by
    intro x hx
    by_contra h
    apply (mem_filter.mp hx).2
    intro S T he
    by_contra hne
    exact h (mem_biUnion.mpr ⟨(S,T), mem_filter.mpr ⟨mem_univ _,hne⟩, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  refine le_trans (Nat.mul_le_mul_right D ((card_le_card hsub).trans card_biUnion_le)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun z hz => moment_collision_card v D hv z.1 z.2 (mem_filter.mp hz).2) ?_
  rw [sum_const, Nat.nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  exact le_rfl

end Chowla02

/- ShiftCollision -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {F₁ F₂ M L p P h : R3}

/-- A common zero in the residue ring forces the original determinant
to vanish there. This assertion does not use irreducibility. -/
theorem common_zero_dvd (hd : M*F₂ - L*F₁ = h) (z : AdjoinRoot P)
    (h₁ : AdjoinRoot.mk P F₁ + AdjoinRoot.mk P (M*p)*z^3 = 0)
    (h₂ : AdjoinRoot.mk P F₂ + AdjoinRoot.mk P (L*p)*z^3 = 0) :
    P ∣ h := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← hd, map_sub, map_mul, map_mul]
  rw [map_mul] at h₁ h₂
  linear_combination AdjoinRoot.mk P M * h₂ - AdjoinRoot.mk P L * h₁

/-- The local translations chosen by the cubic formula are distinct
away from the shift h. Their common root would be minus the translation. -/
theorem pellet_shifts_ne (hd : M*F₂ - L*F₁ = h) (hn : ¬ P ∣ h)
    (a b : AdjoinRoot P)
    (ha : ∀ z, AdjoinRoot.mk P F₁ + AdjoinRoot.mk P (M*p)*z^3 =
       AdjoinRoot.mk P (M*p) * (z+a)^3)
    (hb : ∀ z, AdjoinRoot.mk P F₂ + AdjoinRoot.mk P (L*p)*z^3 =
       AdjoinRoot.mk P (L*p) * (z+b)^3) : a ≠ b := by
  rintro rfl
  apply hn
  exact common_zero_dvd (p := p) hd (-a) (by rw [ha]; simp) (by rw [hb]; simp)

/-- Simultaneous membership in both prime supports is a separate
condition. It forces divisibility of the Wronskian determinant. -/
theorem common_support_dvd (hd : M*F₂ - L*F₁ = h)
    (h₁ : P ∣ W (M*p) F₁) (h₂ : P ∣ W (L*p) F₂) :
    P ∣ W (p*(M*L)) h := by
  rw [witness_det p hd]
  exact dvd_sub (h₂.mul_left _) (h₁.mul_left _)

/-- The reduction of a step S*v, for S coprime to P, has the same
fiber bound as v. This controls one free coordinate in a collision. -/
theorem step_fiber_card (B : ℕ) [Fintype (V3 B)] (hi : Irreducible P)
    (S : R3) (hs : ¬ P ∣ S) (y : AdjoinRoot P) :
    (univ.filter fun v : V3 B => AdjoinRoot.mk P (S*v.val) = y).card *
      3^(min B P.natDegree) ≤ Fintype.card (V3 B) := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hn : AdjoinRoot.mk P S ≠ 0 := fun hz => hs (AdjoinRoot.mk_eq_zero.mp hz)
  rw [degreeLT_card_three]
  have he : (univ.filter fun v : V3 B => AdjoinRoot.mk P (S*v.val) = y) =
      (univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = y / AdjoinRoot.mk P S) := by
    ext v
    rw [mem_filter, mem_filter, map_mul, eq_div_iff hn, mul_comm]
  rw [he]
  apply (Nat.mul_le_mul_right _ (moment_box_fiber_card B hi (y / AdjoinRoot.mk P S))).trans
  rw [← pow_add, show B - P.natDegree + min B P.natDegree = B by omega]

end Chowla02

/- Local source credit: Chowla02, Task02Moments.lean. The proof text is included here. -/
