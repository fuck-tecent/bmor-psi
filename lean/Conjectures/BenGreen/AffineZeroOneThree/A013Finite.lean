import Conjectures.BenGreen.AffineZeroOneThree.A013Continuous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Topology

namespace Affine013

def tripleFin (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A)

def hit (X Z T : Finset ℤ) : Finset (ℤ × ℤ) :=
  (X ×ˢ Z).filter (fun p => 2 * p.1 + p.2 ∈ T)

def mult3 (A : Finset ℤ) : Finset ℤ := A.image (fun a => 3 * a)

def full (A : Finset ℤ) : ℕ := (hit A A (mult3 A)).card

lemma mem_mult3 {A : Finset ℤ} {x : ℤ} :
    x ∈ mult3 A ↔ x % 3 = 0 ∧ x / 3 ∈ A := by
  rw [mult3, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨by omega, by rwa [show 3 * a / 3 = a by omega]⟩
  · rintro ⟨hx, ha⟩
    exact ⟨x / 3, ha, by omega⟩

lemma full_eq (A : Finset ℤ) : full A = (tripleFin A).card + A.card := by
  classical
  let P := (A ×ˢ A).filter (fun p => p.1 + 3 * (p.2 - p.1) ∈ A)
  have hp : full A = P.card := by
    unfold full hit
    refine card_bij' (fun p _ => (p.1, (2 * p.1 + p.2) / 3))
      (fun p _ => (p.1, p.1 + 3 * (p.2 - p.1))) ?_ ?_ ?_ ?_
    · rintro ⟨x, z⟩ h
      simp only [mem_filter, mem_product, mem_mult3] at h
      simp only [P, mem_filter, mem_product]
      exact ⟨⟨h.1.1, h.2.2⟩, by
        rw [show x + 3 * ((2 * x + z) / 3 - x) = z by omega]
        exact h.1.2⟩
    · rintro ⟨x, y⟩ h
      simp only [P, mem_filter, mem_product] at h
      simp only [mem_filter, mem_product, mem_mult3]
      refine ⟨⟨h.1.1, h.2⟩, by omega, ?_⟩
      rw [show (2 * x + (x + 3 * (y - x))) / 3 = y by omega]
      exact h.1.2
    · rintro ⟨x,z⟩ h
      simp only [mem_filter, mem_product, mem_mult3] at h
      exact Prod.ext rfl (by dsimp; omega)
    · rintro ⟨x,y⟩ _
      exact Prod.ext rfl (by dsimp; omega)
  have ht : P.filter (fun p => p.1 ≠ p.2) = tripleFin A := by
    ext p
    simp only [P, tripleFin, mem_filter]
    tauto
  have hd : (P.filter (fun p => ¬ (p.1 ≠ p.2))).card = A.card := by
    refine card_bij' (fun p _ => p.1) (fun a _ => (a,a)) ?_ ?_ ?_ ?_
    · intro p h
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro a ha
      simp [P, ha]
    · rintro ⟨x,y⟩ h
      have hxy : x = y := not_not.mp (mem_filter.mp h).2
      exact Prod.ext rfl hxy
    · intros; rfl
  rw [hp, ← ht, ← hd]
  exact (card_filter_add_card_filter_not (s := P) (fun p => p.1 ≠ p.2)).symm

def block (n : ℕ) : Finset ℤ := Finset.Ico 0 (n : ℤ)

lemma card_block (n : ℕ) : (block n).card = n := by
  simp [block, Int.card_Ico]

lemma full_block (n : ℕ) : n * (n / 3) ≤ full (block n) := by
  have hu : ((block n) ×ˢ (block (n / 3))).card = n * (n / 3) := by
    rw [card_product, card_block, card_block]
  rw [← hu]
  unfold full
  refine card_le_card_of_injOn (fun p => (p.1, 3*p.2 + p.1 % 3)) ?_ ?_
  · rintro ⟨x,k⟩ h
    have hn : (3 : ℤ) * ((n / 3 : ℕ) : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
    simp only [mem_coe, mem_product, block, mem_Ico] at h
    simp only [mem_coe, hit, mem_filter, mem_product, block, mem_Ico, mem_mult3]
    omega
  · rintro ⟨x,k⟩ _ ⟨y,l⟩ _ h
    have he₁ : x = y := congrArg Prod.fst h
    have he₂ : 3*k + x % 3 = 3*l + y % 3 := congrArg Prod.snd h
    exact Prod.ext he₁ (by rw [he₁] at he₂; simpa using (show k = l by omega))

def values (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ k = (tripleFin A).card}

lemma block_mem (n : ℕ) : (tripleFin (block n)).card ∈ values n :=
  ⟨block n, card_block n, rfl⟩

lemma values_bdd (n : ℕ) : BddAbove (values n) := by
  refine ⟨n*n, ?_⟩
  rintro b ⟨A, hA, rfl⟩
  exact (card_filter_le (A ×ˢ A) _).trans (by rw [card_product, hA])

lemma extrema_lower (n : ℕ) :
    (n : ℝ)^2 / 3 - 2*n ≤ ((sSup (values n) : ℕ) : ℝ) := by
  have hi := le_csSup (values_bdd n) (block_mem n)
  have hl := full_block n
  rw [full_eq, card_block] at hl
  have hk : n * (n / 3) ≤ sSup (values n) + n :=
    hl.trans (Nat.add_le_add_right hi _)
  have hkr : (n : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ ((sSup (values n) : ℕ) : ℝ) + n := by
    exact_mod_cast hk
  have hnr : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show n ≤ 3 * (n / 3) + 2 by omega)
  nlinarith [mul_le_mul_of_nonneg_left hnr (Nat.cast_nonneg (α := ℝ) n)]


noncomputable def density (n : ℕ) : ℝ := ((sSup (values n) : ℕ) : ℝ) / (n : ℝ)^2

lemma density_le_one (n : ℕ) : density n ≤ 1 := by
  have hs : sSup (values n) ≤ n*n := by
    apply csSup_le (show (values n).Nonempty from ⟨_, block_mem n⟩)
    rintro k ⟨A,hA,rfl⟩
    exact (card_filter_le (A ×ˢ A) _).trans (by rw [card_product,hA])
  by_cases hn : n = 0
  · simp [density, hn]
  · have hp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold density
    apply (div_le_iff₀ (sq_pos_of_pos hp)).2
    rw [one_mul, pow_two]
    exact_mod_cast hs

lemma frozen_lower :
    (1/3 : ℝ) ≤ Filter.limsup density atTop := by
  by_contra! hc
  let a : ℝ := (Filter.limsup density atTop + 1/3)/2
  have h₀ : Filter.limsup density atTop < a := by dsimp [a]; linarith
  have h₁ : (0 : ℝ) < 1/3 - a := by dsimp [a]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / (1/3 - a))
  have hA : ∀ᶠ n : ℕ in atTop, a ≤ density n := by
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hh : 2 / (1/3 - a) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    have hp : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hh
    have he : 2 < (n : ℝ) * (1/3 - a) := (div_lt_iff₀ h₁).1 hh
    unfold density
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    nlinarith [mul_lt_mul_of_pos_right he hp, extrema_lower n]
  exact (not_le_of_gt h₀)
    (Filter.le_limsup_of_frequently_le hA.frequently (Filter.isBoundedUnder_of ⟨1,density_le_one⟩))


lemma extrema_upper
    (U : ∀ A : Finset ℤ, (full A : ℝ) ≤ (A.card : ℝ)^2 / 3 + 14*A.card)
    (n : ℕ) : ((sSup (values n) : ℕ) : ℝ) ≤ (n : ℝ)^2 / 3 + 14*n := by
  obtain ⟨A,hA,e⟩ := Nat.sSup_mem (show (values n).Nonempty from ⟨_, block_mem n⟩)
    (values_bdd n)
  have h := U A
  rw [full_eq, hA, Nat.cast_add] at h
  rw [e]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma frozen_of_full
    (U : ∀ A : Finset ℤ, (full A : ℝ) ≤ (A.card : ℝ)^2 / 3 + 14*A.card) :
    (by
      classical
      exact
        Filter.limsup (fun n : ℕ => ((sSup {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ k = ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + 3*(p.2-p.1) ∈ A)).card} : ℕ) : ℝ) / (n : ℝ)^2) Filter.atTop = 1/3) := by
  classical
  change Filter.limsup density atTop = 1/3
  apply Filter.Tendsto.limsup_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (14 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h : 14 / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) h
  have he : 14 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h
  have hs := mul_lt_mul_of_pos_right he hn'
  have hsq : 0 < (n : ℝ)^2 := by positivity
  have lo := extrema_lower n
  have hi := extrema_upper U n
  rw [Real.dist_eq, abs_lt]
  unfold density
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hsq]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hsq]
    nlinarith

end Affine013

namespace Affine013


noncomputable def err (n : ℕ) : ℝ := if n = 0 then 0 else 7*(n:ℝ)-6

def mono3 (T : Finset ℤ) : Prop :=
  ∃ k : ℤ, (k = 1 ∨ k = 2) ∧ ∀ t ∈ T, t % 3 = k

def part (A : Finset ℤ) (m i : ℤ) : Finset ℤ :=
  A.filter (fun a => a % m = i)

def Good (A : Finset ℤ) : Prop :=
  (full A : ℝ)/2 ≤ (A.card : ℝ)^2/6 + err A.card ∧
  ∀ T : Finset ℤ, mono3 T →
    (full A : ℝ)/2 + ((hit A A T).card : ℝ) ≤
      (A.card : ℝ)^2/6 + phi (A.card : ℝ) (T.card : ℝ) + err A.card

def ParityStep : Prop :=
  ∀ A T : Finset ℤ, mono3 T →
    (∀ e : ℤ, e = 0 ∨ e = 1 → Good (part A 2 e)) →
    (∀ e : ℤ, e = 0 ∨ e = 1 → (part A 2 e).Nonempty) →
    (full A : ℝ)/2 ≤ (A.card : ℝ)^2/6 + 7*(A.card : ℝ) - 12 →
    (full A : ℝ)/2 + ((hit A A T).card : ℝ) ≤
      (A.card : ℝ)^2/6 + phi (A.card : ℝ) (T.card : ℝ) + err A.card


lemma hit_mem {X Z T : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ hit X Z T ↔ p.1 ∈ X ∧ p.2 ∈ Z ∧ 2 * p.1 + p.2 ∈ T := by
  simp only [hit, Finset.mem_filter, Finset.mem_product, and_assoc]

lemma mem_part {A : Finset ℤ} {m i x : ℤ} :
    x ∈ part A m i ↔ x ∈ A ∧ x % m = i := by
  simp only [part, Finset.mem_filter]

lemma hit_card_union_left (U V Z T : Finset ℤ) (h : Disjoint U V) :
    (hit (U ∪ V) Z T).card = (hit U Z T).card + (hit V Z T).card := by
  have hU : hit (U ∪ V) Z T = hit U Z T ∪ hit V Z T := by
    ext p
    simp only [hit_mem, Finset.mem_union]
    tauto
  rw [hU]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun p hp hq =>
    Finset.disjoint_left.mp h (hit_mem.mp hp).1 (hit_mem.mp hq).1

lemma hit_card_union_right (X U V T : Finset ℤ) (h : Disjoint U V) :
    (hit X (U ∪ V) T).card = (hit X U T).card + (hit X V T).card := by
  have hU : hit X (U ∪ V) T = hit X U T ∪ hit X V T := by
    ext p
    simp only [hit_mem, Finset.mem_union]
    tauto
  rw [hU]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun p hp hq =>
    Finset.disjoint_left.mp h (hit_mem.mp hp).2.1 (hit_mem.mp hq).2.1

lemma hit_card_union_target (X Z U V : Finset ℤ) (h : Disjoint U V) :
    (hit X Z (U ∪ V)).card = (hit X Z U).card + (hit X Z V).card := by
  have hU : hit X Z (U ∪ V) = hit X Z U ∪ hit X Z V := by
    ext p
    simp only [hit_mem, Finset.mem_union]
    tauto
  rw [hU]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun p hp hq =>
    Finset.disjoint_left.mp h (hit_mem.mp hp).2.2 (hit_mem.mp hq).2.2

lemma part_disjoint (A : Finset ℤ) (m : ℤ) {i j : ℤ} (hij : i ≠ j) :
    Disjoint (part A m i) (part A m j) := by
  refine Finset.disjoint_left.mpr ?_
  intro a hai haj
  exact hij ((mem_part.mp hai).2.symm.trans (mem_part.mp haj).2)

def affine (A : Finset ℤ) (c b : ℤ) : Finset ℤ :=
  A.image (fun x => c * x + b)

lemma affine_inj {c b : ℤ} (hc : c ≠ 0) :
    Function.Injective (fun x : ℤ => c * x + b) := by
  intro x y h
  have hs : c*x = c*y := add_right_cancel h
  have hz : c*(x-y) = 0 := by rw [mul_sub, hs, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)

lemma affine_card (A : Finset ℤ) (c b : ℤ) (hc : c ≠ 0) :
    (affine A c b).card = A.card :=
  Finset.card_image_of_injective A (affine_inj hc)

lemma affine_hit_card (X Z T : Finset ℤ) (c b d : ℤ) (hc : c ≠ 0) :
    (hit (affine X c b) (affine Z c d) (affine T c (2*b+d))).card =
      (hit X Z T).card := by
  symm
  refine Finset.card_bij (fun p _ => (c*p.1+b,c*p.2+d)) ?_ ?_ ?_
  · rintro ⟨x,z⟩ h
    obtain ⟨hx,hz,ht⟩ := hit_mem.mp h
    refine hit_mem.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      Finset.mem_image.mpr ⟨z,hz,rfl⟩, Finset.mem_image.mpr ⟨2*x+z,ht,?_⟩⟩
    ring
  · intro p _ q _ h
    exact Prod.ext (affine_inj hc (congrArg Prod.fst h))
      (affine_inj hc (congrArg Prod.snd h))
  · intro p hp
    obtain ⟨hx,hz,ht⟩ := hit_mem.mp hp
    obtain ⟨x,hx',he⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz',hf⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht',hg⟩ := Finset.mem_image.mp ht
    change c*x+b = p.1 at he
    change c*z+d = p.2 at hf
    change c*t+(2*b+d) = 2*p.1+p.2 at hg
    have hs : c*t+(2*b+d) = c*(2*x+z)+(2*b+d) := by
      rw [hg,← he,← hf]
      ring
    have htz : t = 2*x+z := affine_inj hc hs
    exact ⟨(x,z), hit_mem.mpr ⟨hx',hz',htz ▸ ht'⟩, Prod.ext he hf⟩

lemma full_affine (A : Finset ℤ) (c b : ℤ) (hc : c ≠ 0) :
    full (affine A c b) = full A := by
  have ht : mult3 (affine A c b) = affine (mult3 A) c (2*b+b) := by
    ext w
    simp only [mult3, affine, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a,ha,rfl⟩, hw⟩
      exact ⟨3*a, ⟨a,ha,rfl⟩, by rw [← hw]; ring⟩
    · rintro ⟨_, ⟨a,ha,rfl⟩, hw⟩
      exact ⟨c*a+b, ⟨a,ha,rfl⟩, by rw [← hw]; ring⟩
  unfold full
  rw [ht]
  exact affine_hit_card A A (mult3 A) c b b hc

end Affine013


namespace Affine013

lemma card_fibers_three {α : Type*} (S : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ S, 0 ≤ f a ∧ f a < 3) :
    S.card = (S.filter (fun a => f a = 0)).card +
      (S.filter (fun a => f a = 1)).card + (S.filter (fun a => f a = 2)).card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := S) (f := f) (t := ({0,1,2} : Finset ℤ)) (by
      intro a ha
      have hc := hf a (Finset.mem_coe.mp ha)
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      omega)
  simpa [Finset.sum_insert, add_assoc] using h

lemma part_card_three (A : Finset ℤ) :
    A.card = (part A 3 0).card + (part A 3 1).card + (part A 3 2).card :=
  card_fibers_three A (fun x => x % 3) (by intros; omega)

lemma union_part_two (A : Finset ℤ) :
    part A 2 0 ∪ part A 2 1 = A := by
  ext x
  simp only [Finset.mem_union, mem_part]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h | h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩

lemma union_part_three (A : Finset ℤ) :
    part A 3 0 ∪ part A 3 1 ∪ part A 3 2 = A := by
  ext x
  simp only [Finset.mem_union, mem_part]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro hx
    have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases h with h | h | h
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    · exact Or.inl (Or.inr ⟨hx,h⟩)
    · exact Or.inr ⟨hx,h⟩

lemma part_subset (A : Finset ℤ) (m i : ℤ) : part A m i ⊆ A :=
  fun _ h => (mem_part.mp h).1

def rowQ (A : Finset ℤ) (m i : ℤ) : Finset ℤ :=
  (part A m i).image (fun a => a/m)

lemma rowQ_affine (A : Finset ℤ) (m i : ℤ) :
    affine (rowQ A m i) m i = part A m i := by
  ext x
  simp only [affine, rowQ, Finset.mem_image]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    have hx := Int.mul_ediv_add_emod a m
    rw [(mem_part.mp ha).2] at hx
    exact (hx.symm.trans h) ▸ ha
  · intro hx
    refine ⟨x/m, ⟨x,hx,rfl⟩, ?_⟩
    simpa only [(mem_part.mp hx).2] using (Int.mul_ediv_add_emod x m)

lemma rowQ_card (A : Finset ℤ) (m i : ℤ) (hm : m ≠ 0) :
    (rowQ A m i).card = (part A m i).card := by
  calc
    (rowQ A m i).card = (affine (rowQ A m i) m i).card := (affine_card _ m i hm).symm
    _ = (part A m i).card := congrArg Finset.card (rowQ_affine A m i)

def shift (A : Finset ℤ) (i : ℤ) : Finset ℤ := affine A 1 (-i)

lemma mem_shift {A : Finset ℤ} {i x : ℤ} :
    x ∈ shift A i ↔ x+i ∈ A := by
  simp only [shift, affine, Finset.mem_image, one_mul]
  constructor
  · rintro ⟨a,ha,h⟩
    rwa [show x+i = a by omega]
  · intro h
    exact ⟨x+i,h,by omega⟩

lemma shift_card (A : Finset ℤ) (i : ℤ) : (shift A i).card = A.card :=
  affine_card A 1 (-i) (by decide)

lemma shift_self_eq (A : Finset ℤ) (i : ℤ) :
    shift (part A 3 i) i = mult3 (rowQ A 3 i) := by
  ext x
  simp only [mem_shift, mem_mult3, rowQ, Finset.mem_image]
  constructor
  · intro h
    have hr := (mem_part.mp h).2
    refine ⟨by omega, x+i,h,by omega⟩
  · rintro ⟨hm,a,ha,h⟩
    have hr := (mem_part.mp ha).2
    have hx : x+i=a := by omega
    rwa [hx]

lemma shift_other_mono (A : Finset ℤ) {i j : ℤ}
    (hi₀ : 0 ≤ i) (hi₃ : i < 3) (hj₀ : 0 ≤ j) (hj₃ : j < 3) (hij : i ≠ j) :
    mono3 (shift (part A 3 j) i) := by
  refine ⟨(j-i) % 3, by omega, ?_⟩
  intro t ht
  have h := (mem_part.mp (mem_shift.mp ht)).2
  omega

lemma shift_transport_target (A : Finset ℤ) (i : ℤ) :
    affine (shift A i) 3 (2*i+i) = mult3 A := by
  ext w
  simp only [shift, affine, mult3, Finset.mem_image]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hw⟩
    exact ⟨a,ha,by rw [← hw]; ring⟩
  · rintro ⟨a,ha,hw⟩
    exact ⟨1*a + -i,⟨a,ha,rfl⟩,by rw [← hw]; ring⟩

lemma hit_row_transport (A : Finset ℤ) (i : ℤ) :
    (hit (part A 3 i) (part A 3 i) (mult3 A)).card =
      (hit (rowQ A 3 i) (rowQ A 3 i) (shift A i)).card := by
  simpa only [rowQ_affine, shift_transport_target] using
    affine_hit_card (rowQ A 3 i) (rowQ A 3 i) (shift A i) 3 i i (by decide)

lemma hit_row_source (A : Finset ℤ) (i : ℤ) :
    (hit A A (mult3 A)).filter (fun p => p.1 % 3 = i) =
      hit (part A 3 i) (part A 3 i) (mult3 A) := by
  ext p
  simp only [Finset.mem_filter, hit_mem, mem_part, mem_mult3]
  constructor
  · rintro ⟨⟨hx,hz,hd,hy⟩,hi⟩
    exact ⟨⟨hx,hi⟩,⟨hz,by omega⟩,hd,hy⟩
  · rintro ⟨⟨hx,hi⟩,⟨hz,_⟩,hd,hy⟩
    exact ⟨⟨hx,hz,hd,hy⟩,hi⟩

def rowEntry (A : Finset ℤ) (i j : ℤ) : ℕ :=
  (hit (rowQ A 3 i) (rowQ A 3 i) (shift (part A 3 j) i)).card

lemma rowEntry_self (A : Finset ℤ) (i : ℤ) :
    rowEntry A i i = full (rowQ A 3 i) := by
  unfold rowEntry full
  rw [shift_self_eq]

lemma shift_fiber (X Z A : Finset ℤ) (i j : ℤ) :
    (hit X Z (shift A i)).filter (fun p => (2*p.1+p.2+i) % 3 = j) =
      hit X Z (shift (part A 3 j) i) := by
  ext p
  simp only [Finset.mem_filter, hit_mem, mem_shift, mem_part]
  tauto

lemma hit_row_split (A : Finset ℤ) (i : ℤ) :
    (hit (rowQ A 3 i) (rowQ A 3 i) (shift A i)).card =
      rowEntry A i 0 + rowEntry A i 1 + rowEntry A i 2 := by
  have h := card_fibers_three (hit (rowQ A 3 i) (rowQ A 3 i) (shift A i))
    (fun p => (2*p.1+p.2+i) % 3) (by intros; omega)
  simpa only [shift_fiber, rowEntry] using h

lemma full_split_three (A : Finset ℤ) :
    full A = (rowEntry A 0 0 + rowEntry A 0 1 + rowEntry A 0 2) +
      (rowEntry A 1 0 + rowEntry A 1 1 + rowEntry A 1 2) +
      (rowEntry A 2 0 + rowEntry A 2 1 + rowEntry A 2 2) := by
  have h := card_fibers_three (hit A A (mult3 A)) (fun p => p.1 % 3) (by intros; omega)
  simpa only [hit_row_source, hit_row_transport, hit_row_split, full] using h

end Affine013


namespace Affine013

lemma phi_nonneg {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) : 0 ≤ phi m t := by
  have hh : max (m-t) 0 ≤ m := max_le (sub_le_self _ ht) hm
  have hl : (0 : ℝ) ≤ max (m-t) 0 := le_max_right _ _
  have hs := mul_le_mul hh hh hl hm
  unfold phi
  nlinarith

lemma phi_mono (m : ℝ) {t u : ℝ} (h : t ≤ u) : phi m t ≤ phi m u := by
  have hm : max (m-u) 0 ≤ max (m-t) 0 := max_le_max (sub_le_sub_left h m) le_rfl
  have hsq := mul_le_mul hm hm (le_max_right (m-u) (0 : ℝ)) (le_max_right (m-t) 0)
  unfold phi
  nlinarith

lemma phi_cross (m t : ℝ) : phi m t + phi t m = 2*m*t/3 := by
  unfold phi
  rcases le_total m t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

def pullTarget (T : Finset ℤ) (c b : ℤ) : Finset ℤ :=
  (T.filter (fun t => (t-3*b) % c = 0)).image (fun t => (t-3*b)/c)

lemma pullTarget_mem (T : Finset ℤ) (c b x : ℤ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3) :
    x ∈ pullTarget T c b ↔ c*x+3*b ∈ T := by
  simp only [pullTarget, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t,⟨hT,hm⟩,hd⟩
    have hp := Int.mul_ediv_add_emod (t-3*b) c
    rw [hm, hd, add_zero] at hp
    rwa [show c*x+3*b=t by omega]
  · intro h
    refine ⟨c*x+3*b, ⟨h,?_⟩,?_⟩
    · rcases hc with rfl | rfl | rfl <;> omega
    · rcases hc with rfl | rfl | rfl <;> omega

lemma pullTarget_card_le (T : Finset ℤ) (c b : ℤ) :
    (pullTarget T c b).card ≤ T.card :=
  Finset.card_image_le.trans (Finset.card_filter_le T _)

lemma pullTarget_mono {T : Finset ℤ} {c b : ℤ}
    (hc : c = 1 ∨ c = 2 ∨ c = 3) (h : mono3 T) :
    mono3 (pullTarget T c b) := by
  obtain ⟨k,hk,hT⟩ := h
  have hh : ∀ x ∈ pullTarget T c b, (c*x+3*b) % 3=k := fun x hx =>
    hT _ ((pullTarget_mem T c b x hc).mp hx)
  rcases hc with rfl | rfl | rfl
  · exact ⟨k,hk,fun x hx => by have := hh x hx; omega⟩
  · exact ⟨3-k,by omega,fun x hx => by have := hh x hx; omega⟩
  · exact ⟨k,hk,fun x hx => by have := hh x hx; omega⟩

lemma affine_hit_pull (A T : Finset ℤ) (c b : ℤ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3) :
    (hit (affine A c b) (affine A c b) T).card =
      (hit A A (pullTarget T c b)).card := by
  have hc₀ : c ≠ 0 := by omega
  have heq : hit (affine A c b) (affine A c b) T =
      hit (affine A c b) (affine A c b) (affine (pullTarget T c b) c (2*b+b)) := by
    ext p
    simp only [hit_mem]
    constructor
    · rintro ⟨h₁,h₂,ht⟩
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h₁
      obtain ⟨z,hz,hf⟩ := Finset.mem_image.mp h₂
      change c*x+b = p.1 at he
      change c*z+b = p.2 at hf
      have hsum : c*(2*x+z)+3*b = 2*p.1+p.2 := by
        rw [← he, ← hf]; ring
      have hp := (pullTarget_mem T c b (2*x+z) hc).mpr (by rw [hsum]; exact ht)
      refine ⟨h₁,h₂,Finset.mem_image.mpr ⟨2*x+z,hp,?_⟩⟩
      rw [← hsum]
      ring
    · rintro ⟨h₁,h₂,ht⟩
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp ht
      change c*w+(2*b+b)=2*p.1+p.2 at he
      have hp := (pullTarget_mem T c b w hc).mp hw
      rw [show 3*b=2*b+b by ring, he] at hp
      exact ⟨h₁,h₂,hp⟩
  rw [heq]
  exact affine_hit_card A A (pullTarget T c b) c b b hc₀

lemma good_affine (A : Finset ℤ) (c b : ℤ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3) (hg : Good A) : Good (affine A c b) := by
  have hc₀ : c ≠ 0 := by omega
  have hf := full_affine A c b hc₀
  have ha := affine_card A c b hc₀
  constructor
  · simpa only [hf,ha] using hg.1
  · intro T hT
    rw [hf,ha,affine_hit_pull A T c b hc]
    have hp := hg.2 (pullTarget T c b) (pullTarget_mono hc hT)
    have hmono := phi_mono (A.card : ℝ) (show ((pullTarget T c b).card : ℝ) ≤ T.card by
      exact_mod_cast pullTarget_card_le T c b)
    linarith only [hp,hmono]

lemma hit_bound_square (A T : Finset ℤ) :
    ((hit A A T).card : ℝ) ≤ (A.card : ℝ)^2 := by
  have h : (hit A A T).card ≤ A.card*A.card := by
    unfold hit
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])
  rw [pow_two]
  exact_mod_cast h

lemma good_card_small (A : Finset ℤ) (hA : A.card ≤ 1) : Good A := by
  have hfull := hit_bound_square A (mult3 A)
  change (full A : ℝ) ≤ (A.card : ℝ)^2 at hfull
  have hB : A.card = 0 ∨ A.card = 1 := by omega
  rcases hB with hB | hB
  · have h₀ : (full A : ℝ) ≤ 0 := hfull.trans (by norm_num [hB])
    constructor
    · norm_num [hB,err] <;> linarith only [h₀]
    · intro T _
      have h₁ : ((hit A A T).card : ℝ) ≤ 0 :=
        (hit_bound_square A T).trans (by norm_num [hB])
      have hp := phi_nonneg (m := 0) (le_refl 0) (Nat.cast_nonneg (α := ℝ) T.card)
      norm_num [hB,err] <;> linarith only [h₀,h₁,hp]
  · have h₀ : (full A : ℝ) ≤ 1 := hfull.trans (by norm_num [hB])
    constructor
    · norm_num [hB,err] <;> linarith only [h₀]
    · intro T _
      by_cases ht : T.card = 0
      · have T0 : T = ∅ := Finset.card_eq_zero.mp ht
        have hhit : hit A A T = ∅ := by
          rw [T0]
          ext p
          simp [hit_mem]
        norm_num [hB,err,ht,hhit,phi] <;> linarith only [h₀]
      · have h₁ : ((hit A A T).card : ℝ) ≤ 1 :=
          (hit_bound_square A T).trans (by norm_num [hB])
        have htR : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
        have hp : phi 1 (T.card : ℝ) = 1/3 := by
          unfold phi
          rw [max_eq_right (sub_nonpos.mpr htR)]
          norm_num
        norm_num [hB,err,hp] <;> linarith only [h₀,h₁]

end Affine013


namespace Affine013

def ThreeActive (A : Finset ℤ) : Prop :=
  let a := (part A 3 0).card
  let b := (part A 3 1).card
  let c := (part A 3 2).card
  (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c)

lemma err_three (a b c : ℕ)
    (h : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c)) :
    err a + err b + err c ≤ 7 * ((a : ℝ) + b + c) - 12 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [err,ha,hb,hc,Nat.pos_iff_ne_zero] at h ⊢ <;> linarith

lemma full_shape_of_rows (A : Finset ℤ)
    (hG : ∀ i : ℤ, Good (rowQ A 3 i)) (hA : ThreeActive A) :
    (full A : ℝ)/2 ≤ (A.card : ℝ)^2/6 + 7*(A.card : ℝ)-12 := by
  let m : ℤ → ℕ := fun i => (part A 3 i).card
  let R : ℤ → ℤ → ℝ := fun i j => (rowEntry A i j : ℝ)
  have hE : err (m 0) + err (m 1) + err (m 2) ≤
      7*((m 0 : ℝ)+m 1+m 2)-12 := err_three _ _ _ hA
  have hN : (A.card : ℝ) = (m 0 : ℝ)+m 1+m 2 := by
    dsimp only [m]
    exact_mod_cast (part_card_three A)
  have hR : (full A : ℝ) =
      (R 0 0 + R 0 1 + R 0 2) + (R 1 0 + R 1 1 + R 1 2) +
      (R 2 0 + R 2 1 + R 2 2) := by
    dsimp only [R]
    exact_mod_cast (full_split_three A)
  have hh (i j : ℤ) (hi : 0 ≤ i) (hi' : i < 3)
      (hj : 0 ≤ j) (hj' : j < 3) (hij : i ≠ j) :
      R i i / 2 + R i j ≤ (m i : ℝ)^2/6 + phi (m i : ℝ) (m j : ℝ) + err (m i) := by
    have h := (hG i).2 _ (shift_other_mono A hi hi' hj hj' hij)
    rw [rowQ_card A 3 i (by decide), shift_card] at h
    change (rowEntry A i i : ℝ) / 2 + (rowEntry A i j : ℝ) ≤ _
    rw [rowEntry_self]
    exact h
  have h01 := hh 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 := hh 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 := hh 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := hh 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 := hh 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 := hh 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP₁ := phi_cross (m 0 : ℝ) (m 1 : ℝ)
  have hP₂ := phi_cross (m 0 : ℝ) (m 2 : ℝ)
  have hP₃ := phi_cross (m 1 : ℝ) (m 2 : ℝ)
  have hQ : (m 0 : ℝ)^2/3 + (m 1 : ℝ)^2/3 + (m 2 : ℝ)^2/3 +
      2*(m 0 : ℝ)*(m 1 : ℝ)/3 + 2*(m 0 : ℝ)*(m 2 : ℝ)/3 +
      2*(m 1 : ℝ)*(m 2 : ℝ)/3 = ((m 0 : ℝ)+m 1+m 2)^2/3 := by ring
  rw [hR,hN]
  linarith only [h01,h02,h10,h12,h20,h21,hP₁,hP₂,hP₃,hQ,hE]

lemma good_of_at_most_one_row (A : Finset ℤ) (hA : ¬ThreeActive A)
    (hg : ∀ i : ℤ, Good (part A 3 i)) : Good A := by
  by_cases h₀ : 0 < (part A 3 0).card
  · have h₁ : (part A 3 1).card = 0 := by
      by_contra h
      exact hA (Or.inl ⟨h₀, by omega⟩)
    have h₂ : (part A 3 2).card = 0 := by
      by_contra h
      exact hA (Or.inr (Or.inl ⟨h₀, by omega⟩))
    have he : part A 3 0 = A := by
      simpa [Finset.card_eq_zero.mp h₁, Finset.card_eq_zero.mp h₂] using union_part_three A
    rw [← he]
    exact hg 0
  · have h₀' : (part A 3 0).card = 0 := by omega
    by_cases h₁ : 0 < (part A 3 1).card
    · have h₂ : (part A 3 2).card = 0 := by
        by_contra h
        exact hA (Or.inr (Or.inr ⟨h₁, by omega⟩))
      have he : part A 3 1 = A := by
        simpa [Finset.card_eq_zero.mp h₀', Finset.card_eq_zero.mp h₂] using union_part_three A
      rw [← he]
      exact hg 1
    · have h₁' : (part A 3 1).card = 0 := by omega
      have he : part A 3 2 = A := by
        simpa [Finset.card_eq_zero.mp h₀', Finset.card_eq_zero.mp h₁'] using union_part_three A
      rw [← he]
      exact hg 2

def InBox (A : Finset ℤ) (D : ℕ) : Prop :=
  ∀ a ∈ A, 0 ≤ a ∧ a ≤ (D : ℤ)

lemma rowQ_inBox (A : Finset ℤ) (D : ℕ) (c i : ℤ)
    (hc : c = 2 ∨ c = 3) (hA : InBox A D) :
    InBox (rowQ A c i) (D/2) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have h := hA a ((mem_part.mp ha).1)
  rw [Int.natCast_ediv]
  rcases hc with rfl | rfl <;> omega

lemma good_inBox (P : ParityStep) (D : ℕ) (A : Finset ℤ) (hA : InBox A D) : Good A := by
  classical
  revert A
  refine Nat.strong_induction_on D ?_
  intro D ih A hA
  by_cases hz : D = 0
  · have hs : A ⊆ ({0} : Finset ℤ) := by
      intro a ha
      have h := hA a ha
      exact Finset.mem_singleton.mpr (by omega)
    exact good_card_small A (by simpa using Finset.card_le_card hs)
  have hd : D/2 < D := by omega
  have hQ (c i : ℤ) (hc : c = 2 ∨ c = 3) : Good (rowQ A c i) :=
    ih (D/2) hd _ (rowQ_inBox A D c i hc hA)
  have hPart (c i : ℤ) (hc : c = 2 ∨ c = 3) : Good (part A c i) := by
    rw [← rowQ_affine]
    exact good_affine _ c i (Or.inr hc) (hQ c i hc)
  by_cases ht : ThreeActive A
  · have hR := full_shape_of_rows A (fun i => hQ 3 i (Or.inr rfl)) ht
    by_cases h₀ : (part A 2 0).Nonempty
    · by_cases h₁ : (part A 2 1).Nonempty
      · have hboth : ∀ e : ℤ, e = 0 ∨ e = 1 → (part A 2 e).Nonempty := by
          rintro _ (rfl | rfl)
          · exact h₀
          · exact h₁
        have hc : A.card ≠ 0 := by
          obtain ⟨a,ha⟩ := h₀
          exact Finset.card_ne_zero_of_mem ((mem_part.mp ha).1)
        refine ⟨?_,?_⟩
        · simp only [err, if_neg hc]
          linarith only [hR]
        · intro T hT
          exact P A T hT (fun e _ => hPart 2 e (Or.inl rfl)) hboth hR
      · have e : part A 2 0 = A := by
          simpa [Finset.not_nonempty_iff_eq_empty.mp h₁] using union_part_two A
        rw [← e]
        exact hPart 2 0 (Or.inl rfl)
    · have e : part A 2 1 = A := by
        simpa [Finset.not_nonempty_iff_eq_empty.mp h₀] using union_part_two A
      rw [← e]
      exact hPart 2 1 (Or.inl rfl)
  · exact good_of_at_most_one_row A ht (fun i => hPart 3 i (Or.inr rfl))

lemma good_all (P : ParityStep) (A : Finset ℤ) : Good A := by
  classical
  by_cases hA : A.Nonempty
  · let a := A.min' hA
    let b := A.max' hA
    let D : ℕ := (b-a).toNat
    have hD : (D : ℤ) = b-a := Int.toNat_of_nonneg
      (sub_nonneg.mpr (Finset.min'_le_max' A hA))
    have hB : InBox (shift A a) D := by
      intro x hx
      have hax : x+a ∈ A := mem_shift.mp hx
      have h₀ : a ≤ x+a := Finset.min'_le A _ hax
      have h₁ : x+a ≤ b := Finset.le_max' A _ hax
      omega
    have hr : affine (shift A a) 1 a = A := by
      ext x
      simp only [affine,Finset.mem_image, mem_shift,one_mul]
      constructor
      · rintro ⟨y,hy,hxy⟩
        rwa [← hxy]
      · intro h
        exact ⟨x-a,by simpa using h,by omega⟩
    rw [← hr]
    exact good_affine _ 1 a (Or.inl rfl) (good_inBox P D _ hB)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    exact good_card_small A (by simp [he])

theorem full_upper_of_parity (P : ParityStep) (A : Finset ℤ) :
    (full A : ℝ) ≤ (A.card : ℝ)^2/3 + 14*A.card := by
  have h := (good_all P A).1
  have he : err A.card ≤ 7*(A.card : ℝ) := by
    by_cases hc : A.card = 0 <;> norm_num [err,hc]
  linarith only [h,he]

end Affine013

open scoped BigOperators


namespace Affine013
open Finset

lemma tri_big_t {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ t) :
    triangleBound x y t = x*y := by
  unfold triangleBound
  rw [max_eq_right (show x+y-t ≤ 0 by linarith), max_eq_right (show x-y-t ≤ 0 by linarith),
    max_eq_right (show y-x-t ≤ 0 by linarith)]
  ring

lemma tri_big_x {x y t : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (h : y+t ≤ x) :
    triangleBound x y t = y*t := by
  unfold triangleBound
  rw [max_eq_left (show 0 ≤ x+y-t by linarith), max_eq_left (show 0 ≤ x-y-t by linarith),
    max_eq_right (show y-x-t ≤ 0 by linarith)]
  ring

lemma tri_big_y {x y t : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (h : x+t ≤ y) :
    triangleBound x y t = x*t := by
  unfold triangleBound
  rw [max_eq_left (show 0 ≤ x+y-t by linarith), max_eq_right (show x-y-t ≤ 0 by linarith),
    max_eq_left (show 0 ≤ y-x-t by linarith)]
  ring

lemma tri_inner {x y t : ℝ} (ht : t ≤ x+y) (hx : x ≤ y+t) (hy : y ≤ x+t) :
    triangleBound x y t = x*y-(x+y-t)^2/4 := by
  unfold triangleBound
  rw [max_eq_left (show 0 ≤ x+y-t by linarith), max_eq_right (show x-y-t ≤ 0 by linarith),
    max_eq_right (show y-x-t ≤ 0 by linarith)]
  ring

lemma tri_support_cut {x y t u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hux : u ≤ x) (huy : u ≤ y) :
    triangleBound x y t ≤ u*t + (x-u)*(y-u) := by
  by_cases h : x+y ≤ t
  · rw [tri_big_t hx hy h]
    nlinarith [mul_nonneg hu (show 0 ≤ t-(x+y) by linarith), sq_nonneg u]
  by_cases h' : y+t ≤ x
  · rw [tri_big_x ht hy h']
    nlinarith [mul_nonneg (sub_nonneg.mpr huy) (show 0 ≤ x-u-t by linarith)]
  by_cases h'' : x+t ≤ y
  · rw [tri_big_y ht hx h'']
    nlinarith [mul_nonneg (sub_nonneg.mpr hux) (show 0 ≤ y-u-t by linarith)]
  rw [tri_inner (not_le.mp h).le (not_le.mp h').le (not_le.mp h'').le]
  nlinarith [sq_nonneg (2*u-(x+y-t))]

theorem tri_support : TriSupport := by
  intro x y t u hx hy ht hu
  by_cases h : u ≤ min x y
  · have hd := le_min_iff.mp h
    rw [max_eq_left (sub_nonneg.mpr hd.1), max_eq_left (sub_nonneg.mpr hd.2)]
    exact tri_support_cut hx hy ht hu hd.1 hd.2
  have hmin := tri_support_cut hx hy ht (le_min hx hy) (min_le_left x y) (min_le_right x y)
  have hm := mul_le_mul_of_nonneg_right (not_le.mp h).le ht
  have hz := mul_nonneg (le_max_right (x-u) 0) (le_max_right (y-u) 0)
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy] at hmin hm
    nlinarith
  · rw [min_eq_right hyx] at hmin hm
    nlinarith

lemma tri_comm (x y t : ℝ) : triangleBound x y t = triangleBound y x t := by
  unfold triangleBound
  rw [add_comm x y]
  ring

private lemma pos_sq (a : ℝ) : max a 0 ^ 2 + max (-a) 0 ^ 2 = a ^ 2 := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

lemma tri_rotate (x y t : ℝ) : triangleBound x y t = triangleBound x t y := by
  have h := pos_sq (x+y-t)
  have g := pos_sq (x+t-y)
  rw [show -(x+y-t) = t-x-y by ring] at h
  rw [show -(x+t-y) = y-x-t by ring] at g
  unfold triangleBound
  rw [show x-t-y = x-y-t by ring]
  nlinarith

lemma max_scale {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    max (r*a) 0 = r * max a 0 := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr h), mul_zero]
  · rw [max_eq_left h, max_eq_left (mul_nonneg hr h)]

lemma tri_scale {r : ℝ} (hr : 0 ≤ r) (a b t : ℝ) :
    triangleBound (r*a) (r*b) (r*t) = r^2 * triangleBound a b t := by
  unfold triangleBound
  rw [show r*a+r*b-r*t = r*(a+b-t) by ring,
      show r*a-r*b-r*t = r*(a-b-t) by ring,
      show r*b-r*a-r*t = r*(b-a-t) by ring]
  rw [max_scale hr, max_scale hr, max_scale hr]
  ring

lemma phi_scale {r : ℝ} (hr : 0 ≤ r) (a t : ℝ) :
    phi (r*a) (r*t) = r^2 * phi a t := by
  unfold phi
  rw [← mul_sub, max_scale hr]
  ring

lemma hit_le_pairs (X Z T : Finset ℤ) :
    (hit X Z T).card ≤ X.card * Z.card :=
  (card_filter_le (X ×ˢ Z) _).trans (le_of_eq (card_product X Z))

lemma hit_le_xt (X Z T : Finset ℤ) :
    (hit X Z T).card ≤ X.card * T.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => (p.1, 2*p.1+p.2)) ?_ ?_
  · intro p hp
    exact mem_product.mpr ⟨(hit_mem.mp hp).1, (hit_mem.mp hp).2.2⟩
  · rintro ⟨a,b⟩ _ ⟨x,z⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by dsimp; omega)

lemma hit_le_zt (X Z T : Finset ℤ) :
    (hit X Z T).card ≤ Z.card * T.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => (p.2, 2*p.1+p.2)) ?_ ?_
  · intro p hp
    exact mem_product.mpr ⟨(hit_mem.mp hp).2.1, (hit_mem.mp hp).2.2⟩
  · rintro ⟨a,b⟩ _ ⟨x,z⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by dsimp; omega) h.1

lemma chain_bound (T : Finset ℤ) (k : ℕ) (X Z : Finset ℤ) :
    (hit X Z T).card ≤ k*T.card + (X.card-k)*(Z.card-k) := by
  induction k generalizing X Z with
  | zero => simpa using hit_le_pairs X Z T
  | succ k ih =>
    by_cases hx : X.Nonempty
    · by_cases hz : Z.Nonempty
      · let a := X.min' hx
        let b := Z.max' hz
        let P : ℤ × ℤ → Prop := fun p => p.1=a ∨ p.2=b
        letI : DecidablePred P := fun p => inferInstanceAs (Decidable (p.1=a ∨ p.2=b))
        have corner : ((hit X Z T).filter P).card ≤ T.card := by
          refine card_le_card_of_injOn (fun p => 2*p.1+p.2) ?_ ?_
          · intro p hp
            exact (hit_mem.mp (mem_filter.mp hp).1).2.2
          · rintro ⟨x,z⟩ h ⟨x',z'⟩ h' e
            simp only [mem_coe, mem_filter, hit_mem, P] at h h'
            have ha : a ≤ x := X.min'_le x h.1.1
            have ha' : a ≤ x' := X.min'_le x' h'.1.1
            have hb : z ≤ b := Z.le_max' z h.1.2.1
            have hb' : z' ≤ b := Z.le_max' z' h'.1.2.1
            dsimp at e
            apply Prod.ext <;> dsimp <;> omega
        have rest : (hit X Z T).filter (fun p => ¬P p) = hit (X.erase a) (Z.erase b) T := by
          ext p
          simp only [mem_filter, hit_mem, P, mem_erase]
          tauto
        have whole := card_filter_add_card_filter_not (s := hit X Z T) P
        rw [rest] at whole
        have h := ih (X.erase a) (Z.erase b)
        rw [card_erase_of_mem (show a ∈ X from X.min'_mem hx),
            card_erase_of_mem (show b ∈ Z from Z.max'_mem hz),
            Nat.sub_sub, Nat.sub_sub] at h
        have hstep : k.succ*T.card = k*T.card + T.card := Nat.succ_mul _ _
        rw [hstep]
        rw [add_comm (1 : ℕ) k] at h
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hz, hit]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hx, hit]

lemma triangle_hit (X Z T : Finset ℤ) :
    ((hit X Z T).card : ℝ) ≤ triangleBound X.card Z.card T.card + 1/4 := by
  have hx : 0 ≤ (X.card : ℝ) := by positivity
  have hz : 0 ≤ (Z.card : ℝ) := by positivity
  have ht : 0 ≤ (T.card : ℝ) := by positivity
  by_cases a : X.card+Z.card ≤ T.card
  · rw [tri_big_t (t:=(T.card:ℝ)) hx hz (by exact_mod_cast a)]
    have h : ((hit X Z T).card : ℝ) ≤ (X.card : ℝ) * Z.card := by
      exact_mod_cast hit_le_pairs X Z T
    linarith
  by_cases b : Z.card+T.card ≤ X.card
  · rw [tri_big_x (x:=(X.card:ℝ)) ht hz (by exact_mod_cast b)]
    have h : ((hit X Z T).card : ℝ) ≤ (Z.card : ℝ) * T.card := by
      exact_mod_cast hit_le_zt X Z T
    linarith
  by_cases c : X.card+T.card ≤ Z.card
  · rw [tri_big_y (y:=(Z.card:ℝ)) ht hx (by exact_mod_cast c)]
    have h : ((hit X Z T).card : ℝ) ≤ (X.card : ℝ) * T.card := by
      exact_mod_cast hit_le_xt X Z T
    linarith
  let k := (X.card + Z.card + 1 - T.card) / 2
  have ku : k ≤ X.card := by dsimp [k]; omega
  have kv : k ≤ Z.card := by dsimp [k]; omega
  have h := chain_bound T k X Z
  have hr : ((hit X Z T).card : ℝ) ≤
      (k : ℝ)*T.card + ((X.card-k : ℕ) : ℝ) * ((Z.card-k : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub ku, Nat.cast_sub kv] at hr
  have e1 : (X.card : ℝ)+Z.card ≤ 2*k+T.card+1 := by
    exact_mod_cast (show X.card+Z.card ≤ 2*k+T.card+1 by dsimp [k]; omega)
  have e2 : 2*(k : ℝ)+T.card ≤ (X.card : ℝ)+Z.card+1 := by
    exact_mod_cast (show 2*k+T.card ≤ X.card+Z.card+1 by dsimp [k]; omega)
  have eu := mul_nonneg (sub_nonneg.mpr e1) (sub_nonneg.mpr e2)
  rw [tri_inner (x:=(X.card:ℝ)) (y:=(Z.card:ℝ)) (t:=(T.card:ℝ))
                (by exact_mod_cast (not_le.mp a).le) (by exact_mod_cast (not_le.mp b).le)
                (by exact_mod_cast (not_le.mp c).le)]
  nlinarith

end Affine013

namespace Affine013

def ParityNumbers : Prop :=
  ∀ (X Y U V : Fin 3 → ℝ) (p q s d v r c₀ c₁ c₂ : ℝ),
    (∀ i, 0 ≤ X i) → (∀ i, 0 ≤ Y i) → (∀ i, 0 ≤ U i) → (∀ i, 0 ≤ V i) →
    (∑ i, X i) = p → (∑ i, Y i) = q → (∀ i, U i + V i = X (i+1)) →
    0 < q → q ≤ p → 0 ≤ d → d ≤ s → 0 ≤ v →
    r ≤ 0 →
    r ≤ (∑ i, X i * Y i)/2 + q^2/4 - p*q/3 →
    r + c₀ ≤ phi p (s+d) + (∑ i, X i * Y i)/2 + q^2/4 - p*q/3 →
    c₂ ≤ q*v →
    c₀ + c₁ + c₂ ≤
      (∑ i, (triangleBound (X i+Y i) (X (i+1)) (s+d) +
             triangleBound (X i+Y i) (Y (i+1)) v)) + 3/2 →
    c₀ + c₁ ≤ (∑ i, triangleBound (X i+Y i) (X (i+1)) (s+d)) + 3/4 →
    c₀ ≤ (∑ i, (triangleBound (X i) (U i) s + triangleBound (X i) (V i) d)) + 3/2 →
    c₁ ≤ (∑ i, (triangleBound (Y i) (U i) d + triangleBound (Y i) (V i) s)) + 3/2 →
    r + c₀ + c₁ + c₂ ≤ phi (p+q) (s+d+v) + 6

end Affine013


namespace Affine013
open Finset
open scoped BigOperators

def modIndex (k : ℤ) (i : Fin 3) : ℤ := (k * (i.val : ℤ)) % 3

def modRow (A : Finset ℤ) (k : ℤ) (i : Fin 3) : Finset ℤ :=
  part A 3 (modIndex k i)

def modClass (k x : ℤ) : Fin 3 :=
  ⟨((k*x) % 3).toNat, by omega⟩

lemma modClass_iff (k x : ℤ) (i : Fin 3) (hk : k = 1 ∨ k = 2) :
    modClass k x = i ↔ x % 3 = modIndex k i := by
  have hi := i.isLt
  constructor
  · intro h
    have hh : ((k*x) % 3).toNat = i.val := congrArg Fin.val h
    unfold modIndex
    rcases hk with rfl | rfl <;> omega
  · intro h
    apply Fin.ext
    change ((k*x) % 3).toNat = i.val
    unfold modIndex at h
    rcases hk with rfl | rfl <;> omega

lemma modIndex_next (k : ℤ) (i : Fin 3) (hk : k = 1 ∨ k = 2) :
    modIndex k (i+1) = (modIndex k i+k) % 3 := by
  rcases hk with rfl | rfl <;> fin_cases i <;> decide

lemma sum_modRow_card (A : Finset ℤ) (k : ℤ) (hk : k = 1 ∨ k = 2) :
    (∑ i : Fin 3, (modRow A k i).card) = A.card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := A) (f := modClass k)
    (t := Finset.univ) (by intro x hx; simp)
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have he : modRow A k i = A.filter (fun a => modClass k a = i) := by
    ext a
    simp only [modRow,mem_part,Finset.mem_filter,modClass_iff k a i hk]
  rw [he]

lemma modRow_card_union (A B : Finset ℤ) (k : ℤ) (i : Fin 3)
    (h : Disjoint A B) :
    (modRow (A ∪ B) k i).card = (modRow A k i).card + (modRow B k i).card := by
  have he : modRow (A ∪ B) k i = modRow A k i ∪ modRow B k i := by
    ext x
    simp only [modRow,mem_part,Finset.mem_union]
    tauto
  rw [he]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun a ha hb =>
      Finset.disjoint_left.mp h (mem_part.mp ha).1 (mem_part.mp hb).1)

lemma hit_fiber_mod3 (L R T : Finset ℤ) (k u : ℤ)
    (hT : ∀ t ∈ T, t % 3 = k) :
    (hit L R T).filter (fun p => p.1 % 3=u) =
      hit (part L 3 u) (part R 3 ((u+k) % 3)) T := by
  ext x
  simp only [Finset.mem_filter,hit_mem,mem_part]
  constructor
  · rintro ⟨⟨hx,hz,ht⟩,he⟩
    have hsum := hT _ ht
    exact ⟨⟨hx,he⟩,⟨hz,by omega⟩,ht⟩
  · rintro ⟨⟨hx,he⟩,⟨hz,_⟩,ht⟩
    exact ⟨⟨hx,hz,ht⟩,he⟩

lemma hit_split_mod3 (L R T : Finset ℤ) (k : ℤ)
    (hk : k = 1 ∨ k = 2) (hT : ∀ t ∈ T, t % 3 = k) :
    (hit L R T).card =
      ∑ i : Fin 3, (hit (modRow L k i) (modRow R k (i+1)) T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := fun p : ℤ × ℤ => modClass k p.1) (s := hit L R T)
    (by intro x hx; simp)]
  apply Finset.sum_congr rfl
  intro i _
  have h : (hit L R T).filter (fun p => modClass k p.1 = i) =
      (hit L R T).filter (fun p => p.1 % 3 = modIndex k i) := by
    ext p
    simp only [Finset.mem_filter,modClass_iff _ _ _ hk]
  rw [h, hit_fiber_mod3 L R T k (modIndex k i) hT]
  simp only [modRow, modIndex_next k i hk]

lemma hit_split_mod3_zero (L R T : Finset ℤ) (k : ℤ)
    (hk : k = 1 ∨ k = 2) (hT : ∀ t ∈ T, t % 3 = 0) :
    (hit L R T).card = ∑ i : Fin 3, (hit (modRow L k i) (modRow R k i) T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := fun p : ℤ × ℤ => modClass k p.1) (s := hit L R T)
    (by intro x hx; simp)]
  apply Finset.sum_congr rfl
  intro i _
  have h : (hit L R T).filter (fun p => modClass k p.1 = i) =
      (hit L R T).filter (fun p => p.1 % 3 = modIndex k i) := by
    ext p
    simp only [Finset.mem_filter,modClass_iff _ _ _ hk]
  rw [h, hit_fiber_mod3 L R T 0 (modIndex k i) hT]
  simp only [modRow, modIndex, add_zero, Int.emod_emod]

lemma hit_target_parity (L R T : Finset ℤ) (e : ℤ)
    (hR : ∀ z ∈ R, z % 2=e) :
    hit L R T = hit L R (part T 2 e) := by
  ext p
  simp only [hit_mem,mem_part]
  constructor
  · rintro ⟨hx,hz,ht⟩
    have h := hR _ hz
    exact ⟨hx,hz,ht,by omega⟩
  · rintro ⟨hx,hz,ht,_⟩
    exact ⟨hx,hz,ht⟩

lemma union_quarters (A : Finset ℤ) (e w : ℤ) (hw₀ : 0 ≤ w) (hw₄ : w < 4)
    (hw : w % 2=e) (hA : ∀ x ∈ A, x % 2=e) :
    part A 4 w ∪ part A 4 ((w+2) % 4) = A := by
  ext x
  simp only [Finset.mem_union,mem_part]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    have hp := hA x hx
    have hh : x % 4=w ∨ x % 4=(w+2) % 4 := by omega
    rcases hh with hh | hh
    · exact Or.inl ⟨hx,hh⟩
    · exact Or.inr ⟨hx,hh⟩

lemma card_quarters (A : Finset ℤ) (e w : ℤ) (hw₀ : 0 ≤ w) (hw₄ : w < 4)
    (hw : w % 2=e) (hA : ∀ x ∈ A, x % 2=e) :
    A.card = (part A 4 w).card + (part A 4 ((w+2) % 4)).card := by
  conv_lhs => rw [← union_quarters A e w hw₀ hw₄ hw hA]
  exact Finset.card_union_of_disjoint (part_disjoint A 4 (by omega))

lemma hit_right_quarter (L R T : Finset ℤ) (c j : ℤ)
    (hL : ∀ x ∈ L, x % 2=c) (hT : ∀ t ∈ T, t % 4=j) :
    hit L R T = hit L (part R 4 ((j-2*c) % 4)) T := by
  ext p
  simp only [hit_mem,mem_part]
  constructor
  · rintro ⟨hx,hz,ht⟩
    have hh := hL _ hx
    have hh' := hT _ ht
    exact ⟨hx,⟨hz,by omega⟩,ht⟩
  · rintro ⟨hx,⟨hz,_⟩,ht⟩
    exact ⟨hx,hz,ht⟩

lemma hit_two_quarters (L R T : Finset ℤ) (c e w : ℤ) (hw₀ : 0 ≤ w) (hw₄ : w < 4)
    (hw : w % 2=e) (hL : ∀ x ∈ L, x % 2=c) (hT : ∀ x ∈ T, x % 2=e) :
    (hit L R T).card =
      (hit L (part R 4 ((w-2*c) % 4)) (part T 4 w)).card +
      (hit L (part R 4 ((((w+2) % 4)-2*c) % 4)) (part T 4 ((w+2) % 4))).card := by
  have h₀ := hit_card_union_target L R (part T 4 w) (part T 4 ((w+2) % 4))
    (part_disjoint T 4 (by omega))
  rw [union_quarters T e w hw₀ hw₄ hw hT] at h₀
  rw [hit_right_quarter L R (part T 4 w) c w hL
        (fun _ h => (mem_part.mp h).2),
    hit_right_quarter L R (part T 4 ((w+2) % 4)) c ((w+2) % 4) hL
        (fun _ h => (mem_part.mp h).2)] at h₀
  exact h₀

end Affine013


namespace Affine013
open Finset
open scoped BigOperators

lemma r_mixed_first (A : Finset ℤ) (e k : ℤ) (hk : k=1 ∨ k=2) :
    ((hit (part A 2 (1-e)) (part A 2 e) (mult3 A)).card : ℝ) ≤
      (∑ i : Fin 3, ((modRow (part A 2 e) k i).card : ℝ) *
        ((modRow (part A 2 (1-e)) k i).card : ℝ)) := by
  rw [hit_split_mod3_zero _ _ _ k hk (fun _ h => (mem_mult3.mp h).1)]
  push_cast
  apply Finset.sum_le_sum
  intro i _
  have hi := hit_le_pairs (modRow (part A 2 (1-e)) k i)
    (modRow (part A 2 e) k i) (mult3 A)
  rw [mul_comm] at hi
  exact_mod_cast hi

lemma r_mixed_second (A : Finset ℤ) (e : ℤ) (he : e = 0 ∨ e = 1) :
    ((hit (part A 2 e) (part A 2 (1-e)) (mult3 A)).card : ℝ) ≤
      ((part A 2 (1-e)).card : ℝ)^2/2 := by
  let Y := part A 2 (1-e)
  let U := part Y 4 (1-e)
  let V := part Y 4 (3-e)
  have hq : Y.card = U.card + V.card := by
    have h := card_quarters Y (1-e) (1-e) (by omega) (by omega)
      (by omega) (fun _ hm => (mem_part.mp hm).2)
    simpa only [U,V,show (1-e+2) % 4=3-e by omega] using h
  let S := (U ×ˢ V) ∪ (V ×ˢ U)
  have hInjection : (hit (part A 2 e) Y (mult3 A)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.2,(2*p.1+p.2)/3)) ?_ ?_
    · rintro ⟨x,z⟩ hp
      change (x,z) ∈ hit (part A 2 e) Y (mult3 A) at hp
      obtain ⟨hx,hz,ht⟩ := hit_mem.mp hp
      obtain ⟨hm,hy⟩ := mem_mult3.mp ht
      change (2*x+z) % 3=0 at hm
      change (2*x+z)/3∈A at hy
      have hxp := (mem_part.mp hx).2
      have hzp := (mem_part.mp hz).2
      change x % 2=e at hxp
      change z % 2=1-e at hzp
      let y := (2*x+z)/3
      have hxy : 2*x+z=3*y := by dsimp [y]; omega
      have hzp' : y % 2=1-e := by omega
      have hyY : y∈Y := mem_part.mpr ⟨hy,hzp'⟩
      have hquarters : (z % 4=1-e ∧ y % 4=3-e) ∨ (z % 4=3-e ∧ y % 4=1-e) := by omega
      change (z,y)∈S
      simp only [S,Finset.mem_union,Finset.mem_product,U,V,mem_part]
      rcases hquarters with h | h
      · exact Or.inl ⟨⟨hz,h.1⟩,⟨hyY,h.2⟩⟩
      · exact Or.inr ⟨⟨hz,h.1⟩,⟨hyY,h.2⟩⟩
    · rintro ⟨x,z⟩ hp ⟨x',z'⟩ hp' hh
      change (x,z) ∈ hit (part A 2 e) Y (mult3 A) at hp
      change (x',z') ∈ hit (part A 2 e) Y (mult3 A) at hp'
      have hz : z=z' := congrArg Prod.fst hh
      have hy : (2*x+z)/3=(2*x'+z')/3 := congrArg Prod.snd hh
      have h3 : (2*x+z) % 3=0 := (mem_mult3.mp (hit_mem.mp hp).2.2).1
      have h3' : (2*x'+z') % 3=0 := (mem_mult3.mp (hit_mem.mp hp').2.2).1
      exact Prod.ext (by dsimp; omega) hz
  have hb : S.card ≤ U.card*V.card+V.card*U.card := by
    simpa only [S,Finset.card_product] using
      Finset.card_union_le (U ×ˢ V) (V ×ˢ U)
  have hb' : ((hit (part A 2 e) Y (mult3 A)).card : ℝ) ≤
      (U.card : ℝ)*V.card+(V.card : ℝ)*U.card := by
    exact_mod_cast hInjection.trans hb
  have hqr : (Y.card : ℝ) = (U.card : ℝ)+V.card := by exact_mod_cast hq
  change ((hit (part A 2 e) Y (mult3 A)).card : ℝ) ≤ (Y.card : ℝ)^2/2
  rw [hqr]
  nlinarith only [hb',sq_nonneg ((U.card : ℝ)-V.card)]

lemma parity_union (A : Finset ℤ) (e : ℤ) (he : e=0 ∨ e=1) :
    part A 2 e ∪ part A 2 (1-e) = A := by
  rcases he with rfl | rfl
  · simpa using union_part_two A
  · simpa [Finset.union_comm] using union_part_two A

lemma parity_disjoint (A : Finset ℤ) (e : ℤ) :
    Disjoint (part A 2 e) (part A 2 (1-e)) :=
  part_disjoint A 2 (by omega)

lemma parity_card_sum (A : Finset ℤ) (e : ℤ) (he : e=0 ∨ e=1) :
    A.card = (part A 2 e).card + (part A 2 (1-e)).card := by
  conv_lhs => rw [← parity_union A e he]
  exact Finset.card_union_of_disjoint (parity_disjoint A e)

lemma hit_same_parity_full (A : Finset ℤ) (e : ℤ) :
    (hit (part A 2 e) (part A 2 e) (mult3 A)).card = full (part A 2 e) := by
  unfold full
  congr 1
  ext p
  simp only [hit_mem,mem_mult3,mem_part]
  constructor
  · rintro ⟨hx,hz,hm,hy⟩
    exact ⟨hx,hz,hm,hy,by omega⟩
  · rintro ⟨hx,hz,hm,hy,_⟩
    exact ⟨hx,hz,hm,hy⟩

lemma full_split_parity (A : Finset ℤ) (e : ℤ) (he : e=0 ∨ e=1) :
    full A =
      full (part A 2 e) + full (part A 2 (1-e)) +
      (hit (part A 2 e) (part A 2 (1-e)) (mult3 A)).card +
      (hit (part A 2 (1-e)) (part A 2 e) (mult3 A)).card := by
  let X := part A 2 e
  let Y := part A 2 (1-e)
  have hU : X ∪ Y = A := parity_union A e he
  have hD : Disjoint X Y := parity_disjoint A e
  have hR := hit_card_union_right A X Y (mult3 A) hD
  have hX := hit_card_union_left X Y X (mult3 A) hD
  have hY := hit_card_union_left X Y Y (mult3 A) hD
  rw [hU] at hR hX hY
  change full A = (hit A X (mult3 A)).card + (hit A Y (mult3 A)).card at hR
  change full A = full X + full Y + (hit X Y (mult3 A)).card + (hit Y X (mult3 A)).card
  rw [hR,hX,hY]
  have hx : (hit X X (mult3 A)).card = full X := hit_same_parity_full A e
  have hy : (hit Y Y (mult3 A)).card = full Y := hit_same_parity_full A (1-e)
  omega

end Affine013


namespace Affine013
open Finset
open scoped BigOperators

lemma triangle_sum_rows (L R T : Finset ℤ) (k : ℤ)
    (hk : k = 1 ∨ k = 2) (hT : ∀ t ∈ T, t % 3 = k) :
    ((hit L R T).card : ℝ) ≤
      (∑ i : Fin 3, triangleBound (modRow L k i).card (modRow R k (i+1)).card T.card) + 3/4 := by
  rw [hit_split_mod3 L R T k hk hT]
  push_cast
  calc
    _ ≤ ∑ i : Fin 3,
        (triangleBound (modRow L k i).card (modRow R k (i+1)).card T.card + 1/4) := by
      apply Finset.sum_le_sum
      intro i _
      exact triangle_hit _ _ _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      norm_num [Fin.sum_univ_three]

lemma triangle_sum_quarters (L R T : Finset ℤ) (k c e w : ℤ)
    (hk : k=1 ∨ k=2) (hw₀ : 0 ≤ w) (hw₄ : w < 4) (hw : w % 2=e)
    (hL : ∀ x ∈ L, x % 2=c) (hT₂ : ∀ t ∈ T, t % 2=e) (hT₃ : ∀ t ∈ T, t % 3=k) :
    ((hit L R T).card : ℝ) ≤
      (∑ i : Fin 3, (triangleBound (modRow L k i).card
          (part (modRow R k (i+1)) 4 ((w-2*c) % 4)).card (part T 4 w).card +
        triangleBound (modRow L k i).card
          (part (modRow R k (i+1)) 4 ((((w+2) % 4)-2*c) % 4)).card
          (part T 4 ((w+2) % 4)).card)) + 3/2 := by
  rw [hit_split_mod3 L R T k hk hT₃]
  push_cast
  calc
    _ ≤ ∑ i : Fin 3, ((triangleBound (modRow L k i).card
          (part (modRow R k (i+1)) 4 ((w-2*c) % 4)).card (part T 4 w).card +
        triangleBound (modRow L k i).card
          (part (modRow R k (i+1)) 4 ((((w+2) % 4)-2*c) % 4)).card
          (part T 4 ((w+2) % 4)).card) + 1/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hit_two_quarters (modRow L k i) (modRow R k (i+1)) T c e w hw₀ hw₄ hw
        (fun _ h => hL _ (mem_part.mp h).1) hT₂, Nat.cast_add]
      have h₁ := triangle_hit (modRow L k i)
        (part (modRow R k (i+1)) 4 ((w-2*c) % 4)) (part T 4 w)
      have h₂ := triangle_hit (modRow L k i)
        (part (modRow R k (i+1)) 4 ((((w+2) % 4)-2*c) % 4)) (part T 4 ((w+2) % 4))
      linarith only [h₁,h₂]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      norm_num [Fin.sum_univ_three]

end Affine013


namespace Affine013
open Finset
open scoped BigOperators

theorem parity_step_of_numbers (P : ParityNumbers) : ParityStep := by
  classical
  intro A T hT hGood hBoth hShape
  obtain ⟨k,hk,hTk⟩ := hT
  have hEe : ∃ e : ℤ, (e=0 ∨ e=1) ∧ (part A 2 (1-e)).card ≤ (part A 2 e).card := by
    by_cases h : (part A 2 1).card ≤ (part A 2 0).card
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1, Or.inr rfl, by simpa using (not_le.mp h).le⟩
  obtain ⟨e,he,hM⟩ := hEe
  have he' : 1-e=0 ∨ 1-e=1 := by omega
  let A₀ := part A 2 e
  let A₁ := part A 2 (1-e)
  let p : ℝ := A₀.card
  let q : ℝ := A₁.card
  let T₀ := part T 2 e
  let T₁ := part T 2 (1-e)
  let t₁ : ℝ := T₁.card
  have hA₀ : ∀ a ∈ A₀, a % 2=e := fun _ h => (mem_part.mp h).2
  have hA₁ : ∀ a ∈ A₁, a % 2=1-e := fun _ h => (mem_part.mp h).2
  have hT₀ : ∀ t ∈ T₀, t % 2=e := fun _ h => (mem_part.mp h).2
  have hTk₀ : ∀ t ∈ T₀, t % 3=k := fun t h => hTk t (mem_part.mp h).1
  have hTk₁ : ∀ t ∈ T₁, t % 3=k := fun t h => hTk t (mem_part.mp h).1
  have hAU : A₀ ∪ A₁ = A := parity_union A e he
  have hAD : Disjoint A₀ A₁ := parity_disjoint A e
  have hpq : (A.card : ℝ) = p+q := by
    dsimp only [p,q,A₀,A₁]
    exact_mod_cast (parity_card_sum A e he)
  have hpc : 0 < A₀.card := Finset.card_pos.mpr (hBoth e he)
  have hqc : 0 < A₁.card := Finset.card_pos.mpr (hBoth (1-e) he')
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast hqc
  have hqp : q ≤ p := by
    dsimp only [q,p,A₀,A₁]
    exact_mod_cast hM
  have hApos : A.card ≠ 0 := by
    obtain ⟨a,ha⟩ := hBoth e he
    exact Finset.card_ne_zero_of_mem ((mem_part.mp ha).1)

  have hW : ∃ w : ℤ, (w=e ∨ w=e+2) ∧
      (part T₀ 4 ((w+2) % 4)).card ≤ (part T₀ 4 w).card := by
    by_cases h : (part T₀ 4 (e+2)).card ≤ (part T₀ 4 e).card
    · exact ⟨e,Or.inl rfl,by simpa only [show (e+2) % 4=e+2 by omega] using h⟩
    · refine ⟨e+2,Or.inr rfl,?_⟩
      rw [show (e+2+2) % 4=e by omega]
      omega
  obtain ⟨w,hw0,hwSize⟩ := hW
  have hw₀ : 0 ≤ w := by omega
  have hw₄ : w < 4 := by omega
  have hw : w % 2=e := by omega
  let s : ℝ := (part T₀ 4 w).card
  let d : ℝ := (part T₀ 4 ((w+2) % 4)).card
  let u₄ := (w-2*e) % 4
  let v₄ := (u₄+2) % 4
  have hu₄₀ : 0 ≤ u₄ := by dsimp [u₄]; omega
  have hu₄₄ : u₄ < 4 := by dsimp [u₄]; omega
  have hu₄₂ : u₄ % 2=e := by dsimp [u₄]; omega
  have hnext : (((w+2) % 4)-2*e) % 4=v₄ := by dsimp [u₄,v₄]; omega
  have hflip₀ : (w-2*(1-e)) % 4=v₄ := by dsimp [u₄,v₄]; omega
  have hflip₁ : (((w+2) % 4)-2*(1-e)) % 4=u₄ := by dsimp [u₄]; omega
  let X : Fin 3 → ℝ := fun i => (modRow A₀ k i).card
  let Y : Fin 3 → ℝ := fun i => (modRow A₁ k i).card
  let U : Fin 3 → ℝ := fun i => (part (modRow A₀ k (i+1)) 4 u₄).card
  let V : Fin 3 → ℝ := fun i => (part (modRow A₀ k (i+1)) 4 v₄).card
  have hXS : (∑ i : Fin 3, X i) = p := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_modRow_card A₀ k hk)
    simpa only [Nat.cast_sum, X, p] using h
  have hYS : (∑ i : Fin 3, Y i) = q := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_modRow_card A₁ k hk)
    simpa only [Nat.cast_sum, Y, q] using h
  have hUV (i : Fin 3) : U i + V i = X (i+1) := by
    have h := card_quarters (modRow A₀ k (i+1)) e u₄ hu₄₀ hu₄₄ hu₄₂
      (fun a ha => hA₀ a (mem_part.mp ha).1)
    dsimp only [U,V,X,v₄]
    exact_mod_cast h.symm
  have hRow (i : Fin 3) : ((modRow A k i).card : ℝ) = X i + Y i := by
    have h := modRow_card_union A₀ A₁ k i hAD
    rw [hAU] at h
    dsimp only [X,Y]
    exact_mod_cast h
  have hTLen : (T₀.card : ℝ) = s+d := by
    dsimp only [s,d]
    exact_mod_cast (card_quarters T₀ e w hw₀ hw₄ hw hT₀)
  have htLen : (T.card : ℝ) = s+d+t₁ := by
    have h : (T.card : ℝ) = (T₀.card : ℝ) + T₁.card := by
      dsimp only [T₀,T₁]
      exact_mod_cast (parity_card_sum T e he)
    rw [h,hTLen]
  have hds : d ≤ s := by
    dsimp only [d,s]
    exact_mod_cast hwSize

  let c₀ : ℝ := (hit A₀ A₀ T₀).card
  let c₁ : ℝ := (hit A₁ A₀ T₀).card
  let c₂ : ℝ := (hit A A₁ T₁).card
  let r : ℝ := (full A : ℝ)/2 - (p+q)^2/6 - (7*(p+q)-12)
  let I : ℝ := ∑ i : Fin 3, X i * Y i
  have hcMaj : c₀+c₁ = ((hit A A₀ T₀).card : ℝ) := by
    have h := hit_card_union_left A₀ A₁ A₀ T₀ hAD
    rw [hAU] at h
    dsimp only [c₀,c₁]
    exact_mod_cast h.symm
  have hcTot : ((hit A A T).card : ℝ) = c₀+c₁+c₂ := by
    have h := hit_card_union_right A A₀ A₁ T hAD
    rw [hAU, hit_target_parity A A₀ T e hA₀, hit_target_parity A A₁ T (1-e) hA₁] at h
    rw [hcMaj]
    dsimp only [c₂]
    exact_mod_cast h

  have hR : (full A : ℝ) = (full A₀ : ℝ) + full A₁ +
      (hit A₀ A₁ (mult3 A)).card + (hit A₁ A₀ (mult3 A)).card := by
    exact_mod_cast (full_split_parity A e he)
  have hM₁ : ((hit A₁ A₀ (mult3 A)).card : ℝ) ≤ I := r_mixed_first A e k hk
  have hM₂ : ((hit A₀ A₁ (mult3 A)).card : ℝ) ≤ q^2/2 := r_mixed_second A e he
  have hG₀ : Good A₀ := hGood e he
  have hG₁ : Good A₁ := hGood (1-e) he'
  have hP₀ : (full A₀ : ℝ)/2 ≤ p^2/6+7*p-6 := by
    have h := hG₀.1
    simp only [err,if_neg (Nat.ne_of_gt hpc)] at h
    dsimp only [p]
    linarith only [h]
  have hP₁ : (full A₁ : ℝ)/2 ≤ q^2/6+7*q-6 := by
    have h := hG₁.1
    simp only [err,if_neg (Nat.ne_of_gt hqc)] at h
    dsimp only [q]
    linarith only [h]
  have hP₀C : (full A₀ : ℝ)/2+c₀ ≤ p^2/6+phi p (s+d)+7*p-6 := by
    have h := hG₀.2 T₀ ⟨k,hk,hTk₀⟩
    rw [hTLen] at h
    simp only [err,if_neg (Nat.ne_of_gt hpc)] at h
    dsimp only [p,c₀]
    linarith only [h]
  have hr₀ : r ≤ 0 := by
    rw [hpq] at hShape
    dsimp only [r]
    linarith only [hShape]
  have hr₁ : r ≤ I/2 + q^2/4 - p*q/3 := by
    dsimp only [r]
    nlinarith only [hR,hM₁,hM₂,hP₀,hP₁]
  have hrC : r+c₀ ≤ phi p (s+d) + I/2 + q^2/4 - p*q/3 := by
    dsimp only [r]
    nlinarith only [hR,hM₁,hM₂,hP₀C,hP₁]
  have hc₂ : c₂ ≤ q*t₁ := by
    dsimp only [c₂,q,t₁]
    exact_mod_cast (hit_le_zt A A₁ T₁)
  have htriMaj : c₀+c₁ ≤
      (∑ i : Fin 3, triangleBound (X i+Y i) (X (i+1)) (s+d)) + 3/4 := by
    rw [hcMaj,← hTLen]
    simpa only [hRow] using triangle_sum_rows A A₀ T₀ k hk hTk₀
  have htriMin : c₂ ≤
      (∑ i : Fin 3, triangleBound (X i+Y i) (Y (i+1)) t₁) + 3/4 := by
    simpa only [hRow] using triangle_sum_rows A A₁ T₁ k hk hTk₁
  have htriTot : c₀+c₁+c₂ ≤
      (∑ i : Fin 3, (triangleBound (X i+Y i) (X (i+1)) (s+d) +
                     triangleBound (X i+Y i) (Y (i+1)) t₁)) + 3/2 := by
    rw [Finset.sum_add_distrib]
    linarith only [htriMaj,htriMin]
  have hC₀ : c₀ ≤ (∑ i : Fin 3, (triangleBound (X i) (U i) s +
      triangleBound (X i) (V i) d)) + 3/2 := by
    have h := triangle_sum_quarters A₀ A₀ T₀ k e e w hk hw₀ hw₄ hw hA₀ hT₀ hTk₀
    rw [hnext] at h
    exact h
  have hC₁ : c₁ ≤ (∑ i : Fin 3, (triangleBound (Y i) (U i) d +
      triangleBound (Y i) (V i) s)) + 3/2 := by
    have h := triangle_sum_quarters A₁ A₀ T₀ k (1-e) e w hk hw₀ hw₄ hw hA₁ hT₀ hTk₀
    rw [hflip₀,hflip₁] at h
    have hrev : (∑ i : Fin 3, (triangleBound (Y i) (V i) s +
        triangleBound (Y i) (U i) d)) =
        ∑ i : Fin 3, (triangleBound (Y i) (U i) d +
          triangleBound (Y i) (V i) s) := by
      apply Finset.sum_congr rfl
      intros
      exact add_comm _ _
    rw [← hrev]
    exact h

  have hXn : ∀ i : Fin 3, 0 ≤ X i :=
    fun i => Nat.cast_nonneg (α := ℝ) (modRow A₀ k i).card
  have hYn : ∀ i : Fin 3, 0 ≤ Y i :=
    fun i => Nat.cast_nonneg (α := ℝ) (modRow A₁ k i).card
  have hUn : ∀ i : Fin 3, 0 ≤ U i :=
    fun i => Nat.cast_nonneg (α := ℝ) (part (modRow A₀ k (i+1)) 4 u₄).card
  have hVn : ∀ i : Fin 3, 0 ≤ V i :=
    fun i => Nat.cast_nonneg (α := ℝ) (part (modRow A₀ k (i+1)) 4 v₄).card
  have hdn : 0 ≤ d := Nat.cast_nonneg (α := ℝ) (part T₀ 4 ((w+2) % 4)).card
  have htn : 0 ≤ t₁ := Nat.cast_nonneg (α := ℝ) T₁.card
  have hb := P X Y U V p q s d t₁ r c₀ c₁ c₂ hXn hYn hUn hVn
    hXS hYS hUV hq hqp hdn hds htn hr₀ hr₁ hrC hc₂ htriTot htriMaj hC₀ hC₁
  rw [err, if_neg hApos, hpq, htLen, hcTot]
  dsimp only [r] at hb
  linarith only [hb]


theorem full_upper_of_numbers (P : ParityNumbers) (A : Finset ℤ) :
    (full A : ℝ) ≤ (A.card : ℝ)^2/3 + 14*A.card :=
  full_upper_of_parity (parity_step_of_numbers P) A

end Affine013


namespace Affine013

theorem frozen_of_numbers (P : ParityNumbers) :
    (by
      classical
      exact
        Filter.limsup (fun n : ℕ => ((sSup {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ k = ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + 3*(p.2-p.1) ∈ A)).card} : ℕ) : ℝ) / (n : ℝ)^2) Filter.atTop = 1/3) :=
  frozen_of_full (full_upper_of_numbers P)

end Affine013
