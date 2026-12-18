import Mathlib
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Masks
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.Popcount
import Conjectures.Cuts.Refute7b27394d020e858209798f1b.ChainBound

/-!
Exclude the first 20020 indices from the sieve, charging them
in full. The rest split into classes modulo 5005. In each class
a masked position and a prime pair are mutually exclusive.
-/

namespace GoldbachBoard

open Finset

theorem bounded_hits (x w : ℕ) : hits 13 (x &&& ((1 <<< w) - 1)) ≤
    ((Finset.range w).filter (fun i => x.testBit i = true)).card := by
  refine le_trans (hits_le _ _) (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨_, hb⟩ := Finset.mem_filter.mp hi
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq] at hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.2, hb.1⟩

def eligible (u : ℕ) : Bool :=
  let x := 6 * u + 5
  (x % 5 != 0) && (x % 5 != 2) &&
  (x % 7 != 0) && (x % 7 != 6) &&
  (x % 11 != 0) && (x % 11 != 7) &&
  (x % 13 != 0) && (x % 13 != 12)

def points (u : ℕ) : Finset ℕ :=
  if eligible u then
    (range 143010).filter (fun i =>
      (value u i).Prime ∧ (13679709952 - value u i).Prime)
  else ∅

def mass (b : ℕ) : ℕ := ∑ u ∈ range b, (points u).card

inductive Span (a b limit : ℕ) : Prop where
  | mk (bound : mass b ≤ mass a + limit)

theorem concat_span {a b c s t : ℕ} (h : Span a b s) (k : Span b c t) :
    Span a c (s + t) := by
  cases h with
  | mk h =>
    cases k with
    | mk k =>
      constructor
      rw [← Nat.add_assoc]
      exact k.trans (Nat.add_le_add_right h _)

def vacant (a : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => vacant a d && !eligible (a + d)

theorem mass_more (a : ℕ) : mass (a + 1) = mass a + (points a).card := by
  rw [mass, mass, sum_range_succ]

theorem vacant_mass {a d : ℕ} (hv : vacant a d = true) : mass (a + d) = mass a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [vacant, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rw [← Nat.add_assoc, mass_more, ih hv.1]
    have he : points (a + d) = ∅ := by simp only [points, hv.2, Bool.false_eq_true, ite_false]
    rw [he, card_empty, add_zero]

theorem start_span : Span 0 3 0 := by
  constructor
  exact le_of_eq (vacant_mass (a := 0) (d := 3) (by decide +kernel))

theorem points_bound {t : Screen} (hv : t.valid = true) {u c : ℕ} (hu : u < 5005)
    (hc : 143010 ≤ c + hits 13 (t.mask u &&& ((1 <<< 143010) - 1))) :
    (points u).card ≤ c := by
  let D := (range 143010).filter (fun i => (t.mask u).testBit i = true)
  have hsub : points u ⊆ range 143010 := by
    unfold points
    split
    · exact filter_subset _ _
    · exact empty_subset _
  have sep : Disjoint (points u) D := by
    refine disjoint_left.mpr ?_
    intro i hi hd
    unfold points at hi
    split at hi
    · obtain ⟨hi, hp⟩ := mem_filter.mp hi
      have he := Screen.sound hv hu (mem_range.mp hi) hp
      exact Bool.false_ne_true (he.symm.trans (mem_filter.mp hd).2)
    · exact notMem_empty _ hi
  have hh := card_le_card (union_subset hsub (show D ⊆ range 143010 from filter_subset _ _))
  rw [card_union_of_disjoint sep, card_range] at hh
  exact Nat.le_of_add_le_add_right
    (hh.trans (hc.trans (Nat.add_le_add_left (bounded_hits _ _) _)))

theorem piece {t : Screen} (hv : t.valid = true) (u v c : ℕ)
    (he : (decide (u < 5005) && decide (u < v) && vacant (u + 1) (v - (u + 1))) = true)
    (hc : 143010 ≤ c + hits 13 (t.mask u &&& ((1 <<< 143010) - 1))) :
    Span u v c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have h := vacant_mass he.2
  rw [Nat.add_sub_of_le he.1.2, mass_more] at h
  constructor
  exact le_trans (le_of_eq h) (Nat.add_le_add_left (points_bound hv he.1.1 hc) _)

private theorem prime_unit {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬2 ∣ p := fun h' => (ne_of_lt (show 2 < p by omega))
    ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp h')
  have h3 : ¬3 ∣ p := fun h' => (ne_of_lt h)
    ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp h')
  omega

theorem board_bound {n B H r w u : ℕ}
    (hr : (n % 6 = 2 ∧ r = 1) ∨ (n % 6 = 4 ∧ r = 5))
    (hn : H * B + 3 ≤ n) (hw : H * B ≤ 6 * w) (hu : count n r 0 w ≤ u) :
    (board n B H).card ≤ u + 2 := by
  let P := (range w).filter (fun i =>
    (6 * (0 + i) + r).Prime ∧ (n - (6 * (0 + i) + r)).Prime)
  let f : ℕ × ℕ → ℕ := fun x => x.1 * B + x.2
  let g := fun x : ℕ × ℕ => if f x ≤ 3 then w + (f x - 2) else f x / 6
  have data (x : ℕ × ℕ) (hx : x ∈ board n B H) :
      f x < H * B ∧ f x ≥ 2 ∧ (3 < f x → f x % 6 = r ∧ f x / 6 ∈ P) := by
    obtain ⟨hs, (hp : Nat.Prime (f x)), (hq : Nat.Prime (n - f x))⟩ := mem_filter.mp hx
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hs
    have hi := mem_range.mp hx₁
    have hj := mem_range.mp hx₂
    have ht : f x < H * B := by
      unfold f
      have := Nat.mul_le_mul_right B (show x.1 + 1 ≤ H from hi)
      rw [Nat.succ_mul] at this
      omega
    refine ⟨ht, hp.two_le, ?_⟩
    intro h
    have hp' := prime_unit hp h
    have hq' := prime_unit hq (by omega)
    have he : f x % 6 = r := by omega
    refine ⟨he, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    rw [zero_add, show 6 * (f x / 6) + r = f x by omega]
    exact ⟨hp, hq⟩
  have hm : Set.MapsTo g (board n B H) (P ∪ {w, w + 1} : Finset ℕ) := by
    intro x hx
    have hd := data x hx
    refine mem_union.mpr ?_
    unfold g
    split
    · right
      simp only [mem_insert, mem_singleton]
      omega
    · exact Or.inl (hd.2.2 (by omega)).2
  have hi : Set.InjOn g (board n B H) := by
    intro x hx y hy heq
    have dx := data x hx
    have dy := data y hy
    have hxy : f x = f y := by
      dsimp [g] at heq
      split_ifs at heq <;> omega
    have ec (z : ℕ × ℕ) (h : z ∈ board n B H) : cell B (f z) = z := by
      have h2 := mem_range.mp (mem_product.mp (mem_filter.mp h).1).2
      have hB : 0 < B := by omega
      unfold cell f
      rw [Nat.mul_comm z.1 B]
      simp only [Nat.mul_add_div hB, Nat.div_eq_of_lt h2, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt h2, Prod.mk.eta]
    rw [← ec x hx, hxy, ec y hy]
  have hz := card_le_card_of_injOn g hm hi
  have hc := Finset.card_union_le P {w, w + 1}
  have hh : ({w, w + 1} : Finset ℕ).card ≤ 2 := by
    exact le_trans (card_insert_le _ _) (by simp)
  have hp : P.card ≤ u := hu
  omega

end GoldbachBoard
