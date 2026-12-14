import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.Moments

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.Expand (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser

open Finset ChenRay.Support

structure PItem where
  p : ℕ
  x : Item

def Ex (F : List ℕ → ℝ) : Bool → ℤ → List PItem → List ℕ → ℝ
  | _, _, [], acc => F acc
  | true, k, y :: L, acc => Ex F true k L acc -
      psum (fun c => if 3 * (c.1 : ℤ) < k then c.2 * Ex F false (k - c.1) L (y.p :: acc) else 0)
        y.x.parts
  | false, k, y :: L, acc => Ex F false k L acc -
      psum (fun c => c.2 * Ex F true (k - c.1) L (y.p :: acc)) y.x.parts

def Ea (F : List ℕ → ℝ) : Bool → ℤ → List PItem → List ℕ → ℝ
  | _, _, [], acc => F acc
  | true, k, y :: L, acc => Ea F true k L acc +
      psum (fun c => if 3 * (c.1 : ℤ) < k then c.2 * Ea F false (k - c.1) L (y.p :: acc) else 0)
        y.x.parts
  | false, k, y :: L, acc => Ea F false k L acc +
      psum (fun c => c.2 * Ea F true (k - c.1) L (y.p :: acc)) y.x.parts

def PNN (L : List PItem) : Prop := ∀ y ∈ L, ∀ c ∈ y.x.parts, 0 ≤ c.2

lemma PNN.tail {y : PItem} {L : List PItem} (h : PNN (y :: L)) : PNN L :=
  fun z hz => h z (by simp [hz])

lemma PNN.head {y : PItem} {L : List PItem} (h : PNN (y :: L)) : ∀ c ∈ y.x.parts, 0 ≤ c.2 :=
  h y (by simp)

theorem Ex_add (F G : List ℕ → ℝ) : ∀ ε k (L : List PItem) acc,
    Ex (fun a => F a + G a) ε k L acc = Ex F ε k L acc + Ex G ε k L acc
  | ε, k, [], acc => by cases ε <;> rfl
  | true, k, y :: L, acc => by
    simp only [Ex, Ex_add F G _ _ L]
    have : ∀ c : ℕ × ℝ, (if 3 * (c.1 : ℤ) < k then c.2 * (Ex F false (k - c.1) L (y.p :: acc) +
        Ex G false (k - c.1) L (y.p :: acc)) else 0) =
        (if 3 * (c.1 : ℤ) < k then c.2 * Ex F false (k - c.1) L (y.p :: acc) else 0) +
        (if 3 * (c.1 : ℤ) < k then c.2 * Ex G false (k - c.1) L (y.p :: acc) else 0) := by
      intro c; split_ifs <;> ring
    simp only [this, psum_add]; ring
  | false, k, y :: L, acc => by
    simp only [Ex, Ex_add F G _ _ L]
    have : ∀ c : ℕ × ℝ, c.2 * (Ex F true (k - c.1) L (y.p :: acc) +
        Ex G true (k - c.1) L (y.p :: acc)) =
        c.2 * Ex F true (k - c.1) L (y.p :: acc) + c.2 * Ex G true (k - c.1) L (y.p :: acc) := by
      intro c; ring
    simp only [this, psum_add]; ring

theorem Ex_smul (a : ℝ) (F : List ℕ → ℝ) : ∀ ε k (L : List PItem) acc,
    Ex (fun l => a * F l) ε k L acc = a * Ex F ε k L acc
  | ε, k, [], acc => by cases ε <;> rfl
  | true, k, y :: L, acc => by
    simp only [Ex, Ex_smul a F _ _ L]
    have : ∀ c : ℕ × ℝ, (if 3 * (c.1 : ℤ) < k then c.2 * (a * Ex F false (k - c.1) L (y.p :: acc))
        else 0) = a * (if 3 * (c.1 : ℤ) < k then c.2 * Ex F false (k - c.1) L (y.p :: acc)
        else 0) := by
      intro c; split_ifs <;> ring
    simp only [this, psum_mul_left]; ring
  | false, k, y :: L, acc => by
    simp only [Ex, Ex_smul a F _ _ L]
    have : ∀ c : ℕ × ℝ, c.2 * (a * Ex F true (k - c.1) L (y.p :: acc)) =
        a * (c.2 * Ex F true (k - c.1) L (y.p :: acc)) := by
      intro c; ring
    simp only [this, psum_mul_left]; ring

theorem Ex_zero : ∀ ε k (L : List PItem) acc, Ex (fun _ => 0) ε k L acc = 0 := by
  intro ε k L acc
  have := Ex_smul 0 (fun _ => 0) ε k L acc
  simpa using this

theorem Ex_sum {ι : Type*} (s : Finset ι) (F : ι → List ℕ → ℝ) (ε : Bool) (k : ℤ)
    (L : List PItem) (acc : List ℕ) :
    Ex (fun a => ∑ i ∈ s, F i a) ε k L acc = ∑ i ∈ s, Ex (F i) ε k L acc := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ex_zero ε k L acc
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [Ex_add (F i) (fun a => ∑ i ∈ s, F i a), ih]

lemma abs_psum_le (f : ℕ × ℝ → ℝ) : ∀ l : List (ℕ × ℝ), |psum f l| ≤ psum (fun c => |f c|) l
  | [] => by simp
  | c :: cs => by
    simp only [psum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_psum_le f cs))

theorem Ea_mono {F G : List ℕ → ℝ} (hFG : ∀ a, F a ≤ G a) :
    ∀ {L : List PItem}, PNN L → ∀ ε k acc, Ea F ε k L acc ≤ Ea G ε k L acc
  | [], _, ε, k, acc => by cases ε <;> exact hFG acc
  | y :: L, h, true, k, acc => by
    simp only [Ea]
    refine add_le_add (Ea_mono hFG h.tail _ _ _) (psum_le fun c hc => ?_)
    split_ifs
    · exact mul_le_mul_of_nonneg_left (Ea_mono hFG h.tail _ _ _) (h.head c hc)
    · exact le_rfl
  | y :: L, h, false, k, acc => by
    simp only [Ea]
    exact add_le_add (Ea_mono hFG h.tail _ _ _)
      (psum_le fun c hc => mul_le_mul_of_nonneg_left (Ea_mono hFG h.tail _ _ _) (h.head c hc))

theorem abs_Ex_le (F : List ℕ → ℝ) :
    ∀ {L : List PItem}, PNN L → ∀ ε k acc, |Ex F ε k L acc| ≤ Ea (fun a => |F a|) ε k L acc
  | [], _, ε, k, acc => by cases ε <;> exact le_rfl
  | y :: L, h, true, k, acc => by
    simp only [Ex, Ea]
    refine (abs_sub _ _).trans (add_le_add (abs_Ex_le F h.tail _ _ _) ?_)
    refine (abs_psum_le _ _).trans (psum_le fun c hc => ?_)
    split_ifs
    · rw [abs_mul, abs_of_nonneg (h.head c hc)]
      exact mul_le_mul_of_nonneg_left (abs_Ex_le F h.tail _ _ _) (h.head c hc)
    · simp
  | y :: L, h, false, k, acc => by
    simp only [Ex, Ea]
    refine (abs_sub _ _).trans (add_le_add (abs_Ex_le F h.tail _ _ _) ?_)
    refine (abs_psum_le _ _).trans (psum_le fun c hc => ?_)
    rw [abs_mul, abs_of_nonneg (h.head c hc)]
    exact mul_le_mul_of_nonneg_left (abs_Ex_le F h.tail _ _ _) (h.head c hc)

def scale (g : ℕ → ℝ) (y : PItem) : Item := ⟨y.x.parts.map fun c => (c.1, g y.p * c.2)⟩

lemma psum_scale (g : ℕ → ℝ) (y : PItem) (f : ℕ × ℝ → ℝ) :
    psum f (scale g y).parts = psum (fun c => f (c.1, g y.p * c.2)) y.x.parts := by
  unfold scale
  induction y.x.parts with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, psum_cons, ih]

def prodg (g : ℕ → ℝ) (acc : List ℕ) : ℝ := (acc.map g).prod

theorem Ex_mul (g : ℕ → ℝ) : ∀ ε k (L : List PItem) acc,
    Ex (prodg g) ε k L acc = prodg g acc * W ε k (L.map (scale g))
  | ε, k, [], acc => by cases ε <;> simp [Ex, W_nil]
  | true, k, y :: L, acc => by
    simp only [Ex, List.map_cons, W_true_cons, Ex_mul g _ _ L, psum_scale]
    have : ∀ c : ℕ × ℝ, (if 3 * (c.1 : ℤ) < k then c.2 * (prodg g (y.p :: acc) *
        W false (k - c.1) (L.map (scale g))) else 0) = prodg g acc *
        (if 3 * ((c.1, g y.p * c.2) : ℕ × ℝ).1 < k then ((c.1, g y.p * c.2) : ℕ × ℝ).2 *
          W false (k - ((c.1, g y.p * c.2) : ℕ × ℝ).1) (L.map (scale g)) else 0) := by
      intro c; simp only [prodg, List.map_cons, List.prod_cons]; split_ifs <;> ring
    simp only [this, psum_mul_left]; ring
  | false, k, y :: L, acc => by
    simp only [Ex, List.map_cons, W_false_cons, Ex_mul g _ _ L, psum_scale]
    have : ∀ c : ℕ × ℝ, c.2 * (prodg g (y.p :: acc) * W true (k - c.1) (L.map (scale g))) =
        prodg g acc * (((c.1, g y.p * c.2) : ℕ × ℝ).2 *
          W true (k - ((c.1, g y.p * c.2) : ℕ × ℝ).1) (L.map (scale g))) := by
      intro c; simp only [prodg, List.map_cons, List.prod_cons]; ring
    simp only [this, psum_mul_left]; ring

theorem Ea_mul (g : ℕ → ℝ) : ∀ ε k (L : List PItem) acc,
    Ea (prodg g) ε k L acc = prodg g acc * M ε k (L.map (scale g))
  | ε, k, [], acc => by cases ε <;> simp [Ea]
  | true, k, y :: L, acc => by
    simp only [Ea, List.map_cons, M, Ea_mul g _ _ L, psum_scale]
    have : ∀ c : ℕ × ℝ, (if 3 * (c.1 : ℤ) < k then c.2 * (prodg g (y.p :: acc) *
        M false (k - c.1) (L.map (scale g))) else 0) = prodg g acc *
        (if 3 * ((c.1, g y.p * c.2) : ℕ × ℝ).1 < k then ((c.1, g y.p * c.2) : ℕ × ℝ).2 *
          M false (k - ((c.1, g y.p * c.2) : ℕ × ℝ).1) (L.map (scale g)) else 0) := by
      intro c; simp only [prodg, List.map_cons, List.prod_cons]; split_ifs <;> ring
    simp only [this, psum_mul_left]; ring
  | false, k, y :: L, acc => by
    simp only [Ea, List.map_cons, M, Ea_mul g _ _ L, psum_scale]
    have : ∀ c : ℕ × ℝ, c.2 * (prodg g (y.p :: acc) * M true (k - c.1) (L.map (scale g))) =
        prodg g acc * (((c.1, g y.p * c.2) : ℕ × ℝ).2 *
          M true (k - ((c.1, g y.p * c.2) : ℕ × ℝ).1) (L.map (scale g))) := by
      intro c; simp only [prodg, List.map_cons, List.prod_cons]; ring
    simp only [this, psum_mul_left]; ring

def Prob (L : List PItem) : Prop := PNN L ∧ ∀ y ∈ L, psum Prod.snd y.x.parts = 1

lemma scale_valid {L : List PItem} (hP : Prob L) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) :
    ∀ x ∈ L.map (scale g), x.Valid := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  refine ⟨fun c hc => ?_, ?_⟩
  · unfold scale at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact mul_nonneg (hg y.p).1 (hP.1 y hy c' hc')
  · unfold Item.g
    rw [psum_scale]
    have : psum (fun c => g y.p * c.2) y.x.parts = g y.p * psum Prod.snd y.x.parts :=
      psum_mul_left _ _ _
    simp only at this ⊢
    rw [this, hP.2 y hy, mul_one]; exact (hg y.p).2

lemma V_scale_ind {L : List PItem} (hP : Prob L) (n : ℕ) :
    V (L.map (scale fun p => if p ∣ n then 1 else 0)) = if ∀ y ∈ L, ¬ y.p ∣ n then 1 else 0 := by
  induction L with
  | nil => simp [V]
  | cons y L ih =>
    have hPL : Prob L := ⟨hP.1.tail, fun z hz => hP.2 z (by simp [hz])⟩
    simp only [List.map_cons, V, ih hPL]
    have hg : (scale (fun p => if p ∣ n then 1 else 0) y).g = if y.p ∣ n then 1 else 0 := by
      unfold Item.g; rw [psum_scale]
      have := psum_mul_left (if y.p ∣ n then (1 : ℝ) else 0) Prod.snd y.x.parts
      simp only at this ⊢
      rw [this, hP.2 y (by simp), mul_one]
    rw [hg]
    by_cases hy : y.p ∣ n
    · simp [hy]
    · simp only [hy, ↓reduceIte, sub_zero, one_mul, List.mem_cons, forall_eq_or_imp,
        not_false_eq_true, true_and]

theorem sieve_property {L : List PItem} (hP : Prob L) (n : ℕ) (k : ℤ) :
    (if ∀ y ∈ L, ¬ y.p ∣ n then (1 : ℝ) else 0) ≤
        Ex (prodg fun p => if p ∣ n then 1 else 0) true k L [] ∧
      Ex (prodg fun p => if p ∣ n then 1 else 0) false k L [] ≤
        (if ∀ y ∈ L, ¬ y.p ∣ n then (1 : ℝ) else 0) := by
  rw [Ex_mul, Ex_mul]
  simp only [prodg, List.map_nil, List.prod_nil, one_mul]
  rw [← V_scale_ind hP n]
  exact V_le_W (scale_valid hP _ fun p => by split_ifs <;> norm_num) k

end ChenRay.Rosser
