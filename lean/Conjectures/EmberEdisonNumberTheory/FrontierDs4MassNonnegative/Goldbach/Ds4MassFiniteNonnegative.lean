import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.Ds4NumericDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4SignAuxMass

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Ds4MassFiniteNonnegative (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section
namespace Ds4Am

private theorem rnum_div_nonneg (τ : DSTable) (k : ℕ) (b : List ℕ) :
    (0 : ℝ) ≤ (ds4RNum τ k b : ℝ) / 100000000 := by
  have h : 0 ≤ ds4RNum τ k b := by
    unfold ds4RNum
    dsimp only
    split_ifs <;> simp
  exact div_nonneg (by exact_mod_cast h) (by norm_num)

private theorem ih5_nonneg (σ : ℕ) : 0 ≤ dsIH5 σ := by
  unfold dsIH5
  split_ifs <;> norm_num

private theorem dsSym_pos (b : List ℕ) : 0 < dsSym b := DS4Sign.ds4Sym_pos b

def yv (c : ℕ) : ℝ := 1 / ((c : ℝ) + 1)

theorem yv_nonneg (c : ℕ) : 0 ≤ yv c := by unfold yv; positivity

theorem yv_le {c : ℕ} (hc : 83 ≤ c) : yv c ≤ 1 / 84 := by
  unfold yv
  have : (83 : ℝ) ≤ c := by exact_mod_cast hc
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

def av {k : ℕ} (c : Fin k → ℕ) (i : Fin k) : ℝ :=
  yv (c i) * (1 - (∑ j, yv (c j) - yv (c i)) / 2)

theorem av_bounds {k : ℕ} (hk : k ≤ 84) {c : Fin k → ℕ} (hc : ∀ i, 83 ≤ c i) (i : Fin k) :
    0 ≤ av c i ∧ av c i ≤ yv (c i) := by
  have hy := yv_nonneg (c i)
  have h1 : yv (c i) ≤ ∑ j, yv (c j) :=
    Finset.single_le_sum (fun j _ => yv_nonneg (c j)) (Finset.mem_univ i)
  have h2 : ∑ j, yv (c j) ≤ 1 := by
    calc ∑ j, yv (c j) ≤ ∑ _j : Fin k, (1 / 84 : ℝ) := Finset.sum_le_sum fun j _ => yv_le (hc j)
      _ = k / 84 := by simp; ring
      _ ≤ 1 := by
          have : (k : ℝ) ≤ 84 := by exact_mod_cast hk
          linarith
  unfold av
  constructor
  · exact mul_nonneg hy (by linarith)
  · calc yv (c i) * (1 - (∑ j, yv (c j) - yv (c i)) / 2) ≤ yv (c i) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hy
      _ = _ := mul_one _

theorem av_sum_le {k : ℕ} (hk : k ≤ 84) {c : Fin k → ℕ} (hc : ∀ i, 83 ≤ c i) :
    0 ≤ ∑ i, av c i ∧ ∑ i, av c i ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (av_bounds hk hc i).1
  · calc ∑ i, av c i ≤ ∑ i, yv (c i) := Finset.sum_le_sum fun i _ => (av_bounds hk hc i).2
      _ ≤ ∑ _j : Fin k, (1 / 84 : ℝ) := Finset.sum_le_sum fun j _ => yv_le (hc j)
      _ = k / 84 := by simp; ring
      _ ≤ 1 := by
          have : (k : ℝ) ≤ 84 := by exact_mod_cast hk
          linarith

theorem boxes_sound : ∀ (k lo smin smax : ℕ) (b : List ℕ), b ∈ dsBoxesBetween k lo smin smax →
    b.length = k ∧ ∀ v ∈ b, lo ≤ v
  | 0, lo, smin, smax, b, hb => by
    unfold dsBoxesBetween at hb
    split_ifs at hb
    · rw [List.mem_singleton] at hb
      subst hb
      exact ⟨rfl, fun v hv => by simp at hv⟩
    · simp at hb
  | k + 1, lo, smin, smax, b, hb => by
    simp only [dsBoxesBetween, List.mem_flatMap, List.mem_map, List.mem_range'] at hb
    obtain ⟨h, ⟨i, -, rfl⟩, t, ht, rfl⟩ := hb
    obtain ⟨hl, hlo⟩ := boxes_sound k _ _ _ t ht
    refine ⟨by simp [hl], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · have := hlo v hv; omega

def vbk {k : ℕ} (b : List ℕ) (hb : b.length = k) : List.Vector ℕ k := ⟨b, hb⟩

def gLk (τ : DSTable) (k : ℕ) (b : List ℕ) : ℝ :=
  (ds4RNum τ k b : ℝ) / 100000000 * ds4IH k (641 - b.sum) * ds4ASym k b

theorem esym_zero (l : List ℕ) : ds4Esym l 0 = 1 := by cases l <;> rfl

theorem esym_perm {l l' : List ℕ} (h : l.Perm l') : ∀ j, ds4Esym l j = ds4Esym l' j := by
  induction h with
  | nil => exact fun _ => rfl
  | cons a _ ih =>
    intro j
    cases j with
    | zero => rw [esym_zero, esym_zero]
    | succ j => simp only [ds4Esym, ih]
  | swap a b l =>
    intro j
    cases j with
    | zero => rw [esym_zero, esym_zero]
    | succ j =>
      cases j with
      | zero => simp only [ds4Esym, esym_zero]; ring
      | succ j => simp only [ds4Esym]; ring
  | trans _ _ ih1 ih2 => exact fun j => (ih1 j).trans (ih2 j)

theorem asym_perm (k : ℕ) {b b' : List ℕ} (h : b.Perm b') : ds4ASym k b = ds4ASym k b' := by
  have hm : (b.map (· + 1)).Perm (b'.map (· + 1)) := h.map _
  unfold ds4ASym
  simp only [esym_perm hm, h.sum_eq, h.prod_eq, hm.prod_eq]

theorem ds4RNum_perm (τ : DSTable) (k : ℕ) {c c' : List ℕ} (h : c.Perm c') :
    ds4RNum τ k c = ds4RNum τ k c' := by
  have hs : c.insertionSort (· ≤ ·) = c'.insertionSort (· ≤ ·) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort (· ≤ ·) c).trans h).trans
        (List.perm_insertionSort (· ≤ ·) c').symm)
  unfold ds4RNum
  simp only [hs]

theorem gLk_perm (τ : DSTable) (k : ℕ) (b b' : List ℕ) (h : b.Perm b') :
    gLk τ k b = gLk τ k b' := by
  unfold gLk
  rw [ds4RNum_perm τ k h, h.sum_eq, asym_perm k h]

theorem ds4RNum_supp {τ : DSTable} {k : ℕ} {b : List ℕ} (h : ds4RNum τ k b ≠ 0) :
    b.length = k ∧ b.sum < 641 ∧ 641 < b.sum + k := by
  unfold ds4RNum at h
  dsimp only at h
  have hp : (b.insertionSort (· ≤ ·)).Perm b := List.perm_insertionSort _ _
  split_ifs at h with hc
  · rw [hp.length_eq, hp.sum_eq] at hc
    exact hc
  · exact absurd rfl h

theorem gLk_supp {τ : DSTable} {k : ℕ} {b : List ℕ} (h : gLk τ k b ≠ 0) :
    641 + 1 - k ≤ b.sum ∧ b.sum ≤ 640 := by
  have hR : ds4RNum τ k b ≠ 0 := by
    intro h0
    apply h
    unfold gLk; rw [h0]; simp
  obtain ⟨-, h1, h2⟩ := ds4RNum_supp hR
  omega

theorem ds4IH_nonneg (k σ : ℕ) : 0 ≤ ds4IH k σ := by
  unfold ds4IH
  split_ifs
  · norm_num
  · norm_num
  · exact ih5_nonneg σ

theorem exists_tuple {k : ℕ} {b : List ℕ} (hb : b.length = k) (hlo : ∀ v ∈ b, 83 ≤ v) :
    ∃ c : Fin k → ℕ, List.ofFn c = b ∧ ∀ i, 83 ≤ c i := by
  refine ⟨List.Vector.get (vbk b hb), ?_, fun i => hlo _ (List.Vector.get_mem i (vbk b hb))⟩
  have := List.Vector.toList_ofFn (List.Vector.get (vbk b hb))
  rw [List.Vector.ofFn_get] at this
  exact this.symm

theorem ofFn_five (c : Fin 5 → ℕ) : List.ofFn c = [c 0, c 1, c 2, c 3, c 4] := by
  simp [List.ofFn_succ]

theorem ofFn_two (c : Fin 2 → ℕ) : List.ofFn c = [c 0, c 1] := by
  simp [List.ofFn_succ]

theorem asym5_explicit {c0 c1 c2 c3 c4 : ℕ} (h0 : 83 ≤ c0) (h1 : 83 ≤ c1) (h2 : 83 ≤ c2)
    (h3 : 83 ≤ c3) (h4 : 83 ≤ c4) :
    ds4ASym 5 [c0, c1, c2, c3, c4] = 1 / ((c0 : ℝ) * c1 * c2 * c3 * c4) *
      (1 - ((ds4H - [c0, c1, c2, c3, c4].sum : ℕ) : ℝ) / 5 *
        (yv c0 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c0) / 2) +
        yv c1 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c1) / 2) +
        yv c2 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c2) / 2) +
        yv c3 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c3) / 2) +
        yv c4 * (1 - (yv c0 + yv c1 + yv c2 + yv c3 + yv c4 - yv c4) / 2))) := by
  have p0 : (0 : ℝ) < c0 := by exact_mod_cast (by omega : 0 < c0)
  have p1 : (0 : ℝ) < c1 := by exact_mod_cast (by omega : 0 < c1)
  have p2 : (0 : ℝ) < c2 := by exact_mod_cast (by omega : 0 < c2)
  have p3 : (0 : ℝ) < c3 := by exact_mod_cast (by omega : 0 < c3)
  have p4 : (0 : ℝ) < c4 := by exact_mod_cast (by omega : 0 < c4)
  unfold ds4ASym
  dsimp only
  generalize ((ds4H - [c0, c1, c2, c3, c4].sum : ℕ) : ℝ) = σ
  simp only [ds4Esym, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, yv]
  push_cast
  field_simp
  ring

theorem asym2_explicit {c0 c1 : ℕ} (h0 : 83 ≤ c0) (h1 : 83 ≤ c1) :
    ds4ASym 2 [c0, c1] = 1 / ((c0 : ℝ) * c1) *
      (1 - ((ds4H - [c0, c1].sum : ℕ) : ℝ) / 2 *
        (yv c0 * (1 - (yv c0 + yv c1 - yv c0) / 2) +
        yv c1 * (1 - (yv c0 + yv c1 - yv c1) / 2))) := by
  have p0 : (0 : ℝ) < c0 := by exact_mod_cast (by omega : 0 < c0)
  have p1 : (0 : ℝ) < c1 := by exact_mod_cast (by omega : 0 < c1)
  unfold ds4ASym
  dsimp only
  generalize ((ds4H - [c0, c1].sum : ℕ) : ℝ) = σ
  simp only [Nat.reduceSub, ds4Esym, esym_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, yv]
  push_cast
  field_simp
  ring

theorem asym5_fn {c : Fin 5 → ℕ} (hc : ∀ i, 83 ≤ c i) :
    ds4ASym 5 (List.ofFn c) = 1 / (∏ i, (c i : ℝ)) *
      (1 - ((641 - (List.ofFn c).sum : ℕ) : ℝ) / 5 * ∑ i, av c i) := by
  rw [ofFn_five, asym5_explicit (hc 0) (hc 1) (hc 2) (hc 3) (hc 4), Fin.prod_univ_five]
  simp only [av, Fin.sum_univ_five]
  rfl

theorem asym2_fn {c : Fin 2 → ℕ} (hc : ∀ i, 83 ≤ c i) :
    ds4ASym 2 (List.ofFn c) = 1 / (∏ i, (c i : ℝ)) *
      (1 - ((641 - (List.ofFn c).sum : ℕ) : ℝ) / 2 * ∑ i, av c i) := by
  rw [ofFn_two, asym2_explicit (hc 0) (hc 1), Fin.prod_univ_two]
  simp only [av, Fin.sum_univ_two]
  rfl

theorem gLk_nonneg_of {τ : DSTable} {k : ℕ} (hk : k ≤ 84) (hk0 : 0 < k)
    (hasym : ∀ c : Fin k → ℕ, (∀ i, 83 ≤ c i) → ds4ASym k (List.ofFn c) =
      1 / (∏ i, (c i : ℝ)) * (1 - ((641 - (List.ofFn c).sum : ℕ) : ℝ) / k * ∑ i, av c i))
    (b : List ℕ) (hb : b.length = k) (hlo : ∀ v ∈ b, 83 ≤ v) : 0 ≤ gLk τ k b := by
  obtain ⟨c, rfl, hc⟩ := exists_tuple hb hlo
  unfold gLk
  by_cases hR : ds4RNum τ k (List.ofFn c) = 0
  · rw [hR]; simp
  obtain ⟨-, h1, h2⟩ := ds4RNum_supp hR
  have hR0 : (0 : ℝ) ≤ (ds4RNum τ k (List.ofFn c) : ℝ) / 100000000 := rnum_div_nonneg τ k _
  refine mul_nonneg (mul_nonneg hR0 (ds4IH_nonneg _ _)) ?_
  rw [hasym c hc]
  have hs := av_sum_le hk hc
  have hσ : ((641 - (List.ofFn c).sum : ℕ) : ℝ) ≤ k := by
    have : 641 - (List.ofFn c).sum ≤ k := by omega
    exact_mod_cast this
  have hσ0 : (0 : ℝ) ≤ ((641 - (List.ofFn c).sum : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hq : ((641 - (List.ofFn c).sum : ℕ) : ℝ) / k ≤ 1 := by
    rw [div_le_one hkR]; exact hσ
  have hq0 : 0 ≤ ((641 - (List.ofFn c).sum : ℕ) : ℝ) / k := div_nonneg hσ0 hkR.le
  have hprod : (0 : ℝ) ≤ ∏ i, (c i : ℝ) := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  refine mul_nonneg (by positivity) ?_
  nlinarith [mul_le_mul hq hs.2 hs.1 zero_le_one]

theorem gL5_nonneg (τ : DSTable) (b : List ℕ) (hb : b.length = 5) (hlo : ∀ v ∈ b, 83 ≤ v) :
    0 ≤ gLk τ 5 b :=
  gLk_nonneg_of (by norm_num) (by norm_num) (fun c hc => by
    rw [asym5_fn hc]; norm_num) b hb hlo

theorem gL2_nonneg (τ : DSTable) (b : List ℕ) (hb : b.length = 2) (hlo : ∀ v ∈ b, 83 ≤ v) :
    0 ≤ gLk τ 2 b :=
  gLk_nonneg_of (by norm_num) (by norm_num) (fun c hc => by
    rw [asym2_fn hc]; norm_num) b hb hlo

theorem rmass_eq (τ : DSTable) (k : ℕ) :
    ((ds4OverBoxes k).map fun b => 641 / (k.factorial : ℝ) *
      ((k.factorial : ℝ) / (dsSym b : ℝ) * gLk τ k b)).sum = ds4RMassK τ k := by
  unfold ds4RMassK gLk
  congr 1
  refine List.map_congr_left fun b _ => ?_
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hs := (dsSym_pos b).ne'
  have hQ : ((ds4Q : ℕ) : ℝ) = 100000000 := by norm_num [ds4Q]
  have hH : ((ds4H : ℕ) : ℝ) = 641 := by norm_num [ds4H]
  rw [hQ, hH]
  show _ = _ / _ * (641 * ds4IH k (641 - b.sum)) * _ / _
  field_simp

theorem rmass2_nonneg (τ : DSTable) : 0 ≤ ds4RMassK τ 2 := by
  rw [← rmass_eq]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hl, hlo⟩ := boxes_sound 2 _ _ _ b hb
  have := gL2_nonneg τ b hl hlo
  have := dsSym_pos b
  positivity

theorem rmass5_nonneg (τ : DSTable) : 0 ≤ ds4RMassK τ 5 := by
  rw [← rmass_eq]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hl, hlo⟩ := boxes_sound 5 _ _ _ b hb
  have := gL5_nonneg τ b hl hlo
  have := dsSym_pos b
  positivity

end Ds4Am
end
end Goldbach
