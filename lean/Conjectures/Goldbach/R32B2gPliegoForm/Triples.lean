import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.JansonCor
import Conjectures.Goldbach.R32B2gPliegoForm.Analytic

/-!
The triple family `{x1, x2, x3}` with `x1 ∈ [u, v]` small, `n/4 ≤ x2 < x3`, `x1 + x2 + x3 = n`,
the weights `p x = c x^(-α)`, and the lower tail of the triple count (G1).
-/

namespace PliegoTriples

open Finset Real PliegoProb PliegoAnalytic

/-- The weights `c x^(-α)` (and `0` at `0`). -/
noncomputable def pw (c α : ℝ) (x : ℕ) : ℝ := if x = 0 then 0 else c * (x : ℝ) ^ (-α)

lemma pw_bounds {c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α) (x : ℕ) :
    0 ≤ pw c α x ∧ pw c α x ≤ 1 := by
  unfold pw
  split_ifs with h
  · exact ⟨le_refl 0, zero_le_one⟩
  · have hx : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h1 : (x : ℝ) ^ (-α) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    have h0 : 0 ≤ (x : ℝ) ^ (-α) := rpow_nonneg (by linarith) _
    exact ⟨mul_nonneg hc0 h0, by nlinarith⟩

lemma pw_le {c α : ℝ} (hc0 : 0 ≤ c) (hα : 0 ≤ α) {x y : ℕ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    pw c α x ≤ c * (y : ℝ) ^ (-α) := by
  unfold pw
  rw [if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ hc0
  exact rpow_neg_le_of_le α hα (by exact_mod_cast hy) (by exact_mod_cast hxy)

lemma pw_ge {c α : ℝ} (hα : 0 ≤ α) {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    c * (y : ℝ) ^ (-α) ≤ pw c α x ∨ c < 0 := by
  rcases lt_or_ge c 0 with h | h
  · exact Or.inr h
  · left
    unfold pw
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ h
    exact rpow_neg_le_of_le α hα (by exact_mod_cast hx) (by exact_mod_cast hxy)

/-- Parameters `(x1, x2)`. -/
def par (u v n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc u v ×ˢ Icc (n / 4) n).filter (fun q => q.2 < n - q.1 - q.2)

/-- The triple of a parameter. -/
def tset (n : ℕ) (q : ℕ × ℕ) : Finset ℕ := {q.1, q.2, n - q.1 - q.2}

/-- The triple family. -/
def tri (u v n : ℕ) : Finset (Finset ℕ) := (par u v n).image (tset n)

section

variable {u v n : ℕ}

lemma mem_par {q : ℕ × ℕ} : q ∈ par u v n ↔
    (u ≤ q.1 ∧ q.1 ≤ v) ∧ (n / 4 ≤ q.2 ∧ q.2 ≤ n) ∧ q.2 < n - q.1 - q.2 := by
  unfold par
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, and_assoc]

lemma tset_card (hv : v < n / 4) {q : ℕ × ℕ} (hq : q ∈ par u v n) : (tset n q).card = 3 := by
  rw [mem_par] at hq
  unfold tset
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · rw [Finset.mem_singleton]; omega
  · rw [Finset.mem_insert, Finset.mem_singleton]; omega

lemma tset_sub (hu : 1 ≤ u) (hv : v < n / 4) {q : ℕ × ℕ} (hq : q ∈ par u v n) : tset n q ⊆ Icc 1 n := by
  rw [mem_par] at hq
  intro x hx
  unfold tset at hx
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_Icc]
  omega

lemma tri_card (hv : v < n / 4) : ∀ T ∈ tri u v n, T.card = 3 := by
  intro T hT
  unfold tri at hT
  rw [Finset.mem_image] at hT
  obtain ⟨q, hq, rfl⟩ := hT
  exact tset_card hv hq

lemma tri_sub (hu : 1 ≤ u) (hv : v < n / 4) : ∀ T ∈ tri u v n, T ⊆ Icc 1 n := by
  intro T hT
  unfold tri at hT
  rw [Finset.mem_image] at hT
  obtain ⟨q, hq, rfl⟩ := hT
  exact tset_sub hu hv hq

lemma tri_anti (hv : v < n / 4) : ∀ T ∈ tri u v n, ∀ T' ∈ tri u v n, T' ⊆ T → T' = T := by
  intro T hT T' hT' h
  exact Finset.eq_of_subset_of_card_le h (by rw [tri_card hv T hT, tri_card hv T' hT'])

lemma tset_inj (hv : v < n / 4) : Set.InjOn (tset n) (par u v n : Set (ℕ × ℕ)) := by
  intro q hq q' hq' he
  rw [Finset.mem_coe, mem_par] at hq hq'
  have h1 : q.1 ∈ tset n q' := by rw [← he]; unfold tset; simp
  have h2 : q.2 ∈ tset n q' := by rw [← he]; unfold tset; simp
  have h1' : q'.1 ∈ tset n q := by rw [he]; unfold tset; simp
  have h2' : q'.2 ∈ tset n q := by rw [he]; unfold tset; simp
  unfold tset at h1 h2 h1' h2'
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h1' h2'
  apply Prod.ext <;> omega

/-- Two triples sharing two elements coincide. -/
lemma tset_eq_of_two (hv : v < n / 4) {q q' : ℕ × ℕ} (hq : q ∈ par u v n)
    (hq' : q' ∈ par u v n) {a b : ℕ} (hab : a ≠ b) (ha : a ∈ tset n q) (hb : b ∈ tset n q)
    (ha' : a ∈ tset n q') (hb' : b ∈ tset n q') : tset n q = tset n q' := by
  rw [mem_par] at hq hq'
  unfold tset at ha hb ha' hb' ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ha' hb'
  have e1 : q.1 = q'.1 ∧ q.2 = q'.2 := by omega
  rw [e1.1, e1.2]

/-! ### Conditional expectations -/

variable {c α : ℝ}

lemma prod_pair (p : ℕ → ℝ) {a b : ℕ} (h : a ≠ b) : ∏ x ∈ ({a, b} : Finset ℕ), p x = p a * p b := by
  rw [Finset.prod_insert (by rw [Finset.mem_singleton]; exact h), Finset.prod_singleton]

lemma sum_union_le' (A B : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ A ∪ B, f q ≤ ∑ q ∈ A, f q + ∑ q ∈ B, f q := by
  classical
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ q ∈ A ∩ B, f q := Finset.sum_nonneg (fun q _ => hf q)
  linarith

/-- Sum over a fibre where the first coordinate is free and determines the parameter. -/
lemma sum_fst_le (A : Finset (ℕ × ℕ)) (hA : ∀ q ∈ A, u ≤ q.1 ∧ q.1 ≤ v)
    (hinj : Set.InjOn Prod.fst (A : Set (ℕ × ℕ))) (f : ℕ × ℕ → ℝ) (g : ℕ → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hfg : ∀ q ∈ A, f q ≤ g q.1) :
    ∑ q ∈ A, f q ≤ ∑ x ∈ Icc u v, g x := by
  calc ∑ q ∈ A, f q ≤ ∑ q ∈ A, g q.1 := Finset.sum_le_sum hfg
    _ = ∑ x ∈ A.image Prod.fst, g x := (Finset.sum_image hinj).symm
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨q, hq, rfl⟩ := hx
          rw [Finset.mem_Icc]; exact hA q hq
        · intro x _ _; exact hg x

/-- One-point conditional expectation. -/
theorem pexp_single_le (hc0 : 0 ≤ c) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hu : 1 ≤ u)
    (hv : v < n / 4) (z : ℕ) :
    pexp (pw c α) (tri u v n) {z} ≤ c ^ 2 * (8 + 2 / (1 - α)) := by
  classical
  have hα : 0 ≤ α := by linarith
  set N4 := n / 4 with hN4
  have hN1 : 1 ≤ N4 := by omega
  have hN4r : (1 : ℝ) ≤ (N4 : ℝ) := by exact_mod_cast hN1
  have hb : (N4 : ℝ) ^ (-α) ≥ 0 := rpow_nonneg (by linarith) _
  have hpn : ∀ A : Finset ℕ, 0 ≤ ∏ x ∈ A, pw c α x := fun A =>
    Finset.prod_nonneg (fun x _ => by
      unfold pw; split_ifs
      · exact le_refl 0
      · exact mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _))
  have hpw0 : ∀ x, 0 ≤ pw c α x := fun x => by
    unfold pw; split_ifs
    · exact le_refl 0
    · exact mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  -- large elements have small weight
  have hbig : ∀ x, N4 ≤ x → pw c α x ≤ c * (N4 : ℝ) ^ (-α) := fun x hx => pw_le hc0 hα hN1 hx
  -- `N4^(1-2α) ≤ 1` and `N4^(-α) * v^(1-α) ≤ 1`
  have hkey1 : (N4 : ℝ) * ((N4 : ℝ) ^ (-α) * (N4 : ℝ) ^ (-α)) ≤ 1 := by
    have e : (N4 : ℝ) ^ (1 + (-α + -α)) = (N4 : ℝ) * ((N4 : ℝ) ^ (-α) * (N4 : ℝ) ^ (-α)) := by
      rw [rpow_add (by linarith), rpow_add (by linarith), rpow_one]
    rw [← e]
    exact rpow_le_one_of_one_le_of_nonpos hN4r (by linarith)
  have hkey2 : (N4 : ℝ) ^ (-α) * ((v : ℝ) ^ (1 - α) / (1 - α)) ≤ 1 / (1 - α) := by
    have hv' : (v : ℝ) ≤ N4 := by exact_mod_cast hv.le
    have h1 : (v : ℝ) ^ (1 - α) ≤ (N4 : ℝ) ^ (1 - α) :=
      rpow_le_rpow (Nat.cast_nonneg _) hv' (by linarith)
    have h2 : (N4 : ℝ) ^ (-α) * (N4 : ℝ) ^ (1 - α) ≤ 1 := by
      rw [← rpow_add (by linarith)]
      exact rpow_le_one_of_one_le_of_nonpos hN4r (by linarith)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
    calc _ ≤ (N4 : ℝ) ^ (-α) * (N4 : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left h1 hb
      _ ≤ 1 := h2
  -- reduce to parameters
  have hred : pexp (pw c α) (tri u v n) {z} ≤
      ∑ q ∈ (par u v n).filter (fun q => {z} ⊂ tset n q), ∏ x ∈ tset n q \ {z}, pw c α x := by
    unfold pexp tri
    rw [Finset.filter_image]
    exact Finset.sum_image_le_of_nonneg (fun q _ => hpn _)
  refine hred.trans ?_
  -- split according to the role of `z`
  set P := (par u v n).filter (fun q => {z} ⊂ tset n q)
  have hP : P ⊆ (par u v n).filter (fun q => q.1 = z) ∪ (par u v n).filter (fun q => q.2 = z) ∪
      (par u v n).filter (fun q => n - q.1 - q.2 = z) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hz : z ∈ tset n q := Finset.singleton_subset_iff.mp hq.2.1
    unfold tset at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hz with h | h | h
    · exact Or.inl (Or.inl ⟨hq.1, h.symm⟩)
    · exact Or.inl (Or.inr ⟨hq.1, h.symm⟩)
    · exact Or.inr ⟨hq.1, h.symm⟩
  calc ∑ q ∈ P, ∏ x ∈ tset n q \ {z}, pw c α x
      ≤ ∑ q ∈ (par u v n).filter (fun q => q.1 = z) ∪ (par u v n).filter (fun q => q.2 = z) ∪
          (par u v n).filter (fun q => n - q.1 - q.2 = z), ∏ x ∈ tset n q \ {z}, pw c α x :=
        Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => hpn _)
    _ ≤ ∑ q ∈ (par u v n).filter (fun q => q.1 = z), ∏ x ∈ tset n q \ {z}, pw c α x +
        ∑ q ∈ (par u v n).filter (fun q => q.2 = z), ∏ x ∈ tset n q \ {z}, pw c α x +
        ∑ q ∈ (par u v n).filter (fun q => n - q.1 - q.2 = z), ∏ x ∈ tset n q \ {z}, pw c α x := by
        refine (sum_union_le' _ _ _ (fun _ => hpn _)).trans ?_
        exact add_le_add (sum_union_le' _ _ _ (fun _ => hpn _)) (le_refl _)
    _ ≤ 8 * c ^ 2 + c ^ 2 / (1 - α) + c ^ 2 / (1 - α) := by
        have hcb : 0 ≤ c * (N4 : ℝ) ^ (-α) := mul_nonneg hc0 hb
        have hsmall : ∀ x, u ≤ x → pw c α x ≤ c * (x : ℝ) ^ (-α) := fun x hx =>
          pw_le hc0 hα (by omega) (le_refl x) |>.trans_eq' rfl |> fun h => by
            unfold pw; rw [if_neg (by omega)]
        have hg : ∀ x : ℕ, 0 ≤ c * (x : ℝ) ^ (-α) * (c * (N4 : ℝ) ^ (-α)) := fun x =>
          mul_nonneg (mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)) hcb
        have hsum : ∑ x ∈ Icc u v, c * (x : ℝ) ^ (-α) * (c * (N4 : ℝ) ^ (-α)) ≤ c ^ 2 / (1 - α) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          have h1 := sum_Icc_rpow_neg_le α hα (by linarith) u v hu
          calc c * (∑ x ∈ Icc u v, (x : ℝ) ^ (-α)) * (c * (N4 : ℝ) ^ (-α))
              = c ^ 2 * ((N4 : ℝ) ^ (-α) * ∑ x ∈ Icc u v, (x : ℝ) ^ (-α)) := by ring
            _ ≤ c ^ 2 * ((N4 : ℝ) ^ (-α) * ((v : ℝ) ^ (1 - α) / (1 - α))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_left h1 hb
            _ ≤ c ^ 2 * (1 / (1 - α)) := mul_le_mul_of_nonneg_left hkey2 (by positivity)
            _ = c ^ 2 / (1 - α) := by ring
        refine add_le_add (add_le_add ?_ ?_) ?_
        · -- `z` is the small element
          have hterm : ∀ q ∈ (par u v n).filter (fun q => q.1 = z),
              ∏ x ∈ tset n q \ {z}, pw c α x ≤ (c * (N4 : ℝ) ^ (-α)) ^ 2 := by
            intro q hq
            rw [Finset.mem_filter] at hq
            have hq' := mem_par.mp hq.1
            have he : tset n q \ {z} = {q.2, n - q.1 - q.2} := by
              unfold tset; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              omega
            rw [he, prod_pair _ (by omega), sq]
            exact mul_le_mul (hbig _ hq'.2.1.1) (hbig _ (by omega)) (hpw0 _) hcb
          have hcard : ((par u v n).filter (fun q => q.1 = z)).card ≤ (Icc N4 n).card := by
            apply Finset.card_le_card_of_injOn Prod.snd
            · intro q hq
              rw [Finset.mem_coe, Finset.mem_filter, mem_par] at hq
              rw [Finset.mem_coe, Finset.mem_Icc]; exact hq.1.2.1
            · intro q hq q' hq' h
              rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
              exact Prod.ext (hq.2.trans hq'.2.symm) h
          have hcard2 : ((Icc N4 n).card : ℝ) ≤ 8 * N4 := by
            rw [Nat.card_Icc]
            have : n + 1 - N4 ≤ 8 * N4 := by omega
            exact_mod_cast this
          calc _ ≤ ∑ q ∈ (par u v n).filter (fun q => q.1 = z), (c * (N4 : ℝ) ^ (-α)) ^ 2 :=
                Finset.sum_le_sum hterm
            _ = ((par u v n).filter (fun q => q.1 = z)).card * (c * (N4 : ℝ) ^ (-α)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (8 * N4) * (c * (N4 : ℝ) ^ (-α)) ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact (by exact_mod_cast hcard : _ ≤ ((Icc N4 n).card : ℝ)).trans hcard2
            _ = 8 * c ^ 2 * ((N4 : ℝ) * ((N4 : ℝ) ^ (-α) * (N4 : ℝ) ^ (-α))) := by ring
            _ ≤ 8 * c ^ 2 * 1 := mul_le_mul_of_nonneg_left hkey1 (by positivity)
            _ = 8 * c ^ 2 := by ring
        · -- `z` is the middle element
          refine le_trans ?_ hsum
          refine sum_fst_le _ ?_ ?_ _ _ hg ?_
          · intro q hq
            exact (mem_par.mp (Finset.mem_filter.mp hq).1).1
          · intro q hq q' hq' h
            rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
            exact Prod.ext h (hq.2.trans hq'.2.symm)
          · intro q hq
            rw [Finset.mem_filter] at hq
            have hq' := mem_par.mp hq.1
            have he : tset n q \ {z} = {q.1, n - q.1 - q.2} := by
              unfold tset; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              omega
            rw [he, prod_pair _ (by omega)]
            exact mul_le_mul (hsmall _ hq'.1.1) (hbig _ (by omega)) (hpw0 _)
              (mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _))
        · -- `z` is the largest element
          refine le_trans ?_ hsum
          refine sum_fst_le _ ?_ ?_ _ _ hg ?_
          · intro q hq
            exact (mem_par.mp (Finset.mem_filter.mp hq).1).1
          · intro q hq q' hq' h
            rw [Finset.mem_coe, Finset.mem_filter, mem_par] at hq hq'
            apply Prod.ext h
            omega
          · intro q hq
            rw [Finset.mem_filter] at hq
            have hq' := mem_par.mp hq.1
            have he : tset n q \ {z} = {q.1, q.2} := by
              unfold tset; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              omega
            rw [he, prod_pair _ (by omega)]
            exact mul_le_mul (hsmall _ hq'.1.1) (hbig _ hq'.2.1.1) (hpw0 _)
              (mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _))
    _ = c ^ 2 * (8 + 2 / (1 - α)) := by ring

/-- Conditional expectations of sets with at least two points are at most `1`. -/
theorem pexp_two_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α) (hv : v < n / 4) (W : Finset ℕ)
    (hW : 1 < W.card) : pexp (pw c α) (tri u v n) W ≤ 1 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hW
  have hcard : ((tri u v n).filter (fun T => W ⊂ T)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro T hT T' hT'
    rw [Finset.mem_filter] at hT hT'
    unfold tri at hT hT'
    rw [Finset.mem_image] at hT hT'
    obtain ⟨⟨q, hq, rfl⟩, hWT⟩ := hT
    obtain ⟨⟨q', hq', rfl⟩, hWT'⟩ := hT'
    exact tset_eq_of_two hv hq hq' hab (hWT.1 ha) (hWT.1 hb) (hWT'.1 ha) (hWT'.1 hb)
  unfold pexp
  calc _ ≤ ∑ T ∈ (tri u v n).filter (fun T => W ⊂ T), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro T _
        exact Finset.prod_le_one₀ (fun x _ => (pw_bounds hc0 hc1 hα x).1)
          (fun x _ => (pw_bounds hc0 hc1 hα x).2)
    _ = ((tri u v n).filter (fun T => W ⊂ T)).card := by rw [Finset.sum_const, nsmul_one]
    _ ≤ 1 := by exact_mod_cast hcard

/-- All nonempty conditional expectations are at most `1` once `c^2 (8 + 2/(1-α)) ≤ 1`. -/
theorem pexp_le_one (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hu : 1 ≤ u)
    (hv : v < n / 4) (hc : c ^ 2 * (8 + 2 / (1 - α)) ≤ 1) (W : Finset ℕ) (hW : W.Nonempty) :
    pexp (pw c α) (tri u v n) W ≤ 1 := by
  rcases Nat.lt_or_ge 1 W.card with h | h
  · exact pexp_two_le hc0 hc1 (by linarith) hv W h
  · have h1 : W.card = 1 := le_antisymm h (Finset.card_pos.mpr hW)
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
    exact (pexp_single_le hc0 hα0 hα1 hu hv z).trans hc

/-- Lower bound for the expected number of triples. -/
theorem mu_tri_ge (hc0 : 0 ≤ c) (hα : 0 ≤ α) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v < n / 4) :
    ((v + 1 - u : ℕ) : ℝ) * ((n / 4 / 2 + 1 : ℕ) : ℝ) *
        (c * (v : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α)) ^ 2) ≤ mu (pw c α) (tri u v n) := by
  classical
  set N4 := n / 4 with hN4
  have hpw0 : ∀ x, 0 ≤ pw c α x := fun x => by
    unfold pw; split_ifs
    · exact le_refl 0
    · exact mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hge : ∀ x y : ℕ, 1 ≤ x → x ≤ y → c * (y : ℝ) ^ (-α) ≤ pw c α x := by
    intro x y hx hxy
    rcases pw_ge (c := c) hα hx hxy with h | h
    · exact h
    · exact absurd h (not_lt.mpr hc0)
  unfold mu tri
  rw [Finset.sum_image (tset_inj hv)]
  set B := Icc u v ×ˢ Icc N4 (N4 + N4 / 2)
  have hB : B ⊆ par u v n := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    rw [mem_par]
    omega
  have hterm : ∀ q ∈ B, c * (v : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α)) ^ 2 ≤
      ∏ x ∈ tset n q, pw c α x := by
    intro q hq
    have hq' := hB hq
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    rw [mem_par] at hq'
    unfold tset
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      prod_pair _ (by omega), sq]
    have h1 := hge q.1 v (by omega) hq.1.2
    have h2 := hge q.2 n (by omega) (by omega)
    have h3 := hge (n - q.1 - q.2) n (by omega) (by omega)
    have hn0 : 0 ≤ c * (n : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
    have hv0 : 0 ≤ c * (v : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
    calc c * (v : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α)))
        ≤ pw c α q.1 * (pw c α q.2 * pw c α (n - q.1 - q.2)) :=
          mul_le_mul h1 (mul_le_mul h2 h3 hn0 (hpw0 _)) (by positivity) (hpw0 _)
      _ = _ := rfl
  calc _ = (B.card : ℝ) * (c * (v : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α)) ^ 2) := by
        have hc : B.card = (v + 1 - u) * (n / 4 / 2 + 1) := by
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
          congr 1
          omega
        rw [hc]
        push_cast
        ring
    _ ≤ ∑ q ∈ B, ∏ x ∈ tset n q, pw c α x := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum B _ _ hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB
        (fun q _ _ => Finset.prod_nonneg (fun x _ => hpw0 x))

/-- **(G1)** Lower tail of the triple count. -/
theorem tri_lower_tail (U : Finset ℕ) (hU : Icc 1 n ⊆ U) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (hu : 1 ≤ u) (huv : u ≤ v) (hv : v < n / 4)
    (hc : c ^ 2 * (8 + 2 / (1 - α)) ≤ 1) :
    prob U (pw c α) (fun S => cnt (tri u v n) S ≤ mu (pw c α) (tri u v n) / 2) ≤
      exp (-(mu (pw c α) (tri u v n) / 72)) := by
  have hα : 0 ≤ α := by linarith
  have hμ : 0 < mu (pw c α) (tri u v n) := by
    refine lt_of_lt_of_le ?_ (mu_tri_ge hc0.le hα hu huv hv)
    have h1 : (0 : ℝ) < ((v + 1 - u : ℕ) : ℝ) := by exact_mod_cast (show 0 < v + 1 - u by omega)
    have h2 : (0 : ℝ) < ((n / 4 / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hvpos : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h3 : 0 < c * (v : ℝ) ^ (-α) := mul_pos hc0 (rpow_pos_of_pos hvpos _)
    have h4 : 0 < c * (n : ℝ) ^ (-α) := mul_pos hc0 (rpow_pos_of_pos hnpos _)
    positivity
  have h := janson_half (fun x => pw_bounds hc0.le hc1 hα x) U (tri u v n)
    (fun T hT => (tri_sub hu hv T hT).trans hU) 3 (fun T hT => (tri_card hv T hT).le)
    (tri_anti hv) 1 zero_le_one (pexp_le_one hc0.le hc1 hα0 hα1 hu hv hc) hμ
  refine h.trans (le_of_eq ?_)
  congr 1
  norm_num

end

end PliegoTriples
