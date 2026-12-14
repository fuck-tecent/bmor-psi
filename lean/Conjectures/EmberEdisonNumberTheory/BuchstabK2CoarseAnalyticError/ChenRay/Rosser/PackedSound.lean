import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSpec
import Mathlib.Algebra.BigOperators.Field

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack Finset

structure Dom (n s : ℕ) (d : StepData) (R : Tab → Tab) : Prop where
  nonneg : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ R T ε k
  le : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε, ∀ k < n,
    R T ε k ≤ GSE d.j d.N (fun r => (Eg d r : ℝ) / 2 ^ s) ((2 : ℝ) ^ s / d.IP) T ε k

lemma div_le_ceilF (q : ℕ) (f : ℕ → ℕ) (k : ℕ) : (f k : ℝ) / 2 ^ q ≤ (ceilF q f k : ℝ) := by
  have hq := Nat.two_pow_pos q
  have h : f k ≤ 2 ^ q * ceilF q f k := by
    have := Nat.lt_mul_div_succ (f k + (2 ^ q - 1)) hq
    unfold ceilF; rw [Nat.mul_add, Nat.mul_one] at this; omega
  rw [div_le_iff₀ (by positivity)]
  have : ((f k : ℕ) : ℝ) ≤ ((2 ^ q * ceilF q f k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this; linarith

theorem gse_le_out (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (T : Tab) (ε : Bool) (k : ℕ)
    (hT : ∀ ε', ∀ k' ≤ k, T ε' k' ≤ ((if ε' then yt k' else yf k' : ℕ) : ℝ) / 2 ^ s) :
    GSE d.j d.N (fun r => (Eg d r : ℝ) / 2 ^ s) ((2 : ℝ) ^ s / d.IP) T ε k ≤
      (outS s d yt yf ε k : ℝ) / 2 ^ s := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  unfold GSE
  set c := passCount d.j d.N ε k
  set X := (Eg d c : ℝ) / 2 ^ s +
    ∑ r ∈ range c, (Eg d r : ℝ) / 2 ^ s * T (stAfter ε r) (k - r * d.j)

  have hX : X ≤ (numS s d yt yf ε k : ℝ) / 2 ^ s / 2 ^ s := by
    unfold numS
    push_cast
    have : ∑ r ∈ range c, (Eg d r : ℝ) / 2 ^ s * T (stAfter ε r) (k - r * d.j) ≤
        ∑ r ∈ range c, (Eg d r : ℝ) * (srcT yt yf ε r (k - r * d.j) : ℝ) / 2 ^ s / 2 ^ s := by
      apply sum_le_sum; intro r _
      have h1 := hT (stAfter ε r) (k - r * d.j) (Nat.sub_le _ _)
      have h2 : ((if stAfter ε r then yt (k - r * d.j) else yf (k - r * d.j) : ℕ) : ℝ) =
          (srcT yt yf ε r (k - r * d.j) : ℝ) := by
        unfold srcT; split_ifs <;> rfl
      rw [h2] at h1
      have hE : (0 : ℝ) ≤ (Eg d r : ℝ) / 2 ^ s := by positivity
      calc (Eg d r : ℝ) / 2 ^ s * T (stAfter ε r) (k - r * d.j)
          ≤ (Eg d r : ℝ) / 2 ^ s * ((srcT yt yf ε r (k - r * d.j) : ℝ) / 2 ^ s) :=
            mul_le_mul_of_nonneg_left h1 hE
        _ = _ := by ring
    calc X ≤ (Eg d c : ℝ) / 2 ^ s +
          ∑ r ∈ range c, (Eg d r : ℝ) * (srcT yt yf ε r (k - r * d.j) : ℝ) / 2 ^ s / 2 ^ s := by
          simp only [X]; linarith
      _ = _ := by
          rw [← Finset.sum_div, ← Finset.sum_div]
          field_simp
          simp only [c]; ring
  have hIP : (0 : ℝ) ≤ d.IP := Nat.cast_nonneg _
  rw [div_div_eq_mul_div]
  have hc1 := div_le_ceilF s (numS s d yt yf ε) k
  have hc2 := div_le_ceilF s (fun k => d.IP * ceilF s (numS s d yt yf ε) k) k
  simp only [Nat.cast_mul] at hc2
  unfold outS
  calc X * d.IP / 2 ^ s ≤ (numS s d yt yf ε k : ℝ) / 2 ^ s / 2 ^ s * d.IP / 2 ^ s := by
        apply div_le_div_of_nonneg_right _ hs.le
        exact mul_le_mul_of_nonneg_right hX hIP
    _ ≤ (ceilF s (numS s d yt yf ε) k : ℝ) / 2 ^ s * d.IP / 2 ^ s := by
        apply div_le_div_of_nonneg_right _ hs.le
        apply mul_le_mul_of_nonneg_right _ hIP
        exact div_le_div_of_nonneg_right hc1 hs.le
    _ = (d.IP * (ceilF s (numS s d yt yf ε) k : ℝ)) / 2 ^ s / 2 ^ s := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hc2 hs.le

lemma fitsB_spec (W n b : ℕ) (hW : 1 ≤ W) (hbW : b ≤ W) (f : ℕ → ℕ) (hf : ∀ k < n, f k < 2 ^ W)
    (h : fitsB W n b (pk W (tab f n)) = true) : ∀ k < n, f k < 2 ^ b := by
  unfold fitsB at h
  rw [beq_iff_eq, ones_eq W n hW] at h
  exact lt_of_pk_land_high W b n f hbW hf h

theorem run_sound (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hsW : s ≤ W) (hbW : b ≤ W) :
    ∀ {ds : List StepData} {Rs : List (Tab → Tab)}, List.Forall₂ (Dom n s) ds Rs →
    ∀ (T : Tab) (yt yf : ℕ → ℕ), (∀ ε k, 0 ≤ T ε k) → (∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) →
    (∀ ε, ∀ k < n, T ε k ≤ ((if ε then yt k else yf k : ℕ) : ℝ) / 2 ^ s) →
    ∀ Y, run W n s b ds (pk W (tab yt n), pk W (tab yf n)) = some Y →
    ∀ ε, ∀ k < n, Rs.foldl (fun T R => R T) T ε k ≤
      (slot W (if ε then Y.1 else Y.2) k : ℝ) / 2 ^ s := by
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  intro ds Rs hD
  induction hD with
  | nil =>
    intro T yt yf _ hy hTy Y hrun ε k hk
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    have e : ∀ f : ℕ → ℕ, (∀ k < n, f k < 2 ^ W) → slot W (pk W (tab f n)) k = f k :=
      fun f hf => pk_tab_slot W f n hf k hk
    have := hTy ε k hk
    cases ε
    · simp only [List.foldl_nil, Bool.false_eq_true, ↓reduceIte] at this ⊢
      rw [e yf (fun k hk => lt_of_lt_of_le (hy k hk).2 hbw)]; exact this
    · simp only [List.foldl_nil, ↓reduceIte] at this ⊢
      rw [e yt (fun k hk => lt_of_lt_of_le (hy k hk).1 hbw)]; exact this
  | @cons d R ds Rs hd _ ih =>
    intro T yt yf hT0 hy hTy Y hrun
    simp only [run] at hrun
    split_ifs at hrun with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hok, hf1⟩, hf2⟩ := hc
    obtain ⟨hst, hW'⟩ := stepP_spec W n s b hW hn hsW hbW d hok yt yf hy
    rw [hst] at hf1 hf2 hrun
    simp only at hf1 hf2
    have hz1 := fitsB_spec W n b hW hbW _ (hW' true) hf1
    have hz2 := fitsB_spec W n b hW hbW _ (hW' false) hf2
    rw [List.foldl_cons]
    apply ih (R T) _ _ (hd.nonneg T hT0) (fun k hk => ⟨hz1 k hk, hz2 k hk⟩) _ Y hrun
    intro ε k hk
    refine (hd.le T hT0 ε k hk).trans ?_
    have := gse_le_out s d yt yf T ε k (fun ε' k' hk' => hTy ε' k' (by omega))
    cases ε <;> simpa using this

end ChenRay.Rosser.Packed
