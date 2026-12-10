import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.CfgBound

/-!
Configuration sums with required elements.

For a fixed pair sum `m` and a set `R`, the sum over `(g+1)`-sets of pairs of sum `m` whose
elements contain `R`, weighted by the product of `p` outside `R`, is at most the product of the
weights of the pairs through `R` times `dsum^(g+1-(number of pairs through R))`.
-/

namespace PliegoReq

open Finset Real PliegoProb PliegoDeletion PliegoFn PliegoTriples PliegoCfg PliegoAnalytic

/-- The pair of sum `m` through `x`. -/
def pr (m x : ℕ) : ℕ × ℕ := (min x (m - x), max x (m - x))

lemma pr_eq {m : ℕ} {q : ℕ × ℕ} (hq : q ∈ prs m) {x : ℕ} (hx : x ∈ pset q) : pr m x = q := by
  rw [mem_prs] at hq
  unfold pset at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  obtain ⟨a, b⟩ := q
  simp only at hq hx
  unfold pr
  rw [Prod.mk.injEq]
  rcases hx with rfl | rfl <;> constructor <;> omega

lemma pr_mem {m x : ℕ} (hx1 : 1 ≤ x) (hxm : x < m) : pr m x ∈ prs m := by
  rw [mem_prs]; unfold pr; simp only; omega

lemma mem_pset_pr (m x : ℕ) : x ∈ pset (pr m x) := by
  unfold pset pr
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma pr_mem_of_mem_elems {m : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ⊆ prs m) {x : ℕ}
    (hx : x ∈ elems P) : pr m x ∈ P := by
  rw [elems_eq, Finset.mem_biUnion] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  rw [pr_eq (hP hq) hxq]; exact hq

lemma mem_elems_lt {m : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ⊆ prs m) {x : ℕ}
    (hx : x ∈ elems P) : 1 ≤ x ∧ x < m := by
  rw [elems_eq, Finset.mem_biUnion] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  have h := mem_prs.mp (hP hq)
  unfold pset at hxq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxq
  omega

variable {p : ℕ → ℝ}

/-- **Required-element bound.** -/
theorem req_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (g m : ℕ) (R : Finset ℕ) :
    ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => R ⊆ elems P), ∏ x ∈ elems P \ R, p x ≤
      (∏ q ∈ R.image (pr m), ∏ x ∈ pset q \ R, p x) *
        dsum p m ^ (g + 1 - (R.image (pr m)).card) := by
  classical
  set Q0 := R.image (pr m) with hQ0
  set filt := ((prs m).powersetCard (g + 1)).filter (fun P => R ⊆ elems P) with hfilt
  let f : ℕ × ℕ → ℝ := fun q => ∏ x ∈ pset q \ R, p x
  let a : ℕ × ℕ → ℝ := fun q => ∏ x ∈ pset q, p x
  have ha : ∀ q, 0 ≤ a q := fun q => Finset.prod_nonneg (fun x _ => (hp x).1)
  have hf : ∀ q, 0 ≤ f q := fun q => Finset.prod_nonneg (fun x _ => (hp x).1)
  have hsub : ∀ P ∈ filt, Q0 ⊆ P := by
    intro P hP
    rw [hfilt, Finset.mem_filter, Finset.mem_powersetCard] at hP
    intro q hq
    rw [hQ0, Finset.mem_image] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact pr_mem_of_mem_elems hP.1.1 (hP.2 hx)
  have key : ∀ P ∈ filt, ∏ x ∈ elems P \ R, p x = (∏ q ∈ Q0, f q) * ∏ q ∈ P \ Q0, a q := by
    intro P hP
    have hP' := hP
    rw [hfilt, Finset.mem_filter, Finset.mem_powersetCard] at hP'
    rw [prod_elems_sdiff p hP'.1.1 R]
    rw [← Finset.prod_sdiff (hsub P hP), mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [Finset.mem_sdiff] at hq
    show ∏ x ∈ pset q \ R, p x = ∏ x ∈ pset q, p x
    congr 1
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    intro x hxq hxR
    apply hq.2
    rw [hQ0, Finset.mem_image]
    exact ⟨x, hxR, pr_eq (hP'.1.1 hq.1) hxq⟩
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun q _ => hf q))
  set k := g + 1 - Q0.card with hk
  have hinj : Set.InjOn (fun P => P \ Q0) (filt : Set (Finset (ℕ × ℕ))) := by
    intro P hP P' hP' h
    simp only at h
    have e1 := Finset.sdiff_union_of_subset (hsub P hP)
    have e2 := Finset.sdiff_union_of_subset (hsub P' hP')
    rw [← e1, ← e2, h]
  rw [← Finset.sum_image (f := fun S => ∏ q ∈ S, a q) hinj]
  calc _ ≤ ∑ S ∈ (prs m).powersetCard k, ∏ q ∈ S, a q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro S hS
          rw [Finset.mem_image] at hS
          obtain ⟨P, hP, rfl⟩ := hS
          have hP' := hP
          rw [hfilt, Finset.mem_filter, Finset.mem_powersetCard] at hP'
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.sdiff_subset.trans hP'.1.1, ?_⟩
          rw [Finset.card_sdiff_of_subset (hsub P hP), hP'.1.2]
        · intro S _ _; exact Finset.prod_nonneg (fun q _ => ha q)
    _ ≤ (k.factorial : ℝ) * ∑ S ∈ (prs m).powersetCard k, ∏ q ∈ S, a q := by
        have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h0 : 0 ≤ ∑ S ∈ (prs m).powersetCard k, ∏ q ∈ S, a q :=
          Finset.sum_nonneg (fun S _ => Finset.prod_nonneg (fun q _ => ha q))
        nlinarith
    _ ≤ _ := factorial_mul_esymm_le a ha (prs m) k

/-- The sum vanishes unless all required elements lie in `[1, m)`. -/
lemma req_eq_zero {g m : ℕ} {R : Finset ℕ} {x : ℕ} (hx : x ∈ R) (hbad : x = 0 ∨ m ≤ x) :
    ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => R ⊆ elems P), ∏ x ∈ elems P \ R, p x
      = 0 := by
  apply Finset.sum_eq_zero
  intro P hP
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
  have := mem_elems_lt hP.1.1 (hP.2 hx)
  omega

/-- The product over pairs is at most the weight of any one of them. -/
lemma prod_le_single (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (Q : Finset (ℕ × ℕ)) (R : Finset ℕ)
    {q0 : ℕ × ℕ} (hq0 : q0 ∈ Q) :
    ∏ q ∈ Q, ∏ x ∈ pset q \ R, p x ≤ ∏ x ∈ pset q0 \ R, p x := by
  classical
  rw [← Finset.mul_prod_erase Q _ hq0]
  have h1 : ∏ q ∈ Q.erase q0, ∏ x ∈ pset q \ R, p x ≤ 1 :=
    Finset.prod_le_one₀ (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))
      (fun q _ => prod_le_one' hp _)
  have h0 : 0 ≤ ∏ q ∈ Q.erase q0, ∏ x ∈ pset q \ R, p x :=
    Finset.prod_nonneg (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  have h2 : 0 ≤ ∏ x ∈ pset q0 \ R, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  nlinarith

/-- The product over pairs is at most the product of the weights of two distinct ones. -/
lemma prod_le_two (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (Q : Finset (ℕ × ℕ)) (R : Finset ℕ)
    {q1 q2 : ℕ × ℕ} (h1 : q1 ∈ Q) (h2 : q2 ∈ Q) (hne : q1 ≠ q2) :
    ∏ q ∈ Q, ∏ x ∈ pset q \ R, p x ≤ (∏ x ∈ pset q1 \ R, p x) * ∏ x ∈ pset q2 \ R, p x := by
  classical
  rw [← Finset.mul_prod_erase Q _ h1]
  have h2' : q2 ∈ Q.erase q1 := Finset.mem_erase.mpr ⟨hne.symm, h2⟩
  have e := prod_le_single hp (Q.erase q1) R h2'
  have h0 : 0 ≤ ∏ x ∈ pset q1 \ R, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  exact mul_le_mul_of_nonneg_left e h0

/-- The product over pairs is at most the product of the weights of three distinct ones. -/
lemma prod_le_three (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (Q : Finset (ℕ × ℕ)) (R : Finset ℕ)
    {q1 q2 q3 : ℕ × ℕ} (h1 : q1 ∈ Q) (h2 : q2 ∈ Q) (h3 : q3 ∈ Q) (h12 : q1 ≠ q2)
    (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) :
    ∏ q ∈ Q, ∏ x ∈ pset q \ R, p x ≤
      (∏ x ∈ pset q1 \ R, p x) * ((∏ x ∈ pset q2 \ R, p x) * ∏ x ∈ pset q3 \ R, p x) := by
  classical
  rw [← Finset.mul_prod_erase Q _ h1]
  have h2' : q2 ∈ Q.erase q1 := Finset.mem_erase.mpr ⟨h12.symm, h2⟩
  have h3' : q3 ∈ Q.erase q1 := Finset.mem_erase.mpr ⟨h13.symm, h3⟩
  have e := prod_le_two hp (Q.erase q1) R h2' h3' h23
  have h0 : 0 ≤ ∏ x ∈ pset q1 \ R, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  exact mul_le_mul_of_nonneg_left e h0

/-- Weight of the pair through `x ∈ R`. -/
lemma pr_wt_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (R : Finset ℕ) (m x : ℕ) (hxR : x ∈ R) :
    ∏ y ∈ pset (pr m x) \ R, p y ≤ p (m - x) + (if m - x ∈ R then 1 else 0) := by
  classical
  have hsub : pset (pr m x) \ R ⊆ {m - x} := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    unfold pset pr at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_singleton]
    by_contra hne
    apply hy.2
    have : y = x := by omega
    rw [this]; exact hxR
  by_cases h : m - x ∈ R
  · rw [if_pos h]
    have := prod_le_one' hp (pset (pr m x) \ R)
    linarith [(hp (m - x)).1]
  · rw [if_neg h, add_zero]
    have he : pset (pr m x) \ R = {m - x} := by
      apply Finset.Subset.antisymm hsub
      intro y hy
      rw [Finset.mem_singleton] at hy
      rw [hy, Finset.mem_sdiff]
      refine ⟨?_, h⟩
      unfold pset pr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [he, Finset.prod_singleton]

/-! ### The sum over configurations containing a nonempty set -/

section B1

variable {c α : ℝ}

lemma KD_ge_one (hα0 : 0 ≤ α) (hα1 : α < 1) : 1 ≤ KD α := by
  unfold KD
  have h : 0 < 1 - α := by linarith
  have : 0 ≤ 4 / (1 - α) := by positivity
  linarith

lemma dsum_nonneg' (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (m : ℕ) : 0 ≤ dsum p m :=
  Finset.sum_nonneg (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))

lemma dsum_le_KD (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (m : ℕ) :
    dsum (pw c α) m ≤ KD α := by
  have hK1 := KD_ge_one (by linarith : (0 : ℝ) ≤ α) hα1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : dsum (pw c α) 0 = 0 := by
      unfold dsum
      apply Finset.sum_eq_zero
      intro q hq; rw [mem_prs] at hq; omega
    rw [this]; linarith
  · have h : dsum (pw c α) m ≤ c * KD α * (m : ℝ) ^ (1 - 2 * α) := dsum_le hc0 hc1 hα0 hα1 hm
    have hm1 : (m : ℝ) ^ (1 - 2 * α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by linarith)
    have h0 : 0 ≤ (m : ℝ) ^ (1 - 2 * α) := rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : c * KD α * (m : ℝ) ^ (1 - 2 * α) ≤ c * KD α * 1 :=
      mul_le_mul_of_nonneg_left hm1 (mul_nonneg hc0 (by linarith))
    nlinarith

lemma dsum_pow_le_KD (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (m k g : ℕ)
    (hk : k ≤ g) : dsum (pw c α) m ^ k ≤ KD α ^ g := by
  have hα : 0 ≤ α := by linarith
  have hK1 := KD_ge_one hα hα1
  calc dsum (pw c α) m ^ k ≤ KD α ^ k :=
        pow_le_pow_left₀ (dsum_nonneg' (pw_bounds hc0 hc1 hα) m) (dsum_le_KD hc0 hc1 hα0 hα1 m) k
    _ ≤ KD α ^ g := pow_le_pow_right₀ hK1 hk

lemma dsum_pow_decay (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (g : ℕ)
    (hαg : (g : ℝ) * (2 * α - 1) = 1 - α) {m : ℕ} (hm : 1 ≤ m) :
    dsum (pw c α) m ^ g ≤ KD α ^ g * (m : ℝ) ^ (-(1 - α)) := by
  have hα : 0 ≤ α := by linarith
  have hK1 := KD_ge_one hα hα1
  have h : dsum (pw c α) m ≤ c * KD α * (m : ℝ) ^ (1 - 2 * α) := dsum_le hc0 hc1 hα0 hα1 hm
  have h0 : 0 ≤ (m : ℝ) ^ (1 - 2 * α) := rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : dsum (pw c α) m ≤ KD α * (m : ℝ) ^ (1 - 2 * α) := by
    have : c * KD α * (m : ℝ) ^ (1 - 2 * α) ≤ 1 * KD α * (m : ℝ) ^ (1 - 2 * α) := by
      apply mul_le_mul_of_nonneg_right _ h0
      exact mul_le_mul_of_nonneg_right hc1 (by linarith)
    linarith
  calc dsum (pw c α) m ^ g ≤ (KD α * (m : ℝ) ^ (1 - 2 * α)) ^ g :=
        pow_le_pow_left₀ (dsum_nonneg' (pw_bounds hc0 hc1 hα) m) h1 g
    _ = KD α ^ g * (m : ℝ) ^ (-(1 - α)) := by
        rw [mul_pow, ← rpow_natCast ((m : ℝ) ^ (1 - 2 * α)), ← rpow_mul (Nat.cast_nonneg _)]
        congr 2
        linarith

/-- Sum of `(m - w)^(-(1-κ))` over `m ∈ (w, N]`. -/
lemma sum_shift_rpow_le (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (w N : ℕ) :
    ∑ m ∈ Ioc 0 N, (if w < m then ((m - w : ℕ) : ℝ) ^ (-(1 - κ)) else 0) ≤
      (N : ℝ) ^ κ / κ := by
  rw [← Finset.sum_filter]
  have e : ∑ m ∈ (Ioc 0 N).filter (fun m => w < m), ((m - w : ℕ) : ℝ) ^ (-(1 - κ)) =
      ∑ k ∈ Icc 1 (N - w), ((k : ℕ) : ℝ) ^ (-(1 - κ)) := by
    apply Finset.sum_nbij' (fun m => m - w) (fun k => k + w)
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
      omega
    · intro k _; omega
    · intro m _; rfl
  rw [e]
  have h := sum_rpow_neg_le (1 - κ) (by linarith) (by linarith) (N - w)
  have e2 : 1 - (1 - κ) = κ := by ring
  rw [e2] at h
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ hκ0.le
  apply rpow_le_rpow (Nat.cast_nonneg _) _ hκ0.le
  exact_mod_cast Nat.sub_le N w

/-- **Configurations containing a nonempty set `W`** (summed over all pair sums up to `N`). -/
theorem B1_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (hα1 : α < 1) (g : ℕ)
    (hαg : (g : ℝ) * (2 * α - 1) = 1 - α) (W : Finset ℕ) (hW : W.Nonempty) (h0W : 0 ∉ W)
    (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => W ⊆ elems P),
        ∏ x ∈ elems P \ W, pw c α x ≤
      KD α ^ (g + 1) * (2 + zeta2 α + 2 * W.card + (N : ℝ) ^ κ / κ) := by
  classical
  set p := pw c α with hpd
  have hα : 0 ≤ α := by linarith
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα
  have hK1 := KD_ge_one hα hα1
  have hKg : KD α ^ g ≤ KD α ^ (g + 1) := pow_le_pow_right₀ hK1 (Nat.le_succ g)
  have hKg0 : 0 ≤ KD α ^ g := pow_nonneg (by linarith) g
  have hZ : 0 ≤ zeta2 α := tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hNκ : 0 ≤ (N : ℝ) ^ κ / κ := div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hκ0.le
  have hWc : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have hinner0 : ∀ m, 0 ≤ ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => W ⊆ elems P),
      ∏ x ∈ elems P \ W, p x := fun m =>
    Finset.sum_nonneg (fun P _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  rcases Nat.lt_or_ge 1 W.card with hc2 | hc1'
  · -- at least two elements
    obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.mp hc2
    let Φ : ℕ → ℝ := fun m => (if m = w1 + w2 then 1 else 0) + p (m - w1) * p (m - w2) +
      (if m - w1 ∈ W then 1 else 0) + (if m - w2 ∈ W then 1 else 0)
    have hpt : ∀ m, ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => W ⊆ elems P),
        ∏ x ∈ elems P \ W, p x ≤ KD α ^ (g + 1) * Φ m := by
      intro m
      have hΦ0 : 0 ≤ Φ m := by
        have := mul_nonneg (hp (m - w1)).1 (hp (m - w2)).1
        simp only [Φ]; split_ifs <;> linarith
      by_cases hlt : w1 < m ∧ w2 < m
      · refine (req_le hp g m W).trans ?_
        have hw10 : 1 ≤ w1 := by
          rcases Nat.eq_zero_or_pos w1 with h | h
          · rw [h] at hw1; exact absurd hw1 h0W
          · exact h
        have hw20 : 1 ≤ w2 := by
          rcases Nat.eq_zero_or_pos w2 with h | h
          · rw [h] at hw2; exact absurd hw2 h0W
          · exact h
        have hprod0 : 0 ≤ ∏ q ∈ W.image (pr m), ∏ x ∈ pset q \ W, p x :=
          Finset.prod_nonneg (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))
        have hd := dsum_pow_le_KD hc0 hc1 hα0.le hα1 m (g + 1 - (W.image (pr m)).card) (g + 1)
          (Nat.sub_le _ _)
        have hd0 : 0 ≤ dsum p m ^ (g + 1 - (W.image (pr m)).card) :=
          pow_nonneg (dsum_nonneg' hp m) _
        have hprod : ∏ q ∈ W.image (pr m), ∏ x ∈ pset q \ W, p x ≤ Φ m := by
          have hm1 : pr m w1 ∈ W.image (pr m) := Finset.mem_image_of_mem _ hw1
          have hm2 : pr m w2 ∈ W.image (pr m) := Finset.mem_image_of_mem _ hw2
          by_cases hs : m = w1 + w2
          · have h1 : ∏ q ∈ W.image (pr m), ∏ x ∈ pset q \ W, p x ≤ 1 :=
              Finset.prod_le_one₀ (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))
                (fun q _ => prod_le_one' hp _)
            have : Φ m ≥ 1 := by
              have := mul_nonneg (hp (m - w1)).1 (hp (m - w2)).1
              simp only [Φ, if_pos hs]; split_ifs <;> linarith
            linarith
          · have hne' : pr m w1 ≠ pr m w2 := by
              intro h
              have h2 := mem_pset_pr m w2
              rw [← h] at h2
              unfold pset pr at h2
              simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              omega
            refine (prod_le_two hp _ W hm1 hm2 hne').trans ?_
            have f1 := pr_wt_le hp W m w1 hw1
            have f2 := pr_wt_le hp W m w2 hw2
            have g1 := prod_le_one' hp (pset (pr m w1) \ W)
            have g2 := prod_le_one' hp (pset (pr m w2) \ W)
            have n1 : 0 ≤ ∏ y ∈ pset (pr m w1) \ W, p y := Finset.prod_nonneg (fun x _ => (hp x).1)
            have n2 : 0 ≤ ∏ y ∈ pset (pr m w2) \ W, p y := Finset.prod_nonneg (fun x _ => (hp x).1)
            have pp := mul_nonneg (hp (m - w1)).1 (hp (m - w2)).1
            simp only [Φ, if_neg hs]
            by_cases e1 : m - w1 ∈ W <;> by_cases e2 : m - w2 ∈ W <;>
              simp only [e1, e2, if_true, if_false] at f1 f2 ⊢
            · nlinarith
            · nlinarith
            · nlinarith
            · have := mul_le_mul (by linarith : ∏ y ∈ pset (pr m w1) \ W, p y ≤ p (m - w1))
                (by linarith : ∏ y ∈ pset (pr m w2) \ W, p y ≤ p (m - w2)) n2 (hp _).1
              linarith
        calc (∏ q ∈ W.image (pr m), ∏ x ∈ pset q \ W, p x) *
              dsum p m ^ (g + 1 - (W.image (pr m)).card) ≤ Φ m * KD α ^ (g + 1) :=
              mul_le_mul hprod hd hd0 hΦ0
          _ = _ := mul_comm _ _
      · rw [not_and_or] at hlt
        have hz : ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => W ⊆ elems P),
            ∏ x ∈ elems P \ W, p x = 0 := by
          rcases hlt with h | h
          · exact req_eq_zero hw1 (Or.inr (by omega))
          · exact req_eq_zero hw2 (Or.inr (by omega))
        rw [hz]; exact mul_nonneg (pow_nonneg (by linarith) _) hΦ0
    refine (Finset.sum_le_sum (fun m _ => hpt m)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
    simp only [Φ, Finset.sum_add_distrib]
    have s1 : ∑ m ∈ Ioc 0 N, (if m = w1 + w2 then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have s2 : ∑ m ∈ Ioc 0 N, p (m - w1) * p (m - w2) ≤ zeta2 α := by
      have a1 := sq_shift_le hc0 hc1 hα0 0 N w1
      have a2 := sq_shift_le hc0 hc1 hα0 0 N w2
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      have hcz : c ^ 2 * zeta2 α ≤ zeta2 α := by nlinarith
      have : ∀ m ∈ Ioc 0 N, p (m - w1) * p (m - w2) ≤
          ((pw c α (m - w1)) ^ 2 + (pw c α (m - w2)) ^ 2) / 2 := by
        intro m _; nlinarith [sq_nonneg (p (m - w1) - p (m - w2))]
      refine (Finset.sum_le_sum this).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith
    have s3 : ∀ w : ℕ, ∑ m ∈ Ioc 0 N, (if m - w ∈ W then (1 : ℝ) else 0) ≤ W.card := by
      intro w
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card_of_injOn (fun m => m - w)
        (fun m hm => (Finset.mem_filter.mp hm).2)
        (by
          intro x hx y hy h
          simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hx hy h
          have h1 : x - w ≠ 0 := fun h' => h0W (h' ▸ hx.2)
          have h2 : y - w ≠ 0 := fun h' => h0W (h' ▸ hy.2)
          omega)
    have := s3 w1
    have := s3 w2
    linarith
  · -- exactly one element
    have hcard : W.card = 1 := le_antisymm hc1' (Finset.card_pos.mpr hW)
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
    have hw0 : 1 ≤ w := by
      rcases Nat.eq_zero_or_pos w with h | h
      · rw [h] at h0W; exact absurd (Finset.mem_singleton_self 0) h0W
      · exact h
    have hpt : ∀ m ∈ Ioc 0 N, ∑ P ∈ ((prs m).powersetCard (g + 1)).filter
        (fun P => ({w} : Finset ℕ) ⊆ elems P), ∏ x ∈ elems P \ {w}, p x ≤
        KD α ^ g * (if w < m then ((m - w : ℕ) : ℝ) ^ (-(1 - κ)) else 0) +
          KD α ^ g * (if m = 2 * w then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      by_cases hwm : w < m
      · refine (req_le hp g m {w}).trans ?_
        rw [Finset.image_singleton, Finset.prod_singleton, Finset.card_singleton,
          Nat.add_sub_cancel, if_pos hwm]
        have f1 := pr_wt_le hp {w} m w (Finset.mem_singleton_self w)
        have hd := dsum_pow_decay hc0 hc1 hα0.le hα1 g hαg (show 1 ≤ m by omega)
        have hd0 : 0 ≤ dsum p m ^ g := pow_nonneg (dsum_nonneg' hp m) _
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hmw : (1 : ℝ) ≤ ((m - w : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - w by omega)
        have hmw0 : (0 : ℝ) < ((m - w : ℕ) : ℝ) := by linarith
        have hmr : ((m - w : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m w
        have hmpow : (m : ℝ) ^ (-(1 - α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ m by omega)) (by linarith)
        have hmpow0 : 0 ≤ (m : ℝ) ^ (-(1 - α)) := rpow_nonneg (Nat.cast_nonneg _) _
        -- the decaying part
        have key : p (m - w) * (m : ℝ) ^ (-(1 - α)) ≤ ((m - w : ℕ) : ℝ) ^ (-(1 - κ)) := by
          have e1 : p (m - w) = c * ((m - w : ℕ) : ℝ) ^ (-α) := by
            rw [hpd]; unfold pw; rw [if_neg (by omega)]
          rw [e1]
          have hA : 0 ≤ ((m - w : ℕ) : ℝ) ^ (-α) := rpow_nonneg (Nat.cast_nonneg _) _
          calc c * ((m - w : ℕ) : ℝ) ^ (-α) * (m : ℝ) ^ (-(1 - α))
              ≤ 1 * ((m - w : ℕ) : ℝ) ^ (-α) * ((m - w : ℕ) : ℝ) ^ (-(1 - α)) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_right hc1 hA)
                  (rpow_neg_le_of_le (1 - α) (by linarith) hmw0 hmr) hmpow0 (by linarith)
            _ = ((m - w : ℕ) : ℝ) ^ (-1 : ℝ) := by
                rw [one_mul, ← rpow_add hmw0]; congr 1; ring
            _ ≤ _ := rpow_le_rpow_of_exponent_le hmw (by linarith)
        have hsplit : (p (m - w) + (if m - w ∈ ({w} : Finset ℕ) then 1 else 0)) * dsum p m ^ g ≤
            (p (m - w) + (if m - w ∈ ({w} : Finset ℕ) then 1 else 0)) *
              (KD α ^ g * (m : ℝ) ^ (-(1 - α))) := by
          apply mul_le_mul_of_nonneg_left hd
          have := (hp (m - w)).1; split_ifs <;> linarith
        have hfin : (∏ x ∈ pset (pr m w) \ {w}, p x) * dsum p m ^ g ≤
            (p (m - w) + (if m - w ∈ ({w} : Finset ℕ) then 1 else 0)) * dsum p m ^ g :=
          mul_le_mul_of_nonneg_right f1 hd0
        refine hfin.trans (hsplit.trans ?_)
        by_cases h2 : m - w = w
        · have hm2 : m - w ∈ ({w} : Finset ℕ) := by rw [Finset.mem_singleton]; exact h2
          rw [if_pos hm2, if_pos (by omega)]
          nlinarith
        · have hm2 : m - w ∉ ({w} : Finset ℕ) := by rw [Finset.mem_singleton]; exact h2
          rw [if_neg hm2, if_neg (by omega)]
          nlinarith
      · have hz : ∑ P ∈ ((prs m).powersetCard (g + 1)).filter
            (fun P => ({w} : Finset ℕ) ⊆ elems P), ∏ x ∈ elems P \ {w}, p x = 0 :=
          req_eq_zero (Finset.mem_singleton_self w) (Or.inr (by omega))
        rw [hz, if_neg hwm, if_neg (by omega)]; simp
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have s1 := sum_shift_rpow_le κ hκ0 hκ1 w N
    have s2 : ∑ m ∈ Ioc 0 N, (if m = 2 * w then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have t1 := mul_le_mul_of_nonneg_left s1 hKg0
    have t2 := mul_le_mul_of_nonneg_left s2 hKg0
    have t3 : KD α ^ g * ((N : ℝ) ^ κ / κ + 1) ≤
        KD α ^ (g + 1) * (2 + zeta2 α + 2 * (({w} : Finset ℕ).card : ℝ) + (N : ℝ) ^ κ / κ) := by
      rw [Finset.card_singleton]
      apply mul_le_mul hKg _ (by linarith) (by linarith)
      push_cast; linarith
    linarith

end B1

end PliegoReq
