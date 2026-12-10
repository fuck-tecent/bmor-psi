import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.CfgReq
import Conjectures.Goldbach.R32B2gPliegoForm.TriSum

/-!
Configurations containing a whole triple.

For a triple `t = {a, b, d}` (`a < b < d`, `a + b + d = n`) and a set `W` disjoint from `t`, the
configurations whose elements contain `W ∪ t` are controlled pair sum by pair sum: at a generic
pair sum the three pairs through `a, b, d` are distinct and all carry a factor `p`; at the finitely
many special pair sums one pair still carries a factor `p` or a constraint on the triple.
-/

namespace PliegoCaseB

open Finset Real PliegoProb PliegoDeletion PliegoFn PliegoTriples PliegoCfg PliegoAnalytic
  PliegoReq PliegoTriSum

variable {c α : ℝ} {p : ℕ → ℝ}

/-- Weight of a partner: `p k`, or `1` if `k` is in `R`. -/
noncomputable def rho (p : ℕ → ℝ) (R : Finset ℕ) (k : ℕ) : ℝ := p k + if k ∈ R then 1 else 0

lemma rho_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (R : Finset ℕ) (k : ℕ) : 0 ≤ rho p R k := by
  unfold rho; have := (hp k).1; split_ifs <;> linarith

lemma ite_nonneg' {P : Prop} [Decidable P] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (if P then x else 0) := by
  split_ifs <;> linarith

/-- The pointwise bound at pair sum `m`. -/
noncomputable def psi (p : ℕ → ℝ) (β : ℝ) (W R : Finset ℕ) (a b d m : ℕ) : ℝ :=
  ((if m = a + b then rho p R (m - d) else 0) + (if m = a + d then rho p R (m - b) else 0) +
    (if m = b + d then rho p R (m - a) else 0) + (if m = 2 * b then rho p R (m - d) else 0) +
    (if m = 2 * d then rho p R (m - a) else 0)) +
  ∑ w ∈ W, ((if m = a + w then rho p R (m - d) else 0) + (if m = b + w then rho p R (m - d) else 0) +
    (if m = d + w then rho p R (m - a) else 0)) +
  β * (p (m - b) * p (m - d))

lemma pr_ne {m x y : ℕ} (hxy : x ≠ y) (hs : m ≠ x + y) (hxm : x < m) : pr m x ≠ pr m y := by
  intro h
  have h2 := mem_pset_pr m y
  rw [← h] at h2
  unfold pset pr at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  omega

theorem psi_pt (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (W : Finset ℕ)
    (a b d m : ℕ) (hab : a < b) (hbd : b < d) (h2a : 2 * a < d) (hdm : d < m)
    (haW : a ∉ W) (hbW : b ∉ W) (hdW : d ∉ W) (hβ : p (m - a) ≤ β) :
    ∏ q ∈ (W ∪ {a, b, d}).image (pr m), ∏ x ∈ pset q \ (W ∪ {a, b, d}), p x ≤
      psi p β W (W ∪ {a, b, d}) a b d m := by
  classical
  set R := W ∪ {a, b, d} with hR
  set F := ∏ q ∈ R.image (pr m), ∏ x ∈ pset q \ R, p x with hF
  have hFx : ∀ x ∈ R, F ≤ rho p R (m - x) := fun x hx =>
    (prod_le_single hp _ R (Finset.mem_image_of_mem _ hx)).trans (pr_wt_le hp R m x hx)
  have haR : a ∈ R := by rw [hR]; simp
  have hbR : b ∈ R := by rw [hR]; simp
  have hdR : d ∈ R := by rw [hR]; simp
  have r0 : ∀ k, 0 ≤ rho p R k := rho_nonneg hp R
  have hin0 : ∀ w, 0 ≤ (if m = a + w then rho p R (m - d) else 0) +
      (if m = b + w then rho p R (m - d) else 0) + (if m = d + w then rho p R (m - a) else 0) := by
    intro w
    have := ite_nonneg' (P := m = a + w) (r0 (m - d))
    have := ite_nonneg' (P := m = b + w) (r0 (m - d))
    have := ite_nonneg' (P := m = d + w) (r0 (m - a))
    linarith
  have hWs0 := Finset.sum_nonneg (fun w (_ : w ∈ W) => hin0 w)
  have t1 := ite_nonneg' (P := m = a + b) (r0 (m - d))
  have t2 := ite_nonneg' (P := m = a + d) (r0 (m - b))
  have t3 := ite_nonneg' (P := m = b + d) (r0 (m - a))
  have t4 := ite_nonneg' (P := m = 2 * b) (r0 (m - d))
  have t5 := ite_nonneg' (P := m = 2 * d) (r0 (m - a))
  have tg : 0 ≤ β * (p (m - b) * p (m - d)) :=
    mul_nonneg hβ0 (mul_nonneg (hp _).1 (hp _).1)
  unfold psi
  by_cases h1 : m = a + b
  · have e : (if m = a + b then rho p R (m - d) else 0) = rho p R (m - d) := if_pos h1
    have := hFx d hdR; linarith
  by_cases h2 : m = a + d
  · have e : (if m = a + d then rho p R (m - b) else 0) = rho p R (m - b) := if_pos h2
    have := hFx b hbR; linarith
  by_cases h3 : m = b + d
  · have e : (if m = b + d then rho p R (m - a) else 0) = rho p R (m - a) := if_pos h3
    have := hFx a haR; linarith
  by_cases h4 : m = 2 * b
  · have e : (if m = 2 * b then rho p R (m - d) else 0) = rho p R (m - d) := if_pos h4
    have := hFx d hdR; linarith
  by_cases h5 : m = 2 * d
  · have e : (if m = 2 * d then rho p R (m - a) else 0) = rho p R (m - a) := if_pos h5
    have := hFx a haR; linarith
  by_cases hw : ∃ w ∈ W, m = a + w ∨ m = b + w ∨ m = d + w
  · obtain ⟨w, hwW, hcase⟩ := hw
    have hle := Finset.single_le_sum (f := fun w => (if m = a + w then rho p R (m - d) else 0) +
      (if m = b + w then rho p R (m - d) else 0) + (if m = d + w then rho p R (m - a) else 0))
      (fun w _ => hin0 w) hwW
    have u1 := ite_nonneg' (P := m = a + w) (r0 (m - d))
    have u2 := ite_nonneg' (P := m = b + w) (r0 (m - d))
    have u3 := ite_nonneg' (P := m = d + w) (r0 (m - a))
    rcases hcase with hc | hc | hc
    · have e : (if m = a + w then rho p R (m - d) else 0) = rho p R (m - d) := if_pos hc
      have := hFx d hdR; linarith
    · have e : (if m = b + w then rho p R (m - d) else 0) = rho p R (m - d) := if_pos hc
      have := hFx d hdR; linarith
    · have e : (if m = d + w then rho p R (m - a) else 0) = rho p R (m - a) := if_pos hc
      have := hFx a haR; linarith
  -- generic pair sum
  push Not at hw
  have hnot : ∀ x, x = a ∨ x = b ∨ x = d → m - x ∉ R := by
    intro x hx hmem
    rw [hR, Finset.mem_union, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hW | hmem
    · obtain ⟨e1, e2, e3⟩ := hw (m - x) hW
      rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl | rfl <;> omega
  have fa : ∏ y ∈ pset (pr m a) \ R, p y ≤ p (m - a) := by
    have := pr_wt_le hp R m a haR; rw [if_neg (hnot a (Or.inl rfl)), add_zero] at this; exact this
  have fb : ∏ y ∈ pset (pr m b) \ R, p y ≤ p (m - b) := by
    have := pr_wt_le hp R m b hbR; rw [if_neg (hnot b (Or.inr (Or.inl rfl))), add_zero] at this
    exact this
  have fd : ∏ y ∈ pset (pr m d) \ R, p y ≤ p (m - d) := by
    have := pr_wt_le hp R m d hdR; rw [if_neg (hnot d (Or.inr (Or.inr rfl))), add_zero] at this
    exact this
  have hF3 := prod_le_three hp (R.image (pr m)) R (Finset.mem_image_of_mem _ haR)
    (Finset.mem_image_of_mem _ hbR) (Finset.mem_image_of_mem _ hdR)
    (pr_ne (by omega) h1 (by omega)) (pr_ne (by omega) h2 (by omega)) (pr_ne (by omega) h3 (by omega))
  have nb : 0 ≤ ∏ y ∈ pset (pr m b) \ R, p y := Finset.prod_nonneg (fun x _ => (hp x).1)
  have nd : 0 ≤ ∏ y ∈ pset (pr m d) \ R, p y := Finset.prod_nonneg (fun x _ => (hp x).1)
  have hbd' : (∏ y ∈ pset (pr m b) \ R, p y) * ∏ y ∈ pset (pr m d) \ R, p y ≤
      p (m - b) * p (m - d) := mul_le_mul fb fd nd (hp _).1
  have hbd0 : 0 ≤ (∏ y ∈ pset (pr m b) \ R, p y) * ∏ y ∈ pset (pr m d) \ R, p y := mul_nonneg nb nd
  have hfin : F ≤ β * (p (m - b) * p (m - d)) := by
    refine hF3.trans ?_
    exact mul_le_mul (fa.trans hβ) hbd' hbd0 hβ0
  linarith

lemma sum_ite_le (s : Finset ℕ) (k : ℕ) (f : ℕ → ℝ) (hf : 0 ≤ f k) :
    ∑ m ∈ s, (if m = k then f m else 0) ≤ f k := by
  rw [Finset.sum_ite_eq']; split_ifs <;> linarith

/-- Sum of the pointwise bound over pair sums. -/
theorem psi_sum (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (β : ℝ) (hβ0 : 0 ≤ β)
    (W R : Finset ℕ) (a b d N : ℕ) :
    ∑ m ∈ Ioc 0 N, psi (pw c α) β W R a b d m ≤
      (rho (pw c α) R (a + b - d) + rho (pw c α) R (a + d - b) + rho (pw c α) R (b + d - a) +
        rho (pw c α) R (2 * b - d) + rho (pw c α) R (2 * d - a)) +
      ∑ w ∈ W, (rho (pw c α) R (a + w - d) + rho (pw c α) R (b + w - d) +
        rho (pw c α) R (d + w - a)) + β * zeta2 α := by
  classical
  set p := pw c α with hpd
  have hα : 0 ≤ α := by linarith
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα
  have r0 : ∀ k, 0 ≤ rho p R k := rho_nonneg hp R
  unfold psi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ m ∈ Ioc 0 N, ((if m = a + b then rho p R (m - d) else 0) +
      (if m = a + d then rho p R (m - b) else 0) + (if m = b + d then rho p R (m - a) else 0) +
      (if m = 2 * b then rho p R (m - d) else 0) + (if m = 2 * d then rho p R (m - a) else 0)) ≤
      rho p R (a + b - d) + rho p R (a + d - b) + rho p R (b + d - a) + rho p R (2 * b - d) +
        rho p R (2 * d - a) := by
    simp only [Finset.sum_add_distrib]
    have := sum_ite_le (Ioc 0 N) (a + b) (fun m => rho p R (m - d)) (r0 _)
    have := sum_ite_le (Ioc 0 N) (a + d) (fun m => rho p R (m - b)) (r0 _)
    have := sum_ite_le (Ioc 0 N) (b + d) (fun m => rho p R (m - a)) (r0 _)
    have := sum_ite_le (Ioc 0 N) (2 * b) (fun m => rho p R (m - d)) (r0 _)
    have := sum_ite_le (Ioc 0 N) (2 * d) (fun m => rho p R (m - a)) (r0 _)
    linarith
  have hB : ∑ m ∈ Ioc 0 N, ∑ w ∈ W, ((if m = a + w then rho p R (m - d) else 0) +
      (if m = b + w then rho p R (m - d) else 0) + (if m = d + w then rho p R (m - a) else 0)) ≤
      ∑ w ∈ W, (rho p R (a + w - d) + rho p R (b + w - d) + rho p R (d + w - a)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    simp only [Finset.sum_add_distrib]
    have := sum_ite_le (Ioc 0 N) (a + w) (fun m => rho p R (m - d)) (r0 _)
    have := sum_ite_le (Ioc 0 N) (b + w) (fun m => rho p R (m - d)) (r0 _)
    have := sum_ite_le (Ioc 0 N) (d + w) (fun m => rho p R (m - a)) (r0 _)
    linarith
  have hC : ∑ m ∈ Ioc 0 N, β * (p (m - b) * p (m - d)) ≤ β * zeta2 α := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hβ0
    have a1 := sq_shift_le hc0 hc1 hα0 0 N b
    have a2 := sq_shift_le hc0 hc1 hα0 0 N d
    have hZ : 0 ≤ zeta2 α :=
      tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hcz : c ^ 2 * zeta2 α ≤ zeta2 α := by nlinarith
    have : ∀ m ∈ Ioc 0 N, p (m - b) * p (m - d) ≤
        ((pw c α (m - b)) ^ 2 + (pw c α (m - d)) ^ 2) / 2 := by
      intro m _; nlinarith [sq_nonneg (p (m - b) - p (m - d))]
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  linarith

/-- Splitting the product when the configuration contains `t` and `t` avoids `W`. -/
lemma prod_split (E t W : Finset ℕ) (htE : t ⊆ E) (hdisj : Disjoint t W) :
    ∏ x ∈ E \ W, p x = (∏ x ∈ t, p x) * ∏ x ∈ E \ (W ∪ t), p x := by
  classical
  have e : E \ W = t ∪ (E \ (W ∪ t)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxE, hxW⟩
      by_cases hxt : x ∈ t
      · exact Or.inl hxt
      · exact Or.inr ⟨hxE, by tauto⟩
    · rintro (hxt | ⟨hxE, hx⟩)
      · exact ⟨htE hxt, Finset.disjoint_left.mp hdisj hxt⟩
      · exact ⟨hxE, by tauto⟩
  rw [e, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro x hxt hx
  rw [Finset.mem_sdiff, Finset.mem_union] at hx
  exact hx.2 (Or.inr hxt)

/-! ### One triple -/

/-- The bound for one triple `(a, b, n - a - b)` after summing over pair sums. -/
noncomputable def Sq (c α β : ℝ) (W : Finset ℕ) (n a b : ℕ) : ℝ :=
  (rho (pw c α) (W ∪ {a, b, n - a - b}) (a + b - (n - a - b)) +
      rho (pw c α) (W ∪ {a, b, n - a - b}) (a + (n - a - b) - b) +
      rho (pw c α) (W ∪ {a, b, n - a - b}) (b + (n - a - b) - a) +
      rho (pw c α) (W ∪ {a, b, n - a - b}) (2 * b - (n - a - b)) +
      rho (pw c α) (W ∪ {a, b, n - a - b}) (2 * (n - a - b) - a)) +
    ∑ w ∈ W, (rho (pw c α) (W ∪ {a, b, n - a - b}) (a + w - (n - a - b)) +
      rho (pw c α) (W ∪ {a, b, n - a - b}) (b + w - (n - a - b)) +
      rho (pw c α) (W ∪ {a, b, n - a - b}) ((n - a - b) + w - a)) + β * zeta2 α

/-- **Configurations containing a whole triple** (one triple). -/
theorem B2_q (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 1 / 2 < α) (hα1 : α < 1) (g : ℕ) {u v n : ℕ}
    (hu : 1 ≤ u) (hv : v < n / 8) (W : Finset ℕ) {q : ℕ × ℕ} (hq : q ∈ par u v n)
    (hdisj : Disjoint (tset n q) W) :
    ∑ m ∈ Ioc 0 (2 * n), ∑ P ∈ ((prs m).powersetCard (g + 1)).filter
        (fun P => W ∪ tset n q ⊆ elems P), ∏ x ∈ elems P \ W, pw c α x ≤
      KD α ^ (g + 1) * (∏ x ∈ tset n q, pw c α x) *
        Sq c α (c * ((n / 8 : ℕ) : ℝ) ^ (-α)) W n q.1 q.2 := by
  classical
  set p := pw c α with hpd
  have hα : 0 ≤ α := by linarith
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα
  set β := c * ((n / 8 : ℕ) : ℝ) ^ (-α) with hβd
  have hβ0 : 0 ≤ β := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hqp := (mem_par).mp hq
  obtain ⟨a, b⟩ := q
  simp only at hqp ⊢
  set d := n - a - b with hd
  have ht : tset n (a, b) = {a, b, d} := rfl
  rw [ht] at hdisj ⊢
  have haW : a ∉ W := Finset.disjoint_left.mp hdisj (by simp)
  have hbW : b ∉ W := Finset.disjoint_left.mp hdisj (by simp)
  have hdW : d ∉ W := Finset.disjoint_left.mp hdisj (by simp)
  have hK1 := KD_ge_one hα hα1
  have hK0 : 0 ≤ KD α ^ (g + 1) := pow_nonneg (by linarith) _
  have ht0 : 0 ≤ ∏ x ∈ ({a, b, d} : Finset ℕ), p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  have hn8 : 1 ≤ n / 8 := by omega
  have hpt : ∀ m ∈ Ioc 0 (2 * n), ∑ P ∈ ((prs m).powersetCard (g + 1)).filter
      (fun P => W ∪ {a, b, d} ⊆ elems P), ∏ x ∈ elems P \ W, p x ≤
      KD α ^ (g + 1) * (∏ x ∈ ({a, b, d} : Finset ℕ), p x) * psi p β W (W ∪ {a, b, d}) a b d m := by
    intro m _
    have hψ0 : 0 ≤ psi p β W (W ∪ {a, b, d}) a b d m := by
      have hR : ∀ x ∈ W ∪ {a, b, d}, x = x := fun x _ => rfl
      -- nonnegativity from the pointwise bound at a generic configuration is not needed:
      unfold psi
      have r0 : ∀ k, 0 ≤ rho p (W ∪ {a, b, d}) k := rho_nonneg hp _
      have hin0 : ∀ w, 0 ≤ (if m = a + w then rho p (W ∪ {a, b, d}) (m - d) else 0) +
          (if m = b + w then rho p (W ∪ {a, b, d}) (m - d) else 0) +
          (if m = d + w then rho p (W ∪ {a, b, d}) (m - a) else 0) := by
        intro w
        have := ite_nonneg' (P := m = a + w) (r0 (m - d))
        have := ite_nonneg' (P := m = b + w) (r0 (m - d))
        have := ite_nonneg' (P := m = d + w) (r0 (m - a))
        linarith
      have := Finset.sum_nonneg (fun w (_ : w ∈ W) => hin0 w)
      have := ite_nonneg' (P := m = a + b) (r0 (m - d))
      have := ite_nonneg' (P := m = a + d) (r0 (m - b))
      have := ite_nonneg' (P := m = b + d) (r0 (m - a))
      have := ite_nonneg' (P := m = 2 * b) (r0 (m - d))
      have := ite_nonneg' (P := m = 2 * d) (r0 (m - a))
      have := mul_nonneg hβ0 (mul_nonneg (hp (m - b)).1 (hp (m - d)).1)
      linarith
    by_cases hdm : d < m
    · have e : ∀ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => W ∪ {a, b, d} ⊆ elems P),
          ∏ x ∈ elems P \ W, p x =
            (∏ x ∈ ({a, b, d} : Finset ℕ), p x) * ∏ x ∈ elems P \ (W ∪ {a, b, d}), p x := by
        intro P hP
        rw [Finset.mem_filter] at hP
        exact prod_split (elems P) {a, b, d} W
          (Finset.subset_union_right.trans hP.2) hdisj
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have hreq := req_le hp g m (W ∪ {a, b, d})
      have hd' := dsum_pow_le_KD hc0 hc1 hα0.le hα1 m
        (g + 1 - ((W ∪ {a, b, d}).image (pr m)).card) (g + 1) (Nat.sub_le _ _)
      have hd0 : 0 ≤ dsum p m ^ (g + 1 - ((W ∪ {a, b, d}).image (pr m)).card) :=
        pow_nonneg (dsum_nonneg' hp m) _
      have hβm : p (m - a) ≤ β := pw_le hc0 hα hn8 (by omega)
      have hψ := psi_pt hp β hβ0 W a b d m (by omega) (by omega) (by omega) hdm haW hbW hdW hβm
      have hprod0 : 0 ≤ ∏ q ∈ (W ∪ {a, b, d}).image (pr m), ∏ x ∈ pset q \ (W ∪ {a, b, d}), p x :=
        Finset.prod_nonneg (fun q _ => Finset.prod_nonneg (fun x _ => (hp x).1))
      have h2 : (∏ q ∈ (W ∪ {a, b, d}).image (pr m), ∏ x ∈ pset q \ (W ∪ {a, b, d}), p x) *
          dsum p m ^ (g + 1 - ((W ∪ {a, b, d}).image (pr m)).card) ≤
          psi p β W (W ∪ {a, b, d}) a b d m * KD α ^ (g + 1) :=
        mul_le_mul hψ hd' hd0 hψ0
      have h3 := mul_le_mul_of_nonneg_left (hreq.trans h2) ht0
      calc _ ≤ (∏ x ∈ ({a, b, d} : Finset ℕ), p x) *
            (psi p β W (W ∪ {a, b, d}) a b d m * KD α ^ (g + 1)) := h3
        _ = _ := by ring
    · have hz : ∑ P ∈ ((prs m).powersetCard (g + 1)).filter (fun P => W ∪ {a, b, d} ⊆ elems P),
          ∏ x ∈ elems P \ W, p x = 0 := by
        apply Finset.sum_eq_zero
        intro P hP
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
        have := mem_elems_lt hP.1.1 (hP.2 (by simp : d ∈ W ∪ {a, b, d}))
        omega
      rw [hz]
      exact mul_nonneg (mul_nonneg hK0 ht0) hψ0
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK0 ht0)
  exact psi_sum hc0 hc1 hα0 β hβ0 W (W ∪ {a, b, d}) a b d (2 * n)

/-! ### Summing over triples -/

lemma rho_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (W : Finset ℕ) (a b d k : ℕ) :
    rho p (W ∪ {a, b, d}) k ≤ p k + (if k ∈ W then 1 else 0) + (if k = a then 1 else 0) +
      (if k = b then 1 else 0) + (if k = d then 1 else 0) := by
  have i1 := ite_nonneg' (P := k ∈ W) (zero_le_one' ℝ)
  have i2 := ite_nonneg' (P := k = a) (zero_le_one' ℝ)
  have i3 := ite_nonneg' (P := k = b) (zero_le_one' ℝ)
  have i4 := ite_nonneg' (P := k = d) (zero_le_one' ℝ)
  unfold rho
  by_cases h : k ∈ W ∪ {a, b, d}
  · rw [if_pos h]
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · have : (if k ∈ W then (1 : ℝ) else 0) = 1 := if_pos h
      linarith
    · have : (if k = a then (1 : ℝ) else 0) = 1 := if_pos h
      linarith
    · have : (if k = b then (1 : ℝ) else 0) = 1 := if_pos h
      linarith
    · have : (if k = d then (1 : ℝ) else 0) = 1 := if_pos h
      linarith
  · rw [if_neg h]; linarith

lemma fib_aonly {u v n : ℕ} (a : ℕ) (P : ℕ → Prop) [DecidablePred P] (Q : Prop) [Decidable Q]
    (h : ∀ b ∈ fib u v n a, P b → Q) :
    ∑ b ∈ fib u v n a, (if P b then (1 : ℝ) else 0) ≤ (n + 1) * (if Q then 1 else 0) := by
  by_cases hQ : Q
  · rw [if_pos hQ, mul_one]
    calc _ ≤ ∑ b ∈ fib u v n a, (1 : ℝ) := Finset.sum_le_sum (fun b _ => by split_ifs <;> norm_num)
      _ = (fib u v n a).card := by simp
      _ ≤ _ := fib_card_le a
  · rw [if_neg hQ, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg (fun hP => hQ (h b hb hP))]

/-- The full sum of `pw` up to `2n`. -/
noncomputable def SP (c α : ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (2 * n + 1), pw c α j

lemma rho_fib (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α) {u v n : ℕ} (W : Finset ℕ) (h0W : 0 ∉ W)
    (a : ℕ) (k : ℕ → ℕ)
    (hk : ∀ b1 ∈ fib u v n a, ∀ b2 ∈ fib u v n a, k b1 ≠ 0 → k b1 = k b2 → b1 = b2)
    (hM : ∀ b ∈ fib u v n a, k b ≤ 2 * n) (e1 e2 e3 : ℝ)
    (h1 : ∑ b ∈ fib u v n a, (if k b = a then (1 : ℝ) else 0) ≤ e1)
    (h2 : ∑ b ∈ fib u v n a, (if k b = b then (1 : ℝ) else 0) ≤ e2)
    (h3 : ∑ b ∈ fib u v n a, (if k b = n - a - b then (1 : ℝ) else 0) ≤ e3) :
    ∑ b ∈ fib u v n a, rho (pw c α) (W ∪ {a, b, n - a - b}) (k b) ≤
      SP c α n + W.card + e1 + e2 + e3 := by
  classical
  have hp : ∀ x, 0 ≤ pw c α x ∧ pw c α x ≤ 1 := pw_bounds hc0 hc1 hα
  refine (Finset.sum_le_sum (fun b _ => rho_le hp W a b (n - a - b) (k b))).trans ?_
  simp only [Finset.sum_add_distrib]
  have s1 : ∑ b ∈ fib u v n a, pw c α (k b) ≤ SP c α n :=
    fib_inj_sum a k (2 * n) hk hM (pw c α) (by unfold pw; simp) (fun j => (hp j).1)
  have s2 : ∑ b ∈ fib u v n a, (if k b ∈ W then (1 : ℝ) else 0) ≤ W.card := by
    refine (fib_inj_sum a k (2 * n) hk hM (fun j => if j ∈ W then (1 : ℝ) else 0)
      (by simp [h0W]) (fun j => by split_ifs <;> norm_num)).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2)
  linarith

lemma Sq_nonneg (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α) (β : ℝ) (hβ0 : 0 ≤ β) (W : Finset ℕ)
    (n a b : ℕ) : 0 ≤ Sq c α β W n a b := by
  have hp : ∀ x, 0 ≤ pw c α x ∧ pw c α x ≤ 1 := pw_bounds hc0 hc1 hα
  have r0 : ∀ R k, 0 ≤ rho (pw c α) R k := fun R k => rho_nonneg hp R k
  have hZ : 0 ≤ zeta2 α :=
    tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  unfold Sq
  have := Finset.sum_nonneg (fun w (_ : w ∈ W) => add_nonneg (add_nonneg
      (r0 (W ∪ {a, b, n - a - b}) (a + w - (n - a - b)))
      (r0 (W ∪ {a, b, n - a - b}) (b + w - (n - a - b))))
      (r0 (W ∪ {a, b, n - a - b}) ((n - a - b) + w - a)))
  have := r0 (W ∪ {a, b, n - a - b}) (a + b - (n - a - b))
  have := r0 (W ∪ {a, b, n - a - b}) (a + (n - a - b) - b)
  have := r0 (W ∪ {a, b, n - a - b}) (b + (n - a - b) - a)
  have := r0 (W ∪ {a, b, n - a - b}) (2 * b - (n - a - b))
  have := r0 (W ∪ {a, b, n - a - b}) (2 * (n - a - b) - a)
  have := mul_nonneg hβ0 hZ
  linarith

/-- Fibre bound for `Sq`. -/
theorem Sq_fib (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α) {u v n : ℕ} (hu : 1 ≤ u)
    (hv : v < n / 8) (W : Finset ℕ) (h0W : 0 ∉ W) (hWn : ∀ w ∈ W, w ≤ n) (a : ℕ) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ : ∀ k, n / 8 ≤ k → pw c α k ≤ β) :
    ∑ b ∈ fib u v n a, Sq c α β W n a b ≤
      (4 + 3 * W.card) * (SP c α n + W.card + 3) +
        (n + 1) * (β * (1 + zeta2 α) + 2 * (if n - 2 * a ∈ W then 1 else 0) +
          (if a ∈ W then 1 else 0)) := by
  classical
  have hp : ∀ x, 0 ≤ pw c α x ∧ pw c α x ≤ 1 := pw_bounds hc0 hc1 hα
  have hZ : 0 ≤ zeta2 α :=
    tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hw1 : ∀ w ∈ W, 1 ≤ w := by
    intro w hw; rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hw; exact absurd hw h0W
    · exact h
  have hcard := fib_card_le (u := u) (v := v) (n := n) a
  unfold Sq
  simp only [Finset.sum_add_distrib]
  -- regular terms
  have T1 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => a + b - (n - a - b))
    (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
    (fun b hb => by rw [mem_fib] at hb; omega) 1 1 1
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
  have T2 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => a + (n - a - b) - b)
    (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
    (fun b hb => by rw [mem_fib] at hb; omega) 1 1 1
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
  have T4 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => 2 * b - (n - a - b))
    (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
    (fun b hb => by rw [mem_fib] at hb; omega) 1 1 1
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
  have T5 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => 2 * (n - a - b) - a)
    (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
    (fun b hb => by rw [mem_fib] at hb; omega) 1 1 1
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
  -- the term b + d - a = n - 2a
  have T3 : ∑ b ∈ fib u v n a, rho (pw c α) (W ∪ {a, b, n - a - b}) (b + (n - a - b) - a) ≤
      (n + 1) * (β + (if n - 2 * a ∈ W then 1 else 0)) := by
    have hpt : ∀ b ∈ fib u v n a, rho (pw c α) (W ∪ {a, b, n - a - b}) (b + (n - a - b) - a) ≤
        β + (if n - 2 * a ∈ W then 1 else 0) := by
      intro b hb
      rw [mem_fib] at hb
      have e : b + (n - a - b) - a = n - 2 * a := by omega
      rw [e]
      have hnot1 : n - 2 * a ≠ a := by omega
      have hnot2 : n - 2 * a ≠ b := by omega
      have hnot3 : n - 2 * a ≠ n - a - b := by omega
      have := hβ (n - 2 * a) (by omega)
      unfold rho
      by_cases hW : n - 2 * a ∈ W
      · rw [if_pos (Finset.mem_union_left _ hW), if_pos hW]; linarith
      · have hR : n - 2 * a ∉ W ∪ {a, b, n - a - b} := by
          rw [Finset.mem_union, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [if_neg hR, if_neg hW]; linarith
    have h0 : 0 ≤ β + (if n - 2 * a ∈ W then (1 : ℝ) else 0) := by
      have := ite_nonneg' (P := n - 2 * a ∈ W) (zero_le_one' ℝ); linarith
    calc _ ≤ ∑ b ∈ fib u v n a, (β + (if n - 2 * a ∈ W then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum hpt
      _ = (fib u v n a).card * (β + (if n - 2 * a ∈ W then (1 : ℝ) else 0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard h0
  -- the terms indexed by W
  have TW : ∀ w ∈ W, ∑ b ∈ fib u v n a,
      (rho (pw c α) (W ∪ {a, b, n - a - b}) (a + w - (n - a - b)) +
        rho (pw c α) (W ∪ {a, b, n - a - b}) (b + w - (n - a - b)) +
        rho (pw c α) (W ∪ {a, b, n - a - b}) ((n - a - b) + w - a)) ≤
      3 * (SP c α n + W.card + 3) + (n + 1) * (if n - 2 * a = w then 1 else 0) +
        (n + 1) * (if a = w then 1 else 0) := by
    intro w hw
    have hw1' := hw1 w hw
    have hwn := hWn w hw
    simp only [Finset.sum_add_distrib]
    have T6 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => a + w - (n - a - b))
      (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
      (fun b hb => by rw [mem_fib] at hb; omega) 1 ((n + 1) * (if n - 2 * a = w then 1 else 0)) 1
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
      (fib_aonly (u := u) (v := v) (n := n) a _ _ (fun b hb e => by rw [mem_fib] at hb; omega))
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    have T7 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => b + w - (n - a - b))
      (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
      (fun b hb => by rw [mem_fib] at hb; omega) 1 1 1
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
    have T8 := rho_fib (u := u) (v := v) (n := n) hc0 hc1 hα W h0W a (fun b => (n - a - b) + w - a)
      (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega)
      (fun b hb => by rw [mem_fib] at hb; omega) 1 1 ((n + 1) * (if a = w then 1 else 0))
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
      (fib_one (u := u) (v := v) (n := n) a _ (fun b1 hb1 b2 hb2 e1 e2 => by rw [mem_fib] at hb1 hb2; omega))
      (fib_aonly (u := u) (v := v) (n := n) a _ _ (fun b hb e => by rw [mem_fib] at hb; omega))
    linarith
  have hWsum : ∑ b ∈ fib u v n a, ∑ w ∈ W,
      (rho (pw c α) (W ∪ {a, b, n - a - b}) (a + w - (n - a - b)) +
        rho (pw c α) (W ∪ {a, b, n - a - b}) (b + w - (n - a - b)) +
        rho (pw c α) (W ∪ {a, b, n - a - b}) ((n - a - b) + w - a)) ≤
      3 * W.card * (SP c α n + W.card + 3) + (n + 1) * (if n - 2 * a ∈ W then 1 else 0) +
        (n + 1) * (if a ∈ W then 1 else 0) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum TW).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq]
    ring
  have hβZ : ∑ b ∈ fib u v n a, β * zeta2 α ≤ (n + 1) * (β * zeta2 α) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hβ0 hZ)
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  simp only [Finset.sum_add_distrib] at hWsum
  linarith

/-- **Triples whose configuration contains them**: the sum over all triples. -/
theorem B2_sum (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) {u v n : ℕ} (hu : 1 ≤ u)
    (hv : v < n / 8) (W : Finset ℕ) (h0W : 0 ∉ W) (hWn : ∀ w ∈ W, w ≤ n) :
    ∑ q ∈ par u v n, (∏ x ∈ tset n q, pw c α x) *
        Sq c α (c * ((n / 8 : ℕ) : ℝ) ^ (-α)) W n q.1 q.2 ≤
      (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 *
        ((4 + 3 * W.card) * (SP c α n + W.card + 3) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))) +
          (n + 1) * (c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) *
            (c * ((v : ℝ) ^ (1 - α) / (1 - α))) + 3 * (c * (u : ℝ) ^ (-α) * W.card))) := by
  classical
  set β := c * ((n / 8 : ℕ) : ℝ) ^ (-α) with hβd
  have hβ0 : 0 ≤ β := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hn8 : 1 ≤ n / 8 := by omega
  have hβ : ∀ k, n / 8 ≤ k → pw c α k ≤ β := fun k hk => pw_le hc0 hα0 hn8 hk
  have hp : ∀ x, 0 ≤ pw c α x ∧ pw c α x ≤ 1 := pw_bounds hc0 hc1 hα0
  have hZ : 0 ≤ zeta2 α :=
    tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hB0 : 0 ≤ (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2 := sq_nonneg _
  refine (tl hc0 hα0 (by omega) _ (fun q => Sq_nonneg hc0 hc1 hα0 β hβ0 W n q.1 q.2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB0
  set C := (4 + 3 * (W.card : ℝ)) * (SP c α n + W.card + 3) with hC
  have hSP0 : 0 ≤ SP c α n := Finset.sum_nonneg (fun j _ => (hp j).1)
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ a ∈ Icc u v, pw c α a * ∑ b ∈ fib u v n a, Sq c α β W n a b ≤
      C * pw c α a + (n + 1) * (β * (1 + zeta2 α) * pw c α a +
        2 * (pw c α a * (if n - 2 * a ∈ W then 1 else 0)) +
        pw c α a * (if a ∈ W then 1 else 0)) := by
    intro a _
    have h := Sq_fib hc0 hc1 hα0 hu hv W h0W hWn a β hβ0 hβ
    have := mul_le_mul_of_nonneg_left h (hp a).1
    have e : pw c α a * (C + (n + 1) * (β * (1 + zeta2 α) + 2 * (if n - 2 * a ∈ W then 1 else 0) +
        (if a ∈ W then 1 else 0))) = C * pw c α a + (n + 1) * (β * (1 + zeta2 α) * pw c α a +
        2 * (pw c α a * (if n - 2 * a ∈ W then 1 else 0)) +
        pw c α a * (if a ∈ W then 1 else 0)) := by ring
    rw [hC] at e
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hSa := sum_Icc_pw_le hc0 hα0 hα1 hu (v := v) (c := c)
  have hS1 := sum_Icc_pw_mem_le hc0 hα0 hu (v := v) (fun a => n - 2 * a)
    (fun a1 h1 a2 h2 e => by rw [Finset.mem_Icc] at h1 h2; omega) W
  have hS2 := sum_Icc_pw_mem_le hc0 hα0 hu (v := v) (fun a => a)
    (fun a1 _ a2 _ e => e) W
  have hn1 : (0 : ℝ) ≤ n + 1 := by positivity
  have hβZ : 0 ≤ β * (1 + zeta2 α) := mul_nonneg hβ0 (by linarith)
  have k1 := mul_le_mul_of_nonneg_left hSa hC0
  have k2 := mul_le_mul_of_nonneg_left hSa hβZ
  have k3 : β * (1 + zeta2 α) * ∑ a ∈ Icc u v, pw c α a +
      2 * ∑ a ∈ Icc u v, pw c α a * (if n - 2 * a ∈ W then 1 else 0) +
      ∑ a ∈ Icc u v, pw c α a * (if a ∈ W then 1 else 0) ≤
      β * (1 + zeta2 α) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))) +
        3 * (c * (u : ℝ) ^ (-α) * W.card) := by linarith
  have k4 := mul_le_mul_of_nonneg_left k3 hn1
  linarith

end PliegoCaseB
