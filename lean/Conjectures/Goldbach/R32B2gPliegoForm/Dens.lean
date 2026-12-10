import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Triples

/-!
Density tools (G3).

* `pow_div_factorial_le_exp_neg`: `μ^k/k! ≤ exp(-k)` once `e² μ ≤ k`.
* `prob_card_gt_le`: the number of present elements of `[1, Y]` exceeds `k` with probability at
  most `μ^(k+1)/(k+1)!` (Erdős–Tetali applied to singletons).
* `sum_cnt_le`: deterministic counting of triples over a range of `n`.
-/

namespace PliegoDens

open Finset Real PliegoProb PliegoTriples

theorem pow_div_factorial_le_exp_neg (μ : ℝ) (hμ : 0 ≤ μ) (k : ℕ) (hk : exp 2 * μ ≤ k) :
    μ ^ k / (k.factorial : ℝ) ≤ exp (-(k : ℝ)) := by
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  rw [div_le_iff₀ hfac] at h1
  rw [div_le_iff₀ hfac]
  have hμk : μ ≤ k * exp (-2) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos 2)]; linarith
  have hp : μ ^ k ≤ (k * exp (-2)) ^ k := pow_le_pow_left₀ hμ hμk k
  have e1 : (k * exp (-2) : ℝ) ^ k = (k : ℝ) ^ k * exp (-(k : ℝ)) * exp (-(k : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have e2 : (k : ℝ) ^ k * exp (-(k : ℝ)) ≤ k.factorial := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-(k : ℝ))).le
    have e3 : rexp (k : ℝ) * (k.factorial : ℝ) * rexp (-(k : ℝ)) = k.factorial := by
      rw [mul_comm (rexp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [e3] at this
  calc μ ^ k ≤ _ := hp
    _ = _ := e1
    _ ≤ (k.factorial : ℝ) * exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right e2 (exp_pos _).le
    _ = _ := by ring

variable {U : Finset ℕ} {p : ℕ → ℝ}

theorem prob_card_gt_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (Y : ℕ) (hY : Icc 1 Y ⊆ U) (k : ℕ) :
    prob U p (fun S => k < ((Icc 1 Y).filter (fun x => x ∈ S)).card) ≤
      (∑ x ∈ Icc 1 Y, p x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  classical
  let F : Finset (Finset ℕ) := (Icc 1 Y).image (fun x => {x})
  have hF : ∀ T ∈ F, T ⊆ U := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨x, hx, rfl⟩ := hT
    exact Finset.singleton_subset_iff.mpr (hY hx)
  have hsum : ∑ T ∈ F, ∏ x ∈ T, p x = ∑ x ∈ Icc 1 Y, p x := by
    rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
    simp
  rw [← hsum]
  refine le_trans (prob_mono hp _ _ ?_) (prob_disjoint_family_le hp F hF (k + 1))
  intro S _ hlt
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ _ from hlt)
  refine ⟨A.image (fun x => {x}), ?_, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨Finset.image_subset_image (hA.trans (Finset.filter_subset _ _)), ?_⟩
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, hAc]
  · intro T hT T' hT' hne
    rw [Finset.coe_image, Set.mem_image] at hT hT'
    obtain ⟨x, _, rfl⟩ := hT
    obtain ⟨y, _, rfl⟩ := hT'
    show Disjoint ({x} : Finset ℕ) {y}
    rw [Finset.disjoint_singleton]
    intro h; exact hne (by rw [h])
  · intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨x, hx, rfl⟩ := hT
    exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (hA hx)).2

/-- `cnt` of the triple family is at most the number of good parameters. -/
lemma cnt_tri_le (u v n : ℕ) (B : Finset ℕ) :
    cnt (tri u v n) B ≤ ((par u v n).filter (fun q => tset n q ⊆ B)).card := by
  classical
  unfold cnt
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (tri u v n).filter (fun T => T ⊆ B) =
      ((par u v n).filter (fun q => tset n q ⊆ B)).image (tset n) := by
    unfold tri; rw [Finset.filter_image]
  rw [this]
  exact_mod_cast Finset.card_image_le

/-- Triples over a range of `n` inject into `B(V) × B(b) × B(b)`. -/
theorem sum_cnt_le (u v : ℕ → ℕ) (a b V : ℕ) (hv : ∀ n ∈ Ioc a b, v n ≤ V) (B : Finset ℕ)
    (h0 : (0 : ℕ) ∉ B) :
    ∑ n ∈ Ioc a b, cnt (tri (u n) (v n) n) B ≤
      (((Icc 1 V).filter (fun x => x ∈ B)).card : ℝ) *
        ((Icc 1 b).filter (fun x => x ∈ B)).card * ((Icc 1 b).filter (fun x => x ∈ B)).card := by
  classical
  calc _ ≤ ∑ n ∈ Ioc a b, (((par (u n) (v n) n).filter (fun q => tset n q ⊆ B)).card : ℝ) :=
        Finset.sum_le_sum (fun n _ => cnt_tri_le _ _ _ B)
    _ = (((Ioc a b).sigma (fun n => (par (u n) (v n) n).filter (fun q => tset n q ⊆ B))).card : ℝ) := by
        rw [Finset.card_sigma]; push_cast; rfl
    _ ≤ (((Icc 1 V).filter (fun x => x ∈ B) ×ˢ
          ((Icc 1 b).filter (fun x => x ∈ B) ×ˢ
            (Icc 1 b).filter (fun x => x ∈ B))).card : ℝ) := by
        have := Finset.card_le_card_of_injOn
          (s := (Ioc a b).sigma (fun n => (par (u n) (v n) n).filter (fun q => tset n q ⊆ B)))
          (t := (Icc 1 V).filter (fun x => x ∈ B) ×ˢ
            ((Icc 1 b).filter (fun x => x ∈ B) ×ˢ
              (Icc 1 b).filter (fun x => x ∈ B)))
          (fun z => (z.2.1, z.2.2, z.1 - z.2.1 - z.2.2)) ?_ ?_
        · exact_mod_cast this
        · intro z hz
          simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Ioc,
            Finset.mem_filter] at hz
          obtain ⟨hn, hq, hsub⟩ := hz
          rw [mem_par] at hq
          have hvn := hv z.1 (Finset.mem_Ioc.mpr hn)
          unfold tset at hsub
          have m1 : z.2.1 ∈ B := hsub (by simp)
          have m2 : z.2.2 ∈ B := hsub (by simp)
          have m3 : z.1 - z.2.1 - z.2.2 ∈ B := hsub (by simp)
          have p1 : z.2.1 ≠ 0 := fun h => h0 (h ▸ m1)
          have p2 : z.2.2 ≠ 0 := fun h => h0 (h ▸ m2)
          have p3 : z.1 - z.2.1 - z.2.2 ≠ 0 := fun h => h0 (h ▸ m3)
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨⟨by omega, by omega⟩, m1⟩, ⟨⟨by omega, by omega⟩, m2⟩, ⟨by omega, by omega⟩, m3⟩
        · intro z hz z' hz' h
          simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Ioc,
            Finset.mem_filter] at hz hz'
          rw [mem_par] at hz hz'
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          have hn : z.1 = z'.1 := by omega
          obtain ⟨n, q⟩ := z
          obtain ⟨n', q'⟩ := z'
          simp only at hn h1 h2
          subst hn
          have : q = q' := Prod.ext h1 h2
          subst this; rfl
    _ = _ := by
        rw [Finset.card_product, Finset.card_product]
        push_cast; ring

end PliegoDens
