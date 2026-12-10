import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.LDegree
import Conjectures.Goldbach.R32B2gPliegoForm.Fn
import Conjectures.Goldbach.R32B2gPliegoForm.Dens
import Conjectures.Goldbach.R32B2gPliegoForm.Good
import Conjectures.Goldbach.R32B2gPliegoForm.Params
import Conjectures.Goldbach.R32B2gPliegoForm.Series
import Conjectures.Goldbach.R32B2gPliegoForm.Assembly
import Conjectures.Goldbach.R32B2gPliegoForm.JansonCor
import Conjectures.Goldbach.R32B2gPliegoForm.Triples

/-!
Probabilistic assembly (H3).

Assuming the restricted conditional expectation bound for the labelled family and the bound
`μ_F ≤ c K μ_R`, we prove the frozen statement.  For each horizon `L` we pick a random
`S ⊆ [1, L]` avoiding three bad events for every `n ∈ [N, L]` (few triples, many destroyed
triples, too many small elements), clean it, and pass to the limit with `PliegoAssembly`.
-/

namespace PliegoFinal

open Finset Real PliegoProb PliegoTriples PliegoFn PliegoDeletion

/-! ### Small helpers -/

theorem prob_or3_le {U : Finset ℕ} {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (A B C : Finset ℕ → Prop) :
    prob U p (fun S => A S ∨ B S ∨ C S) ≤ prob U p A + prob U p B + prob U p C := by
  classical
  unfold prob
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  have hw := wt_nonneg (U := U) hp S
  by_cases hA : A S <;> by_cases hB : B S <;> by_cases hC : C S <;> simp [hA, hB, hC] <;> linarith

theorem one_le_lBound (K s : ℕ) : ∀ i, 1 ≤ lBound K s i
  | 0 => by
    rw [lBound]; exact Nat.one_le_two_pow
  | i + 1 => by
    rw [lBound]; have := Nat.one_le_two_pow (n := s); omega

/-- Stretched exponential decay beats `n^(-2)`. -/
theorem exp_decay {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, a * (n : ℝ) ^ δ ≤ y →
      exp (-y) ≤ D / (n : ℝ) ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / δ)
  refine ⟨(k.factorial : ℝ) / a ^ k, by positivity, ?_⟩
  intro n hn y hy
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < a * (n : ℝ) ^ δ := mul_pos ha (rpow_pos_of_pos hn0 _)
  have h1 : exp (-y) ≤ exp (-(a * (n : ℝ) ^ δ)) := exp_le_exp.mpr (by linarith)
  have h2 := PliegoSeries.exp_neg_le_factorial_div _ hy0 k
  have h3 : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ δ) ^ k := by
    rw [← rpow_natCast ((n : ℝ) ^ δ), ← rpow_mul hn0.le, ← rpow_natCast (n : ℝ) 2]
    apply rpow_le_rpow_of_exponent_le hn1
    have : 2 ≤ (k : ℝ) * δ := by rw [div_le_iff₀ hδ] at hk; linarith
    push_cast; linarith
  have hnd : 0 < ((n : ℝ) ^ δ) ^ k := pow_pos (rpow_pos_of_pos hn0 _) k
  have hak : 0 < a ^ k := pow_pos ha k
  calc exp (-y) ≤ _ := h1
    _ ≤ _ := h2
    _ = (k.factorial : ℝ) / a ^ k / ((n : ℝ) ^ δ) ^ k := by
        rw [mul_pow, div_div]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) h3

/-- The polynomial term of the label bound. -/
theorem poly_term_le (s K : ℕ) {η C : ℝ} (hC : 0 ≤ C)
    (hK : (s : ℝ) + 2 ≤ ((K : ℝ) + 1) * η) (n : ℕ) (hn : 1 ≤ n) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : P ≤ n) :
    (∑ j ∈ range s, P ^ (j + 1)) * ((C * (n : ℝ) ^ (-η)) ^ (K + 1) / ((K + 1).factorial : ℝ)) ≤
      ((s : ℝ) * C ^ (K + 1) / ((K + 1).factorial : ℝ)) / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : (0 : ℝ) < ((K + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : ∑ j ∈ range s, P ^ (j + 1) ≤ s * (n : ℝ) ^ s := by
    calc ∑ j ∈ range s, P ^ (j + 1) ≤ ∑ j ∈ range s, (n : ℝ) ^ s := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          calc P ^ (j + 1) ≤ (n : ℝ) ^ (j + 1) := pow_le_pow_left₀ hP0 hP _
            _ ≤ (n : ℝ) ^ s := pow_le_pow_right₀ hn1 (by omega)
      _ = s * (n : ℝ) ^ s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : (C * (n : ℝ) ^ (-η)) ^ (K + 1) = C ^ (K + 1) * (n : ℝ) ^ (-η * ((K : ℝ) + 1)) := by
    rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ (-η)), ← rpow_mul hn0.le]; push_cast; ring_nf
  have h3 : (n : ℝ) ^ s * (n : ℝ) ^ (-η * ((K : ℝ) + 1)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [← rpow_natCast (n : ℝ) s, ← rpow_add hn0, ← rpow_natCast (n : ℝ) 2, ← rpow_neg hn0.le]
    apply rpow_le_rpow_of_exponent_le hn1
    push_cast; linarith
  have hS0 : 0 ≤ ∑ j ∈ range s, P ^ (j + 1) := Finset.sum_nonneg (fun j _ => by positivity)
  have hCK : 0 ≤ C ^ (K + 1) := pow_nonneg hC _
  have hnr : 0 ≤ (n : ℝ) ^ (-η * ((K : ℝ) + 1)) := rpow_nonneg hn0.le _
  rw [h2]
  calc (∑ j ∈ range s, P ^ (j + 1)) *
        (C ^ (K + 1) * (n : ℝ) ^ (-η * ((K : ℝ) + 1)) / ((K + 1).factorial : ℝ))
      ≤ (s * (n : ℝ) ^ s) *
        (C ^ (K + 1) * (n : ℝ) ^ (-η * ((K : ℝ) + 1)) / ((K + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((s : ℝ) * C ^ (K + 1) / ((K + 1).factorial : ℝ)) *
        ((n : ℝ) ^ s * (n : ℝ) ^ (-η * ((K : ℝ) + 1))) := by ring
    _ ≤ ((s : ℝ) * C ^ (K + 1) / ((K + 1).factorial : ℝ)) * ((n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [div_eq_mul_inv _ ((n : ℝ) ^ 2)]

/-! ### The three bad events -/

theorem prob_E1_le {c α e : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1)
    (hc : c ^ 2 * (8 + 2 / (1 - α)) ≤ 1) {n L : ℕ} (hnL : n ≤ L) (hv2 : 2 ≤ vv e n)
    (hv : vv e n < n / 4) :
    prob (Icc 1 L) (pw c α) (fun S => cnt (tri (uu e n) (vv e n) n) S ≤
        mu (pw c α) (tri (uu e n) (vv e n) n) / 2) ≤
      exp (-(c ^ 3 / 32 / 72 * (n : ℝ) ^ (e * (1 - α) + (1 - 2 * α)))) := by
  have hu : 1 ≤ uu e n := by unfold uu; omega
  have huv : uu e n ≤ vv e n := by unfold uu; omega
  have hU : Icc 1 n ⊆ Icc 1 L := Finset.Icc_subset_Icc le_rfl hnL
  refine (tri_lower_tail (Icc 1 L) hU hc0 hc1 hα0 hα1 hu huv hv hc).trans ?_
  apply exp_le_exp.mpr
  have := mu_lower hc0.le hα0 hα1 e n hv2 hv
  linarith

theorem prob_E2_le {c α : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hα : 0 ≤ α) {g u v n L : ℕ}
    (hu : 1 ≤ u) (hv : v < n / 4) (hnL : n ≤ L) (K k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ W ⊆ Icc 1 n, W.Nonempty → W.card ≤ 2 * g + 5 →
      lpexp (pw c α) (fam g u v n) W ≤ ρ)
    (hF : exp 2 * ∑ T ∈ (fam g u v n).image Prod.fst, ∏ x ∈ T, pw c α x ≤ ((k + 1 : ℕ) : ℝ)) :
    prob (Icc 1 L) (pw c α) (fun S => k * (2 * g + 5) * lBound K (2 * g + 5) (2 * g + 5) <
        (((fam g u v n).filter (fun q => q.1 ⊆ S)).image Prod.snd).card) ≤
      exp (-((k + 1 : ℕ) : ℝ)) +
        (∑ j ∈ range (2 * g + 5), (∑ x ∈ Icc 1 n, pw c α x) ^ (j + 1)) *
          (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  have hp := fun x => pw_bounds hc0.le hc1 hα x
  have hV : Icc 1 n ⊆ Icc 1 L := Finset.Icc_subset_Icc le_rfl hnL
  refine (prob_labels_large_le hp (fam g u v n) (Icc 1 n) hV (fam_sub hu hv) fam_nonempty
    fam_label_sub (2 * g + 5) fam_card_le K k ρ hρ0 hρ).trans ?_
  refine add_le_add ?_ le_rfl
  apply PliegoDens.pow_div_factorial_le_exp_neg _ _ _ hF
  exact Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))

theorem prob_E3_le {c α e : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (he1 : e ≤ 1) (hc : c * exp 2 / (1 - α) ≤ 1) {n L : ℕ} (hn : 1 ≤ n)
    (hnL : n ≤ L) :
    prob (Icc 1 L) (pw c α) (fun S => ⌊(n : ℝ) ^ (e * (1 - α))⌋₊ <
        ((Icc 1 (vv e n)).filter (fun x => x ∈ S)).card) ≤
      exp (-((n : ℝ) ^ (e * (1 - α)))) := by
  have hp := fun x => pw_bounds hc0.le hc1 hα0 x
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < 1 - α := by linarith
  have hvle : (vv e n : ℝ) ≤ (n : ℝ) ^ e := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
  have hvn : vv e n ≤ n := by
    have : (n : ℝ) ^ e ≤ (n : ℝ) := by
      calc (n : ℝ) ^ e ≤ (n : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hn1 he1
        _ = n := rpow_one _
    have : (vv e n : ℝ) ≤ n := hvle.trans this
    exact_mod_cast this
  refine (PliegoDens.prob_card_gt_le hp (vv e n)
    (Finset.Icc_subset_Icc le_rfl (hvn.trans hnL)) _).trans ?_
  have hμ0 : 0 ≤ ∑ x ∈ Icc 1 (vv e n), pw c α x := Finset.sum_nonneg (fun x _ => (hp x).1)
  have hμ : ∑ x ∈ Icc 1 (vv e n), pw c α x ≤ c * ((n : ℝ) ^ (e * (1 - α)) / (1 - α)) := by
    have h1 : ∑ x ∈ Icc 1 (vv e n), pw c α x =
        c * ∑ x ∈ Icc 1 (vv e n), ((x : ℕ) : ℝ) ^ (-α) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_Icc] at hx
      unfold pw
      rw [if_neg (by omega)]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    refine (PliegoAnalytic.sum_rpow_neg_le α hα0 hα1 (vv e n)).trans ?_
    apply div_le_div_of_nonneg_right _ hθ.le
    calc ((vv e n : ℕ) : ℝ) ^ (1 - α) ≤ ((n : ℝ) ^ e) ^ (1 - α) :=
          rpow_le_rpow (Nat.cast_nonneg _) hvle hθ.le
      _ = _ := by rw [← rpow_mul (Nat.cast_nonneg _)]
  have hX : 0 ≤ (n : ℝ) ^ (e * (1 - α)) := rpow_nonneg (Nat.cast_nonneg _) _
  have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ (e * (1 - α)))
  have hk1 : exp 2 * ∑ x ∈ Icc 1 (vv e n), pw c α x ≤
      ((⌊(n : ℝ) ^ (e * (1 - α))⌋₊ + 1 : ℕ) : ℝ) := by
    have h2 : exp 2 * (c * ((n : ℝ) ^ (e * (1 - α)) / (1 - α))) ≤ (n : ℝ) ^ (e * (1 - α)) := by
      calc exp 2 * (c * ((n : ℝ) ^ (e * (1 - α)) / (1 - α)))
          = (c * exp 2 / (1 - α)) * (n : ℝ) ^ (e * (1 - α)) := by ring
        _ ≤ 1 * (n : ℝ) ^ (e * (1 - α)) := mul_le_mul_of_nonneg_right hc hX
        _ = _ := one_mul _
    have h3 : exp 2 * ∑ x ∈ Icc 1 (vv e n), pw c α x ≤
        exp 2 * (c * ((n : ℝ) ^ (e * (1 - α)) / (1 - α))) :=
      mul_le_mul_of_nonneg_left hμ (exp_pos 2).le
    push_cast
    linarith
  refine (PliegoDens.pow_div_factorial_le_exp_neg _ hμ0 _ hk1).trans ?_
  apply exp_le_exp.mpr
  push_cast
  linarith

/-! ### The bad event and the finite-horizon core -/

/-- The union of the three bad events at `n`. -/
def badE (g K : ℕ) (c α e Q : ℝ) (n : ℕ) (S : Finset ℕ) : Prop :=
  cnt (tri (uu e n) (vv e n) n) S ≤ mu (pw c α) (tri (uu e n) (vv e n) n) / 2 ∨
  (⌊mu (pw c α) (tri (uu e n) (vv e n) n) / Q⌋₊ * (2 * g + 5) *
      lBound K (2 * g + 5) (2 * g + 5) <
    (((fam g (uu e n) (vv e n) n).filter (fun q => q.1 ⊆ S)).image Prod.snd).card) ∨
  ⌊(n : ℝ) ^ (e * (1 - α))⌋₊ < ((Icc 1 (vv e n)).filter (fun x => x ∈ S)).card


theorem finite_core (g : ℕ) (α e ε : ℝ) (hα0 : 1 / 2 < α) (hα1 : α < 1)
    (he0 : 0 < e) (he1 : e < 1) (heε : e ≤ ε) (hδ : 0 < e * (1 - α) + (1 - 2 * α))
    (η C : ℝ) (hη : 0 < η) (N0 : ℕ)
    (hLb : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ n : ℕ, N0 ≤ n →
      2 ≤ vv e n ∧ vv e n < n / 8 ∧
        ∀ W ⊆ Icc 1 n, W.Nonempty → W.card ≤ 2 * g + 5 →
          lpexp (pw c α) (fam g (uu e n) (vv e n) n) W ≤ C * (n : ℝ) ^ (-η))
    (KM : ℝ) (hKM : ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ u v n : ℕ, 1 ≤ u → v < n / 4 →
      ∑ T ∈ (fam g u v n).image Prod.fst, ∏ x ∈ T, pw c α x ≤
        c * KM * mu (pw c α) (tri u v n)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ N X : ℕ, ∀ L : ℕ, ∃ B : Finset ℕ,
      (∀ m, (reps m B).card ≤ g) ∧
      (∀ n, N ≤ n → n ≤ L → ∃ a₁ a₂ a₃ : ℕ, a₁ ∈ B ∧ a₂ ∈ B ∧ a₃ ∈ B ∧
        n = a₁ + a₂ + a₃ ∧ (a₃ : ℝ) ≤ (n : ℝ) ^ ε) ∧
      (∀ x, X ≤ x → x ≤ L → 1 ≤ x →
        c0 * (x : ℝ) ^ (1 - α) ≤ (((Icc 1 x).filter (fun y => y ∈ B)).card : ℝ)) := by
  have hα0' : 0 ≤ α := by linarith
  have hθ0 : 0 < 1 - α := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = e * (1 - α) + (1 - 2 * α) := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  obtain ⟨K, hK⟩ := exists_nat_ge ((((2 * g + 5 : ℕ) : ℝ) + 2) / η)
  have hKη : ((2 * g + 5 : ℕ) : ℝ) + 2 ≤ ((K : ℝ) + 1) * η := by
    rw [div_le_iff₀ hη] at hK; nlinarith
  have hlB : 1 ≤ lBound K (2 * g + 5) (2 * g + 5) := one_le_lBound _ _ _
  have hlBr : (1 : ℝ) ≤ (lBound K (2 * g + 5) (2 * g + 5) : ℝ) := by exact_mod_cast hlB
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
      Q = 4 * ((2 * g + 5 : ℕ) : ℝ) * (lBound K (2 * g + 5) (2 * g + 5) : ℝ) := ⟨_, rfl⟩
  have hs0 : (0 : ℝ) < ((2 * g + 5 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * g + 5 by omega)
  have hQ : 0 < Q := by
    rw [hQdef]; exact mul_pos (mul_pos (by norm_num) hs0) (by linarith)
  have hKM0 : 0 ≤ max KM 0 := le_max_right _ _
  have he2 : 0 < exp 2 := exp_pos 2
  obtain ⟨D0, hD0def⟩ : ∃ D0 : ℝ,
      D0 = 1 + (8 + 2 / (1 - α)) + max KM 0 * (exp 2 * Q) + exp 2 / (1 - α) := ⟨_, rfl⟩
  have hq1 : 0 ≤ 8 + 2 / (1 - α) := by positivity
  have hq2 : 0 ≤ max KM 0 * (exp 2 * Q) := mul_nonneg hKM0 (mul_nonneg he2.le hQ.le)
  have hq3 : 0 ≤ exp 2 / (1 - α) := div_nonneg he2.le hθ0.le
  have hD0 : 1 ≤ D0 := by rw [hD0def]; linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / D0 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact div_pos one_pos (by linarith)
  have hc1 : c ≤ 1 := by rw [hcdef]; exact (div_le_one (by linarith)).mpr hD0
  have hcX : ∀ X : ℝ, X ≤ D0 → c * X ≤ 1 := by
    intro X hX
    rw [hcdef, one_div, inv_mul_eq_div]
    exact (div_le_one (by linarith)).mpr hX
  have hcT : c ^ 2 * (8 + 2 / (1 - α)) ≤ 1 := by
    have h := hcX (8 + 2 / (1 - α)) (by rw [hD0def]; linarith)
    have : c ^ 2 ≤ c := by nlinarith
    nlinarith
  have hcM : c * (max KM 0 * (exp 2 * Q)) ≤ 1 := hcX _ (by rw [hD0def]; linarith)
  have hcE : c * exp 2 / (1 - α) ≤ 1 := by
    rw [mul_div_assoc]; exact hcX _ (by rw [hD0def]; linarith)
  have hc3 : 0 < c ^ 3 := pow_pos hc0 3
  obtain ⟨D1, hD1, hdec1⟩ := exp_decay (a := c ^ 3 / 32 / 72) (by positivity) hδ
  obtain ⟨D2, hD2, hdec2⟩ := exp_decay (a := c ^ 3 / 32 / Q) (by positivity) hδ
  obtain ⟨D4, hD4, hdec4⟩ := exp_decay (a := 1) (δ := e * (1 - α)) one_pos (by positivity)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hD3 : 0 ≤ ((2 * g + 5 : ℕ) : ℝ) * (max C 0) ^ (K + 1) / ((K + 1).factorial : ℝ) :=
    div_nonneg (mul_nonneg hs0.le (pow_nonneg hC0 _)) (Nat.cast_nonneg _)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = D1 + D2 +
      ((2 * g + 5 : ℕ) : ℝ) * (max C 0) ^ (K + 1) / ((K + 1).factorial : ℝ) + D4 := ⟨_, rfl⟩
  have hDnn : 0 ≤ D := by rw [hDdef]; linarith
  -- per-n bound
  have hpb : ∀ L n, N0 ≤ n → n ≤ L →
      prob (Icc 1 L) (pw c α) (badE g K c α e Q n) ≤ D / (n : ℝ) ^ 2 := by
    intro L n hn hnL
    obtain ⟨hv2, hv8, hlp⟩ := hLb c hc0 hc1 n hn
    have hv4 : vv e n < n / 4 := by omega
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hu1 : 1 ≤ uu e n := by unfold uu; omega
    have hp := fun x => pw_bounds hc0.le hc1 hα0' x
    have hμlow := mu_lower hc0.le hα0.le hα1 e n hv2 hv4
    rw [← hδdef] at hμlow
    unfold badE
    refine (prob_or3_le hp _ _ _).trans ?_
    have h1 := prob_E1_le hc0 hc1 hα0.le hα1 hcT hnL hv2 hv4
    rw [← hδdef] at h1
    have h1' : exp (-(c ^ 3 / 32 / 72 * (n : ℝ) ^ δ)) ≤ D1 / (n : ℝ) ^ 2 := hdec1 n hn1 _ le_rfl
    have hμ0 : 0 ≤ mu (pw c α) (tri (uu e n) (vv e n) n) :=
      le_trans (mul_nonneg (by positivity) (rpow_nonneg hn0.le _)) hμlow
    have hfl := Nat.lt_floor_add_one (mu (pw c α) (tri (uu e n) (vv e n) n) / Q)
    have hF : exp 2 * ∑ T ∈ (fam g (uu e n) (vv e n) n).image Prod.fst, ∏ x ∈ T, pw c α x ≤
        ((⌊mu (pw c α) (tri (uu e n) (vv e n) n) / Q⌋₊ + 1 : ℕ) : ℝ) := by
      have hb := hKM c hc0 hc1 (uu e n) (vv e n) n hu1 hv4
      have hb' : ∑ T ∈ (fam g (uu e n) (vv e n) n).image Prod.fst, ∏ x ∈ T, pw c α x ≤
          c * max KM 0 * mu (pw c α) (tri (uu e n) (vv e n) n) :=
        hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0.le) hμ0)
      have h3 : exp 2 * (c * max KM 0 * mu (pw c α) (tri (uu e n) (vv e n) n)) ≤
          mu (pw c α) (tri (uu e n) (vv e n) n) / Q := by
        rw [le_div_iff₀ hQ]
        calc exp 2 * (c * max KM 0 * mu (pw c α) (tri (uu e n) (vv e n) n)) * Q
            = (c * (max KM 0 * (exp 2 * Q))) * mu (pw c α) (tri (uu e n) (vv e n) n) := by ring
          _ ≤ 1 * mu (pw c α) (tri (uu e n) (vv e n) n) := mul_le_mul_of_nonneg_right hcM hμ0
          _ = _ := one_mul _
      have h4 := mul_le_mul_of_nonneg_left hb' he2.le
      push_cast
      linarith
    have hρ : ∀ W ⊆ Icc 1 n, W.Nonempty → W.card ≤ 2 * g + 5 →
        lpexp (pw c α) (fam g (uu e n) (vv e n) n) W ≤ max C 0 * (n : ℝ) ^ (-η) := by
      intro W hW hne hcard
      exact (hlp W hW hne hcard).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hn0.le _))
    have h2 := prob_E2_le hc0 hc1 hα0' hu1 hv4 hnL K _
      (mul_nonneg hC0 (rpow_nonneg hn0.le _)) hρ hF
    have hP : ∑ x ∈ Icc 1 n, pw c α x ≤ n := by
      have := Finset.sum_le_card_nsmul (Icc 1 n) (pw c α) 1 (fun x _ => (hp x).2)
      simpa using this
    have h2' := poly_term_le (2 * g + 5) K hC0 hKη n hn1 _
      (Finset.sum_nonneg (fun x _ => (hp x).1)) hP
    have h2'' : exp (-(((⌊mu (pw c α) (tri (uu e n) (vv e n) n) / Q⌋₊ + 1 : ℕ) : ℝ))) ≤
        D2 / (n : ℝ) ^ 2 := by
      apply hdec2 n hn1
      have : c ^ 3 / 32 * (n : ℝ) ^ δ / Q ≤ mu (pw c α) (tri (uu e n) (vv e n) n) / Q :=
        div_le_div_of_nonneg_right hμlow hQ.le
      have e1 : c ^ 3 / 32 / Q * (n : ℝ) ^ δ = c ^ 3 / 32 * (n : ℝ) ^ δ / Q := by ring
      rw [e1]
      push_cast
      linarith
    have h3 := prob_E3_le hc0 hc1 hα0' hα1 he1.le hcE hn1 hnL
    have h3' : exp (-((n : ℝ) ^ (e * (1 - α)))) ≤ D4 / (n : ℝ) ^ 2 :=
      hdec4 n hn1 _ (one_mul _).le
    have hsplit : D / (n : ℝ) ^ 2 = D1 / (n : ℝ) ^ 2 + D2 / (n : ℝ) ^ 2 +
        ((2 * g + 5 : ℕ) : ℝ) * (max C 0) ^ (K + 1) / ((K + 1).factorial : ℝ) / (n : ℝ) ^ 2 +
        D4 / (n : ℝ) ^ 2 := by
      rw [hDdef]; ring
    rw [hsplit]
    linarith
  -- choice of N
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * D)
  have hN1 : 1 ≤ N0 + 1 + M := by omega
  have hNr : 2 * D < ((N0 + 1 + M : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg N0 : (0 : ℝ) ≤ N0)]
  have hNpos : (0 : ℝ) < ((N0 + 1 + M : ℕ) : ℝ) := by exact_mod_cast hN1
  -- finite horizon
  have hfin : ∀ L : ℕ, ∃ S : Finset ℕ, S ⊆ Icc 1 L ∧
      ∀ n ∈ Icc (N0 + 1 + M) L, ¬ badE g K c α e Q n S := by
    intro L
    have hp := fun x => pw_bounds hc0.le hc1 hα0' x
    have hlt : prob (Icc 1 L) (pw c α)
        (fun S => ∃ n ∈ Icc (N0 + 1 + M) L, badE g K c α e Q n S) < 1 := by
      calc _ ≤ ∑ n ∈ Icc (N0 + 1 + M) L, prob (Icc 1 L) (pw c α) (badE g K c α e Q n) :=
            prob_exists_le hp _ _
        _ ≤ ∑ n ∈ Icc (N0 + 1 + M) L, D * ((n : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Finset.mem_Icc] at hn
            rw [← div_eq_mul_inv]
            exact hpb L n (by omega) hn.2
        _ = D * ∑ n ∈ Icc (N0 + 1 + M) L, ((n : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ D * (2 / ((N0 + 1 + M : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (PliegoSeries.sum_Icc_inv_sq_le _ L hN1) hDnn
        _ < 1 := by
            rw [mul_div_assoc', div_lt_one hNpos]; linarith
    obtain ⟨S, hSU, hS⟩ := PliegoGood.exists_not_of_prob_lt_one hp _ hlt
    exact ⟨S, hSU, fun n hn h => hS ⟨n, hn, h⟩⟩
  -- density constant
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = Real.sqrt (c ^ 3 / 128 * (2 : ℝ) ^ (-(1 + δ))) :=
    ⟨_, rfl⟩
  have hin : 0 < c ^ 3 / 128 * (2 : ℝ) ^ (-(1 + δ)) := by positivity
  have hc0pos : 0 < c0 := by rw [hc0def]; exact Real.sqrt_pos.mpr hin
  have hc0sq : c0 ^ 2 = c ^ 3 / 128 * (2 : ℝ) ^ (-(1 + δ)) := by
    rw [hc0def]; exact Real.sq_sqrt hin.le
  refine ⟨c0, hc0pos, N0 + 1 + M, 2 * (N0 + 1 + M) + 2, ?_⟩
  intro L
  obtain ⟨S, hSU, hS⟩ := hfin L
  have h0S : (0 : ℕ) ∉ S := fun h => by
    have := hSU h
    rw [Finset.mem_Icc] at this
    omega
  have hgood : ∀ n, N0 + 1 + M ≤ n → n ≤ L →
      mu (pw c α) (tri (uu e n) (vv e n) n) / 4 < cnt (tri (uu e n) (vv e n) n) (clean g S) ∧
      c ^ 3 / 32 * (n : ℝ) ^ δ ≤ mu (pw c α) (tri (uu e n) (vv e n) n) ∧
      ((Icc 1 (vv e n)).filter (fun x => x ∈ S)).card ≤ ⌊(n : ℝ) ^ (e * (1 - α))⌋₊ := by
    intro n hn hnL
    have hb := hS n (Finset.mem_Icc.mpr ⟨hn, hnL⟩)
    unfold badE at hb
    simp only [not_or, not_le, not_lt] at hb
    obtain ⟨hb1, hb2, hb3⟩ := hb
    obtain ⟨hv2, hv8, -⟩ := hLb c hc0 hc1 n (by omega)
    have hv4 : vv e n < n / 4 := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hμlow := mu_lower hc0.le hα0.le hα1 e n hv2 hv4
    rw [← hδdef] at hμlow
    refine ⟨?_, hμlow, hb3⟩
    have hμ0 : 0 ≤ mu (pw c α) (tri (uu e n) (vv e n) n) :=
      le_trans (mul_nonneg (by positivity) (rpow_nonneg hn0.le _)) hμlow
    have hcl := cnt_le_cnt_clean_add (g := g) (u := uu e n) (v := vv e n) (n := n) S h0S
    have hk0 := Nat.floor_le (div_nonneg hμ0 hQ.le)
    rw [le_div_iff₀ hQ] at hk0
    have hk : (⌊mu (pw c α) (tri (uu e n) (vv e n) n) / Q⌋₊ : ℝ) *
        (4 * ((2 * g + 5 : ℕ) : ℝ) * (lBound K (2 * g + 5) (2 * g + 5) : ℝ)) ≤
        mu (pw c α) (tri (uu e n) (vv e n) n) := by rw [← hQdef]; exact hk0
    have hcast : ((((fam g (uu e n) (vv e n) n).filter (fun q => q.1 ⊆ S)).image
        Prod.snd).card : ℝ) ≤ ((⌊mu (pw c α) (tri (uu e n) (vv e n) n) / Q⌋₊ * (2 * g + 5) *
          lBound K (2 * g + 5) (2 * g + 5) : ℕ) : ℝ) := by exact_mod_cast hb2
    push_cast at hcast hk
    linarith
  refine ⟨clean g S, fun m => card_reps_clean_le g S m, ?_, ?_⟩
  · intro n hn hnL
    obtain ⟨h1, h2, -⟩ := hgood n hn hnL
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 < cnt (tri (uu e n) (vv e n) n) (clean g S) := by
      have : 0 < c ^ 3 / 32 * (n : ℝ) ^ δ := mul_pos (by positivity) (rpow_pos_of_pos hn0 _)
      linarith
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, hle⟩ := PliegoGood.rep_of_cnt_pos hpos
    refine ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hsum, ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    calc (a₃ : ℝ) ≤ (vv e n : ℝ) := by exact_mod_cast hle
      _ ≤ (n : ℝ) ^ e := Nat.floor_le (rpow_nonneg hn0.le _)
      _ ≤ (n : ℝ) ^ ε := rpow_le_rpow_of_exponent_le hn1 heε
  · intro x hx hxL hx1
    have hB0 : (0 : ℕ) ∉ clean g S := fun h => h0S (clean_subset g S h)
    have hvmono : ∀ n ∈ Ioc (x / 2) x, vv e n ≤ vv e x := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      unfold vv
      apply Nat.floor_mono
      exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn.2) he0.le
    have hsum := PliegoDens.sum_cnt_le (uu e) (vv e) (x / 2) x (vv e x) hvmono (clean g S) hB0
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hlow : ∀ n ∈ Ioc (x / 2) x,
        c ^ 3 / 128 * ((x : ℝ) / 2) ^ δ ≤ cnt (tri (uu e n) (vv e n) n) (clean g S) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      obtain ⟨h1, h2, -⟩ := hgood n (by omega) (by omega)
      have hxn : (x : ℝ) / 2 ≤ n := by
        have : x ≤ 2 * n := by omega
        have : (x : ℝ) ≤ 2 * n := by exact_mod_cast this
        linarith
      have h3 : ((x : ℝ) / 2) ^ δ ≤ (n : ℝ) ^ δ := rpow_le_rpow (by positivity) hxn hδ.le
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ c ^ 3 / 128 by positivity)
      linarith
    have hcard : (x : ℝ) / 2 ≤ ((Ioc (x / 2) x).card : ℝ) := by
      rw [Nat.card_Ioc]
      have : x ≤ 2 * (x - x / 2) := by omega
      have : (x : ℝ) ≤ 2 * ((x - x / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hS1 : (x : ℝ) / 2 * (c ^ 3 / 128 * ((x : ℝ) / 2) ^ δ) ≤
        ∑ n ∈ Ioc (x / 2) x, cnt (tri (uu e n) (vv e n) n) (clean g S) := by
      calc _ ≤ ((Ioc (x / 2) x).card : ℝ) * (c ^ 3 / 128 * ((x : ℝ) / 2) ^ δ) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ∑ n ∈ Ioc (x / 2) x, c ^ 3 / 128 * ((x : ℝ) / 2) ^ δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hlow
    obtain ⟨-, -, h3⟩ := hgood x (by omega) hxL
    have hw : ((((Icc 1 (vv e x)).filter (fun y => y ∈ clean g S)).card : ℕ) : ℝ) ≤
        (x : ℝ) ^ (e * (1 - α)) := by
      have hsub : (Icc 1 (vv e x)).filter (fun y => y ∈ clean g S) ⊆
          (Icc 1 (vv e x)).filter (fun y => y ∈ S) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, clean_subset g S hy.2⟩
      have := Finset.card_le_card hsub
      calc ((((Icc 1 (vv e x)).filter (fun y => y ∈ clean g S)).card : ℕ) : ℝ)
          ≤ ((((Icc 1 (vv e x)).filter (fun y => y ∈ S)).card : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ ((⌊(x : ℝ) ^ (e * (1 - α))⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3
        _ ≤ _ := Nat.floor_le (rpow_nonneg hx0.le _)
    have hY : 0 < (x : ℝ) ^ (e * (1 - α)) := rpow_pos_of_pos hx0 _
    have hid : (x : ℝ) / 2 * (c ^ 3 / 128 * ((x : ℝ) / 2) ^ δ) =
        c0 ^ 2 * ((x : ℝ) ^ (1 - α)) ^ 2 * (x : ℝ) ^ (e * (1 - α)) := by
      rw [hc0sq]
      have e1 : (x : ℝ) / 2 * ((x : ℝ) / 2) ^ δ = ((x : ℝ) / 2) ^ (1 + δ) := by
        rw [rpow_add (by positivity), rpow_one]
      have e2 : ((x : ℝ) / 2) ^ (1 + δ) = (x : ℝ) ^ (1 + δ) * (2 : ℝ) ^ (-(1 + δ)) := by
        rw [div_rpow hx0.le (by norm_num), rpow_neg (by norm_num), div_eq_mul_inv]
      have e3 : (x : ℝ) ^ (1 + δ) = ((x : ℝ) ^ (1 - α)) ^ 2 * (x : ℝ) ^ (e * (1 - α)) := by
        rw [← rpow_natCast ((x : ℝ) ^ (1 - α)) 2, ← rpow_mul hx0.le, ← rpow_add hx0]
        congr 1
        rw [hδdef]; push_cast; ring
      calc (x : ℝ) / 2 * (c ^ 3 / 128 * ((x : ℝ) / 2) ^ δ)
          = c ^ 3 / 128 * ((x : ℝ) / 2 * ((x : ℝ) / 2) ^ δ) := by ring
        _ = _ := by rw [e1, e2, e3]; ring
    set b : ℝ := (((Icc 1 x).filter (fun y => y ∈ clean g S)).card : ℝ) with hbdef
    have hb0 : 0 ≤ b := Nat.cast_nonneg _
    have key : c0 ^ 2 * ((x : ℝ) ^ (1 - α)) ^ 2 * (x : ℝ) ^ (e * (1 - α)) ≤
        (x : ℝ) ^ (e * (1 - α)) * (b * b) := by
      rw [← hid]
      refine hS1.trans (hsum.trans ?_)
      have := mul_le_mul_of_nonneg_right hw (mul_self_nonneg b)
      calc _ = ((((Icc 1 (vv e x)).filter (fun y => y ∈ clean g S)).card : ℕ) : ℝ) * (b * b) := by
            rw [hbdef]; ring
        _ ≤ _ := this
    have key2 : (c0 * (x : ℝ) ^ (1 - α)) * (c0 * (x : ℝ) ^ (1 - α)) ≤ b * b := by
      have : (c0 * (x : ℝ) ^ (1 - α)) * (c0 * (x : ℝ) ^ (1 - α)) * (x : ℝ) ^ (e * (1 - α)) ≤
          b * b * (x : ℝ) ^ (e * (1 - α)) := by
        calc (c0 * (x : ℝ) ^ (1 - α)) * (c0 * (x : ℝ) ^ (1 - α)) * (x : ℝ) ^ (e * (1 - α))
            = c0 ^ 2 * ((x : ℝ) ^ (1 - α)) ^ 2 * (x : ℝ) ^ (e * (1 - α)) := by ring
          _ ≤ (x : ℝ) ^ (e * (1 - α)) * (b * b) := key
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hY
    by_contra hcon
    push Not at hcon
    have := mul_self_lt_mul_self hb0 hcon
    linarith

/-! ### The frozen statement from the two analytic bounds -/

theorem pliego_of_bounds
    (hL : ∀ g : ℕ, 2 ≤ g → ∀ e : ℝ, 1 / (g : ℝ) < e → e < 1 →
      ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∃ N0 : ℕ, ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ n : ℕ, N0 ≤ n →
        2 ≤ PliegoTriples.vv e n ∧ PliegoTriples.vv e n < n / 8 ∧
        ∀ W ⊆ Finset.Icc 1 n, W.Nonempty → W.card ≤ 2 * g + 5 →
          PliegoProb.lpexp (PliegoTriples.pw c ((g + 1) / (2 * g + 1)))
            (PliegoFn.fam g (PliegoTriples.uu e n) (PliegoTriples.vv e n) n) W ≤ C * (n : ℝ) ^ (-η))
    (hM : ∀ g : ℕ, 2 ≤ g → ∃ K : ℝ, ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ u v n : ℕ, 1 ≤ u → v < n / 4 →
      ∑ T ∈ (PliegoFn.fam g u v n).image Prod.fst, ∏ x ∈ T, PliegoTriples.pw c ((g + 1) / (2 * g + 1)) x ≤
        c * K * PliegoProb.mu (PliegoTriples.pw c ((g + 1) / (2 * g + 1)))
          (PliegoTriples.tri u v n)) :
    (by
    classical
    exact ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (g : ℕ), 1 < g → (1 : ℝ) / ε < (g : ℝ) →
      ∃ (A : Set ℕ) (c : ℝ) (N X : ℕ), 0 < c ∧
        (∀ m : ℕ, ((Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun x : ℕ × ℕ =>
            x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = m)).card ≤ g) ∧
        (∀ n : ℕ, N ≤ n → ∃ a₁ a₂ a₃ : ℕ, a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧
            n = a₁ + a₂ + a₃ ∧ (a₃ : ℝ) ≤ (n : ℝ) ^ ε) ∧
        (∀ x : ℕ, X ≤ x → 1 ≤ x →
            c * (x : ℝ) ^ ((g : ℝ) / (2 * (g : ℝ) + 1)) ≤
            (((Finset.Icc 1 x).filter (fun y : ℕ => y ∈ A)).card : ℝ))) := by
  intro ε hε0 hε1 g hg1 hgε
  have hg : 2 ≤ g := hg1
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgpos : (0 : ℝ) < g := by linarith
  have hD : (0 : ℝ) < 2 * (g : ℝ) + 1 := by linarith
  have hα0 : 1 / 2 < ((g : ℝ) + 1) / (2 * (g : ℝ) + 1) := by
    rw [lt_div_iff₀ hD]; linarith
  have hα1 : ((g : ℝ) + 1) / (2 * (g : ℝ) + 1) < 1 := by
    rw [div_lt_one hD]; linarith
  have hθα : (g : ℝ) / (2 * (g : ℝ) + 1) = 1 - ((g : ℝ) + 1) / (2 * (g : ℝ) + 1) := by
    field_simp; ring
  have hgε' : 1 / (g : ℝ) < ε := by
    rw [div_lt_iff₀ hε0] at hgε
    rw [div_lt_iff₀ hgpos]
    linarith [mul_comm (g : ℝ) ε]
  have hg2 : 1 / (g : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hgr
  have hg0 : 0 < 1 / (g : ℝ) := div_pos one_pos hgpos
  have he1 : 1 / (g : ℝ) < (1 / (g : ℝ) + ε) / 2 := by linarith
  have he2 : (1 / (g : ℝ) + ε) / 2 < 1 := by linarith
  have heε : (1 / (g : ℝ) + ε) / 2 ≤ ε := by linarith
  have he0 : 0 < (1 / (g : ℝ) + ε) / 2 := by linarith
  have hδ : 0 < (1 / (g : ℝ) + ε) / 2 * (1 - ((g : ℝ) + 1) / (2 * (g : ℝ) + 1)) +
      (1 - 2 * (((g : ℝ) + 1) / (2 * (g : ℝ) + 1))) := by
    have hkey : ∀ e : ℝ, e * (1 - ((g : ℝ) + 1) / (2 * (g : ℝ) + 1)) +
        (1 - 2 * (((g : ℝ) + 1) / (2 * (g : ℝ) + 1))) = (e * g - 1) / (2 * (g : ℝ) + 1) := by
      intro e; field_simp; ring
    rw [hkey]
    apply div_pos _ hD
    have := (div_lt_iff₀ hgpos).mp he1
    linarith
  obtain ⟨η, hη, C, N0, hLb⟩ := hL g hg _ he1 he2
  obtain ⟨KM, hKM⟩ := hM g hg
  obtain ⟨c0, hc0, N, X, hB⟩ := finite_core g _ _ ε hα0 hα1 he0 he2 heε hδ η C hη N0 hLb KM hKM
  choose B hB1 hB2 hB3 using hB
  obtain ⟨A, h1, h2, h3⟩ := PliegoAssembly.assemble ε ((g : ℝ) / (2 * (g : ℝ) + 1)) g c0 hc0 N X B
    (fun L m => hB1 L m) (fun L n hn hnL => hB2 L n hn hnL)
    (fun L x hx hxL hx1 => by rw [hθα]; exact hB3 L x hx hxL hx1)
  exact ⟨A, c0, N, X, hc0, fun m => h1 m _, h2, fun x hx hx1 => h3 x hx hx1 _⟩

end PliegoFinal
