import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyTypeIExt2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SelbergStripBound

/-!
# Selberg Strip Upper Bound for `boxRoughCount`

Proves the Selberg `Lambda^2` strip upper bound on `[X^(1/2 - delta), sqrt X]` for
`boxRoughCount X z₀` via coprime-filtered Selberg weights and
`boxRoughCount_coprime_typeI_extended` up to `D <= floor(X^(51/100))`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section CoprimeLossHelpers

/-- One-dimensional weighted sum over `m ∈ oddSqfModuli D` of
    `(rho m / m) * ∑_{r ∈ m.primeFactors, z₀ <= r} 1 / r`. -/
lemma sum_oddSqf_rho_div_mul_large_pf_le {D z₀ : ℕ} (hD : 1 ≤ D) (hz₀ : 1 ≤ z₀) :
    (∑ m ∈ oddSqfModuli D, ((rho m : ℝ) / (m : ℝ)) *
      ∑ r ∈ m.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ)) ≤
    12 * (Real.log (D : ℝ) + 1) ^ 2 / (z₀ : ℝ) := by
  have hlog_ge1 : 1 ≤ Real.log (D : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ (D : ℝ))]
  -- Swap `∑ m ∈ oddSqfModuli D` and `∑ r ∈ (Finset.Icc z₀ D).filter Nat.Prime`
  have hswap : (∑ m ∈ oddSqfModuli D, ((rho m : ℝ) / (m : ℝ)) *
        ∑ r ∈ m.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ)) =
      ∑ r ∈ (Finset.Icc z₀ D).filter Nat.Prime,
        ((1 : ℝ) / (r : ℝ)) *
          ∑ m ∈ (oddSqfModuli D).filter (fun m => r ∣ m), (rho m : ℝ) / (m : ℝ) := by
    have h1 : ∀ m ∈ oddSqfModuli D,
        ((rho m : ℝ) / (m : ℝ)) *
          (∑ r ∈ m.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ)) =
        ∑ r ∈ (Finset.Icc z₀ D).filter Nat.Prime,
          if r ∣ m then ((1 : ℝ) / (r : ℝ)) * ((rho m : ℝ) / (m : ℝ)) else 0 := by
      intro m hm
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hset : m.primeFactors.filter (fun r => z₀ ≤ r) =
          ((Finset.Icc z₀ D).filter Nat.Prime).filter (fun r => r ∣ m) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hr_pr, hrm, _⟩, hrz⟩
          exact ⟨⟨⟨hrz, (Nat.le_of_dvd (by omega) hrm).trans hm.1.2⟩, hr_pr⟩, hrm⟩
        · rintro ⟨⟨⟨hrz, _⟩, hr_pr⟩, hrm⟩
          exact ⟨⟨hr_pr, hrm, by omega⟩, hrz⟩
      rw [hset]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  have hper_r : ∀ r ∈ (Finset.Icc z₀ D).filter Nat.Prime,
      ((1 : ℝ) / (r : ℝ)) *
        (∑ m ∈ (oddSqfModuli D).filter (fun m => r ∣ m), (rho m : ℝ) / (m : ℝ)) ≤
      (6 * (Real.log (D : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
    intro r hr
    have hr1 := Finset.mem_filter.mp hr
    have hrI := Finset.mem_Icc.mp hr1.1
    have hr_pr : Nat.Prime r := hr1.2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
    have hsub : (oddSqfModuli D).filter (fun m => r ∣ m) ⊆
        ((oddSqfModuli D).filter (fun m' => Nat.Coprime r m')).image (fun m' => r * m') := by
      intro m hm
      have hm1 := Finset.mem_filter.mp hm
      have hmm := hm1.1
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hmm
      rcases hm1.2 with ⟨m', rfl⟩
      refine Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
        have hm'1 : 1 ≤ m' := by
          by_contra h0
          have hm'0 : m' = 0 := by omega
          subst hm'0; simp at hmm
        have hm'D : m' ≤ D := (Nat.le_mul_of_pos_left m' hr_pr.pos).trans hmm.1.2
        have hm'_odd : Odd m' := by
          rcases Nat.even_or_odd m' with ⟨t, ht⟩ | ho
          · exfalso
            have h2m : 2 ∣ r * m' := dvd_mul_of_dvd_right ⟨t, by omega⟩ r
            rcases hmm.2.1 with ⟨s, hs⟩; rcases h2m with ⟨c, hc⟩; omega
          · exact ho
        exact ⟨⟨hm'1, hm'D⟩, hm'_odd, hmm.2.2.squarefree_of_dvd (dvd_mul_left m' r)⟩
      · exact Nat.coprime_of_squarefree_mul hmm.2.2
    have hinj : Set.InjOn (fun m' => r * m')
        (↑((oddSqfModuli D).filter (fun m' => Nat.Coprime r m')) : Set ℕ) :=
      fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hr_pr.pos h
    have hrho_r_le : (rho r : ℝ) ≤ 2 := by
      exact_mod_cast rho_prime_le_two hr_pr
    have hinner : (∑ m ∈ (oddSqfModuli D).filter (fun m => r ∣ m), (rho m : ℝ) / (m : ℝ)) ≤
        (2 / (r : ℝ)) * (3 * (Real.log (D : ℝ) + 1) ^ 2) := by
      calc _ ≤ ∑ m ∈ ((oddSqfModuli D).filter (fun m' => Nat.Coprime r m')).image
                (fun m' => r * m'), (rho m : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ m' ∈ (oddSqfModuli D).filter (fun m' => Nat.Coprime r m'),
              (rho (r * m') : ℝ) / ((r * m' : ℕ) : ℝ) :=
              Finset.sum_image (fun x hx y hy h => hinj hx hy h)
        _ = ((rho r : ℝ) / (r : ℝ)) *
              ∑ m' ∈ (oddSqfModuli D).filter (fun m' => Nat.Coprime r m'),
                (rho m' : ℝ) / (m' : ℝ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro m' hm'
              have hcop := (Finset.mem_filter.mp hm').2
              rw [rho_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul]; ring
        _ ≤ (2 / (r : ℝ)) * ∑ m' ∈ oddSqfModuli D, (rho m' : ℝ) / (m' : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_right hrho_r_le hr_pos.le)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity))
                (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ ≤ (2 / (r : ℝ)) * (3 * (Real.log (D : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left
                ((sum_rho_div_oddSqf_le hD).trans (by nlinarith [sq_nonneg (Real.log (D : ℝ) + 1)]))
                (by positivity)
    calc ((1 : ℝ) / (r : ℝ)) *
          (∑ m ∈ (oddSqfModuli D).filter (fun m => r ∣ m), (rho m : ℝ) / (m : ℝ))
        ≤ ((1 : ℝ) / (r : ℝ)) * ((2 / (r : ℝ)) * (3 * (Real.log (D : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (6 * (Real.log (D : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by ring
  calc _ ≤ ∑ r ∈ (Finset.Icc z₀ D).filter Nat.Prime,
          (6 * (Real.log (D : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((r : ℝ) ^ 2)) :=
        Finset.sum_le_sum hper_r
    _ = (6 * (Real.log (D : ℝ) + 1) ^ 2) *
          ∑ r ∈ (Finset.Icc z₀ D).filter Nat.Prime, (1 : ℝ) / ((r : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (6 * (Real.log (D : ℝ) + 1) ^ 2) *
          ∑ r ∈ Finset.Icc z₀ D, (1 : ℝ) / ((r : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ (6 * (Real.log (D : ℝ) + 1) ^ 2) * (2 / (z₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hz₀) (by positivity)
    _ = 12 * (Real.log (D : ℝ) + 1) ^ 2 / (z₀ : ℝ) := by ring

set_option maxHeartbeats 600000 in
/-- Coprime-loss sum over `(d₁, d₂) ∈ (selbergSupport D_s)^2`:
    `∑ d₁, d₂, (rho (lcm d₁ d₂) / lcm d₁ d₂) * |{b ∈ boxRoughs X z₀ : ¬ Coprime b (lcm d₁ d₂)}|
      <= 432 * (log D_s + 1)^6 * (boxP2 X / z₀)`. -/
lemma sum_selberg_noncoprime_rough_le {X z₀ D_s : ℕ}
    (hX : 100000 ≤ X) (hDs : 1 ≤ D_s) (hz₀ : 1 ≤ z₀) :
    (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
      ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
        (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) ≤
    432 * (Real.log (D_s : ℝ) + 1) ^ 6 * ((boxP2 X : ℝ) / (z₀ : ℝ)) := by
  have hlog_ge1 : 1 ≤ Real.log (D_s : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hDs : (1 : ℝ) ≤ (D_s : ℝ))]
  -- Step 1: For each pair `(d₁, d₂)`, bound the non-coprime card by large prime factors of `d₁` and `d₂`
  have hcard_le : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
      (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ) ≤
      (boxP2 X : ℝ) *
        ((∑ r ∈ d₁.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ)) +
         (∑ r ∈ d₂.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ))) := by
    intro d₁ hd₁ d₂ hd₂
    have hd1_m := mem_selbergSupport_iff.mp hd₁
    have hd2_m := mem_selbergSupport_iff.mp hd₂
    have hsub : (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂)) ⊆
        (d₁.primeFactors.filter (fun r => z₀ ≤ r)).biUnion (fun r =>
          (boxRoughs X z₀).filter (fun b => r ∣ b)) ∪
        (d₂.primeFactors.filter (fun r => z₀ ≤ r)).biUnion (fun r =>
          (boxRoughs X z₀).filter (fun b => r ∣ b)) := by
      intro b hb
      have hb1 := Finset.mem_filter.mp hb
      have hbr := mem_boxRoughs_iff.mp hb1.1
      set g := Nat.gcd b (Nat.lcm d₁ d₂)
      have hg_ne1 : g ≠ 1 := hb1.2
      set r := g.minFac
      have hr_pr : Nat.Prime r := Nat.minFac_prime hg_ne1
      have hr_dvd_g : r ∣ g := Nat.minFac_dvd g
      have hr_b : r ∣ b := dvd_trans hr_dvd_g (Nat.gcd_dvd_left _ _)
      have hr_lcm : r ∣ Nat.lcm d₁ d₂ := dvd_trans hr_dvd_g (Nat.gcd_dvd_right _ _)
      have hrz : z₀ ≤ r := by
        by_contra hlt
        exact hbr.2 r hr_pr (by omega) hr_b
      have hr_mul : r ∣ d₁ * d₂ := dvd_trans hr_lcm (Nat.lcm_dvd_mul d₁ d₂)
      rcases hr_pr.dvd_mul.mp hr_mul with hr1 | hr2
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨hb1.1, hr_b⟩⟩)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_pr, hr1, by omega⟩, hrz⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_filter.mpr ⟨hb1.1, hr_b⟩⟩)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_pr, hr2, by omega⟩, hrz⟩
    have hc_le : ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card ≤
        (∑ r ∈ d₁.primeFactors.filter (fun r => z₀ ≤ r),
          ((boxRoughs X z₀).filter (fun b => r ∣ b)).card) +
        (∑ r ∈ d₂.primeFactors.filter (fun r => z₀ ≤ r),
          ((boxRoughs X z₀).filter (fun b => r ∣ b)).card) := by
      calc _ ≤ ((d₁.primeFactors.filter (fun r => z₀ ≤ r)).biUnion (fun r =>
              (boxRoughs X z₀).filter (fun b => r ∣ b)) ∪
            (d₂.primeFactors.filter (fun r => z₀ ≤ r)).biUnion (fun r =>
              (boxRoughs X z₀).filter (fun b => r ∣ b))).card := Finset.card_le_card hsub
        _ ≤ ((d₁.primeFactors.filter (fun r => z₀ ≤ r)).biUnion (fun r =>
              (boxRoughs X z₀).filter (fun b => r ∣ b))).card +
            ((d₂.primeFactors.filter (fun r => z₀ ≤ r)).biUnion (fun r =>
              (boxRoughs X z₀).filter (fun b => r ∣ b))).card := Finset.card_union_le _ _
        _ ≤ _ := add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    have hcr : (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ) ≤
        (∑ r ∈ d₁.primeFactors.filter (fun r => z₀ ≤ r),
          (((boxRoughs X z₀).filter (fun b => r ∣ b)).card : ℝ)) +
        (∑ r ∈ d₂.primeFactors.filter (fun r => z₀ ≤ r),
          (((boxRoughs X z₀).filter (fun b => r ∣ b)).card : ℝ)) := by
      exact_mod_cast hc_le
    have hbd_pf : ∀ d : ℕ,
        (∑ r ∈ d.primeFactors.filter (fun r => z₀ ≤ r),
          (((boxRoughs X z₀).filter (fun b => r ∣ b)).card : ℝ)) ≤
        (boxP2 X : ℝ) * ∑ r ∈ d.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ) := by
      intro d
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r hr
      have hr_pr : Nat.Prime r := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1
      have hc := card_boxRoughs_dvd_le hX hr_pr.one_le (z₀ := z₀)
      have h1 : (((boxRoughs X z₀).filter (fun b => r ∣ b)).card : ℝ) ≤ ((boxP2 X / r : ℕ) : ℝ) := by
        exact_mod_cast hc
      have h2 : ((boxP2 X / r : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (r : ℝ) := Nat.cast_div_le
      rw [mul_one_div]; exact h1.trans h2
    linarith [hcr, hbd_pf d₁, hbd_pf d₂]
  -- Step 2: By symmetry of `(d₁, d₂)`, reduce to `2 * boxP2 X * ∑ d₁, d₂, (rho (lcm d₁ d₂) / lcm d₁ d₂) * f d₁`
  set f : ℕ → ℝ := fun d => ∑ r ∈ d.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ)
  have hf_nn : ∀ d, 0 ≤ f d := fun d => Finset.sum_nonneg (fun _ _ => by positivity)
  have hsym : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
          (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) ≤
      2 * (boxP2 X : ℝ) *
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₁ := by
    have h1 : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) ≤
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            ((boxP2 X : ℝ) * (f d₁ + f d₂)) :=
      Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ =>
        mul_le_mul_of_nonneg_left (hcard_le d₁ hd₁ d₂ hd₂) (by positivity)))
    have h2 : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            ((boxP2 X : ℝ) * (f d₁ + f d₂))) =
        (boxP2 X : ℝ) *
          ((∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₁) +
           (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₂)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro d₂ _; ring
    have h3 : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₂) =
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₁ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₂ _
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Nat.lcm_comm]
    rw [h2, h3] at h1
    linarith
  -- Step 3: Inject `(d₁, d₂) ↦ (g, a₁, a₂) = (gcd d₁ d₂, d₁/g, d₂/g)` into `(oddSqfModuli D_s)^3`
  have htriple : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₁) ≤
      2 * (∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)) ^ 2 *
        (∑ m ∈ oddSqfModuli D_s, ((rho m : ℝ) / (m : ℝ)) * f m) := by
    let φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
      (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    have hinj : Set.InjOn φ (↑(selbergSupport D_s ×ˢ selbergSupport D_s) : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ h
      simp only [φ, Prod.mk.injEq] at h
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
          _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := by rw [h.2.1, h.1]
          _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
      have h2 : p₁.2 = p₂.2 := by
        calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
          _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := by rw [h.2.2, h.1]
          _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
      exact Prod.ext h1 h2
    have hsub : (selbergSupport D_s ×ˢ selbergSupport D_s).image φ ⊆
        oddSqfModuli D_s ×ˢ (oddSqfModuli D_s ×ˢ oddSqfModuli D_s) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨d₁, d₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
      have hd1_m := mem_selbergSupport_iff.mp hd₁
      have hd2_m := mem_selbergSupport_iff.mp hd₂
      set g := Nat.gcd d₁ d₂
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ (by omega)
      have hg_dvd1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
      have hg_dvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
      have hmem_div : ∀ d : ℕ, 1 ≤ d → d ≤ D_s → Odd d → Squarefree d → g ∣ d →
          d / g ∈ oddSqfModuli D_s := by
        intro d hd1 hdD hodd hsqf hgd
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
        have hq1 : 1 ≤ d / g := (Nat.le_div_iff_mul_le hg1).mpr (by simpa using Nat.le_of_dvd (by omega) hgd)
        have hqD : d / g ≤ D_s := (Nat.div_le_self d g).trans hdD
        have hq_odd : Odd (d / g) := by
          rcases Nat.even_or_odd (d / g) with ⟨r, hr⟩ | ho
          · exfalso
            have h2q : 2 ∣ d / g := ⟨r, by omega⟩
            have h2d : 2 ∣ d := dvd_trans h2q (Nat.div_dvd_of_dvd hgd)
            rcases hodd with ⟨t, ht⟩; rcases h2d with ⟨c, hc⟩; omega
          · exact ho
        exact ⟨⟨hq1, hqD⟩, hq_odd, hsqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hgd)⟩
      have hg_mem : g ∈ oddSqfModuli D_s := by
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
        have hgD : g ≤ D_s := (Nat.le_of_dvd (by omega) hg_dvd1).trans hd1_m.2.1
        have hg_odd : Odd g := by
          rcases Nat.even_or_odd g with ⟨r, hr⟩ | ho
          · exfalso
            have h2d : 2 ∣ d₁ := dvd_trans ⟨r, by omega⟩ hg_dvd1
            rcases hd1_m.2.2.1 with ⟨t, ht⟩; rcases h2d with ⟨c, hc⟩; omega
          · exact ho
        exact ⟨⟨hg1, hgD⟩, hg_odd, hd1_m.2.2.2.1.squarefree_of_dvd hg_dvd1⟩
      exact Finset.mem_product.mpr ⟨hg_mem, Finset.mem_product.mpr
        ⟨hmem_div d₁ hd1_m.1 hd1_m.2.1 hd1_m.2.2.1 hd1_m.2.2.2.1 hg_dvd1,
         hmem_div d₂ hd2_m.1 hd2_m.2.1 hd2_m.2.2.1 hd2_m.2.2.2.1 hg_dvd2⟩⟩
    -- Define `F (g, a₁, a₂) = (rho g / g) * (rho a₁ / a₁) * (rho a₂ / a₂) * (f g + f a₁)`
    let F : ℕ × ℕ × ℕ → ℝ := fun t =>
      ((rho t.1 : ℝ) / (t.1 : ℝ)) * ((rho t.2.1 : ℝ) / (t.2.1 : ℝ)) *
        ((rho t.2.2 : ℝ) / (t.2.2 : ℝ)) * (f t.1 + f t.2.1)
    have hF_nn : ∀ t, 0 ≤ F t := fun t => by dsimp only [F]; have := hf_nn t.1; have := hf_nn t.2.1; positivity
    have hpt_le : ∀ p ∈ selbergSupport D_s ×ˢ selbergSupport D_s,
        ((rho (Nat.lcm p.1 p.2) : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * f p.1 ≤ F (φ p) := by
      intro ⟨d₁, d₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
      have hd1_m := mem_selbergSupport_iff.mp hd₁
      have hd2_m := mem_selbergSupport_iff.mp hd₂
      set g := Nat.gcd d₁ d₂
      set a₁ := d₁ / g
      set a₂ := d₂ / g
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
      have hd1_eq : g * a₁ = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
      have hd2_eq : g * a₂ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
      have hlcm_eq : Nat.lcm d₁ d₂ = g * a₁ * a₂ := by
        have hgl := Nat.gcd_mul_lcm d₁ d₂
        have h1 : g * (g * a₁ * a₂) = g * Nat.lcm d₁ d₂ := by
          calc g * (g * a₁ * a₂) = (g * a₁) * (g * a₂) := by ring
            _ = d₁ * d₂ := by rw [hd1_eq, hd2_eq]
            _ = g * Nat.lcm d₁ d₂ := hgl.symm
        exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
      have hcop_g_a1 : Nat.Coprime g a₁ :=
        Nat.coprime_of_squarefree_mul (hd1_eq.symm ▸ hd1_m.2.2.2.1)
      have hcop_g_a2 : Nat.Coprime g a₂ :=
        Nat.coprime_of_squarefree_mul (hd2_eq.symm ▸ hd2_m.2.2.2.1)
      have hcop_a1_a2 : Nat.Coprime a₁ a₂ := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcop_ga1_a2 : Nat.Coprime (g * a₁) a₂ := hcop_g_a2.mul_left hcop_a1_a2
      have hrho_lcm : (rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
          ((rho g : ℝ) / (g : ℝ)) * ((rho a₁ : ℝ) / (a₁ : ℝ)) * ((rho a₂ : ℝ) / (a₂ : ℝ)) := by
        rw [hlcm_eq, rho_mul_of_coprime hcop_ga1_a2, rho_mul_of_coprime hcop_g_a1]
        push_cast; ring
      have hf_d1 : f d₁ ≤ f g + f a₁ := by
        dsimp only [f]
        have hpf : d₁.primeFactors ⊆ g.primeFactors ∪ a₁.primeFactors := by
          intro r hr
          have hr' := Nat.mem_primeFactors.mp hr
          rw [← hd1_eq] at hr'
          rcases hr'.1.dvd_mul.mp hr'.2.1 with hrg | hra
          · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hr'.1, hrg, by omega⟩)
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hr'.1, hra, by
              intro h0; rw [h0, mul_zero] at hd1_eq; omega⟩)
        have hsub_f : d₁.primeFactors.filter (fun r => z₀ ≤ r) ⊆
            g.primeFactors.filter (fun r => z₀ ≤ r) ∪ a₁.primeFactors.filter (fun r => z₀ ≤ r) := by
          intro r hr
          have hr1 := Finset.mem_filter.mp hr
          rcases Finset.mem_union.mp (hpf hr1.1) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hr1.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hr1.2⟩)
        calc _ ≤ ∑ r ∈ g.primeFactors.filter (fun r => z₀ ≤ r) ∪
                  a₁.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_f (fun _ _ _ => by positivity)
          _ ≤ _ := by
              have h1 := Finset.sum_union_inter
                (s₁ := g.primeFactors.filter (fun r => z₀ ≤ r))
                (s₂ := a₁.primeFactors.filter (fun r => z₀ ≤ r))
                (f := fun r : ℕ => (1 : ℝ) / (r : ℝ))
              have h2 : 0 ≤ ∑ r ∈ g.primeFactors.filter (fun r => z₀ ≤ r) ∩
                  a₁.primeFactors.filter (fun r => z₀ ≤ r), (1 : ℝ) / (r : ℝ) :=
                Finset.sum_nonneg (fun _ _ => by positivity)
              linarith
      dsimp only [F, φ]
      rw [hrho_lcm]
      exact mul_le_mul_of_nonneg_left hf_d1 (by positivity)
    have hsum_F : (∑ t ∈ oddSqfModuli D_s ×ˢ (oddSqfModuli D_s ×ˢ oddSqfModuli D_s), F t) =
        2 * (∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)) ^ 2 *
          (∑ m ∈ oddSqfModuli D_s, ((rho m : ℝ) / (m : ℝ)) * f m) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      dsimp only [F]
      set S0 := ∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)
      set S1 := ∑ m ∈ oddSqfModuli D_s, ((rho m : ℝ) / (m : ℝ)) * f m
      have h1 : ∀ g ∈ oddSqfModuli D_s,
          (∑ a₁ ∈ oddSqfModuli D_s, ∑ a₂ ∈ oddSqfModuli D_s,
            ((rho g : ℝ) / (g : ℝ)) * ((rho a₁ : ℝ) / (a₁ : ℝ)) *
              ((rho a₂ : ℝ) / (a₂ : ℝ)) * (f g + f a₁)) =
          ((rho g : ℝ) / (g : ℝ)) * f g * S0 * S0 +
          ((rho g : ℝ) / (g : ℝ)) * S1 * S0 := by
        intro g _
        have hinner : ∀ a₁ ∈ oddSqfModuli D_s,
            (∑ a₂ ∈ oddSqfModuli D_s,
              ((rho g : ℝ) / (g : ℝ)) * ((rho a₁ : ℝ) / (a₁ : ℝ)) *
                ((rho a₂ : ℝ) / (a₂ : ℝ)) * (f g + f a₁)) =
            (((rho g : ℝ) / (g : ℝ)) * f g * ((rho a₁ : ℝ) / (a₁ : ℝ)) +
             ((rho g : ℝ) / (g : ℝ)) * (((rho a₁ : ℝ) / (a₁ : ℝ)) * f a₁)) * S0 := by
          intro a₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a₂ _; ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have hA : (∑ g ∈ oddSqfModuli D_s, ((rho g : ℝ) / (g : ℝ)) * f g * S0 * S0) = S1 * S0 * S0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hB : (∑ g ∈ oddSqfModuli D_s, ((rho g : ℝ) / (g : ℝ)) * S1 * S0) = S0 * S1 * S0 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
      rw [hA, hB]; ring
    calc (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * f d₁)
        = ∑ p ∈ selbergSupport D_s ×ˢ selbergSupport D_s,
            ((rho (Nat.lcm p.1 p.2) : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * f p.1 :=
          (Finset.sum_product _ _ (fun p : ℕ × ℕ =>
            ((rho (Nat.lcm p.1 p.2) : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)) * f p.1)).symm
      _ ≤ ∑ p ∈ selbergSupport D_s ×ˢ selbergSupport D_s, F (φ p) := Finset.sum_le_sum hpt_le
      _ = ∑ t ∈ (selbergSupport D_s ×ˢ selbergSupport D_s).image φ, F t :=
          (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ t ∈ oddSqfModuli D_s ×ˢ (oddSqfModuli D_s ×ˢ oddSqfModuli D_s), F t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hF_nn t)
      _ = 2 * (∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)) ^ 2 *
            (∑ m ∈ oddSqfModuli D_s, ((rho m : ℝ) / (m : ℝ)) * f m) := hsum_F
  -- Step 4: Plug in `sum_rho_div_oddSqf_le` and `sum_oddSqf_rho_div_mul_large_pf_le`
  have hS0 : (∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)) ≤
      3 * (Real.log (D_s : ℝ) + 1) ^ 2 :=
    (sum_rho_div_oddSqf_le hDs).trans (by nlinarith [sq_nonneg (Real.log (D_s : ℝ) + 1)])
  have hS1 := sum_oddSqf_rho_div_mul_large_pf_le hDs hz₀
  have hS0_sq : (∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)) ^ 2 ≤
      (3 * (Real.log (D_s : ℝ) + 1) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hS0 2
  have hprod : 2 * (∑ m ∈ oddSqfModuli D_s, (rho m : ℝ) / (m : ℝ)) ^ 2 *
        (∑ m ∈ oddSqfModuli D_s, ((rho m : ℝ) / (m : ℝ)) * f m) ≤
      2 * (3 * (Real.log (D_s : ℝ) + 1) ^ 2) ^ 2 *
        (12 * (Real.log (D_s : ℝ) + 1) ^ 2 / (z₀ : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hS0_sq (by norm_num)) hS1
      (Finset.sum_nonneg (fun m _ => mul_nonneg (by positivity) (hf_nn m))) (by positivity)
  calc _ ≤ 2 * (boxP2 X : ℝ) *
          (2 * (3 * (Real.log (D_s : ℝ) + 1) ^ 2) ^ 2 *
            (12 * (Real.log (D_s : ℝ) + 1) ^ 2 / (z₀ : ℝ))) :=
        hsym.trans (mul_le_mul_of_nonneg_left (htriple.trans hprod) (by positivity))
    _ = 432 * (Real.log (D_s : ℝ) + 1) ^ 6 * ((boxP2 X : ℝ) / (z₀ : ℝ)) := by ring

end CoprimeLossHelpers

section RoughStripBound

set_option maxHeartbeats 800000 in
/-- Coprime-filtered Selberg `Lambda^2` upper bound split on a prime strip `[A, B]`
    for `boxRoughCount X z₀`. -/
lemma strip_selberg_rough_coprime_split {X z₀ D_s A B : ℕ}
    (hP1_pos : 1 ≤ boxP1 X) (hDs_pos : 1 ≤ D_s) (hDs_lt_A : D_s < A) (hP2_lt_A : boxP2 X < A) :
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime,
      ∑ m ∈ roughSet (X / p) p, (boxRoughCount X z₀ (p * m) : ℝ)) ≤
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, ((rho p : ℝ) / (p : ℝ))) *
      ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (1 / selbergSumG D_s) +
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, ((rho p : ℝ) / (p : ℝ))) * (boxK X : ℝ) *
      (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
          (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) +
    ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
      ∑ p ∈ (Finset.Icc A B).filter Nat.Prime,
        |(copRoughCount X z₀ (p * Nat.lcm d₁ d₂) : ℝ) -
          ((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * (boxK X : ℝ) *
            (((boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * Nat.lcm d₁ d₂))).card : ℝ)| := by
  set P_strip := (Finset.Icc A B).filter Nat.Prime
  -- Step 1: Pointwise coprime-filtered Selberg upper bound for each `p ∈ P_strip`
  have hper_p : ∀ p ∈ P_strip,
      (∑ m ∈ roughSet (X / p) p, (boxRoughCount X z₀ (p * m) : ℝ)) ≤
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        selbergLam D_s d₁ * selbergLam D_s d₂ *
          (copRoughCount X z₀ (p * Nat.lcm d₁ d₂) : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
    have hcop_pd : ∀ d ∈ selbergSupport D_s, Nat.Coprime p d := by
      intro d hd
      have hd_m := mem_selbergSupport_iff.mp hd
      exact hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
        have := Nat.le_of_dvd (by omega) hdvd; omega)
    have hcop_bp : ∀ b ∈ boxRoughs X z₀, Nat.Coprime b p := by
      intro b hb
      have hb' := mem_boxRoughs_iff.mp hb
      have hb_le : b ≤ boxP2 X := (Finset.mem_Icc.mp hb'.1).2
      have hb_pos : 0 < b := lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hb'.1).1
      exact (hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
        have := Nat.le_of_dvd hb_pos hdvd; omega)).symm
    -- Express LHS as sum over `(k, b)` with `(2*k)^2 + b^4 = p * m` for some `m ∈ roughSet (X/p) p`
    set KB := (Finset.Icc 1 (boxK X)) ×ˢ (boxRoughs X z₀)
    have hlhs_kb : (∑ m ∈ roughSet (X / p) p, (boxRoughCount X z₀ (p * m) : ℝ)) =
        ∑ kb ∈ KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∈ roughSet (X / p) p), (1 : ℝ) := by
      rw [← Nat.cast_sum]
      have hcard_eq : (∑ m ∈ roughSet (X / p) p, boxRoughCount X z₀ (p * m)) =
          (KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
            ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∈ roughSet (X / p) p)).card := by
        unfold boxRoughCount
        rw [← Finset.card_biUnion]
        · congr 1
          ext kb
          simp only [KB, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨m, hm, hkb, heq⟩
            refine ⟨hkb, ⟨m, heq⟩, ?_⟩
            rw [heq, Nat.mul_div_cancel_left m hp_pr.pos]; exact hm
          · rintro ⟨hkb, ⟨m, heq⟩, hm⟩
            rw [heq, Nat.mul_div_cancel_left m hp_pr.pos] at hm
            exact ⟨m, hm, hkb, heq⟩
        · intro m₁ _ m₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro kb h1 h2
          simp only [Finset.mem_filter] at h1 h2
          have := h1.2.symm.trans h2.2
          exact hne (Nat.eq_of_mul_eq_mul_left hp_pr.pos this)
      rw [hcard_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Pointwise Selberg bound on `KB.filter (p | (2*k)^2 + b^4)`
    have hsq_eq : ∀ kb ∈ KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
        ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∈ roughSet (X / p) p),
        (1 : ℝ) = (∑ d ∈ (selbergSupport D_s).filter (fun d =>
          d ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d), selbergLam D_s d) ^ 2 := by
      intro kb hkb
      have hm := (Finset.mem_filter.mp hkb).2.2
      rcases mem_roughSet_iff.mp hm with ⟨_, hno_small⟩
      have hfilt : (selbergSupport D_s).filter (fun d =>
          d ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdS, hdm, _⟩
          have hd_m := mem_selbergSupport_iff.mp hdS
          by_contra hd_ne1
          have hq_pr : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
          have hq_dvd : d.minFac ∣ d := Nat.minFac_dvd d
          have hq_le : d.minFac ≤ d := Nat.le_of_dvd (by omega) hq_dvd
          exact hno_small d.minFac hq_pr (by omega) (dvd_trans hq_dvd hdm)
        · rintro rfl
          exact ⟨one_mem_selbergSupport hDs_pos, one_dvd _, Nat.coprime_one_right kb.2⟩
      rw [hfilt, Finset.sum_singleton, selbergLam_one hDs_pos, one_pow]
    have h1 : (∑ m ∈ roughSet (X / p) p, (boxRoughCount X z₀ (p * m) : ℝ)) ≤
        ∑ kb ∈ KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          (∑ d ∈ (selbergSupport D_s).filter (fun d =>
            d ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d), selbergLam D_s d) ^ 2 := by
      rw [hlhs_kb, Finset.sum_congr rfl hsq_eq]
      have hsub : KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
          ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∈ roughSet (X / p) p) ⊆
          KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4) := by
        intro kb hkb
        have h := Finset.mem_filter.mp hkb
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    -- Expand square and swap sums
    have h2 : (∑ kb ∈ KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          (∑ d ∈ (selbergSupport D_s).filter (fun d =>
            d ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d), selbergLam D_s d) ^ 2) =
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (copRoughCount X z₀ (p * Nat.lcm d₁ d₂) : ℝ) := by
      have hexp : ∀ kb ∈ KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          (∑ d ∈ (selbergSupport D_s).filter (fun d =>
            d ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d), selbergLam D_s d) ^ 2 =
          ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            if p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
                Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂) then
              selbergLam D_s d₁ * selbergLam D_s d₂
            else 0 := by
        intro kb hkb
        have hkb_m := Finset.mem_filter.mp hkb
        have hpb : Nat.Coprime kb.2 p := hcop_bp kb.2 (Finset.mem_product.mp hkb_m.1).2
        have hpdvd : p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := hkb_m.2
        rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro d₁ hd₁
        apply Finset.sum_congr rfl; intro d₂ hd₂
        have hiff : (d₁ ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d₁) ∧
            (d₂ ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d₂) ↔
            p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
              Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂) := by
          have hdvd_iff : d₁ ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧
              d₂ ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ↔
              p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
            rw [← Nat.lcm_dvd_iff]
            constructor
            · rintro ⟨q, hq⟩
              refine ⟨q, ?_⟩
              calc (2 * kb.1) ^ 2 + kb.2 ^ 4
                  = p * (((2 * kb.1) ^ 2 + kb.2 ^ 4) / p) := (Nat.mul_div_cancel' hpdvd).symm
                _ = p * (Nat.lcm d₁ d₂ * q) := by rw [hq]
                _ = p * Nat.lcm d₁ d₂ * q := by ring
            · rintro ⟨q, hq⟩
              refine ⟨q, ?_⟩
              have h1 : p * (((2 * kb.1) ^ 2 + kb.2 ^ 4) / p) = p * (Nat.lcm d₁ d₂ * q) := by
                rw [Nat.mul_div_cancel' hpdvd, hq]; ring
              exact Nat.eq_of_mul_eq_mul_left hp_pr.pos h1
          have hcop_iff : Nat.Coprime kb.2 d₁ ∧ Nat.Coprime kb.2 d₂ ↔
              Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂) := by
            constructor
            · rintro ⟨h1, h2⟩
              exact hpb.mul_right (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂) (h1.mul_right h2))
            · intro h
              have hl : Nat.Coprime kb.2 (Nat.lcm d₁ d₂) := h.coprime_mul_left_right
              exact ⟨hl.coprime_dvd_right (Nat.dvd_lcm_left d₁ d₂),
                hl.coprime_dvd_right (Nat.dvd_lcm_right d₁ d₂)⟩
          tauto
        simp only [← hiff]
        by_cases h1 : d₁ ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d₁
        · by_cases h2 : d₂ ∣ ((2 * kb.1) ^ 2 + kb.2 ^ 4) / p ∧ Nat.Coprime kb.2 d₂
          · simp only [eq_true h1, eq_true h2, and_self, ↓reduceIte]
          · simp only [eq_true h1, eq_false h2, and_false, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₁ hd₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d₂ hd₂
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      -- Show the filtered card equals `copRoughCount X z₀ (p * Nat.lcm d₁ d₂)`
      have hcard_cop : ((KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).filter
            (fun kb => p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
              Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂))).card =
          copRoughCount X z₀ (p * Nat.lcm d₁ d₂) := by
        unfold copRoughCount
        have hfilt_eq : (KB.filter (fun kb => p ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).filter
              (fun kb => p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
                Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂)) =
            KB.filter (fun kb => p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
              Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂)) := by
          ext kb
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hkb, _⟩, h⟩; exact ⟨hkb, h⟩
          · rintro ⟨hkb, hdvd, hcop⟩
            exact ⟨⟨hkb, dvd_trans (dvd_mul_right p _) hdvd⟩, hdvd, hcop⟩
        rw [hfilt_eq]
        have hbij : (KB.filter (fun kb => p * Nat.lcm d₁ d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
              Nat.Coprime kb.2 (p * Nat.lcm d₁ d₂))).card =
            (((boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * Nat.lcm d₁ d₂))).sigma
              (fun b => (Finset.Icc 1 (boxK X)).filter
                (fun k => p * Nat.lcm d₁ d₂ ∣ (2 * k) ^ 2 + b ^ 4))).card := by
          apply Finset.card_bij (fun kb _ => (⟨kb.2, kb.1⟩ : Σ _ : ℕ, ℕ))
          · intro kb hkb
            simp only [KB, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hkb ⊢
            exact ⟨⟨hkb.1.2, hkb.2.2⟩, hkb.1.1, hkb.2.1⟩
          · intro a _ b _ h
            simp only [Sigma.mk.injEq, heq_eq_eq] at h
            exact Prod.ext h.2 h.1
          · intro s hs
            rcases s with ⟨b, k⟩
            simp only [Finset.mem_sigma, Finset.mem_filter] at hs
            refine ⟨(k, b), ?_, rfl⟩
            simp only [KB, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hs.2.1, hs.1.1⟩, hs.2.2, hs.1.2⟩
        rw [hbij, Finset.card_sigma]
        apply Finset.sum_congr rfl; intro b _
        unfold countEvenCong
        congr 1; ext k; simp only [Finset.mem_filter]; ring_nf
      exact_mod_cast hcard_cop
    exact h1.trans (le_of_eq h2)
  -- Step 2: Sum over `p ∈ P_strip`, split into main term + coprime loss + Type I error
  set E : ℕ → ℝ := fun q =>
    |(copRoughCount X z₀ q : ℝ) -
      ((rho q : ℝ) / (q : ℝ)) * (boxK X : ℝ) *
        (((boxRoughs X z₀).filter (fun b => Nat.Coprime b q)).card : ℝ)|
  have hsum_p := Finset.sum_le_sum hper_p
  have hsplit_p : ∀ p ∈ P_strip,
      (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        selbergLam D_s d₁ * selbergLam D_s d₂ *
          (copRoughCount X z₀ (p * Nat.lcm d₁ d₂) : ℝ)) ≤
      ((rho p : ℝ) / (p : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (1 / selbergSumG D_s) +
      ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
        (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) +
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s, E (p * Nat.lcm d₁ d₂) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
    have hcop_bp : ∀ b ∈ boxRoughs X z₀, Nat.Coprime b p := by
      intro b hb
      have hb' := mem_boxRoughs_iff.mp hb
      have hb_le : b ≤ boxP2 X := (Finset.mem_Icc.mp hb'.1).2
      have hb_pos : 0 < b := lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hb'.1).1
      exact (hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
        have := Nat.le_of_dvd hb_pos hdvd; omega)).symm
    have hpt_dd : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
        selbergLam D_s d₁ * selbergLam D_s d₂ *
          (copRoughCount X z₀ (p * Nat.lcm d₁ d₂) : ℝ) ≤
        selbergLam D_s d₁ * selbergLam D_s d₂ *
          (((rho p : ℝ) / (p : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) *
            selbergH (Nat.lcm d₁ d₂)) +
        ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
          (((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) +
        E (p * Nat.lcm d₁ d₂) := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_m := mem_selbergSupport_iff.mp hd₁
      have hd2_m := mem_selbergSupport_iff.mp hd₂
      set e := Nat.lcm d₁ d₂
      have hcop_pe : Nat.Coprime p e := by
        have hp1 : Nat.Coprime p d₁ := hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega)
        have hp2 : Nat.Coprime p d₂ := hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega)
        exact (hp1.mul_right hp2).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂)
      have hrho_pe : (rho (p * e) : ℝ) / ((p * e : ℕ) : ℝ) =
          ((rho p : ℝ) / (p : ℝ)) * ((rho e : ℝ) / (e : ℝ)) := by
        rw [rho_mul_of_coprime hcop_pe, Nat.cast_mul, Nat.cast_mul]; ring
      have hlam_abs : |selbergLam D_s d₁ * selbergLam D_s d₂| ≤ 1 := by
        rw [abs_mul]
        have h1 := abs_selbergLam_le_one hDs_pos hd₁
        have h2 := abs_selbergLam_le_one hDs_pos hd₂
        nlinarith [abs_nonneg (selbergLam D_s d₁), abs_nonneg (selbergLam D_s d₂)]
      have hfilt_eq : (boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * e)) =
          (boxRoughs X z₀).filter (fun b => Nat.Coprime b e) := by
        ext b; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hb, hcop⟩; exact ⟨hb, hcop.coprime_mul_left_right⟩
        · rintro ⟨hb, hcop⟩; exact ⟨hb, (hcop_bp b hb).mul_right hcop⟩
      have hcard_split : (((boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * e))).card : ℝ) =
          ((boxRoughs X z₀).card : ℝ) -
          (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b e)).card : ℝ) := by
        rw [hfilt_eq]
        have h := Finset.card_filter_add_card_filter_not (s := boxRoughs X z₀)
          (p := fun b => Nat.Coprime b e)
        have hr : (((boxRoughs X z₀).filter (fun b => Nat.Coprime b e)).card : ℝ) +
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b e)).card : ℝ) =
            ((boxRoughs X z₀).card : ℝ) := by exact_mod_cast h
        linarith
      have hH_eq : selbergH e = (rho e : ℝ) / (e : ℝ) := rfl
      set lam := selbergLam D_s d₁ * selbergLam D_s d₂
      have hdiff1 : lam * ((copRoughCount X z₀ (p * e) : ℝ) -
            ((rho (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) * (boxK X : ℝ) *
              (((boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * e))).card : ℝ)) ≤
          E (p * e) := by
        calc _ ≤ |lam * ((copRoughCount X z₀ (p * e) : ℝ) -
                  ((rho (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) * (boxK X : ℝ) *
                    (((boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * e))).card : ℝ))| :=
              le_abs_self _
          _ = |lam| * E (p * e) := abs_mul _ _
          _ ≤ 1 * E (p * e) := mul_le_mul_of_nonneg_right hlam_abs (abs_nonneg _)
          _ = E (p * e) := one_mul _
      have hdiff2 : (-lam) * (((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
            (((rho e : ℝ) / (e : ℝ)) *
              (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b e)).card : ℝ))) ≤
          ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
            (((rho e : ℝ) / (e : ℝ)) *
              (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b e)).card : ℝ)) := by
        have hnn : 0 ≤ ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
            (((rho e : ℝ) / (e : ℝ)) *
              (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b e)).card : ℝ)) := by positivity
        have hle1 : -lam ≤ 1 := by linarith [(abs_le.mp hlam_abs).1]
        nlinarith
      rw [hcard_split, hrho_pe] at hdiff1
      rw [hH_eq]
      linarith
    have hsum_dd := Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hpt_dd d₁ hd₁ d₂ hd₂))
    simp_rw [Finset.sum_add_distrib] at hsum_dd
    have hmain_eq : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (((rho p : ℝ) / (p : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) *
              selbergH (Nat.lcm d₁ d₂))) =
        ((rho p : ℝ) / (p : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (1 / selbergSumG D_s) := by
      have hfac : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            selbergLam D_s d₁ * selbergLam D_s d₂ *
              (((rho p : ℝ) / (p : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) *
                selbergH (Nat.lcm d₁ d₂))) =
          (((rho p : ℝ) / (p : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))) *
            (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
              selbergLam D_s d₁ * selbergLam D_s d₂ * selbergH (Nat.lcm d₁ d₂)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d₂ _; ring
      rw [hfac, selberg_quadratic_form_eq_inv hDs_pos]
    have hloss_eq : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
            (((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
              (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ))) =
        ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
          (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
              (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.mul_sum]
    rw [hmain_eq, hloss_eq] at hsum_dd
    exact hsum_dd
  have htot := hsum_p.trans (Finset.sum_le_sum hsplit_p)
  simp_rw [Finset.sum_add_distrib] at htot
  have h1 : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ)) *
        ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (1 / selbergSumG D_s)) =
      (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) *
        ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (1 / selbergSumG D_s) := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have h2 : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ)) * (boxK X : ℝ) *
        (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ))) =
      (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * (boxK X : ℝ) *
        (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have h3 : (∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        E (p * Nat.lcm d₁ d₂)) =
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d₁ _; exact Finset.sum_comm
  rw [h1, h2, h3] at htot
  exact htot

set_option maxHeartbeats 800000 in
/-- Selberg `Lambda^2` upper bound on the rough strip `[X^(1/2 - delta), sqrt X]`
    for `boxRoughCount X z₀`. -/
theorem boxRoughCount_strip_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 100 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))) (Nat.sqrt X)).filter Nat.Prime,
          ∑ m ∈ roughSet (X / p) p, (boxRoughCount X z₀ (p * m) : ℝ)) ≤
        C * δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) := by
  refine ⟨60000000, by norm_num, fun δ hδ_pos hδ_le => ?_⟩
  rcases boxRoughCount_coprime_typeI_extended with ⟨X₁, hX₁, htypeI⟩
  rcases boxMainTerm_lower with ⟨X₂, hX₂, hmain_lo⟩
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (257 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) ∧
      2 * x ^ ((1 : ℝ) / 2000) ≤ x ^ ((1 : ℝ) / 1000) ∧
      (5 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) ∧
      x ^ ((2 : ℝ) / 1000) + 1 < x ^ ((1 : ℝ) / 2 - δ) ∧
      x ^ ((1 : ℝ) / 4) + 1 < x ^ ((1 : ℝ) / 2 - δ) ∧
      1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ δ * Real.log x ∧
      1 / Real.log x ≤ δ ∧
      1 ≤ δ * Real.log x ∧
      x ^ ((502 : ℝ) / 1000) + 1 ≤ x ^ ((51 : ℝ) / 100) ∧
      128 * (Real.log x) ^ 2 / δ ≤ x ^ ((8 : ℝ) / 1000) ∧
      (Real.log x) ^ 30 + 2 ≤ x ^ ((1 : ℝ) / 4) / 4 ∧
      (2 : ℝ) ≤ (Real.log x) ^ 30 ∧
      30000000 * (Real.log x + 1) ^ 8 ≤ (Real.log x) ^ 30 := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).eventually_ge_atTop 257
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ ((1 : ℝ) / 2000) ≤ x ^ ((1 : ℝ) / 1000) := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hmul : x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) = x ^ ((1 : ℝ) / 1000) := by
        rw [← Real.rpow_add hx0]; norm_num
      nlinarith [Real.rpow_nonneg hx0.le ((1 : ℝ) / 2000)]
    have h3 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ)).eventually_ge_atTop 5
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((2 : ℝ) / 1000) + 1 < x ^ ((1 : ℝ) / 2 - δ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 - δ) - 2 / 1000)).eventually_gt_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((2 : ℝ) / 1000) * x ^ ((1 : ℝ) / 2 - δ - (2 : ℝ) / 1000) = x ^ ((1 : ℝ) / 2 - δ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((2 : ℝ) / 1000) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((1 : ℝ) / 4) + 1 < x ^ ((1 : ℝ) / 2 - δ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 - δ) - 1 / 4)).eventually_gt_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2 - δ - (1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2 - δ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, 1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ δ * Real.log x := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ)).eventually_ge_atTop 2,
        Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ)] with x hx hlog
      have h1 : 1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have h2 : 1 ≤ δ * Real.log x := by
        rw [div_le_iff₀ hδ_pos] at hlog; linarith
      linarith
    have h7 : ∀ᶠ x : ℝ in Filter.atTop, 1 / Real.log x ≤ δ := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ),
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hlog hlog0
      rw [div_le_iff₀ hlog0]; rw [div_le_iff₀ hδ_pos] at hlog; linarith
    have h8 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ δ * Real.log x := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ)] with x hlog
      rw [div_le_iff₀ hδ_pos] at hlog; linarith
    have h9 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((502 : ℝ) / 1000) + 1 ≤ x ^ ((51 : ℝ) / 100) := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 1000)).eventually_ge_atTop 2,
        Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((502 : ℝ) / 1000) * x ^ ((8 : ℝ) / 1000) = x ^ ((51 : ℝ) / 100) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hge1 : 1 ≤ x ^ ((502 : ℝ) / 1000) := Real.one_le_rpow hx1 (by norm_num)
      nlinarith
    have h10 : ∀ᶠ x : ℝ in Filter.atTop, 128 * (Real.log x) ^ 2 / δ ≤ x ^ ((8 : ℝ) / 1000) := by
      have ht := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 1000)
      have hbd := ht.bound (show (0 : ℝ) < Real.sqrt (δ / 128) by positivity)
      filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      have hsq := pow_le_pow_left₀ (Real.log_nonneg hx1.le) hx 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hr : (x ^ ((4 : ℝ) / 1000)) ^ 2 = x ^ ((8 : ℝ) / 1000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [hr] at hsq
      rw [div_le_iff₀ hδ_pos]
      have h128 : 128 * (Real.log x) ^ 2 ≤ δ * x ^ ((8 : ℝ) / 1000) := by linarith
      linarith
    have h11 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ 30 + 2 ≤ x ^ ((1 : ℝ) / 4) / 4 := by
      have ht := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 120)
      have hbd := ht.bound (show (0 : ℝ) < 1 / 2 by norm_num)
      filter_upwards [hbd, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 16,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx16 hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      have hpow := pow_le_pow_left₀ (Real.log_nonneg hx1.le) hx 30
      have hr : (x ^ ((1 : ℝ) / 120)) ^ 30 = x ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [mul_pow, hr] at hpow
      have hhalf : ((1 : ℝ) / 2) ^ 30 ≤ 1 / 8 := by norm_num
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) ((1 : ℝ) / 4)]
    have h12 : ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ (Real.log x) ^ 30 := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hx
      calc (2 : ℝ) ≤ 2 ^ 30 := by norm_num
        _ ≤ (Real.log x) ^ 30 := pow_le_pow_left₀ (by norm_num) hx 30
    have h13 : ∀ᶠ x : ℝ in Filter.atTop,
        30000000 * (Real.log x + 1) ^ 8 ≤ (Real.log x) ^ 30 := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 100] with x hx
      have h1 : Real.log x + 1 ≤ 2 * Real.log x := by linarith
      have h8 := pow_le_pow_left₀ (by linarith) h1 8
      have h22 : 30000000 * 2 ^ 8 ≤ (Real.log x) ^ 22 := by
        calc (30000000 : ℝ) * 2 ^ 8 ≤ 100 ^ 22 := by norm_num
          _ ≤ (Real.log x) ^ 22 := pow_le_pow_left₀ (by norm_num) hx 22
      have hsplit : (Real.log x) ^ 30 = (Real.log x) ^ 22 * (Real.log x) ^ 8 := by ring
      rw [mul_pow] at h8
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ Real.log x by linarith) 8]
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
      with x a b c d e f g h i j k l m
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩
  rcases Filter.eventually_atTop.mp hev with ⟨X_r, hXr⟩
  set X₀ := max (max 100000 (max X₁ X₂)) (Nat.ceil X_r)
  refine ⟨X₀, le_trans (le_max_left _ _) (le_max_left _ _), fun X hX => ?_⟩
  intro z₀
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_X1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
  have hX_X2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
  have hXrX : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans (by exact_mod_cast le_trans (le_max_right _ _) hX)
  rcases hXr (X : ℝ) hXrX with ⟨hDs_r, h2_2000, hA_5, hDs2_A, hP2_A, hinvA, hinvLog, h1_dlog,
    h502_51, h8_dom, hz0_P1, hz0_ge2, hlog30_dom⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  set D_s := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 1000))
  set A := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set B := Nat.sqrt X
  set D_ext := Nat.floor ((X : ℝ) ^ ((51 : ℝ) / 100))
  set P_strip := (Finset.Icc A B).filter Nat.Prime
  have hDs_ge : 256 ≤ D_s := by have : 257 ≤ D_s := Nat.le_floor hDs_r; omega
  have hDs_pos : 1 ≤ D_s := by omega
  have hA_ge4 : 4 ≤ A := by have : 5 ≤ A := Nat.le_floor hA_5; omega
  have hA_gt : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
  have hA_le : (A : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := Nat.floor_le (by positivity)
  have hDs_le : (D_s : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := Nat.floor_le (by positivity)
  have hDs2_le : (D_s : ℝ) ^ 2 ≤ (X : ℝ) ^ ((2 : ℝ) / 1000) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg D_s) hDs_le 2
    have hr : ((X : ℝ) ^ ((1 : ℝ) / 1000)) ^ 2 = (X : ℝ) ^ ((2 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    linarith
  have hDs2_lt_A_nat : D_s ^ 2 < A := by
    have hlt : ((D_s ^ 2 : ℕ) : ℝ) < (A : ℝ) := by push_cast; linarith
    exact_mod_cast hlt
  have hDs_lt_A : D_s < A := lt_of_le_of_lt (by nlinarith : D_s ≤ D_s ^ 2) hDs2_lt_A_nat
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold boxP2
    exact le_trans (by exact_mod_cast Nat.div_le_self _ 2) (Nat.floor_le (by positivity))
  have hP2_lt_A : boxP2 X < A := by
    have hlt : (boxP2 X : ℝ) < (A : ℝ) := by linarith
    exact_mod_cast hlt
  have hB_le : (B : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (B : ℝ) * (B : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le X
    have hr : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    nlinarith [Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2), Nat.cast_nonneg (α := ℝ) B]
  have hAB : A ≤ B := by
    have hle : (A : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      hA_le.trans (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith))
    have hsq : (A : ℝ) ^ 2 ≤ (X : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg A) hle 2
      have hr : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      linarith
    have hA2 : A * A ≤ X := by exact_mod_cast (by nlinarith : (A : ℝ) * (A : ℝ) ≤ (X : ℝ))
    exact Nat.le_sqrt.mpr hA2
  have hBDs2_le_Dext : B * D_s ^ 2 ≤ D_ext := by
    have hmul : ((B * D_s ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((502 : ℝ) / 1000) := by
      push_cast
      calc (B : ℝ) * (D_s : ℝ) ^ 2
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((2 : ℝ) / 1000) :=
            mul_le_mul hB_le hDs2_le (by positivity) (by positivity)
        _ = (X : ℝ) ^ ((502 : ℝ) / 1000) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact Nat.le_floor (by linarith)
  have hz0_ge1 : 1 ≤ z₀ := by have : 2 ≤ z₀ := Nat.le_floor hz0_ge2; omega
  have hz0_half : (1 : ℝ) / 2 * (Real.log (X : ℝ)) ^ 30 ≤ (z₀ : ℝ) := by
    have hfl := (Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 30)).le
    dsimp only [z₀]; linarith
  have hz0_le_P1 : z₀ ≤ boxP1 X := by
    unfold boxP1
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hdiv : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 - 1 <
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
      have hlt := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 4)
      have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) <
          4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) + 4 := by
        exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) <
          4 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4) + 4)
      linarith
    have hz_fl : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
    exact_mod_cast (by linarith : (z₀ : ℝ) ≤ ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ))
  have hmain_ge : boxMainTerm X ≤ (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) := by
    unfold boxMainTerm
    have hc : ((boxPrimes X).card : ℝ) ≤ ((boxRoughs X z₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (boxPrimes_subset_boxRoughs hz0_le_P1)
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  -- Apply `strip_selberg_rough_coprime_split`
  have hsplit := strip_selberg_rough_coprime_split (X := X) (z₀ := z₀) (D_s := D_s) (A := A) (B := B)
    (le_trans hz0_ge1 hz0_le_P1) hDs_pos hDs_lt_A hP2_lt_A
  -- Bound `∑_{p ∈ P_strip} rho p / p <= 192 * δ` (same as `SelbergStripBound.lean`)
  have hstrip_sum : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) ≤ 192 * δ := by
    have hsr := strip_rho_div_p_le hA_ge4 hAB
    have hlogA_ge : (1 : ℝ) / 4 * Real.log (X : ℝ) ≤ Real.log (A : ℝ) := by
      have hA_half : (1 : ℝ) / 2 * (X : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ (A : ℝ) := by linarith
      have hge : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (A : ℝ) := by linarith
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hge
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
    have hlogB_le : Real.log (B : ℝ) ≤ (1 : ℝ) / 2 * Real.log (X : ℝ) := by
      have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
      have h1 := Real.log_le_log hB_pos hB_le
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hlogA_lo2 : ((1 : ℝ) / 2 - δ) * Real.log (X : ℝ) - 1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) ≤
        Real.log (A : ℝ) := by
      have hx_pos : 0 < (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 := by linarith
      have h1 := Real.log_le_log hx_pos hA_gt.le
      have h2 : Real.log ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) - Real.log ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) ≤
          1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) := by
        rw [← Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' hx_pos.ne']
        have h3 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 2 - δ)) hx_pos)
        have h4 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) - 1 =
            1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) := by rw [div_sub_one hx_pos.ne']; ring
        linarith
      rw [Real.log_rpow hX_pos] at h2
      linarith
    have hinvA_le : 1 / (A : ℝ) ≤ δ * Real.log (X : ℝ) := by
      have h1 : 1 / (A : ℝ) ≤ 1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hA_gt.le
      linarith
    have h12_div : 12 / Real.log (A : ℝ) ≤ 48 / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ hlogA_pos hlogX_pos]; linarith
    have h12_delta : 12 / Real.log (A : ℝ) ≤ 48 * δ := by
      calc 12 / Real.log (A : ℝ) ≤ 48 / Real.log (X : ℝ) := h12_div
        _ = 48 * (1 / Real.log (X : ℝ)) := by ring
        _ ≤ 48 * δ := mul_le_mul_of_nonneg_left hinvLog (by norm_num)
    have hbr : 1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 3 * δ * Real.log (X : ℝ) := by
      linarith
    have hbr_nn : 0 ≤ 1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) := by
      have : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
      have : (0 : ℝ) ≤ 1 / (A : ℝ) := by positivity
      linarith
    have hterm2 : (12 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) ≤
        144 * δ := by
      calc _ ≤ (48 / Real.log (X : ℝ)) * (3 * δ * Real.log (X : ℝ)) :=
            mul_le_mul h12_div hbr hbr_nn (by positivity)
        _ = 144 * δ := by field_simp [hlogX_pos.ne']; ring
    linarith
  -- Piece 1: Selberg Main Term `<= 49920000 * δ * (boxK X * |boxRoughs X z₀| / log X)`
  have hMain : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) *
        ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (1 / selbergSumG D_s) ≤
      49920000 * δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) := by
    have hG_ge : Real.log (X : ℝ) / 260000 ≤ selbergSumG D_s := by
      have hDs_ge_pow : (X : ℝ) ^ ((1 : ℝ) / 2000) ≤ (D_s : ℝ) := by
        have hfl := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 1000))).le
        dsimp only [D_s]; linarith
      have hlogDs : Real.log (X : ℝ) / 2000 ≤ Real.log (D_s : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hDs_ge_pow
        rw [Real.log_rpow hX_pos] at this; linarith
      linarith [selbergSumG_lower hDs_ge]
    have hG_pos : 0 < selbergSumG D_s := by linarith
    have hinvG : 1 / selbergSumG D_s ≤ 260000 / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ hG_pos hlogX_pos]; linarith
    calc _ ≤ (192 * δ) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (260000 / Real.log (X : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hstrip_sum (by positivity)) hinvG
            (div_nonneg zero_le_one hG_pos.le) (by positivity)
      _ = 49920000 * δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) := by ring
  -- Piece 2: Coprime-loss term `<= δ * (boxK X * |boxRoughs X z₀| / log X)`
  have hLoss : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * (boxK X : ℝ) *
        (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) ≤
      δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) := by
    have hnc := sum_selberg_noncoprime_rough_le (X := X) (z₀ := z₀) (D_s := D_s) hX100 hDs_pos hz0_ge1
    have hDs_le_X : (D_s : ℝ) ≤ (X : ℝ) := hDs_le.trans (by
      calc (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    have hlogDs_le : Real.log (D_s : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
      linarith [Real.log_le_log (by exact_mod_cast hDs_pos) hDs_le_X]
    have hlogDs_nn : 0 ≤ Real.log (D_s : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hDs_pos : (1 : ℝ) ≤ (D_s : ℝ))]
    have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      unfold boxK
      exact le_trans (by exact_mod_cast Nat.div_le_self _ 4) hB_le
    have hKP2_le : (boxK X : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (boxK X : ℝ) * (boxP2 X : ℝ)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hK_le hP2_le (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hbm := hmain_lo X hX_X2
    have hprod1 : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * (boxK X : ℝ) *
          (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            ((rho (Nat.lcm d₁ d₂) : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
              (((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b (Nat.lcm d₁ d₂))).card : ℝ)) ≤
        (192 * δ) * (boxK X : ℝ) * (432 * (Real.log (X : ℝ) + 1) ^ 6 * ((boxP2 X : ℝ) / (z₀ : ℝ))) := by
      have h6 := pow_le_pow_left₀ hlogDs_nn hlogDs_le 6
      have hnc' : _ ≤ 432 * (Real.log (X : ℝ) + 1) ^ 6 * ((boxP2 X : ℝ) / (z₀ : ℝ)) :=
        hnc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by norm_num)) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hstrip_sum (Nat.cast_nonneg _)) hnc'
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
    have hfrac : 192 * 432 * (Real.log (X : ℝ) + 1) ^ 6 / (z₀ : ℝ) ≤
        1 / (128 * (Real.log (X : ℝ)) ^ 2) := by
      have hz0_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast hz0_ge1
      rw [div_le_div_iff₀ hz0_pos (by positivity)]
      have hlog_le : Real.log (X : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith
      have hsq := pow_le_pow_left₀ hlogX_pos.le hlog_le 2
      have h8 : (Real.log (X : ℝ) + 1) ^ 6 * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 1) ^ 8 := by
        calc _ ≤ (Real.log (X : ℝ) + 1) ^ 6 * (Real.log (X : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (Real.log (X : ℝ) + 1) ^ 8 := by ring
      have heq : 192 * 432 * (Real.log (X : ℝ) + 1) ^ 6 * (128 * (Real.log (X : ℝ)) ^ 2) =
          10616832 * ((Real.log (X : ℝ) + 1) ^ 6 * (Real.log (X : ℝ)) ^ 2) := by ring
      rw [heq]
      have hnn : 0 ≤ (Real.log (X : ℝ) + 1) ^ 8 := by positivity
      linarith [hz0_half, hlog30_dom, h8]
    calc _ ≤ δ * (((boxK X : ℝ) * (boxP2 X : ℝ)) * (192 * 432 * (Real.log (X : ℝ) + 1) ^ 6 / (z₀ : ℝ))) := by
          refine hprod1.trans (le_of_eq ?_); ring
      _ ≤ δ * ((X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (128 * (Real.log (X : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hKP2_le hfrac (by positivity) (by positivity)) hδ_pos.le
      _ = δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) := by ring
      _ ≤ δ * (boxMainTerm X / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbm hlogX_pos.le) hδ_pos.le
      _ ≤ δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmain_ge hlogX_pos.le) hδ_pos.le
  -- Piece 3: Extended Type I error `<= δ * (boxK X * |boxRoughs X z₀| / log X)`
  have hErr : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip,
          |(copRoughCount X z₀ (p * Nat.lcm d₁ d₂) : ℝ) -
            ((rho (p * Nat.lcm d₁ d₂) : ℝ) / ((p * Nat.lcm d₁ d₂ : ℕ) : ℝ)) * (boxK X : ℝ) *
              (((boxRoughs X z₀).filter (fun b => Nat.Coprime b (p * Nat.lcm d₁ d₂))).card : ℝ)|) ≤
      δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) := by
    have hDext_pos : 1 ≤ D_ext := by
      calc 1 ≤ 4 * 256 ^ 2 := by norm_num
        _ ≤ B * D_s ^ 2 := Nat.mul_le_mul (hA_ge4.trans hAB) (Nat.pow_le_pow_left hDs_ge 2)
        _ ≤ D_ext := hBDs2_le_Dext
    have hTI := htypeI X hX_X1 D_ext hDext_pos le_rfl
    set E : ℕ → ℝ := fun q =>
      |(copRoughCount X z₀ q : ℝ) -
        ((rho q : ℝ) / (q : ℝ)) * (boxK X : ℝ) *
          (((boxRoughs X z₀).filter (fun b => Nat.Coprime b q)).card : ℝ)|
    have hper_d1d2 : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
        (∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_m := mem_selbergSupport_iff.mp hd₁
      have hd2_m := mem_selbergSupport_iff.mp hd₂
      set e := Nat.lcm d₁ d₂
      have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have he_le : e ≤ D_s ^ 2 := by
        have hmul_pos : 0 < d₁ * d₂ := Nat.mul_pos (by omega) (by omega)
        have : e ≤ d₁ * d₂ := Nat.le_of_dvd hmul_pos (Nat.lcm_dvd_mul d₁ d₂)
        nlinarith [hd1_m.2.1, hd2_m.2.1]
      have he_odd : Odd e := by
        have hodd_mul : Odd (d₁ * d₂) := hd1_m.2.2.1.mul hd2_m.2.2.1
        rcases Nat.even_or_odd e with ⟨r, hr⟩ | ho
        · exfalso
          have h2m : 2 ∣ d₁ * d₂ := dvd_trans ⟨r, by omega⟩ (Nat.lcm_dvd_mul d₁ d₂)
          rcases hodd_mul with ⟨t, ht⟩; rcases h2m with ⟨c, hc⟩; omega
        · exact ho
      have he_sqf : Squarefree e := by
        set g := Nat.gcd d₁ d₂
        have hg_dvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
        have hmul_e : d₁ * (d₂ / g) = e := by
          have hgl := Nat.gcd_mul_lcm d₁ d₂
          have h1 : g * (d₁ * (d₂ / g)) = g * e := by
            calc g * (d₁ * (d₂ / g)) = d₁ * (g * (d₂ / g)) := by ring
              _ = d₁ * d₂ := by rw [Nat.mul_div_cancel' hg_dvd2]
              _ = g * e := hgl.symm
          exact Nat.eq_of_mul_eq_mul_left hg_pos h1
        have hcop_dq : Nat.Coprime d₁ (d₂ / g) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          set r := (Nat.gcd d₁ (d₂ / g)).minFac
          have hr_pr : Nat.Prime r := Nat.minFac_prime hne
          have hr_g : r ∣ Nat.gcd d₁ (d₂ / g) := Nat.minFac_dvd _
          have hr_d1 : r ∣ d₁ := dvd_trans hr_g (Nat.gcd_dvd_left _ _)
          have hr_d2g : r ∣ d₂ / g := dvd_trans hr_g (Nat.gcd_dvd_right _ _)
          have hr_d2 : r ∣ d₂ := dvd_trans hr_d2g (Nat.div_dvd_of_dvd hg_dvd2)
          have hr2_d2 : r * r ∣ d₂ := by
            rw [← Nat.mul_div_cancel' hg_dvd2]
            exact mul_dvd_mul (Nat.dvd_gcd hr_d1 hr_d2) hr_d2g
          exact Nat.squarefree_iff_prime_squarefree.mp hd2_m.2.2.2.1 r hr_pr hr2_d2
        rw [← hmul_e]
        exact (Nat.squarefree_mul hcop_dq).mpr
          ⟨hd1_m.2.2.2.1, hd2_m.2.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hg_dvd2)⟩
      have hinj : Set.InjOn (fun p => p * e) (↑P_strip : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right he_pos h
      have hsub : P_strip.image (fun p => p * e) ⊆ oddSqfModuli D_ext := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
        rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
        have hp_odd : Odd p := by
          rcases hp_pr.eq_two_or_odd with rfl | hmod2
          · omega
          · exact Nat.odd_iff.mpr hmod2
        have hcop_pe : Nat.Coprime p e :=
          hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
            have := Nat.le_of_dvd he_pos hdvd; omega)
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos hp_pr.pos he_pos, ?_⟩, hp_odd.mul he_odd,
          (Nat.squarefree_mul hcop_pe).mpr ⟨hp_pr.squarefree, he_sqf⟩⟩
        exact (Nat.mul_le_mul hpB he_le).trans hBDs2_le_Dext
      calc (∑ p ∈ P_strip, E (p * e))
          = ∑ q ∈ P_strip.image (fun p => p * e), E q :=
            (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ q ∈ oddSqfModuli D_ext, E q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := hTI
    have hcard_S : ((selbergSupport D_s).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hsub : selbergSupport D_s ⊆ Finset.Icc 1 D_s := fun d hd =>
        Finset.mem_Icc.mpr ⟨(mem_selbergSupport_iff.mp hd).1, (mem_selbergSupport_iff.mp hd).2.1⟩
      have hle : (selbergSupport D_s).card ≤ D_s := by
        calc (selbergSupport D_s).card ≤ (Finset.Icc 1 D_s).card := Finset.card_le_card hsub
          _ = D_s := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hle : ((selbergSupport D_s).card : ℝ) ≤ (D_s : ℝ)).trans hDs_le
    have hsum_err : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤ (X : ℝ) ^ ((742 : ℝ) / 1000) := by
      calc _ ≤ ∑ _d₁ ∈ selbergSupport D_s, ∑ _d₂ ∈ selbergSupport D_s, (X : ℝ) ^ ((74 : ℝ) / 100) :=
            Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hper_d1d2 d₁ hd₁ d₂ hd₂))
        _ = ((selbergSupport D_s).card : ℝ) * ((selbergSupport D_s).card : ℝ) *
              (X : ℝ) ^ ((74 : ℝ) / 100) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) *
              (X : ℝ) ^ ((74 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcard_S hcard_S (Nat.cast_nonneg _) (by positivity))
              (by positivity)
        _ = (X : ℝ) ^ ((742 : ℝ) / 1000) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have hbm := hmain_lo X hX_X2
    have h742_le : (X : ℝ) ^ ((742 : ℝ) / 1000) ≤
        δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) := by
      have hmul : (X : ℝ) ^ ((742 : ℝ) / 1000) * (128 * (Real.log (X : ℝ)) ^ 2 / δ) ≤
          (X : ℝ) ^ ((3 : ℝ) / 4) := by
        calc _ ≤ (X : ℝ) ^ ((742 : ℝ) / 1000) * (X : ℝ) ^ ((8 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_left h8_dom (by positivity)
          _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hden_pos : 0 < 128 * (Real.log (X : ℝ)) ^ 2 / δ := by positivity
      have heq : δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) =
          (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * (Real.log (X : ℝ)) ^ 2 / δ) := by
        field_simp [hlogX_pos.ne', hδ_pos.ne']
      rw [heq, le_div_iff₀ hden_pos]; exact hmul
    calc _ ≤ (X : ℝ) ^ ((742 : ℝ) / 1000) := hsum_err
      _ ≤ δ * (((X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ))) / Real.log (X : ℝ)) := h742_le
      _ ≤ δ * (boxMainTerm X / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbm hlogX_pos.le) hδ_pos.le
      _ ≤ δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmain_ge hlogX_pos.le) hδ_pos.le
  have hbm_nn : 0 ≤ δ * (((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) / Real.log (X : ℝ)) := by
    positivity
  linarith

end RoughStripBound

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
