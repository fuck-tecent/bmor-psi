import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPrep2Part1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section
section RoughModuli
private lemma rough_moduli_bad_inv_sums
    {x C_sm C_ls A_sm : ℝ} {X_max : ℕ}
    (hx : 16 ≤ x) (hCsm : 0 < C_sm) (hCls : 4 ≤ C_ls) (hXmax1 : 1 ≤ X_max)
    (h1logXmax : 1 + Real.log (X_max : ℝ) ≤ C_ls * Real.log x)
    (hsm_bd : (∑ s ∈ (Finset.Icc 1 X_max).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
        (1 : ℝ) / (s : ℝ)) ≤ C_sm / (Real.log x) ^ A_sm) :
    (∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
        (1 : ℝ) / (q : ℝ)) ≤ C_sm * (C_ls * Real.log x) / (Real.log x) ^ A_sm ∧
    (∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
        (1 : ℝ) / (q.totient : ℝ)) ≤ 2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm := by
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hbad_inv_q : (∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
        (1 : ℝ) / (q : ℝ)) ≤ C_sm * (C_ls * Real.log x) / (Real.log x) ^ A_sm := by
    let Sm := (Finset.Icc 1 X_max).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ))
    have hinj : Set.InjOn (fun q => (smoothPart (z0Param x) q, roughPart (z0Param x) q))
        (((Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)) : Finset ℕ) : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 : q₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).1; omega
      have h2 : q₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).1; omega
      have he1 : smoothPart (z0Param x) q₁ = smoothPart (z0Param x) q₂ := congrArg Prod.fst heq
      have he2 : roughPart (z0Param x) q₁ = roughPart (z0Param x) q₂ := congrArg Prod.snd heq
      rw [← smoothPart_mul_roughPart (z0Param x) h1, ← smoothPart_mul_roughPart (z0Param x) h2, he1, he2]
    have hmaps : ((Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ))).image
        (fun q => (smoothPart (z0Param x) q, roughPart (z0Param x) q)) ⊆ Sm ×ˢ Finset.Icc 1 X_max := by
      intro sr hsr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hsr
      obtain ⟨hqI, hbadq⟩ := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hqX : q ≤ X_max := (Finset.mem_Icc.mp hqI).2
      have hq0 : q ≠ 0 := by omega
      have hmul := smoothPart_mul_roughPart (z0Param x) hq0
      have hs1 := smoothPart_pos (z0Param x) hq0
      have hr1 := roughPart_pos (z0Param x) hq0
      have hsX : smoothPart (z0Param x) q ≤ X_max := (Nat.le_of_dvd (by omega) ⟨_, hmul.symm⟩).trans hqX
      have hrX : roughPart (z0Param x) q ≤ X_max := (Nat.le_of_dvd (by omega) ⟨_, by rw [mul_comm, hmul]⟩).trans hqX
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsX⟩,
        smoothPart_isSmoothLe (z0Param x) hq0, hbadq⟩, Finset.mem_Icc.mpr ⟨hr1, hrX⟩⟩
    let img := ((Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ))).image
      (fun q => (smoothPart (z0Param x) q, roughPart (z0Param x) q))
    have hsum_eq : (∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
          (1 : ℝ) / (q : ℝ)) =
        ∑ sr ∈ img, ((1 : ℝ) / (sr.1 : ℝ)) * ((1 : ℝ) / (sr.2 : ℝ)) := by
      rw [Finset.sum_image (f := fun sr : ℕ × ℕ => ((1 : ℝ) / (sr.1 : ℝ)) * ((1 : ℝ) / (sr.2 : ℝ)))
        (fun a ha b hb h => hinj ha hb h)]
      apply Finset.sum_congr rfl
      intro q hq
      have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
      have hmul : (q : ℝ) = (smoothPart (z0Param x) q : ℝ) * (roughPart (z0Param x) q : ℝ) := by
        exact_mod_cast (smoothPart_mul_roughPart (z0Param x) hq0).symm
      rw [hmul]; ring
    rw [hsum_eq]
    calc (∑ sr ∈ img, ((1 : ℝ) / (sr.1 : ℝ)) * ((1 : ℝ) / (sr.2 : ℝ)))
        ≤ ∑ sr ∈ Sm ×ˢ Finset.Icc 1 X_max, ((1 : ℝ) / (sr.1 : ℝ)) * ((1 : ℝ) / (sr.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      _ = (∑ s ∈ Sm, (1 : ℝ) / (s : ℝ)) * (∑ r ∈ Finset.Icc 1 X_max, (1 : ℝ) / (r : ℝ)) := by
          rw [Finset.sum_product]
          dsimp only
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (C_sm / (Real.log x) ^ A_sm) * (1 + Real.log (X_max : ℝ)) :=
          mul_le_mul hsm_bd (ExceptionalModuli.sum_inv_nat_le_one_add_log X_max hXmax1)
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ ≤ (C_sm / (Real.log x) ^ A_sm) * (C_ls * Real.log x) :=
          mul_le_mul_of_nonneg_left h1logXmax (by positivity)
      _ = C_sm * (C_ls * Real.log x) / (Real.log x) ^ A_sm := by ring
  refine ⟨hbad_inv_q, ?_⟩
  calc (∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
          (1 : ℝ) / (q.totient : ℝ))
      ≤ ∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
          (2 * (1 + Real.log (X_max : ℝ))) * ((1 : ℝ) / (q : ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have hqX : q ≤ X_max := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have hdt := ExceptionalModuli.div_totient_le_two_mul_one_add_log q hq1
        have hlogq : Real.log (q : ℝ) ≤ Real.log (X_max : ℝ) :=
          Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqX)
        have hdt' : (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log (X_max : ℝ)) := by linarith
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have h1 : (1 : ℝ) / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
          field_simp [hqpos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right hdt' (by positivity)
    _ = (2 * (1 + Real.log (X_max : ℝ))) *
          ∑ q ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)),
            (1 : ℝ) / (q : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (2 * (C_ls * Real.log x)) * (C_sm * (C_ls * Real.log x) / (Real.log x) ^ A_sm) :=
        mul_le_mul (by linarith) hbad_inv_q (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = 2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm := by ring

private lemma rough_moduli_shift_tau
    {a : ℤ} {X_b X_max : ℕ} {C_ls x : ℝ}
    (hXmax1 : 1 ≤ X_max) (hXb_add : X_b + a.natAbs ≤ X_max)
    (hlogXmax : Real.log (X_max : ℝ) + 1 ≤ C_ls * Real.log x) (j : ℕ) :
    (∑ b ∈ (Finset.Icc 1 X_b).filter (fun b : ℕ => (b : ℤ) ≠ a),
        (((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) ≤
      2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ j) := by
  let S := (Finset.Icc 1 X_b).filter (fun b : ℕ => (b : ℤ) ≠ a)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun b : ℕ => a < (b : ℤ))]
  have hlogX_pow : (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ j) ≤
      (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ j) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (X_max : ℝ) := Real.log_nonneg (by exact_mod_cast hXmax1); linarith)
        hlogXmax _) (Nat.cast_nonneg _)
  have hpos_side : (∑ b ∈ S.filter (fun b : ℕ => a < (b : ℤ)),
        (((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) ≤
      (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ j) := by
    have hinj : Set.InjOn (fun b : ℕ => ((b : ℤ) - a).natAbs)
        ((S.filter (fun b : ℕ => a < (b : ℤ)) : Finset ℕ) : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 : a < (b₁ : ℤ) := (Finset.mem_filter.mp hb₁).2
      have h2 : a < (b₂ : ℤ) := (Finset.mem_filter.mp hb₂).2
      dsimp only at heq
      have hz : ((b₁ : ℤ) - a) = ((b₂ : ℤ) - a) := by
        have := congrArg ((↑) : ℕ → ℤ) heq
        rwa [Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)] at this
      omega
    have hmaps : (S.filter (fun b : ℕ => a < (b : ℤ))).image (fun b : ℕ => ((b : ℤ) - a).natAbs) ⊆
        Finset.Icc 1 X_max := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hbS, hgt⟩ := Finset.mem_filter.mp hb
      have hbXb : b ≤ X_b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbS).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc (∑ b ∈ S.filter (fun b : ℕ => a < (b : ℤ)), (((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j)
        = ∑ k ∈ (S.filter (fun b : ℕ => a < (b : ℤ))).image (fun b : ℕ => ((b : ℤ) - a).natAbs),
            ((k.divisors.card : ℝ) ^ j) :=
          (Finset.sum_image (f := fun k : ℕ => ((k.divisors.card : ℝ) ^ j)) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 X_max, ((k.divisors.card : ℝ) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      _ ≤ (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ j) := sum_divisors_pow_le_log j hXmax1
      _ ≤ (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ j) := hlogX_pow
  have hneg_side : (∑ b ∈ S.filter (fun b : ℕ => ¬ a < (b : ℤ)),
        (((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j) ≤
      (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ j) := by
    have hinj : Set.InjOn (fun b : ℕ => ((b : ℤ) - a).natAbs)
        ((S.filter (fun b : ℕ => ¬ a < (b : ℤ)) : Finset ℕ) : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 : (b₁ : ℤ) < a := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hb₁).2)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).2
      have h2 : (b₂ : ℤ) < a := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hb₂).2)
        (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).2
      dsimp only at heq
      have hz : (a - (b₁ : ℤ)) = (a - (b₂ : ℤ)) := by
        have := congrArg ((↑) : ℕ → ℤ) heq
        have ha1 : ((b₁ : ℤ) - a).natAbs = (a - (b₁ : ℤ)).natAbs := by rw [← Int.natAbs_neg, neg_sub]
        have ha2 : ((b₂ : ℤ) - a).natAbs = (a - (b₂ : ℤ)).natAbs := by rw [← Int.natAbs_neg, neg_sub]
        rw [ha1, ha2, Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)] at this
        exact this
      omega
    have hmaps : (S.filter (fun b : ℕ => ¬ a < (b : ℤ))).image (fun b : ℕ => ((b : ℤ) - a).natAbs) ⊆
        Finset.Icc 1 X_max := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hbS, hnot⟩ := Finset.mem_filter.mp hb
      have hbne : (b : ℤ) ≠ a := (Finset.mem_filter.mp hbS).2
      have hbXb : b ≤ X_b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbS).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc (∑ b ∈ S.filter (fun b : ℕ => ¬ a < (b : ℤ)), (((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ j)
        = ∑ k ∈ (S.filter (fun b : ℕ => ¬ a < (b : ℤ))).image (fun b : ℕ => ((b : ℤ) - a).natAbs),
            ((k.divisors.card : ℝ) ^ j) :=
          (Finset.sum_image (f := fun k : ℕ => ((k.divisors.card : ℝ) ^ j)) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 X_max, ((k.divisors.card : ℝ) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      _ ≤ (X_max : ℝ) * (Real.log (X_max : ℝ) + 1) ^ (2 ^ j) := sum_divisors_pow_le_log j hXmax1
      _ ≤ (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ j) := hlogX_pow
  linarith only [hpos_side, hneg_side]

private lemma rough_moduli_fib_mn_card (M N : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card : ℝ) ≤
      (b.divisors.card : ℝ) := by
  have hinj : Set.InjOn (fun mn : ℕ × ℕ => mn.1)
      (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 * p₁.2 = b := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 * p₂.2 = b := (Finset.mem_filter.mp hp₂).2
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at h1; omega)
    dsimp only at heq
    have h2' : p₁.1 * p₂.2 = p₁.1 * p₁.2 :=
      calc p₁.1 * p₂.2 = p₂.1 * p₂.2 := by rw [heq]
        _ = b := h2
        _ = p₁.1 * p₁.2 := h1.symm
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos h2').symm
  have hmaps : ((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).image (fun mn => mn.1) ⊆
      b.divisors := by
    intro d hd
    obtain ⟨mn, hmn, rfl⟩ := Finset.mem_image.mp hd
    have hmul : mn.1 * mn.2 = b := (Finset.mem_filter.mp hmn).2
    exact Nat.mem_divisors.mpr ⟨⟨mn.2, hmul.symm⟩, by omega⟩
  have hcard : ((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card ≤ b.divisors.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hmaps
  exact_mod_cast hcard

private lemma rough_moduli_tail_L
    {a : ℤ} {B₀ c₂ x N M C_ls L : ℝ} {X_b X_max : ℕ}
    (hB₀ : 1 ≤ B₀) (hc₂ : 0 < c₂) (hx : 16 ≤ x) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hNM : N * M ≤ c₂ * x) (hCls : 4 ≤ C_ls) (hL : 1 ≤ L)
    (hXmax1 : 1 ≤ X_max) (hXb_add : X_b + a.natAbs ≤ X_max)
    (h2N_le_X : ⌊2 * N⌋₊ ≤ X_max) (h2M_le_X : ⌊2 * M⌋₊ ≤ X_max)
    (hlogXmax : Real.log (X_max : ℝ) + 1 ≤ C_ls * Real.log x)
    (hmn_le_Xb : ∀ m ∈ dyadicIoc M, ∀ n ∈ dyadicIoc N, 1 ≤ m * n ∧ m * n ≤ X_b)
    {α β : ℕ → ℂ} (hα : DivisorBounded B₀ α) (hβ : DivisorBounded B₀ β) :
    (∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter
        (fun mn => ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a ∧ (L < ‖α mn.2‖ ∨ L < ‖β mn.1‖)),
      ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2 ≤
      ((8 * c₂ * x / L) * (C_ls * Real.log x) ^ (2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊))) *
      (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 8 + 4)) := by
  let kB : ℕ := ⌈B₀⌉₊
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  let P2b (m n : ℕ) : Prop := ((m * n : ℕ) : ℤ) ≠ a ∧ (L < ‖α n‖ ∨ L < ‖β m‖)
  let S2b := (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => P2b mn.1 mn.2)
  have hcs : (∑ mn ∈ S2b, ‖α mn.2‖ * ‖β mn.1‖ *
        (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2 ≤
      (∑ mn ∈ S2b, (‖α mn.2‖ * ‖β mn.1‖) ^ 2) *
      (∑ mn ∈ S2b, (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S2b
      (fun mn => ‖α mn.2‖ * ‖β mn.1‖)
      (fun mn => ((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)
    refine h.trans_eq ?_
    congr 1; apply Finset.sum_congr rfl; intro mn _; ring
  have hfac1 : (∑ mn ∈ S2b, (‖α mn.2‖ * ‖β mn.1‖) ^ 2) ≤
      (8 * c₂ * x / L) * (C_ls * Real.log x) ^ (2 ^ (3 * kB) + 2 ^ (2 * kB)) := by
    have hpw : ∀ mn ∈ S2b, (‖α mn.2‖ * ‖β mn.1‖) ^ 2 ≤
        (1 / L) * (‖α mn.2‖ ^ 3 * ‖β mn.1‖ ^ 2 + ‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 3) := by
      intro mn hmn
      have hL_or := (Finset.mem_filter.mp hmn).2.2
      have hLpos : 0 < L := by linarith
      rcases hL_or with hαL | hβL
      · have h1 : ‖α mn.2‖ ^ 2 ≤ (1 / L) * ‖α mn.2‖ ^ 3 := by
          rw [one_div_mul_eq_div, le_div_iff₀ hLpos]
          have : ‖α mn.2‖ ^ 2 * L ≤ ‖α mn.2‖ ^ 2 * ‖α mn.2‖ :=
            mul_le_mul_of_nonneg_left hαL.le (sq_nonneg _)
          linarith only [this, show ‖α mn.2‖ ^ 2 * ‖α mn.2‖ = ‖α mn.2‖ ^ 3 by ring]
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖β mn.1‖)
        have hnn : 0 ≤ (1 / L) * (‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 3) := by positivity
        linarith only [h2, hnn, show (‖α mn.2‖ * ‖β mn.1‖) ^ 2 = ‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 2 by ring,
          show (1 / L) * ‖α mn.2‖ ^ 3 * ‖β mn.1‖ ^ 2 = (1 / L) * (‖α mn.2‖ ^ 3 * ‖β mn.1‖ ^ 2) by ring]
      · have h1 : ‖β mn.1‖ ^ 2 ≤ (1 / L) * ‖β mn.1‖ ^ 3 := by
          rw [one_div_mul_eq_div, le_div_iff₀ hLpos]
          have : ‖β mn.1‖ ^ 2 * L ≤ ‖β mn.1‖ ^ 2 * ‖β mn.1‖ :=
            mul_le_mul_of_nonneg_left hβL.le (sq_nonneg _)
          linarith only [this, show ‖β mn.1‖ ^ 2 * ‖β mn.1‖ = ‖β mn.1‖ ^ 3 by ring]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖α mn.2‖)
        have hnn : 0 ≤ (1 / L) * (‖α mn.2‖ ^ 3 * ‖β mn.1‖ ^ 2) := by positivity
        linarith only [h2, hnn, show (‖α mn.2‖ * ‖β mn.1‖) ^ 2 = ‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 2 by ring,
          show ‖α mn.2‖ ^ 2 * ((1 / L) * ‖β mn.1‖ ^ 3) = (1 / L) * (‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 3) by ring]
    have hmomN : ∀ r : ℕ, (∑ n ∈ dyadicIoc N, ‖α n‖ ^ r) ≤ (2 * N) * (C_ls * Real.log x) ^ (2 ^ (r * kB)) := by
      intro r
      have hsub := dyadicIoc_subset_Icc hN
      have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_cast; linarith)
      have h1 : (∑ n ∈ dyadicIoc N, ‖α n‖ ^ r) ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ (r * kB)) := by
        refine (Finset.sum_le_sum fun n hn => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
        have hbase : ‖α n‖ ≤ ((n.divisors.card : ℝ) ^ kB) :=
          (hα n hn1).trans (divisors_rpow_le_pow_ceil hn1 (by linarith))
        calc ‖α n‖ ^ r ≤ ((n.divisors.card : ℝ) ^ kB) ^ r := pow_le_pow_left₀ (norm_nonneg _) hbase r
          _ = (n.divisors.card : ℝ) ^ (r * kB) := by rw [← pow_mul, mul_comm]
      have h2 := sum_divisors_pow_le_log (r * kB) h2N1
      have hlogN : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ C_ls * Real.log x := by
        have := Real.log_le_log (by exact_mod_cast h2N1) (show (⌊2 * N⌋₊ : ℝ) ≤ (X_max : ℝ) by exact_mod_cast h2N_le_X)
        linarith
      exact h1.trans (h2.trans (mul_le_mul (Nat.floor_le (by positivity))
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * N⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2N1); linarith)
          hlogN _) (by positivity) (by positivity)))
    have hmomM : ∀ r : ℕ, (∑ m ∈ dyadicIoc M, ‖β m‖ ^ r) ≤ (2 * M) * (C_ls * Real.log x) ^ (2 ^ (r * kB)) := by
      intro r
      have hsub := dyadicIoc_subset_Icc hM
      have h2M1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by norm_cast; linarith)
      have h1 : (∑ m ∈ dyadicIoc M, ‖β m‖ ^ r) ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ (r * kB)) := by
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hsub hm)).1
        have hbase : ‖β m‖ ≤ ((m.divisors.card : ℝ) ^ kB) :=
          (hβ m hm1).trans (divisors_rpow_le_pow_ceil hm1 (by linarith))
        calc ‖β m‖ ^ r ≤ ((m.divisors.card : ℝ) ^ kB) ^ r := pow_le_pow_left₀ (norm_nonneg _) hbase r
          _ = (m.divisors.card : ℝ) ^ (r * kB) := by rw [← pow_mul, mul_comm]
      have h2 := sum_divisors_pow_le_log (r * kB) h2M1
      have hlogM : Real.log (⌊2 * M⌋₊ : ℝ) + 1 ≤ C_ls * Real.log x := by
        have := Real.log_le_log (by exact_mod_cast h2M1) (show (⌊2 * M⌋₊ : ℝ) ≤ (X_max : ℝ) by exact_mod_cast h2M_le_X)
        linarith
      exact h1.trans (h2.trans (mul_le_mul (Nat.floor_le (by positivity))
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * M⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2M1); linarith)
          hlogM _) (by positivity) (by positivity)))
    calc (∑ mn ∈ S2b, (‖α mn.2‖ * ‖β mn.1‖) ^ 2)
        ≤ ∑ mn ∈ S2b, (1 / L) * (‖α mn.2‖ ^ 3 * ‖β mn.1‖ ^ 2 + ‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 3) :=
          Finset.sum_le_sum hpw
      _ ≤ ∑ mn ∈ dyadicIoc M ×ˢ dyadicIoc N,
            (1 / L) * (‖α mn.2‖ ^ 3 * ‖β mn.1‖ ^ 2 + ‖α mn.2‖ ^ 2 * ‖β mn.1‖ ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (1 / L) * ((∑ n ∈ dyadicIoc N, ‖α n‖ ^ 3) * (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 2) +
            (∑ n ∈ dyadicIoc N, ‖α n‖ ^ 2) * (∑ m ∈ dyadicIoc M, ‖β m‖ ^ 3)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
          congr 1; congr 1
          · rw [Finset.sum_comm, Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; dsimp only; rw [← Finset.mul_sum]
          · rw [Finset.sum_comm, Finset.sum_mul]; apply Finset.sum_congr rfl; intro n _; dsimp only; rw [← Finset.mul_sum]
      _ ≤ (1 / L) * ((((2 * N) * (C_ls * Real.log x) ^ (2 ^ (3 * kB))) * ((2 * M) * (C_ls * Real.log x) ^ (2 ^ (2 * kB)))) +
            (((2 * N) * (C_ls * Real.log x) ^ (2 ^ (2 * kB))) * ((2 * M) * (C_ls * Real.log x) ^ (2 ^ (3 * kB))))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul (hmomN 3) (hmomM 2) (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          · exact mul_le_mul (hmomN 2) (hmomM 3) (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = (8 * (N * M) / L) * (C_ls * Real.log x) ^ (2 ^ (3 * kB) + 2 ^ (2 * kB)) := by
          rw [pow_add]; ring
      _ ≤ (8 * c₂ * x / L) * (C_ls * Real.log x) ^ (2 ^ (3 * kB) + 2 ^ (2 * kB)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hfac2 : (∑ mn ∈ S2b, (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ≤
      2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 8 + 4) := by
    let Bset := (Finset.Icc 1 X_b).filter (fun b : ℕ => (b : ℤ) ≠ a)
    have hmaps : ∀ mn ∈ S2b, mn.1 * mn.2 ∈ Bset := by
      intro mn hmn
      obtain ⟨hmnP, hne, _⟩ := Finset.mem_filter.mp hmn
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmnP
      obtain ⟨h1, h2⟩ := hmn_le_Xb mn.1 hm mn.2 hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hne⟩
    have hgroup : (∑ mn ∈ S2b, (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ≤
        ∑ b ∈ Bset, (b.divisors.card : ℝ) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum; intro b hb
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      have hconst : ∀ mn ∈ S2b.filter (fun mn => mn.1 * mn.2 = b),
          (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) =
          ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := fun mn hmn => by
        rw [(Finset.mem_filter.mp hmn).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsub : S2b.filter (fun mn => mn.1 * mn.2 = b) ⊆
          (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (show (((S2b.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) ≤
          (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans (rough_moduli_fib_mn_card M N hb1)
    have hcs_b : (∑ b ∈ Bset, (b.divisors.card : ℝ) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ^ 2 ≤
        (∑ b ∈ Bset, (b.divisors.card : ℝ) ^ 2) *
        (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Bset
        (fun b => (b.divisors.card : ℝ))
        (fun b => ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4))
      refine h.trans_eq ?_
      congr 1; apply Finset.sum_congr rfl; intro b _; ring
    have hb2 : (∑ b ∈ Bset, (b.divisors.card : ℝ) ^ 2) ≤ (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 2) := by
      have hsub : Bset ⊆ Finset.Icc 1 X_max := fun b hb =>
        Finset.Icc_subset_Icc_right (by omega) (Finset.mem_filter.mp hb).1
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_divisors_pow_le_log 2 hXmax1)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (X_max : ℝ) := Real.log_nonneg (by exact_mod_cast hXmax1); linarith)
          hlogXmax _) (Nat.cast_nonneg _))
    have hb8 := rough_moduli_shift_tau hXmax1 hXb_add hlogXmax 8
    have hsq_le : (∑ b ∈ Bset, (b.divisors.card : ℝ) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ^ 2 ≤
        (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 8 + 4)) ^ 2 := by
      have hprod := hcs_b.trans (mul_le_mul hb2 hb8 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
      refine hprod.trans ?_
      have hbase_ge1 : 1 ≤ C_ls * Real.log x := one_le_mul_of_one_le_of_one_le (by linarith) hlogx_gt1.le
      have hpow_le : (C_ls * Real.log x) ^ (2 ^ 2) * (C_ls * Real.log x) ^ (2 ^ 8) ≤
          (C_ls * Real.log x) ^ (2 * (2 ^ 8 + 4)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hbase_ge1 (by norm_num)
      have h2le4 : (2 : ℝ) ≤ 4 := by norm_num
      have hcalc : (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 2) * (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 8)) =
          2 * (X_max : ℝ) ^ 2 * ((C_ls * Real.log x) ^ (2 ^ 2) * (C_ls * Real.log x) ^ (2 ^ 8)) := by ring
      rw [hcalc]
      have hstep := mul_le_mul (mul_le_mul_of_nonneg_right h2le4 (sq_nonneg (X_max : ℝ))) hpow_le
        (by positivity) (by positivity)
      refine hstep.trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ 8 + 4) 2]; ring
    exact hgroup.trans (le_of_sq_le_sq hsq_le (by positivity))
  exact hcs.trans (mul_le_mul hfac1 hfac2 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))

private lemma rough_moduli_tail_D
    {a : ℤ} {x N M C_ls L D_cut : ℝ} {X_b X_max : ℕ}
    (hx : 16 ≤ x) (hCls : 4 ≤ C_ls) (hL : 1 ≤ L)
    (hXmax1 : 1 ≤ X_max) (hXb_add : X_b + a.natAbs ≤ X_max)
    (hlogXmax : Real.log (X_max : ℝ) + 1 ≤ C_ls * Real.log x)
    (hmn_le_Xb : ∀ m ∈ dyadicIoc M, ∀ n ∈ dyadicIoc N, 1 ≤ m * n ∧ m * n ≤ X_b)
    (α β : ℕ → ℂ) :
    (∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter
        (fun mn => ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a ∧ ‖α mn.2‖ ≤ L ∧ ‖β mn.1‖ ≤ L ∧
          (Real.log x) ^ D_cut < ((mn.1 * mn.2).divisors.card : ℝ)),
      ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
      (L ^ 2 / (Real.log x) ^ D_cut) * (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) := by
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  let P2c (m n : ℕ) : Prop := ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧
    (Real.log x) ^ D_cut < ((m * n).divisors.card : ℝ)
  let S2c := (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => P2c mn.1 mn.2)
  let Bset := (Finset.Icc 1 X_b).filter (fun b : ℕ => (b : ℤ) ≠ a)
  have hmaps : ∀ mn ∈ S2c, mn.1 * mn.2 ∈ Bset := by
    intro mn hmn
    obtain ⟨hmnP, hne, _⟩ := Finset.mem_filter.mp hmn
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmnP
    obtain ⟨h1, h2⟩ := hmn_le_Xb mn.1 hm mn.2 hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hne⟩
  have hgroup : (∑ mn ∈ S2c, ‖α mn.2‖ * ‖β mn.1‖ *
        (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
      (L ^ 2 / (Real.log x) ^ D_cut) *
        ∑ b ∈ Bset, ((b.divisors.card : ℝ) ^ 2) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_le_sum; intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    by_cases hgt : (Real.log x) ^ D_cut < (b.divisors.card : ℝ)
    · have hterm : ∀ mn ∈ S2c.filter (fun mn => mn.1 * mn.2 = b),
          ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) ≤
          L ^ 2 * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
        intro mn hmn
        obtain ⟨hmnS, heq⟩ := Finset.mem_filter.mp hmn
        have hL1 := (Finset.mem_filter.mp hmnS).2.2.1
        have hL2 := (Finset.mem_filter.mp hmnS).2.2.2.1
        rw [heq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ‖α mn.2‖ * ‖β mn.1‖ ≤ L * L := mul_le_mul hL1 hL2 (norm_nonneg _) (by linarith)
          _ = L ^ 2 := (sq L).symm
      have h1 : (∑ mn ∈ S2c.filter (fun mn => mn.1 * mn.2 = b),
            ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
          (((S2c.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) *
            (L ^ 2 * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hsub : S2c.filter (fun mn => mn.1 * mn.2 = b) ⊆
          (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have hcard : (((S2c.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) ≤ (b.divisors.card : ℝ) :=
        (show (((S2c.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) ≤
          (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans (rough_moduli_fib_mn_card M N hb1)
      have hmarkov : (b.divisors.card : ℝ) ≤ (b.divisors.card : ℝ) ^ 2 / (Real.log x) ^ D_cut := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos D_cut)]
        have := mul_le_mul_of_nonneg_left hgt.le (Nat.cast_nonneg b.divisors.card)
        linarith only [this, sq (b.divisors.card : ℝ)]
      calc (∑ mn ∈ S2c.filter (fun mn => mn.1 * mn.2 = b),
            ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))
          ≤ (b.divisors.card : ℝ) * (L ^ 2 * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) :=
            h1.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
        _ ≤ ((b.divisors.card : ℝ) ^ 2 / (Real.log x) ^ D_cut) *
              (L ^ 2 * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hmarkov (by positivity)
        _ = (L ^ 2 / (Real.log x) ^ D_cut) *
              ((b.divisors.card : ℝ) ^ 2 * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) := by ring
    · have hemp : S2c.filter (fun mn => mn.1 * mn.2 = b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro mn hmn
        obtain ⟨hmnS, heq⟩ := Finset.mem_filter.mp hmn
        have hD := (Finset.mem_filter.mp hmnS).2.2.2.2
        rw [heq] at hD; exact hgt hD
      rw [hemp, Finset.sum_empty]; positivity
  have hcs_c : (∑ b ∈ Bset, ((b.divisors.card : ℝ) ^ 2) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ≤
      2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Bset
      (fun b => (b.divisors.card : ℝ) ^ 2)
      (fun b => ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2))
    have h1 : (∑ b ∈ Bset, ((b.divisors.card : ℝ) ^ 2) ^ 2) ≤ (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4) := by
      have heq : (∑ b ∈ Bset, ((b.divisors.card : ℝ) ^ 2) ^ 2) = ∑ b ∈ Bset, (b.divisors.card : ℝ) ^ 4 := by
        apply Finset.sum_congr rfl; intro b _; ring
      rw [heq]
      have hsub : Bset ⊆ Finset.Icc 1 X_max := fun b hb =>
        Finset.Icc_subset_Icc_right (by omega) (Finset.mem_filter.mp hb).1
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_divisors_pow_le_log 4 hXmax1)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (X_max : ℝ) := Real.log_nonneg (by exact_mod_cast hXmax1); linarith)
            hlogXmax _) (Nat.cast_nonneg _))
    have h2 : (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) ^ 2) ≤
        2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4) := by
      have heq : (∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) ^ 2) =
          ∑ b ∈ Bset, ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
        apply Finset.sum_congr rfl; intro b _; ring
      rw [heq]; exact rough_moduli_shift_tau hXmax1 hXb_add hlogXmax 4
    have hsq_le : (∑ b ∈ Bset, ((b.divisors.card : ℝ) ^ 2) * ((((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2 ≤
        (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) ^ 2 := by
      have hp := hsq.trans (mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
      have hnn : 0 ≤ ((X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) ^ 2 := sq_nonneg _
      have hrew1 : (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4) *
          (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) =
          2 * ((X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) ^ 2 := by ring
      have hrew2 : (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) ^ 2 =
          4 * ((X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) ^ 2 := by ring
      linarith only [hp, hnn, hrew1, hrew2]
    exact le_of_sq_le_sq hsq_le (by positivity)
  exact hgroup.trans (mul_le_mul_of_nonneg_left hcs_c (by positivity))

private def roughModuliBConst (a : ℤ) (c₂ C_ls C_sm C_pow : ℝ) (kB E_div : ℕ) : ℝ :=
  (4 * c₂ + (a.natAbs : ℝ) + 6) * (C_ls + 4) ^ (E_div + 24) * (C_sm + C_pow + 10) *
    (((a.natAbs : ℝ) + 2) ^ (2 * kB + 4))

private lemma ite_le_four_way {p p1 p2 p3 p4 : Prop} {dp : Decidable p} {d1 : Decidable p1}
    {d2 : Decidable p2} {d3 : Decidable p3} {d4 : Decidable p4} {c : ℝ} (hc : 0 ≤ c)
    (hcov : p → p1 ∨ p2 ∨ p3 ∨ p4) :
    (if p then c else 0) ≤ (if p1 then c else 0) + (if p2 then c else 0) +
      (if p3 then c else 0) + (if p4 then c else 0) := by
  by_cases hp : p
  · rcases hcov hp with h | h | h | h <;> split_ifs <;> linarith only [hc]
  · split_ifs <;> linarith only [hc]

private lemma rough_moduli_bilinear_tail_core
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₂ : ℝ}
    (hε : 0 < ε) (_hA : 0 < A) (hB₀ : 1 ≤ B₀) (hc₂ : 0 < c₂)
    {E_div : ℕ} {K D_cut A_sm A_pow C_sm C_pow C_ls B_const : ℝ}
    (hK_pos : 0 < K) (_hD_pos : 0 < D_cut) (hCsm : 0 < C_sm) (hCpow1 : 1 ≤ C_pow)
    (hCls_ge4 : 4 ≤ C_ls) (hBconst_pos : 0 < B_const)
    (hExp1 : ((3 + 2 * 2 ^ ⌈B₀⌉₊ : ℕ) : ℝ) + A ≤ A_sm)
    (hExp1_nat : 3 + 2 * 2 ^ ⌈B₀⌉₊ ≤ E_div + 24)
    (hExp2b : ((2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 4 : ℕ) : ℝ) + 2 * A ≤ K)
    (hExp2b_nat : 2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 4 ≤ E_div + 24)
    (hExp2c : 2 * K + ((2 ^ 4 : ℕ) : ℝ) + A ≤ D_cut)
    (hExp2d1 : 2 * K + D_cut + 2 + A ≤ A_sm)
    (hExp2d2 : 2 * K + D_cut + A ≤ A_pow)
    (hA_le_Apow : A ≤ A_pow)
    (hsm_bd : ∀ x : ℝ, 16 ≤ x → ∀ X : ℕ,
      (∑ s ∈ (Finset.Icc 1 X).filter (fun s => IsSmoothLe (z0Param x) s ∧ y0Param x ≤ (s : ℝ)),
        (1 : ℝ) / (s : ℝ)) ≤ C_sm / (Real.log x) ^ A_sm)
    (hpow_all : ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A_pow ≤ C_pow * x ^ ε)
    (hls : ∀ x : ℝ, 16 ≤ x →
      Real.log ((⌊(4 * c₂ + 4) * x⌋₊ + a.natAbs + 1 : ℕ) : ℝ) + 1 ≤ C_ls * Real.log x)
    (hB_ge : ∀ a1 a2 a3 a4 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 →
      a1 ≤ 4 * c₂ + (a.natAbs : ℝ) + 6 →
      a2 ≤ (C_ls + 4) ^ (E_div + 24) →
      a3 ≤ C_sm + C_pow + 10 →
      a4 ≤ ((a.natAbs : ℝ) + 2) ^ (2 * ⌈B₀⌉₊ + 4) →
      a1 * a2 * a3 * a4 ≤ B_const)
    (x N M Q₁ Q₂ : ℝ) (hx : 16 ≤ x)
    (hQ1 : (1 : ℝ) / 2 ≤ Q₁) (hQ2 : (1 : ℝ) / 2 ≤ Q₂) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hNM : N * M ≤ c₂ * x) (hQprod : Q₁ * Q₂ ≤ x ^ (1 - ε))
    (α β : ℕ → ℂ) (hα : DivisorBounded B₀ α) (hβ : DivisorBounded B₀ β) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        (if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨
            y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
         then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      1000 * B_const * x / (Real.log x) ^ A := by
  set kB : ℕ := ⌈B₀⌉₊
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 < x := by linarith only [hx]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  set L : ℝ := (Real.log x) ^ K
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hlogx_gt1.le hK_pos.le
  let Qset1 := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  let Qset2 := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  let isBad (q₁ q₂ : ℕ) : Prop :=
    y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨ y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
  set X_max : ℕ := ⌊(4 * c₂ + 4) * x⌋₊ + a.natAbs + 1
  have hXmax1 : 1 ≤ X_max := by omega
  have hXmaxR : (X_max : ℝ) ≤ (4 * c₂ + (a.natAbs : ℝ) + 6) * x := by
    dsimp [X_max]; push_cast
    have hfl : (⌊(4 * c₂ + 4) * x⌋₊ : ℝ) ≤ (4 * c₂ + 4) * x := Nat.floor_le (by positivity)
    nlinarith only [hfl, hx, hc₂, Nat.cast_nonneg (α := ℝ) a.natAbs]
  have hlogXmax : Real.log (X_max : ℝ) + 1 ≤ C_ls * Real.log x := hls x hx
  have h1logXmax : 1 + Real.log (X_max : ℝ) ≤ C_ls * Real.log x := by linarith only [hlogXmax]
  have hQprod_le_x : Q₁ * Q₂ ≤ x := hQprod.trans (by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hε]))
  have hQ1_le_X : ⌊2 * Q₁⌋₊ ≤ X_max := by
    have h1 : 2 * Q₁ ≤ (4 * c₂ + 4) * x := by nlinarith only [hQ1, hQ2, hQprod_le_x, hc₂, hx]
    exact (Nat.floor_mono h1).trans (by omega)
  have hQ2_le_X : ⌊2 * Q₂⌋₊ ≤ X_max := by
    have h1 : 2 * Q₂ ≤ (4 * c₂ + 4) * x := by nlinarith only [hQ1, hQ2, hQprod_le_x, hc₂, hx]
    exact (Nat.floor_mono h1).trans (by omega)
  have h2N_le_X : ⌊2 * N⌋₊ ≤ X_max := by
    have h1 : 2 * N ≤ (4 * c₂ + 4) * x := by nlinarith only [hN, hM, hNM, hc₂, hx]
    exact (Nat.floor_mono h1).trans (by omega)
  have h2M_le_X : ⌊2 * M⌋₊ ≤ X_max := by
    have h1 : 2 * M ≤ (4 * c₂ + 4) * x := by nlinarith only [hN, hM, hNM, hc₂, hx]
    exact (Nat.floor_mono h1).trans (by omega)
  have hmn_le_X : ∀ m ∈ dyadicIoc M, ∀ n ∈ dyadicIoc N, 1 ≤ m * n ∧ m * n ≤ X_max := by
    intro m hm n hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hM hm)).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn)).1
    have hmR : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
    have hnR : (n : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2
    have hprodR : ((m * n : ℕ) : ℝ) ≤ (4 * c₂ + 4) * x := by
      push_cast; nlinarith only [hmR, hnR, hN, hM, hNM, hc₂, hx]
    exact ⟨Nat.mul_pos hm1 hn1, (Nat.le_floor hprodR).trans (by omega)⟩

  have ⟨hbad_inv_q, hbad_inv_phi⟩ :=
    rough_moduli_bad_inv_sums hx hCsm hCls_ge4 hXmax1 h1logXmax (hsm_bd x hx X_max)

  have htri : ∀ q₁ ∈ Qset1, ∀ q₂ ∈ Qset2,
      ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
        (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0) +
        ((1 : ℝ) / ((q₁ * q₂).totient : ℝ)) *
          (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖) := by
    intro q₁ _ q₂ _
    unfold bilinearDisc apWeightC apWeightR
    calc ‖∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, α n * β m *
            (((if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) -
              (if Nat.Coprime (m * n) (q₁ * q₂) then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) : ℝ) : ℂ)‖
        ≤ ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
            ‖α n * β m *
              (((if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) -
                (if Nat.Coprime (m * n) (q₁ * q₂) then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) : ℝ) : ℂ)‖ :=
          (norm_sum_le ..).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le ..))
      _ ≤ ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
            ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0) +
              ((1 : ℝ) / ((q₁ * q₂).totient : ℝ)) * (‖α n‖ * ‖β m‖)) := by
          apply Finset.sum_le_sum; intro m _
          apply Finset.sum_le_sum; intro n _
          rw [norm_mul, norm_mul, Complex.norm_real]
          have hsub_le : |((if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) -
              (if Nat.Coprime (m * n) (q₁ * q₂) then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0))| ≤
              (if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) +
              (1 : ℝ) / ((q₁ * q₂).totient : ℝ) := by
            have h1 := abs_sub (if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0)
              (if Nat.Coprime (m * n) (q₁ * q₂) then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0)
            have h2 : |(if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0)| =
                (if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then (1 : ℝ) else 0) := by
              split_ifs <;> simp
            have h3 : |(if Nat.Coprime (m * n) (q₁ * q₂) then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0)| ≤
                (1 : ℝ) / ((q₁ * q₂).totient : ℝ) := by
              split_ifs <;> simp
            linarith
          have hmul := mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (norm_nonneg (α n)) (norm_nonneg (β m)))
          refine hmul.trans_eq ?_
          split_ifs <;> ring
      _ = (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
            if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0) +
          ((1 : ℝ) / ((q₁ * q₂).totient : ℝ)) *
            (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

  have hsplit_tot :
      (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then
        ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0 else 0) +
      (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) *
        (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q₁ hq₁
    apply Finset.sum_le_sum; intro q₂ hq₂
    by_cases hb : isBad q₁ q₂
    · simp only [hb, ite_true]; exact htri q₁ hq₁ q₂ hq₂
    · simp only [hb, ite_false, zero_mul, add_zero, le_rfl]

  have hpart1 :
      (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) *
        (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖) ≤
      100 * B_const * x / (Real.log x) ^ A := by
    have hmn_sum : (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖) ≤
        4 * c₂ * x * (C_ls * Real.log x) ^ (2 * 2 ^ kB) := by
      have hfactor : (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖) =
          (∑ n ∈ dyadicIoc N, ‖α n‖) * (∑ m ∈ dyadicIoc M, ‖β m‖) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _; rw [← Finset.mul_sum]
      rw [hfactor]
      have hα_sum : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ (2 * N) * (C_ls * Real.log x) ^ (2 ^ kB) := by
        have hsub : dyadicIoc N ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := dyadicIoc_subset_Icc hN
        have h1 : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum (fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
        have h2N1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by linarith only [hN] : (1 : ℝ) ≤ 2 * N)
        have h2 := sum_divisors_rpow_le (show 0 ≤ B₀ by linarith only [hB₀]) h2N1
        have hflN : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
        have hlogN : Real.log (⌊2 * N⌋₊ : ℝ) + 1 ≤ C_ls * Real.log x := by
          have := Real.log_le_log (by exact_mod_cast h2N1) (show (⌊2 * N⌋₊ : ℝ) ≤ (X_max : ℝ) by exact_mod_cast h2N_le_X)
          linarith only [this, hlogXmax]
        exact h1.trans (h2.trans (mul_le_mul hflN
          (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * N⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2N1); linarith only [this])
            hlogN _) (by positivity) (by positivity)))
      have hβ_sum : (∑ m ∈ dyadicIoc M, ‖β m‖) ≤ (2 * M) * (C_ls * Real.log x) ^ (2 ^ kB) := by
        have hsub : dyadicIoc M ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := dyadicIoc_subset_Icc hM
        have h1 : (∑ m ∈ dyadicIoc M, ‖β m‖) ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, ((m.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum (fun m hm => hβ m (Finset.mem_Icc.mp (hsub hm)).1)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
        have h2M1 : 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by linarith only [hM] : (1 : ℝ) ≤ 2 * M)
        have h2 := sum_divisors_rpow_le (show 0 ≤ B₀ by linarith only [hB₀]) h2M1
        have hflM : (⌊2 * M⌋₊ : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
        have hlogM : Real.log (⌊2 * M⌋₊ : ℝ) + 1 ≤ C_ls * Real.log x := by
          have := Real.log_le_log (by exact_mod_cast h2M1) (show (⌊2 * M⌋₊ : ℝ) ≤ (X_max : ℝ) by exact_mod_cast h2M_le_X)
          linarith only [this, hlogXmax]
        exact h1.trans (h2.trans (mul_le_mul hflM
          (pow_le_pow_left₀ (by have : (0 : ℝ) ≤ Real.log (⌊2 * M⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast h2M1); linarith only [this])
            hlogM _) (by positivity) (by positivity)))
      calc (∑ n ∈ dyadicIoc N, ‖α n‖) * (∑ m ∈ dyadicIoc M, ‖β m‖)
          ≤ ((2 * N) * (C_ls * Real.log x) ^ (2 ^ kB)) * ((2 * M) * (C_ls * Real.log x) ^ (2 ^ kB)) :=
            mul_le_mul hα_sum hβ_sum (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        _ = (4 * (N * M)) * (C_ls * Real.log x) ^ (2 * 2 ^ kB) := by
            rw [mul_mul_mul_comm, ← pow_add, ← two_mul]; ring
        _ ≤ (4 * (c₂ * x)) * (C_ls * Real.log x) ^ (2 * 2 ^ kB) :=
            mul_le_mul_of_nonneg_right (by linarith only [hNM]) (by positivity)
        _ = 4 * c₂ * x * (C_ls * Real.log x) ^ (2 * 2 ^ kB) := by ring
    have hphi_bad : (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) ≤
        12 * C_sm * (C_ls * Real.log x) ^ 3 / (Real.log x) ^ A_sm := by
      have hQ1_sub : Qset1 ⊆ Finset.Icc 1 X_max := fun q hq =>
        Finset.Icc_subset_Icc_right hQ1_le_X (dyadicIoc_subset_Icc_nonneg Q₁ (Finset.mem_filter.mp hq).1)
      have hQ2_sub : Qset2 ⊆ Finset.Icc 1 X_max := fun q hq =>
        Finset.Icc_subset_Icc_right hQ2_le_X (dyadicIoc_subset_Icc_nonneg Q₂ (Finset.mem_filter.mp hq).1)
      have htot_sum : (∑ q ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q.totient : ℝ)) ≤ 3 * (C_ls * Real.log x) := by
        have h1 := ExceptionalModuli.sum_inv_totient_le X_max hXmax1
        have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        exact h1.trans (mul_le_mul he3 h1logXmax (by positivity) (by norm_num))
      have hsplit_or : (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) ≤
          (∑ q₁ ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)), (1 : ℝ) / (q₁.totient : ℝ)) *
            (∑ q₂ ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q₂.totient : ℝ)) +
          (∑ q₁ ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q₁.totient : ℝ)) *
            (∑ q₂ ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)), (1 : ℝ) / (q₂.totient : ℝ)) := by
        have hpw : ∀ q₁ ∈ Qset1, ∀ q₂ ∈ Qset2,
            (if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) ≤
            (if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁.totient : ℝ) else 0) *
              ((1 : ℝ) / (q₂.totient : ℝ)) +
            ((1 : ℝ) / (q₁.totient : ℝ)) *
              (if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂.totient : ℝ) else 0) := by
          intro q₁ hq₁ q₂ hq₂
          have hq1_pos : 0 < q₁.totient := Nat.totient_pos.mpr (Finset.mem_Icc.mp (hQ1_sub hq₁)).1
          have hq2_pos : 0 < q₂.totient := Nat.totient_pos.mpr (Finset.mem_Icc.mp (hQ2_sub hq₂)).1
          have hmul_phi : (1 : ℝ) / ((q₁ * q₂).totient : ℝ) ≤
              ((1 : ℝ) / (q₁.totient : ℝ)) * ((1 : ℝ) / (q₂.totient : ℝ)) := by
            rw [one_div_mul_one_div]
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast ExceptionalModuli.totient_mul_ge q₁ q₂
          by_cases hb : isBad q₁ q₂
          · simp only [hb, ite_true]
            rcases hb with hb1 | hb2
            · simp only [hb1, ite_true]
              have hnn : 0 ≤ ((1 : ℝ) / (q₁.totient : ℝ)) *
                  (if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂.totient : ℝ) else 0) := by
                split_ifs <;> positivity
              linarith only [hmul_phi, hnn]
            · simp only [hb2, ite_true]
              have hnn : 0 ≤ (if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁.totient : ℝ) else 0) *
                  ((1 : ℝ) / (q₂.totient : ℝ)) := by
                split_ifs <;> positivity
              linarith only [hmul_phi, hnn]
          · simp only [hb, ite_false]
            exact add_nonneg
              (mul_nonneg (by split_ifs <;> positivity) (by positivity))
              (mul_nonneg (by positivity) (by split_ifs <;> positivity))
        calc (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0)
            ≤ ∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2,
                ((if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁.totient : ℝ) else 0) *
                  ((1 : ℝ) / (q₂.totient : ℝ)) +
                ((1 : ℝ) / (q₁.totient : ℝ)) *
                  (if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂.totient : ℝ) else 0)) :=
              Finset.sum_le_sum (fun q₁ hq₁ => Finset.sum_le_sum (fun q₂ hq₂ => hpw q₁ hq₁ q₂ hq₂))
          _ = (∑ q₁ ∈ Qset1, if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁.totient : ℝ) else 0) *
                (∑ q₂ ∈ Qset2, (1 : ℝ) / (q₂.totient : ℝ)) +
              (∑ q₁ ∈ Qset1, (1 : ℝ) / (q₁.totient : ℝ)) *
                (∑ q₂ ∈ Qset2, if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂.totient : ℝ) else 0) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ _ := by
              have hsub1 : (∑ q₁ ∈ Qset1, if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁.totient : ℝ) else 0) ≤
                  ∑ q₁ ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)), (1 : ℝ) / (q₁.totient : ℝ) := by
                conv_rhs => rw [Finset.sum_filter]
                exact Finset.sum_le_sum_of_subset_of_nonneg hQ1_sub (fun _ _ _ => by split_ifs <;> positivity)
              have hsub2 : (∑ q₂ ∈ Qset2, if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂.totient : ℝ) else 0) ≤
                  ∑ q₂ ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)), (1 : ℝ) / (q₂.totient : ℝ) := by
                conv_rhs => rw [Finset.sum_filter]
                exact Finset.sum_le_sum_of_subset_of_nonneg hQ2_sub (fun _ _ _ => by split_ifs <;> positivity)
              have hsub1' : (∑ q₁ ∈ Qset1, (1 : ℝ) / (q₁.totient : ℝ)) ≤ ∑ q₁ ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q₁.totient : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hQ1_sub (fun _ _ _ => by positivity)
              have hsub2' : (∑ q₂ ∈ Qset2, (1 : ℝ) / (q₂.totient : ℝ)) ≤ ∑ q₂ ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q₂.totient : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hQ2_sub (fun _ _ _ => by positivity)
              exact add_le_add
                (mul_le_mul hsub1 hsub2' (Finset.sum_nonneg (fun _ _ => by positivity))
                  (Finset.sum_nonneg (fun _ _ => by positivity)))
                (mul_le_mul hsub1' hsub2 (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
                  (Finset.sum_nonneg (fun _ _ => by positivity)))
      calc (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0)
          ≤ (2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm) * (3 * (C_ls * Real.log x)) +
            (3 * (C_ls * Real.log x)) * (2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm) :=
            hsplit_or.trans (add_le_add
              (mul_le_mul hbad_inv_phi htot_sum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
              (mul_le_mul htot_sum hbad_inv_phi (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)))
        _ = 12 * C_sm * (C_ls * Real.log x) ^ 3 / (Real.log x) ^ A_sm := by ring
    have hexp_ok : (Real.log x) ^ (3 + 2 * 2 ^ kB) / (Real.log x) ^ A_sm ≤ 1 / (Real.log x) ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
      rw [← Real.rpow_natCast (Real.log x) (3 + 2 * 2 ^ kB), ← Real.rpow_add hlogx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hExp1
    calc (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ * q₂).totient : ℝ) else 0) *
          (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, ‖α n‖ * ‖β m‖)
        ≤ (12 * C_sm * (C_ls * Real.log x) ^ 3 / (Real.log x) ^ A_sm) *
            (4 * c₂ * x * (C_ls * Real.log x) ^ (2 * 2 ^ kB)) :=
          mul_le_mul hphi_bad hmn_sum (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = (48 * c₂ * C_sm * C_ls ^ (3 + 2 * 2 ^ kB)) * x *
            ((Real.log x) ^ (3 + 2 * 2 ^ kB) / (Real.log x) ^ A_sm) := by
          rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ ≤ (48 * c₂ * C_sm * C_ls ^ (3 + 2 * 2 ^ kB)) * x * (1 / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hexp_ok (by positivity)
      _ ≤ 100 * B_const * x / (Real.log x) ^ A := by
          rw [mul_one_div]
          apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hlogx_pos A).le
          refine mul_le_mul_of_nonneg_right ?_ hx0.le
          have hC_pow_le : C_ls ^ (3 + 2 * 2 ^ kB) ≤ (C_ls + 4) ^ (E_div + 24) :=
            (pow_le_pow_left₀ (by linarith only [hCls_ge4]) (by linarith only) _).trans
              (pow_le_pow_right₀ (by linarith only [hCls_ge4]) hExp1_nat)
          have hprod1 : 4 * c₂ * C_ls ^ (3 + 2 * 2 ^ kB) * C_sm * 1 ≤ B_const :=
            hB_ge (4 * c₂) (C_ls ^ (3 + 2 * 2 ^ kB)) C_sm 1
              (by positivity) (by positivity) hCsm.le zero_le_one
              (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) hC_pow_le
              (by linarith only [hCpow1])
              (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
          have hrew : 48 * c₂ * C_sm * C_ls ^ (3 + 2 * 2 ^ kB) =
              12 * (4 * c₂ * C_ls ^ (3 + 2 * 2 ^ kB) * C_sm * 1) := by ring
          linarith only [hrew, hprod1, hBconst_pos]

  have hdiv_cnt : ∀ b : ℕ, (b : ℤ) ≠ a →
      (((Qset1 ×ˢ Qset2).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((b : ℤ) - a))).card : ℝ) ≤
        (((b : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2 := by
    intro b hba
    set k : ℕ := ((b : ℤ) - a).natAbs
    have hk0 : k ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hba)
    have hsub : (Qset1 ×ˢ Qset2).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((b : ℤ) - a)) ⊆
        k.divisors ×ˢ k.divisors := by
      intro ⟨q₁, q₂⟩ hqq
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hqq
      have hdvd_nat : q₁ * q₂ ∣ k := Int.natCast_dvd.mp hdvd
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right q₁ q₂).trans hdvd_nat, hk0⟩,
        Nat.mem_divisors.mpr ⟨(dvd_mul_left q₂ q₁).trans hdvd_nat, hk0⟩⟩
    have hcard : ((Qset1 ×ˢ Qset2).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ ((b : ℤ) - a))).card ≤
        k.divisors.card ^ 2 := by
      rw [sq, ← Finset.card_product]
      exact Finset.card_le_card hsub
    exact_mod_cast hcard
  set X_b : ℕ := ⌊(4 * c₂ + 4) * x⌋₊
  have hmn_le_Xb : ∀ m ∈ dyadicIoc M, ∀ n ∈ dyadicIoc N, 1 ≤ m * n ∧ m * n ≤ X_b := by
    intro m hm n hn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hM hm)).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn)).1
    have hmR : (m : ℝ) ≤ 2 * M := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2
    have hnR : (n : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2
    have hprodR : ((m * n : ℕ) : ℝ) ≤ (4 * c₂ + 4) * x := by
      push_cast; nlinarith only [hmR, hnR, hN, hM, hNM, hc₂, hx]
    exact ⟨Nat.mul_pos hm1 hn1, Nat.le_floor hprodR⟩
  have hXb_add : X_b + a.natAbs ≤ X_max := by omega
  have hfib_mn_card : ∀ b : ℕ, 1 ≤ b →
      (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card : ℝ) ≤
        (b.divisors.card : ℝ) := fun _ hb => rough_moduli_fib_mn_card M N hb
  let T_ap (P : ℕ → ℕ → Prop) : ℝ :=
    ∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then
      ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
        if P m n ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0 else 0
  have hpart2_split :
      (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then
        ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0 else 0) ≤
      T_ap (fun m n => ((m * n : ℕ) : ℤ) = a) +
      T_ap (fun m n => ((m * n : ℕ) : ℤ) ≠ a ∧ (L < ‖α n‖ ∨ L < ‖β m‖)) +
      T_ap (fun m n => ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧ (Real.log x) ^ D_cut < ((m * n).divisors.card : ℝ)) +
      T_ap (fun m n => ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧ ((m * n).divisors.card : ℝ) ≤ (Real.log x) ^ D_cut) := by
    simp only [T_ap, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro q₁ _
    apply Finset.sum_le_sum; intro q₂ _
    by_cases hb : isBad q₁ q₂
    · simp only [hb, ite_true, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro m _
      apply Finset.sum_le_sum; intro n _
      refine ite_le_four_way (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun hdvd => ?_)
      by_cases ha_eq : ((m * n : ℕ) : ℤ) = a
      · exact Or.inl ⟨ha_eq, hdvd⟩
      · by_cases hL : L < ‖α n‖ ∨ L < ‖β m‖
        · exact Or.inr (Or.inl ⟨⟨ha_eq, hL⟩, hdvd⟩)
        · have hleL : ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L :=
            ⟨le_of_not_gt (fun h => hL (Or.inl h)), le_of_not_gt (fun h => hL (Or.inr h))⟩
          by_cases hD : (Real.log x) ^ D_cut < ((m * n).divisors.card : ℝ)
          · exact Or.inr (Or.inr (Or.inl ⟨⟨ha_eq, hleL.1, hleL.2, hD⟩, hdvd⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨ha_eq, hleL.1, hleL.2, le_of_not_gt hD⟩, hdvd⟩))
    · simp only [hb, ite_false, add_zero, le_rfl]
  have hswap_drop : ∀ (P : ℕ → ℕ → Prop),
      (∀ m ∈ dyadicIoc M, ∀ n ∈ dyadicIoc N, P m n → ((m * n : ℕ) : ℤ) ≠ a) →
      T_ap P ≤ ∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => P mn.1 mn.2),
        ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
    intro P hPne
    calc T_ap P
        ≤ ∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
            if P m n ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0 := by
          apply Finset.sum_le_sum; intro q₁ _
          apply Finset.sum_le_sum; intro q₂ _
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      _ = ∑ qq ∈ Qset1 ×ˢ Qset2, ∑ mn ∈ dyadicIoc M ×ˢ dyadicIoc N,
            if P mn.1 mn.2 ∧ ((qq.1 * qq.2 : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
            then ‖α mn.2‖ * ‖β mn.1‖ else 0 := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl; intro q₁ _
          apply Finset.sum_congr rfl; intro q₂ _
          rw [Finset.sum_product]
      _ = ∑ mn ∈ dyadicIoc M ×ˢ dyadicIoc N, ∑ qq ∈ Qset1 ×ˢ Qset2,
            if P mn.1 mn.2 ∧ ((qq.1 * qq.2 : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
            then ‖α mn.2‖ * ‖β mn.1‖ else 0 := Finset.sum_comm
      _ = ∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => P mn.1 mn.2),
            ‖α mn.2‖ * ‖β mn.1‖ *
              (((Qset1 ×ˢ Qset2).filter (fun qq => ((qq.1 * qq.2 : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a))).card : ℝ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro mn _
          by_cases hP : P mn.1 mn.2
          · simp only [hP, true_and, ite_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · simp [hP]
      _ ≤ ∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => P mn.1 mn.2),
            ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
          apply Finset.sum_le_sum; intro mn hmn
          obtain ⟨hmnP, hP⟩ := Finset.mem_filter.mp hmn
          obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmnP
          exact mul_le_mul_of_nonneg_left (hdiv_cnt (mn.1 * mn.2) (hPne mn.1 hm mn.2 hn hP)) (by positivity)

  have hcase2a : T_ap (fun m n => ((m * n : ℕ) : ℤ) = a) ≤ 100 * B_const * x / (Real.log x) ^ A := by
    have hcardQ : (Qset1.card : ℝ) * (Qset2.card : ℝ) ≤ 4 * x ^ (1 - ε) := by
      have hc1 : (Qset1.card : ℝ) ≤ 2 * Q₁ := by
        have h1 : Qset1.card ≤ (Finset.Icc 1 ⌊2 * Q₁⌋₊).card :=
          Finset.card_le_card (fun q hq => dyadicIoc_subset_Icc_nonneg Q₁ (Finset.mem_filter.mp hq).1)
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact (by exact_mod_cast h1 : (Qset1.card : ℝ) ≤ (⌊2 * Q₁⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hc2 : (Qset2.card : ℝ) ≤ 2 * Q₂ := by
        have h1 : Qset2.card ≤ (Finset.Icc 1 ⌊2 * Q₂⌋₊).card :=
          Finset.card_le_card (fun q hq => dyadicIoc_subset_Icc_nonneg Q₂ (Finset.mem_filter.mp hq).1)
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact (by exact_mod_cast h1 : (Qset2.card : ℝ) ≤ (⌊2 * Q₂⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      calc (Qset1.card : ℝ) * (Qset2.card : ℝ) ≤ (2 * Q₁) * (2 * Q₂) :=
            mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (Q₁ * Q₂) := by ring
        _ ≤ 4 * x ^ (1 - ε) := mul_le_mul_of_nonneg_left hQprod (by norm_num)
    have hinner : ∀ q₁ q₂ : ℕ,
        (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
          if ((m * n : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)
          then ‖α n‖ * ‖β m‖ else 0) ≤ ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) := by
      intro q₁ q₂
      have hle_filt : (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
          if ((m * n : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)
          then ‖α n‖ * ‖β m‖ else 0) ≤
          ∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = a.natAbs),
            ((a.natAbs : ℝ) + 2) ^ (2 * kB) := by
        have hprodL : (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
              if ((m * n : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)
              then ‖α n‖ * ‖β m‖ else 0) =
            ∑ mn ∈ dyadicIoc M ×ˢ dyadicIoc N,
              if ((mn.1 * mn.2 : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
              then ‖α mn.2‖ * ‖β mn.1‖ else 0 :=
          (Finset.sum_product (s := dyadicIoc M) (t := dyadicIoc N)
            (f := fun mn : ℕ × ℕ => if ((mn.1 * mn.2 : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
              then ‖α mn.2‖ * ‖β mn.1‖ else 0)).symm
        rw [hprodL, Finset.sum_filter]
        apply Finset.sum_le_sum; intro mn hmn
        obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
        by_cases hcond : ((mn.1 * mn.2 : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
        · have heq : mn.1 * mn.2 = a.natAbs := by
            have := congrArg Int.natAbs hcond.1
            simpa only [Int.natAbs_natCast] using this
          simp only [eq_true hcond, eq_true heq, ite_true]
          have hm1 : 1 ≤ mn.1 := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hM hm)).1
          have hn1 : 1 ≤ mn.2 := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn)).1
          have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
          have hτn : (mn.2.divisors.card : ℝ) ≤ (a.natAbs : ℝ) + 2 := by
            have h1 : mn.2.divisors.card ≤ mn.2 := by
              have hsub : mn.2.divisors ⊆ Finset.Icc 1 mn.2 := fun d hd =>
                Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)),
                  Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
              exact (Finset.card_le_card hsub).trans (by simp)
            have h2 : mn.2 ≤ a.natAbs := by rw [← heq]; exact Nat.le_mul_of_pos_left mn.2 hm1
            have : (mn.2.divisors.card : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast (h1.trans h2)
            linarith only [this]
          have hτm : (mn.1.divisors.card : ℝ) ≤ (a.natAbs : ℝ) + 2 := by
            have h1 : mn.1.divisors.card ≤ mn.1 := by
              have hsub : mn.1.divisors ⊆ Finset.Icc 1 mn.1 := fun d hd =>
                Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)),
                  Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
              exact (Finset.card_le_card hsub).trans (by simp)
            have h2 : mn.1 ≤ a.natAbs := by rw [← heq]; exact Nat.le_mul_of_pos_right mn.1 hn1
            have : (mn.1.divisors.card : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast (h1.trans h2)
            linarith only [this]
          have hαn : ‖α mn.2‖ ≤ ((a.natAbs : ℝ) + 2) ^ kB :=
            (hα mn.2 hn1).trans ((divisors_rpow_le_pow_ceil hn1 (by linarith only [hB₀])).trans
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hτn kB))
          have hβm : ‖β mn.1‖ ≤ ((a.natAbs : ℝ) + 2) ^ kB :=
            (hβ mn.1 hm1).trans ((divisors_rpow_le_pow_ceil hm1 (by linarith only [hB₀])).trans
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hτm kB))
          calc ‖α mn.2‖ * ‖β mn.1‖ ≤ ((a.natAbs : ℝ) + 2) ^ kB * ((a.natAbs : ℝ) + 2) ^ kB :=
                mul_le_mul hαn hβm (norm_nonneg _) (by positivity)
            _ = ((a.natAbs : ℝ) + 2) ^ (2 * kB) := by rw [two_mul, pow_add]
        · simp only [hcond, ite_false]; split_ifs <;> positivity
      have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
      have hcard_le : (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = a.natAbs)).card : ℝ) ≤
          (a.natAbs : ℝ) + 2 := by
        have h1 := hfib_mn_card a.natAbs ha_pos
        have h2 : a.natAbs.divisors.card ≤ a.natAbs := by
          have hsub : a.natAbs.divisors ⊆ Finset.Icc 1 a.natAbs := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)),
              Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        have : (a.natAbs.divisors.card : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast h2
        linarith only [h1, this]
      calc (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
            if ((m * n : ℕ) : ℤ) = a ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)
            then ‖α n‖ * ‖β m‖ else 0)
          ≤ (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = a.natAbs)).card : ℝ) *
              ((a.natAbs : ℝ) + 2) ^ (2 * kB) := by simpa [Finset.sum_const, nsmul_eq_mul] using hle_filt
        _ ≤ ((a.natAbs : ℝ) + 2) * ((a.natAbs : ℝ) + 2) ^ (2 * kB) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) := by rw [pow_succ']
    have hpowA : (Real.log x) ^ A ≤ C_pow * x ^ ε :=
      (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hA_le_Apow).trans (hpow_all x hx)
    have hxe : x ^ (1 - ε) * (Real.log x) ^ A ≤ C_pow * x := by
      calc x ^ (1 - ε) * (Real.log x) ^ A ≤ x ^ (1 - ε) * (C_pow * x ^ ε) :=
            mul_le_mul_of_nonneg_left hpowA (Real.rpow_nonneg hx0.le _)
        _ = C_pow * (x ^ (1 - ε) * x ^ ε) := by ring
        _ = C_pow * x := by rw [← Real.rpow_add hx0]; simp
    have htot : T_ap (fun m n => ((m * n : ℕ) : ℤ) = a) ≤
        4 * x ^ (1 - ε) * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) := by
      calc T_ap (fun m n => ((m * n : ℕ) : ℤ) = a)
          ≤ ∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) := by
            apply Finset.sum_le_sum; intro q₁ _
            apply Finset.sum_le_sum; intro q₂ _
            split_ifs
            · refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_).trans_le (hinner q₁ q₂)
              split_ifs <;> rfl
            · positivity
        _ = (Qset1.card : ℝ) * (Qset2.card : ℝ) * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ 4 * x ^ (1 - ε) * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) :=
            mul_le_mul_of_nonneg_right hcardQ (by positivity)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
    calc T_ap (fun m n => ((m * n : ℕ) : ℤ) = a) * (Real.log x) ^ A
        ≤ 4 * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) * (x ^ (1 - ε) * (Real.log x) ^ A) := by
          have := mul_le_mul_of_nonneg_right htot (Real.rpow_pos_of_pos hlogx_pos A).le
          linarith only [this,
            show 4 * x ^ (1 - ε) * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) * (Real.log x) ^ A =
              4 * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) * (x ^ (1 - ε) * (Real.log x) ^ A) by ring]
      _ ≤ 4 * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) * (C_pow * x) :=
          mul_le_mul_of_nonneg_left hxe (by positivity)
      _ ≤ 100 * B_const * x := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hx0.le
          have hm3 : 1 * 1 * C_pow * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) ≤ B_const :=
            hB_ge 1 1 C_pow (((a.natAbs : ℝ) + 2) ^ (2 * kB + 1))
              zero_le_one zero_le_one (by linarith only [hCpow1]) (by positivity)
              (by linarith only [hc₂, Nat.cast_nonneg (α := ℝ) a.natAbs])
              (one_le_pow₀ (by linarith only [hCls_ge4]))
              (by linarith only [hCsm])
              (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) (by omega))
          have hrew : 4 * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1) * C_pow =
              4 * (1 * 1 * C_pow * ((a.natAbs : ℝ) + 2) ^ (2 * kB + 1)) := by ring
          linarith only [hrew, hm3, hBconst_pos]

  have hcase2b : T_ap (fun m n => ((m * n : ℕ) : ℤ) ≠ a ∧ (L < ‖α n‖ ∨ L < ‖β m‖)) ≤
      100 * B_const * x / (Real.log x) ^ A := by
    let P2b (m n : ℕ) : Prop := ((m * n : ℕ) : ℤ) ≠ a ∧ (L < ‖α n‖ ∨ L < ‖β m‖)
    have hstep1 := hswap_drop P2b (fun _ _ _ _ h => h.1)
    have htail_L := rough_moduli_tail_L hB₀ hc₂ hx hN hM hNM hCls_ge4 hL_ge1
      hXmax1 hXb_add h2N_le_X h2M_le_X hlogXmax hmn_le_Xb hα hβ
    have hsq_tot : (T_ap P2b) ^ 2 ≤ (100 * B_const * x / (Real.log x) ^ A) ^ 2 := by
      have hT_nn : 0 ≤ T_ap P2b := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs <;> [exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)); exact le_rfl]))
      have hstep1' : T_ap P2b ≤ ∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter
            (fun mn => ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a ∧ (L < ‖α mn.2‖ ∨ L < ‖β mn.1‖)),
          ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
        refine hstep1.trans_eq (Finset.sum_congr ?_ (fun _ _ => rfl))
        ext mn; simp only [Finset.mem_filter, P2b]
      have h1 : (T_ap P2b) ^ 2 ≤
          ((8 * c₂ * x / L) * (C_ls * Real.log x) ^ (2 ^ (3 * kB) + 2 ^ (2 * kB))) *
            (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 8 + 4)) :=
        (pow_le_pow_left₀ hT_nn hstep1' 2).trans htail_L
      let E2b : ℕ := 2 ^ (3 * kB) + 2 ^ (2 * kB) + 2 ^ 8 + 4
      have hexp2b : (Real.log x) ^ E2b / L ≤ 1 / (Real.log x) ^ (2 * A) := by
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
        rw [← Real.rpow_natCast (Real.log x) E2b, ← Real.rpow_add hlogx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hExp2b
      have hrew : ((8 * c₂ * x / L) * (C_ls * Real.log x) ^ (2 ^ (3 * kB) + 2 ^ (2 * kB))) *
            (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 8 + 4)) =
          16 * c₂ * (X_max : ℝ) * x * C_ls ^ E2b * ((Real.log x) ^ E2b / L) := by
        dsimp [E2b]; rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      rw [hrew] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hexp2b (by positivity))
      have hpow2A : (Real.log x) ^ (2 * A) = ((Real.log x) ^ A) ^ 2 := by
        rw [show (2 : ℝ) * A = A * ((2 : ℕ) : ℝ) by norm_num; ring,
          Real.rpow_mul hlogx_pos.le, Real.rpow_natCast]
      rw [hpow2A, mul_one_div] at h2
      rw [div_pow]
      refine h2.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      have hcoeff : 16 * c₂ * (4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ E2b ≤ (100 * B_const) ^ 2 := by
        have hC1 : C_ls ^ E2b ≤ (C_ls + 4) ^ (E_div + 24) :=
          (pow_le_pow_left₀ (by linarith only [hCls_ge4]) (by linarith only) _).trans
            (pow_le_pow_right₀ (by linarith only [hCls_ge4]) hExp2b_nat)
        have hA1 : 4 * c₂ * C_ls ^ E2b * 1 * 1 ≤ B_const :=
          hB_ge (4 * c₂) (C_ls ^ E2b) 1 1 (by positivity) (by positivity) zero_le_one zero_le_one
            (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) hC1
            (by linarith only [hCsm, hCpow1])
            (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
        have hA2 : (4 * c₂ + (a.natAbs : ℝ) + 6) * 1 * 1 * 1 ≤ B_const :=
          hB_ge (4 * c₂ + (a.natAbs : ℝ) + 6) 1 1 1 (by positivity) zero_le_one zero_le_one zero_le_one
            le_rfl (one_le_pow₀ (by linarith only [hCls_ge4]))
            (by linarith only [hCsm, hCpow1])
            (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
        have hprod := mul_le_mul hA1 hA2 (by positivity) hBconst_pos.le
        have hrew1 : 16 * c₂ * (4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ E2b =
            4 * ((4 * c₂ * C_ls ^ E2b * 1 * 1) * ((4 * c₂ + (a.natAbs : ℝ) + 6) * 1 * 1 * 1)) := by ring
        have hrew2 : (100 * B_const) ^ 2 = 10000 * (B_const * B_const) := by ring
        have hBsq_nn : 0 ≤ B_const * B_const := mul_self_nonneg B_const
        linarith only [hprod, hrew1, hrew2, hBsq_nn]
      calc 16 * c₂ * (X_max : ℝ) * x * C_ls ^ E2b
          ≤ 16 * c₂ * ((4 * c₂ + (a.natAbs : ℝ) + 6) * x) * x * C_ls ^ E2b := by
            have h1' := mul_le_mul_of_nonneg_left hXmaxR (by positivity : 0 ≤ 16 * c₂)
            have h2' := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ x * C_ls ^ E2b)
            linarith only [h2']
        _ = (16 * c₂ * (4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ E2b) * x ^ 2 := by ring
        _ ≤ (100 * B_const) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
        _ = (100 * B_const * x) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_tot (by positivity)

  have hcase2c : T_ap (fun m n => ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧
        (Real.log x) ^ D_cut < ((m * n).divisors.card : ℝ)) ≤
      100 * B_const * x / (Real.log x) ^ A := by
    let P2c (m n : ℕ) : Prop := ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧
      (Real.log x) ^ D_cut < ((m * n).divisors.card : ℝ)
    have hstep1 := hswap_drop P2c (fun _ _ _ _ h => h.1)
    have hstep1' : T_ap P2c ≤ ∑ mn ∈ (dyadicIoc M ×ˢ dyadicIoc N).filter
          (fun mn => ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a ∧ ‖α mn.2‖ ≤ L ∧ ‖β mn.1‖ ≤ L ∧
            (Real.log x) ^ D_cut < ((mn.1 * mn.2).divisors.card : ℝ)),
        ‖α mn.2‖ * ‖β mn.1‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) := by
      refine hstep1.trans_eq (Finset.sum_congr ?_ (fun _ _ => rfl))
      ext mn; simp only [Finset.mem_filter, P2c]
    have htail_D := rough_moduli_tail_D (D_cut := D_cut) hx hCls_ge4 hL_ge1 hXmax1 hXb_add hlogXmax hmn_le_Xb α β
    have hexp_c : L ^ 2 * (Real.log x) ^ (2 ^ 4) / (Real.log x) ^ D_cut ≤ 1 / (Real.log x) ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
      dsimp only [L]
      rw [← Real.rpow_natCast ((Real.log x) ^ K) 2, ← Real.rpow_mul hlogx_pos.le,
          ← Real.rpow_natCast (Real.log x) (2 ^ 4), ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
      refine Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le ?_
      have h2K : K * ((2 : ℕ) : ℝ) = 2 * K := by norm_num; ring
      linarith only [h2K, hExp2c]
    calc T_ap P2c
        ≤ (L ^ 2 / (Real.log x) ^ D_cut) * (2 * (X_max : ℝ) * (C_ls * Real.log x) ^ (2 ^ 4)) :=
          hstep1'.trans htail_D
      _ = 2 * (X_max : ℝ) * C_ls ^ (2 ^ 4) * (L ^ 2 * (Real.log x) ^ (2 ^ 4) / (Real.log x) ^ D_cut) := by
          rw [mul_pow]; ring
      _ ≤ 2 * (X_max : ℝ) * C_ls ^ (2 ^ 4) * (1 / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hexp_c (by positivity)
      _ ≤ 100 * B_const * x / (Real.log x) ^ A := by
          rw [mul_one_div]
          apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hlogx_pos A).le
          have hC1 : C_ls ^ (2 ^ 4) ≤ (C_ls + 4) ^ (E_div + 24) :=
            (pow_le_pow_left₀ (by linarith only [hCls_ge4]) (by linarith only) _).trans
              (pow_le_pow_right₀ (by linarith only [hCls_ge4]) (Nat.le_trans (by decide) (Nat.le_add_left 24 E_div)))
          have hB_ge' : (4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ (2 ^ 4) * 1 * 1 ≤ B_const :=
            hB_ge (4 * c₂ + (a.natAbs : ℝ) + 6) (C_ls ^ (2 ^ 4)) 1 1 (by positivity) (by positivity) zero_le_one zero_le_one
              le_rfl hC1 (by linarith only [hCsm, hCpow1])
              (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
          have hX1 : 2 * (X_max : ℝ) * C_ls ^ (2 ^ 4) ≤ 2 * B_const * x := by
            calc 2 * (X_max : ℝ) * C_ls ^ (2 ^ 4)
                ≤ 2 * ((4 * c₂ + (a.natAbs : ℝ) + 6) * x) * C_ls ^ (2 ^ 4) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXmaxR (by norm_num)) (by positivity)
              _ = 2 * ((4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ (2 ^ 4) * 1 * 1) * x := by ring
              _ ≤ 2 * B_const * x := mul_le_mul_of_nonneg_right (by linarith only [hB_ge']) hx0.le
          have hBx_nn : 0 ≤ B_const * x := mul_nonneg hBconst_pos.le hx0.le
          linarith only [hX1, hBx_nn]

  have hcase2d : T_ap (fun m n => ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧
        ((m * n).divisors.card : ℝ) ≤ (Real.log x) ^ D_cut) ≤
      100 * B_const * x / (Real.log x) ^ A := by
    let P2d (m n : ℕ) : Prop := ((m * n : ℕ) : ℤ) ≠ a ∧ ‖α n‖ ≤ L ∧ ‖β m‖ ≤ L ∧
      ((m * n).divisors.card : ℝ) ≤ (Real.log x) ^ D_cut
    have hinner_d : ∀ q₁ ∈ Qset1, ∀ q₂ ∈ Qset2,
        (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
          if P2d m n ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0) ≤
        L ^ 2 * (Real.log x) ^ D_cut * ((X_max : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) + 1) := by
      intro q₁ hq₁ q₂ hq₂
      let S_qq := (dyadicIoc M ×ˢ dyadicIoc N).filter
        (fun mn => P2d mn.1 mn.2 ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a))
      let B_qq := (Finset.Icc 1 X_max).filter (fun b : ℕ => ((q₁ * q₂ : ℕ) : ℤ) ∣ ((b : ℤ) - a))
      have hmaps : ∀ mn ∈ S_qq, mn.1 * mn.2 ∈ B_qq := by
        intro mn hmn
        obtain ⟨hmnP, _, hdvd⟩ := Finset.mem_filter.mp hmn
        obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmnP
        obtain ⟨h1, h2⟩ := hmn_le_X mn.1 hm mn.2 hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hdvd⟩
      have heq_sum : (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
            if P2d m n ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0) =
          ∑ mn ∈ S_qq, ‖α mn.2‖ * ‖β mn.1‖ := by
        have hprodL : (∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N,
              if P2d m n ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) then ‖α n‖ * ‖β m‖ else 0) =
            ∑ mn ∈ dyadicIoc M ×ˢ dyadicIoc N,
              if P2d mn.1 mn.2 ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
              then ‖α mn.2‖ * ‖β mn.1‖ else 0 :=
          (Finset.sum_product (s := dyadicIoc M) (t := dyadicIoc N)
            (f := fun mn : ℕ × ℕ => if P2d mn.1 mn.2 ∧ ((q₁ * q₂ : ℕ) : ℤ) ∣ (((mn.1 * mn.2 : ℕ) : ℤ) - a)
              then ‖α mn.2‖ * ‖β mn.1‖ else 0)).symm
        rw [hprodL, Finset.sum_filter]
      rw [heq_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
      have hper_b : ∀ b ∈ B_qq, (∑ mn ∈ S_qq.filter (fun mn => mn.1 * mn.2 = b), ‖α mn.2‖ * ‖β mn.1‖) ≤
          L ^ 2 * (Real.log x) ^ D_cut := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        by_cases hleD : (b.divisors.card : ℝ) ≤ (Real.log x) ^ D_cut
        · have hterm : ∀ mn ∈ S_qq.filter (fun mn => mn.1 * mn.2 = b), ‖α mn.2‖ * ‖β mn.1‖ ≤ L ^ 2 := by
            intro mn hmn
            have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hmn).1).2.1
            calc ‖α mn.2‖ * ‖β mn.1‖ ≤ L * L := mul_le_mul hP.2.1 hP.2.2.1 (norm_nonneg _) (by linarith only [hL_ge1])
              _ = L ^ 2 := (sq L).symm
          have hsub : S_qq.filter (fun mn => mn.1 * mn.2 = b) ⊆
              (dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b) :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          have hcard : (((S_qq.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) ≤ (b.divisors.card : ℝ) :=
            (show (((S_qq.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) ≤
              (((dyadicIoc M ×ˢ dyadicIoc N).filter (fun mn => mn.1 * mn.2 = b)).card : ℝ) by
              exact_mod_cast Finset.card_le_card hsub).trans (hfib_mn_card b hb1)
          calc (∑ mn ∈ S_qq.filter (fun mn => mn.1 * mn.2 = b), ‖α mn.2‖ * ‖β mn.1‖)
              ≤ (((S_qq.filter (fun mn => mn.1 * mn.2 = b)).card : ℝ)) * L ^ 2 := by
                simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
            _ ≤ (Real.log x) ^ D_cut * L ^ 2 :=
                mul_le_mul_of_nonneg_right (hcard.trans hleD) (by positivity)
            _ = L ^ 2 * (Real.log x) ^ D_cut := mul_comm _ _
        · have hemp : S_qq.filter (fun mn => mn.1 * mn.2 = b) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro mn hmn
            obtain ⟨hmnS, heq⟩ := Finset.mem_filter.mp hmn
            have hD := (Finset.mem_filter.mp hmnS).2.1.2.2.2
            rw [heq] at hD; exact hleD hD
          rw [hemp, Finset.sum_empty]; positivity
      have hq1_pos : 1 ≤ q₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg Q₁ (Finset.mem_filter.mp hq₁).1)).1
      have hq2_pos : 1 ≤ q₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg Q₂ (Finset.mem_filter.mp hq₂).1)).1
      have hBcard : (B_qq.card : ℝ) ≤ (X_max : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) + 1 := by
        have h1 : B_qq.card ≤ X_max / (q₁ * q₂) + 1 :=
          disp_card_ap_Icc_le X_max (q₁ * q₂) (Nat.mul_pos hq1_pos hq2_pos) a
        have h2 : ((X_max / (q₁ * q₂) : ℕ) : ℝ) ≤ (X_max : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X_max (q₁ * q₂)
        have h1R : (B_qq.card : ℝ) ≤ ((X_max / (q₁ * q₂) : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith only [h1R, h2]
      calc (∑ b ∈ B_qq, ∑ mn ∈ S_qq.filter (fun mn => mn.1 * mn.2 = b), ‖α mn.2‖ * ‖β mn.1‖)
          ≤ (B_qq.card : ℝ) * (L ^ 2 * (Real.log x) ^ D_cut) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hper_b
        _ ≤ ((X_max : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) + 1) * (L ^ 2 * (Real.log x) ^ D_cut) :=
            mul_le_mul_of_nonneg_right hBcard (by positivity)
        _ = L ^ 2 * (Real.log x) ^ D_cut * ((X_max : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) + 1) := mul_comm _ _
    have hQ1_sub : Qset1 ⊆ Finset.Icc 1 X_max := fun q hq =>
      Finset.Icc_subset_Icc_right hQ1_le_X (dyadicIoc_subset_Icc_nonneg Q₁ (Finset.mem_filter.mp hq).1)
    have hQ2_sub : Qset2 ⊆ Finset.Icc 1 X_max := fun q hq =>
      Finset.Icc_subset_Icc_right hQ2_le_X (dyadicIoc_subset_Icc_nonneg Q₂ (Finset.mem_filter.mp hq).1)
    have hinv_bad_sum : (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) ≤
        2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm := by
      have hpw : ∀ q₁ ∈ Qset1, ∀ q₂ ∈ Qset2,
          (if isBad q₁ q₂ then (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) ≤
          (if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁ : ℝ) else 0) * ((1 : ℝ) / (q₂ : ℝ)) +
          ((1 : ℝ) / (q₁ : ℝ)) * (if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂ : ℝ) else 0) := by
        intro q₁ _ q₂ _
        by_cases hb : isBad q₁ q₂
        · simp only [hb, ite_true]
          rcases hb with hb1 | hb2
          · simp only [hb1, ite_true]
            have hnn : 0 ≤ ((1 : ℝ) / (q₁ : ℝ)) *
                (if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ) then (1 : ℝ) / (q₂ : ℝ) else 0) := by
              split_ifs <;> positivity
            linarith only [hnn, show (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) = ((1 : ℝ) / (q₁ : ℝ)) * ((1 : ℝ) / (q₂ : ℝ)) by ring]
          · simp only [hb2, ite_true]
            have hnn : 0 ≤ (if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) then (1 : ℝ) / (q₁ : ℝ) else 0) *
                ((1 : ℝ) / (q₂ : ℝ)) := by split_ifs <;> positivity
            linarith only [hnn, show (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) = ((1 : ℝ) / (q₁ : ℝ)) * ((1 : ℝ) / (q₂ : ℝ)) by ring]
        · simp only [hb, ite_false]
          exact add_nonneg
            (mul_nonneg (by split_ifs <;> positivity) (by positivity))
            (mul_nonneg (by positivity) (by split_ifs <;> positivity))
      have hharm : (∑ q ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q : ℝ)) ≤ C_ls * Real.log x :=
        (ExceptionalModuli.sum_inv_nat_le_one_add_log X_max hXmax1).trans h1logXmax
      calc (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0)
          ≤ (∑ q₁ ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)), (1 : ℝ) / (q₁ : ℝ)) *
              (∑ q₂ ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q₂ : ℝ)) +
            (∑ q₁ ∈ Finset.Icc 1 X_max, (1 : ℝ) / (q₁ : ℝ)) *
              (∑ q₂ ∈ (Finset.Icc 1 X_max).filter (fun q => y0Param x ≤ (smoothPart (z0Param x) q : ℝ)), (1 : ℝ) / (q₂ : ℝ)) := by
            refine (Finset.sum_le_sum (fun q₁ hq₁ => Finset.sum_le_sum (fun q₂ hq₂ => hpw q₁ hq₁ q₂ hq₂))).trans ?_
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            refine add_le_add ?_ ?_
            · refine mul_le_mul ?_ (Finset.sum_le_sum_of_subset_of_nonneg hQ2_sub (fun _ _ _ => by positivity))
                (Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.sum_nonneg (fun _ _ => by positivity))
              conv_rhs => rw [Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg hQ1_sub (fun _ _ _ => by split_ifs <;> positivity)
            · refine mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg hQ1_sub (fun _ _ _ => by positivity)) ?_
                (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (Finset.sum_nonneg (fun _ _ => by positivity))
              conv_rhs => rw [Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg hQ2_sub (fun _ _ _ => by split_ifs <;> positivity)
        _ ≤ (C_sm * (C_ls * Real.log x) / (Real.log x) ^ A_sm) * (C_ls * Real.log x) +
            (C_ls * Real.log x) * (C_sm * (C_ls * Real.log x) / (Real.log x) ^ A_sm) := add_le_add

              (mul_le_mul hbad_inv_q hharm (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
              (mul_le_mul hharm hbad_inv_q (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
        _ = 2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm := by ring
    have hcardQ : (Qset1.card : ℝ) * (Qset2.card : ℝ) ≤ 4 * x ^ (1 - ε) := by
      have hc1 : (Qset1.card : ℝ) ≤ 2 * Q₁ := by
        have h1 : Qset1.card ≤ (Finset.Icc 1 ⌊2 * Q₁⌋₊).card :=
          Finset.card_le_card (fun q hq => dyadicIoc_subset_Icc_nonneg Q₁ (Finset.mem_filter.mp hq).1)
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact (by exact_mod_cast h1 : (Qset1.card : ℝ) ≤ (⌊2 * Q₁⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hc2 : (Qset2.card : ℝ) ≤ 2 * Q₂ := by
        have h1 : Qset2.card ≤ (Finset.Icc 1 ⌊2 * Q₂⌋₊).card :=
          Finset.card_le_card (fun q hq => dyadicIoc_subset_Icc_nonneg Q₂ (Finset.mem_filter.mp hq).1)
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact (by exact_mod_cast h1 : (Qset2.card : ℝ) ≤ (⌊2 * Q₂⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      calc (Qset1.card : ℝ) * (Qset2.card : ℝ) ≤ (2 * Q₁) * (2 * Q₂) :=
            mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (Q₁ * Q₂) := by ring
        _ ≤ 4 * x ^ (1 - ε) := mul_le_mul_of_nonneg_left hQprod (by norm_num)
    have htot_d : T_ap P2d ≤
        L ^ 2 * (Real.log x) ^ D_cut *
          ((X_max : ℝ) * (2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm) + 4 * x ^ (1 - ε)) := by
      calc T_ap P2d
          ≤ ∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then
              L ^ 2 * (Real.log x) ^ D_cut * ((X_max : ℝ) * ((1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) + 1) else 0 := by
            apply Finset.sum_le_sum; intro q₁ hq₁
            apply Finset.sum_le_sum; intro q₂ hq₂
            split_ifs
            · rw [mul_one_div]; convert hinner_d q₁ hq₁ q₂ hq₂
            · exact le_rfl
        _ ≤ L ^ 2 * (Real.log x) ^ D_cut *
              ((X_max : ℝ) * (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) +
                (Qset1.card : ℝ) * (Qset2.card : ℝ)) := by
            have h1 : (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) else 0) ≤
                (Qset1.card : ℝ) * (Qset2.card : ℝ) := by
              calc (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) else 0)
                  ≤ ∑ _q₁ ∈ Qset1, ∑ _q₂ ∈ Qset2, (1 : ℝ) :=
                    Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num))
                _ = (Qset1.card : ℝ) * (Qset2.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
            have hsplit : (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then
                L ^ 2 * (Real.log x) ^ D_cut * ((X_max : ℝ) * ((1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) + 1) else 0) =
                L ^ 2 * (Real.log x) ^ D_cut *
                  ((X_max : ℝ) * (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) else 0) +
                    (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then (1 : ℝ) else 0)) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro q₁ _
              apply Finset.sum_congr rfl; intro q₂ _
              split_ifs <;> ring
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hinv_bad_sum (Nat.cast_nonneg _)) hcardQ) (by positivity)
    have hL2D : L ^ 2 * (Real.log x) ^ D_cut = (Real.log x) ^ (2 * K + D_cut) := by
      dsimp [L]
      rw [← Real.rpow_natCast ((Real.log x) ^ K) 2, ← Real.rpow_mul hlogx_pos.le,
          ← Real.rpow_add hlogx_pos]
      congr 1; push_cast; ring
    have ht1 : L ^ 2 * (Real.log x) ^ D_cut *
        ((X_max : ℝ) * (2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm)) ≤
        50 * B_const * x / (Real.log x) ^ A := by
      have hexp1 : (Real.log x) ^ (2 * K + D_cut) * (Real.log x) ^ 2 / (Real.log x) ^ A_sm ≤ 1 / (Real.log x) ^ A := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
        refine Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le ?_
        push_cast; linarith only [hExp2d1]
      rw [hL2D]
      calc (Real.log x) ^ (2 * K + D_cut) * ((X_max : ℝ) * (2 * C_sm * (C_ls * Real.log x) ^ 2 / (Real.log x) ^ A_sm))
          = (2 * (X_max : ℝ) * C_sm * C_ls ^ 2) *
              ((Real.log x) ^ (2 * K + D_cut) * (Real.log x) ^ 2 / (Real.log x) ^ A_sm) := by
            rw [mul_pow]; ring
        _ ≤ (2 * (X_max : ℝ) * C_sm * C_ls ^ 2) * (1 / (Real.log x) ^ A) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ 50 * B_const * x / (Real.log x) ^ A := by
            rw [mul_one_div]
            apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hlogx_pos A).le
            have hC1 : C_ls ^ 2 ≤ (C_ls + 4) ^ (E_div + 24) :=
              (pow_le_pow_left₀ (by linarith only [hCls_ge4]) (by linarith only) 2).trans
                (pow_le_pow_right₀ (by linarith only [hCls_ge4]) (Nat.le_trans (by decide) (Nat.le_add_left 24 E_div)))
            have hB_ge' : (4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ 2 * C_sm * 1 ≤ B_const :=
              hB_ge (4 * c₂ + (a.natAbs : ℝ) + 6) (C_ls ^ 2) C_sm 1
                (by positivity) (by positivity) hCsm.le zero_le_one
                le_rfl hC1 (by linarith only [hCpow1])
                (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
            have hcomb : 2 * (X_max : ℝ) * C_sm * C_ls ^ 2 ≤ 2 * B_const * x := by
              calc 2 * (X_max : ℝ) * C_sm * C_ls ^ 2
                  ≤ 2 * ((4 * c₂ + (a.natAbs : ℝ) + 6) * x) * C_sm * C_ls ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hXmaxR (by norm_num)) hCsm.le) (by positivity)
                _ = 2 * ((4 * c₂ + (a.natAbs : ℝ) + 6) * C_ls ^ 2 * C_sm * 1) * x := by ring
                _ ≤ 2 * B_const * x := mul_le_mul_of_nonneg_right (by linarith only [hB_ge']) hx0.le
            have hBx_nn : 0 ≤ B_const * x := mul_nonneg hBconst_pos.le hx0.le
            linarith only [hcomb, hBx_nn]
    have ht2 : L ^ 2 * (Real.log x) ^ D_cut * (4 * x ^ (1 - ε)) ≤ 50 * B_const * x / (Real.log x) ^ A := by
      rw [hL2D, le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
      have hlog_pow : (Real.log x) ^ (2 * K + D_cut) * (Real.log x) ^ A ≤ C_pow * x ^ ε := by
        rw [← Real.rpow_add hlogx_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hExp2d2).trans (hpow_all x hx)
      calc (Real.log x) ^ (2 * K + D_cut) * (4 * x ^ (1 - ε)) * (Real.log x) ^ A
          = 4 * x ^ (1 - ε) * ((Real.log x) ^ (2 * K + D_cut) * (Real.log x) ^ A) := by ring
        _ ≤ 4 * x ^ (1 - ε) * (C_pow * x ^ ε) := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = 4 * C_pow * (x ^ (1 - ε) * x ^ ε) := by ring
        _ = 4 * C_pow * x := by rw [← Real.rpow_add hx0]; simp
        _ ≤ 50 * B_const * x := by
            refine mul_le_mul_of_nonneg_right ?_ hx0.le
            have hm2 : 1 * 1 * C_pow * 1 ≤ B_const :=
              hB_ge 1 1 C_pow 1 zero_le_one zero_le_one (by linarith only [hCpow1]) zero_le_one
                (by linarith only [hc₂, Nat.cast_nonneg (α := ℝ) a.natAbs])
                (one_le_pow₀ (by linarith only [hCls_ge4]))
                (by linarith only [hCsm])
                (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
            linarith only [hm2, hBconst_pos]
    have hadd50 : 50 * B_const * x / (Real.log x) ^ A + 50 * B_const * x / (Real.log x) ^ A =
        100 * B_const * x / (Real.log x) ^ A := by ring
    exact htot_d.trans (by rw [mul_add]; exact (add_le_add ht1 ht2).trans_eq hadd50)
  have hnn_fin : 0 ≤ B_const * x / (Real.log x) ^ A := by positivity
  have hpart2_le : (∑ q₁ ∈ Qset1, ∑ q₂ ∈ Qset2, if isBad q₁ q₂ then
      ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) - a then ‖α n‖ * ‖β m‖ else 0 else 0) ≤
      400 * B_const * x / (Real.log x) ^ A := by
    have h400 : (((100 * B_const * x / (Real.log x) ^ A + 100 * B_const * x / (Real.log x) ^ A) +
        100 * B_const * x / (Real.log x) ^ A) + 100 * B_const * x / (Real.log x) ^ A) =
        400 * B_const * x / (Real.log x) ^ A := by ring
    exact hpart2_split.trans ((add_le_add (add_le_add (add_le_add hcase2a hcase2b) hcase2c) hcase2d).trans_eq h400)
  have h500_le : 400 * B_const * x / (Real.log x) ^ A + 100 * B_const * x / (Real.log x) ^ A ≤
      1000 * B_const * x / (Real.log x) ^ A := by
    have h1 : 400 * B_const * x / (Real.log x) ^ A + 100 * B_const * x / (Real.log x) ^ A =
        500 * (B_const * x / (Real.log x) ^ A) := by ring
    have h2 : 1000 * B_const * x / (Real.log x) ^ A =
        1000 * (B_const * x / (Real.log x) ^ A) := by ring
    rw [h1, h2]; linarith only [hnn_fin]
  exact hsplit_tot.trans ((add_le_add hpart2_le hpart1).trans h500_le)




theorem rough_moduli_bilinear_tail
    (a : ℤ) (ha : a ≠ 0) (ε A B₀ c₂ : ℝ)
    (hε : 0 < ε) (hA : 0 < A) (hB₀ : 1 ≤ B₀) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x →
        (1 : ℝ) / 2 ≤ Q₁ → (1 : ℝ) / 2 ≤ Q₂ → 1 ≤ N → 1 ≤ M →
        N * M ≤ c₂ * x →
        Q₁ * Q₂ ≤ x ^ (1 - ε) →
        ∀ (α β : ℕ → ℂ), DivisorBounded B₀ α → DivisorBounded B₀ β →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              (if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨
                  y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
               then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
            C * x / (Real.log x) ^ A := by
  obtain ⟨E_div, hE_div⟩ : ∃ E_div : ℕ, E_div = 2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 10 := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = 2 * A + (E_div : ℝ) + 4 := ⟨_, rfl⟩
  obtain ⟨D_cut, hD_def⟩ : ∃ D_cut : ℝ, D_cut = 2 * K + A + 2 ^ 4 + 10 := ⟨_, rfl⟩
  obtain ⟨A_sm, hAsm_def⟩ : ∃ A_sm : ℝ, A_sm = A + 2 * K + D_cut + 6 := ⟨_, rfl⟩
  obtain ⟨A_pow, hApow_def⟩ : ∃ A_pow : ℝ, A_pow = A + 2 * K + D_cut + 4 := ⟨_, rfl⟩
  have hK_pos : 0 < K := by rw [hK_def]; positivity
  have hD_pos : 0 < D_cut := by rw [hD_def]; positivity
  have hAsm_pos : 0 < A_sm := by rw [hAsm_def]; positivity
  have hApow_pos : 0 < A_pow := by rw [hApow_def]; positivity
  obtain ⟨C_sm, hCsm, hsm_bd⟩ := sum_smooth_inv_ge_y0 hAsm_pos
  have hpow_o : Tendsto (fun x : ℝ => (Real.log x) ^ A_pow / x ^ ε) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / A_pow by positivity)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (ε / A_pow)) ^ A_pow)
        atTop (𝓝 ((0 : ℝ) ^ A_pow)) :=
      Tendsto.rpow_const h1 (Or.inr hApow_pos.le)
    rw [Real.zero_rpow hApow_pos.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.div_rpow hlogx (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hApow_pos.ne']
  obtain ⟨X_pow, hX_pow⟩ := eventually_atTop.mp (hpow_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨C_pow, hCpow_def⟩ : ∃ C_pow : ℝ, C_pow = max 1 ((Real.log (max 16 X_pow)) ^ A_pow) := ⟨_, rfl⟩
  have hpow_all : ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A_pow ≤ C_pow * x ^ ε := by
    intro x hx
    rw [hCpow_def]
    by_cases hbig : max 16 X_pow ≤ x
    · have hlt := hX_pow x ((le_max_right 16 X_pow).trans hbig)
      have h1 := ((div_lt_one (Real.rpow_pos_of_pos (by linarith) ε)).mp hlt).le
      exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
    · have hxle : x ≤ max 16 X_pow := (not_le.mp hbig).le
      have hlog : (Real.log x) ^ A_pow ≤ (Real.log (max 16 X_pow)) ^ A_pow :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hxle) hApow_pos.le
      have hxe : 1 ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
      exact hlog.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hxe))
  obtain ⟨C_ls, hCls_def⟩ : ∃ C_ls : ℝ, C_ls = max 4 (Real.log (4 * c₂ + (a.natAbs : ℝ) + 6) + 3) := ⟨_, rfl⟩
  have hls : ∀ x : ℝ, 16 ≤ x →
      Real.log ((⌊(4 * c₂ + 4) * x⌋₊ + a.natAbs + 1 : ℕ) : ℝ) + 1 ≤ C_ls * Real.log x := by
    intro x hx
    rw [hCls_def]
    have hlogx_gt1 : 1 < Real.log x := by
      have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
      simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
    have hle : ((⌊(4 * c₂ + 4) * x⌋₊ + a.natAbs + 1 : ℕ) : ℝ) ≤ (4 * c₂ + (a.natAbs : ℝ) + 6) * x := by
      push_cast
      have hfl : (⌊(4 * c₂ + 4) * x⌋₊ : ℝ) ≤ (4 * c₂ + 4) * x := Nat.floor_le (by positivity)
      nlinarith
    have hlog_le : Real.log ((⌊(4 * c₂ + 4) * x⌋₊ + a.natAbs + 1 : ℕ) : ℝ) ≤
        Real.log (4 * c₂ + (a.natAbs : ℝ) + 6) + Real.log x := by
      calc Real.log ((⌊(4 * c₂ + 4) * x⌋₊ + a.natAbs + 1 : ℕ) : ℝ)
          ≤ Real.log ((4 * c₂ + (a.natAbs : ℝ) + 6) * x) := Real.log_le_log (by positivity) hle
        _ = Real.log (4 * c₂ + (a.natAbs : ℝ) + 6) + Real.log x := Real.log_mul (by positivity) (by linarith)
    have hC1 : Real.log (4 * c₂ + (a.natAbs : ℝ) + 6) + 3 ≤ max 4 (Real.log (4 * c₂ + (a.natAbs : ℝ) + 6) + 3) := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log (4 * c₂ + (a.natAbs : ℝ) + 6) := Real.log_nonneg (by linarith)
    nlinarith
  have hCls_ge4 : 4 ≤ C_ls := by rw [hCls_def]; exact le_max_left _ _
  have hCpow1 : 1 ≤ C_pow := by rw [hCpow_def]; exact le_max_left _ _
  obtain ⟨B_const, hB_def⟩ : ∃ B_const : ℝ, B_const = roughModuliBConst a c₂ C_ls C_sm C_pow ⌈B₀⌉₊ E_div := ⟨_, rfl⟩
  have hBconst_pos : 0 < B_const := by rw [hB_def]; unfold roughModuliBConst; positivity
  have hExp1_nat : 3 + 2 * 2 ^ ⌈B₀⌉₊ ≤ E_div + 24 := by
    have h1 : 2 ^ ⌈B₀⌉₊ ≤ 2 ^ (2 * ⌈B₀⌉₊) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ ⌈B₀⌉₊ ≤ 2 ^ (3 * ⌈B₀⌉₊) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) ≤ E_div := by
      rw [hE_div]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    omega
  have hExp1 : ((3 + 2 * 2 ^ ⌈B₀⌉₊ : ℕ) : ℝ) + A ≤ A_sm := by
    have hnat : 3 + 2 * 2 ^ ⌈B₀⌉₊ ≤ 4 * E_div := by
      have h1 : 2 ^ ⌈B₀⌉₊ ≤ 2 ^ (2 * ⌈B₀⌉₊) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ ⌈B₀⌉₊ ≤ 2 ^ (3 * ⌈B₀⌉₊) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 10 ≤ E_div := by
        rw [hE_div]
        exact Nat.add_le_add_right (Nat.le_add_right _ _) 10
      have h4 : E_div ≤ 4 * E_div := Nat.le_mul_of_pos_left E_div (by decide)
      omega
    have hcast : ((3 + 2 * 2 ^ ⌈B₀⌉₊ : ℕ) : ℝ) ≤ (4 * E_div : ℝ) := by exact_mod_cast hnat
    linarith only [hA, hcast, hAsm_def, hD_def, hK_def]
  have hExp2b_nat : 2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 4 ≤ E_div + 24 := by rw [hE_div]; omega
  have hExp2b : ((2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 4 : ℕ) : ℝ) + 2 * A ≤ K := by
    have hnat : 2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 4 ≤ E_div := by rw [hE_div]; omega
    have hcast : ((2 ^ (3 * ⌈B₀⌉₊) + 2 ^ (2 * ⌈B₀⌉₊) + 2 ^ 8 + 4 : ℕ) : ℝ) ≤ (E_div : ℝ) := by exact_mod_cast hnat
    linarith only [hcast, hK_def]
  have hExp2c : 2 * K + ((2 ^ 4 : ℕ) : ℝ) + A ≤ D_cut := by
    have h16 : ((2 ^ 4 : ℕ) : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    linarith only [h16, hD_def]
  have hExp2d1 : 2 * K + D_cut + 2 + A ≤ A_sm := by linarith only [hAsm_def]
  have hExp2d2 : 2 * K + D_cut + A ≤ A_pow := by linarith only [hApow_def]
  have hA_le_Apow : A ≤ A_pow := by linarith only [hK_pos, hD_pos, hApow_def]
  have hB_ge : ∀ a1 a2 a3 a4 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 →
      a1 ≤ 4 * c₂ + (a.natAbs : ℝ) + 6 →
      a2 ≤ (C_ls + 4) ^ (E_div + 24) →
      a3 ≤ C_sm + C_pow + 10 →
      a4 ≤ ((a.natAbs : ℝ) + 2) ^ (2 * ⌈B₀⌉₊ + 4) →
      a1 * a2 * a3 * a4 ≤ B_const := by
    intro a1 a2 a3 a4 ha1 ha2 ha3 ha4 h1 h2 h3 h4
    rw [hB_def]; unfold roughModuliBConst
    have hm1 := mul_le_mul h1 h2 ha2 (by positivity)
    have hm2 := mul_le_mul hm1 h3 ha3 (by positivity)
    exact mul_le_mul hm2 h4 ha4 (by positivity)
  exact ⟨1000 * B_const, by positivity,
    rough_moduli_bilinear_tail_core ha hε hA hB₀ hc₂ hK_pos hD_pos hCsm hCpow1 hCls_ge4 hBconst_pos
      hExp1 hExp1_nat hExp2b hExp2b_nat hExp2c hExp2d1 hExp2d2 hA_le_Apow hsm_bd hpow_all hls hB_ge⟩

end RoughModuli




section BarbanDavenportHalberstam


end BarbanDavenportHalberstam
end
end Conjectures.Goldbach.Maynard11over21
