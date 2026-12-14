import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.BoxBounds
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailCuts

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation/BoxBounds.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Use an unrestricted interval estimate and a lower bound on the long side.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma long_box_I {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (Z X' : ℕ) (_hZ : Z ≤ X') (hX2 : X' ≤ p ^ 2) (hlog : 1 ≤ Real.log (p : ℝ))
    (eu ev : Fin j → ℕ) (r r₀ : Fin j) (hLong : X' < p * 2 ^ (ev r₀)) :
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      (((∏ i : Fin j, 2 ^ (eu i)) * (∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, 2 ^ (ev i)) : ℕ) : ℝ) *
        (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  let BvRest := Fintype.piFinset (fun i : {i : Fin j // i ≠ r₀} => dyad X' (ev i.1))
  let combine : (Fin j → ℕ) → ({i : Fin j // i ≠ r₀} → ℕ) → ℕ → (Fin j → ℕ) :=
    fun _ v' y i => if h : i = r₀ then y else v' ⟨i, h⟩
  have hsplit_v : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        (if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0) =
      ∑ v' ∈ BvRest, ∑ y ∈ dyad X' (ev r₀),
        (if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
        else 0) := by
    intro u _
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun v _ => (fun i : {i : Fin j // i ≠ r₀} => v i.1, v r₀)) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Fintype.mem_piFinset] at hv
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hv i.1), hv r₀⟩
    · intro v₁ _ v₂ _ heq
      funext i
      by_cases h : i = r₀
      · subst h; exact congrArg Prod.snd heq
      · exact congrFun (congrArg Prod.fst heq) ⟨i, h⟩
    · intro p0 hp0
      have ⟨hp1, hp2⟩ := Finset.mem_product.mp hp0
      rw [Fintype.mem_piFinset] at hp1
      refine ⟨fun i => if h : i = r₀ then p0.2 else p0.1 ⟨i, h⟩, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i; split_ifs with h
        · subst h; exact hp2
        · exact hp1 ⟨i, h⟩
      · ext i
        · simp [i.2]
        · simp
    · intro v _
      have hprod : ∏ i : Fin j, v i = (∏ i : {i : Fin j // i ≠ r₀}, v i.1) * v r₀ := by
        rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ r₀), mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hvr : (if h : r = r₀ then v r₀ else v r) = v r := by
        by_cases h : r = r₀
        · subst h; simp
        · simp [h]
      rw [hprod, hvr]
  rw [Finset.sum_congr rfl hsplit_v]
  refine le_trans (norm_sum_le _ _) ?_
  have houter_le : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ‖∑ v' ∈ BvRest, ∑ y ∈ dyad X' (ev r₀),
        if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
        else 0‖ ≤
      (BvRest.card : ℝ) * (1 + 2 * Real.log (p : ℝ)) ^ 2 *
        Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
    intro u hu
    rw [Fintype.mem_piFinset] at hu
    refine le_trans (norm_sum_le _ _) ?_
    have hper_v' : ∀ v' ∈ BvRest,
        ‖∑ y ∈ dyad X' (ev r₀),
          if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
          else 0‖ ≤
        (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
      intro v' hv'
      rw [Fintype.mem_piFinset] at hv'
      let d := (∏ i : Fin j, u i) * (∏ i : {i : Fin j // i ≠ r₀}, v' i)
      have hd_pos : 1 ≤ d := by
        dsimp only [d]
        have h1 : 1 ≤ ∏ i : Fin j, u i := Finset.one_le_prod (fun i _ => by
          have hb := dyad_mem_bounds (hu i); have := Nat.one_le_pow (eu i) 2 (by norm_num); omega)
        have h2 : 1 ≤ ∏ i : {i : Fin j // i ≠ r₀}, v' i := Finset.one_le_prod (fun i _ => by
          have hb := dyad_mem_bounds (hv' i); have := Nat.one_le_pow (ev i.1) 2 (by norm_num); omega)
        exact Nat.mul_pos h1 h2
      by_cases hdX : X' < d * 2 ^ (ev r₀)
      · have hz : ∑ y ∈ dyad X' (ev r₀),
            (if (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                  Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p))
            else 0) = 0 := by
          refine Finset.sum_eq_zero (fun y hy => ?_)

          have hgt : ¬ (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X' := by
            have h1 : d * 2 ^ (ev r₀) ≤ d * y := Nat.mul_le_mul_left d (dyad_mem_bounds hy).1
            rw [← mul_assoc]; exact (hdX.trans_le h1).not_ge
          rw [ite_eq_right hgt]
        rw [hz, norm_zero]; positivity
      · have hd_lt_p : d < p := Nat.lt_of_mul_lt_mul_right ((le_of_not_gt hdX).trans_lt hLong)
        have hd_ne : (d : ZMod p) ≠ 0 := by
          intro hz; have hv := ZMod.val_natCast_of_lt hd_lt_p; rw [hz, ZMod.val_zero] at hv; omega
        have hcd : c * (d : ZMod p) ≠ 0 := mul_ne_zero hc hd_ne
        let A := 2 ^ (ev r₀)
        let B := min (min (2 ^ (ev r₀ + 1)) (X' + 1)) (X' / d + 1)
        have hA1 : 1 ≤ A := Nat.one_le_pow _ 2 (by norm_num)
        have hBp : B ≤ p ^ 2 + 1 := by dsimp only [B]; omega
        have hmu_le : |∏ i : Fin j, (ArithmeticFunction.moebius (u i) : ℝ)| ≤ 1 :=
          abs_prod_moebius_le_one Finset.univ u
        have hfilt_eq : (dyad X' (ev r₀)).filter
            (fun y => (∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) ≤ X') = Finset.Ico A B := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_Ico, dyad, A, B]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmul⟩
            have hdy : d * y ≤ X' := by dsimp only [d]; rwa [mul_assoc]
            have hle : y ≤ X' / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hdy)
            exact ⟨h1, Nat.lt_min.mpr ⟨h2, by omega⟩⟩
          · rintro ⟨h1, h2⟩
            have ⟨h2a, h2b⟩ := Nat.lt_min.mp h2
            refine ⟨⟨h1, h2a⟩, ?_⟩
            have hle : y ≤ X' / d := by omega
            have hdy : d * y ≤ X' := le_trans (Nat.mul_le_mul_left d hle) (Nat.mul_div_le X' d)
            dsimp only [d] at hdy; rwa [← mul_assoc]
        rw [← Finset.sum_filter, hfilt_eq]
        have hmuC : ∀ y, (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : {i : Fin j // i ≠ r₀}, v' i) * y) : ℕ) : ZMod p)) =
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) : ℝ) : ℂ) *
              (((Real.log ((if h : r = r₀ then y else v' ⟨r, h⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p ((c * (d : ZMod p)) * (y : ZMod p))) := by
          intro y
          push_cast
          have harg : c * ((∏ i : Fin j, (u i : ZMod p)) * ((∏ i : {i : Fin j // i ≠ r₀}, (v' i : ZMod p)) * (y : ZMod p))) =
              c * (d : ZMod p) * (y : ZMod p) := by dsimp only [d]; push_cast; ring
          rw [harg]; ring
        simp_rw [hmuC]
        rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hmu_le) ?_
        by_cases hrr₀ : r = r₀
        · simp only [hrr₀, ↓reduceDIte]
          exact long_log_interval hcd hA1 hBp hlog
        · simp only [hrr₀, ↓reduceDIte]
          have hv := dyad_mem_bounds (hv' ⟨r, hrr₀⟩)
          exact long_const_interval hcd A B _ ((Nat.one_le_pow _ 2 (by norm_num)).trans hv.1)
            (hv.2.2.trans hX2) hlog

    refine le_trans (Finset.sum_le_sum hper_v') ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl
  refine le_trans (Finset.sum_le_sum houter_le) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_u : ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) ≤
      ((∏ i : Fin j, 2 ^ (eu i) : ℕ) : ℝ) := by
    rw [Fintype.card_piFinset]
    exact_mod_cast Finset.prod_le_prod (fun i _ => dyad_card_le Z (eu i))
  have hcard_v : (BvRest.card : ℝ) ≤
      ((∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, 2 ^ (ev i) : ℕ) : ℝ) := by
    dsimp only [BvRest]
    rw [Fintype.card_piFinset]
    have hprod_eq : ∏ i : {i : Fin j // i ≠ r₀}, (dyad X' (ev i.1)).card =
        ∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, (dyad X' (ev i)).card := by
      refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hprod_eq]
    exact_mod_cast Finset.prod_le_prod (fun i _ => dyad_card_le X' (ev i))
  have hmul_card := mul_le_mul hcard_u hcard_v (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  push_cast
  have hnn : 0 ≤ (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
    positivity
  calc ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) *
        ((BvRest.card : ℝ) * (1 + 2 * Real.log (p : ℝ)) ^ 2 *
          Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)))
      = (((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) * (BvRest.card : ℝ)) *
          ((1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by ring
    _ ≤ ((∏ i : Fin j, ((2 : ℝ) ^ (eu i))) *
          (∏ i ∈ (Finset.univ : Finset (Fin j)).erase r₀, ((2 : ℝ) ^ (ev i)))) *
          ((1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
        exact mul_le_mul_of_nonneg_right (by simpa using hmul_card) hnn
    _ = _ := by ring

end KmsFkm.Medium

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation/BoxBounds.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- Bound the two sides separately to allow products exceeding p.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma long_box_I2 {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {j : ℕ} (Z X' T : ℕ) (_hZ : Z ≤ X') (hX2 : X' ≤ p ^ 2) (hT : 1 ≤ T)
    (eu ev : Fin j → ℕ) (r r₁ r₂ : Fin j) (hr12 : r₁ ≠ r₂) (hrr2 : r ≠ r₂)
    (hLong : X' < p * 2 ^ (ev r₁)) (hb₁ : 2 ^ (ev r₁ + 1) ≤ p) (hb₂ : 2 ^ (ev r₂ + 1) ≤ p)
    {C_d ε : ℝ} (hCd : 0 < C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    let D : ℕ := (∏ i : Fin j, 2 ^ (eu i)) *
      (∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i))
    let N₁ : ℕ := 2 ^ (ev r₁)
    let N₂ : ℕ := 2 ^ (ev r₂)
    ‖∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0‖ ≤
      (1 + 2 * Real.log (p : ℝ)) ^ 2 *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          ((((D * N₁ * N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) +
            (D : ℝ) * (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / (T : ℝ) + (X' : ℝ) / (N₁ : ℝ) + 2 * (D : ℝ) * (N₁ : ℝ))) := by
  intro D N₁ N₂
  have hp : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hN₁_pos : 1 ≤ N₁ := Nat.one_le_pow _ 2 (by norm_num)
  have hD_pos : 1 ≤ D := by
    dsimp only [D]
    exact Nat.mul_pos (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
      (Finset.one_le_prod (fun i _ => Nat.one_le_pow _ 2 (by norm_num)))
  let Srest := {i : Fin j // i ≠ r₁ ∧ i ≠ r₂}
  let BvRest := Fintype.piFinset (fun i : Srest => dyad X' (ev i.1))
  have hsplit_v : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∑ v ∈ Fintype.piFinset (fun i : Fin j => dyad X' (ev i)),
        (if (∏ i, u i) * (∏ i, v i) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) * Real.log (v r : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * (∏ i, v i) : ℕ) : ZMod p))
        else 0) =
      ∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
        (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
        else 0) := by
    intro u _
    have hprod_sum : ∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
          (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
          else 0) =
        ∑ q ∈ BvRest ×ˢ (dyad X' (ev r₁) ×ˢ dyad X' (ev r₂)),
          (if (∏ i, u i) * ((∏ i : Srest, q.1 i) * (q.2.1 * q.2.2)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then q.2.1 else q.1 ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, q.1 i) * (q.2.1 * q.2.2)) : ℕ) : ZMod p))
          else 0) := by
      symm
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_product _ _ _)
    rw [hprod_sum]
    refine Finset.sum_bij (fun v _ => (fun i : Srest => v i.1, (v r₁, v r₂))) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Fintype.mem_piFinset] at hv
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hv i.1),
        Finset.mem_product.mpr ⟨hv r₁, hv r₂⟩⟩
    · intro v₁ _ v₂ _ heq
      funext i
      by_cases h1 : i = r₁
      · subst h1; exact congrArg (fun p => p.2.1) heq
      · by_cases h2 : i = r₂
        · subst h2; exact congrArg (fun p => p.2.2) heq
        · exact congrFun (congrArg Prod.fst heq) ⟨i, h1, h2⟩
    · intro q hq
      have ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have ⟨hq21, hq22⟩ := Finset.mem_product.mp hq2
      rw [Fintype.mem_piFinset] at hq1
      refine ⟨fun i => if h1 : i = r₁ then q.2.1 else if h2 : i = r₂ then q.2.2 else q.1 ⟨i, h1, h2⟩, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        split_ifs with h1 h2
        · subst h1; exact hq21
        · subst h2; exact hq22
        · exact hq1 ⟨i, h1, h2⟩
      · refine Prod.ext (funext (fun i => ?_)) (Prod.ext ?_ ?_)
        · simp [i.2.1, i.2.2]
        · simp
        · simp [hr12.symm]
    · intro v _
      have hprod : ∏ i : Fin j, v i = (∏ i : Srest, v i.1) * (v r₁ * v r₂) := by
        have hmem2 : r₂ ∈ (Finset.univ : Finset (Fin j)).erase r₁ :=
          Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ r₁),
            ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin j)).erase r₁) v hmem2]
        have hbij : ∏ i : Srest, v i.1 =
            ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, v i := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨⟨i, h2.1, h1.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hbij]; ring
      have hvr : (if h : r = r₁ then v r₁ else v r) = v r := by
        by_cases h : r = r₁
        · subst h; simp
        · simp [h]
      rw [hprod, hvr]
  rw [Finset.sum_congr rfl hsplit_v]
  refine le_trans (norm_sum_le _ _) ?_
  have hper_uv : ∀ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
      ∀ v' ∈ BvRest,
      ‖∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
        if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
              Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
            normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
        else 0‖ ≤
      (1 + 2 * Real.log (p : ℝ)) ^ 2 *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
            (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ))) := by
    intro u hu v' hv'
    rw [Fintype.mem_piFinset] at hu hv'
    let d := (∏ i : Fin j, u i) * (∏ i : Srest, v' i)
    have hd_ge_D : D ≤ d := by
      dsimp only [D, d]
      have h1 : ∏ i : Fin j, 2 ^ (eu i) ≤ ∏ i : Fin j, u i :=
        Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hu i)).1)
      have h2 : ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i) ≤
          ∏ i : Srest, v' i := by
        have hbij : ∏ i : Srest, 2 ^ (ev i.1) =
            ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i) := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨⟨i, h2.1, h1.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [← hbij]
        exact Finset.prod_le_prod (fun i _ => (dyad_mem_bounds (hv' i)).1)
      exact Nat.mul_le_mul h1 h2
    have hd_pos : 1 ≤ d := le_trans hD_pos hd_ge_D
    by_cases hdX : X' < d * 2 ^ (ev r₁)
    · have hz : ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
          (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
          else 0) = 0 := by
        refine Finset.sum_eq_zero (fun y₁ hy₁ => Finset.sum_eq_zero (fun y₂ hy₂ => ?_))
        have hy2 : 0 < y₂ :=
          lt_of_lt_of_le (Nat.one_le_pow _ 2 (by norm_num)) (dyad_mem_bounds hy₂).1

        have hgt : ¬ (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' := by
          have h2 : d * 2 ^ (ev r₁) ≤ d * (y₁ * y₂) :=
            Nat.mul_le_mul_left d ((dyad_mem_bounds hy₁).1.trans (Nat.le_mul_of_pos_right _ hy2))
          rw [← mul_assoc]; exact (hdX.trans_le h2).not_ge
        rw [ite_eq_right hgt]
      rw [hz, norm_zero]; positivity
    · have hd_lt_p : d < p := Nat.lt_of_mul_lt_mul_right ((le_of_not_gt hdX).trans_lt hLong)
      have hd_ne : (d : ZMod p) ≠ 0 := by
        intro hz; have hv := ZMod.val_natCast_of_lt hd_lt_p; rw [hz, ZMod.val_zero] at hv; omega
      have hcd : c * (d : ZMod p) ≠ 0 := mul_ne_zero hc hd_ne
      have hmu_le : |∏ i : Fin j, (ArithmeticFunction.moebius (u i) : ℝ)| ≤ 1 :=
        abs_prod_moebius_le_one Finset.univ u
      have hiff : ∀ y₁ y₂, ((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' ↔ y₁ * y₂ ≤ X' / d) := by
        intro y₁ y₂
        rw [Nat.le_div_iff_mul_le hd_pos, mul_comm (y₁ * y₂) d]
        dsimp only [d]; rw [mul_assoc]
      let useLog : Bool := decide (r = r₁)
      have hrew : ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
            (if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                  Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
            else 0) =
          (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) : ℝ) : ℂ) *
            ((if h : r = r₁ then (1 : ℂ) else ((Real.log (v' ⟨r, h, hrr2⟩ : ℝ) : ℝ) : ℂ)) *
              ∑ y₁ ∈ dyad X' (ev r₁),
                (if useLog then ((Real.log (y₁ : ℝ) : ℝ) : ℂ) else 1) *
                  ∑ y₂ ∈ (dyad X' (ev r₂)).filter (fun y₂ => y₁ * y₂ ≤ X' / d),
                    normKl p ((c * (d : ZMod p)) * (y₁ : ZMod p) * (y₂ : ZMod p))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₂ _ => ?_)
        by_cases hle : (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X'
        · have hle' : y₁ * y₂ ≤ X' / d := (hiff y₁ y₂).mp hle
          simp only [hle, hle', ↓reduceIte]
          have harg : c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p) =
              c * (d : ZMod p) * (y₁ : ZMod p) * (y₂ : ZMod p) := by
            dsimp only [d]; push_cast; ring
          rw [harg]
          by_cases hr1 : r = r₁
          · simp only [useLog, hr1, decide_true, ↓reduceDIte, ↓reduceIte]; push_cast; ring
          · simp only [useLog, hr1, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; push_cast; ring
        · have hle' : ¬ y₁ * y₂ ≤ X' / d := fun h => hle ((hiff y₁ y₂).mpr h)
          simp only [hle, hle', ↓reduceIte, mul_zero]
      rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (mul_le_of_le_one_left (by positivity) hmu_le) ?_
      have hlog_pref : ‖(if h : r = r₁ then (1 : ℂ) else ((Real.log (v' ⟨r, h, hrr2⟩ : ℝ) : ℝ) : ℂ))‖ ≤
          1 + 2 * Real.log (p : ℝ) := by
        split_ifs with hr1
        · rw [norm_one]; linarith
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have hvb := dyad_mem_bounds (hv' ⟨r, hr1, hrr2⟩)
          have hv1 : (1 : ℝ) ≤ (v' ⟨r, hr1, hrr2⟩ : ℝ) := by
            have := Nat.one_le_pow (ev r) 2 (by norm_num); exact_mod_cast (show 1 ≤ v' ⟨r, hr1, hrr2⟩ by omega)
          have hvle := Real.log_le_log (show (0 : ℝ) < (v' ⟨r, hr1, hrr2⟩ : ℝ) by linarith)
            (show (v' ⟨r, hr1, hrr2⟩ : ℝ) ≤ (p : ℝ) ^ 2 by exact_mod_cast hvb.2.2.trans hX2)
          rw [Real.log_pow] at hvle
          norm_num only [Nat.cast_ofNat] at hvle

          rw [abs_of_nonneg (Real.log_nonneg hv1)]; linarith
      let N₁' := min (2 ^ (ev r₁ + 1)) (X' + 1)
      let N₂' := min (2 ^ (ev r₂ + 1)) (X' + 1)
      have hhyp := long_I2_hyperbola hcd (X' / d) N₁ N₁' N₂ N₂' T
        hN₁_pos (by dsimp only [N₁']; omega)
        (by dsimp only [N₁', N₁]; rw [pow_succ]; omega)
        (by dsimp only [N₂']; omega)
        hT useLog hCd hε hDiv
      have hL1_le : ((N₁' - N₁ : ℕ) : ℝ) ≤ (N₁ : ℝ) := by
        dsimp only [N₁', N₁]; exact_mod_cast (show min (2 ^ (ev r₁ + 1)) (X' + 1) - 2 ^ (ev r₁) ≤ 2 ^ (ev r₁) by rw [pow_succ]; omega)
      have hL2_le : ((N₂' - N₂ : ℕ) : ℝ) ≤ (N₂ : ℝ) := by
        dsimp only [N₂', N₂]; exact_mod_cast (show min (2 ^ (ev r₂ + 1)) (X' + 1) - 2 ^ (ev r₂) ≤ 2 ^ (ev r₂) by rw [pow_succ]; omega)
      have hXd_le : ((X' / d : ℕ) : ℝ) ≤ (X' : ℝ) / (D : ℝ) := by
        have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        calc ((X' / d : ℕ) : ℝ) ≤ (X' : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self X' d
          _ ≤ (X' : ℝ) / (D : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg X') hD_posR (by exact_mod_cast hd_ge_D)
      have hbdry_le : ((N₁' - N₁ : ℕ) : ℝ) * (((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
            ((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2) ≤
          (X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ) := by
        have hN₁R : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁_pos
        have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
        have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have h1 : ((N₁' - N₁ : ℕ) : ℝ) * (((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              ((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2) ≤
            (N₁ : ℝ) * (((X' : ℝ) / (D : ℝ)) / ((N₁ : ℝ) * (T : ℝ)) +
              ((X' : ℝ) / (D : ℝ)) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2) := by
          gcongr
        refine le_trans h1 (le_of_eq ?_)
        field_simp [hN₁R.ne', hTR.ne', hDR.ne']
      have hmain_le : 4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((N₁' - N₁ : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * (((N₁' - N₁ : ℕ) : ℝ) * (((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
            ((X' / d : ℕ) : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2)) ≤
          4 * C_d * (p : ℝ) ^ (2 * ε) *
            (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
              (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ)) := by
        gcongr
      calc ‖(if h : r = r₁ then (1 : ℂ) else ((Real.log (v' ⟨r, h, hrr2⟩ : ℝ) : ℝ) : ℂ))‖ *
            ‖∑ y₁ ∈ dyad X' (ev r₁),
              (if useLog then ((Real.log (y₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ y₂ ∈ (dyad X' (ev r₂)).filter (fun y₂ => y₁ * y₂ ≤ X' / d),
                  normKl p ((c * (d : ZMod p)) * (y₁ : ZMod p) * (y₂ : ZMod p))‖
          ≤ (1 + 2 * Real.log (p : ℝ)) * ((1 + 2 * Real.log (p : ℝ)) *
              (4 * C_d * (p : ℝ) ^ (2 * ε) *
                (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
                  (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
                2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ)))) :=
            mul_le_mul hlog_pref (le_trans hhyp (mul_le_mul_of_nonneg_left hmain_le (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hsum_bd : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
        ‖∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
          if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
            (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
              normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
          else 0‖ ≤
      (D : ℝ) * ((1 + 2 * Real.log (p : ℝ)) ^ 2 *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
            (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ)))) := by
    have hstep1 : ∑ u ∈ Fintype.piFinset (fun i : Fin j => dyad Z (eu i)),
          ‖∑ v' ∈ BvRest, ∑ y₁ ∈ dyad X' (ev r₁), ∑ y₂ ∈ dyad X' (ev r₂),
            if (∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) ≤ X' then
              (((∏ i, (ArithmeticFunction.moebius (u i) : ℝ)) *
                  Real.log ((if h : r = r₁ then y₁ else v' ⟨r, h, hrr2⟩ : ℕ) : ℝ) : ℝ) : ℂ) *
                normKl p (c * (((∏ i, u i) * ((∏ i : Srest, v' i) * (y₁ * y₂)) : ℕ) : ZMod p))
            else 0‖ ≤
        ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) * ((BvRest.card : ℝ) *
          ((1 + 2 * Real.log (p : ℝ)) ^ 2 *
            (4 * C_d * (p : ℝ) ^ (2 * ε) *
              (((N₁ : ℝ) * (N₂ : ℝ)) / Real.sqrt (p : ℝ) +
                (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
              2 * ((X' : ℝ) / ((D : ℝ) * (T : ℝ)) + (X' : ℝ) / ((D : ℝ) * (N₁ : ℝ)) + 2 * (N₁ : ℝ))))) := by
      refine le_trans (Finset.sum_le_sum (fun u hu => le_trans (norm_sum_le _ _)
        (le_trans (Finset.sum_le_sum (fun v' hv' => hper_uv u hu v' hv'))
          (by rw [Finset.sum_const, nsmul_eq_mul])))) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_D : ((Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card : ℝ) * (BvRest.card : ℝ) ≤ (D : ℝ) := by
      have hcu : (Fintype.piFinset (fun i : Fin j => dyad Z (eu i))).card ≤ ∏ i : Fin j, 2 ^ (eu i) := by
        rw [Fintype.card_piFinset]; exact Finset.prod_le_prod (fun i _ => dyad_card_le Z (eu i))
      have hcv : BvRest.card ≤ ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, 2 ^ (ev i) := by
        dsimp only [BvRest]; rw [Fintype.card_piFinset]
        have hbij : ∏ i : Srest, (dyad X' (ev i.1)).card =
            ∏ i ∈ ((Finset.univ : Finset (Fin j)).erase r₁).erase r₂, (dyad X' (ev i)).card := by
          refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_erase.mpr ⟨i.2.2, Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩
          · intro i₁ _ i₂ _ h; exact Subtype.ext h
          · intro i hi
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            exact ⟨⟨i, h2.1, h1.1⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        exact Finset.prod_le_prod (fun i _ => dyad_card_le X' (ev i))
      exact_mod_cast Nat.mul_le_mul hcu hcv
    refine le_trans hstep1 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard_D (by positivity)
  refine le_trans hsum_bd (le_of_eq ?_)
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  push_cast
  field_simp [hDR]

end KmsFkm.Medium
