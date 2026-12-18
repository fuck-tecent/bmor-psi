import Mathlib
import Conjectures.BenGreen.U4Lower.GaussBall

open Finset Real MeasureTheory

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

/-! ### Part 3: Cube count lower bound via tilted truncated discrete Gaussian -/

/-- Chebyshev tail bound for a product distribution on `Fin M → I_T` with weights `w(a)`. -/
lemma tilted_annulus_card_ge (M T : ℕ) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (t : ℝ) (ht : 0 < t) (R2 η : ℝ) (hR2 : 0 < R2) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hmu_lo : (1 - 2.5 * η) * R2 / (M : ℝ) ≤
      (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)) /
      (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2)))
    (hmu_hi :
      (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)) /
      (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2)) ≤
      (1 - 1.5 * η) * R2 / (M : ℝ))
    (hvar_le :
      (M : ℝ) *
        ((∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)) /
         (∑ a ∈ Finset.Ioo (-(T : ℤ)) (T : ℤ), Real.exp (-t * (a : ℝ) ^ 2))) ≤
      (1 / 2) * (0.5 * η * R2) ^ 2) :
    let I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
    let Z := ∑ a ∈ I_T, Real.exp (-t * (a : ℝ) ^ 2)
    let S_ann := (Fintype.piFinset fun _ : Fin M => I_T).filter fun v =>
      ∑ k : Fin M, ((v k : ℝ) ^ 2) ≤ (1 - η) * R2
    (1 / 2 : ℝ) * Real.exp (t * (1 - 3 * η) * R2) * Z ^ M ≤ (S_ann.card : ℝ) := by
  intro I_T Z S_ann
  have h0_mem : (0 : ℤ) ∈ I_T := by simp only [I_T, Finset.mem_Ioo]; omega
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨0, h0_mem⟩
  let box : Finset (Fin M → ℤ) := Fintype.piFinset fun _ : Fin M => I_T
  let w : ℤ → ℝ := fun a => Real.exp (-t * (a : ℝ) ^ 2) / Z
  have hw_nonneg : ∀ a, 0 ≤ w a := fun a => by positivity
  have hw_sum : ∑ a ∈ I_T, w a = 1 := by
    simp only [w, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  let W : (Fin M → ℤ) → ℝ := fun v => ∏ k : Fin M, w (v k)
  have hW_nonneg : ∀ v, 0 ≤ W v := fun v => Finset.prod_nonneg fun k _ => hw_nonneg (v k)
  have hW_sum : ∑ v ∈ box, W v = 1 := by
    have : ∑ v ∈ box, ∏ k : Fin M, w (v k) = ∏ _k : Fin M, ∑ a ∈ I_T, w a :=
      (Finset.prod_univ_sum (t := fun _ : Fin M => I_T) (f := fun _ a => w a)).symm
    rw [this, Finset.prod_congr rfl fun _ _ => hw_sum, Finset.prod_const_one]
  let μ : ℝ := ∑ a ∈ I_T, (a : ℝ) ^ 2 * w a
  let m4 : ℝ := ∑ a ∈ I_T, (a : ℝ) ^ 4 * w a
  have hμ_eq : μ = (∑ a ∈ I_T, (a : ℝ) ^ 2 * Real.exp (-t * (a : ℝ) ^ 2)) / Z := by
    simp only [μ, w, ← mul_div_assoc, ← Finset.sum_div]
  have hm4_eq : m4 = (∑ a ∈ I_T, (a : ℝ) ^ 4 * Real.exp (-t * (a : ℝ) ^ 2)) / Z := by
    simp only [m4, w, ← mul_div_assoc, ← Finset.sum_div]
  -- Compute variance `∑_{v ∈ box} W(v) * (∑_k (v_k^2 - μ))^2 = M * ∑_a w(a) (a^2 - μ)^2 ≤ M * m4`.
  have hcent : ∀ i : Fin M, ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) * w a = 0 := by
    intro _
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, mul_one]
    exact sub_self μ
  have hvar_eq : ∑ v ∈ box, W v * (∑ k : Fin M, ((v k : ℝ) ^ 2 - μ)) ^ 2 =
      (M : ℝ) * ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) ^ 2 * w a := by
    have hexpand : ∀ v : Fin M → ℤ,
        (∑ k : Fin M, ((v k : ℝ) ^ 2 - μ)) ^ 2 =
          ∑ k : Fin M, ∑ j : Fin M, ((v k : ℝ) ^ 2 - μ) * ((v j : ℝ) ^ 2 - μ) := by
      intro v; rw [sq, Finset.sum_mul_sum]
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin M,
        ∑ v ∈ box, ∑ j : Fin M, W v * (((v k : ℝ) ^ 2 - μ) * ((v j : ℝ) ^ 2 - μ)) =
          ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) ^ 2 * w a := by
      intro k
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin M,
          ∑ v ∈ box, W v * (((v k : ℝ) ^ 2 - μ) * ((v j : ℝ) ^ 2 - μ)) =
            if j = k then ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) ^ 2 * w a else 0 := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          let f : Fin M → ℤ → ℝ := fun i a => if i = j then ((a : ℝ) ^ 2 - μ) ^ 2 * w a else w a
          have hprod : ∀ v : Fin M → ℤ,
              W v * (((v j : ℝ) ^ 2 - μ) * ((v j : ℝ) ^ 2 - μ)) = ∏ i : Fin M, f i (v i) := by
            intro v
            rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (v i)) (Finset.mem_univ j)]
            have hW' : W v = w (v j) * ∏ i ∈ Finset.univ.erase j, w (v i) :=
              (Finset.mul_prod_erase Finset.univ (fun i => w (v i)) (Finset.mem_univ j)).symm
            rw [hW']
            have hrest : ∏ i ∈ Finset.univ.erase j, f i (v i) =
                ∏ i ∈ Finset.univ.erase j, w (v i) :=
              Finset.prod_congr rfl fun i hi => by simp [f, Finset.ne_of_mem_erase hi]
            rw [hrest]; simp only [f, ↓reduceIte]; ring
          simp_rw [hprod]
          have := (Finset.prod_univ_sum (t := fun _ : Fin M => I_T) (f := f)).symm
          change ∑ v ∈ box, ∏ i : Fin M, f i (v i) = _
          rw [this, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest : ∏ i ∈ Finset.univ.erase j, ∑ a ∈ I_T, f i a = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            simp [f, Finset.ne_of_mem_erase hi, hw_sum]
          rw [hrest, mul_one]; simp [f]
        · simp only [hjk, ↓reduceIte]
          let f : Fin M → ℤ → ℝ := fun i a =>
            if i = k then ((a : ℝ) ^ 2 - μ) * w a
            else if i = j then ((a : ℝ) ^ 2 - μ) * w a
            else w a
          have hprod : ∀ v : Fin M → ℤ,
              W v * (((v k : ℝ) ^ 2 - μ) * ((v j : ℝ) ^ 2 - μ)) = ∏ i : Fin M, f i (v i) := by
            intro v
            have h1 : ∏ i : Fin M, f i (v i) =
                f k (v k) * (f j (v j) * ∏ i ∈ (Finset.univ.erase k).erase j, f i (v i)) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
                ← Finset.mul_prod_erase (Finset.univ.erase k) _
                  (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
            have h2 : W v =
                w (v k) * (w (v j) * ∏ i ∈ (Finset.univ.erase k).erase j, w (v i)) := by
              dsimp only [W]
              rw [← Finset.mul_prod_erase Finset.univ (fun i => w (v i)) (Finset.mem_univ k),
                ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i => w (v i))
                  (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
            rw [h1, h2]
            have hrest : ∏ i ∈ (Finset.univ.erase k).erase j, f i (v i) =
                ∏ i ∈ (Finset.univ.erase k).erase j, w (v i) :=
              Finset.prod_congr rfl fun i hi => by
                have hi1 : i ≠ j := Finset.ne_of_mem_erase hi
                have hi2 : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
                simp [f, hi1, hi2]
            rw [hrest]
            have hkj : k ≠ j := Ne.symm hjk
            simp only [f, ↓reduceIte, hjk]
            ring
          simp_rw [hprod]
          have := (Finset.prod_univ_sum (t := fun _ : Fin M => I_T) (f := f)).symm
          change ∑ v ∈ box, ∏ i : Fin M, f i (v i) = 0
          rw [this]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          simp only [f, ↓reduceIte]
          exact hcent k
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hvar_le_m4 : ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) ^ 2 * w a ≤ m4 := by
    have h1 : ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) ^ 2 * w a = m4 - μ ^ 2 := by
      have hexp : ∀ a : ℤ, ((a : ℝ) ^ 2 - μ) ^ 2 * w a =
          (a : ℝ) ^ 4 * w a - 2 * μ * ((a : ℝ) ^ 2 * w a) + μ ^ 2 * w a := fun a => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hw_sum]
      change m4 - 2 * μ * μ + μ ^ 2 * 1 = m4 - μ ^ 2
      ring
    linarith [sq_nonneg μ]
  -- Define the annulus `E_ann ⊆ S_ann`.
  let E_ann := box.filter fun v =>
    (1 - 3 * η) * R2 ≤ ∑ k : Fin M, ((v k : ℝ) ^ 2) ∧
    ∑ k : Fin M, ((v k : ℝ) ^ 2) ≤ (1 - η) * R2
  let E_bad := box.filter fun v =>
    ¬ ((1 - 3 * η) * R2 ≤ ∑ k : Fin M, ((v k : ℝ) ^ 2) ∧
       ∑ k : Fin M, ((v k : ℝ) ^ 2) ≤ (1 - η) * R2)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMμ_lo : (1 - 2.5 * η) * R2 ≤ (M : ℝ) * μ := by
    rw [hμ_eq]; exact (div_le_iff₀ hMpos).mp hmu_lo |> fun h => by linarith
  have hMμ_hi : (M : ℝ) * μ ≤ (1 - 1.5 * η) * R2 := by
    rw [hμ_eq]; exact (le_div_iff₀ hMpos).mp hmu_hi |> fun h => by linarith
  have hbad_dev : ∀ v ∈ E_bad,
      (0.5 * η * R2) ^ 2 ≤ (∑ k : Fin M, ((v k : ℝ) ^ 2 - μ)) ^ 2 := by
    intro v hv
    have hnot := (Finset.mem_filter.mp hv).2
    have hsum_eq : ∑ k : Fin M, ((v k : ℝ) ^ 2 - μ) =
        (∑ k : Fin M, (v k : ℝ) ^ 2) - (M : ℝ) * μ := by
      simp [Finset.sum_sub_distrib]
    rw [hsum_eq]
    by_cases h1 : ∑ k : Fin M, (v k : ℝ) ^ 2 < (1 - 3 * η) * R2
    · nlinarith
    · have h2 : (1 - η) * R2 < ∑ k : Fin M, (v k : ℝ) ^ 2 := by
        push Not at h1
        by_contra hle; exact hnot ⟨h1, le_of_not_gt hle⟩
      nlinarith
  have hW_bad : ∑ v ∈ E_bad, W v ≤ 1 / 2 := by
    have hc : 0 < (0.5 * η * R2) ^ 2 := by positivity
    have h1 : (0.5 * η * R2) ^ 2 * ∑ v ∈ E_bad, W v ≤
        ∑ v ∈ box, W v * (∑ k : Fin M, ((v k : ℝ) ^ 2 - μ)) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ E_bad, (0.5 * η * R2) ^ 2 * W v
          ≤ ∑ v ∈ E_bad, W v * (∑ k : Fin M, ((v k : ℝ) ^ 2 - μ)) ^ 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (hbad_dev v hv) (hW_nonneg v)
        _ ≤ ∑ v ∈ box, W v * (∑ k : Fin M, ((v k : ℝ) ^ 2 - μ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ =>
              mul_nonneg (hW_nonneg v) (sq_nonneg _)
    rw [hvar_eq] at h1
    have h2 : (M : ℝ) * ∑ a ∈ I_T, ((a : ℝ) ^ 2 - μ) ^ 2 * w a ≤ (M : ℝ) * m4 :=
      mul_le_mul_of_nonneg_left hvar_le_m4 hMpos.le
    rw [hm4_eq] at h2
    have h3 : (0.5 * η * R2) ^ 2 * ∑ v ∈ E_bad, W v ≤ (1 / 2) * (0.5 * η * R2) ^ 2 :=
      le_trans h1 (le_trans h2 hvar_le)
    nlinarith
  have hW_ann : (1 / 2 : ℝ) ≤ ∑ v ∈ E_ann, W v := by
    have hpart := Finset.sum_filter_add_sum_filter_not box
      (fun v => (1 - 3 * η) * R2 ≤ ∑ k : Fin M, ((v k : ℝ) ^ 2) ∧
                ∑ k : Fin M, ((v k : ℝ) ^ 2) ≤ (1 - η) * R2) W
    change (∑ v ∈ E_ann, W v) + (∑ v ∈ E_bad, W v) = ∑ v ∈ box, W v at hpart
    linarith
  -- Tilt back: `W v = exp(-t ∑ v_k^2) / Z^M ≤ exp(-t (1 - 3η) R2) / Z^M` on `E_ann`.
  have hW_point : ∀ v ∈ E_ann, W v ≤ Real.exp (-t * (1 - 3 * η) * R2) / Z ^ M := by
    intro v hv
    have hlo := (Finset.mem_filter.mp hv).2.1
    have hWeq : W v = Real.exp (-t * ∑ k : Fin M, ((v k : ℝ) ^ 2)) / Z ^ M := by
      simp only [W, w, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    rw [hWeq]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  have hE_sub : E_ann ⊆ S_ann := fun v hv => by
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.2⟩
  have hbound : (1 / 2 : ℝ) ≤ (E_ann.card : ℝ) * (Real.exp (-t * (1 - 3 * η) * R2) / Z ^ M) := by
    calc (1 / 2 : ℝ)
        ≤ ∑ v ∈ E_ann, W v := hW_ann
      _ ≤ ∑ _v ∈ E_ann, (Real.exp (-t * (1 - 3 * η) * R2) / Z ^ M) := Finset.sum_le_sum hW_point
      _ = (E_ann.card : ℝ) * (Real.exp (-t * (1 - 3 * η) * R2) / Z ^ M) := by simp
  have hZM : 0 < Z ^ M := pow_pos hZ_pos M
  have hexp_mul : Real.exp (t * (1 - 3 * η) * R2) * Real.exp (-t * (1 - 3 * η) * R2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hE_ge : (1 / 2 : ℝ) * Real.exp (t * (1 - 3 * η) * R2) * Z ^ M ≤ (E_ann.card : ℝ) := by
    set cE : ℝ := (E_ann.card : ℝ)
    set ex : ℝ := Real.exp (t * (1 - 3 * η) * R2)
    set exn : ℝ := Real.exp (-t * (1 - 3 * η) * R2)
    set zm : ℝ := Z ^ M
    have h1 := mul_le_mul_of_nonneg_left hbound (mul_pos (Real.exp_pos (t * (1 - 3 * η) * R2)) hZM).le
    have h2 : ex * zm * (cE * (exn / zm)) = cE := by
      calc ex * zm * (cE * (exn / zm))
          = cE * (ex * exn) * (zm / zm) := by ring
        _ = cE * 1 * 1 := by rw [hexp_mul, div_self hZM.ne']
        _ = cE := by ring
    change ex * zm * (1 / 2) ≤ ex * zm * (cE * (exn / zm)) at h1
    rw [h2] at h1
    linarith
  exact le_trans hE_ge (by exact_mod_cast Finset.card_le_card hE_sub)

/-- Helper for `near_orthogonal_card_ge`: average squared inner product of two distinct blocks
over the annulus `S_ann` via sign-flips and cyclic shifts. -/
private lemma near_orthogonal_pair_avg (d n T : ℕ) (hn : 1 ≤ n)
    (R2 : ℝ) (hR2 : 0 < R2) (a b : Fin (d + 1)) (hab : a ≠ b) :
    let I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
    let S_ann := (Fintype.piFinset fun _ : Fin (d + 1) × Fin (2 * n) => I_T).filter fun v =>
      ∑ c : Fin (d + 1), ∑ i : Fin (2 * n), ((v (c, i) : ℝ) ^ 2) ≤ R2
    ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 ≤
      (S_ann.card : ℝ) * (R2 ^ 2 / (2 * n : ℝ)) := by
  intro I_T S_ann
  have : NeZero (2 * n) := ⟨by omega⟩
  let act : (Fin (2 * n) → Bool) → Fin (2 * n) →
      (Fin (d + 1) × Fin (2 * n) → ℤ) → (Fin (d + 1) × Fin (2 * n) → ℤ) :=
    fun τ shift v p =>
      if p.1 = b then
        (if τ p.2 then 1 else -1) * v (b, p.2 + shift)
      else v p
  -- `act τ shift` is a bijection on `S_ann` for every `(τ, shift)`.
  have hact_mem : ∀ τ shift v, v ∈ S_ann → act τ shift v ∈ S_ann := by
    intro τ shift v hv
    rw [Finset.mem_filter] at hv ⊢
    have hvbox := Fintype.mem_piFinset.mp hv.1
    refine ⟨Fintype.mem_piFinset.mpr fun p => ?_, ?_⟩
    · simp only [act]
      split_ifs with h1 h2
      · simpa using hvbox (b, p.2 + shift)
      · have hmem := Finset.mem_Ioo.mp (hvbox (b, p.2 + shift))
        exact Finset.mem_Ioo.mpr (by omega)
      · exact hvbox p
    · have hsum_eq : ∑ c : Fin (d + 1), ∑ i : Fin (2 * n), ((act τ shift v (c, i) : ℝ) ^ 2) =
          ∑ c : Fin (d + 1), ∑ i : Fin (2 * n), ((v (c, i) : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hcb : c = b
        · subst hcb
          have h1 : ∀ i : Fin (2 * n), ((act τ shift v (c, i) : ℝ) ^ 2) =
              ((v (c, i + shift) : ℝ) ^ 2) := by
            intro i; simp only [act, ↓reduceIte]
            split_ifs <;> simp
          simp_rw [h1]
          exact Equiv.sum_comp (Equiv.addRight shift) (fun i => (v (c, i) : ℝ) ^ 2)
        · refine Finset.sum_congr rfl fun i _ => by simp [act, hcb]
      rw [hsum_eq]; exact hv.2
  have hact_bij : ∀ τ shift,
      ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 =
      ∑ v ∈ S_ann, (∑ i : Fin (2 * n),
        (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 := by
    intro τ shift
    refine (Finset.sum_nbij (act τ shift) (fun v hv => hact_mem τ shift v hv) ?_ ?_ (fun _ _ => rfl)).symm
    · intro v1 _ v2 _ heq
      ext ⟨c, i⟩
      by_cases hcb : c = b
      · subst hcb
        have := congrFun heq (c, i - shift)
        simp only [act, ↓reduceIte, sub_add_cancel] at this
        split_ifs at this <;> omega
      · have := congrFun heq (c, i)
        simpa [act, hcb] using this
    · intro w hw
      refine ⟨act (fun i => τ (i - shift)) (-shift) w,
        hact_mem (fun i => τ (i - shift)) (-shift) w hw, ?_⟩
      ext ⟨c, i⟩
      by_cases hcb : c = b
      · subst hcb
        simp only [act, ↓reduceIte, add_sub_cancel_right]
        have hadd : i + shift + -shift = i := by abel
        rw [hadd]
        split_ifs <;> ring
      · simp [act, hcb]
  -- Average over all `τ : Fin (2 * n) → Bool` and `shift : Fin (2 * n)`.
  have havg_inner : ∀ v ∈ S_ann,
      ∑ shift : Fin (2 * n), ∑ τ : Fin (2 * n) → Bool,
        (∑ i : Fin (2 * n), (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 ≤
      (2 ^ (2 * n) : ℝ) * R2 ^ 2 := by
    intro v hv
    have hsign : ∀ shift : Fin (2 * n),
        ∑ τ : Fin (2 * n) → Bool,
          (∑ i : Fin (2 * n), (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 =
        (2 ^ (2 * n) : ℝ) * ∑ i : Fin (2 * n),
          ((v (a, i) : ℝ) ^ 2) * ((v (b, i + shift) : ℝ) ^ 2) := by
      intro shift
      have hterm : ∀ τ : Fin (2 * n) → Bool,
          (∑ i : Fin (2 * n), (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 =
          ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
            ((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
              ((v (a, i) : ℝ) * (v (b, i + shift) : ℝ) *
               (v (a, j) : ℝ) * (v (b, j + shift) : ℝ)) := by
        intro τ
        have h1 : ∀ i : Fin (2 * n),
            (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ) =
            (if τ i then (1 : ℝ) else -1) * ((v (a, i) : ℝ) * (v (b, i + shift) : ℝ)) := by
          intro i
          simp only [act, hab, ↓reduceIte]
          split_ifs <;> push_cast <;> ring
        simp_rw [h1, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner2 : ∀ i : Fin (2 * n),
          ∑ τ : Fin (2 * n) → Bool, ∑ j : Fin (2 * n),
            ((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
              ((v (a, i) : ℝ) * (v (b, i + shift) : ℝ) *
               (v (a, j) : ℝ) * (v (b, j + shift) : ℝ)) =
          (2 ^ (2 * n) : ℝ) * (((v (a, i) : ℝ) ^ 2) * ((v (b, i + shift) : ℝ) ^ 2)) := by
        intro i
        rw [Finset.sum_comm]
        have hpair : ∀ j : Fin (2 * n),
            ∑ τ : Fin (2 * n) → Bool,
              ((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) *
                ((v (a, i) : ℝ) * (v (b, i + shift) : ℝ) *
                 (v (a, j) : ℝ) * (v (b, j + shift) : ℝ)) =
            if j = i then
              (2 ^ (2 * n) : ℝ) * (((v (a, i) : ℝ) ^ 2) * ((v (b, i + shift) : ℝ) ^ 2))
            else 0 := by
          intro j
          rw [← Finset.sum_mul]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            have hones : ∑ τ : Fin (2 * n) → Bool,
                (if τ j then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
                (2 ^ (2 * n) : ℝ) := by
              have h1 : ∀ τ : Fin (2 * n) → Bool,
                  (if τ j then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) = 1 := by
                intro τ; split_ifs <;> norm_num
              simp [h1]
            rw [hones]; ring
          · simp only [hji, ↓reduceIte]
            have hzero : ∑ τ : Fin (2 * n) → Bool,
                (if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) = 0 := by
              -- Pair each `τ` with `Function.update τ i (!τ i)`.
              let flip : (Fin (2 * n) → Bool) → (Fin (2 * n) → Bool) :=
                fun τ => Function.update τ i (!τ i)
              have hflip_inv : Function.Involutive flip := by
                intro τ; ext k
                by_cases hk : k = i
                · subst hk; simp [flip]
                · simp [flip, hk]
              have hsum_eq : ∑ τ : Fin (2 * n) → Bool,
                  (if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1) =
                  ∑ τ : Fin (2 * n) → Bool,
                  (if (flip τ) i then (1 : ℝ) else -1) * (if (flip τ) j then (1 : ℝ) else -1) :=
                (Equiv.sum_comp hflip_inv.toPerm _).symm
              have hneg : ∀ τ : Fin (2 * n) → Bool,
                  (if (flip τ) i then (1 : ℝ) else -1) * (if (flip τ) j then (1 : ℝ) else -1) =
                  -((if τ i then (1 : ℝ) else -1) * (if τ j then (1 : ℝ) else -1)) := by
                intro τ
                simp only [flip, Function.update_self, Function.update_of_ne hji]
                cases τ i <;> cases τ j <;> norm_num
              simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
              linarith
            rw [hzero, zero_mul]
        simp_rw [hpair]
        simp
      simp_rw [hinner2, ← Finset.mul_sum]
    simp_rw [hsign, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcyc : ∑ i : Fin (2 * n), ∑ shift : Fin (2 * n),
        ((v (a, i) : ℝ) ^ 2) * ((v (b, i + shift) : ℝ) ^ 2) =
        (∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2)) *
        (∑ j : Fin (2 * n), ((v (b, j) : ℝ) ^ 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.addLeft i) (fun j => (v (b, j) : ℝ) ^ 2)
    rw [hcyc]
    have hvR := (Finset.mem_filter.mp hv).2
    have ha_le : ∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2) ≤ R2 :=
      le_trans (Finset.single_le_sum (f := fun c : Fin (d + 1) => ∑ i : Fin (2 * n), (v (c, i) : ℝ) ^ 2)
        (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hvR
    have hb_le : ∑ j : Fin (2 * n), ((v (b, j) : ℝ) ^ 2) ≤ R2 :=
      le_trans (Finset.single_le_sum (f := fun c : Fin (d + 1) => ∑ i : Fin (2 * n), (v (c, i) : ℝ) ^ 2)
        (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)) hvR
    have hprod_le : (∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2)) *
        (∑ j : Fin (2 * n), ((v (b, j) : ℝ) ^ 2)) ≤ R2 ^ 2 := by
      rw [sq]
      exact mul_le_mul ha_le hb_le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR2.le
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  -- Sum `hact_bij` over all `(shift, τ)`.
  have htot : ((2 * n : ℕ) : ℝ) * (2 ^ (2 * n) : ℝ) *
      ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 ≤
      (S_ann.card : ℝ) * ((2 ^ (2 * n) : ℝ) * R2 ^ 2) := by
    have hconst : ∑ _shift : Fin (2 * n), ∑ _τ : Fin (2 * n) → Bool,
        ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 =
        ((2 * n : ℕ) : ℝ) * (2 ^ (2 * n) : ℝ) *
        ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 := by
      simp [mul_assoc]
    rw [← hconst]
    have hswap : ∑ shift : Fin (2 * n), ∑ τ : Fin (2 * n) → Bool,
        ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 =
        ∑ v ∈ S_ann, ∑ shift : Fin (2 * n), ∑ τ : Fin (2 * n) → Bool,
          (∑ i : Fin (2 * n), (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 := by
      calc ∑ shift : Fin (2 * n), ∑ τ : Fin (2 * n) → Bool,
            ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2
          = ∑ shift : Fin (2 * n), ∑ τ : Fin (2 * n) → Bool,
            ∑ v ∈ S_ann, (∑ i : Fin (2 * n),
              (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun shift _ => Finset.sum_congr rfl fun τ _ =>
                hact_bij τ shift
        _ = ∑ shift : Fin (2 * n), ∑ v ∈ S_ann, ∑ τ : Fin (2 * n) → Bool,
            (∑ i : Fin (2 * n),
              (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun shift _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    calc ∑ v ∈ S_ann, ∑ shift : Fin (2 * n), ∑ τ : Fin (2 * n) → Bool,
          (∑ i : Fin (2 * n), (act τ shift v (a, i) : ℝ) * (act τ shift v (b, i) : ℝ)) ^ 2
        ≤ ∑ _v ∈ S_ann, ((2 ^ (2 * n) : ℝ) * R2 ^ 2) := Finset.sum_le_sum havg_inner
      _ = (S_ann.card : ℝ) * ((2 ^ (2 * n) : ℝ) * R2 ^ 2) := by simp
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (2 ^ (2 * n) : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat] at htot
  have hdiv : (2 * n : ℝ) * ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 ≤
      (S_ann.card : ℝ) * R2 ^ 2 := by nlinarith
  rw [← mul_div_assoc, le_div_iff₀ h2n_pos]
  linarith

/-- Near-orthogonality via sign-flips and cyclic shifts: at least half of `S_ann` has all pairwise
inner products bounded by `δ_ip`. -/
lemma near_orthogonal_card_ge (d n T : ℕ) (hn : 1 ≤ n)
    (R2 δ_ip : ℝ) (hR2 : 0 < R2) (hδ : 0 < δ_ip)
    (hn_large : ((d * (d + 1) : ℕ) : ℝ) * R2 ^ 2 ≤ (2 * n : ℝ) * δ_ip ^ 2) :
    let I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
    let S_ann := (Fintype.piFinset fun _ : Fin (d + 1) × Fin (2 * n) => I_T).filter fun v =>
      ∑ a : Fin (d + 1), ∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2) ≤ R2
    let S_good := S_ann.filter fun v =>
      ∀ a b : Fin (d + 1), a ≠ b →
        |∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)| ≤ δ_ip
    (S_ann.card : ℝ) / 2 ≤ (S_good.card : ℝ) := by
  intro I_T S_ann S_good
  have hpair_avg : ∀ a b : Fin (d + 1), a ≠ b →
      ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 ≤
        (S_ann.card : ℝ) * (R2 ^ 2 / (2 * n : ℝ)) :=
    fun a b hab => near_orthogonal_pair_avg d n T hn R2 hR2 a b hab
  -- Union bound + Markov over ordered pairs `a < b` (`d * (d + 1) / 2` pairs).
  let pairs : Finset (Fin (d + 1) × Fin (d + 1)) :=
    Finset.univ.filter fun p => p.1 ≠ p.2
  have hpairs_card : pairs.card = d * (d + 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => p.1 = p.2).card = d + 1 := by
      have h1 : Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) => p.1 = p.2) =
          Finset.univ.image (fun a : Fin (d + 1) => (a, a)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [h1, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      simp
    have htot : (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => p.1 = p.2).card +
        (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => ¬ p.1 = p.2).card =
        (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).card := by
      simpa using Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))) (fun p => p.1 = p.2) (fun _ => (1 : ℕ))
    have hcard_u : (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).card = (d + 1) * (d + 1) := by
      simp
    have hne_eq : pairs = Finset.univ.filter (fun p : Fin (d + 1) × Fin (d + 1) => ¬ p.1 = p.2) := rfl
    rw [← hne_eq, hdiag, hcard_u] at htot
    have hmul : (d + 1) * (d + 1) = d * (d + 1) + (d + 1) := by ring
    omega
  let S_bad := S_ann.filter fun v =>
    ¬ ∀ a b : Fin (d + 1), a ≠ b →
      |∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)| ≤ δ_ip
  have hbad_half : (S_bad.card : ℝ) ≤ (S_ann.card : ℝ) / 2 := by
    -- Repeat with ordered pairs `p.1 < p.2`!
    let pairsLt : Finset (Fin (d + 1) × Fin (d + 1)) :=
      Finset.univ.filter fun p => p.1 < p.2
    have hlt_card : 2 * pairsLt.card = d * (d + 1) := by
      have hswap : (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => p.2 < p.1).card =
          pairsLt.card := by
        refine Finset.card_nbij Prod.swap
          (fun p hp => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pairsLt] at hp ⊢
            exact hp)
          (fun _ _ _ _ h => Prod.swap_injective h)
          (fun q hq => ⟨q.swap, by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, pairsLt] at hq ⊢
            exact hq, Prod.swap_swap q⟩)
      have hunion : pairs = pairsLt ∪ Finset.univ.filter (fun p => p.2 < p.1) := by
        ext ⟨a, b⟩; simp only [pairs, pairsLt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint pairsLt (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [pairsLt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      rw [← hpairs_card, hunion, Finset.card_union_of_disjoint hdisj, hswap]; omega
    have hbad_lt : (S_bad.card : ℝ) * δ_ip ^ 2 ≤
        ∑ p ∈ pairsLt, ∑ v ∈ S_ann, (∑ i : Fin (2 * n), (v (p.1, i) : ℝ) * (v (p.2, i) : ℝ)) ^ 2 := by
      have hpt : ∀ v ∈ S_bad, δ_ip ^ 2 ≤
          ∑ p ∈ pairsLt, (∑ i : Fin (2 * n), (v (p.1, i) : ℝ) * (v (p.2, i) : ℝ)) ^ 2 := by
        intro v hv
        have hnot := (Finset.mem_filter.mp hv).2
        push Not at hnot
        obtain ⟨a, b, hab, hgt⟩ := hnot
        rcases lt_or_gt_of_ne hab with hlt | hgt'
        · have hmem : (a, b) ∈ pairsLt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hsq : δ_ip ^ 2 ≤ (∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hgt.le 2
          rw [← Finset.add_sum_erase pairsLt _ hmem]
          exact le_add_of_le_of_nonneg hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · have hmem : (b, a) ∈ pairsLt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩
          have hcomm : ∑ i : Fin (2 * n), (v (b, i) : ℝ) * (v (a, i) : ℝ) =
              ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ) :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          have hsq : δ_ip ^ 2 ≤ (∑ i : Fin (2 * n), (v (b, i) : ℝ) * (v (a, i) : ℝ)) ^ 2 := by
            rw [hcomm]; simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hgt.le 2
          rw [← Finset.add_sum_erase pairsLt _ hmem]
          exact le_add_of_le_of_nonneg hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc (S_bad.card : ℝ) * δ_ip ^ 2
          = ∑ _v ∈ S_bad, δ_ip ^ 2 := by simp
        _ ≤ ∑ v ∈ S_bad, ∑ p ∈ pairsLt,
              (∑ i : Fin (2 * n), (v (p.1, i) : ℝ) * (v (p.2, i) : ℝ)) ^ 2 := Finset.sum_le_sum hpt
        _ ≤ ∑ v ∈ S_ann, ∑ p ∈ pairsLt,
              (∑ i : Fin (2 * n), (v (p.1, i) : ℝ) * (v (p.2, i) : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = _ := Finset.sum_comm
    have hsum_lt : ∑ p ∈ pairsLt, ∑ v ∈ S_ann,
        (∑ i : Fin (2 * n), (v (p.1, i) : ℝ) * (v (p.2, i) : ℝ)) ^ 2 ≤
        (pairsLt.card : ℝ) * ((S_ann.card : ℝ) * (R2 ^ 2 / (2 * n : ℝ))) := by
      calc _ ≤ ∑ _p ∈ pairsLt, ((S_ann.card : ℝ) * (R2 ^ 2 / (2 * n : ℝ))) :=
            Finset.sum_le_sum fun p hp => hpair_avg p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
        _ = _ := by simp
    have hlt_real : (pairsLt.card : ℝ) = ((d * (d + 1) : ℕ) : ℝ) / 2 := by
      have : (2 : ℝ) * (pairsLt.card : ℝ) = ((d * (d + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_card
      linarith
    rw [hlt_real] at hsum_lt
    have hcomb := le_trans hbad_lt hsum_lt
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    set cBad : ℝ := (S_bad.card : ℝ)
    set cAnn : ℝ := (S_ann.card : ℝ)
    have hcAnn : 0 ≤ cAnn := Nat.cast_nonneg _
    have h1 : ((d * (d + 1) : ℕ) : ℝ) * (R2 ^ 2 / (2 * n : ℝ)) ≤ δ_ip ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ h2n_pos]
      linarith
    have hfrac : (((d * (d + 1) : ℕ) : ℝ) / 2) * (cAnn * (R2 ^ 2 / (2 * n : ℝ))) ≤
        (cAnn / 2) * δ_ip ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ cAnn / 2 by linarith)
      linarith
    have hcomb2 : cBad * δ_ip ^ 2 ≤ (cAnn / 2) * δ_ip ^ 2 := le_trans hcomb hfrac
    have hδ2 : 0 < δ_ip ^ 2 := sq_pos_of_pos hδ
    exact le_of_mul_le_mul_right hcomb2 hδ2
  have hpart : S_good.card + S_bad.card = S_ann.card := by
    simpa [S_good, S_bad] using Finset.sum_filter_add_sum_filter_not S_ann
      (fun v => ∀ a b : Fin (d + 1), a ≠ b →
        |∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)| ≤ δ_ip)
      (fun _ => (1 : ℕ))
  have hpartR : (S_good.card : ℝ) + (S_bad.card : ℝ) = (S_ann.card : ℝ) := by exact_mod_cast hpart
  linarith

/-- Parity-shifted injection from `S_good × {0, 1}^{d × 2n}` into `d`-cubes in the discrete ball `B`. -/
lemma card_cubes_in_ball_ge_of_good {d p n : ℕ} [Fact p.Prime] (hd : 3 ≤ d) (_hn : 1 ≤ n)
    (R2 η : ℝ) (hR2 : 0 < R2) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hp_large : 12 * d < p)
    (hnoise : 2 * Real.sqrt (2 * (n : ℝ) * (d : ℝ) ^ 2) * Real.sqrt R2 +
        2 * (n : ℝ) * (d : ℝ) ^ 2 ≤ (η / 2) * R2) :
    let T := p / (4 * d)
    let I_T := Finset.Ioo (-(T : ℤ)) (T : ℤ)
    let S_ann := (Fintype.piFinset fun _ : Fin (d + 1) × Fin (2 * n) => I_T).filter fun v =>
      ∑ a : Fin (d + 1), ∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2) ≤ (1 - η) * R2
    let δ_ip := (η / (4 * ((d + 1 : ℕ) : ℝ) ^ 2)) * R2
    let S_good := S_ann.filter fun v =>
      ∀ a b : Fin (d + 1), a ≠ b →
        |∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)| ≤ δ_ip
    let B : Finset (Fin (2 * n) → ZMod p) := (intBall p n R2).image (zmodCastVec p (2 * n))
    let cubes := Finset.univ.filter fun p_xh : (Fin (2 * n) → ZMod p) × (Fin d → Fin (2 * n) → ZMod p) =>
      isCubeIn d B p_xh.1 p_xh.2
    (4 : ℝ) ^ (d * n) * (S_good.card : ℝ) ≤ (cubes.card : ℝ) := by
  intro T I_T S_ann δ_ip S_good B cubes
  -- Map `(v, σ) ∈ S_good × (Fin d × Fin (2*n) → Bool)` to `(x, h)` where
  -- `h j i = 2 * v (j.succ, i) + (if σ (j, i) then 1 else 0)` and
  -- `x i = v (0, i) - ∑ j, v (j.succ, i)`.
  let xInt : (Fin (d + 1) × Fin (2 * n) → ℤ) → (Fin (2 * n) → ℤ) :=
    fun v i => v (0, i) - ∑ j : Fin d, v (j.succ, i)
  let hInt : (Fin (d + 1) × Fin (2 * n) → ℤ) → (Fin d × Fin (2 * n) → Bool) →
      (Fin d → Fin (2 * n) → ℤ) :=
    fun v σ j i => 2 * v (j.succ, i) + (if σ (j, i) then 1 else 0)
  let Φ : (Fin (d + 1) × Fin (2 * n) → ℤ) × (Fin d × Fin (2 * n) → Bool) →
      (Fin (2 * n) → ZMod p) × (Fin d → Fin (2 * n) → ZMod p) :=
    fun p_vσ => (zmodCastVec p (2 * n) (xInt p_vσ.1), fun j => zmodCastVec p (2 * n) (hInt p_vσ.1 p_vσ.2 j))
  let dom := S_good ×ˢ (Finset.univ : Finset (Fin d × Fin (2 * n) → Bool))
  have hT_bound : (d + 1) * T + d < (p + 1) / 2 := by
    have h4dT : 4 * d * T ≤ p := Nat.mul_div_le p (4 * d)
    -- `2 * ((d + 1) * T + d) < p + 1` because `2*(d+1)*T + 2*d ≤ (2d+2)/(4d) * p + 2d = (1/2 + 1/(2d)) p + 2d ≤ (2/3) p + 2d < p` for `p > 12 d`.
    have h1 : (2 * d + 2) * T * (4 * d) = (2 * d + 2) * (4 * d * T) := by ring
    have h2 : (2 * d + 2) * (4 * d * T) ≤ (2 * d + 2) * p := Nat.mul_le_mul_left _ h4dT
    have h3 : 4 * d * (2 * ((d + 1) * T + d)) = (2 * d + 2) * (4 * d * T) + 8 * d * d := by ring
    have h4 : (2 * d + 2) * p + 8 * d * d < 4 * d * p := by nlinarith
    have h5 : 2 * ((d + 1) * T + d) < p := by nlinarith
    omega
  -- 1. `Φ` maps `dom` into `cubes`.
  have hmaps : ∀ p_vσ ∈ dom, Φ p_vσ ∈ cubes := by
    rintro ⟨v, σ⟩ hvσ
    rw [Finset.mem_product] at hvσ
    have hvgood : v ∈ S_good := hvσ.1
    have hvann := (Finset.mem_filter.mp hvgood).1
    have hvip := (Finset.mem_filter.mp hvgood).2
    have hvbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvann).1
    have hvR := (Finset.mem_filter.mp hvann).2
    have hT_z : (d : ℤ) * (T : ℤ) + (T : ℤ) + (d : ℤ) < (((p + 1) / 2 : ℕ) : ℤ) := by
      have h1 : (((d + 1) * T + d : ℕ) : ℤ) < (((p + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hT_bound
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1; linarith
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun ω => ?_⟩
    -- Compute integer vertex `pt ω i = v (0, i) + ∑ j, (if ω j then 1 else -1) * v (j.succ, i) + ∑ j, (if ω j ∧ σ(j,i) then 1 else 0)`.
    let pt : Fin (2 * n) → ℤ := fun i =>
      xInt v i + ∑ j : Fin d, if ω j then hInt v σ j i else 0
    have hpt_cast : cubePt (Φ (v, σ)).1 (Φ (v, σ)).2 ω = zmodCastVec p (2 * n) pt := by
      ext i
      simp only [cubePt, Φ, zmodCastVec, pt, Pi.add_apply, Finset.sum_apply, Int.cast_add,
        Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      cases ω j <;> simp [zmodCastVec]
    rw [hpt_cast]
    refine Finset.mem_image.mpr ⟨pt, ?_, rfl⟩
    rw [intBall, Finset.mem_filter]
    have hpt_decomp : ∀ i : Fin (2 * n),
        pt i = (v (0, i) + ∑ j : Fin d, (if ω j then (1 : ℤ) else -1) * v (j.succ, i)) +
          ∑ j : Fin d, if ω j then (if σ (j, i) then (1 : ℤ) else 0) else 0 := by
      intro i
      simp only [pt, xInt, hInt]
      have h1 : ∀ j : Fin d,
          (if ω j then 2 * v (j.succ, i) + (if σ (j, i) then (1 : ℤ) else 0) else 0) - v (j.succ, i) =
          (if ω j then (1 : ℤ) else -1) * v (j.succ, i) +
            (if ω j then (if σ (j, i) then (1 : ℤ) else 0) else 0) := by
        intro j
        cases ω j
        · simp
        · simp; ring
      have h2 : (∑ j : Fin d, if ω j then 2 * v (j.succ, i) + (if σ (j, i) then (1 : ℤ) else 0) else 0) -
          ∑ j : Fin d, v (j.succ, i) =
          ∑ j : Fin d, ((if ω j then 1 else -1) * v (j.succ, i) +
            (if ω j then (if σ (j, i) then 1 else 0) else 0)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => h1 j
      rw [Finset.sum_add_distrib] at h2
      linarith
    refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · -- Coordinate bound `|pt i| < (p + 1) / 2`.
      rw [hpt_decomp i, Finset.mem_Ioo]
      have hv0 := Finset.mem_Ioo.mp (hvbox (0, i))
      have hsum1 : |∑ j : Fin d, (if ω j then (1 : ℤ) else -1) * v (j.succ, i)| ≤ (d : ℤ) * (T : ℤ) := by
        calc |∑ j : Fin d, (if ω j then (1 : ℤ) else -1) * v (j.succ, i)|
            ≤ ∑ j : Fin d, |(if ω j then (1 : ℤ) else -1) * v (j.succ, i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (T : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hvj := Finset.mem_Ioo.mp (hvbox (j.succ, i))
              rw [abs_mul]
              have h1 : |(if ω j then (1 : ℤ) else -1)| = 1 := by cases ω j <;> simp
              rw [h1, one_mul, abs_le]; omega
          _ = (d : ℤ) * (T : ℤ) := by simp
      have hsum2_lo : 0 ≤ ∑ j : Fin d, if ω j then (if σ (j, i) then (1 : ℤ) else 0) else 0 :=
        Finset.sum_nonneg fun j _ => by cases ω j <;> cases σ (j, i) <;> norm_num
      have hsum2_hi : (∑ j : Fin d, if ω j then (if σ (j, i) then (1 : ℤ) else 0) else 0) ≤ (d : ℤ) := by
        calc (∑ j : Fin d, if ω j then (if σ (j, i) then (1 : ℤ) else 0) else 0)
            ≤ ∑ _j : Fin d, (1 : ℤ) :=
              Finset.sum_le_sum fun j _ => by cases ω j <;> cases σ (j, i) <;> norm_num
          _ = (d : ℤ) := by simp
      rw [abs_le] at hsum1
      constructor <;> linarith
    · -- Squared Euclidean norm bound `∑_i (pt i)^2 ≤ R2`.
      let sgn : Fin (d + 1) → ℝ := fun a =>
        Fin.cases (1 : ℝ) (fun j => if ω j then 1 else -1) a
      have hsgn_sq : ∀ a, (sgn a) ^ 2 = 1 := fun a => by
        refine Fin.cases (by simp [sgn]) (fun j => by simp only [sgn, Fin.cases_succ]; cases ω j <;> norm_num) a
      have hsgn_abs : ∀ a, |sgn a| = 1 := fun a => by
        refine Fin.cases (by simp [sgn]) (fun j => by simp only [sgn, Fin.cases_succ]; cases ω j <;> norm_num) a
      let w : Fin (2 * n) → ℝ := fun i => ∑ a : Fin (d + 1), sgn a * (v (a, i) : ℝ)
      let e : Fin (2 * n) → ℝ := fun i =>
        ∑ j : Fin d, if ω j then (if σ (j, i) then (1 : ℝ) else 0) else 0
      have hptR : ∀ i : Fin (2 * n), (pt i : ℝ) = w i + e i := by
        intro i
        rw [hpt_decomp i]
        simp only [w, e, Fin.sum_univ_succ, sgn, Fin.cases_zero, Fin.cases_succ, one_mul]
        push_cast
        rfl
      -- Bound `∑_i (w i)^2 ≤ (1 - η/2) R2`.
      have hw_sq : ∑ i : Fin (2 * n), (w i) ^ 2 ≤ (1 - η / 2) * R2 := by
        have hexp : ∑ i : Fin (2 * n), (w i) ^ 2 =
            ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
              (sgn a * sgn b) * ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ) := by
          have h1 : ∀ i : Fin (2 * n), (w i) ^ 2 =
              ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
                (sgn a * sgn b) * ((v (a, i) : ℝ) * (v (b, i) : ℝ)) := by
            intro i; simp only [w, sq, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
        rw [hexp]
        have hdiag_split : ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
            (sgn a * sgn b) * ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ) =
            (∑ a : Fin (d + 1), ∑ i : Fin (2 * n), ((v (a, i) : ℝ) ^ 2)) +
            ∑ a : Fin (d + 1), ∑ b ∈ Finset.univ.erase a,
              (sgn a * sgn b) * ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          congr 1
          have hsq1 : sgn a * sgn a = 1 := by rw [← sq, hsgn_sq]
          rw [hsq1, one_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [sq]
        rw [hdiag_split]
        have hoff : ∑ a : Fin (d + 1), ∑ b ∈ Finset.univ.erase a,
            (sgn a * sgn b) * ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ) ≤
            (((d + 1 : ℕ) : ℝ) ^ 2) * δ_ip := by
          calc _ ≤ ∑ a : Fin (d + 1), ∑ b ∈ Finset.univ.erase a, δ_ip := by
                refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
                have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
                have h1 : (sgn a * sgn b) * ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ) ≤
                    |(sgn a * sgn b) * ∑ i : Fin (2 * n), (v (a, i) : ℝ) * (v (b, i) : ℝ)| := le_abs_self _
                rw [abs_mul, abs_mul, hsgn_abs, hsgn_abs, one_mul, one_mul] at h1
                exact le_trans h1 (hvip a b hab)
            _ ≤ ∑ _a : Fin (d + 1), ∑ _b : Fin (d + 1), δ_ip :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.erase_subset _ _) fun _ _ _ => by positivity
            _ = (((d + 1 : ℕ) : ℝ) ^ 2) * δ_ip := by simp [sq, mul_assoc]
        have hδ_val : (((d + 1 : ℕ) : ℝ) ^ 2) * δ_ip = (η / 4) * R2 := by
          simp only [δ_ip]
          have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        nlinarith
      -- Bound `∑_i (e i)^2 ≤ 2 * n * d^2`.
      have he_sq : ∑ i : Fin (2 * n), (e i) ^ 2 ≤ 2 * (n : ℝ) * (d : ℝ) ^ 2 := by
        calc ∑ i : Fin (2 * n), (e i) ^ 2
            ≤ ∑ _i : Fin (2 * n), (d : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h0 : 0 ≤ e i :=
                Finset.sum_nonneg fun j _ => by cases ω j <;> cases σ (j, i) <;> norm_num
              have h1 : e i ≤ (d : ℝ) := by
                calc e i ≤ ∑ _j : Fin d, (1 : ℝ) :=
                      Finset.sum_le_sum fun j _ => by cases ω j <;> cases σ (j, i) <;> norm_num
                  _ = (d : ℝ) := by simp
              nlinarith
          _ = 2 * (n : ℝ) * (d : ℝ) ^ 2 := by simp [Nat.cast_mul, mul_assoc]
      -- Cauchy–Schwarz on `∑ w_i e_i`.
      have hcs : ∑ i : Fin (2 * n), w i * e i ≤
          Real.sqrt (∑ i : Fin (2 * n), (w i) ^ 2) * Real.sqrt (∑ i : Fin (2 * n), (e i) ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * n))) w e
        have h2 : Real.sqrt ((∑ i : Fin (2 * n), w i * e i) ^ 2) ≤
            Real.sqrt ((∑ i : Fin (2 * n), (w i) ^ 2) * (∑ i : Fin (2 * n), (e i) ^ 2)) :=
          Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        exact le_trans (le_abs_self _) h2
      have hcs2 : ∑ i : Fin (2 * n), w i * e i ≤
          Real.sqrt R2 * Real.sqrt (2 * (n : ℝ) * (d : ℝ) ^ 2) := by
        have hw_leR : ∑ i : Fin (2 * n), (w i) ^ 2 ≤ R2 := by nlinarith
        exact le_trans hcs (mul_le_mul (Real.sqrt_le_sqrt hw_leR) (Real.sqrt_le_sqrt he_sq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have htot : ∑ i : Fin (2 * n), ((pt i : ℝ) ^ 2) =
          (∑ i : Fin (2 * n), (w i) ^ 2) + 2 * (∑ i : Fin (2 * n), w i * e i) +
          (∑ i : Fin (2 * n), (e i) ^ 2) := by
        have hterm : ∀ i : Fin (2 * n),
            (pt i : ℝ) ^ 2 = (w i) ^ 2 + 2 * (w i * e i) + (e i) ^ 2 := fun i => by
          rw [hptR i]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htot]
      linarith
  -- 2. `Φ` is injective on `dom`.
  have hinj : Set.InjOn Φ (dom : Set _) := by
    rintro ⟨v1, σ1⟩ h1 ⟨v2, σ2⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hv1 : v1 ∈ S_good := h1.1
    have hv2 : v2 ∈ S_good := h2.1
    have hbox1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).1
    have hbox2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).1
    have hT_z : (d : ℤ) * (T : ℤ) + (T : ℤ) + (d : ℤ) < (((p + 1) / 2 : ℕ) : ℤ) := by
      have h1' : (((d + 1) * T + d : ℕ) : ℤ) < (((p + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hT_bound
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1'; linarith
    have h2T_z : 2 * (T : ℤ) + 1 < (((p + 1) / 2 : ℕ) : ℤ) := by
      have : (2 : ℤ) * (T : ℤ) ≤ (d : ℤ) * (T : ℤ) := by nlinarith
      linarith
    have hx_eq : zmodCastVec p (2 * n) (xInt v1) = zmodCastVec p (2 * n) (xInt v2) :=
      (Prod.mk.inj heq).1
    have hh_eq : ∀ j : Fin d, zmodCastVec p (2 * n) (hInt v1 σ1 j) =
        zmodCastVec p (2 * n) (hInt v2 σ2 j) := fun j => congrFun (Prod.mk.inj heq).2 j
    have hh_int : ∀ j : Fin d, hInt v1 σ1 j = hInt v2 σ2 j := by
      intro j
      refine zmodCastVec_inj_on_Ioo (by omega) ?_ ?_ (hh_eq j)
      · intro i; rw [Finset.mem_Ioo]
        have h := Finset.mem_Ioo.mp (hbox1 (j.succ, i))
        simp only [hInt]; cases σ1 (j, i) <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> constructor <;> linarith
      · intro i; rw [Finset.mem_Ioo]
        have h := Finset.mem_Ioo.mp (hbox2 (j.succ, i))
        simp only [hInt]; cases σ2 (j, i) <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> constructor <;> linarith
    have hσ_eq : σ1 = σ2 := by
      ext ⟨j, i⟩
      have h := congrFun (hh_int j) i
      simp only [hInt] at h
      cases h1' : σ1 (j, i) <;> cases h2' : σ2 (j, i) <;> simp_all <;> omega
    have hv_succ : ∀ (j : Fin d) (i : Fin (2 * n)), v1 (j.succ, i) = v2 (j.succ, i) := by
      intro j i
      have h := congrFun (hh_int j) i
      simp only [hInt, hσ_eq] at h
      omega
    have hx_int : xInt v1 = xInt v2 := by
      refine zmodCastVec_inj_on_Ioo (by omega) ?_ ?_ hx_eq
      · intro i; rw [Finset.mem_Ioo]
        have h0 := Finset.mem_Ioo.mp (hbox1 (0, i))
        have hsum : |∑ j : Fin d, v1 (j.succ, i)| ≤ (d : ℤ) * (T : ℤ) := by
          calc |∑ j : Fin d, v1 (j.succ, i)|
              ≤ ∑ j : Fin d, |v1 (j.succ, i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin d, (T : ℤ) := Finset.sum_le_sum fun j _ => by
                have h := Finset.mem_Ioo.mp (hbox1 (j.succ, i)); rw [abs_le]; omega
            _ = (d : ℤ) * (T : ℤ) := by simp
        rw [abs_le] at hsum; simp only [xInt]; constructor <;> linarith
      · intro i; rw [Finset.mem_Ioo]
        have h0 := Finset.mem_Ioo.mp (hbox2 (0, i))
        have hsum : |∑ j : Fin d, v2 (j.succ, i)| ≤ (d : ℤ) * (T : ℤ) := by
          calc |∑ j : Fin d, v2 (j.succ, i)|
              ≤ ∑ j : Fin d, |v2 (j.succ, i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin d, (T : ℤ) := Finset.sum_le_sum fun j _ => by
                have h := Finset.mem_Ioo.mp (hbox2 (j.succ, i)); rw [abs_le]; omega
            _ = (d : ℤ) * (T : ℤ) := by simp
        rw [abs_le] at hsum; simp only [xInt]; constructor <;> linarith
    have hv_eq : v1 = v2 := by
      ext ⟨a, i⟩
      refine Fin.cases ?_ (fun j => hv_succ j i) a
      have h := congrFun hx_int i
      simp only [xInt] at h
      have hsum : ∑ j : Fin d, v1 (j.succ, i) = ∑ j : Fin d, v2 (j.succ, i) :=
        Finset.sum_congr rfl fun j _ => hv_succ j i
      omega
    exact Prod.ext hv_eq hσ_eq
  have hcard := Finset.card_le_card_of_injOn Φ hmaps hinj
  have hdom_card : (dom.card : ℝ) = (4 : ℝ) ^ (d * n) * (S_good.card : ℝ) := by
    simp only [dom, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (2 : ℝ) ^ (d * (2 * n)) = (4 : ℝ) ^ (d * n) := by
      have : d * (2 * n) = 2 * (d * n) := by ring
      rw [this, pow_mul]; norm_num
    rw [h4, mul_comm]
  rw [← hdom_card]
  exact_mod_cast hcard

/-! ### Part 4: Collision-free linear projection -/

/-- First-moment existence of a surjective linear map `L : (Fin (2n) → ZMod p) →ₗ (Fin n → ZMod p)`
that preserves at least half of all `d`-cubes in `B` collision-free. -/
lemma exists_collision_free_proj {d p n : ℕ} [Fact p.Prime] (_hn : 1 ≤ n)
    (B : Finset (Fin (2 * n) → ZMod p))
    (C : Finset ((Fin (2 * n) → ZMod p) × (Fin d → Fin (2 * n) → ZMod p)))
    (hC_ne : C.Nonempty)
    (_hC_sub : ∀ c ∈ C, isCubeIn d B c.1 c.2)
    (hsmall : (1 : ℝ) / ((p : ℝ) ^ n) + (2 : ℝ) ^ d * (B.card : ℝ) / ((p : ℝ) ^ n) ≤ 1 / 2) :
    ∃ (L : (Fin (2 * n) → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)),
      Function.Surjective L ∧
      (C.card : ℝ) / 2 ≤
        ((C.filter fun c =>
          ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) := by
  let W := Fin (2 * n) → ZMod p
  let X := Fin n → ZMod p
  have : Finite (W →ₗ[ZMod p] X) :=
    Finite.of_injective (fun f : W →ₗ[ZMod p] X => (f : W → X)) DFunLike.coe_injective
  have : Finite (W →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun f : W →ₗ[ZMod p] ZMod p => (f : W → ZMod p)) DFunLike.coe_injective
  have : Finite (Module.Dual (ZMod p) X) :=
    Finite.of_injective (fun f : Module.Dual (ZMod p) X => (f : X → ZMod p)) DFunLike.coe_injective
  let _ : Fintype (W →ₗ[ZMod p] X) := Fintype.ofFinite _
  let _ : Fintype (W →ₗ[ZMod p] ZMod p) := Fintype.ofFinite _
  let _ : Fintype (Module.Dual (ZMod p) X) := Fintype.ofFinite _
  let AllL := (Finset.univ : Finset (W →ₗ[ZMod p] X))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  -- Count linear maps `L : W →ₗ X` using matrix equivalence `Matrix (Fin n) (Fin (2*n)) (ZMod p)`.
  let toMat : (W →ₗ[ZMod p] X) ≃ Matrix (Fin n) (Fin (2 * n)) (ZMod p) :=
    (LinearMap.toMatrix' (R := ZMod p) (m := Fin n) (n := Fin (2 * n))).toEquiv
  have hcard_L : Fintype.card (W →ₗ[ZMod p] X) = p ^ (n * (2 * n)) := by
    rw [Fintype.card_congr toMat]
    change Fintype.card (Fin n → Fin (2 * n) → ZMod p) = p ^ (n * (2 * n))
    simp [ZMod.card, ← pow_mul, mul_comm]
  have hcard_L_pos : (0 : ℝ) < (AllL.card : ℝ) := by
    rw [Finset.card_univ, hcard_L]; positivity
  -- Lemma 1: For any nonzero `v : W`, `#{L : L v = 0} = |AllL| / p^n`.
  have hker_count : ∀ v : W, v ≠ 0 →
      ((AllL.filter fun L => L v = 0).card : ℝ) * (p : ℝ) ^ n = (AllL.card : ℝ) := by
    intro v hv
    -- Linear map `ev v : (W →ₗ X) →ₗ X` is surjective when `v ≠ 0`.
    let ev : (W →ₗ[ZMod p] X) →ₗ[ZMod p] X :=
      { toFun := fun L => L v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev_surj : Function.Surjective ev := by
      obtain ⟨ℓ, hℓ⟩ := exists_dual_zmod (p := p) hv
      intro x
      refine ⟨ℓ.smulRight x, ?_⟩
      change ℓ v • x = x
      rw [hℓ, one_smul]
    have hcard_ker : Fintype.card (LinearMap.ker ev) * Fintype.card X =
        Fintype.card (W →ₗ[ZMod p] X) := by
      have hdim := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top] at hdim
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker ev)
      have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := X)
      have h3 := Module.card_eq_pow_finrank (K := ZMod p) (V := W →ₗ[ZMod p] X)
      rw [h1, h2, h3, ← pow_add, add_comm, hdim]
    have hfilt : (AllL.filter fun L => L v = 0).card = Fintype.card (LinearMap.ker ev) := by
      rw [Fintype.card_subtype]; congr 1; ext L; simp [AllL, ev]
    have hX : Fintype.card X = p ^ n := by simp [X, ZMod.card]
    rw [hfilt, Finset.card_univ]
    exact_mod_cast (by rw [← hX]; exact hcard_ker :
      Fintype.card (LinearMap.ker ev) * p ^ n = Fintype.card (W →ₗ[ZMod p] X))
  -- Lemma 2: For any nonzero functional `ξ : X →ₗ ZMod p`, `#{L : ξ ∘ L = 0} = |AllL| / p^{2n}`.
  have hdual_count : ∀ ξ : Module.Dual (ZMod p) X, ξ ≠ 0 →
      ((AllL.filter fun L => ξ.comp L = 0).card : ℝ) * (p : ℝ) ^ (2 * n) = (AllL.card : ℝ) := by
    intro ξ hξ
    let post : (W →ₗ[ZMod p] X) →ₗ[ZMod p] (W →ₗ[ZMod p] ZMod p) :=
      { toFun := fun L => ξ.comp L
        map_add' := fun _ _ => LinearMap.comp_add _ _ _
        map_smul' := fun _ _ => LinearMap.comp_smul _ _ _ }
    have hpost_surj : Function.Surjective post := by
      obtain ⟨x0, hx0⟩ : ∃ x0 : X, ξ x0 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hξ (LinearMap.ext hall)
      intro φ
      refine ⟨((ξ x0)⁻¹ • φ).smulRight x0, ?_⟩
      apply LinearMap.ext; intro w
      change ξ (((ξ x0)⁻¹ * φ w) • x0) = φ w
      rw [map_smul, smul_eq_mul]
      field_simp [hx0]
    have hcard_ker : Fintype.card (LinearMap.ker post) * Fintype.card (W →ₗ[ZMod p] ZMod p) =
        Fintype.card (W →ₗ[ZMod p] X) := by
      have hdim := LinearMap.finrank_range_add_finrank_ker post
      rw [LinearMap.range_eq_top.mpr hpost_surj, finrank_top] at hdim
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker post)
      have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := W →ₗ[ZMod p] ZMod p)
      have h3 := Module.card_eq_pow_finrank (K := ZMod p) (V := W →ₗ[ZMod p] X)
      rw [h1, h2, h3, ← pow_add, add_comm, hdim]
    have hfilt : (AllL.filter fun L => ξ.comp L = 0).card = Fintype.card (LinearMap.ker post) := by
      rw [Fintype.card_subtype]; congr 1; ext L; simp [AllL, post]
    have hdualW : Fintype.card (W →ₗ[ZMod p] ZMod p) = p ^ (2 * n) := by
      have hdim : Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p) = 2 * n := by
        rw [Subspace.dual_finrank_eq]; simp [W]
      rw [Module.card_eq_pow_finrank (K := ZMod p), hdim, ZMod.card]
    rw [hfilt, Finset.card_univ]
    exact_mod_cast (by rw [← hdualW]; exact hcard_ker :
      Fintype.card (LinearMap.ker post) * p ^ (2 * n) = Fintype.card (W →ₗ[ZMod p] X))
  -- Count non-surjective `L`: `L` not surjective ⇒ `∃ ξ ≠ 0, ξ ∘ L = 0`.
  have hnonsurj : ((AllL.filter fun (L : W →ₗ[ZMod p] X) => ¬ Function.Surjective ⇑L).card : ℝ) ≤
      (AllL.card : ℝ) / ((p : ℝ) ^ n) := by
    let dualNe0 := (Finset.univ : Finset (Module.Dual (ZMod p) X)).filter (· ≠ 0)
    have hsub : AllL.filter (fun (L : W →ₗ[ZMod p] X) => ¬ Function.Surjective ⇑L) ⊆
        dualNe0.biUnion (fun ξ => AllL.filter fun L => ξ.comp L = 0) := by
      intro L hL
      rw [Finset.mem_filter] at hL
      have hrange : LinearMap.range L ≠ ⊤ := fun htop =>
        hL.2 (LinearMap.range_eq_top.mp htop)
      obtain ⟨x0, hx0⟩ : ∃ x0 : X, x0 ∉ LinearMap.range L := by
        by_contra hall; push Not at hall
        exact hrange (eq_top_iff.mpr fun x _ => hall x)
      let q := (LinearMap.range L).mkQ
      have hq_ne : q x0 ≠ 0 := by
        simpa [q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx0
      obtain ⟨ℓ, hℓ⟩ := exists_dual_zmod (p := p) hq_ne
      refine Finset.mem_biUnion.mpr ⟨ℓ.comp q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro h0
        have := LinearMap.congr_fun h0 x0
        simp [hℓ] at this
      · apply LinearMap.ext; intro w
        change ℓ (Submodule.Quotient.mk (L w)) = 0
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self L w), map_zero]
    have hcard_dual : dualNe0.card ≤ p ^ n := by
      calc dualNe0.card ≤ Fintype.card (Module.Dual (ZMod p) X) := Finset.card_filter_le _ _
        _ = p ^ n := by
            rw [Module.card_eq_pow_finrank (K := ZMod p), Subspace.dual_finrank_eq, ZMod.card]
            simp [X]
    calc ((AllL.filter fun (L : W →ₗ[ZMod p] X) => ¬ Function.Surjective ⇑L).card : ℝ)
        ≤ ((dualNe0.biUnion (fun ξ => AllL.filter fun L => ξ.comp L = 0)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ ξ ∈ dualNe0, ((AllL.filter fun L => ξ.comp L = 0).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ _ξ ∈ dualNe0, (AllL.card : ℝ) / ((p : ℝ) ^ (2 * n)) := by
          refine Finset.sum_congr rfl fun ξ hξ => ?_
          have := hdual_count ξ (Finset.mem_filter.mp hξ).2
          rw [eq_div_iff (by positivity)]; exact this
      _ = (dualNe0.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ (2 * n))) := by simp
      _ ≤ (p : ℝ) ^ n * ((AllL.card : ℝ) / ((p : ℝ) ^ (2 * n))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_dual) (by positivity)
      _ = (AllL.card : ℝ) / ((p : ℝ) ^ n) := by
          have hpow2 : (p : ℝ) ^ (2 * n) = (p : ℝ) ^ n * (p : ℝ) ^ n := by
            rw [← pow_add, show n + n = 2 * n by omega]
          rw [hpow2]
          field_simp [hp_pos.ne']
  -- Count colliding cubes for each `c ∈ C`.
  have hcoll_c : ∀ c ∈ C,
      ((AllL.filter fun L =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) ≤
      (2 : ℝ) ^ d * (B.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n)) := by
    intro c _
    let pairs := (Finset.univ : Finset (Fin d → Bool)) ×ˢ B
    have hsub : AllL.filter (fun L =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω) ⊆
        (pairs.filter fun p_ωw => p_ωw.2 ≠ cubePt c.1 c.2 p_ωw.1).biUnion
          (fun p_ωw => AllL.filter fun L => L (p_ωw.2 - cubePt c.1 c.2 p_ωw.1) = 0) := by
      intro L hL
      rw [Finset.mem_filter] at hL
      have hnot := hL.2
      push Not at hnot
      obtain ⟨ω, w, hwB, hLw, hne⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨(ω, w),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hwB⟩, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub, hLw, sub_self]⟩⟩
    calc _ ≤ (((pairs.filter fun p_ωw => p_ωw.2 ≠ cubePt c.1 c.2 p_ωw.1).biUnion
            (fun p_ωw => AllL.filter fun L => L (p_ωw.2 - cubePt c.1 c.2 p_ωw.1) = 0)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ p_ωw ∈ pairs.filter (fun p_ωw => p_ωw.2 ≠ cubePt c.1 c.2 p_ωw.1),
            ((AllL.filter fun L => L (p_ωw.2 - cubePt c.1 c.2 p_ωw.1) = 0).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ _p_ωw ∈ pairs.filter (fun p_ωw => p_ωw.2 ≠ cubePt c.1 c.2 p_ωw.1),
            ((AllL.card : ℝ) / ((p : ℝ) ^ n)) := by
          refine Finset.sum_congr rfl fun p_ωw hp => ?_
          have hne : p_ωw.2 - cubePt c.1 c.2 p_ωw.1 ≠ 0 :=
            sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
          rw [eq_div_iff (by positivity)]
          exact hker_count _ hne
      _ = ((pairs.filter fun p_ωw => p_ωw.2 ≠ cubePt c.1 c.2 p_ωw.1).card : ℝ) *
            ((AllL.card : ℝ) / ((p : ℝ) ^ n)) := by simp
      _ ≤ (pairs.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (2 : ℝ) ^ d * (B.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n)) := by
          simp [pairs]
  -- Define badness score `score L = (if ¬ Surj L then 1 else 0) + (num_bad cubes for L) / |C|`.
  let score : (W →ₗ[ZMod p] X) → ℝ := fun L =>
    (if Function.Surjective ⇑L then (0 : ℝ) else 1) +
    ((C.filter fun c =>
      ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) /
      (C.card : ℝ)
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
  have hsum_score : ∑ L ∈ AllL, score L ≤ (AllL.card : ℝ) * (1 / 2) := by
    simp only [score, Finset.sum_add_distrib, ← Finset.sum_div]
    have h1 : ∑ L ∈ AllL, (if Function.Surjective ⇑L then (0 : ℝ) else 1) =
        ((AllL.filter fun (L : W →ₗ[ZMod p] X) => ¬ Function.Surjective ⇑L).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ L ∈ AllL, ((C.filter fun c =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) =
        ∑ c ∈ C, ((AllL.filter fun L =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [h1, h2]
    have h3 : ∑ c ∈ C, ((AllL.filter fun L =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) ≤
        (C.card : ℝ) * ((2 : ℝ) ^ d * (B.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n))) := by
      calc _ ≤ ∑ _c ∈ C, ((2 : ℝ) ^ d * (B.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n))) :=
            Finset.sum_le_sum hcoll_c
        _ = _ := by simp
    have h4 : (∑ c ∈ C, ((AllL.filter fun L =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ)) /
        (C.card : ℝ) ≤ (2 : ℝ) ^ d * (B.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n)) := by
      rw [div_le_iff₀ hC_pos]; linarith
    have h5 : (AllL.card : ℝ) / ((p : ℝ) ^ n) +
        (2 : ℝ) ^ d * (B.card : ℝ) * ((AllL.card : ℝ) / ((p : ℝ) ^ n)) =
        (AllL.card : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ n) + (2 : ℝ) ^ d * (B.card : ℝ) / ((p : ℝ) ^ n)) := by
      ring
    have h6 := mul_le_mul_of_nonneg_left hsmall hcard_L_pos.le
    linarith
  -- Wait: if `score L ≤ 1/2`, then `L` MUST be surjective (else `score L ≥ 1 > 1/2`) AND `num_bad ≤ |C|/2`!
  obtain ⟨L, _, hL_le⟩ : ∃ L ∈ AllL, score L ≤ 1 / 2 := by
    by_contra hall; push Not at hall
    have hgt : (AllL.card : ℝ) * (1 / 2) < ∑ L ∈ AllL, score L := by
      have hne : AllL.Nonempty := ⟨0, Finset.mem_univ 0⟩
      calc (AllL.card : ℝ) * (1 / 2) = ∑ _L ∈ AllL, (1 / 2 : ℝ) := by simp
        _ < ∑ L ∈ AllL, score L := Finset.sum_lt_sum_of_nonempty hne hall
    linarith
  have hL_surj : Function.Surjective L := by
    by_contra hns
    have hbad_nonneg : 0 ≤ ((C.filter fun c =>
        ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) /
        (C.card : ℝ) := by positivity
    simp only [score, hns, ↓reduceIte] at hL_le
    linarith
  have hbad_le_half : ((C.filter fun c =>
      ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) ≤
      (C.card : ℝ) / 2 := by
    simp only [score, hL_surj, ↓reduceIte, zero_add] at hL_le
    rw [div_le_iff₀ hC_pos] at hL_le
    linarith
  have hpart : (C.filter fun c =>
      ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card +
      (C.filter fun c =>
      ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card =
      C.card := by
    simpa using Finset.sum_filter_add_sum_filter_not C
      (fun c => ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω)
      (fun _ => (1 : ℕ))
  have hpartR : ((C.filter fun c =>
      ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) +
      ((C.filter fun c =>
      ¬ ∀ ω : Fin d → Bool, ∀ w ∈ B, L w = L (cubePt c.1 c.2 ω) → w = cubePt c.1 c.2 ω).card : ℝ) =
      (C.card : ℝ) := by exact_mod_cast hpart
  exact ⟨L, hL_surj, by linarith⟩

/-- Extend a surjective linear map `L : (Fin (2n) → ZMod p) →ₗ (Fin n → ZMod p)` to a linear
equivalence `e : (Fin (2n) → ZMod p) ≃ₗ (Fin n → ZMod p) × (Fin n → ZMod p)` with `(e w).1 = L w`. -/
lemma extend_surjective_to_equiv {p n : ℕ} [Fact p.Prime]
    (L : (Fin (2 * n) → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) (hL : Function.Surjective L) :
    ∃ e : (Fin (2 * n) → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) × (Fin n → ZMod p),
      ∀ w, (e w).1 = L w := by
  let W := Fin (2 * n) → ZMod p
  let X := Fin n → ZMod p
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hs_apply : ∀ x : X, L (s x) = x := fun x => LinearMap.congr_fun hs x
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker L) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL, finrank_top] at h1
    have hW : Module.finrank (ZMod p) W = 2 * n := by simp [W]
    have hX : Module.finrank (ZMod p) X = n := by simp [X]
    rw [hW, hX] at h1
    omega
  have hX_dim : Module.finrank (ZMod p) X = n := by simp [X]
  let eKer : LinearMap.ker L ≃ₗ[ZMod p] X :=
    LinearEquiv.ofFinrankEq (LinearMap.ker L) X (by rw [hker_dim, hX_dim])
  refine ⟨{
    toFun := fun w => (L w, eKer ⟨w - s (L w), by
      rw [LinearMap.mem_ker, map_sub, hs_apply, sub_self]⟩)
    map_add' := fun w1 w2 => by
      ext i
      · simp
      · change (eKer ⟨w1 + w2 - s (L (w1 + w2)), _⟩) i =
          (eKer ⟨w1 - s (L w1), _⟩ + eKer ⟨w2 - s (L w2), _⟩) i
        rw [← map_add]
        refine congrFun (congrArg eKer (Subtype.ext ?_)) i
        simp only [map_add, Submodule.coe_add]; abel
    map_smul' := fun c w => by
      ext i
      · simp
      · change (eKer ⟨c • w - s (L (c • w)), _⟩) i = (c • eKer ⟨w - s (L w), _⟩) i
        rw [← map_smul]
        refine congrFun (congrArg eKer (Subtype.ext ?_)) i
        simp only [map_smul, SetLike.val_smul, smul_sub]
    invFun := fun xy => s xy.1 + (eKer.symm xy.2).1
    left_inv := fun w => by
      simp only [LinearEquiv.symm_apply_apply]
      abel
    right_inv := fun ⟨x, y⟩ => by
      have hker0 : L (eKer.symm y).1 = 0 := (eKer.symm y).2
      ext i
      · simp [map_add, hs_apply, hker0]
      · have h1 : s x + (eKer.symm y).1 - s (L (s x + (eKer.symm y).1)) = (eKer.symm y).1 := by
          rw [map_add, hs_apply, hker0, add_zero, add_sub_cancel_left]
        have h2 : (⟨s x + (eKer.symm y).1 - s (L (s x + (eKer.symm y).1)), by
            rw [LinearMap.mem_ker, map_sub, hs_apply, sub_self]⟩ : LinearMap.ker L) = eKer.symm y :=
          Subtype.ext h1
        change (eKer ⟨s x + (eKer.symm y).1 - s (L (s x + (eKer.symm y).1)), _⟩) i = y i
        rw [h2, LinearEquiv.apply_symm_apply]
  }, fun _ => rfl⟩


end
end Conjectures.BenGreen.U4Lower
