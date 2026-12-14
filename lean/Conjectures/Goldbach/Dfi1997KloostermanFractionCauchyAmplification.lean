import Mathlib

theorem Conjectures.Goldbach.Dfi1997KloostermanFractionCauchyAmplification : (letI := Classical.propDecidable;
∀ (a M N : ℕ) (α β : ℕ → ℂ),
  1 ≤ a → 1 ≤ M → 1 ≤ N →
  ‖∑ m ∈ Finset.Ioc M (2 * M),
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
        α m * β n *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ^ 2 ≤
    (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
      ‖∑ n₁ ∈ Finset.Ioc N (2 * N), ∑ n₂ ∈ Finset.Ioc N (2 * N),
          β n₁ * (starRingEnd ℂ) (β n₂) *
            (∑ m ∈ (Finset.Ioc M (2 * M)).filter
                (fun m : ℕ => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                 (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ))))‖) := by
  let _ := Classical.propDecidable
  intro a M N α β _ha _hM _hN
  let Mset : Finset ℕ := Finset.Ioc M (2 * M)
  let Nset : Finset ℕ := Finset.Ioc N (2 * N)
  let e : ℕ → ℕ → ℂ := fun m n =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))
  let S : ℕ → ℂ := fun m =>
    ∑ n ∈ Nset.filter (fun n : ℕ => Nat.Coprime m n), β n * e m n
  have h_factor :
      ∑ m ∈ Mset,
        ∑ n ∈ Nset.filter (fun n : ℕ => Nat.Coprime m n), α m * β n * e m n =
      ∑ m ∈ Mset, α m * S m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have h_cs :
      ‖∑ m ∈ Mset, α m * S m‖ ^ 2 ≤
        (∑ m ∈ Mset, ‖α m‖ ^ 2) * (∑ m ∈ Mset, ‖S m‖ ^ 2) := by
    have h1 : ‖∑ m ∈ Mset, α m * S m‖ ≤ ∑ m ∈ Mset, ‖α m‖ * ‖S m‖ := by
      calc
        ‖∑ m ∈ Mset, α m * S m‖
            ≤ ∑ m ∈ Mset, ‖α m * S m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Mset, ‖α m‖ * ‖S m‖ :=
            Finset.sum_congr rfl fun m _ => norm_mul _ _
    have h2 : ‖∑ m ∈ Mset, α m * S m‖ ^ 2 ≤ (∑ m ∈ Mset, ‖α m‖ * ‖S m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact le_trans h2
      (Finset.sum_mul_sq_le_sq_mul_sq Mset (fun m => ‖α m‖) (fun m => ‖S m‖))
  have h_conj_e : ∀ m n : ℕ,
      (starRingEnd ℂ) (e m n) =
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
          (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))) := by
    intro m n
    dsimp only [e]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, map_ofNat]
    ring
  have h_exp_mul : ∀ m n₁ n₂ : ℕ,
      e m n₁ * (starRingEnd ℂ) (e m n₂) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
           (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ))) := by
    intro m n₁ n₂
    rw [h_conj_e]
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  have h_expand :
      ((∑ m ∈ Mset, ‖S m‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
          β n₁ * (starRingEnd ℂ) (β n₂) *
            (∑ m ∈ Mset.filter (fun m : ℕ => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                 (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ)))) := by
    calc
      ((∑ m ∈ Mset, ‖S m‖ ^ 2 : ℝ) : ℂ)
          = ∑ m ∈ Mset, S m * (starRingEnd ℂ) (S m) := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      _ = ∑ m ∈ Mset, ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            if Nat.Coprime m n₁ ∧ Nat.Coprime m n₂ then
              β n₁ * (starRingEnd ℂ) (β n₂) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                   (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ)))
            else 0 := by
              refine Finset.sum_congr rfl fun m _ => ?_
              dsimp only [S]
              rw [map_sum, Finset.sum_mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun n₁ _ => ?_
              split_ifs with h1
              · rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun n₂ _ => ?_
                split_ifs with h2 h12 h12
                · rw [map_mul]
                  calc
                    β n₁ * e m n₁ * ((starRingEnd ℂ) (β n₂) * (starRingEnd ℂ) (e m n₂))
                        = β n₁ * (starRingEnd ℂ) (β n₂) * (e m n₁ * (starRingEnd ℂ) (e m n₂)) := by ring
                    _ = _ := by rw [h_exp_mul]
                · exact absurd ⟨h1, h2⟩ h12
                · exact absurd h12.2 h2
                · rfl
              · exact (Finset.sum_eq_zero fun n₂ _ => by
                  split_ifs with h12
                  · exact absurd h12.1 h1
                  · rfl).symm
      _ = ∑ n₁ ∈ Nset, ∑ m ∈ Mset, ∑ n₂ ∈ Nset,
            if Nat.Coprime m n₁ ∧ Nat.Coprime m n₂ then
              β n₁ * (starRingEnd ℂ) (β n₂) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                   (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ)))
            else 0 := Finset.sum_comm
      _ = ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ∑ m ∈ Mset,
            if Nat.Coprime m n₁ ∧ Nat.Coprime m n₂ then
              β n₁ * (starRingEnd ℂ) (β n₂) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                   (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ)))
            else 0 := by
              refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
      _ = ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            β n₁ * (starRingEnd ℂ) (β n₂) *
              (∑ m ∈ Mset.filter (fun m : ℕ => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                   (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ)))) := by
              refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
              rw [← Finset.sum_filter, Finset.mul_sum]
  have h_norm :
      ∑ m ∈ Mset, ‖S m‖ ^ 2 =
        ‖∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
          β n₁ * (starRingEnd ℂ) (β n₂) *
            (∑ m ∈ Mset.filter (fun m : ℕ => Nat.Coprime m n₁ ∧ Nat.Coprime m n₂),
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₁ : ℂ) -
                 (((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) : ℂ) / (n₂ : ℂ))))‖ := by
    rw [← h_expand, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => sq_nonneg _)]
  change ‖∑ m ∈ Mset, ∑ n ∈ Nset.filter (fun n : ℕ => Nat.Coprime m n), α m * β n * e m n‖ ^ 2 ≤ _
  rw [h_factor, ← h_norm]
  exact h_cs
