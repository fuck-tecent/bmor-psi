import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamQLSFI

/-!
# Type II Dispersion Seam Full-Box Bilinear Bound (`TypeIIDispersionSeamBoxFI`)

Combines the projective equivalence partition `seam_det_equiv_partition`, the `4`-sign split
`(u₁, u₂)` plus `z2Det > 0` / `< 0` symmetry, and dyadic decomposition of `r₂' ∈ [R_lo, R_hi]`
on top of `seam_whitney_gaussian_bilinear_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Section 4: Full Box Swapped Bilinear Bound (Equivalence Partition + 4 Signs + Dyadic `r₂'`) -/

set_option maxHeartbeats 600000 in
/-- Full decoupled swapped bilinear bound on `S ⊆ [-M, M]^2` (primitive, `u ≠ 0`, `g ∣ a`)
with modulus congruence `Q ∣ z2Det p₁ p₂` and `r ∈ oddSqf R_hi` (`R_lo ≤ r ≤ R_hi`, `τ(r) ≤ T_τ`,
coprime to `g`). Uses zero-loss `~_Q` equivalence partition, 4-quadrant sign split, `z2Det > 0` / `< 0`
symmetry, and dyadic decomposition `[R_lo, R_hi]`. -/
theorem seam_box_full_swapped_bilinear_le {C_hb ε : ℝ} (hC_hb : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {M R_lo R_hi T_τ D₀ g Q J N : ℕ} (hM : 1 ≤ M) (hRlo : 1 ≤ R_lo) (hRlo_hi : R_lo ≤ R_hi)
    (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ R_lo) (hg : 1 ≤ g)
    (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    {T_ξ K_scale B_max : ℝ} (hTξ : 1 ≤ T_ξ) (hKscale : 0 < K_scale) (hBmax_nn : 0 ≤ B_max)
    (hBmax : ∀ R : ℕ, R_lo / 2 ≤ R → R ≤ R_hi → 1 ≤ R →
      let L_f := 2 * M + 2
      let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
      let M_qls : ℝ := (D₀ : ℝ) +
        4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
          ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls ≤ B_max)
    (v₁ v₂ : ℤ × ℤ)
    {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ |p.1| ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ) ∧
      Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    {β₁ β₂ : ℤ × ℤ → ℂ} (hβ₁ : ∀ p, ‖β₁ p‖ ≤ 1) (hβ₂ : ∀ p, ‖β₂ p‖ ≤ 1)
    {w_r : ℕ → ℂ} (hw : ∀ r, ‖w_r r‖ ≤ 1) :
    let Rset := (oddSqf R_hi).filter (fun r => R_lo ≤ r ∧ r.divisors.card ≤ T_τ ∧ Nat.Coprime g r)
    let a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
    ‖∑ p₁ ∈ S, ∑ p₂ ∈ S, if z2Det p₁ p₂ ≠ 0 ∧ (Q : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ *
          ∑ r ∈ Rset.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
            w_r r *
            ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0‖ ≤
      1728 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (S.card : ℝ) +
      8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2 * (R_hi : ℝ) *
        (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
  dsimp only
  set Rset := (oddSqf R_hi).filter (fun r => R_lo ≤ r ∧ r.divisors.card ≤ T_τ ∧ Nat.Coprime g r)
  set a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
  -- Step 1: Zero-loss equivalence partition `classes` of `S` modulo `Q`
  let F_pair : (ℤ × ℤ) → (ℤ × ℤ) → ℂ := fun p₁ p₂ =>
    if z2Det p₁ p₂ ≠ 0 then
      β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Rset.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w_r r *
          ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
          (jacobiSym (a' p₁ * a' p₂) r : ℂ)
    else 0
  have hrew_Q : (∑ p₁ ∈ S, ∑ p₂ ∈ S, if z2Det p₁ p₂ ≠ 0 ∧ (Q : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ *
          ∑ r ∈ Rset.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
            w_r r *
            ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0) =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F_pair p₁ p₂ else 0 := by
    refine Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => by
      dsimp only [F_pair]; by_cases h1 : z2Det p₁ p₂ ≠ 0 <;> by_cases h2 : (Q : ℤ) ∣ z2Det p₁ p₂ <;> simp [h1, h2]))
  rw [hrew_Q]
  obtain ⟨classes, hcls_sub, hcls_card, hcls_sum⟩ :=
    seam_det_equiv_partition Q S (fun p hp => (hS p hp).2.2.2.1) F_pair
  rw [hcls_sum]
  -- Step 2: Bound each class `C ∈ classes`
  have hper_class : ∀ C ∈ classes,
      ‖∑ p₁ ∈ C, ∑ p₂ ∈ C, F_pair p₁ p₂‖ ≤
        1728 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (C.card : ℝ) +
        8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (C.card : ℝ) ^ 2 * (R_hi : ℝ) *
          (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
    intro C hC
    have hCS : C ⊆ S := hcls_sub C hC
    -- Partition `Rset` into dyadic blocks `R_j = 2^j` (`j ∈ range (Nat.log 2 R_hi + 1)`)
    let K_dyad := Nat.log 2 R_hi + 1
    let R_blk : ℕ → Finset ℕ := fun j => Rset.filter (fun r => 2 ^ j ≤ r ∧ r < 2 ^ (j + 1))
    have hR_disj : ((Finset.range K_dyad) : Set ℕ).PairwiseDisjoint R_blk := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro r hr₁ hr₂
      rcases (Finset.mem_filter.mp hr₁).2 with ⟨ha₁, hb₁⟩
      rcases (Finset.mem_filter.mp hr₂).2 with ⟨ha₂, hb₂⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hle : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hR_union : (Finset.range K_dyad).biUnion R_blk = Rset := by
      ext r
      simp only [Finset.mem_biUnion, R_blk, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, _, hr, _, _⟩; exact hr
      · intro hr
        have hr_le : r ≤ R_hi := by
          have := (Finset.mem_filter.mp hr).1
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.2
        have hr_pos : 1 ≤ r := by
          have := (Finset.mem_filter.mp hr).1
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1
        exact ⟨Nat.log 2 r, Nat.lt_succ_of_le (Nat.log_mono_right hr_le), hr,
          Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) r⟩
    have hsplit_dyad : (∑ p₁ ∈ C, ∑ p₂ ∈ C, F_pair p₁ p₂) =
        ∑ j ∈ Finset.range K_dyad, ∑ p₁ ∈ C, ∑ p₂ ∈ C,
          if z2Det p₁ p₂ ≠ 0 then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0 := by
      have hinner : ∀ p₁ ∈ C, ∀ p₂ ∈ C, F_pair p₁ p₂ =
          ∑ j ∈ Finset.range K_dyad, if z2Det p₁ p₂ ≠ 0 then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0 := by
        intro p₁ _ p₂ _
        dsimp only [F_pair]
        by_cases hne : z2Det p₁ p₂ ≠ 0
        · rw [if_pos hne]; simp_rw [if_pos hne]; rw [← Finset.mul_sum]
          congr 1
          have hbi_f : ((Finset.range K_dyad).biUnion (fun j =>
              (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs))) =
              Rset.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) := by
            rw [← hR_union]; ext r; simp only [Finset.mem_biUnion, Finset.mem_filter]; tauto
          rw [← hbi_f, Finset.sum_biUnion]
          intro j₁ hj₁ j₂ hj₂ hne_j
          exact (hR_disj hj₁ hj₂ hne_j).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        · simp [hne]
      rw [Finset.sum_congr rfl (fun p₁ hp₁ => Finset.sum_congr rfl (fun p₂ hp₂ => hinner p₁ hp₁ p₂ hp₂))]
      rw [Finset.sum_comm]
      have h2 : ∀ p₁ ∈ C, (∑ p₂ ∈ C, ∑ j ∈ Finset.range K_dyad,
          if z2Det p₁ p₂ ≠ 0 then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) =
          ∑ j ∈ Finset.range K_dyad, ∑ p₂ ∈ C,
            if z2Det p₁ p₂ ≠ 0 then
              β₁ p₁ * β₂ p₂ *
                ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  w_r r *
                  ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0 := fun _ _ => Finset.sum_comm
      rw [Finset.sum_comm, Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [hsplit_dyad]
    refine (norm_sum_le _ _).trans ?_
    -- Bound each dyadic block `j < K_dyad`
    have hper_j : ∀ j ∈ Finset.range K_dyad,
        ‖∑ p₁ ∈ C, ∑ p₂ ∈ C,
          if z2Det p₁ p₂ ≠ 0 then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0‖ ≤
        1728 * (J : ℝ) * B_max * (C.card : ℝ) +
        8 * (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
      intro j hj
      by_cases hne_R : (R_blk j).Nonempty
      · rcases hne_R with ⟨r₀, hr₀⟩
        rcases Finset.mem_filter.mp hr₀ with ⟨hr₀_set, hr₀_lo, hr₀_hi⟩
        have hr₀_Rlo : R_lo ≤ r₀ := (Finset.mem_filter.mp hr₀_set).2.1
        have hr₀_Rhi : r₀ ≤ R_hi := by
          have := (Finset.mem_filter.mp hr₀_set).1
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.2
        set R := 2 ^ j
        have hR_pos : 1 ≤ R := Nat.one_le_pow j 2 (by norm_num)
        have hR_le_hi : R ≤ R_hi := hr₀_lo.trans hr₀_Rhi
        have hR_ge_lo : R_lo / 2 ≤ R := by
          have : R_lo < 2 * R := by
            have : 2 ^ (j + 1) = 2 * R := by rw [pow_succ, mul_comm]
            omega
          omega
        have hD₀_le_2R : D₀ ≤ 2 * R := hD₀_le.trans (by
          have : 2 ^ (j + 1) = 2 * R := by rw [pow_succ, mul_comm]
          omega)
        -- Map `C` to positive-`u` coordinates by splitting `C_pos` (`p.1 > 0`) and `C_neg` (`p.1 < 0`, mapped via `p ↦ (-p.1, -p.2)`)
        let C_pos := C.filter (fun p => 0 < p.1)
        let C_neg := C.filter (fun p => p.1 < 0)
        have hC_disj : Disjoint C_pos C_neg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
        have hC_union : C_pos ∪ C_neg = C := by
          ext p; simp only [C_pos, C_neg, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hp; exact (lt_or_gt_of_ne (hS p (hCS hp)).1).elim (fun h => Or.inr ⟨hp, h⟩) (fun h => Or.inl ⟨hp, h⟩)
        -- Helper: bound a single sign-pair `(A, B)` mapped to `[1, M] × [-M, M]`
        let w_j : ℕ → ℝ := fun r => if R_lo ≤ r ∧ r ≤ R_hi then 1 else 0
        have hw_j : ∀ r, 0 ≤ w_j r ∧ w_j r ≤ 1 := fun r => by dsimp only [w_j]; split_ifs <;> norm_num
        have hRblk_eq : ∀ r ∈ (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r),
            w_j r = if r ∈ R_blk j then 1 else 0 := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrD, hcop⟩
          simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hrD
          dsimp only [w_j, R_blk, Rset]
          have hpow : 2 ^ (j + 1) = 2 * R := by rw [pow_succ, mul_comm]
          by_cases hcond : R_lo ≤ r ∧ r ≤ R_hi
          · rw [if_pos hcond, if_pos]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hcond.1, hrD.2.2, hcop⟩, hrD.2.1, by omega⟩
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hrD.1.1.1, hcond.2⟩, hrD.1.2.1, hrD.1.2.2⟩
          · rw [if_neg hcond, if_neg]
            intro hmem
            rcases Finset.mem_filter.mp hmem with ⟨hm1, _, _⟩
            rcases Finset.mem_filter.mp hm1 with ⟨hm2, hlo', _, _⟩
            simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm2
            exact hcond ⟨hlo', hm2.1.2⟩
        have hRblk_sub : R_blk j ⊆ (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r) := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr1, hlo, hhi⟩
          rcases Finset.mem_filter.mp hr1 with ⟨hr2, _, htau, hcop⟩
          simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hr2
          have hpow : 2 ^ (j + 1) = 2 * R := by rw [pow_succ, mul_comm]
          refine Finset.mem_filter.mpr ⟨?_, hcop⟩
          simp only [oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨⟨hr2.1.1, by omega⟩, hr2.2.1, hr2.2.2⟩, hlo, htau⟩
        -- Map `S_abs := C_pos ∪ C_neg.image (fun p => (-p.1, -p.2))` (all have `p.1 ∈ [1, M]`!)
        let flipPt : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1, -p.2)
        have hflip_inv : ∀ p, flipPt (flipPt p) = p := fun p => by dsimp only [flipPt]; ext <;> ring
        have hflip_inj : Function.Injective flipPt := Function.LeftInverse.injective hflip_inv
        let S_abs : Finset (ℤ × ℤ) := C_pos ∪ C_neg.image flipPt
        have hS_abs_card : S_abs.card ≤ C.card := by
          calc S_abs.card ≤ C_pos.card + (C_neg.image flipPt).card := Finset.card_union_le _ _
            _ = C_pos.card + C_neg.card := by rw [Finset.card_image_of_injective _ hflip_inj]
            _ = C.card := by rw [← Finset.card_union_of_disjoint hC_disj, hC_union]
        have hS_abs_ok : ∀ p ∈ S_abs, 1 ≤ p.1 ∧ p.1 ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ) ∧
            Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · rcases Finset.mem_filter.mp hp1 with ⟨hpC, hp_pos⟩
            have hs := hS p (hCS hpC)
            exact ⟨by omega, (abs_le.mp hs.2.1).2, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
          · rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
            rcases Finset.mem_filter.mp hq with ⟨hqC, hq_neg⟩
            have hs := hS q (hCS hqC)
            dsimp only [flipPt]
            refine ⟨by omega, by linarith [(abs_le.mp hs.2.1).1], by simpa using hs.2.2.1,
              by simpa [Int.gcd] using hs.2.2.2.1, ?_⟩
            have : (-q.1) * v₁.1 + (-q.2) * v₂.1 = -(q.1 * v₁.1 + q.2 * v₂.1) := by ring
            rw [this]; exact dvd_neg.mpr hs.2.2.2.2
        -- For each of the 4 sign pairs `(s₁, s₂) ∈ {true, false}^2`, bound the `(pos_det)` and `(neg_det)` parts!
        let partSum : Bool → Bool → ℂ := fun b₁ b₂ =>
          let A := if b₁ then C_pos else C_neg
          let B := if b₂ then C_pos else C_neg
          ∑ p₁ ∈ A, ∑ p₂ ∈ B,
            if z2Det p₁ p₂ ≠ 0 then
              β₁ p₁ * β₂ p₂ *
                ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  w_r r *
                  ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0
        have h4split' : (∑ p₁ ∈ C, ∑ p₂ ∈ C,
            if z2Det p₁ p₂ ≠ 0 then
              β₁ p₁ * β₂ p₂ *
                ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  w_r r *
                  ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0) =
            (partSum true true + partSum true false) + (partSum false true + partSum false false) := by
          dsimp only [partSum]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hinner_u : ∀ X : Finset (ℤ × ℤ),
              (∑ p₁ ∈ X, ∑ p₂ ∈ C,
                if z2Det p₁ p₂ ≠ 0 then
                  β₁ p₁ * β₂ p₂ *
                    ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      w_r r *
                      ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                      (jacobiSym (a' p₁ * a' p₂) r : ℂ)
                else 0) =
              (∑ p₁ ∈ X, ∑ p₂ ∈ C_pos, _) + (∑ p₁ ∈ X, ∑ p₂ ∈ C_neg, _) := fun X => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun p₁ _ => ?_)
            conv_lhs => rw [← hC_union]
            exact Finset.sum_union hC_disj
          have hC_outer := Finset.sum_union (s₁ := C_pos) (s₂ := C_neg)
            (f := fun p₁ => ∑ p₂ ∈ C,
              if z2Det p₁ p₂ ≠ 0 then
                β₁ p₁ * β₂ p₂ *
                  ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_r r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0) hC_disj
          rw [hC_union] at hC_outer
          rw [hC_outer, hinner_u C_pos, hinner_u C_neg]
        have hpart_bound : ∀ b₁ b₂ : Bool,
            ‖partSum b₁ b₂‖ ≤
              432 * (J : ℝ) * B_max * (C.card : ℝ) +
              2 * (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
          intro b₁ b₂
          let γ₁ : ℤ × ℤ → ℂ := fun p =>
            if b₁ then (if p ∈ C_pos then β₁ p else 0)
            else (if flipPt p ∈ C_neg then β₁ (flipPt p) else 0)
          let γ₂ : ℤ × ℤ → ℂ := fun p =>
            if b₂ then (if p ∈ C_pos then β₂ p else 0)
            else (if flipPt p ∈ C_neg then β₂ (flipPt p) else 0)
          have hγ₁ : ∀ p, ‖γ₁ p‖ ≤ 1 := fun p => by dsimp only [γ₁]; split_ifs <;> simp [hβ₁]
          have hγ₂ : ∀ p, ‖γ₂ p‖ ≤ 1 := fun p => by dsimp only [γ₂]; split_ifs <;> simp [hβ₂]
          let sgn_r : ℕ → ℂ := fun r =>
            (if b₁ = b₂ then (1 : ℂ) else (jacobiSym (-1 : ℤ) r : ℂ))
          let w_eff : ℕ → ℂ := fun r => w_r r * (((w_j r : ℝ) : ℂ) * sgn_r r)
          have hw_eff : ∀ r, ‖w_eff r‖ ≤ 1 := by
            intro r; dsimp only [w_eff, sgn_r]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_j r).1]
            have hs : ‖if b₁ = b₂ then (1 : ℂ) else (jacobiSym (-1 : ℤ) r : ℂ)‖ ≤ 1 := by
              split_ifs
              · simp
              · rw [Complex.norm_intCast]
                rcases jacobiSym.trichotomy (-1 : ℤ) r with h | h | h <;> (rw [h]; norm_num)
            have h1 := hw r
            have h2 := (hw_j r).2
            calc ‖w_r r‖ * (w_j r * ‖if b₁ = b₂ then (1 : ℂ) else (jacobiSym (-1 : ℤ) r : ℂ)‖)
                ≤ 1 * (1 * 1) :=
                  mul_le_mul h1 (mul_le_mul h2 hs (norm_nonneg _) zero_le_one)
                    (mul_nonneg (hw_j r).1 (norm_nonneg _)) zero_le_one
              _ = 1 := by ring
          have hpart_rew : partSum b₁ b₂ =
              ∑ p₁ ∈ S_abs, ∑ p₂ ∈ S_abs, if z2Det p₁ p₂ ≠ 0 then
                γ₁ p₁ * γ₂ p₂ *
                  ∑ r ∈ ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_eff r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0 := by
            have hflip_det : ∀ p q : ℤ × ℤ, z2Det (flipPt p) q = -z2Det p q ∧ z2Det p (flipPt q) = -z2Det p q ∧
                z2Det (flipPt p) (flipPt q) = z2Det p q := fun p q => by
              unfold z2Det flipPt; constructor <;> [ring; constructor <;> ring]
            have hflip_a' : ∀ p : ℤ × ℤ, (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1) → a' (flipPt p) = -a' p := fun p hd => by
              dsimp only [a', flipPt]
              have h1 : (-p.1) * v₁.1 + (-p.2) * v₂.1 = -(p.1 * v₁.1 + p.2 * v₂.1) := by ring
              rw [h1, Int.neg_ediv_of_dvd hd]
            have hsum_A : ∀ (b : Bool) (F : ℤ × ℤ → ℂ),
                (∑ p ∈ (if b then C_pos else C_neg), F p) =
                ∑ p ∈ S_abs, if b then (if p ∈ C_pos then F p else 0)
                  else (if flipPt p ∈ C_neg then F (flipPt p) else 0) := by
              intro b F
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hsub : C_neg.image flipPt ⊆ S_abs := Finset.subset_union_right
                rw [← Finset.sum_subset hsub]
                · rw [Finset.sum_image (fun x _ y _ h => hflip_inj h)]
                  refine Finset.sum_congr rfl (fun p hp => by rw [hflip_inv, if_pos hp])
                · intro p _ hnot
                  have hnf : flipPt p ∉ C_neg := fun hm =>
                    hnot (Finset.mem_image.mpr ⟨flipPt p, hm, hflip_inv p⟩)
                  rw [if_neg hnf]
              · simp only [↓reduceIte]
                have hsub : C_pos ⊆ S_abs := Finset.subset_union_left
                rw [← Finset.sum_subset hsub]
                · refine Finset.sum_congr rfl (fun p hp => by rw [if_pos hp])
                · intro p _ hnot; rw [if_neg hnot]
            have hsum_pos : ∀ F : ℤ × ℤ → ℂ, (∑ p ∈ C_pos, F p) =
                ∑ p ∈ S_abs, if p ∈ C_pos then F p else 0 := fun F => by
              have h := hsum_A true F; simp only [↓reduceIte] at h; exact h
            have hsum_neg : ∀ F : ℤ × ℤ → ℂ, (∑ p ∈ C_neg, F p) =
                ∑ p ∈ S_abs, if flipPt p ∈ C_neg then F (flipPt p) else 0 := fun F => by
              have h := hsum_A false F; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
            dsimp only [partSum]
            rw [hsum_A b₁]
            refine Finset.sum_congr rfl (fun p₁ hp₁ => ?_)
            cases b₁ <;> cases b₂
            · simp only [Bool.false_eq_true, ↓reduceIte, γ₁, γ₂, w_eff, sgn_r]
              by_cases h1m : flipPt p₁ ∈ C_neg
              · rw [if_pos h1m, hsum_neg]
                refine Finset.sum_congr rfl (fun p₂ hp₂ => ?_)
                by_cases h2m : flipPt p₂ ∈ C_neg
                · rw [if_pos h2m, if_pos h1m, if_pos h2m]
                  have hd_eq : z2Det (flipPt p₁) (flipPt p₂) = z2Det p₁ p₂ := (hflip_det p₁ p₂).2.2
                  have hna1 : (flipPt p₁).1.natAbs = p₁.1.natAbs := Int.natAbs_neg _
                  have hna2 : (flipPt p₂).1.natAbs = p₂.1.natAbs := Int.natAbs_neg _
                  have ha1 := hflip_a' p₁ (hS_abs_ok p₁ hp₁).2.2.2.2
                  have ha2 := hflip_a' p₂ (hS_abs_ok p₂ hp₂).2.2.2.2
                  rw [hd_eq, hna1, hna2, ha1, ha2, neg_mul_neg]
                  by_cases hne : z2Det p₁ p₂ ≠ 0
                  · rw [if_pos hne, if_pos hne]
                    apply congrArg (fun x => β₁ (flipPt p₁) * β₂ (flipPt p₂) * x)
                    rw [← Finset.sum_subset (Finset.filter_subset_filter _ hRblk_sub)]
                    · refine Finset.sum_congr rfl (fun r hr => ?_)
                      have hrD := (Finset.mem_filter.mp hr).1
                      rw [hRblk_eq r (hRblk_sub hrD), if_pos hrD]; simp
                    · intro r hr hnot
                      have hrD := (Finset.mem_filter.mp hr).1
                      have hnr : r ∉ R_blk j := fun hm => hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hr).2⟩)
                      rw [hRblk_eq r hrD, if_neg hnr]; simp
                  · simp [hne]
                · simp [h2m]
              · simp [h1m]
            · simp only [Bool.false_eq_true, ↓reduceIte, γ₁, γ₂, w_eff, sgn_r]
              by_cases h1m : flipPt p₁ ∈ C_neg
              · rw [if_pos h1m, hsum_pos]
                refine Finset.sum_congr rfl (fun p₂ hp₂ => ?_)
                by_cases h2m : p₂ ∈ C_pos
                · rw [if_pos h2m, if_pos h1m, if_pos h2m]
                  have hd_eq : z2Det (flipPt p₁) p₂ = -z2Det p₁ p₂ := (hflip_det p₁ p₂).1
                  have hna1 : (flipPt p₁).1.natAbs = p₁.1.natAbs := Int.natAbs_neg _
                  have ha1 := hflip_a' p₁ (hS_abs_ok p₁ hp₁).2.2.2.2
                  have hne_iff : z2Det (flipPt p₁) p₂ ≠ 0 ↔ z2Det p₁ p₂ ≠ 0 := by rw [hd_eq, neg_ne_zero]
                  have hdvd_iff : ∀ r : ℕ, (r : ℤ) ∣ z2Det (flipPt p₁) p₂ ↔ (r : ℤ) ∣ z2Det p₁ p₂ := fun r => by
                    rw [hd_eq, dvd_neg]
                  have habs_eq : (z2Det (flipPt p₁) p₂).natAbs = (z2Det p₁ p₂).natAbs := by rw [hd_eq, Int.natAbs_neg]
                  by_cases hne : z2Det p₁ p₂ ≠ 0
                  · rw [if_pos (hne_iff.mpr hne), if_pos hne]
                    apply congrArg (fun x => β₁ (flipPt p₁) * β₂ p₂ * x)
                    have hfilt : (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det (flipPt p₁) p₂ ∧
                        Nat.Coprime r (flipPt p₁).1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) =
                        (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧
                        Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) := by
                      ext r; simp only [Finset.mem_filter, hdvd_iff, hna1]
                    rw [hfilt, ← Finset.sum_subset (Finset.filter_subset_filter _ hRblk_sub)]
                    · refine Finset.sum_congr rfl (fun r hr => ?_)
                      have hrD := (Finset.mem_filter.mp hr).1
                      rw [hRblk_eq r (hRblk_sub hrD), if_pos hrD, habs_eq, ha1, neg_mul,
                        show -(a' p₁ * a' p₂) = (-1 : ℤ) * (a' p₁ * a' p₂) by ring, jacobiSym.mul_left]
                      push_cast; ring
                    · intro r hr hnot
                      have hrD := (Finset.mem_filter.mp hr).1
                      have hnr : r ∉ R_blk j := fun hm => hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hr).2⟩)
                      rw [hRblk_eq r hrD, if_neg hnr]; simp
                  · rw [if_neg (mt hne_iff.mp hne), if_neg hne]
                · simp [h2m]
              · simp [h1m]
            · simp only [Bool.false_eq_true, ↓reduceIte, γ₁, γ₂, w_eff, sgn_r]
              by_cases h1m : p₁ ∈ C_pos
              · rw [if_pos h1m, hsum_neg]
                refine Finset.sum_congr rfl (fun p₂ hp₂ => ?_)
                by_cases h2m : flipPt p₂ ∈ C_neg
                · rw [if_pos h2m, if_pos h1m, if_pos h2m]
                  have hd_eq : z2Det p₁ (flipPt p₂) = -z2Det p₁ p₂ := (hflip_det p₁ p₂).2.1
                  have hna2 : (flipPt p₂).1.natAbs = p₂.1.natAbs := Int.natAbs_neg _
                  have ha2 := hflip_a' p₂ (hS_abs_ok p₂ hp₂).2.2.2.2
                  have hne_iff : z2Det p₁ (flipPt p₂) ≠ 0 ↔ z2Det p₁ p₂ ≠ 0 := by rw [hd_eq, neg_ne_zero]
                  have hdvd_iff : ∀ r : ℕ, (r : ℤ) ∣ z2Det p₁ (flipPt p₂) ↔ (r : ℤ) ∣ z2Det p₁ p₂ := fun r => by
                    rw [hd_eq, dvd_neg]
                  have habs_eq : (z2Det p₁ (flipPt p₂)).natAbs = (z2Det p₁ p₂).natAbs := by rw [hd_eq, Int.natAbs_neg]
                  by_cases hne : z2Det p₁ p₂ ≠ 0
                  · rw [if_pos (hne_iff.mpr hne), if_pos hne]
                    apply congrArg (fun x => β₁ p₁ * β₂ (flipPt p₂) * x)
                    have hfilt : (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ (flipPt p₂) ∧
                        Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r (flipPt p₂).1.natAbs) =
                        (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧
                        Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) := by
                      ext r; simp only [Finset.mem_filter, hdvd_iff, hna2]
                    rw [hfilt, ← Finset.sum_subset (Finset.filter_subset_filter _ hRblk_sub)]
                    · refine Finset.sum_congr rfl (fun r hr => ?_)
                      have hrD := (Finset.mem_filter.mp hr).1
                      rw [hRblk_eq r (hRblk_sub hrD), if_pos hrD, habs_eq, ha2, mul_neg,
                        show -(a' p₁ * a' p₂) = (-1 : ℤ) * (a' p₁ * a' p₂) by ring, jacobiSym.mul_left]
                      push_cast; ring
                    · intro r hr hnot
                      have hrD := (Finset.mem_filter.mp hr).1
                      have hnr : r ∉ R_blk j := fun hm => hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hr).2⟩)
                      rw [hRblk_eq r hrD, if_neg hnr]; simp
                  · rw [if_neg (mt hne_iff.mp hne), if_neg hne]
                · simp [h2m]
              · simp [h1m]
            · simp only [↓reduceIte, γ₁, γ₂, w_eff, sgn_r]
              by_cases h1m : p₁ ∈ C_pos
              · rw [if_pos h1m, hsum_pos]
                refine Finset.sum_congr rfl (fun p₂ _ => ?_)
                by_cases h2m : p₂ ∈ C_pos
                · rw [if_pos h2m, if_pos h1m, if_pos h2m]
                  by_cases hne : z2Det p₁ p₂ ≠ 0
                  · rw [if_pos hne, if_pos hne]
                    apply congrArg (fun x => β₁ p₁ * β₂ p₂ * x)
                    rw [← Finset.sum_subset (Finset.filter_subset_filter _ hRblk_sub)]
                    · refine Finset.sum_congr rfl (fun r hr => ?_)
                      have hrD := (Finset.mem_filter.mp hr).1
                      rw [hRblk_eq r (hRblk_sub hrD), if_pos hrD]; simp
                    · intro r hr hnot
                      have hrD := (Finset.mem_filter.mp hr).1
                      have hnr : r ∉ R_blk j := fun hm => hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hr).2⟩)
                      rw [hRblk_eq r hrD, if_neg hnr]; simp
                  · simp [hne]
                · simp [h2m]
              · simp [h1m]
          rw [hpart_rew]
          have hsp : (∑ p₁ ∈ S_abs, ∑ p₂ ∈ S_abs, if z2Det p₁ p₂ ≠ 0 then
                γ₁ p₁ * γ₂ p₂ *
                  ∑ r ∈ ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_eff r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0) =
              (∑ p₁ ∈ S_abs, ∑ p₂ ∈ S_abs, if 0 < z2Det p₁ p₂ then
                γ₁ p₁ * γ₂ p₂ *
                  ∑ r ∈ ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_eff r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0) +
              (∑ p₁ ∈ S_abs, ∑ p₂ ∈ S_abs, if 0 < z2Det p₁ p₂ then
                γ₂ p₁ * γ₁ p₂ *
                  ∑ r ∈ ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_eff r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0) := by
            have hsw_neg : (∑ p₁ ∈ S_abs, ∑ p₂ ∈ S_abs, if z2Det p₁ p₂ < 0 then
                γ₁ p₁ * γ₂ p₂ *
                  ∑ r ∈ ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_eff r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0) =
              ∑ p₁ ∈ S_abs, ∑ p₂ ∈ S_abs, if 0 < z2Det p₁ p₂ then
                γ₂ p₁ * γ₁ p₂ *
                  ∑ r ∈ ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                      (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_eff r *
                    ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ => ?_))
              have hanti : z2Det p₂ p₁ = -z2Det p₁ p₂ := by unfold z2Det; ring
              have hlt_iff : z2Det p₂ p₁ < 0 ↔ 0 < z2Det p₁ p₂ := by omega
              by_cases hpos : 0 < z2Det p₁ p₂
              · rw [if_pos (hlt_iff.mpr hpos), if_pos hpos, mul_comm (γ₁ p₂)]
                apply congrArg (fun x => γ₂ p₁ * γ₁ p₂ * x)
                have hfilt : ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                    (fun r : ℕ => (r : ℤ) ∣ z2Det p₂ p₁ ∧ Nat.Coprime r p₂.1.natAbs ∧ Nat.Coprime r p₁.1.natAbs) =
                    ((oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)).filter
                    (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) := by
                  ext r; simp only [Finset.mem_filter, hanti, dvd_neg]; tauto
                rw [hfilt]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                have habs : ((z2Det p₂ p₁).natAbs : ℝ) = (z2Det p₁ p₂ : ℝ) := by
                  rw [hanti, Int.natAbs_neg, ← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
                rw [habs, mul_comm (a' p₂)]
              · rw [if_neg (mt hlt_iff.mp hpos), if_neg hpos]
            rw [← hsw_neg, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun p₁ _ => ?_)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun p₂ _ => ?_)
            rcases lt_trichotomy (z2Det p₁ p₂) 0 with hlt | heq0 | hgt
            · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
            · simp [heq0]
            · have habs : ((z2Det p₁ p₂).natAbs : ℝ) = (z2Det p₁ p₂ : ℝ) := by
                rw [← Int.cast_natCast, Int.natAbs_of_nonneg hgt.le]
              simp [hgt, hgt.ne', not_lt.mpr hgt.le, habs]
          rw [hsp]
          have hb1 := seam_whitney_gaussian_bilinear_le (T_τ := T_τ) (N := N) hC_hb hε hPrimal hM hR_pos hD₀ hD₀_le_2R hg hJ hTξ hKscale
            v₁ v₂ hS_abs_ok hγ₁ hγ₂ hw_eff
          have hb2 := seam_whitney_gaussian_bilinear_le (T_τ := T_τ) (N := N) hC_hb hε hPrimal hM hR_pos hD₀ hD₀_le_2R hg hJ hTξ hKscale
            v₁ v₂ hS_abs_ok hγ₂ hγ₁ hw_eff
          have hB_le := hBmax R hR_ge_lo hR_le_hi hR_pos
          have hSc : (S_abs.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hS_abs_card
          have hR_leR : (R : ℝ) ≤ (R_hi : ℝ) := by exact_mod_cast hR_le_hi
          have h1_le : ∀ {B_val : ℝ}, B_val ≤ B_max →
              216 * (J : ℝ) * B_val * (S_abs.card : ℝ) +
                (S_abs.card : ℝ) ^ 2 * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) ≤
              216 * (J : ℝ) * B_max * (C.card : ℝ) +
                (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
            intro B_val hBle
            have h216J : 0 ≤ 216 * (J : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
            have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N := by
              exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
                (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
            refine add_le_add ?_ ?_
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hBle h216J) hSc (Nat.cast_nonneg _) (mul_nonneg h216J hBmax_nn)
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hSc 2) hR_leR (Nat.cast_nonneg _) (sq_nonneg _))
                herr_nn
          have hb1' := hb1.trans (h1_le hB_le)
          have hb2' := hb2.trans (h1_le hB_le)
          calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
            _ ≤ (216 * (J : ℝ) * B_max * (C.card : ℝ) +
                  (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) +
                (216 * (J : ℝ) * B_max * (C.card : ℝ) +
                  (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
              exact add_le_add hb1' hb2'
            _ = 432 * (J : ℝ) * B_max * (C.card : ℝ) +
                2 * (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by ring
        rw [h4split']
        calc ‖(partSum true true + partSum true false) + (partSum false true + partSum false false)‖
            ≤ (‖partSum true true‖ + ‖partSum true false‖) + (‖partSum false true‖ + ‖partSum false false‖) :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
          _ ≤ _ := by
              have h1 := hpart_bound true true; have h2 := hpart_bound true false
              have h3 := hpart_bound false true; have h4 := hpart_bound false false
              linarith
      · have hempty : R_blk j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_R
        have hz : (∑ p₁ ∈ C, ∑ p₂ ∈ C,
            if z2Det p₁ p₂ ≠ 0 then
              β₁ p₁ * β₂ p₂ *
                ∑ r ∈ (R_blk j).filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  w_r r *
                  ((Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (K_scale * (r : ℝ))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0) = 0 := Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hempty]))
        rw [hz, norm_zero]; positivity
    calc (∑ j ∈ Finset.range K_dyad, ‖_‖)
        ≤ ∑ _j ∈ Finset.range K_dyad,
            (1728 * (J : ℝ) * B_max * (C.card : ℝ) +
             8 * (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) :=
          Finset.sum_le_sum hper_j
      _ = (K_dyad : ℝ) * (1728 * (J : ℝ) * B_max * (C.card : ℝ) +
            8 * (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1728 * (K_dyad : ℝ) * (J : ℝ) * B_max * (C.card : ℝ) +
          8 * (K_dyad : ℝ) * (C.card : ℝ) ^ 2 * (R_hi : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by ring
  -- Step 3: Sum `hper_class` over `C ∈ classes` using `∑ C.card = S.card` and `∑ C.card^2 ≤ (∑ C.card)^2 = S.card^2`!
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_class).trans ?_)
  rw [Finset.sum_add_distrib]
  have hsum_c : (∑ C ∈ classes, (C.card : ℝ)) = (S.card : ℝ) := by exact_mod_cast hcls_card
  have hsum_c2 : (∑ C ∈ classes, (C.card : ℝ) ^ 2) ≤ (S.card : ℝ) ^ 2 := by
    rw [← hsum_c]
    have hnn : ∀ C ∈ classes, (0 : ℝ) ≤ (C.card : ℝ) := fun _ _ => Nat.cast_nonneg _
    have hle : ∀ C ∈ classes, (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * ∑ C' ∈ classes, (C'.card : ℝ) := fun C hC => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hC) (Nat.cast_nonneg _)
    calc (∑ C ∈ classes, (C.card : ℝ) ^ 2)
        ≤ ∑ C ∈ classes, (C.card : ℝ) * ∑ C' ∈ classes, (C'.card : ℝ) := Finset.sum_le_sum hle
      _ = (∑ C ∈ classes, (C.card : ℝ)) * (∑ C' ∈ classes, (C'.card : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = (∑ C ∈ classes, (C.card : ℝ)) ^ 2 := (sq _).symm
  have h1 : (∑ C ∈ classes, 1728 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (C.card : ℝ)) =
      1728 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * (S.card : ℝ) := by
    rw [← Finset.mul_sum, hsum_c]
  have h2 : (∑ C ∈ classes, 8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (C.card : ℝ) ^ 2 * (R_hi : ℝ) *
        (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) ≤
      8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2 * (R_hi : ℝ) *
        (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
    calc _ = (8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (R_hi : ℝ) *
              (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) * ∑ C ∈ classes, (C.card : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (8 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (R_hi : ℝ) *
              (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_c2 (by positivity)
      _ = _ := by ring
  rw [h1]; exact add_le_add le_rfl h2

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
