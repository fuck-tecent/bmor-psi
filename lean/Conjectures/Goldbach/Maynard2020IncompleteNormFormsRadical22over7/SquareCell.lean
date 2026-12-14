import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SquareWindow

/-! The level estimate and the translated box comparison follow the
argument of TypeIIReduction in Maynard2020IncompleteNormFormsAsymptotic4k
(commit 2089407, Apache-2.0), applied to primary square witnesses. -/

namespace RadicalSieve
open NumberField Finset Filter MaynardHighDegree MaynardComparison
open MaynardEdgeDivisibility MaynardTypeILevel MaynardCoefficientMinima MaynardPrimeLattice
open MaynardFullLocalIdeals IncompleteNormTypeI MaynardMaximal MaynardCell MaynardStatement
open MaynardProductLattice MaynardFrozenSeries
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n m k H z θ M : ℕ} {τ σ a c : ℝ}

def smallSquares (K : Type) [Field K] [NumberField K] (m H z : ℕ) (σ : ℝ) :=
  (levelIdeals K m σ H 1).filter (flagged z)

theorem square_coefficient (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθ : 0<θ) (hτ : 0<τ) (σ : ℝ) :
    ∀ᶠ H : ℕ in atTop, MaynardEdgeDivisibility.mass hn hm E
      (smallSquares K m H (cutoff H τ) σ) ≤ (fiberSize K:ℝ)*8 / (H:ℝ)^τ := by
  have ht := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop ((n*θ:ℕ):ℝ),
    eventually_ge_atTop (1:ℕ)] with H h hH
  let S := smallSquares K m H (cutoff H τ) σ
  have hy := Real.one_le_rpow (Nat.one_le_cast (α:=ℝ) |>.mpr hH) hτ.le
  have hs : ∀ D ∈ S, flagged (cutoff H τ) D := fun _ hd => (mem_filter.mp hd).2
  apply square_mass S hy (fun D => 1 / ((coefficientLattice hn hm E D).toAddSubgroup.index:ℝ)) hs
  intro D hd p hp hz hsq
  have hgp : (H:ℝ)^τ < p := (Nat.floor_lt (by positivity)).mp hz
  have hgood : ¬p ∣ n*θ := fun he =>
    (show ((n*θ:ℕ):ℝ) < p from lt_of_le_of_lt h hgp).not_ge
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hn hθ) he))
  let _ : Fact p.Prime := ⟨hp⟩
  have hle := coefficient_index_ge_sq_of_norm hn hm E hm2 hgood D (hs D hd).1 hsq
  have hp' := Nat.cast_pos (α:=ℝ) |>.mpr hp.pos
  have hw := one_div_le_one_div_of_le (by positivity : (0:ℝ) < (p:ℝ)^2)
    (show (p:ℝ)^2 ≤ ((coefficientLattice hn hm E D).toAddSubgroup.index:ℝ) by exact_mod_cast hle)
  exact ⟨hw.trans (one_div_le_one_div_of_le (by have := zero_lt_one.trans_le hy; positivity)
    (pow_le_pow_left₀ (by positivity) hgp.le 2)),hw⟩

def smallCell (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H z : ℕ) (σ : ℝ) :=
  univ.filter fun u : Fin (n-k) → Fin H =>
    ∃ D ∈ smallSquares K (n-k) H z σ, D ∣ cellIdeal hn E b u

theorem smallCell_bound (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H z : ℕ) (σ : ℝ) :
    (smallCell hn E b H z σ).card ≤
      (pairs (rootInteger hn E) (fun i => MaynardMacroPartition.blockOffset H b i+1) H
        (smallSquares K (n-k) H z σ)).card := by
  rw [←card_image_of_injective _ (cellCoordinates_injective b (H:=H))]
  apply le_trans _ (card_image_le (f:=Prod.fst))
  apply card_le_card
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨_,D,hD,hd⟩ := mem_filter.mp hu
  rw [cellIdeal_eq_span] at hd
  exact mem_image.mpr ⟨(_,D),(mem_pairs_dvd ..).mpr ⟨cellCoordinates_mem b u,hD,hd⟩,rfl⟩

theorem smallPairs_bound (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθ : 0<θ) (hτ : 0<τ) (hσ : 0<σ) (hσm : σ < m) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ b : Fin m → ℤ,
      ((pairs (rootInteger hn E) b X (smallSquares K m X (cutoff X τ) σ)).card:ℝ) ≤
      C * (X:ℝ)^((m:ℝ)-δ) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let A := (fiberSize K:ℝ)*8
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr (fiberSize_pos K)) (by norm_num)
  have hM := square_coefficient hn hm E hm2 hθ hτ σ
  obtain ⟨C,hC,hT⟩ := level_error hn hm E hm2 σ hσ hσm
  let δ := min (τ) (σ/(8*m))
  have hδ : 0<δ := lt_min (hτ) (by positivity)
  refine ⟨δ,A+C,hδ,add_pos hA hC,?_⟩
  filter_upwards [hM,eventually_ge_atTop (1:ℕ)] with X hmass hX
  intro b
  let S := smallSquares K m X (cutoff X τ) σ
  let γ := rootInteger hn E
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans_le hx
  have hS : S ⊆ levelIdeals K m σ X 1 := filter_subset ..
  have h := hT X 1 hX one_pos b S hS
  have hρ : MaynardSquarefree.density n m θ 1 = 1 := by
    rw [MaynardSquarefree.density_squarefree n m θ squarefree_one]
    simp
  simp only [one_dvd,filter_true,hρ,Nat.cast_one,one_pow,one_mul] at h
  have hmain : (X:ℝ)^m * MaynardEdgeDivisibility.mass hn hm E S ≤ A * (X:ℝ)^((m:ℝ)-δ) := by
    apply (mul_le_mul_of_nonneg_left hmass (pow_nonneg hx₀.le m)).trans
    calc
      _ = A * (X:ℝ)^((m:ℝ)-τ) := by rw [Real.rpow_sub hx₀,Real.rpow_natCast]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left ..) _)) hA.le
  have herr : C*(X:ℝ)^((m:ℝ)-σ/(8*m)) ≤ C*(X:ℝ)^((m:ℝ)-δ) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right ..) _)) hC.le
  calc
    _ ≤ (X:ℝ)^m * MaynardEdgeDivisibility.mass hn hm E S + C*(X:ℝ)^((m:ℝ)-σ/(8*m)) :=
      by exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h))
    _ ≤ _ := by rw [add_mul]; exact add_le_add hmain herr

theorem smallCell_limit (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (hm2 : 2 ≤ n-k)
    (hθ : 0<θ) (hτ : 0<τ) (hσ : 0<σ) (hσm : σ < ((n-k:ℕ):ℝ)) :
    negligible (n-k) (fun H => ((smallCell hn E b H (cutoff H τ) σ).card:ℝ)) := by
  obtain ⟨δ,C,hδ,_,hh⟩ := smallPairs_bound hn (Nat.sub_le n k) E hm2 hθ hτ hσ hσm
  apply saving_limit (n-k) (fun H => (smallCell hn E b H (cutoff H τ) σ).card) hδ (C:=C)
  filter_upwards [hh] with H h
  exact (Nat.cast_le.mpr (smallCell_bound hn E b H _ _)).trans (h _)


end
end RadicalSieve
