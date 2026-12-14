import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev009
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev013
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev017
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev019
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev067

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.ReduceField -/
section
open NumberField Height Real

namespace Matveev

theorem matveev_irreducible {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0) (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hn : 2 ≤ Fintype.card ι)
    (hL : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) ≤
        Fintype.card ι * (B * A j₀))
    (hirr : ¬ Reducible b A) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  set E := IntermediateField.adjoin ℚ (Set.range α) with hE
  set α' : ι → E := fun j ↦ ⟨α j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ with hα'
  set f : E →+* K := algebraMap E K with hf
  set σ' : E →+* ℂ := σ.comp f with hσ'
  have hfα : ∀ j, f (α' j) = α j := fun j ↦ rfl
  have hℓ' : ∀ j, Complex.exp (ℓ j) = σ' (α' j) := fun j ↦ by rw [hℓ j]; rfl
  have hK' : IntermediateField.adjoin ℚ (Set.range α') = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    ext y
    simp [hα']
  
  set D := (Module.finrank ℚ K : ℝ) with hD
  set D' := (Module.finrank ℚ E : ℝ) with hD'
  have hD1 : (1 : ℝ) ≤ D' := by rw [hD']; exact_mod_cast Module.finrank_pos
  have hmulD := Module.finrank_mul_finrank ℚ E K
  have hDD : D' ≤ D := by
    rw [hD', hD]
    have h1 : 1 ≤ Module.finrank E K := Module.finrank_pos
    have : Module.finrank ℚ E ≤ Module.finrank ℚ K := by
      calc Module.finrank ℚ E = Module.finrank ℚ E * 1 := (mul_one _).symm
        _ ≤ Module.finrank ℚ E * Module.finrank E K := Nat.mul_le_mul_left _ h1
        _ = Module.finrank ℚ K := hmulD
    exact_mod_cast this
  have hD0 : (0 : ℝ) < D := by linarith
  
  have hbcK : ∀ j, D' * logHeight₁ (α j) = D * logHeight₁ (α' j) := by
    intro j
    have hbc := logHeight₁_ringHom f (α' j)
    rw [hfα] at hbc
    rw [hD', hD]; exact hbc
  have hA' : ∀ j, logHeight₁ (α' j) ≤ A j ∧ ‖ℓ j‖ ≤ A j := by
    intro j
    refine ⟨?_, (hA j).2⟩
    have h0 := zero_le_logHeight₁ (α j)
    have : D * logHeight₁ (α' j) ≤ D * logHeight₁ (α j) := by
      rw [← hbcK j]; exact mul_le_mul_of_nonneg_right hDD h0
    exact (le_of_mul_le_mul_left this hD0).trans (hA j).1
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hΩ : 0 ≤ ∏ j, A j := Finset.prod_nonneg fun j _ ↦ (hA0 j).le
  have hn1 : 1 ≤ Fintype.card ι := by omega
  by_cases hmix : chi σ' = 1 ∧ ¬ ∀ j, (ℓ j).im = 0
  swap
  · 
    have hreal' : chi σ' = 1 → ∀ j, (ℓ j).im = 0 := fun h ↦ by
      by_contra hc; exact hmix ⟨h, hc⟩
    have hT : Cn (Fintype.card ι) (chi σ') * C0 (Fintype.card ι) D' * W0 B D' * D' ^ 2 *
        ∏ j, A j ≤
        Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) D * W0 B D * D ^ 2 * ∏ j, A j := by
      have h1 := Cn_chi_mono hn (chi_eq_one_or_two σ) (chi_eq_one_or_two σ') (chi_comp_le σ f)
      have h2 := C0_mono_D hn1 hD1 hDD
      have h3 := W0_mono_D (B := B) (by linarith) hD1 hDD
      have h4 : D' ^ 2 ≤ D ^ 2 := by gcongr
      have hc0 := C0_pos' hn1 hD1
      have hw0 := (W0_ge_one hB1 hD1)
      have hcn : 0 ≤ Cn (Fintype.card ι) (chi σ') := Cn_nonneg _ _
      have hcK : 0 ≤ Cn (Fintype.card ι) (chi σ) := Cn_nonneg _ _
      have hc0K := C0_pos' hn1 (hD1.trans hDD)
      have hw0K := W0_ge_one hB1 (hD1.trans hDD)
      gcongr
    have hL' : 0.99 * (Cn (Fintype.card ι) (chi σ') * C0 (Fintype.card ι) D' * W0 B D' *
        D' ^ 2 * ∏ j, A j) ≤ Fintype.card ι * (B * A j₀) := by linarith
    have := matveev_irreducible_core σ' α' (discBound_of_adjoin α' hK') ℓ hℓ' hind hreal' b A
      hA' j₀ hbj₀ B hB1 hBw hn hL' hirr
    linarith
  
  obtain ⟨hχ'1, hnr⟩ := hmix
  have hχ2 : chi σ = 2 := by
    rcases chi_eq_one_or_two σ with h | h
    · exact absurd (hreal h) hnr
    · exact h
  have hσ'r : ∀ x, (σ' x).im = 0 := by
    unfold chi at hχ'1
    split_ifs at hχ'1 with h <;> first | exact h | omega
  
  have hKE : 2 ≤ Module.finrank E K := by
    have h1 : 1 ≤ Module.finrank E K := Module.finrank_pos
    have hne : Module.finrank E K ≠ 1 := by
      intro h
      have hEt : E = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp h
      have : chi σ = 1 := chi_eq_one fun x ↦ by
        have hx : x ∈ E := by rw [hEt]; trivial
        exact hσ'r ⟨x, hx⟩
      omega
    omega
  have h2D : 2 * D' ≤ D := by
    rw [hD', hD, ← hmulD]
    push_cast
    have : (2 : ℝ) ≤ Module.finrank E K := by exact_mod_cast hKE
    have : (0 : ℝ) ≤ Module.finrank ℚ E := Nat.cast_nonneg _
    nlinarith
  obtain ⟨F, _, _, g, τ', ii, hcomp, hii, hiih, hdegF, hgen⟩ := exists_imag_ext σ' hσ'r
  set α'' : ι → F := fun j ↦ g (α' j) with hα''
  have hℓ'' : ∀ j, Complex.exp (ℓ j) = τ' (α'' j) := fun j ↦ by
    rw [hℓ' j, ← hcomp]; rfl
  have hdisc'' : DiscBound F α'' :=
    discBound_of_family α'' (fun o : Option ι ↦ o.elim ii (fun j ↦ g (α' j))) (hgen α' hK')
      fun o ↦ by
        cases o with
        | none => exact Or.inl hiih
        | some j => exact Or.inr ⟨j, rfl⟩
  have hχ''2 : chi τ' = 2 := by
    have hnot : ¬ ∀ x, (τ' x).im = 0 := fun h ↦ by
      have := h ii; rw [hii, Complex.I_im] at this; norm_num at this
    unfold chi
    simp [hnot]
  set D'' := (Module.finrank ℚ F : ℝ) with hD''
  have hD''eq : D'' = 2 * D' := by rw [hD'', hD', hdegF]; push_cast; ring
  have hD''1 : (1 : ℝ) ≤ D'' := by rw [hD'']; exact_mod_cast Module.finrank_pos
  have hD''D : D'' ≤ D := by rw [hD''eq]; exact h2D
  
  have hA'' : ∀ j, logHeight₁ (α'' j) ≤ A j ∧ ‖ℓ j‖ ≤ A j := by
    intro j
    refine ⟨?_, (hA j).2⟩
    have hbcF := logHeight₁_ringHom g (α' j)
    rw [← hD', ← hD'', hD''eq] at hbcF
    have hE0 := zero_le_logHeight₁ (α' j)
    have hK0 := hbcK j
    have hD'0 : 0 < D' := by linarith
    have : D' * logHeight₁ (α'' j) ≤ D' * logHeight₁ (α j) := by
      rw [hbcF, hK0]
      have : 2 * D' * logHeight₁ (α' j) ≤ D * logHeight₁ (α' j) :=
        mul_le_mul_of_nonneg_right h2D hE0
      linarith
    exact (le_of_mul_le_mul_left this hD'0).trans (hA j).1
  have hT : Cn (Fintype.card ι) (chi τ') * C0 (Fintype.card ι) D'' * W0 B D'' * D'' ^ 2 *
      ∏ j, A j ≤
      Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) D * W0 B D * D ^ 2 * ∏ j, A j := by
    rw [hχ''2, hχ2]
    have h2 := C0_mono_D hn1 hD''1 hD''D
    have h3 := W0_mono_D (B := B) (by linarith) hD''1 hD''D
    have h4 : D'' ^ 2 ≤ D ^ 2 := by gcongr
    have hc0 := C0_pos' hn1 hD''1
    have hw0 := W0_ge_one hB1 hD''1
    have hcK : 0 ≤ Cn (Fintype.card ι) 2 := Cn_nonneg _ _
    have hc0K := C0_pos' hn1 (hD''1.trans hD''D)
    have hw0K := W0_ge_one hB1 (hD''1.trans hD''D)
    gcongr
  have hL'' : 0.99 * (Cn (Fintype.card ι) (chi τ') * C0 (Fintype.card ι) D'' * W0 B D'' *
      D'' ^ 2 * ∏ j, A j) ≤ Fintype.card ι * (B * A j₀) := by linarith
  have := matveev_irreducible_core τ' α'' hdisc'' ℓ hℓ'' hind
    (fun h ↦ absurd h (by rw [hχ''2]; norm_num)) b A hA'' j₀ hbj₀ B hB1 hBw hn hL'' hirr
  linarith

end Matveev
end
