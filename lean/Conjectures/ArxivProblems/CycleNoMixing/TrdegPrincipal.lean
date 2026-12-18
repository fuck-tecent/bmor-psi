import Mathlib
import Conjectures.Goldbach.OaiDec12B19Schanuel

/-!
# Schanuel Lower Bound & Height-1 Principal Ideal Lemma

Uses `Conjectures.Goldbach.OaiDec12B19Schanuel` to prove:
1. `schanuel_trdeg_ge_sub_one`: Given `t ≠ 0` and `ℚ`-linearly independent real algebraic numbers
   `β : Fin d → ℝ`, the exponentials `w a = exp (-I * t * β a)` generate a field over `ℚ` of
   transcendence degree at least `d - 1`.
2. `schanuel_not_both_alg`: For `d = 2`, `w 0` and `w 1` cannot both be algebraic over `ℚ`.
3. `exists_irred_nonmonomial_dvd_all`: If `w : Fin d → ℂ` has all entries nonzero, generates a
   field of transcendence degree `≥ d - 1`, and vanishes on a nonzero polynomial `F0` as well as a
   family `F`, then some single polynomial `Q` with `2 ≤ Q.support.card` divides every `F i`.
-/

noncomputable section

namespace CycleNoMixing

open scoped BigOperators

/-- Every intermediate field `K(s)` inside `ℂ` is algebraic over the subalgebra `K[s]`. -/
private lemma isAlgebraic_adjoin_intermediateField (K : Type*) [Field K] [Algebra K ℂ] (s : Set ℂ) :
    let L := IntermediateField.adjoin K s
    let sL : Set L := {y : L | y.1 ∈ s}
    Algebra.IsAlgebraic (Algebra.adjoin K sL) L := by
  intro L sL
  let A : Subalgebra K ℂ := Algebra.adjoin K s
  have hAL : ∀ c : ℂ, c ∈ A → c ∈ L := fun c hc => by
    have hle : A ≤ L.toSubalgebra :=
      Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin K s hy)
    exact hle hc
  have hA_lift : ∀ c : ℂ, (hc : c ∈ A) → (⟨c, hAL c hc⟩ : L) ∈ Algebra.adjoin K sL := by
    intro c hc
    refine Algebra.adjoin_induction
      (p := fun x hx => (⟨x, hAL x hx⟩ : L) ∈ Algebra.adjoin K sL)
      ?_ ?_ ?_ ?_ hc
    · intro x hx
      exact Algebra.subset_adjoin hx
    · intro k
      exact Subalgebra.algebraMap_mem _ k
    · intro x y hx hy ihx ihy
      exact add_mem ihx ihy
    · intro x y hx hy ihx ihy
      exact mul_mem ihx ihy
  let F : IntermediateField K ℂ :=
    { carrier := {x : ℂ | ∃ a b : ℂ, a ∈ A ∧ b ∈ A ∧ b ≠ 0 ∧ b * x = a}
      zero_mem' := ⟨0, 1, zero_mem A, one_mem A, one_ne_zero, mul_zero 1⟩, add_mem' := by
        rintro x y ⟨a1, b1, ha1, hb1, hb10, h1⟩ ⟨a2, b2, ha2, hb2, hb20, h2⟩
        exact ⟨a1 * b2 + a2 * b1, b1 * b2, add_mem (mul_mem ha1 hb2) (mul_mem ha2 hb1),
          mul_mem hb1 hb2, mul_ne_zero hb10 hb20, by linear_combination b2 * h1 + b1 * h2⟩
      mul_mem' := by
        rintro x y ⟨a1, b1, ha1, hb1, hb10, h1⟩ ⟨a2, b2, ha2, hb2, hb20, h2⟩
        exact ⟨a1 * a2, b1 * b2, mul_mem ha1 ha2, mul_mem hb1 hb2, mul_ne_zero hb10 hb20,
          by linear_combination b2 * y * h1 + a1 * h2⟩
      one_mem' := ⟨1, 1, one_mem A, one_mem A, one_ne_zero, one_mul 1⟩
      inv_mem' := by
        rintro x ⟨a, b, ha, hb, hb0, h⟩
        by_cases ha0 : a = 0
        · have hx0 : x = 0 := (mul_eq_zero.mp (h.trans ha0)).resolve_left hb0
          exact ⟨0, 1, zero_mem A, one_mem A, one_ne_zero, by simp [hx0]⟩
        · have hx_ne : x ≠ 0 := fun hx0 => ha0 (by rw [hx0, mul_zero] at h; exact h.symm)
          exact ⟨b, a, hb, ha, ha0, by rw [mul_inv_eq_iff_eq_mul₀ hx_ne]; exact h.symm⟩
      algebraMap_mem' := fun k =>
        ⟨algebraMap K ℂ k, 1, Subalgebra.algebraMap_mem A k, one_mem A, one_ne_zero, one_mul _⟩ }
  have hLF : L ≤ F := IntermediateField.adjoin_le_iff.mpr fun y hy =>
    ⟨y, 1, Algebra.subset_adjoin hy, one_mem A, one_ne_zero, one_mul y⟩
  refine ⟨fun y => ?_⟩
  obtain ⟨a, b, ha, hb, hb0, h⟩ := hLF y.2
  let a' : Algebra.adjoin K sL := ⟨⟨a, hAL a ha⟩, hA_lift a ha⟩
  let b' : Algebra.adjoin K sL := ⟨⟨b, hAL b hb⟩, hA_lift b hb⟩
  refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : Polynomial (Algebra.adjoin K sL) => f.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
    exact hb0 (congrArg (fun z : Algebra.adjoin K sL => z.1.1) h1)
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    apply Subtype.ext
    change b * y.1 - a = 0
    exact sub_eq_zero.mpr h

/-- An algebraic extension of fields has transcendence degree `0`. -/
private lemma trdeg_eq_zero_of_isAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L]
    (halg : Algebra.IsAlgebraic K L) : Algebra.trdeg K L = 0 := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  have : IsEmpty t := ht.isEmpty_iff_isAlgebraic.mpr halg
  rw [← ht.cardinalMk_eq_trdeg, Cardinal.mk_eq_zero]

/-- If `E` is an intermediate field and `x : ℂ`, adjoining `x` increases transcendence degree by at most `1`. -/
lemma trdeg_adjoin_singleton_le_one (E : IntermediateField ℚ ℂ) (x : ℂ) :
    Algebra.trdeg E (IntermediateField.adjoin E ({x} : Set ℂ)) ≤ 1 := by
  let L := IntermediateField.adjoin E ({x} : Set ℂ)
  let sL : Set L := {y : L | y.1 ∈ ({x} : Set ℂ)}
  have : Algebra.IsAlgebraic (Algebra.adjoin E sL) L :=
    isAlgebraic_adjoin_intermediateField E ({x} : Set ℂ)
  have hle : Algebra.trdeg E L ≤ Cardinal.mk sL := Algebra.IsAlgebraic.trdeg_le_cardinalMk E sL
  have hxL : x ∈ L := IntermediateField.subset_adjoin E _ (Set.mem_singleton x)
  have hsL : sL = {(⟨x, hxL⟩ : L)} := by
    ext ⟨y, hy⟩
    simp [sL]
  rw [hsL, Cardinal.mk_singleton] at hle
  exact hle

/-- If `K1 ≤ K2` as intermediate fields of `ℂ / ℚ`, then `trdeg ℚ K1 ≤ trdeg ℚ K2`. -/
lemma trdeg_mono {K1 K2 : IntermediateField ℚ ℂ} (hle : K1 ≤ K2) :
    Algebra.trdeg ℚ K1 ≤ Algebra.trdeg ℚ K2 := by
  have : FaithfulSMul K1 (IntermediateField.extendScalars hle) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K1 (IntermediateField.extendScalars hle)).injective
  have hadd := trdeg_add_eq ℚ K1 (A := IntermediateField.extendScalars hle)
  let e : IntermediateField.extendScalars hle ≃ₐ[ℚ] K2 := AlgEquiv.refl
  rw [e.trdeg_eq] at hadd
  rw [← hadd]
  exact le_self_add

/-- **Schanuel Lower Bound:**
Given `t ≠ 0` and `ℚ`-linearly independent algebraic real numbers `β : Fin d → ℝ`,
the exponentials `w a = exp (-I * t * β a)` generate a field over `ℚ` of transcendence degree `≥ d - 1`. -/
theorem schanuel_trdeg_ge_sub_one {d : ℕ} {t : ℝ} (ht : t ≠ 0)
    (β : Fin d → ℝ) (hβ_li : LinearIndependent ℚ β)
    (hβ_alg : ∀ a : Fin d, IsAlgebraic ℚ (β a : ℂ)) :
    ((d - 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range fun a : Fin d =>
        Complex.exp ((-Complex.I * (t : ℂ)) * (β a : ℂ)))) := by
  let z : Fin d → ℂ := fun a => (-Complex.I * (t : ℂ)) * (β a : ℂ)
  let w : Fin d → ℂ := fun a => Complex.exp (z a)
  have hIt_ne : (-Complex.I * (t : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
  have hz_li : LinearIndependent ℚ z := by
    rw [Fintype.linearIndependent_iff] at hβ_li ⊢
    intro g hg
    have hg' : (-Complex.I * (t : ℂ)) * (((∑ i : Fin d, g i • β i : ℝ) : ℂ)) = 0 := by
      have hcast : (((∑ i : Fin d, g i • β i : ℝ) : ℂ)) = ∑ i : Fin d, (g i : ℂ) * (β i : ℂ) := by
        simp [Rat.smul_def, Complex.ofReal_sum]
      rw [hcast, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hg
      simp only [z, Rat.smul_def]; ring
    have hsum0 : ∑ i : Fin d, g i • β i = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hg').resolve_left hIt_ne)
    exact hβ_li g hsum0
  have hsch := Conjectures.Goldbach.OaiDec12B19Schanuel d z hz_li
  let L := IntermediateField.adjoin ℚ (Set.range z ∪ Set.range w)
  let E := IntermediateField.adjoin ℚ (Set.range w)
  let E1 := IntermediateField.adjoin ℚ (insert (-Complex.I * (t : ℂ)) (Set.range w))
  let E2 := IntermediateField.adjoin ℚ
    (Set.range (fun a : Fin d => (β a : ℂ)) ∪ insert (-Complex.I * (t : ℂ)) (Set.range w))
  have hLE2 : L ≤ E2 := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact mul_mem
        (IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_insert _ _)))
        (IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨a, rfl⟩))
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_insert_of_mem _ ⟨a, rfl⟩))
  have hEE1 : E ≤ E1 := IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hE1E2 : E1 ≤ E2 := IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  have halg_E1E2 : Algebra.IsAlgebraic E1 (IntermediateField.extendScalars hE1E2) := by
    have hgen : IntermediateField.extendScalars hE1E2 =
        IntermediateField.adjoin E1 (Set.range fun a : Fin d => (β a : ℂ)) := by
      apply le_antisymm
      · intro x hx
        have hsub : E2 ≤ (IntermediateField.adjoin E1 (Set.range fun a : Fin d => (β a : ℂ))).restrictScalars ℚ := by
          rw [IntermediateField.adjoin_le_iff]
          rintro y (⟨a, rfl⟩ | hy)
          · exact IntermediateField.subset_adjoin E1 _ ⟨a, rfl⟩
          · exact IntermediateField.algebraMap_mem _
              (⟨y, IntermediateField.subset_adjoin ℚ _ hy⟩ : E1)
        exact hsub hx
      · rw [IntermediateField.adjoin_le_iff]
        rintro y ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨a, rfl⟩)
    rw [hgen]
    exact IntermediateField.isAlgebraic_adjoin (fun y hy => by
      rcases hy with ⟨a, rfl⟩
      exact isAlgebraic_iff_isIntegral.mp ((hβ_alg a).tower_top E1))
  have htrdeg_E1E2 : Algebra.trdeg E1 (IntermediateField.extendScalars hE1E2) = 0 :=
    trdeg_eq_zero_of_isAlgebraic halg_E1E2
  have hgen1 : IntermediateField.extendScalars hEE1 =
      IntermediateField.adjoin E ({(-Complex.I * (t : ℂ))} : Set ℂ) := by
    apply le_antisymm
    · intro x hx
      have hsub : E1 ≤ (IntermediateField.adjoin E ({(-Complex.I * (t : ℂ))} : Set ℂ)).restrictScalars ℚ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (rfl | hy)
        · exact IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
        · exact IntermediateField.algebraMap_mem _ (⟨y, IntermediateField.subset_adjoin ℚ _ hy⟩ : E)
      exact hsub hx
    · rw [IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
  have htrdeg_EE1 : Algebra.trdeg E (IntermediateField.extendScalars hEE1) ≤ 1 := by
    rw [hgen1]; exact trdeg_adjoin_singleton_le_one E (-Complex.I * (t : ℂ))
  have hadd2 : Algebra.trdeg ℚ E1 + Algebra.trdeg E1 (IntermediateField.extendScalars hE1E2) =
      Algebra.trdeg ℚ E2 := by
    have : FaithfulSMul E1 (IntermediateField.extendScalars hE1E2) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (algebraMap E1 (IntermediateField.extendScalars hE1E2)).injective
    have h := trdeg_add_eq ℚ E1 (A := IntermediateField.extendScalars hE1E2)
    let e : IntermediateField.extendScalars hE1E2 ≃ₐ[ℚ] E2 := AlgEquiv.refl
    rwa [e.trdeg_eq] at h
  have hadd1 : Algebra.trdeg ℚ E + Algebra.trdeg E (IntermediateField.extendScalars hEE1) =
      Algebra.trdeg ℚ E1 := by
    have : FaithfulSMul E (IntermediateField.extendScalars hEE1) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (algebraMap E (IntermediateField.extendScalars hEE1)).injective
    have h := trdeg_add_eq ℚ E (A := IntermediateField.extendScalars hEE1)
    let e : IntermediateField.extendScalars hEE1 ≃ₐ[ℚ] E1 := AlgEquiv.refl
    rwa [e.trdeg_eq] at h
  have hd_le : (d : Cardinal) ≤ Algebra.trdeg ℚ E + 1 := by
    calc (d : Cardinal) ≤ Algebra.trdeg ℚ L := hsch
      _ ≤ Algebra.trdeg ℚ E2 := trdeg_mono hLE2
      _ = Algebra.trdeg ℚ E1 := by rw [← hadd2, htrdeg_E1E2, add_zero]
      _ = Algebra.trdeg ℚ E + Algebra.trdeg E (IntermediateField.extendScalars hEE1) := hadd1.symm
      _ ≤ Algebra.trdeg ℚ E + 1 := add_le_add le_rfl htrdeg_EE1
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_eq : (d : Cardinal) = ((d - 1 : ℕ) : Cardinal) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)).symm
    rw [hd_eq] at hd_le
    by_cases hfin : Algebra.trdeg ℚ E < Cardinal.aleph0
    · obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hk] at hd_le ⊢
      have : d - 1 + 1 ≤ k + 1 := by exact_mod_cast hd_le
      exact_mod_cast (by omega : d - 1 ≤ k)
    · push Not at hfin
      exact le_trans (Cardinal.lt_aleph0.mpr ⟨d - 1, rfl⟩).le hfin

/-- For `t ≠ 0` and two `ℚ`-linearly independent algebraic reals `β0, β1`, the exponentials
`exp (-I * t * β0)` and `exp (-I * t * β1)` cannot both be algebraic over `ℚ`. -/
theorem schanuel_not_both_alg {t : ℝ} (ht : t ≠ 0) {β0 β1 : ℝ}
    (hli : ∀ q0 q1 : ℚ, (q0 : ℝ) * β0 + (q1 : ℝ) * β1 = 0 → q0 = 0 ∧ q1 = 0)
    (halg0 : IsAlgebraic ℚ (β0 : ℂ)) (halg1 : IsAlgebraic ℚ (β1 : ℂ))
    (hw0 : IsAlgebraic ℚ (Complex.exp ((-Complex.I * (t : ℂ)) * (β0 : ℂ))))
    (hw1 : IsAlgebraic ℚ (Complex.exp ((-Complex.I * (t : ℂ)) * (β1 : ℂ)))) : False := by
  let β : Fin 2 → ℝ := ![β0, β1]
  have hβ_li : LinearIndependent ℚ β := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, β, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] at hg
    have ⟨h0, h1⟩ := hli (g 0) (g 1) hg
    intro i; fin_cases i <;> assumption
  have hβ_alg : ∀ a : Fin 2, IsAlgebraic ℚ (β a : ℂ) := fun a => by
    fin_cases a <;> simpa [β]
  have h1 := schanuel_trdeg_ge_sub_one ht β hβ_li hβ_alg
  let E := IntermediateField.adjoin ℚ (Set.range fun a : Fin 2 =>
    Complex.exp ((-Complex.I * (t : ℂ)) * (β a : ℂ)))
  have halgE : Algebra.IsAlgebraic ℚ E := by
    refine IntermediateField.isAlgebraic_adjoin ?_
    rintro y ⟨a, rfl⟩
    apply isAlgebraic_iff_isIntegral.mp
    fin_cases a
    · simpa [β] using hw0
    · simpa [β] using hw1
  have h0 : Algebra.trdeg ℚ E = 0 := trdeg_eq_zero_of_isAlgebraic halgE
  change ((2 - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ E at h1
  rw [h0] at h1
  norm_num at h1

/-! ### Height-1 Principal Ideal Lemma from `trdeg ≥ d - 1` -/

/-- Extract a coordinate `k : Fin d` such that the remaining `d - 1` entries of `w` are
algebraically independent over `ℚ`, assuming `trdeg ℚ ℚ(w) ≥ d - 1` and `w` satisfies a nonzero `F0`. -/
private lemma exists_algIndep_compl_coord {d : ℕ} (hd : 2 ≤ d)
    (w : Fin d → ℂ)
    (htrdeg : ((d - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range w)))
    (F0 : MvPolynomial (Fin d) ℚ) (hF0_ne : F0 ≠ 0) (hF0_zero : MvPolynomial.aeval w F0 = 0) :
    ∃ k : Fin d, AlgebraicIndependent ℚ (fun j : {j : Fin d // j ≠ k} => w j.1) := by
  classical
  let E := IntermediateField.adjoin ℚ (Set.range w)
  let sE : Set E := {y : E | y.1 ∈ Set.range w}
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ sE) E :=
    isAlgebraic_adjoin_intermediateField ℚ (Set.range w)
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := E) sE
  have hidx : ∀ x : t, ∃ a : Fin d, w a = x.1.1 := fun x => hts x.2
  let f : t → Fin d := fun x => (hidx x).choose
  have hf_spec : ∀ x : t, w (f x) = x.1.1 := fun x => (hidx x).choose_spec
  have hf_inj : Function.Injective f := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    rw [← hf_spec x, ← hf_spec y, h]
  have hfin_t : Finite t := Finite.of_injective f hf_inj
  let _ : Fintype t := Fintype.ofFinite t
  have hcard_ge : d - 1 ≤ Fintype.card t := by
    have h1 : ((d - 1 : ℕ) : Cardinal) ≤ Cardinal.mk t := by
      rw [htb.cardinalMk_eq_trdeg]; exact htrdeg
    rw [Cardinal.mk_fintype] at h1
    exact_mod_cast h1
  have hcard_lt : Fintype.card t < d := by
    by_contra hge
    push Not at hge
    have hcard_eq : Fintype.card t = Fintype.card (Fin d) := by
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_fin] at hle ⊢; omega
    let eqv : t ≃ Fin d := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
    have hw_indep : AlgebraicIndependent ℚ w := by
      have h1 : AlgebraicIndependent ℚ (fun x : t => (x.1 : E).1) :=
        htb.1.map' (f := E.val) Subtype.val_injective
      have h2 := h1.comp eqv.symm eqv.symm.injective
      convert h2 using 1
      ext a
      have := hf_spec (eqv.symm a)
      have hfeq : f (eqv.symm a) = a := eqv.apply_symm_apply a
      simpa [hfeq] using this
    exact hF0_ne (algebraicIndependent_iff_injective_aeval.mp hw_indep (by rw [hF0_zero, map_zero]))
  have hcard_img : (Finset.univ.image f).card = d - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]; omega
  have hlt_univ : (Finset.univ.image f).card < (Finset.univ : Finset (Fin d)).card := by
    rw [hcard_img, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨k, ?_⟩
  have hsub_ne : ∀ x : t, f x ≠ k := fun x hx => hk_not (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  let f' : t → {j : Fin d // j ≠ k} := fun x => ⟨f x, hsub_ne x⟩
  have hf'_inj : Function.Injective f' := fun x y h => hf_inj (congrArg Subtype.val h)
  have hcard_sub : Fintype.card {j : Fin d // j ≠ k} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_t_eq : Fintype.card t = Fintype.card {j : Fin d // j ≠ k} := by omega
  let eqv : t ≃ {j : Fin d // j ≠ k} :=
    Equiv.ofBijective f' ((Fintype.bijective_iff_injective_and_card f').mpr ⟨hf'_inj, hcard_t_eq⟩)
  have h1 : AlgebraicIndependent ℚ (fun x : t => (x.1 : E).1) :=
    htb.1.map' (f := E.val) Subtype.val_injective
  have h2 := h1.comp eqv.symm eqv.symm.injective
  convert h2 using 1
  ext ⟨j, hj⟩
  have := hf_spec (eqv.symm ⟨j, hj⟩)
  have hfeq : f (eqv.symm ⟨j, hj⟩) = j := congrArg Subtype.val (eqv.apply_symm_apply ⟨j, hj⟩)
  simpa [hfeq] using this

/-- If `w : Fin d → ℂ` has all entries nonzero, generates a field of transcendence degree `≥ d - 1`
over `ℚ`, and vanishes on a nonzero polynomial `F0` as well as a family `F`, then some single
polynomial `Q` with `2 ≤ Q.support.card` divides every `F i`. -/
theorem exists_irred_nonmonomial_dvd_all {d : ℕ} (hd : 2 ≤ d)
    (w : Fin d → ℂ) (hw_ne : ∀ a : Fin d, w a ≠ 0)
    (htrdeg : ((d - 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range w)))
    (F0 : MvPolynomial (Fin d) ℚ) (hF0_ne : F0 ≠ 0) (hF0_zero : MvPolynomial.aeval w F0 = 0)
    {ι : Type*} (F : ι → MvPolynomial (Fin d) ℚ) (hF_zero : ∀ i, MvPolynomial.aeval w (F i) = 0) :
    ∃ Q : MvPolynomial (Fin d) ℚ, 2 ≤ Q.support.card ∧ ∀ i, Q ∣ F i := by
  classical
  have hex_irred : ∃ Q : MvPolynomial (Fin d) ℚ, Irreducible Q ∧ MvPolynomial.aeval w Q = 0 := by
    obtain ⟨fs, hfs_irr, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F0 hF0_ne
    have hprod0 : MvPolynomial.aeval w fs.prod = 0 := by
      rcases hfs_assoc with ⟨u, hu⟩
      have hu0 : MvPolynomial.aeval w (fs.prod * (u : MvPolynomial (Fin d) ℚ)) = 0 := by
        rw [hu]; exact hF0_zero
      rw [map_mul] at hu0
      have hu_ne : MvPolynomial.aeval w (u : MvPolynomial (Fin d) ℚ) ≠ 0 :=
        (u.isUnit.map (MvPolynomial.aeval w)).ne_zero
      exact (mul_eq_zero.mp hu0).resolve_right hu_ne
    have hex_mem : ∃ Q ∈ fs, MvPolynomial.aeval w Q = 0 := by
      clear hfs_irr hfs_assoc
      induction fs using Multiset.induction_on with
      | empty => simp at hprod0
      | cons a s ih =>
        rw [Multiset.prod_cons, map_mul, mul_eq_zero] at hprod0
        rcases hprod0 with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · obtain ⟨Q, hQ, hQ0⟩ := ih hs
          exact ⟨Q, Multiset.mem_cons_of_mem hQ, hQ0⟩
    obtain ⟨Q, hQmem, hQ0⟩ := hex_mem
    exact ⟨Q, (hfs_irr Q hQmem).irreducible, hQ0⟩
  obtain ⟨Q, hQ_irr, hQ_zero⟩ := hex_irred
  have hQ_card2 : 2 ≤ Q.support.card := by
    by_contra hlt
    push Not at hlt
    have hQne : Q ≠ 0 := hQ_irr.ne_zero
    have hpos : 1 ≤ Q.support.card := Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hQne)
    have h1 : Q.support.card = 1 := by omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hQeq : Q = MvPolynomial.monomial e (Q.coeff e) := by
      ext u
      rw [MvPolynomial.coeff_monomial]
      by_cases hu : u = e
      · subst hu; simp
      · simp only [Ne.symm hu, ↓reduceIte]
        by_contra hne
        have hu_mem : u ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
        rw [he, Finset.mem_singleton] at hu_mem
        exact hu hu_mem
    have hce_ne : Q.coeff e ≠ 0 := by
      have : e ∈ Q.support := by rw [he]; exact Finset.mem_singleton_self e
      exact MvPolynomial.mem_support_iff.mp this
    rw [hQeq, MvPolynomial.aeval_monomial] at hQ_zero
    have hprod_ne : (Finsupp.prod e fun a k => w a ^ k) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hw_ne a)
    have hrc_ne : (algebraMap ℚ ℂ) (Q.coeff e) ≠ 0 := by simpa using hce_ne
    exact mul_ne_zero hrc_ne hprod_ne hQ_zero
  obtain ⟨k, hk_indep⟩ := exists_algIndep_compl_coord hd w htrdeg F0 hF0_ne hF0_zero
  let R' := MvPolynomial {j : Fin d // j ≠ k} ℚ
  let w' : {j : Fin d // j ≠ k} → ℂ := fun j => w j.1
  let ev' : R' →+* ℂ := (MvPolynomial.aeval w' : R' →ₐ[ℚ] ℂ).toRingHom
  have hw'_inj : Function.Injective ev' :=
    algebraicIndependent_iff_injective_aeval.mp hk_indep
  let eqvIdx : Fin d ≃ Option {j : Fin d // j ≠ k} :=
    { toFun := fun i => if h : i = k then none else some ⟨i, h⟩
      invFun := fun o => o.elim k Subtype.val
      left_inv := fun i => by by_cases h : i = k <;> simp [h]
      right_inv := fun o => by cases o with
        | none => simp
        | some j => simp [j.2] }
  let e : MvPolynomial (Fin d) ℚ ≃ₐ[ℚ] Polynomial R' :=
    (MvPolynomial.renameEquiv ℚ eqvIdx).trans (MvPolynomial.optionEquivLeft ℚ {j : Fin d // j ≠ k})
  have he_eval : ∀ P : MvPolynomial (Fin d) ℚ,
      Polynomial.eval₂ ev' (w k) (e P) = MvPolynomial.aeval w P := by
    intro P
    let φ1 : MvPolynomial (Fin d) ℚ →ₐ[ℚ] ℂ :=
      ((Polynomial.aeval (R := ℂ) (w k)).restrictScalars ℚ).comp
        ((Polynomial.mapAlgHom (MvPolynomial.aeval w')).comp e.toAlgHom)
    have hφ1 : ∀ P, φ1 P = Polynomial.eval₂ ev' (w k) (e P) := fun P => by
      change Polynomial.aeval (R := ℂ) (w k) (Polynomial.map ev' (e P)) = Polynomial.eval₂ ev' (w k) (e P)
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    rw [← hφ1]
    have heq_hom : φ1 = MvPolynomial.aeval w := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [hφ1]
      dsimp only [e, AlgEquiv.trans_apply]
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      by_cases hi : i = k
      · subst hi
        simp only [eqvIdx, Equiv.coe_fn_mk, ↓reduceDIte]
        rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X, MvPolynomial.aeval_X]
      · simp only [eqvIdx, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C, MvPolynomial.aeval_X]
        exact MvPolynomial.aeval_X w' ⟨i, hi⟩
    exact AlgHom.congr_fun heq_hom P
  have heQ_irr : Irreducible (e Q) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hQ_irr
  have heQ_deg_pos : 0 < (e Q).natDegree := by
    by_contra h0
    have hdeg0 : (e Q).natDegree = 0 := by omega
    have hC : e Q = Polynomial.C ((e Q).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have h0' : ev' ((e Q).coeff 0) = 0 := by
      have := he_eval Q
      rw [hC, Polynomial.eval₂_C, hQ_zero] at this
      exact this
    have hc0 : (e Q).coeff 0 = 0 := hw'_inj (by rw [h0', map_zero])
    have heQ0 : e Q = 0 := by rw [hC, hc0, map_zero]
    exact heQ_irr.ne_zero heQ0
  have heQ_prim : (e Q).IsPrimitive := heQ_irr.isPrimitive (by omega)
  refine ⟨Q, hQ_card2, fun i => ?_⟩
  let G := F i
  have hG_zero : MvPolynomial.aeval w G = 0 := hF_zero i
  suffices hdvd : e Q ∣ e G by
    rcases hdvd with ⟨H, hH⟩
    refine ⟨e.symm H, ?_⟩
    apply e.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hH
  let K' := FractionRing R'
  let ιK : R' →+* K' := algebraMap R' K'
  rw [heQ_prim.dvd_iff_fraction_map_dvd_fraction_map K']
  have heQ_irr_K : Irreducible ((e Q).map ιK) :=
    (heQ_prim.irreducible_iff_irreducible_map_fraction_map (K := K')).mp heQ_irr
  by_contra hndvd
  have hcop : IsCoprime ((e Q).map ιK) ((e G).map ιK) :=
    heQ_irr_K.coprime_iff_not_dvd.mpr hndvd
  rcases hcop with ⟨A', B', hAB⟩
  have hclear_poly : ∀ P' : Polynomial K', ∃ (H : R') (P : Polynomial R'),
      H ≠ 0 ∧ Polynomial.C (ιK H) * P' = P.map ιK := by
    intro P'
    induction P' using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      obtain ⟨H1, P1, hH1, h1⟩ := ih1
      obtain ⟨H2, P2, hH2, h2⟩ := ih2
      refine ⟨H1 * H2, Polynomial.C H2 * P1 + Polynomial.C H1 * P2, mul_ne_zero hH1 hH2, ?_⟩
      simp only [map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      rw [← h1, ← h2]
      ring
    | monomial k c =>
      obtain ⟨⟨num, den⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors R') c
      have hden_ne : (den : R') ≠ 0 := nonZeroDivisors.ne_zero den.2
      refine ⟨den, Polynomial.monomial k num, hden_ne, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simpa [ιK, mul_comm] using hcd
  obtain ⟨H1, A, hH1, hA⟩ := hclear_poly A'
  obtain ⟨H2, B, hH2, hB⟩ := hclear_poly B'
  let H : R' := H1 * H2
  have hH_ne : H ≠ 0 := mul_ne_zero hH1 hH2
  have hbez_map : ((Polynomial.C H2 * A) * e Q + (Polynomial.C H1 * B) * e G).map ιK =
      (Polynomial.C H).map ιK := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, H, map_mul]
    rw [← hA, ← hB]
    calc Polynomial.C (ιK H2) * (Polynomial.C (ιK H1) * A') * (e Q).map ιK +
          Polynomial.C (ιK H1) * (Polynomial.C (ιK H2) * B') * (e G).map ιK
        = Polynomial.C (ιK H1) * Polynomial.C (ιK H2) * (A' * (e Q).map ιK + B' * (e G).map ιK) := by ring
      _ = Polynomial.C (ιK H1) * Polynomial.C (ιK H2) := by rw [hAB, mul_one]
  have hbez : (Polynomial.C H2 * A) * e Q + (Polynomial.C H1 * B) * e G = Polynomial.C H :=
    Polynomial.map_injective ιK (IsFractionRing.injective R' K') hbez_map
  have hev := congrArg (Polynomial.eval₂ ev' (w k)) hbez
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    he_eval Q, he_eval G, hQ_zero, hG_zero, mul_zero, add_zero] at hev
  exact hH_ne (hw'_inj (by rw [← hev, map_zero]))

end CycleNoMixing
