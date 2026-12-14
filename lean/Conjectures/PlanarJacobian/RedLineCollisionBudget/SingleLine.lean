import Mathlib
import Conjectures.PlanarJacobian.LineBezout
import Conjectures.PlanarJacobian.RedLineCollisionBudget.AxisRigidity
import Conjectures.PlanarJacobian.RedLineCollisionBudget.LineAlgebra
import Conjectures.PlanarJacobian.RedLineCollisionBudget.ApproxRoot

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

open MvPolynomial

private lemma evalY0_bind₁ {k : Type*} [CommRing k] (F : Fin 2 → A k) (P : A k) :
    evalY0 (bind₁ F P) = eval₂ Polynomial.C ![evalY0 (F 0), evalY0 (F 1)] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalY0_C]
  | add p q hp hq => simp [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, bind₁_X_right, eval₂_mul, hp, eval₂_X]
    congr 1
    fin_cases i <;> simp

private lemma inv_compose {k : Type*} [CommRing k] {Φ Ψ : Fin 2 → A k}
    (hΦ : Inv Φ) (hΨ : Inv Ψ) : Inv (fun i => bind₁ Φ (Ψ i)) := by
  rcases hΦ with ⟨Φi, hΦ1, hΦ2⟩
  rcases hΨ with ⟨Ψi, hΨ1, hΨ2⟩
  refine ⟨fun i => bind₁ Ψi (Φi i), ?_, ?_⟩
  · funext i
    rw [bind₁_comp]
    have hsub : (fun m => bind₁ (fun j => bind₁ Φ (Ψ j)) (Ψi m)) = Φ := by
      funext m
      rw [← bind₁_comp, congrFun hΨ1 m, bind₁_X_right]
    rw [hsub]
    exact congrFun hΦ1 i
  · funext i
    rw [bind₁_comp]
    have hsub : (fun m => bind₁ (fun j => bind₁ Ψi (Φi j)) (Φ m)) = Ψi := by
      funext m
      rw [← bind₁_comp, congrFun hΦ2 m, bind₁_X_right]
    rw [hsub]
    exact congrFun hΨ2 i

private lemma isUnit_J_of_inv {k : Type*} [CommRing k] {Φ : Fin 2 → A k} (hΦ : Inv Φ) :
    IsUnit (J (Φ 0) (Φ 1)) := by
  rcases hΦ with ⟨Ψ, h1, _⟩
  have hJ1 := J_bind₁ Φ (Ψ 0) (Ψ 1)
  have h0 : bind₁ Φ (Ψ 0) = X 0 := congrFun h1 0
  have h1' : bind₁ Φ (Ψ 1) = X 1 := congrFun h1 1
  rw [h0, h1'] at hJ1
  have hJX : J (X (0 : Fin 2) : A k) (X 1) = 1 := by
    unfold J
    rw [pderiv_X_self, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  rw [hJX] at hJ1
  exact isUnit_iff_exists_inv.mpr ⟨bind₁ Φ (J (Ψ 0) (Ψ 1)), by rw [mul_comm, ← hJ1]⟩

private lemma exists_tame_rectification {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (p q : Polynomial k)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k))) :
    ∃ Φ : Fin 2 → A k,
      Inv Φ ∧
      eval₂ Polynomial.C ![p, q] (Φ 0) = Polynomial.X ∧
      eval₂ Polynomial.C ![p, q] (Φ 1) = 0 := by
  induction hs : p.natDegree + q.natDegree using Nat.strong_induction_on generalizing p q with
  | _ s ih =>
    have hnot_both0 : ¬ (p.natDegree = 0 ∧ q.natDegree = 0) := by
      rintro ⟨hp0, hq0⟩
      have hle : Algebra.adjoin k ({p, q} : Set (Polynomial k)) ≤ (⊥ : Subalgebra k (Polynomial k)) := by
        rw [Algebra.adjoin_le_iff]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]; exact Subalgebra.algebraMap_mem _ _
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hq0]; exact Subalgebra.algebraMap_mem _ _
      have hbot := hle hX
      rw [Algebra.mem_bot] at hbot
      obtain ⟨c, hc⟩ := hbot
      have hdeg := congrArg Polynomial.natDegree hc
      simp [Polynomial.algebraMap_eq] at hdeg
    by_cases hq0 : q.natDegree = 0
    · have hp_pos : 0 < p.natDegree := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hX_p : Polynomial.X ∈ Algebra.adjoin k ({p} : Set (Polynomial k)) := by
        have hle : Algebra.adjoin k ({p, q} : Set (Polynomial k)) ≤
            Algebra.adjoin k ({p} : Set (Polynomial k)) := by
          rw [Algebra.adjoin_le_iff]
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact Algebra.subset_adjoin rfl
          · rw [hqC]; exact Subalgebra.algebraMap_mem _ _
        exact hle hX
      have hex_r : ∃ r : Polynomial k, r.comp p = Polynomial.X := by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hX_p
        · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
          exact ⟨Polynomial.X, Polynomial.X_comp⟩
        · intro c; exact ⟨Polynomial.C c, Polynomial.C_comp⟩
        · rintro _ _ _ _ ⟨r₁, h1⟩ ⟨r₂, h2⟩
          exact ⟨r₁ + r₂, by rw [Polynomial.add_comp, h1, h2]⟩
        · rintro _ _ _ _ ⟨r₁, h1⟩ ⟨r₂, h2⟩
          exact ⟨r₁ * r₂, by rw [Polynomial.mul_comp, h1, h2]⟩
      obtain ⟨r, hr⟩ := hex_r
      have hp1 : p.natDegree = 1 := by
        have hd := congrArg Polynomial.natDegree hr
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hd
        have : p.natDegree ∣ 1 := ⟨r.natDegree, by linarith⟩
        exact Nat.eq_one_of_dvd_one this
      have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, hp1]
        simp [Finset.sum_range_succ]
      have ha1 : p.coeff 1 ≠ 0 := by
        have : p.coeff 1 = p.leadingCoeff := by rw [← hp1]; rfl
        rw [this]
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hp1)
      let a0 := p.coeff 0
      let a1 := p.coeff 1
      let b0 := q.coeff 0
      refine ⟨![C a1⁻¹ * (X 0 - C a0), X 1 - C b0], ?_, ?_, ?_⟩
      · refine ⟨![C a1 * X 0 + C a0, X 1 + C b0], ?_, ?_⟩
        · funext i; fin_cases i
          · change bind₁ ![C a1⁻¹ * (X 0 - C a0), X 1 - C b0] (C a1 * X 0 + C a0) = X 0
            rw [map_add, map_mul, bind₁_C_right, bind₁_C_right, bind₁_X_right]
            simp only [Matrix.cons_val_zero]
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha1, map_one, one_mul, sub_add_cancel]
          · change bind₁ ![C a1⁻¹ * (X 0 - C a0), X 1 - C b0] (X 1 + C b0) = X 1
            rw [map_add, bind₁_C_right, bind₁_X_right]
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_add_cancel]
        · funext i; fin_cases i
          · change bind₁ ![C a1 * X 0 + C a0, X 1 + C b0] (C a1⁻¹ * (X 0 - C a0)) = X 0
            rw [map_mul, map_sub, bind₁_C_right, bind₁_C_right, bind₁_X_right]
            simp only [Matrix.cons_val_zero]
            rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha1, map_one, one_mul]
          · change bind₁ ![C a1 * X 0 + C a0, X 1 + C b0] (X 1 - C b0) = X 1
            rw [map_sub, bind₁_C_right, bind₁_X_right]
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right]
      · simp only [Matrix.cons_val_zero, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X]
        rw [hp_eq, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha1, map_one, one_mul]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, eval₂_sub, eval₂_X, eval₂_C]
        rw [hqC, sub_self]
    · by_cases hp0 : p.natDegree = 0
      · -- p.natDegree = 0 means q.natDegree = 1 directly!
        have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
        have hX_q : Polynomial.X ∈ Algebra.adjoin k ({q} : Set (Polynomial k)) := by
          have hle : Algebra.adjoin k ({p, q} : Set (Polynomial k)) ≤
              Algebra.adjoin k ({q} : Set (Polynomial k)) := by
            rw [Algebra.adjoin_le_iff]
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · rw [hpC]; exact Subalgebra.algebraMap_mem _ _
            · exact Algebra.subset_adjoin rfl
          exact hle hX
        have hex_r : ∃ r : Polynomial k, r.comp q = Polynomial.X := by
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hX_q
          · intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
            exact ⟨Polynomial.X, Polynomial.X_comp⟩
          · intro c; exact ⟨Polynomial.C c, Polynomial.C_comp⟩
          · rintro _ _ _ _ ⟨r₁, h1⟩ ⟨r₂, h2⟩
            exact ⟨r₁ + r₂, by rw [Polynomial.add_comp, h1, h2]⟩
          · rintro _ _ _ _ ⟨r₁, h1⟩ ⟨r₂, h2⟩
            exact ⟨r₁ * r₂, by rw [Polynomial.mul_comp, h1, h2]⟩
        obtain ⟨r, hr⟩ := hex_r
        have hq1 : q.natDegree = 1 := by
          have hd := congrArg Polynomial.natDegree hr
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hd
          exact Nat.eq_one_of_dvd_one ⟨r.natDegree, by linarith⟩
        have hq_eq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q, hq1]
          simp [Finset.sum_range_succ]
        have hb1 : q.coeff 1 ≠ 0 := by
          have : q.coeff 1 = q.leadingCoeff := by rw [← hq1]; rfl
          rw [this]
          exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hq1)
        let a0 := p.coeff 0
        let b0 := q.coeff 0
        let b1 := q.coeff 1
        refine ⟨![C b1⁻¹ * (X 1 - C b0), X 0 - C a0], ?_, ?_, ?_⟩
        · refine ⟨![X 1 + C a0, C b1 * X 0 + C b0], ?_, ?_⟩
          · funext i; fin_cases i
            · change bind₁ ![C b1⁻¹ * (X 1 - C b0), X 0 - C a0] (X 1 + C a0) = X 0
              rw [map_add, bind₁_C_right, bind₁_X_right]
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_add_cancel]
            · change bind₁ ![C b1⁻¹ * (X 1 - C b0), X 0 - C a0] (C b1 * X 0 + C b0) = X 1
              rw [map_add, map_mul, bind₁_C_right, bind₁_C_right, bind₁_X_right]
              simp only [Matrix.cons_val_zero]
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb1, map_one, one_mul, sub_add_cancel]
          · funext i; fin_cases i
            · change bind₁ ![X 1 + C a0, C b1 * X 0 + C b0] (C b1⁻¹ * (X 1 - C b0)) = X 0
              rw [map_mul, map_sub, bind₁_C_right, bind₁_C_right, bind₁_X_right]
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
              rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb1, map_one, one_mul]
            · change bind₁ ![X 1 + C a0, C b1 * X 0 + C b0] (X 0 - C a0) = X 1
              rw [map_sub, bind₁_C_right, bind₁_X_right]
              simp only [Matrix.cons_val_zero, add_sub_cancel_right]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X]
          rw [hq_eq, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb1, map_one, one_mul]
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, eval₂_sub, eval₂_X, eval₂_C]
          rw [hpC, sub_self]
      · -- Both deg p > 0 and deg q > 0 -> apply Abhyankar-Moh!
        have hp_pos : 0 < p.natDegree := by omega
        have hq_pos : 0 < q.natDegree := by omega
        have hp_ne : p ≠ 0 := fun h => by simp [h] at hp_pos
        have hq_ne : q ≠ 0 := fun h => by simp [h] at hq_pos
        rcases abhyankar_moh p q hp_pos hq_pos hX with ⟨d, hd⟩ | ⟨d, hd⟩
        · -- q.natDegree = p.natDegree * d
          have hd_pos : 1 ≤ d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            rw [hd0, mul_zero] at hd
            omega
          let c : k := q.leadingCoeff * (p.leadingCoeff ^ d)⁻¹
          let q' : Polynomial k := q - Polynomial.C c * p ^ d
          have hq'_lt : q'.natDegree < q.natDegree := by
            by_cases hq'0 : q' = 0
            · simpa [hq'0] using hq_pos
            · have hsub_deg : (Polynomial.C c * p ^ d).natDegree = q.natDegree := by
                have hc0 : c ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
                  (inv_ne_zero (pow_ne_zero d (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)))
                rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_pow, mul_comm, ← hd]
              have hsub_lc : (Polynomial.C c * p ^ d).leadingCoeff = q.leadingCoeff := by
                rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow]
                have hp_lc : p.leadingCoeff ^ d ≠ 0 :=
                  pow_ne_zero d (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
                dsimp only [c]; field_simp [hp_lc]
              have hlt := Polynomial.degree_sub_lt_left
                (by rw [Polynomial.degree_eq_natDegree hq_ne,
                  Polynomial.degree_eq_natDegree (fun h => by rw [h] at hsub_deg; simp at hsub_deg; omega),
                  hsub_deg]) hq_ne hsub_lc.symm
              rw [Polynomial.degree_eq_natDegree hq'0, Polynomial.degree_eq_natDegree hq_ne] at hlt
              exact WithBot.coe_lt_coe.mp hlt
          have hX' : Polynomial.X ∈ Algebra.adjoin k ({p, q'} : Set (Polynomial k)) := by
            have hle : Algebra.adjoin k ({p, q} : Set (Polynomial k)) ≤
                Algebra.adjoin k ({p, q'} : Set (Polynomial k)) := by
              rw [Algebra.adjoin_le_iff]
              intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with hx | hx
              · rw [hx]; exact Algebra.subset_adjoin (by simp)
              · rw [hx]
                have hq_eq : q = q' + Polynomial.C c * p ^ d := by simp [q']
                rw [hq_eq]
                exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp))
                  (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
                    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) d))
            exact hle hX
          obtain ⟨Ψ, hΨ_inv, hΨ0, hΨ1⟩ := ih (p.natDegree + q'.natDegree) (by omega) p q' hX' rfl
          let S : Fin 2 → A k := ![X 0, X 1 - C c * X 0 ^ d]
          have hS_inv : Inv S := by
            refine ⟨![X 0, X 1 + C c * X 0 ^ d], ?_, ?_⟩
            · funext i; fin_cases i
              · change bind₁ S (X 0) = X 0; simp [S]
              · change bind₁ S (X 1 + C c * X 0 ^ d) = X 1
                simp [S, map_add, map_mul, map_pow]
            · funext i; fin_cases i
              · change bind₁ ![X 0, X 1 + C c * X 0 ^ d] (X 0) = X 0; simp
              · change bind₁ ![X 0, X 1 + C c * X 0 ^ d] (X 1 - C c * X 0 ^ d) = X 1
                simp [map_sub, map_mul, map_pow]
          have hev_comp : ∀ P : A k, eval₂ Polynomial.C ![p, q] (bind₁ S P) =
              eval₂ Polynomial.C ![p, q'] P := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C a => simp
            | add a b ha hb => simp [map_add, eval₂_add, ha, hb]
            | mul_X a i ha =>
              simp only [map_mul, bind₁_X_right, eval₂_mul, ha, eval₂_X]
              congr 1
              fin_cases i
              · simp [S]
              · simp [S, q', eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
          exact ⟨fun i => bind₁ S (Ψ i), inv_compose hS_inv hΨ_inv,
            by rw [hev_comp, hΨ0], by rw [hev_comp, hΨ1]⟩
        · -- p.natDegree = q.natDegree * d
          have hd_pos : 1 ≤ d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            rw [hd0, mul_zero] at hd
            omega
          let c : k := p.leadingCoeff * (q.leadingCoeff ^ d)⁻¹
          let p' : Polynomial k := p - Polynomial.C c * q ^ d
          have hp'_lt : p'.natDegree < p.natDegree := by
            by_cases hp'0 : p' = 0
            · simpa [hp'0] using hp_pos
            · have hsub_deg : (Polynomial.C c * q ^ d).natDegree = p.natDegree := by
                have hc0 : c ≠ 0 := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
                  (inv_ne_zero (pow_ne_zero d (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)))
                rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_pow, mul_comm, ← hd]
              have hsub_lc : (Polynomial.C c * q ^ d).leadingCoeff = p.leadingCoeff := by
                rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow]
                have hq_lc : q.leadingCoeff ^ d ≠ 0 :=
                  pow_ne_zero d (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
                dsimp only [c]; field_simp [hq_lc]
              have hlt := Polynomial.degree_sub_lt_left
                (by rw [Polynomial.degree_eq_natDegree hp_ne,
                  Polynomial.degree_eq_natDegree (fun h => by rw [h] at hsub_deg; simp at hsub_deg; omega),
                  hsub_deg]) hp_ne hsub_lc.symm
              rw [Polynomial.degree_eq_natDegree hp'0, Polynomial.degree_eq_natDegree hp_ne] at hlt
              exact WithBot.coe_lt_coe.mp hlt
          have hX' : Polynomial.X ∈ Algebra.adjoin k ({p', q} : Set (Polynomial k)) := by
            have hle : Algebra.adjoin k ({p, q} : Set (Polynomial k)) ≤
                Algebra.adjoin k ({p', q} : Set (Polynomial k)) := by
              rw [Algebra.adjoin_le_iff]
              intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with hx | hx
              · rw [hx]
                have hp_eq : p = p' + Polynomial.C c * q ^ d := by simp [p']
                rw [hp_eq]
                exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp))
                  (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
                    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) d))
              · rw [hx]; exact Algebra.subset_adjoin (by simp)
            exact hle hX
          obtain ⟨Ψ, hΨ_inv, hΨ0, hΨ1⟩ := ih (p'.natDegree + q.natDegree) (by omega) p' q hX' rfl
          let S : Fin 2 → A k := ![X 0 - C c * X 1 ^ d, X 1]
          have hS_inv : Inv S := by
            refine ⟨![X 0 + C c * X 1 ^ d, X 1], ?_, ?_⟩
            · funext i; fin_cases i
              · change bind₁ S (X 0 + C c * X 1 ^ d) = X 0
                simp [S, map_add, map_mul, map_pow]
              · change bind₁ S (X 1) = X 1; simp [S]
            · funext i; fin_cases i
              · change bind₁ ![X 0 + C c * X 1 ^ d, X 1] (X 0 - C c * X 1 ^ d) = X 0
                simp [map_sub, map_mul, map_pow]
              · change bind₁ ![X 0 + C c * X 1 ^ d, X 1] (X 1) = X 1; simp
          have hev_comp : ∀ P : A k, eval₂ Polynomial.C ![p, q] (bind₁ S P) =
              eval₂ Polynomial.C ![p', q] P := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C a => simp
            | add a b ha hb => simp [map_add, eval₂_add, ha, hb]
            | mul_X a i ha =>
              simp only [map_mul, bind₁_X_right, eval₂_mul, ha, eval₂_X]
              congr 1
              fin_cases i
              · simp [S, p', eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
              · simp [S]
          exact ⟨fun i => bind₁ S (Ψ i), inv_compose hS_inv hΨ_inv,
            by rw [hev_comp, hΨ0], by rw [hev_comp, hΨ1]⟩

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

theorem Conjectures.PlanarJacobian.RedLineCollisionBudget.single_line_theorem : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Along : (Fin 2 → A) → (Fin 2 → k) → (Fin 2 → k) → k → Fin 2 → k :=
      fun F a v t i => MvPolynomial.eval (fun j => a j + t * v j) (F i)
    let LineCriterion : Prop := ∀ (F : Fin 2 → A) (a v : Fin 2 → k),
      v ≠ 0 → IsUnit (J (F 0) (F 1)) → Function.Injective (Along F a v) → Inv F
    LineCriterion) := by
  intro k _ _ _
  dsimp only
  intro F a v hv hJ hinj
  -- Step 1: LineBezout gives Bezout relation on the line restriction
  have hbez : ∃ U V : MvPolynomial (Fin 2) k,
      U * LineBezoutProof.diff (LineBezoutProof.restrictLine a v (F 0)) +
      V * LineBezoutProof.diff (LineBezoutProof.restrictLine a v (F 1)) = 1 :=
    (Conjectures.PlanarJacobian.LineBezout k F a v hv hJ).mp hinj
  -- At least one restricted polynomial is non-constant (by tangent_nonzero at t = 0)
  have hnc : 0 < (LineBezoutProof.restrictLine a v (F 0)).natDegree ∨
      0 < (LineBezoutProof.restrictLine a v (F 1)).natDegree := by
    by_contra h
    push Not at h
    have h0 : (LineBezoutProof.restrictLine a v (F 0)).natDegree = 0 := by omega
    have h1 : (LineBezoutProof.restrictLine a v (F 1)).natDegree = 0 := by omega
    have hd0 : (LineBezoutProof.restrictLine a v (F 0)).derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
    have hd1 : (LineBezoutProof.restrictLine a v (F 1)).derivative = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.derivative_C]
    exact LineBezoutProof.tangent_nonzero (F 0) (F 1) a v hv hJ 0
      ⟨by simp [hd0], by simp [hd1]⟩
  -- Step 2: Affine domain change sending line to x-axis
  obtain ⟨F', hJ', hInv_back, heval_eq⟩ :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.affine_domain_reduction F a v hv hJ
  apply hInv_back
  -- Step 3: k[evalY0 (F' 0), evalY0 (F' 1)] = k[t]
  have hX_mem : Polynomial.X ∈ Algebra.adjoin k
      ({Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0 (F' 0),
        Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0 (F' 1)} : Set (Polynomial k)) := by
    rw [heval_eq 0, heval_eq 1]
    exact Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.adjoin_eq_top_of_line_bezout _ _ hbez hnc
  -- Step 4: Tame rectification Φ sending (evalY0 (F' 0), evalY0 (F' 1)) to (t, 0)
  obtain ⟨Φ, hΦ_inv, hΦ0, hΦ1⟩ :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.exists_tame_rectification
      (Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0 (F' 0))
      (Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0 (F' 1)) hX_mem
  apply Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.inv_comp_left hΦ_inv
  let F'' : Fin 2 → MvPolynomial (Fin 2) k := fun i => MvPolynomial.bind₁ F' (Φ i)
  have hJ''_unit : IsUnit (Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.J (F'' 0) (F'' 1)) := by
    dsimp only [F'']
    rw [Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.J_bind₁]
    exact ((Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.isUnit_J_of_inv hΦ_inv).map
      (MvPolynomial.bind₁ F')).mul hJ'
  -- Every unit in k[x, y] is C c with c ≠ 0
  obtain ⟨hu0, hunil⟩ := MvPolynomial.isUnit_iff.mp hJ''_unit
  let c : k := (Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.J (F'' 0) (F'' 1)).coeff 0
  have hc : c ≠ 0 := hu0.ne_zero
  have hJ''_C : Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.J (F'' 0) (F'' 1) = MvPolynomial.C c := by
    ext e
    by_cases he : e = 0
    · simp [he, c]
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm he)]
      exact (hunil e he).eq_zero
  have hP0 : Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0 (F'' 0) = Polynomial.X := by
    dsimp only [F'']; rw [Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0_bind₁, hΦ0]
  have hQ0 : Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0 (F'' 1) = 0 := by
    dsimp only [F'']; rw [Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.evalY0_bind₁, hΦ1]
  have hInv_pair : Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.Inv ![F'' 0, F'' 1] :=
    Conjectures.PlanarJacobian.RedLineCollisionBudgetAux.axis_rigidity (F'' 0) (F'' 1) c hc hJ''_C hP0 hQ0
  have hpair_eq : ![F'' 0, F'' 1] = F'' := by funext i; fin_cases i <;> rfl
  rw [hpair_eq] at hInv_pair
  exact hInv_pair
