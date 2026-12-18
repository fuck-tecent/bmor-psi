import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Monics
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Adapted for arbitrary finite fields from WeilLFunction by CGandGameEngineLearner
in goldbach-proofs, revision a072e191a07007f91e275db3e3d1749b639c61e7,
Apache-2.0, via BlomerPascadi2026BilinearKloostermanExceptional. -/
namespace GHThree
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical
def lagrangeInterp {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (y : A → F) : F[X] :=
  ∑ a : A, C (y a) * ∏ b ∈ Finset.univ.filter (fun b : A => b ≠ a),
    C (((a : F) - (b : F))⁻¹) * (X - C (b : F))

lemma eval_lagrangeInterp {F : Type*} [Field F] [DecidableEq F] (A : Finset F) (y : A → F)
    (a : A) : (lagrangeInterp A y).eval (a : F) = y a := by
  unfold lagrangeInterp
  rw [eval_finset_sum']
  rw [Finset.sum_eq_single a]
  · rw [eval_mul, eval_C, eval_prod]
    have hprod : (∏ b ∈ Finset.univ.filter (fun b : A => b ≠ a),
        (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).eval (a : F)) = 1 := by
      refine Finset.prod_eq_one fun b hb => ?_
      have hne : (a : F) - (b : F) ≠ 0 :=
        sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (Finset.mem_filter.mp hb).2.symm)
      simp [eval_mul, eval_C, eval_sub, eval_X, inv_mul_cancel₀ hne]
    rw [hprod, mul_one]
  · intro c _ hca
    rw [eval_mul, eval_C, eval_prod]
    have hmem : a ∈ Finset.univ.filter (fun b : A => b ≠ c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca.symm⟩
    rw [Finset.prod_eq_zero hmem (by simp [eval_mul, eval_sub, eval_X, eval_C]), mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

lemma degree_lagrangeInterp_lt {F : Type*} [Field F] [DecidableEq F] (A : Finset F)
    (hA : A.Nonempty) (y : A → F) :
    (lagrangeInterp A y).degree < (A.card : WithBot ℕ) := by
  unfold lagrangeInterp
  refine (degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe A.card)).mpr ?_
  intro a _
  have h1 : (C (y a)).degree ≤ (0 : WithBot ℕ) := degree_C_le
  let S_a : Finset A := Finset.univ.filter (fun b : A => b ≠ a)
  have hS_card : S_a.card = A.card - 1 := by
    have hflt : S_a = Finset.univ.erase a := by
      ext b; simp [S_a, Finset.mem_erase]
    rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_coe]
  have hterm : ∀ b ∈ S_a,
      (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree ≤ (1 : WithBot ℕ) := by
    intro b _
    exact (degree_mul_le _ _).trans (by
      simpa using add_le_add (degree_C_le (a := ((a : F) - (b : F))⁻¹))
        (degree_X_sub_C (b : F)).le)
  have hsum_le : (∑ b ∈ S_a, (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree) ≤
      ((S_a.card : ℕ) : WithBot ℕ) := by
    have hle := Finset.sum_le_sum (s := S_a)
      (f := fun b : A => (C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree)
      (g := fun _ : A => (1 : WithBot ℕ)) hterm
    simpa [Finset.sum_const] using hle
  have h2 : (∏ b ∈ S_a, C (((a : F) - (b : F))⁻¹) * (X - C (b : F))).degree ≤
      ((A.card - 1 : ℕ) : WithBot ℕ) := by
    refine (degree_prod_le S_a _).trans ?_
    rwa [hS_card] at hsum_le
  have hlt : (0 : WithBot ℕ) + ((A.card - 1 : ℕ) : WithBot ℕ) < (A.card : WithBot ℕ) := by
    rw [zero_add]
    exact_mod_cast Nat.sub_lt hA.card_pos Nat.one_pos
  exact (degree_mul_le (C (y a)) _).trans_lt ((add_le_add h1 h2).trans_lt hlt)
variable {F : Type} [Field F] [Fintype F]

lemma cancel_weight (A : Finset F) (hA : A.Nonempty) (f : F → F → ℂ)
    (hz : ∃ a ∈ A, ∑ z : F, f a z = 0) {n : ℕ} (hn : A.card ≤ n) :
    (∑ v : Fin n → F, ∏ a ∈ A, f a ((monicOfVec n v).eval a)) = 0 := by
  set P_A : F[X] := ∏ a ∈ A, (X - C a)
  have hPA_monic : P_A.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hPA_deg : P_A.natDegree = A.card := by
    rw [natDegree_prod _ _ fun a _ => X_sub_C_ne_zero a]
    simp
  set k : ℕ := n - A.card
  have hkn : k + A.card = n := Nat.sub_add_cancel hn
  let phi : (A → F) × (Fin k → F) → (Fin n → F) := fun p =>
    let g := monicOfVec k p.2 * P_A + lagrangeInterp A p.1
    fun i => g.coeff (i : ℕ)
  have hphi_deg : ∀ p : (A → F) × (Fin k → F),
      (monicOfVec k p.2 * P_A + lagrangeInterp A p.1).Monic ∧
      (monicOfVec k p.2 * P_A + lagrangeInterp A p.1).natDegree = n := by
    intro ⟨y, w⟩
    have hm1 : (monicOfVec k w * P_A).Monic := (monicOfVec_monic k w).mul hPA_monic
    have hd1 : (monicOfVec k w * P_A).natDegree = n := by
      rw [(monicOfVec_monic k w).natDegree_mul hPA_monic, monicOfVec_natDegree, hPA_deg, hkn]
    have hlt : (lagrangeInterp A y).degree < (monicOfVec k w * P_A).degree := by
      refine (degree_lagrangeInterp_lt A hA y).trans_le ?_
      rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
      exact_mod_cast hn
    have hm2 := hm1.add_of_left hlt
    have hd2 : (monicOfVec k w * P_A + lagrangeInterp A y).natDegree = n := by
      have hdeg := degree_add_eq_left_of_degree_lt hlt
      rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1] at hdeg
      exact natDegree_eq_of_degree_eq_some hdeg
    exact ⟨hm2, hd2⟩
  have hphi_poly : ∀ p : (A → F) × (Fin k → F),
      monicOfVec n (phi p) = monicOfVec k p.2 * P_A + lagrangeInterp A p.1 := by
    intro p
    obtain ⟨hm, hd⟩ := hphi_deg p
    have heq := eq_monicOfVec hm
    rw [hd] at heq
    exact heq.symm
  have hphi_eval : ∀ (p : (A → F) × (Fin k → F)) (a : A),
      (monicOfVec n (phi p)).eval (a : F) = p.1 a := by
    intro ⟨y, w⟩ a
    rw [hphi_poly ⟨y, w⟩, eval_add, eval_mul]
    have hpa0 : P_A.eval (a : F) = 0 := by
      dsimp [P_A]
      rw [eval_prod]
      exact Finset.prod_eq_zero a.2 (by simp)
    rw [hpa0, mul_zero, zero_add, eval_lagrangeInterp]
  have hphi_bij : Function.Bijective phi := by
    have hcard_eq : Fintype.card ((A → F) × (Fin k → F)) =
        Fintype.card (Fin n → F) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, ← pow_add, add_comm, hkn]
    refine (Fintype.bijective_iff_injective_and_card phi).mpr ⟨?_, hcard_eq⟩
    intro ⟨y₁, w₁⟩ ⟨y₂, w₂⟩ h
    have hpol : monicOfVec k w₁ * P_A + lagrangeInterp A y₁ =
        monicOfVec k w₂ * P_A + lagrangeInterp A y₂ := by
      rw [← hphi_poly ⟨y₁, w₁⟩, ← hphi_poly ⟨y₂, w₂⟩, h]
    have hy : y₁ = y₂ := by
      ext a
      have ha1 := hphi_eval ⟨y₁, w₁⟩ a
      have ha2 := hphi_eval ⟨y₂, w₂⟩ a
      rw [h] at ha1
      exact ha1.symm.trans ha2
    subst hy
    have hmul : monicOfVec k w₁ * P_A = monicOfVec k w₂ * P_A := add_right_cancel hpol
    have hs : monicOfVec k w₁ = monicOfVec k w₂ := mul_right_cancel₀ hPA_monic.ne_zero hmul
    exact Prod.ext rfl (monicOfVec_injective k hs)
  rw [← Equiv.sum_comp (Equiv.ofBijective phi hphi_bij)]

  have hterm : ∀ p : (A → F) × (Fin k → F),
      (∏ a ∈ A, f a ((monicOfVec n (phi p)).eval a)) =
        ∏ a : A, f a (p.1 a) := by
    intro p
    rw [← Finset.prod_coe_sort A]
    exact Finset.prod_congr rfl fun a _ => congrArg (f a) (hphi_eval p a)
  have hzero : (∑ y : A → F, ∏ a : A, f a (y a)) = 0 := by
    rw [← Fintype.prod_sum (fun (a : A) (z : F) => f a z)]
    obtain ⟨a, ha, h⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, ha⟩ : A)) h
  simp only [Equiv.ofBijective_apply, hterm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ => hzero

end
end GHThree
