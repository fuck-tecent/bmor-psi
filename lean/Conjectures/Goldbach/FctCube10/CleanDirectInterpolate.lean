import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

open Polynomial
noncomputable section
namespace FctCube10.DirectHalf
variable {K : Type*} [Field K]

theorem no_kernel {A : K[X]} (hA : A.natDegree = 2) (ha : Squarefree A) :
    ∀ W Q : K[X], W^2 = A * Q^2 → Q = 0 := by
  have ha0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hA; omega
  suffices H : ∀ n : ℕ, ∀ W Q : K[X], Q.natDegree = n → W^2 = A * Q^2 → Q = 0 from
    fun W Q e => H _ W Q rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W Q hQ e
    by_contra hq
    have hw : A ∣ W := (ha.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (e.symm ▸ dvd_mul_right _ _)
    obtain ⟨w,rfl⟩ := hw
    have e' : Q ^ 2 = A * w ^ 2 := by
      apply mul_left_cancel₀ ha0
      rw [← e]; ring
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at e'
      exact pow_ne_zero 2 hq e'
    have hwlt : w.natDegree < n := by
      have he := congrArg natDegree e'
      rw [natDegree_mul ha0 (pow_ne_zero _ hw0), natDegree_pow, natDegree_pow, hA, hQ] at he
      omega
    exact hw0 (ih _ hwlt Q w rfl e')

private theorem small_zero {f A D : K[X]} (hf : f.natDegree = 5) (hA : A.natDegree = 2)
    (hc : IsCoprime f A) (hd : D.natDegree ≤ 6) (hfD : f ∣ D) (haD : A ∣ D) :
    D = 0 := by
  by_contra hD
  have hf0 : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf; omega
  have ha0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hA; omega
  have h := natDegree_le_of_dvd (hc.mul_dvd hfD haD) hD
  rw [natDegree_mul hf0 ha0, hf, hA] at h
  omega

private theorem degree_bound {f A W Q : K[X]} (hf : f.natDegree ≤ 5) (hA : A.natDegree = 2)
    (hw : W.natDegree ≤ 3) (hq : Q.natDegree ≤ 2) :
    (W ^ 2 - A * Q ^ 2 - f).natDegree ≤ 6 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (hf.trans (by decide)))
  refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
  · rw [natDegree_pow]; omega
  · rw [natDegree_pow, hA]; omega

private theorem natDegree_bound {n : ℕ} (p : degreeLT K (n+1)) :
    (p : K[X]).natDegree ≤ n := by
  by_cases h : (p : K[X]) = 0
  · rw [h, natDegree_zero]; omega
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.2))

private def evalPair (f A T : K[X]) :
    (degreeLT K 4 × degreeLT K 3) →ₗ[K] AdjoinRoot f × AdjoinRoot A where
  toFun := fun p => (AdjoinRoot.mkₐ f ((p.1 : K[X]) - T * (p.2 : K[X])),
    AdjoinRoot.mkₐ A (p.1 : K[X]))
  map_add' := by
    intro p q
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, ← map_add]
      congr 1; ring
    · simp
  map_smul' := by
    intro a p
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, mul_smul_comm,
        ← smul_sub, map_smul, RingHom.id_apply]
    · simp


private theorem same_dimension_image
    {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {a b c d : ℕ} (ba : Module.Basis (Fin a) K V₁) (bb : Module.Basis (Fin b) K V₂)
    (bc : Module.Basis (Fin c) K W₁) (bd : Module.Basis (Fin d) K W₂)
    (hdim : a + b = c + d)
    (F : V₁ × V₂ →ₗ[K] W₁ × W₂) (hi : Function.Injective F) :
    Function.Surjective F := by
  let := Module.Finite.of_basis ba
  let := Module.Finite.of_basis bb
  let := Module.Finite.of_basis bc
  let := Module.Finite.of_basis bd
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F) _).mp hi
  rw [Module.finrank_prod, Module.finrank_prod,
    Module.finrank_eq_card_basis ba, Module.finrank_eq_card_basis bb,
    Module.finrank_eq_card_basis bc, Module.finrank_eq_card_basis bd]
  simpa only [Fintype.card_fin] using hdim

private theorem test_mod_f {f A T W Q : K[X]} (hT : f ∣ T ^ 2 - A)
    (h : AdjoinRoot.mk f (W - T * Q) = 0) : f ∣ W^2 - A * Q^2 := by
  have e := AdjoinRoot.mk_eq_mk.mpr hT
  rw [map_pow] at e
  rw [map_sub, map_mul, sub_eq_zero] at h
  rw [AdjoinRoot.mk_eq_zero.symm, map_sub, map_mul, map_pow, map_pow, h, mul_pow, e, sub_self]

private theorem evalPair_injective {f A T : K[X]} (hf : f.natDegree = 5) (hA : A.natDegree = 2)
    (hc : IsCoprime f A) (hT : f ∣ T^2 - A)
    (hker : ∀ W Q : K[X], W^2 = A * Q^2 → Q = 0) :
    Function.Injective (evalPair f A T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨W,Q⟩ h
  have hw : AdjoinRoot.mk f ((W : K[X]) - T * (Q : K[X])) = 0 := congrArg Prod.fst h
  have hwa : AdjoinRoot.mk A (W : K[X]) = 0 := congrArg Prod.snd h
  have hv : A ∣ (W : K[X])^2 - A * (Q : K[X])^2 := by
    rw [AdjoinRoot.mk_eq_zero.symm, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, hwa]
    simp
  have hb := degree_bound (f := 0) (by simp) hA (natDegree_bound (n := 3) W) (natDegree_bound (n := 2) Q)
  rw [sub_zero] at hb
  have he := sub_eq_zero.mp (small_zero hf hA hc hb (test_mod_f hT hw) hv)
  have hq := hker _ _ he
  have hw' : (W : K[X]) = 0 := by
    rw [hq, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    exact eq_zero_of_pow_eq_zero he
  exact Prod.ext (Subtype.ext hw') (Subtype.ext hq)

private theorem surjective_interpolate {f A T : K[X]} (hf : f.natDegree = 5) (hA : A.natDegree = 2)
    (hc : IsCoprime f A) (hT : f ∣ T^2 - A)
    (hker : ∀ W Q : K[X], W^2 = A * Q^2 → Q = 0) :
    Function.Surjective (evalPair f A T) := by
  have hf0 : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf; omega
  have ha0 : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hA; omega
  exact same_dimension_image (degreeLT.basis K 4) (degreeLT.basis K 3)
    (AdjoinRoot.powerBasisAux hf0) (AdjoinRoot.powerBasisAux ha0) (by rw [hf,hA])
    (evalPair f A T) (evalPair_injective hf hA hc hT hker)

private theorem second_mod {f A W Q B : K[X]} (hB : A ∣ B^2 - f)
    (hwa : AdjoinRoot.mk A W = AdjoinRoot.mk A (-B)) :
    A ∣ W^2 - A * Q^2 - f := by
  have hwe : AdjoinRoot.mk A (W ^ 2) = AdjoinRoot.mk A f := by
    rw [map_pow, hwa, ← map_pow, neg_sq]
    exact AdjoinRoot.mk_eq_mk.mpr hB
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_sub, map_mul, AdjoinRoot.mk_self,
    hwe, zero_mul, sub_zero, sub_self]

private theorem solve_identity {f A B T W Q : K[X]} (hf : f.natDegree = 5) (hA : A.natDegree = 2)
    (hc : IsCoprime f A) (hB : A ∣ B^2 - f) (hT : f ∣ T^2 - A)
    (hw3 : W.natDegree ≤ 3) (hq2 : Q.natDegree ≤ 2)
    (hw : AdjoinRoot.mk f (W - T * Q) = 0)
    (hwa : AdjoinRoot.mk A W = AdjoinRoot.mk A (-B)) :
    W^2 - f = A * Q^2 ∧ A ∣ W + B := by
  have hfD : f ∣ W^2 - A * Q^2 - f := dvd_sub (test_mod_f hT hw) (dvd_refl _)
  have hD := small_zero hf hA hc (degree_bound (le_of_eq hf) hA hw3 hq2) hfD (second_mod hB hwa)
  have h1 : W^2 = f + A * Q^2 := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hD)
  rw [h1, add_sub_cancel_left]
  exact ⟨rfl, by simpa only [sub_neg_eq_add] using AdjoinRoot.mk_eq_mk.mp hwa⟩

set_option maxHeartbeats 400000 in
theorem interpolate {f A B T : K[X]} (hf : f.natDegree = 5) (hA : A.natDegree = 2)
    (hc : IsCoprime f A) (hB : A ∣ B^2 - f) (hT : f ∣ T^2 - A)
    (hker : ∀ W Q : K[X], W^2 = A * Q^2 → Q = 0) :
    ∃ W Q : K[X], W.natDegree ≤ 3 ∧ Q.natDegree ≤ 2 ∧ W^2 - f = A * Q^2 ∧ A ∣ W + B := by
  obtain ⟨⟨W,Q⟩,he⟩ := surjective_interpolate hf hA hc hT hker (0, AdjoinRoot.mk A (-B))
  have hw : AdjoinRoot.mk f ((W : K[X]) - T * (Q : K[X])) = 0 := congrArg Prod.fst he
  have hwa : AdjoinRoot.mk A (W : K[X]) = AdjoinRoot.mk A (-B) := congrArg Prod.snd he
  have hw3 := natDegree_bound (n := 3) W
  have hq2 := natDegree_bound (n := 2) Q
  exact ⟨W,Q,hw3,hq2,solve_identity hf hA hc hB hT hw3 hq2 hw hwa⟩

end FctCube10.DirectHalf
end

