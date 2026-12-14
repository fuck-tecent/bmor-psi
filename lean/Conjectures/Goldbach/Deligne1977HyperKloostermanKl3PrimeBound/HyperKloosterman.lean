import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Basic

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/Kloosterman/HyperKloosterman.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

open Finset

section HyperbolaFinset

variable {R : Type*} [CommRing R] [Fintype Rˣ] [DecidableEq Rˣ]

def Units.hyperbolaFinset (k : ℕ) (c : Rˣ) : Finset (Fin k → Rˣ) :=
  univ.filter fun u : Fin k → Rˣ ↦ ∏ i, u i = c

theorem Units.hyperbolaFinset_def (k : ℕ) (c : Rˣ) :
    Units.hyperbolaFinset k c = univ.filter fun u : Fin k → Rˣ ↦ ∏ i, u i = c := by rfl

@[simp] theorem Units.mem_hyperbolaFinset {k : ℕ} {c : Rˣ} {u : Fin k → Rˣ} :
    u ∈ Units.hyperbolaFinset k c ↔ ∏ i, u i = c := by
  simp only [Units.hyperbolaFinset_def, mem_filter, mem_univ, true_and]

theorem Units.comp_perm_mem_hyperbolaFinset_iff {k : ℕ} {c : Rˣ}
    (σ : Equiv.Perm (Fin k)) {u : Fin k → Rˣ} :
    (u ∘ σ) ∈ Units.hyperbolaFinset k c ↔ u ∈ Units.hyperbolaFinset k c := by
  simp only [Units.mem_hyperbolaFinset, Function.comp_apply, Equiv.prod_comp σ]

theorem Units.map_perm_hyperbolaFinset {k : ℕ} (c : Rˣ) (σ : Equiv.Perm (Fin k)) :
    (Units.hyperbolaFinset k c).map (Equiv.arrowCongr σ (Equiv.refl Rˣ)).toEmbedding =
      Units.hyperbolaFinset k c := by
  ext u
  rw [mem_map_equiv]
  have hsymm : (Equiv.arrowCongr σ (Equiv.refl Rˣ)).symm u = u ∘ σ := by
    ext i; simp only [Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Equiv.symm_symm, Function.comp_apply]
  rw [hsymm]
  exact Units.comp_perm_mem_hyperbolaFinset_iff σ

private lemma card_hyperbolaFinset_succ (k : ℕ) (c : Rˣ) :
    #(Units.hyperbolaFinset (k + 1) c) =
      ∑ u : Rˣ, #(Units.hyperbolaFinset k (c * u⁻¹)) := by
  rw [← card_sigma]
  refine card_bij
    (fun (v : Fin (k + 1) → Rˣ) _ ↦ ⟨v (Fin.last k), Fin.init v⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun ⟨u, w⟩ hw ↦ ?_)
  · rw [mem_sigma, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc] at hv
    exact ⟨mem_univ _, eq_mul_inv_of_mul_eq hv⟩
  · injection h with hlast hinit
    exact funext (Fin.lastCases hlast fun j ↦ congrFun hinit j)
  · rw [mem_sigma, Units.mem_hyperbolaFinset] at hw
    let v : Fin (k + 1) → Rˣ := Fin.snoc w u
    refine ⟨v, ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, inv_mul_cancel_right]
    · refine Sigma.ext (by simp [v]) (heq_of_eq ?_)
      ext j; simp [v, Fin.init]

theorem Units.card_hyperbolaFinset {k : ℕ} (hk : 1 ≤ k) (c : Rˣ) :
    #(Units.hyperbolaFinset k c) = Fintype.card Rˣ ^ (k - 1) := by
  induction k, hk using Nat.le_induction generalizing c with
  | base =>
    rw [Nat.sub_self, pow_zero]
    have h1 : Units.hyperbolaFinset 1 c = {fun _ ↦ c} := by
      ext u; simp [Units.mem_hyperbolaFinset, funext_iff, Fin.forall_fin_one]
    rw [h1, card_singleton]
  | succ m hm ih =>
    rw [card_hyperbolaFinset_succ, Nat.add_sub_cancel]
    simp_rw [ih]
    rw [sum_const, card_univ, Nat.nsmul_eq_mul]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']

end HyperbolaFinset

namespace AddChar

section DefsAndSpecializations

variable {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]

noncomputable def hyperKloostermanSum (ψ : AddChar R S) (k : ℕ) (c : Rˣ) : S := by
  classical exact ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, (u i : R))

theorem hyperKloostermanSum_def [DecidableEq Rˣ] (ψ : AddChar R S) (k : ℕ) (c : Rˣ) :
    hyperKloostermanSum ψ k c = ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, (u i : R)) := by
  simp only [hyperKloostermanSum, Units.hyperbolaFinset_def]
  congr 1; ext u; simp only [mem_filter, mem_univ, true_and]

@[simp] theorem hyperKloostermanSum_zero [DecidableEq Rˣ] (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 0 c = if c = 1 then 1 else 0 := by
  rw [hyperKloostermanSum_def]
  by_cases hc : c = 1
  · subst hc
    have h1 : Units.hyperbolaFinset 0 (1 : Rˣ) = {Fin.elim0} := by
      ext u; simp [Units.mem_hyperbolaFinset, Subsingleton.elim u Fin.elim0]
    rw [h1, sum_singleton, Fintype.sum_empty, ψ.map_zero_eq_one, ite_eq_left rfl]
  · have hemp : Units.hyperbolaFinset 0 c = ∅ := by
      ext u; simp [Units.mem_hyperbolaFinset, Ne.symm hc]
    rw [hemp, sum_empty, ite_eq_right hc]

@[simp] theorem hyperKloostermanSum_one (ψ : AddChar R S) (c : Rˣ) :
    hyperKloostermanSum ψ 1 c = ψ (c : R) := by
  classical
  rw [hyperKloostermanSum_def]
  have h1 : Units.hyperbolaFinset 1 c = {fun _ ↦ c} := by
    ext u; simp [Units.mem_hyperbolaFinset, funext_iff, Fin.forall_fin_one]
  rw [h1, sum_singleton, Fintype.sum_unique]

@[simp] theorem hyperKloostermanSum_one_left {k : ℕ} (hk : 1 ≤ k) (c : Rˣ) :
    hyperKloostermanSum (1 : AddChar R S) k c = (Fintype.card Rˣ : S) ^ (k - 1) := by
  classical
  rw [hyperKloostermanSum_def]
  simp only [one_apply, sum_const, Units.card_hyperbolaFinset hk, nsmul_one, Nat.cast_pow]

theorem hyperKloostermanSum_eq_sum_comp_perm [DecidableEq Rˣ] (ψ : AddChar R S) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (c : Rˣ) :
    hyperKloostermanSum ψ k c =
      ∑ u ∈ Units.hyperbolaFinset k c, ψ (∑ i, ((u (σ i) : Rˣ) : R)) := by
  rw [hyperKloostermanSum_def]
  exact sum_congr rfl fun u _ ↦ congrArg ψ (Equiv.sum_comp σ (fun i ↦ (u i : R))).symm

theorem hyperKloostermanSum_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Fintype R₁ˣ] [Fintype R₂ˣ] (e : R₁ ≃+* R₂) (ψ : AddChar R₂ S) (k : ℕ) (c : R₁ˣ) :
    hyperKloostermanSum (ψ.compAddMonoidHom e.toAddMonoidHom) k c =
      hyperKloostermanSum ψ k (Units.mapEquiv e.toMulEquiv c) := by
  classical
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def]
  let eu : R₁ˣ ≃* R₂ˣ := Units.mapEquiv e.toMulEquiv
  refine sum_bij (fun u _ i ↦ eu (u i)) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun v hv ↦ ?_) (fun u _ ↦ ?_)
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [← map_prod eu, hu]
  · exact funext fun i ↦ eu.injective (congrFun h i)
  · rw [Units.mem_hyperbolaFinset] at hv
    refine ⟨fun i ↦ eu.symm (v i), ?_, funext fun i ↦ eu.apply_symm_apply (v i)⟩
    rw [Units.mem_hyperbolaFinset]
    apply eu.injective
    rw [map_prod eu]
    simp only [MulEquiv.apply_symm_apply]
    exact hv
  · simp only [compAddMonoidHom_apply]
    have he (x : R₁) : e.toAddMonoidHom x = e x := rfl
    have heu (x : R₁ˣ) : ((eu x : R₂ˣ) : R₂) = e (x : R₁) := rfl
    rw [he, map_sum]
    exact congrArg ψ (sum_congr rfl fun i _ ↦ (heu (u i)).symm)

end DefsAndSpecializations

end AddChar

theorem RingHom.map_hyperKloostermanSum {R S₁ S₂ : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S₁] [CommSemiring S₂]
    (f : S₁ →+* S₂) (ψ : AddChar R S₁) (k : ℕ) (c : Rˣ) :
    f (AddChar.hyperKloostermanSum ψ k c) = AddChar.hyperKloostermanSum (f.toMonoidHom.compAddChar ψ) k c := by
  classical simp [AddChar.hyperKloostermanSum_def, map_sum]

namespace AddChar

section DefsAndSpecializations

variable {R : Type*} [CommRing R] [Fintype Rˣ]

theorem star_hyperKloostermanSum_of_norm_eq_one {ψ : AddChar R ℂ} (hψ : ∀ x : R, ‖ψ x‖ = 1)
    (k : ℕ) (c : Rˣ) :
    star (hyperKloostermanSum ψ k c) = hyperKloostermanSum ψ⁻¹ k c := by
  classical
  have hψinv (x : R) : star (ψ x) = ψ⁻¹ x := by
    rw [RCLike.star_def, ← Complex.inv_eq_conj (hψ x), inv_apply, ψ.map_neg_eq_inv]
  rw [hyperKloostermanSum_def, hyperKloostermanSum_def, star_sum]
  exact sum_congr rfl fun _ _ ↦ hψinv _

theorem star_hyperKloostermanSum [Finite R] (ψ : AddChar R ℂ) (k : ℕ) (c : Rˣ) :
    star (hyperKloostermanSum ψ k c) = hyperKloostermanSum ψ⁻¹ k c :=
  star_hyperKloostermanSum_of_norm_eq_one ψ.norm_apply k c

end DefsAndSpecializations

section ConvolutionAndProd

theorem hyperKloostermanSum_succ {R S : Type*} [CommRing R] [Fintype Rˣ] [CommSemiring S]
    (ψ : AddChar R S) (k : ℕ) (c : Rˣ) :
    hyperKloostermanSum ψ (k + 1) c =
      ∑ u : Rˣ, hyperKloostermanSum ψ k (c * u⁻¹) * ψ (u : R) := by
  classical
  simp_rw [hyperKloostermanSum_def, sum_mul]
  have hsig :
      (∑ u : Rˣ, ∑ w ∈ Units.hyperbolaFinset k (c * u⁻¹), ψ (∑ i, (w i : R)) * ψ (u : R)) =
      ∑ p ∈ univ.sigma (fun u : Rˣ ↦ Units.hyperbolaFinset k (c * u⁻¹)),
        ψ (∑ i, (p.2 i : R)) * ψ (p.1 : R) :=
    (sum_sigma univ (fun u : Rˣ ↦ Units.hyperbolaFinset k (c * u⁻¹))
      (fun p ↦ ψ (∑ i, (p.2 i : R)) * ψ (p.1 : R))).symm
  rw [hsig]
  refine sum_bij
    (fun (v : Fin (k + 1) → Rˣ) _ ↦ ⟨v (Fin.last k), Fin.init v⟩)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun ⟨u, w⟩ hw ↦ ?_) (fun v _ ↦ ?_)
  · rw [mem_sigma, Units.mem_hyperbolaFinset]
    rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc] at hv
    exact ⟨mem_univ _, eq_mul_inv_of_mul_eq hv⟩
  · injection h with hlast hinit
    exact funext (Fin.lastCases hlast fun j ↦ congrFun hinit j)
  · rw [mem_sigma, Units.mem_hyperbolaFinset] at hw
    let v : Fin (k + 1) → Rˣ := Fin.snoc w u
    refine ⟨v, ?_, ?_⟩
    · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw.2, inv_mul_cancel_right]
    · refine Sigma.ext (by simp [v]) (heq_of_eq ?_)
      ext j; simp [v, Fin.init]
  · rw [Fin.sum_univ_castSucc, ψ.map_add_eq_mul]; rfl

end ConvolutionAndProd

end AddChar
