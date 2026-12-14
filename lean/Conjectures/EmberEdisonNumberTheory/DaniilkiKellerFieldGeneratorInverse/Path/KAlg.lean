import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.L2
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.L3
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.PL

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Path/KAlg.lean
-/

open Polynomial

namespace RationalFibre
namespace Path

variable {k : Type*} [Field k]

 
noncomputable def chartPsi (m : ℕ) (c : ℕ → k) (K : ℕ) : PathRing k :=
  (∑ i ∈ Finset.range K, AddMonoidAlgebra.single (1 - (i : ℚ) / m) (Polynomial.C (c i))) +
    AddMonoidAlgebra.single (1 - (K : ℚ) / m) Polynomial.X

 
lemma pathPsi_end {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ) :
    pathPsi m c K ((K : ℚ) / m) = chartPsi m c K := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hKm : (K : ℚ) / m * m = K := by field_simp
  have h : (Finset.range K).filter (fun i : ℕ => (i : ℚ) < (K : ℚ) / m * m) =
      Finset.range K := by
    apply Finset.filter_true_of_mem
    intro i hi
    rw [hKm]
    exact_mod_cast Finset.mem_range.mp hi
  rw [pathPsi, h, chartPsi]

lemma rootMultiplicity_le_natDegree' (f : Polynomial k) (a : k) :
    rootMultiplicity a f ≤ f.natDegree := by
  classical
  rw [← Polynomial.count_roots]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' f)

lemma bdd_single_zero (θ : Polynomial k) : Bdd (AddMonoidAlgebra.single (0 : ℚ) θ) 0 := by
  intro e he
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (ne_of_lt he)]




 
theorem kalg [CharZero k] {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hQ : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) Q).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a) :
    (∀ a : k, (evPath (chartPsi m c K) Q).coeff 0 ≠ Polynomial.C a) ∧
      ((evPath (chartPsi m c K) P).coeff 0).natDegree * Q.totalDegree =
        ((evPath (chartPsi m c K) Q).coeff 0).natDegree * P.totalDegree := by
  classical
  have hm0 : 0 < m := hm
  set p := (evPath (chartPsi m c K) P).coeff 0 with hpdef
  set q := (evPath (chartPsi m c K) Q).coeff 0 with hqdef
  have hpdeg : 0 < p.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp h
    exact hp a ha.symm
  have hp0 : p ≠ 0 := fun h => hp 0 (by rw [h, map_zero])
  
  set v₀ : k := q.coeff 0 - 1 with hv₀
  set Q' := Q - MvPolynomial.C v₀ with hQ'
  have hJ' : jac P Q' = MvPolynomial.C j₀ := by
    rw [hQ', jac_sub_right, jac_C_right, sub_zero, hJ]
  have hKP : IsKeller P Q' := (isKeller_iff P Q').mpr ⟨j₀, hj₀, hJ'⟩
  have hPpos : 0 < P.totalDegree := totalDegree_pos_left_of_isKeller hKP
  have hQ'pos : 0 < Q'.totalDegree := totalDegree_pos_right_of_isKeller hKP
  have hQ'deg : Q'.totalDegree = Q.totalDegree := by
    apply le_antisymm (MvPolynomial.totalDegree_sub_C_le Q v₀)
    have h1 : Q = Q' + MvPolynomial.C v₀ := by rw [hQ', sub_add_cancel]
    have h2 := MvPolynomial.totalDegree_add Q' (MvPolynomial.C v₀)
    rw [MvPolynomial.totalDegree_C, Nat.max_zero, ← h1] at h2
    exact h2
  
  have evQ' : evPath (chartPsi m c K) Q' =
      evPath (chartPsi m c K) Q - AddMonoidAlgebra.single 0 (Polynomial.C v₀) := by
    rw [hQ', map_sub]
    congr 1
    rw [evPath, MvPolynomial.aeval_C, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Polynomial.algebraMap_eq]
  have hq'0 : (evPath (chartPsi m c K) Q').coeff 0 = q - Polynomial.C v₀ := by
    rw [evQ', Path.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hq'ne : q - Polynomial.C v₀ ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : Polynomial k => f.coeff 0) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero, hv₀] at h1
    exact one_ne_zero (by linear_combination h1)
  have hbddQ' : Bdd (evPath (chartPsi m c K) Q') 0 := by
    rw [evQ']; exact Bdd.sub hQ (bdd_single_zero _)
  have hpsiE := pathPsi_end hm0 c K
  have hendP : ordPath m c K ((K : ℚ) / m) P = 0 := by
    rw [ordPath, hpsiE]; exact degX_eq_of hP hp0
  have hlcP : lcPath m c K ((K : ℚ) / m) P = p := by
    rw [lcPath, lcX, hpsiE, degX_eq_of hP hp0]
  have hendQ : ordPath m c K ((K : ℚ) / m) Q' = 0 := by
    rw [ordPath, hpsiE]; exact degX_eq_of hbddQ' (by rw [hq'0]; exact hq'ne)
  have hlcQ : lcPath m c K ((K : ℚ) / m) Q' = q - Polynomial.C v₀ := by
    rw [lcPath, lcX, hpsiE, degX_eq_of hbddQ' (by rw [hq'0]; exact hq'ne), hq'0]
  
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso
      have h1 := hendP
      rw [h, Nat.cast_zero, zero_div, ordPath_zero] at h1
      have h2 : (0 : ℚ) < P.totalDegree := by exact_mod_cast hPpos
      linarith
    · exact h
  
  obtain ⟨N, hN, hden⟩ := exists_common_den ((Finset.range K).biUnion fun k0 =>
    crossings (piB m c k0) P ∪ crossings (piB m c k0) Q')
  have hdenP : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) P, ∃ z : ℤ, x * N = z :=
    fun k0 hk0 x hx => hden x (Finset.mem_biUnion.mpr
      ⟨k0, Finset.mem_range.mpr hk0, Finset.mem_union_left _ hx⟩)
  have hdenQ : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) Q', ∃ z : ℤ, x * N = z :=
    fun k0 hk0 x hx => hden x (Finset.mem_biUnion.mpr
      ⟨k0, Finset.mem_range.mpr hk0, Finset.mem_union_right _ hx⟩)
  have hr1 : 1 ≤ K * N := Nat.mul_pos hK hN
  have hmN : (0 : ℚ) < m * N := by positivity
  have hβr : ((K * N : ℕ) : ℚ) / (m * N) = (K : ℚ) / m := by
    rw [div_eq_div_iff hmN.ne' (by positivity)]
    push_cast
    ring
  have hnz : ∀ α : ℚ, evPath (pathPsi m c K α) P ≠ 0 ∧ evPath (pathPsi m c K α) Q' ≠ 0 :=
    fun α => ⟨(lemmaL3 hj₀ hJ' (dZ_pathPsi m c K α)).1, (lemmaL3 hj₀ hJ' (dZ_pathPsi m c K α)).2.1⟩
  have hstepP := fun (i : ℕ) (hi : i < K * N) => L2_grid hm0 c K P hN hdenP hi (hnz _).1
  have hstepQ := fun (i : ℕ) (hi : i < K * N) => L2_grid hm0 c K Q' hN hdenQ hi (hnz _).2
  
  obtain ⟨hbneg, hkey⟩ := lemmaPL (K * N) hr1 (fun i => (i : ℚ) / (m * N))
    (fun i => ordPath m c K ((i : ℚ) / (m * N)) P)
    (fun i => ordPath m c K ((i : ℚ) / (m * N)) Q')
    (fun i => -((lcPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) P).natDegree : ℚ))
    (fun i => -((lcPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) Q').natDegree : ℚ))
    (by
      intro i _
      apply div_lt_div_of_pos_right _ hmN
      exact_mod_cast Nat.lt_succ_self i)
    (by
      intro i hi
      obtain ⟨h1, h2⟩ := hstepP i hi
      show _ = _ + _ * _
      rw [h1, h2]; ring)
    (by
      intro i hi
      obtain ⟨h1, h2⟩ := hstepQ i hi
      show _ = _ + _ * _
      rw [h1, h2]; ring)
    (by
      intro i hi
      obtain ⟨_, h2⟩ := hstepP (i + 1) hi
      show -(_ : ℚ) ≤ -(_ : ℚ)
      rw [neg_le_neg_iff, ← h2]
      exact_mod_cast rootMultiplicity_le_natDegree' _ _)
    (by
      show -(_ : ℚ) < 0
      rw [Nat.sub_add_cancel hr1, hβr, hlcP, neg_lt_zero]
      exact_mod_cast hpdeg)
    (by
      intro i hi
      obtain ⟨_, h2⟩ := hstepQ (i + 1) hi
      show -(_ : ℚ) ≤ -(_ : ℚ)
      rw [neg_le_neg_iff, ← h2]
      exact_mod_cast rootMultiplicity_le_natDegree' _ _)
    (neg_nonpos.mpr (Nat.cast_nonneg _))
    (by show ordPath m c K _ P = 0; rw [hβr]; exact hendP)
    (by show ordPath m c K _ Q' = 0; rw [hβr]; exact hendQ)
    (by
      show 0 < ordPath m c K _ Q'
      rw [Nat.cast_zero, zero_div, ordPath_zero]
      exact_mod_cast hQ'pos)
    (fun i _ => (L3_path hj₀ hJ' m c K ((i : ℚ) / (m * N)) (cstar c N i)).1)
    (by
      intro i hi hpos
      have h := (L3_path hj₀ hJ' m c K ((i : ℚ) / (m * N)) (cstar c N i)).2.1 hpos
      rw [(hstepP i hi).2, (hstepQ i hi).2] at h
      exact h)
    (by
      intro i hi hzero
      have h := (L3_path hj₀ hJ' m c K ((i : ℚ) / (m * N)) (cstar c N i)).2.2 hzero
      rw [(hstepP i hi).2, (hstepQ i hi).2] at h
      exact h)
  
  have hb' : -((q - Polynomial.C v₀).natDegree : ℚ) < 0 := by
    have h := hbneg
    simp only [Nat.sub_add_cancel hr1, hβr, hlcQ] at h
    exact h
  rw [Polynomial.natDegree_sub_C, neg_lt_zero] at hb'
  have hqdeg : 0 < q.natDegree := by exact_mod_cast hb'
  refine ⟨fun a ha => by rw [ha, Polynomial.natDegree_C] at hqdeg; exact lt_irrefl 0 hqdeg, ?_⟩
  have hk' := hkey
  simp only [Nat.sub_add_cancel hr1, hβr, hlcP, hlcQ, Nat.cast_zero, zero_div, ordPath_zero,
    Polynomial.natDegree_sub_C, hQ'deg] at hk'
  have h3 : ((p.natDegree * Q.totalDegree : ℕ) : ℚ) = ((q.natDegree * P.totalDegree : ℕ) : ℚ) := by
    push_cast
    linear_combination -hk'
  exact_mod_cast h3


 
theorem kalg_symm [CharZero k] {P Q : Poly2 k} {j₀ : k} (hj₀ : j₀ ≠ 0)
    (hJ : jac P Q = MvPolynomial.C j₀) {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hQ : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) Q).coeff e = 0)
    (hq : ∀ a : k, (evPath (chartPsi m c K) Q).coeff 0 ≠ Polynomial.C a) :
    (∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a) ∧
      ((evPath (chartPsi m c K) P).coeff 0).natDegree * Q.totalDegree =
        ((evPath (chartPsi m c K) Q).coeff 0).natDegree * P.totalDegree := by
  have hJ' : jac Q P = MvPolynomial.C (-j₀) := by rw [jac_swap, hJ, map_neg]
  obtain ⟨h1, h2⟩ := kalg (neg_ne_zero.mpr hj₀) hJ' hm K c hQ hP hq
  exact ⟨h1, h2.symm⟩

 
theorem kalg_keller [CharZero k] {P Q : Poly2 k} (hPQ : IsKeller P Q)
    {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hQ : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) Q).coeff e = 0)
    (hp : ∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a) :
    (∀ a : k, (evPath (chartPsi m c K) Q).coeff 0 ≠ Polynomial.C a) ∧
      ((evPath (chartPsi m c K) P).coeff 0).natDegree * Q.totalDegree =
        ((evPath (chartPsi m c K) Q).coeff 0).natDegree * P.totalDegree := by
  obtain ⟨j₀, hj₀, hJ⟩ := (isKeller_iff P Q).mp hPQ
  exact kalg hj₀ hJ hm K c hP hQ hp

 
theorem kalg_symm_keller [CharZero k] {P Q : Poly2 k} (hPQ : IsKeller P Q)
    {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (c : ℕ → k)
    (hP : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) P).coeff e = 0)
    (hQ : ∀ e : ℚ, 0 < e → (evPath (chartPsi m c K) Q).coeff e = 0)
    (hq : ∀ a : k, (evPath (chartPsi m c K) Q).coeff 0 ≠ Polynomial.C a) :
    (∀ a : k, (evPath (chartPsi m c K) P).coeff 0 ≠ Polynomial.C a) ∧
      ((evPath (chartPsi m c K) P).coeff 0).natDegree * Q.totalDegree =
        ((evPath (chartPsi m c K) Q).coeff 0).natDegree * P.totalDegree := by
  obtain ⟨j₀, hj₀, hJ⟩ := (isKeller_iff P Q).mp hPQ
  exact kalg_symm hj₀ hJ hm K c hP hQ hq

end Path
end RationalFibre
