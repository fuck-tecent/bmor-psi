import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.L2Top

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Path/L2.lean
-/

open Polynomial

namespace RationalFibre
namespace Path

variable {k : Type*} [Field k]

 

lemma evPath_monomial_diag (n : Fin 2 →₀ ℕ) (a : k) :
    evPath (AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k)) (MvPolynomial.monomial n a) =
      AddMonoidAlgebra.single ((n 0 + n 1 : ℕ) : ℚ) (Polynomial.C a * X ^ (n 1)) := by
  rw [evPath, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, xpow,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Polynomial.algebraMap_eq, AddMonoidAlgebra.single_mul_single, one_mul, zero_add, nsmul_eq_mul,
    mul_one]
  push_cast
  rfl

 
theorem degX_evPath_diag (P : Poly2 k) :
    degX (evPath (AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k)) P) = (P.totalDegree : ℚ) := by
  classical
  by_cases hP : P = 0
  · subst hP
    simp [degX]
  have hsum : evPath (AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k)) P =
      ∑ n ∈ P.support, AddMonoidAlgebra.single ((n 0 + n 1 : ℕ) : ℚ)
        (Polynomial.C (P.coeff n) * X ^ (n 1)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => evPath_monomial_diag n _
  have hcoef : ∀ e : ℚ, (evPath (AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k)) P).coeff e =
      ∑ n ∈ P.support, if ((n 0 + n 1 : ℕ) : ℚ) = e then
        Polynomial.C (P.coeff n) * X ^ (n 1) else 0 := by
    intro e
    rw [hsum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hdeg : ∀ n ∈ P.support, n 0 + n 1 ≤ P.totalDegree := by
    intro n hn
    have := MvPolynomial.le_totalDegree hn
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨n₀, hn₀, hn₀d⟩ := Finset.exists_mem_eq_sup P.support hsupp
    (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
  have htd : P.totalDegree = n₀ 0 + n₀ 1 := by
    rw [MvPolynomial.totalDegree, hn₀d, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hbdd : Bdd (evPath (AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k)) P)
      (P.totalDegree : ℚ) := by
    intro e he
    rw [hcoef]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [ite_eq_right]
    intro h
    have h1 : ((n 0 + n 1 : ℕ) : ℚ) ≤ (P.totalDegree : ℚ) := by exact_mod_cast hdeg n hn
    linarith
  have hne : (evPath (AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k)) P).coeff
      (P.totalDegree : ℚ) ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : Polynomial k => f.coeff (n₀ 1)) h
    simp only [hcoef, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single n₀] at h1
    · rw [ite_eq_left (by rw [htd]), Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at h1
      exact (MvPolynomial.mem_support_iff.mp hn₀) h1
    · intro n _ hne'
      split_ifs with h2
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        intro h3
        apply hne'
        have h4 : n 0 + n 1 = P.totalDegree := by exact_mod_cast h2
        have e0 : n 0 = n₀ 0 := by omega
        have e1 : n 1 = n₀ 1 := h3.symm
        exact Finsupp.ext fun i => by fin_cases i; exacts [e0, e1]
      · exact Polynomial.coeff_zero _
    · intro h; exact absurd hn₀ h
  exact degX_eq_of hbdd hne

lemma pathPsi_zero (m : ℕ) (c : ℕ → k) (K : ℕ) :
    pathPsi m c K 0 = AddMonoidAlgebra.single (1 : ℚ) (X : Polynomial k) := by
  have h : (Finset.range K).filter (fun i : ℕ => (i : ℚ) < 0 * m) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by rw [zero_mul, not_lt]; positivity
  rw [pathPsi, h, Finset.sum_empty, zero_add, sub_zero]

 
theorem ordPath_zero (m : ℕ) (c : ℕ → k) (K : ℕ) (P : Poly2 k) :
    ordPath m c K 0 P = (P.totalDegree : ℚ) := by
  rw [ordPath, pathPsi_zero, degX_evPath_diag]

 

 
noncomputable def piB (m : ℕ) (c : ℕ → k) (k0 : ℕ) : PathRing0 k :=
  ∑ i ∈ Finset.range (k0 + 1), AddMonoidAlgebra.single (1 - (i : ℚ) / m) (c i)

lemma iota_piB (m : ℕ) (c : ℕ → k) (k0 : ℕ) :
    iota (piB m c k0) = ∑ i ∈ Finset.range (k0 + 1),
      AddMonoidAlgebra.single (1 - (i : ℚ) / m) (Polynomial.C (c i)) := by
  rw [piB, map_sum]
  exact Finset.sum_congr rfl fun i _ => iota_single _ _

 
lemma pathPsi_left {m : ℕ} (hm : 0 < m) (c : ℕ → k) {K k0 : ℕ} (hk0 : k0 < K) {α : ℚ}
    (hα : α * m = k0) :
    pathPsi m c K α =
      iota (piB m c k0) + AddMonoidAlgebra.single (1 - α) (X - Polynomial.C (c k0)) := by
  have hfilt : (Finset.range K).filter (fun i : ℕ => (i : ℚ) < α * m) = Finset.range k0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hα, Nat.cast_lt]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hαe : α = (k0 : ℚ) / m := by rw [eq_div_iff hm']; exact hα
  rw [pathPsi, hfilt, iota_piB, Finset.sum_range_succ, AddMonoidAlgebra.single_sub, hαe]
  abel

 
lemma pathPsi_mid {m : ℕ} (c : ℕ → k) {K k0 : ℕ} (hk0 : k0 < K) {α f : ℚ}
    (hf0 : 0 < f) (hf1 : f ≤ 1) (hα : α * m = k0 + f) :
    pathPsi m c K α =
      iota (piB m c k0) + AddMonoidAlgebra.single (1 - α) (X - Polynomial.C 0) := by
  have hfilt : (Finset.range K).filter (fun i : ℕ => (i : ℚ) < α * m) =
      Finset.range (k0 + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hα]
    constructor
    · rintro ⟨_, h⟩
      by_contra hc
      have h1 : ((k0 + 1 : ℕ) : ℚ) ≤ i := by exact_mod_cast (not_lt.mp hc)
      push_cast at h1
      linarith
    · intro h
      refine ⟨by omega, ?_⟩
      have h1 : (i : ℚ) ≤ k0 := by exact_mod_cast (Nat.lt_succ_iff.mp h)
      linarith
  rw [pathPsi, hfilt, iota_piB, map_zero, sub_zero]

 


 
noncomputable def crossings (π : PathRing0 k) (F : Poly2 k) : Finset ℚ :=
  (((taylorPath π F).support ×ˢ (taylorPath π F).support).filter
      (fun jj : ℕ × ℕ => jj.1 ≠ jj.2)).image
    (fun jj => 1 + (deg0 ((taylorPath π F).coeff jj.1) - deg0 ((taylorPath π F).coeff jj.2)) /
      ((jj.1 : ℚ) - jj.2))

lemma mem_crossings {π : PathRing0 k} {F : Poly2 k} {j j' : ℕ}
    (hj : j ∈ (taylorPath π F).support) (hj' : j' ∈ (taylorPath π F).support) (hne : j ≠ j')
    {α : ℚ} (h : deg0 ((taylorPath π F).coeff j) + j * (1 - α) =
      deg0 ((taylorPath π F).coeff j') + j' * (1 - α)) :
    α ∈ crossings π F := by
  rw [crossings, Finset.mem_image]
  refine ⟨(j, j'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj'⟩, hne⟩, ?_⟩
  have hd : (j : ℚ) - j' ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have e : deg0 ((taylorPath π F).coeff j) - deg0 ((taylorPath π F).coeff j') =
      (α - 1) * ((j : ℚ) - j') := by linear_combination h
  show 1 + (deg0 ((taylorPath π F).coeff j) - deg0 ((taylorPath π F).coeff j')) /
      ((j : ℚ) - j') = α
  rw [e, mul_div_assoc, div_self hd, mul_one]
  ring

 
lemma exists_common_den (s : Finset ℚ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s, ∃ z : ℤ, x * N = z := by
  refine ⟨∏ x ∈ s, x.den, Finset.prod_pos fun x _ => Nat.pos_of_ne_zero x.den_nz,
    fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun x : ℚ => x.den) hx
  refine ⟨x.num * t, ?_⟩
  rw [ht]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

 
lemma no_grid_point {m N i : ℕ} (hm : 0 < m) (hN : 0 < N) {x : ℚ} {z : ℤ} (hz : x * N = z)
    (h1 : (i : ℚ) / (m * N) < x) (h2 : x < ((i + 1 : ℕ) : ℚ) / (m * N)) : False := by
  have hmN : (0 : ℚ) < m * N := by positivity
  rw [div_lt_iff₀ hmN] at h1
  rw [lt_div_iff₀ hmN] at h2
  have e : x * (m * N) = ((m * z : ℤ) : ℚ) := by
    push_cast
    rw [← hz]
    ring
  rw [e] at h1 h2
  have h1' : (i : ℤ) < m * z := by exact_mod_cast h1
  have h2' : m * z < ((i + 1 : ℕ) : ℤ) := by exact_mod_cast h2
  push_cast at h2'
  omega

 
noncomputable def cstar (c : ℕ → k) (N i : ℕ) : k := if i % N = 0 then c (i / N) else 0

 
theorem L2_grid {m : ℕ} (hm : 0 < m) (c : ℕ → k) (K : ℕ) (F : Poly2 k) {N : ℕ} (hN : 0 < N)
    (hden : ∀ k0 < K, ∀ x ∈ crossings (piB m c k0) F, ∃ z : ℤ, x * N = z)
    {i : ℕ} (hi : i < K * N)
    (hF : evPath (pathPsi m c K ((i : ℚ) / (m * N))) F ≠ 0) :
    ordPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) F =
        ordPath m c K ((i : ℚ) / (m * N)) F -
          (rootMultiplicity (cstar c N i) (lcPath m c K ((i : ℚ) / (m * N)) F) : ℚ) *
            (((i + 1 : ℕ) : ℚ) / (m * N) - (i : ℚ) / (m * N)) ∧
      rootMultiplicity (cstar c N i) (lcPath m c K ((i : ℚ) / (m * N)) F) =
        (lcPath m c K (((i + 1 : ℕ) : ℚ) / (m * N)) F).natDegree := by
  have hk0 : i / N < K := (Nat.div_lt_iff_lt_mul hN).mpr hi
  have ht : i % N < N := Nat.mod_lt i hN
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hi' : (i : ℚ) = N * ((i / N : ℕ) : ℚ) + ((i % N : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod i N).symm
  have hβm : (i : ℚ) / (m * N) * m = ((i / N : ℕ) : ℚ) + ((i % N : ℕ) : ℚ) / N := by
    rw [hi']; field_simp; try ring
  have hβ'm : ((i + 1 : ℕ) : ℚ) / (m * N) * m =
      ((i / N : ℕ) : ℚ) + (((i % N : ℕ) : ℚ) + 1) / N := by
    push_cast; rw [hi']; field_simp; try ring
  have hββ' : (i : ℚ) / (m * N) < ((i + 1 : ℕ) : ℚ) / (m * N) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    exact_mod_cast Nat.lt_succ_self i
  set π := piB m c (i / N) with hπ
  set β := (i : ℚ) / (m * N) with hβ
  set β' := ((i + 1 : ℕ) : ℚ) / (m * N) with hβ'
  have hψ' : pathPsi m c K β' = iota π + AddMonoidAlgebra.single (1 - β') (X - Polynomial.C 0) :=
    pathPsi_mid c hk0 (by positivity)
      (by rw [div_le_one hNq]; exact_mod_cast ht) hβ'm
  have hψ : pathPsi m c K β =
      iota π + AddMonoidAlgebra.single (1 - β) (X - Polynomial.C (cstar c N i)) := by
    unfold cstar
    by_cases ht0 : i % N = 0
    · rw [ite_eq_left ht0]
      apply pathPsi_left hm c hk0
      rw [hβm, ht0]; simp
    · rw [ite_eq_right ht0]
      have htpos : (0 : ℚ) < ((i % N : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      exact pathPsi_mid c hk0 (div_pos htpos hNq)
        (by rw [div_le_one hNq]; exact_mod_cast ht.le) hβm
  set T := taylorPath π F with hT
  have e1 : evPath (pathPsi m c K β) F = topSum T.support T.coeff (1 - β) (cstar c N i) := by
    rw [hψ, evPath_iota_add, eval₂_iota_single]; rfl
  have e2 : evPath (pathPsi m c K β') F = topSum T.support T.coeff (1 - β') 0 := by
    rw [hψ', evPath_iota_add, eval₂_iota_single]; rfl
  have hS : T.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hF
    rw [e1, topSum, h, Finset.sum_empty]
  have hb : ∀ j ∈ T.support, T.coeff j ≠ 0 := fun j hj => Polynomial.mem_support_iff.mp hj
  have hcross : ∀ j ∈ T.support, ∀ j' ∈ T.support, j ≠ j' → ∀ α : ℚ, β < α → α < β' →
      deg0 (T.coeff j) + j * (1 - α) ≠ deg0 (T.coeff j') + j' * (1 - α) := by
    intro j hj j' hj' hne α h1 h2 heq
    obtain ⟨z, hz⟩ := hden (i / N) hk0 α (mem_crossings hj hj' hne heq)
    exact no_grid_point hm hN hz h1 h2
  have := topSum_piece T.support hS T.coeff hb hββ' (cstar c N i) hcross
  simp only [ordPath, lcPath, e1, e2]
  exact this

end Path
end RationalFibre
