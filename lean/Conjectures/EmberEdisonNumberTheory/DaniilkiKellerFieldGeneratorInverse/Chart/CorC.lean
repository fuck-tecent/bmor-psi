import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Chart.LemmaC
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Path.KAlg
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Chart/CorC.lean
-/

open Polynomial

namespace RationalFibre.Chart

open RationalFibre.Path (PathRing evPath chartPsi)

universe u

variable {k : Type u} [Field k]

 

 
abbrev LaurentZ (k : Type u) [Field k] := AddMonoidAlgebra (Polynomial k) ℤ

 
noncomputable def chartPhi (m : ℕ) (c : ℕ → k) (K : ℕ) : Poly2 k →ₐ[k] LaurentZ k :=
  MvPolynomial.aeval ![AddMonoidAlgebra.single (m : ℤ) 1,
    ∑ i ∈ Finset.range K, AddMonoidAlgebra.single ((m : ℤ) - i) (C (c i)) +
      AddMonoidAlgebra.single ((m : ℤ) - K) X]

 
noncomputable def divHom (m : ℕ) : ℤ →+ ℚ where
  toFun j := (j : ℚ) / m
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem divHom_injective {m : ℕ} (hm : m ≠ 0) : Function.Injective (divHom m) := by
  intro a b h
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [divHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  rw [div_left_inj' hm'] at h
  exact_mod_cast h

 
noncomputable def toPath (m : ℕ) : LaurentZ k →ₐ[k] PathRing k :=
  AddMonoidAlgebra.mapDomainAlgHom k (Polynomial k) (divHom m)

theorem toPath_coeff {m : ℕ} (hm : m ≠ 0) (Θ : LaurentZ k) (j : ℤ) :
    (toPath m Θ).coeff ((j : ℚ) / m) = Θ.coeff j :=
  Finsupp.mapDomain_apply_of_injective (divHom_injective hm) Θ.coeff j

theorem toPath_coeff_of_ne {m : ℕ} (Θ : LaurentZ k) (q : ℚ) (hq : ∀ j : ℤ, (j : ℚ) / m ≠ q) :
    (toPath m Θ).coeff q = 0 :=
  Finsupp.mapDomain_of_notMem_range Θ.coeff q (by rintro ⟨j, rfl⟩; exact hq j rfl)

 
theorem evPath_chartPsi_eq {m : ℕ} (hm : m ≠ 0) (c : ℕ → k) (K : ℕ) :
    evPath (chartPsi m c K) = (toPath m).comp (chartPhi m c K) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hd : ∀ n : ℕ, divHom m ((m : ℤ) - n) = 1 - (n : ℚ) / m := by
    intro n
    simp only [divHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    push_cast
    rw [sub_div, div_self hm']
  have h0 : evPath (chartPsi m c K) (MvPolynomial.X 0) =
      ((toPath m).comp (chartPhi m c K)) (MvPolynomial.X 0) := by
    rw [Path.evPath_X0, AlgHom.comp_apply, chartPhi, MvPolynomial.aeval_X, toPath,
      AddMonoidAlgebra.mapDomainAlgHom_apply]
    simp only [Matrix.cons_val_zero]
    rw [AddMonoidAlgebra.mapDomain_single]
    have h1 : divHom m (m : ℤ) = 1 := by
      simp only [divHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      push_cast
      exact div_self hm'
    rw [h1]
    rfl
  have h1 : evPath (chartPsi m c K) (MvPolynomial.X 1) =
      ((toPath m).comp (chartPhi m c K)) (MvPolynomial.X 1) := by
    rw [Path.evPath_X1, AlgHom.comp_apply, chartPhi, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_sum, toPath,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, hd, chartPsi]
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

 

section Eval

variable {V : ValuationSubring (FunField k)} (D : ChartData V)

 
noncomputable def ChartData.tauPow : Multiplicative ℤ →* D.L' where
  toFun j := D.τ ^ (-(Multiplicative.toAdd j))
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, neg_add]
    exact zpow_add₀ D.unif.ne_zero _ _

 
noncomputable def ChartData.ev : LaurentZ k →+* D.L' :=
  AddMonoidAlgebra.liftNCRingHom (aeval D.ξ).toRingHom D.tauPow (fun _ _ => Commute.all _ _)

theorem ChartData.ev_single (j : ℤ) (θ : k[X]) :
    D.ev (AddMonoidAlgebra.single j θ) = aeval D.ξ θ * D.τ ^ (-j) := by
  unfold ChartData.ev
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem ChartData.ev_eq_sum (Θ : LaurentZ k) :
    D.ev Θ = ∑ j ∈ Θ.coeff.support, aeval D.ξ (Θ.coeff j) * D.τ ^ (-j) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single Θ]
  rw [map_finsuppSum]
  simp only [Finsupp.sum, ChartData.ev_single]

 
theorem ChartData.ev_chartPhi (P : Poly2 k) :
    D.ev (chartPhi D.m D.c D.K P) =
      algebraMap (FunField k) D.L' (algebraMap (Poly2 k) (FunField k) P) := by
  have hτ0 := D.unif.ne_zero
  have hpow : ∀ n : ℕ, D.τ ^ (n : ℤ) * D.τ ^ (-(D.m : ℤ)) = D.τ ^ (-((D.m : ℤ) - n)) := by
    intro n
    rw [← zpow_add₀ hτ0]
    congr 1
    ring
  have hx : algebraMap (FunField k) D.L' (xF k) = D.τ ^ (-(D.m : ℤ)) := by
    rw [eq_inv_of_mul_eq_one_right D.tau_pow, zpow_neg, zpow_natCast]
  have hy : algebraMap (FunField k) D.L' (yF k) =
      (∑ i ∈ Finset.range D.K, algebraMap k D.L' (D.c i) * D.τ ^ i + D.ξ * D.τ ^ D.K) *
        D.τ ^ (-(D.m : ℤ)) := by
    rw [← D.y_eq, mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hτ0), mul_one]
  have h : D.ev.comp (chartPhi D.m D.c D.K).toRingHom =
      (algebraMap (FunField k) D.L').comp (algebraMap (Poly2 k) (FunField k)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have e1 : (chartPhi D.m D.c D.K).toRingHom (MvPolynomial.C r) =
          AddMonoidAlgebra.single 0 (C r) := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        simp [AddMonoidAlgebra.coe_algebraMap]
      rw [RingHom.comp_apply, e1, ChartData.ev_single, aeval_C, neg_zero, zpow_zero, mul_one,
        RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k (Poly2 k) (FunField k),
        ← IsScalarTower.algebraMap_apply k (FunField k) D.L']
    · intro i
      fin_cases i
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chartPhi,
          MvPolynomial.aeval_X, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, ChartData.ev_single,
          map_one, one_mul]
        exact hx.symm
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, chartPhi,
          MvPolynomial.aeval_X, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          map_add, map_sum, ChartData.ev_single, aeval_C, aeval_X]
        change _ = algebraMap (FunField k) D.L' (yF k)
        rw [hy, add_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, ← zpow_natCast, hpow]
        · rw [mul_assoc, ← zpow_natCast, hpow]
  exact RingHom.congr_fun h P

theorem ChartData.const_val (c : k) (hc : c ≠ 0) : D.V'.valuation (algebraMap k D.L' c) = 1 := by
  have := D.xi_transc (C c) (C_ne_zero.mpr hc)
  rwa [aeval_C] at this

theorem ChartData.const_mem (c : k) : algebraMap k D.L' c ∈ D.V'.toSubring :=
  constants_mem D.V' D.const_val c

theorem ChartData.aeval_xi_mem (θ : k[X]) : aeval D.ξ θ ∈ D.V' :=
  aeval_mem_of_mem D.V'.toSubring D.const_mem θ D.xi_mem

 
theorem ChartData.residue_ev (Θ : LaurentZ k) (e : ℤ) (hbdd : ∀ j, e < j → Θ.coeff j = 0) :
    D.V'.valuation (D.τ ^ e * D.ev Θ - aeval D.ξ (Θ.coeff e)) < 1 := by
  classical
  have hτ0 := D.unif.ne_zero
  have hτ1 := D.unif.lt_one
  have hτpos := D.unif.val_pos
  rw [ChartData.ev_eq_sum, Finset.mul_sum]
  have hterm : ∀ j, D.τ ^ e * (aeval D.ξ (Θ.coeff j) * D.τ ^ (-j)) =
      aeval D.ξ (Θ.coeff j) * D.τ ^ (e - j) := by
    intro j
    rw [mul_left_comm, ← zpow_add₀ hτ0, ← sub_eq_add_neg]
  simp only [hterm]
  have hsplit : ∑ j ∈ Θ.coeff.support, aeval D.ξ (Θ.coeff j) * D.τ ^ (e - j) - aeval D.ξ (Θ.coeff e) =
      ∑ j ∈ Θ.coeff.support.erase e, aeval D.ξ (Θ.coeff j) * D.τ ^ (e - j) := by
    by_cases he : e ∈ Θ.coeff.support
    · rw [← Finset.add_sum_erase _ _ he, sub_self, zpow_zero, mul_one, add_sub_cancel_left]
    · rw [Finset.erase_eq_of_notMem he, Finsupp.notMem_support_iff.mp he, map_zero, sub_zero]
  rw [hsplit]
  apply Valuation.map_sum_lt _ one_ne_zero
  intro j hj
  have hjs := Finset.mem_of_mem_erase hj
  have hje := Finset.ne_of_mem_erase hj
  have hjle : j < e := by
    rcases lt_trichotomy j e with h | h | h
    · exact h
    · exact absurd h hje
    · exact absurd (hbdd j h) (Finsupp.mem_support_iff.mp hjs)
  rw [map_mul, map_zpow₀, mul_comm]
  calc D.V'.valuation D.τ ^ (e - j) * D.V'.valuation (aeval D.ξ (Θ.coeff j))
        ≤ D.V'.valuation D.τ ^ (e - j) * 1 :=
          mul_le_mul_right ((D.V'.valuation_le_one_iff _).mpr (D.aeval_xi_mem _)) _
    _ < 1 := by rw [mul_one]; exact zpow_lt_one₀ hτpos hτ1 (by omega)

 
theorem ChartData.val_ev (Θ : LaurentZ k) (e : ℤ) (hbdd : ∀ j, e < j → Θ.coeff j = 0)
    (he : Θ.coeff e ≠ 0) : D.ev Θ ≠ 0 ∧ D.unif.ord (D.ev Θ) = -e := by
  have h1 := D.residue_ev Θ e hbdd
  have h2 : D.V'.valuation (aeval D.ξ (Θ.coeff e)) = 1 := D.xi_transc _ he
  have h3 : D.V'.valuation (D.τ ^ e * D.ev Θ) = 1 := by
    have hsum : D.τ ^ e * D.ev Θ =
        (D.τ ^ e * D.ev Θ - aeval D.ξ (Θ.coeff e)) + aeval D.ξ (Θ.coeff e) := by ring
    rw [hsum, Valuation.map_add_eq_of_lt_right _ (h2 ▸ h1), h2]
  have hne : D.ev Θ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, map_zero] at h3
    exact zero_ne_one h3
  refine ⟨hne, ?_⟩
  have hτe : D.τ ^ e ≠ 0 := zpow_ne_zero _ D.unif.ne_zero
  have := (D.unif.val_eq_one_iff (mul_ne_zero hτe hne)).mp h3
  rw [D.unif.ord_mul hτe hne, D.unif.ord_zpow] at this
  omega

 
theorem xF_ne_zero : xF k ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero (R := k) (0 : Fin 2)
    ((IsFractionRing.injective (Poly2 k) (FunField k)) (h.trans (map_zero _).symm))

 
theorem ChartData.ord_pi : D.unif.ord (algebraMap (FunField k) D.L' D.π) = 1 := by
  have hπ0 : algebraMap (FunField k) D.L' D.π ≠ 0 := (RationalFibre.hom_apply_ne_zero _).mpr D.unifV.ne_zero
  have hιx0 : algebraMap (FunField k) D.L' (xF k) ≠ 0 := (RationalFibre.hom_apply_ne_zero _).mpr xF_ne_zero
  have hv := val'_eq_zpow D.liesOver D.unifV (xF_ne_zero (k := k))
  have h1 : D.unif.ord (algebraMap (FunField k) D.L' (xF k)) =
      D.unif.ord (algebraMap (FunField k) D.L' D.π) * D.unifV.ord (xF k) := by
    apply D.unif.ord_eq_of_val hιx0
    rw [hv, D.unif.val_eq hπ0, ← zpow_mul]
  have h2 : D.unif.ord (D.τ ^ D.m * algebraMap (FunField k) D.L' (xF k)) = 0 := by
    rw [D.tau_pow, D.unif.ord_one]
  rw [D.unif.ord_mul (pow_ne_zero _ D.unif.ne_zero) hιx0, ← zpow_natCast, D.unif.ord_zpow, h1,
    D.ord_x] at h2
  have hm := D.one_le_m
  have h3 : (D.m : ℤ) * (1 - D.unif.ord (algebraMap (FunField k) D.L' D.π)) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · omega
  · omega

 
theorem ChartData.ord_map {a : FunField k} (ha : a ≠ 0) :
    D.unif.ord (algebraMap (FunField k) D.L' a) = D.unifV.ord a := by
  have hπ0 : algebraMap (FunField k) D.L' D.π ≠ 0 := (RationalFibre.hom_apply_ne_zero _).mpr D.unifV.ne_zero
  apply D.unif.ord_eq_of_val ((RationalFibre.hom_apply_ne_zero _).mpr ha)
  rw [val'_eq_zpow D.liesOver D.unifV ha, D.unif.val_eq hπ0, D.ord_pi, zpow_one]

end Eval

 

section CorC

variable {V : ValuationSubring (FunField k)} (D : ChartData V)

theorem ChartData.evPath_eq (P : Poly2 k) :
    evPath (chartPsi D.m D.c D.K) P = toPath D.m (chartPhi D.m D.c D.K P) := by
  rw [evPath_chartPsi_eq (by have := D.one_le_m; omega)]
  rfl

theorem ChartData.bdd_iff (P : Poly2 k) (e : ℤ) :
    Path.Bdd (evPath (chartPsi D.m D.c D.K) P) ((e : ℚ) / D.m) ↔
      ∀ j, e < j → (chartPhi D.m D.c D.K P).coeff j = 0 := by
  have hm : D.m ≠ 0 := by have := D.one_le_m; omega
  have hm' : (0 : ℚ) < D.m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [D.evPath_eq]
  constructor
  · intro h j hj
    rw [← toPath_coeff hm]
    apply h
    exact div_lt_div_of_pos_right (by exact_mod_cast hj) hm'
  · intro h q hq
    by_cases hr : ∃ j : ℤ, (j : ℚ) / D.m = q
    · obtain ⟨j, rfl⟩ := hr
      rw [toPath_coeff hm]
      apply h
      have := (div_lt_div_iff_of_pos_right hm').mp hq
      exact_mod_cast this
    · push Not at hr
      exact toPath_coeff_of_ne _ q hr



 
theorem ChartData.corC_residue (P : Poly2 k) (e : ℤ)
    (hbdd : Path.Bdd (evPath (chartPsi D.m D.c D.K) P) ((e : ℚ) / D.m)) :
    D.V'.valuation (D.τ ^ e * algebraMap (FunField k) D.L' (algebraMap (Poly2 k) (FunField k) P) -
      aeval D.ξ ((evPath (chartPsi D.m D.c D.K) P).coeff ((e : ℚ) / D.m))) < 1 := by
  have hm : D.m ≠ 0 := by have := D.one_le_m; omega
  rw [← D.ev_chartPhi, D.evPath_eq, toPath_coeff hm]
  exact D.residue_ev _ e ((D.bdd_iff P e).mp hbdd)

 
theorem ChartData.corC_ord (P : Poly2 k) (hP : P ≠ 0) :
    evPath (chartPsi D.m D.c D.K) P ≠ 0 ∧
      (D.unifV.ord (algebraMap (Poly2 k) (FunField k) P) : ℚ) =
        -(D.m * Path.degX (evPath (chartPsi D.m D.c D.K) P)) := by
  classical
  have hm : D.m ≠ 0 := by have := D.one_le_m; omega
  have hm' : (D.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hP' : algebraMap (Poly2 k) (FunField k) P ≠ 0 := fun h =>
    hP ((IsFractionRing.injective (Poly2 k) (FunField k)) (h.trans (map_zero _).symm))
  set Θ := chartPhi D.m D.c D.K P
  have hΘ : Θ ≠ 0 := by
    intro h0
    have := D.ev_chartPhi P
    rw [← show Θ = chartPhi D.m D.c D.K P from rfl, h0, map_zero] at this
    exact ((RationalFibre.hom_apply_ne_zero _).mpr hP') this.symm
  have hne : Θ.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; apply hΘ; exact AddMonoidAlgebra.coeff_injective (h.trans rfl)
  set e := Θ.coeff.support.max' hne
  have he : Θ.coeff e ≠ 0 := Finsupp.mem_support_iff.mp (Θ.coeff.support.max'_mem hne)
  have hbdd : ∀ j, e < j → Θ.coeff j = 0 := by
    intro j hj
    by_contra h
    exact absurd (Θ.coeff.support.le_max' j (Finsupp.mem_support_iff.mpr h)) (not_le.mpr hj)
  obtain ⟨-, hord⟩ := D.val_ev Θ e hbdd he
  rw [D.ev_chartPhi, D.ord_map hP'] at hord
  have hbddP : Path.Bdd (evPath (chartPsi D.m D.c D.K) P) ((e : ℚ) / D.m) := (D.bdd_iff P e).mpr hbdd
  have hcoe : (evPath (chartPsi D.m D.c D.K) P).coeff ((e : ℚ) / D.m) ≠ 0 := by
    rw [D.evPath_eq, toPath_coeff hm]; exact he
  have hdeg := Path.degX_eq_of hbddP hcoe
  refine ⟨fun h0 => hcoe (by rw [h0]; rfl), ?_⟩
  rw [hdeg, hord]
  field_simp
  push_cast
  ring

 
theorem ChartData.corC_mem (P : Poly2 k) :
    algebraMap (Poly2 k) (FunField k) P ∈ V ↔
      ∀ e : ℚ, 0 < e → (evPath (chartPsi D.m D.c D.K) P).coeff e = 0 := by
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, V.zero_mem, true_iff]
    intro e _
    rfl
  obtain ⟨hne, hord⟩ := D.corC_ord P hP
  have hP' : algebraMap (Poly2 k) (FunField k) P ≠ 0 := fun h =>
    hP ((IsFractionRing.injective (Poly2 k) (FunField k)) (h.trans (map_zero _).symm))
  have hm' : (0 : ℚ) < D.m := by exact_mod_cast D.one_le_m
  rw [D.unifV.mem_iff hP']
  constructor
  · intro h0 e he
    have h1 : (0 : ℚ) ≤ D.unifV.ord (algebraMap (Poly2 k) (FunField k) P) := by exact_mod_cast h0
    rw [hord] at h1
    have h2 : Path.degX (evPath (chartPsi D.m D.c D.K) P) ≤ 0 := by nlinarith
    exact Path.bdd_degX _ e (lt_of_le_of_lt h2 he)
  · intro h
    have h2 : Path.degX (evPath (chartPsi D.m D.c D.K) P) ≤ 0 :=
      Path.Bdd.le_of_mem h (Path.degX_mem_support hne)
    have h1 : (0 : ℚ) ≤ D.unifV.ord (algebraMap (Poly2 k) (FunField k) P) := by rw [hord]; nlinarith
    exact_mod_cast h1


 
theorem ChartData.corC_residue_zero (P : Poly2 k) (hPV : algebraMap (Poly2 k) (FunField k) P ∈ V) :
    D.V'.valuation (algebraMap (FunField k) D.L' (algebraMap (Poly2 k) (FunField k) P) -
      aeval D.ξ ((evPath (chartPsi D.m D.c D.K) P).coeff 0)) < 1 := by
  have h := D.corC_residue P 0 (by rw [Int.cast_zero, zero_div]; exact (D.corC_mem P).mp hPV)
  rwa [zpow_zero, one_mul, Int.cast_zero, zero_div] at h

end CorC

 

 
theorem lemmaC_residue [IsAlgClosed k] [CharZero k] (V : ValuationSubring (FunField k))
    (hk : ∀ c : k, algebraMap k (FunField k) c ∈ V)
    (hnot : letI := (residueMap V hk).toAlgebra; ¬ Algebra.IsAlgebraic k (IsLocalRing.ResidueField V))
    (hx : xF k ∉ V) (hyx : yF k / xF k ∈ V) : Nonempty (ChartData V) := by
  obtain ⟨z, hz⟩ := exists_transc_of_not_isAlgebraic V hk hnot
  exact lemmaC V hz hx hyx

 
theorem transcendental_of_ne_algebraMap {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] {p : A} (hp : ∀ a : K, p ≠ algebraMap K A a) : Transcendental K p := by
  rintro ⟨q, hq0, hq⟩
  obtain ⟨d, hd⟩ : ∃ d, q.natDegree = d := ⟨_, rfl⟩
  induction d generalizing q with
  | zero =>
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; apply hq0; rw [eq_C_of_natDegree_eq_zero hd, hc, C_0]
    rw [eq_C_of_natDegree_eq_zero hd, aeval_C] at hq
    exact hc ((algebraMap K A).injective (hq.trans (map_zero _).symm))
  | succ d ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by
      rw [degree_eq_natDegree hq0, hd]; exact_mod_cast Nat.succ_ne_zero d)
    have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
    have h10 : q /ₘ (X - C r) ≠ 0 := by
      intro h1; rw [h1, mul_zero] at hfac; exact hq0 hfac.symm
    rw [← hfac, map_mul, map_sub, aeval_X, aeval_C] at hq
    rcases mul_eq_zero.mp hq with h | h
    · exact hp r (sub_eq_zero.mp h)
    · exact ih _ h10 h (by rw [natDegree_divByMonic _ (monic_X_sub_C r), hd, natDegree_X_sub_C]; rfl)

 
theorem transcendental_of_ne_C [IsAlgClosed k] {F : Poly2 k} (hF : ∀ a : k, F ≠ MvPolynomial.C a) :
    Transcendental k (algebraMap (Poly2 k) (FunField k) F) := by
  apply transcendental_of_ne_algebraMap
  intro a h
  apply hF a
  apply IsFractionRing.injective (Poly2 k) (FunField k)
  rw [h, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

 
theorem hz_of_baseField [IsAlgClosed k] (V : ValuationSubring (FunField k)) {F : Poly2 k}
    (hF : ∀ a : k, F ≠ MvPolynomial.C a) (hV : ∀ w ∈ baseField F, w ∈ V) :
    ∀ h : k[X], h ≠ 0 → V.valuation (aeval (algebraMap (Poly2 k) (FunField k) F) h) = 1 :=
  val_aeval_eq_one_of_adjoin V (transcendental_of_ne_C hF) (fun w hw => hV w hw)

 
theorem lemmaC_of_baseField [IsAlgClosed k] [CharZero k] (V : ValuationSubring (FunField k))
    {F : Poly2 k} (hF : ∀ a : k, F ≠ MvPolynomial.C a) (hV : ∀ w ∈ baseField F, w ∈ V)
    (hx : xF k ∉ V) (hyx : yF k / xF k ∈ V) : Nonempty (ChartData V) :=
  lemmaC V (hz_of_baseField V hF hV) hx hyx

end RationalFibre.Chart
