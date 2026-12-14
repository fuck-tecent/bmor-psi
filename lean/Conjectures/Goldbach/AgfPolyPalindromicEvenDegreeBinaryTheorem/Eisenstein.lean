import Mathlib
import Conjectures.Goldbach.AgfPolyPalindromicEvenDegreeBinaryTheorem.Mirror
open Polynomial
noncomputable section
namespace SesameMirror

lemma mirror_irr {k : ℕ} {a p v : ℤ} {R : ℤ[X]} (hk : 1 ≤ k) (ha : a ≠ 0)
    (hp : Prime p) (hc : IsCoprime p a) (hv : a ∣ v) (hn : R.natDegree ≤ 2*k)
    (hl : R.coeff (2*k) = 0) :
    (lift k a p v R).natDegree = 2*k ∧ Irreducible (lift k a p v R) := by
  let g := lift k a p v R
  have ht : g.coeff (2*k) = a := by
    simp only [g, lift, coeff_add, coeff_C_mul,hl,mul_zero, add_zero,lF hk]
  have hg : g.natDegree = 2*k :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_add_le_of_degree_le (nF _ _ _) ((natDegree_C_mul_le _ _).trans hn))
      (by rw [ht]; exact ha)
  have le : g.leadingCoeff = a := by rw [← coeff_natDegree,hg,ht]
  have en : 0 < 2*k := by omega
  have en' : 0 < (taylor 1 g).natDegree := by rw [natDegree_taylor,hg]; exact en
  have el : (taylor 1 g).leadingCoeff = a := by rw [leadingCoeff_taylor,le]
  have e0 : (taylor 1 g).coeff 0 = p + p^2*v*eval 1 R := by
    rw [taylor_coeff_zero]
    simp [g, lift,F,E,zero_pow en.ne']
  refine ⟨hg, (MulEquiv.irreducible_iff (taylorEquiv (1:ℤ))).mp ?_⟩
  change Irreducible (taylor 1 g)
  refine irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    ?_ ?_ (natDegree_pos_iff_degree_pos.mp en') ?_ ?_
  · rw [el,Ideal.mem_span_singleton]; exact fun d => hp.not_unit (hc.isUnit_of_dvd d)
  · intro i hi
    have hi' : i < 2*k := by
      have e := hi.trans_le degree_le_natDegree
      rw [natDegree_taylor,hg] at e
      exact_mod_cast e
    rw [Ideal.mem_span_singleton]
    unfold g lift F E
    rw [map_add,map_add, taylor_mul,taylor_mul,taylor_mul,taylor_pow,taylor_X_sub_C,
      taylor_C,taylor_C,taylor_C, coeff_add, coeff_add,coeff_C_mul,coeff_X_pow,
      ite_eq_right hi'.ne, mul_zero,zero_add,coeff_C_mul,coeff_C_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _) _)
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,e0]
    intro h
    have hd := dvd_sub h (show p^2 ∣ p^2*v*eval 1 R from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [add_sub_cancel_right, sq] at hd
    obtain ⟨u,heu⟩ := hd
    apply hp.not_dvd_one
    exact ⟨u, mul_left_cancel₀ hp.ne_zero (by rw [mul_one, ← mul_assoc]; exact heu)⟩
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hd := (C_dvd_iff_dvd_coeff _ _).mp hr
    have hd1 := hd (taylor 1 g).natDegree
    rw [coeff_natDegree,el] at hd1
    have hd0 := hd 0
    rw [e0] at hd0
    have dv : r ∣ p^2*v*eval 1 R := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hd1.trans hv) _) _
    exact hc.isUnit_of_dvd' ((dvd_add_left dv).mp hd0) hd1
end SesameMirror
