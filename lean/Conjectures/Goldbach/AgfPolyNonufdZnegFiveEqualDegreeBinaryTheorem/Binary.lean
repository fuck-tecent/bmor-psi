import Mathlib
open Polynomial
noncomputable section
namespace SesameQuadratic

variable {R : Type} [CommRing R] [IsDomain R]
def F (n : ℕ) (a p : R) := C a * X^n + C p
def G (n : ℕ) (a p v : R) (r : R[X]) := F n a p + C (p^2*v) * r

omit [IsDomain R] in
lemma high {n : ℕ} (hn : 0 < n) (a p : R) : (F n a p).coeff n = a := by
  simp [F, coeff_C,hn.ne']

lemma small (n : ℕ) (a p : R) : (F n a p).natDegree ≤ n :=
  natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])) (by simp)

lemma grow {n : ℕ} {a p v : R} {r : R[X]} (hn : 0 < n) (ha : a ≠ 0)
    (hp : Prime p) (hc : IsCoprime p a) (hv : a ∣ v)
    (hd : r.natDegree ≤ n) (hl : r.coeff n = 0) :
    (G n a p v r).natDegree = n ∧ Irreducible (G n a p v r) := by
  let g := G n a p v r
  have ht : g.coeff n = a := by
    rw [show g = F n a p + C (p^2*v) * r by rfl, coeff_add,high hn,coeff_C_mul,hl,mul_zero,add_zero]
  have hg : g.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_add_le_of_degree_le (small _ _ _) ((natDegree_C_mul_le _ _).trans hd))
      (by rw [ht]; exact ha)
  have e0 : g.coeff 0 = p + p^2*v*r.coeff 0 := by
    simp only [g,G,F,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right hn.ne, mul_zero, zero_add,coeff_C_zero]
  refine ⟨hg, irreducible_of_eisenstein_criterion (f:=g)
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp) ?_ ?_
    (natDegree_pos_iff_degree_pos.mp (by rwa [hg])) ?_ ?_⟩
  · rw [← coeff_natDegree,hg,ht,Ideal.mem_span_singleton]
    exact fun d => hp.not_isUnit (hc.isUnit_of_dvd d)
  · intro i hi
    have hi' : i < n := by
      have e := hi.trans_le degree_le_natDegree
      rw [hg] at e
      exact_mod_cast e
    rw [Ideal.mem_span_singleton]
    unfold g G F
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right hi'.ne,mul_zero,zero_add,coeff_C_mul]
    exact dvd_add ((C_dvd_iff_dvd_coeff _ _).mp (dvd_refl _) _) (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _) _)
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,e0]
    intro h
    have d := dvd_sub h (show p^2 ∣ p^2*v*r.coeff 0 from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [add_sub_cancel_right, sq] at d
    obtain ⟨u,heu⟩ := d
    apply hp.not_dvd_one
    exact ⟨u, mul_left_cancel₀ hp.ne_zero (by rw [mul_one, ← mul_assoc]; exact heu)⟩
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro x h
    have he := (C_dvd_iff_dvd_coeff _ _).mp h
    have h1 := he n
    rw [ht] at h1
    have h0 := he 0
    rw [e0] at h0
    have dv : x ∣ p^2*v*r.coeff 0 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h1.trans hv) _) _
    exact hc.isUnit_of_dvd' ((dvd_add_left dv).mp h0) h1

lemma binary {n : ℕ} (hn : 0 < n) (f : R[X]) (hf : f.natDegree ≤ n)
    (parameters : ∃ a c p q : R, a+c = f.coeff n ∧ IsUnit a ∧ Prime p ∧ Prime q ∧
      IsCoprime p c ∧ IsCoprime q c ∧ IsCoprime p q) :
    ∃ g h : R[X], g.natDegree = n ∧ h.natDegree = n ∧
      Irreducible g ∧ Irreducible h ∧ g+h = f := by
  obtain ⟨a,c,p,q,e,ha,hp,hq,hpc,hqc,hpq⟩ := parameters
  have hc : c ≠ 0 := by
    intro he; exact hq.not_isUnit (hqc.isUnit_of_dvd (he ▸ dvd_zero q))
  have hpa : IsCoprime p a := (show IsCoprime p 1 from ⟨0,1,by simp⟩).of_isCoprime_of_dvd_right ha.dvd
  obtain ⟨u,v,huv⟩ : IsCoprime (p^2) (q^2*c) := hpq.pow.mul_right hpc.pow_left
  have eq : p^2*u+q^2*(c*v) = 1 := by linear_combination huv
  let r := f - (F n a p + F n c q)
  have d : r.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le hf
      (natDegree_add_le_of_degree_le (small _ _ _) (small _ _ _)))
  have t : r.coeff n = 0 := by
    unfold r
    rw [coeff_sub,coeff_add,high hn,high hn,e,sub_self]
  obtain ⟨ng,ig⟩ := grow (v:=u) hn ha.ne_zero hp hpa ha.dvd d t
  obtain ⟨nh,ih⟩ := grow hn hc hq hqc (dvd_mul_right _ v) d t
  refine ⟨_,_,ng,nh,ig,ih,?_⟩
  unfold G
  rw [add_add_add_comm,← add_mul,← map_add,eq,map_one,one_mul]
  unfold r
  abel

end SesameQuadratic
