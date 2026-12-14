import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTResult
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BDData
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Boundary
open Debit
variable {x p q d n : ℕ}

def row (x d : ℕ) := (Icc 1 x).filter fun q =>
  q.Prime ∧ d*q ∈ rough x ∧ ∀ p ∈ (d*q).primeFactors, p ≤ q

lemma factor_prime (hd : 0 < d) (hq : q.Prime) :
    (d*q).primeFactors = insert q d.primeFactors := by
  rw [Nat.primeFactors_mul hd.ne' hq.ne_zero,hq.primeFactors,union_comm,singleton_union]

lemma entry (hd : 0 < d) (hq : q ∈ row x d) :
    q.Prime ∧ x/2 < d*q ∧ d*q ≤ x ∧ ν ≤ t x q ∧
    ∀ p ∈ d.primeFactors, ν ≤ t x p ∧ p ≤ q := by
  obtain ⟨_,hp,hr,hh⟩ := mem_filter.mp hq
  obtain ⟨hi,hu⟩ := mem_filter.mp hr
  rw [factor_prime hd hp] at hu hh
  exact ⟨hp,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hu q (mem_insert_self ..),
    fun p h => ⟨hu p (mem_insert_of_mem h),hh p (mem_insert_of_mem h)⟩⟩

theorem rows_sum (hc : ∀ n ∈ rough x, Context x n) (f : ℕ → ℝ) :
    ∑ n ∈ rough x, f n = ∑ d ∈ Icc 1 x, ∑ q ∈ row x d, f (d*q) := by
  rw [sum_sigma']
  symm
  apply sum_bij (fun z _ => z.1*z.2)
  · exact fun z hz => (mem_filter.mp (mem_sigma.mp hz).2).2.2.1
  · rintro ⟨d,q⟩ ha ⟨e,r⟩ hb he
    obtain ⟨hd,hq⟩ := mem_sigma.mp ha
    obtain ⟨he',hr⟩ := mem_sigma.mp hb
    change d*q = e*r at he
    obtain ⟨_,h₁,_,h₂⟩ := mem_filter.mp hq
    obtain ⟨_,h₃,_,h₄⟩ := mem_filter.mp hr
    have hp : q ∈ (d*q).primeFactors := by
      rw [factor_prime (mem_Icc.mp hd).1 h₁]
      exact mem_insert_self ..
    have ht : r ∈ (e*r).primeFactors := by
      rw [factor_prime (mem_Icc.mp he').1 h₃]
      exact mem_insert_self ..
    have eq : q = r := le_antisymm (h₄ q (he ▸ hp)) (h₂ r (he.symm ▸ ht))
    subst r
    have := Nat.eq_of_mul_eq_mul_right h₁.pos he
    subst e
    rfl
  · intro n hn
    have h := hc n hn
    have hne : n.primeFactors.Nonempty := nonempty_iff_ne_empty.mpr
      (fun he => by have := h.hn; have ht := Nat.primeFactors_eq_empty.mp he;omega)
    let p := n.primeFactors.max' hne
    have hp : p ∈ n.primeFactors := max'_mem _ _
    obtain ⟨hp',⟨d,hd⟩,hn'⟩ := Nat.mem_primeFactors.mp hp
    have hd' : 0 < d := Nat.pos_of_ne_zero (fun he => hn' (by rw [hd,he,mul_zero]))
    have hu := (mem_Ioc.mp (mem_filter.mp hn).1).2
    have he : d*p = n := (mul_comm ..).trans hd.symm
    refine ⟨⟨d,p⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd',?_⟩,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp'.one_le,?_⟩,hp',he.symm ▸ hn,?_⟩⟩,he⟩
    · exact (Nat.le_mul_of_pos_right d hp'.pos).trans (he.le.trans hu)
    · exact (Nat.le_mul_of_pos_left p hd').trans (he.le.trans hu)
    · change ∀ q ∈ (d*p).primeFactors, q ≤ p
      rw [he]
      exact fun q hq => le_max' _ q hq
  · exact fun _ _ => rfl

lemma row_convex (hx : 2 ≤ x) (hd : 0 < d)
    {l r : ℕ} (hl : l ∈ row x d) (hr : r ∈ row x d)
    (hp : p.Prime) (h₁ : l ≤ p) (h₂ : p ≤ r) : p ∈ row x d := by
  obtain ⟨hl',hi,_,ht,hu⟩ := entry hd hl
  have hL := hi.trans_le (Nat.mul_le_mul_left d h₁)
  have hU := (Nat.mul_le_mul_left d h₂).trans (entry hd hr).2.2.1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_mul_of_pos_left p hd).trans hU⟩,
    hp,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hL,hU⟩,?_⟩,?_⟩
  · rw [factor_prime hd hp,forall_mem_insert]
    exact ⟨ht.trans (t_mono hx hl'.pos h₁),fun q h => (hu q h).1⟩
  · rw [factor_prime hd hp,forall_mem_insert]
    exact ⟨le_rfl,fun q h => (hu q h).2.trans h₁⟩

lemma row_count (hx : 2 ≤ x) (hd : 0 < d) (hq : q ∈ row x d) :
    d.primeFactors.card ≤ 6 := by
  obtain ⟨hp,_,hle,_,hh⟩ := entry hd hq
  have h₁ := t_mono hx (factor_pos (Subset.refl d.primeFactors))
    ((Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)).trans
      ((Nat.le_mul_of_pos_right d hp.pos).trans hle))
  rw [t_prod x (Subset.refl d.primeFactors),
    show t x x = 1 from div_self (Real.log_pos (by exact_mod_cast hx)).ne'] at h₁
  have h₂ : (∑ _p ∈ d.primeFactors, ν) ≤ 1 := (sum_le_sum fun p h => (hh p h).1).trans h₁
  rw [sum_const,nsmul_eq_mul,ν] at h₂
  by_contra! h
  have h₃ : (7:ℝ) ≤ d.primeFactors.card := by exact_mod_cast h
  linarith

end Boundary
end
