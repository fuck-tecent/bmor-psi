import Conjectures.Goldbach.Anon16Fermat5p7.Part031

noncomputable section
namespace Fermat57.Dyadic
open Polynomial IntermediateField
local instance twoI : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[2] L]
variable {A : ℚ_[2][X]} {r x : L}

theorem integral_coeff [Algebra.IsAlgebraic ℚ_[2] L] [IsUltrametricDist L]
    (hm : A.Monic) (hi : Irreducible A)
    (ha : aeval x A = 0) (hx : ‖x‖ ≤ 1) : ∀ i, ‖A.coeff i‖ ≤ 1 := by
  apply (spectralValue_le_one_iff hm).mp
  rw [minpoly.eq_of_irreducible_of_monic hi ha hm]
  change spectralNorm ℚ_[2] L x ≤ 1
  rwa [← NormedAlgebra.norm_eq_spectralNorm ℚ_[2]]

def factor (A : ℚ_[2][X]) (i : ℕ) : ℚ_[2] :=
  (-1)^A.natDegree * A.coeff i * (-5)^i

def term (A : ℚ_[2][X]) (r : L) (i : ℕ) : L :=
  algebraMap ℚ_[2] L (factor A i) * (r^(A.natDegree-i))^2

theorem factor_bound (A : ℚ_[2][X]) (i : ℕ) : ‖factor A i‖ = ‖A.coeff i‖ := by
  simp only [factor, norm_mul, norm_pow, norm_neg, norm_one, norm_five, one_pow, one_mul, mul_one]

theorem term_norm (A : ℚ_[2][X]) (r : L) (i : ℕ) :
    ‖term A r i‖ = ‖A.coeff i‖ * (‖r‖^(A.natDegree-i))^2 := by
  rw [term,norm_mul,norm_algebraMap,norm_one,mul_one,factor_bound,norm_pow,norm_pow]

theorem integral_expansion (A : ℚ_[2][X]) (hn : r ≠ 0) :
    (-1:L)^A.natDegree * aeval ((-5:L)/r^2) A * (r^A.natDegree)^2 =
      ∑ i ∈ Finset.range (A.natDegree+1), term A r i := by
  rw [aeval_def,eval₂_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have he : r^A.natDegree = r^(A.natDegree-i)*r^i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [term,factor,map_mul,map_mul,map_pow,map_pow,map_neg,map_neg,map_one,map_ofNat,
      div_pow,he,show (r^2)^i = (r^i)^2 by rw [← pow_mul,← pow_mul,mul_comm]]
  field_simp

variable [IsUltrametricDist L]

theorem integral_approx (hr : 5*r^7=2) (hc : ∀ i, ‖A.coeff i‖ ≤ 1) :
    Approx ℚ_[2]⟮r⟯ ((-1:L)^A.natDegree * aeval ((-5:L)/r^2) A * (r^A.natDegree)^2) := by
  obtain ⟨hn,_,hs⟩ := root_norm hr
  rw [integral_expansion A hn]
  apply Approx.range_sum
  intro i _
  apply Approx.mul (Approx.coeff _ _ (by rw [factor_bound]; exact hc i))
  exact Approx.sq (pow_mem (mem_adjoin_simple_self _ _) _) (by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs.le)

theorem integral_unit (hr : 5*r^7=2) (hm : A.Monic) (hc : ∀ i, ‖A.coeff i‖ ≤ 1) :
    ‖(-1:L)^A.natDegree * aeval ((-5:L)/r^2) A * (r^A.natDegree)^2‖ = 1 := by
  obtain ⟨hn,_,hs⟩ := root_norm hr
  rw [integral_expansion A hn,Finset.sum_range_succ,add_comm]
  have htop : ‖term A r A.natDegree‖ = 1 := by
    rw [term_norm,hm.coeff_natDegree,norm_one,Nat.sub_self,pow_zero,one_pow,one_mul]
  apply Eq.trans _ htop
  apply dominant
  rw [htop]
  refine lt_of_le_of_lt ?_ hs
  by_cases hd : A.natDegree = 0
  · simp [hd]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (Finset.nonempty_range_iff.mpr hd)
  intro i hi
  rw [term_norm, ← pow_mul]
  have he : 1 ≤ (A.natDegree-i)*2 := by have := Finset.mem_range.mp hi; omega
  exact (mul_le_of_le_one_left (by positivity) (hc i)).trans
    ((pow_le_pow_of_le_one (norm_nonneg _) hs.le he).trans_eq (pow_one _))

theorem integral_near (hr : 5*r^7=2) (hm : A.Monic) (hc : ∀ i, ‖A.coeff i‖ ≤ 1) :
    Near ℚ_[2]⟮r⟯ ((-1:L)^A.natDegree * aeval ((-5:L)/r^2) A) := by
  obtain ⟨z,hz,hn,h⟩ := (integral_approx hr hc).near (integral_unit hr hm hc)
  have hnr := (root_norm hr).1
  refine ⟨z / r^A.natDegree, div_mem hz (pow_mem (mem_adjoin_simple_self _ _) _),
    div_ne_zero hn (pow_ne_zero _ hnr), ?_⟩
  rw [div_pow,div_div_eq_mul_div]
  exact h

end Fermat57.Dyadic
