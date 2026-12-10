import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergDensity
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.UniformBrun
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.UniformEuler

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

noncomputable def smallNormalizer (w : ℝ) : ℝ := ∏ p ∈ primesTo w, (1-1/(p:ℝ))⁻¹

theorem small_normalizer_bound : ∃ B : ℝ, 0 < B ∧ ∀ w : ℝ, 2 ≤ w →
    0 < smallNormalizer w ∧ smallNormalizer w ≤ B*Real.log w := by
  obtain ⟨A,_,hm⟩ := sum_prime_inv_pred_le
  refine ⟨Real.exp A,Real.exp_pos _,?_⟩
  intro w hw
  have hk (p : ℕ) (hp : p ∈ primesTo w) : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  have hpos (p : ℕ) (hp : p ∈ primesTo w) : 0 < 1-1/(p:ℝ) := by
    have h := hk p hp
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p:ℝ))).mpr h)
  refine ⟨prod_pos (fun p hp => inv_pos.mpr (hpos p hp)),?_⟩
  have hs : ∑ p ∈ primesTo w, 1/((p:ℝ)-1) ≤ Real.log (Real.log w)+A := by
    convert hm w hw using 2
    apply Finset.ext
    intro p
    change p ∈ (Ioc 0 ⌊w⌋₊).filter Nat.Prime ↔ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime
    simp only [mem_filter,mem_Ioc,mem_Icc]; rfl
  calc smallNormalizer w ≤ ∏ p ∈ primesTo w, Real.exp (1/((p:ℝ)-1)) := by
          apply prod_le_prod₀ (fun p hp => (inv_pos.mpr (hpos p hp)).le)
          intro p hp
          have h := hk p hp
          have he : (1-1/(p:ℝ))⁻¹ = 1/((p:ℝ)-1)+1 := by field_simp; ring
          rw [he]; exact Real.add_one_le_exp _
       _ = Real.exp (∑ p ∈ primesTo w, 1/((p:ℝ)-1)) := (Real.exp_sum _ _).symm
       _ ≤ Real.exp (Real.log (Real.log w)+A) := Real.exp_le_exp.mpr hs
       _ = _ := by rw [Real.exp_add,Real.exp_log (Real.log_pos (by linarith : 1 < w)),mul_comm]

theorem coprime_roots_le {r p : ℕ} (hp : p.Prime) (N : ℤ) (a : Fin r → ℕ)
    (hcop : ∀ i, (a i).Coprime N.natAbs) : (roots N a p).card ≤ r := by
  classical
  by_cases hN : (p : ℤ) ∣ N
  · have hpn := Int.ofNat_dvd_left.mp hN
    have hzero : roots N a p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      simp only [roots,mem_filter] at hu
      obtain ⟨_,hcopu,hroot⟩ := hu
      have hpp := Nat.prime_iff_prime_int.mp hp
      have hprod := Int.dvd_iff_emod_eq_zero.mpr hroot
      obtain ⟨i,_,hi⟩ := (hpp.dvd_finsetProd_iff _).mp hprod
      have hd := (Int.dvd_sub hi hN)
      rw [add_sub_cancel_right] at hd
      rcases hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp (by push_cast; exact hd)) with ha | hpu
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,ha,hpn⟩) (hcop i)
      · exact (hp.coprime_iff_not_dvd.mp hcopu.symm) hpu
    simp [hzero]
  · exact root_count_le hp N a hN

theorem normalized_prefix (r : ℕ) (N : ℤ) (a : Fin r → ℕ) (w : ℝ) :
    (∏ p ∈ range (⌊w⌋₊+1), tupleFactor N a p) =
      smallNormalizer w ^ r * ∏ p ∈ primesTo w, (1-((roots N a p).card:ℝ)/((p:ℝ)-1)) := by
  have hset : (range (⌊w⌋₊+1)).filter Nat.Prime = primesTo w := by
    ext p; simp only [primesTo,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hw,hp⟩; exact ⟨⟨hp.pos,hw⟩,hp⟩
    · tauto
  unfold tupleFactor
  rw [← prod_filter,hset,prod_mul_distrib,mul_comm]
  congr 1
  unfold smallNormalizer
  rw [← prod_pow]
  apply prod_congr rfl
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  have hpos : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr h.le)
  rw [Real.rpow_neg hpos,Real.rpow_natCast,inv_pow]

theorem prefix_bound (r : ℕ) (N : ℤ) (a : Fin r → ℕ) {w : ℝ} (hw : 2 ≤ w) :
    |∏ p ∈ range (⌊w⌋₊+1), tupleFactor N a p| ≤ smallNormalizer w^r := by
  obtain ⟨_,_,h⟩ := small_normalizer_bound
  rw [normalized_prefix,abs_mul,abs_of_nonneg (pow_nonneg (h w hw).1.le r)]
  apply mul_le_of_le_one_right (pow_nonneg (h w hw).1.le _)
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have hpp : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
  have hsub : roots N a p ⊆ (range p).filter (fun u => p.Coprime u) := by
    intro u hu
    simp only [roots,mem_filter] at hu
    obtain ⟨hu₀,hu₁,_⟩ := hu
    exact mem_filter.mpr ⟨hu₀,hu₁.symm⟩
  have hc := card_le_card hsub
  rw [← Nat.totient_eq_card_coprime, Nat.totient_prime hpr] at hc
  have hc' : ((roots N a p).card:ℝ) ≤ (p:ℝ)-1 := by
    convert (Nat.cast_le.mpr hc : ((roots N a p).card:ℝ) ≤ ((p-1 : ℕ):ℝ)) using 1
    rw [Nat.cast_sub hpr.one_le,Nat.cast_one]
  rw [abs_le]; constructor <;> have hpos := div_nonneg (Nat.cast_nonneg (roots N a p).card : (0:ℝ) ≤ _) (by linarith : 0 ≤ (p:ℝ)-1)
  · have := (div_le_one (by linarith : 0 < (p:ℝ)-1)).mpr hc'; linarith
  · linarith

end KcShiftTuple
