import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.Mertens

namespace KawadaWooley.QuarticWeight
open Finset Filter
noncomputable section

private theorem weight_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    w4 (p^(k+4)) = w4 (p^k)/(p:ℝ) := by
  obtain rfl | h := Nat.eq_zero_or_pos k
  · simpa [Real.rpow_neg (Nat.cast_nonneg p),one_div] using w4_prime_power hp 0 4 (by decide) (by decide)
  · exact prime_fourth_step hp h

private theorem endpoint_step {p : ℕ} (hp : p.Prime) (k : ℕ) (η : ℝ) :
    weightMoment η (4*η+1) (p^(k+4)) = (p:ℝ)⁻¹ * weightMoment η (4*η+1) (p^k) := by
  have hr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [weightMoment,weightMoment,weight_step hp,pow_add,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (w4_nonneg _) hr.le,
    Real.rpow_add hr (4*η) 1,Real.rpow_one]
  simp only [Nat.cast_pow,← Real.rpow_natCast_mul hr.le,Nat.cast_ofNat]
  field_simp

private theorem initial_bound {p j : ℕ} (hp : p.Prime) (η ξ β : ℝ) (hη : 0 ≤ η) (hξ : 0 < ξ)
    (hb₁ : β ≤ ξ/2-η) (hb₂ : β ≤ ξ-3*η) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    weightMoment η ξ (p^j) ≤ 4^ξ*(p:ℝ)^(-β) := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hw := w4_prime_power hp 0 j hj (by omega)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_zero,neg_zero,zero_sub] at hw
  rw [weightMoment,hw,Nat.cast_pow,← Real.rpow_natCast_mul hpR.le]
  split_ifs with hj1
  · subst j
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpR.le _),← Real.rpow_mul hpR.le]
    simp only [Nat.cast_one,one_mul]
    calc
      _ = 4^ξ*(p:ℝ)^(η+(-(1/2))*ξ) := by rw [Real.rpow_add hpR]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) (by positivity)
  · rw [← Real.rpow_mul hpR.le,← Real.rpow_add hpR]
    have hv : (j:ℝ) ≤ 3 := by exact_mod_cast hj'
    apply (Real.rpow_le_rpow_of_exponent_le hp1 (show ↑j*η+(-(1:ℝ))*ξ ≤ -β by
      nlinarith only [hb₂,mul_le_mul_of_nonneg_right hv hη])).trans
    exact le_mul_of_one_le_left (Real.rpow_nonneg hpR.le _) (Real.one_le_rpow (by norm_num) hξ.le)

set_option maxHeartbeats 850000 in
private theorem endpoint_euler {η : ℝ} (hη : 0 ≤ η) (h : 2*η+2 < 4*η+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ range N, weightMoment η (4*η+1) n) ≤ C*Real.log N := by
  let ξ := 4*η+1
  let β := min (ξ/2-η) (ξ-3*η)
  let f := weightMoment η ξ
  have hξ : 0 < ξ := by dsimp [ξ]; linarith
  have hβ : 1 < β := by dsimp [β,ξ]; apply lt_min <;> linarith
  have hzero : f 0 = 0 := by simp [f,weightMoment,w4,Real.zero_rpow hξ.ne']
  have hone : f 1 = 1 := by simp [f,weightMoment]
  have hpos (q : ℕ) : 0 ≤ f q := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (w4_nonneg _) _)
  have hmul {x y : ℕ} (hxy : x.Coprime y) : f (x*y) = f x*f y := by
    dsimp only [f,weightMoment]
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),w4_coprime hxy,
      Real.mul_rpow (w4_nonneg _) (w4_nonneg _)]
    ring
  have hlocal {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => f (p^k)) := by
    rw [← summable_nat_add_iff 1]
    have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^(-(1/4):ℝ))
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    apply (hg.mul_left (2*4^ξ*(p:ℝ)^(-(1:ℝ)))).of_nonneg_of_le (fun k => hpos _)
    exact prime_power_moment_geometric η ξ hη hξ (by norm_num) (by dsimp [ξ]; linarith) (by dsimp [ξ]; linarith) hp
  let D := 6*(4:ℝ)^ξ+2
  let β' := min 2 β
  have hβ' : 1 < β' := lt_min (by norm_num) hβ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hprime {p : ℕ} (hp : p.Prime) : (∑' k : ℕ, f (p^k)) ≤ 1+(p:ℝ)⁻¹ + D*(p:ℝ)^(-β') := by
    let Z := ∑' k : ℕ, f (p^k)
    have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have hb j (hj : 1 ≤ j) (hj' : j ≤ 3) := initial_bound hp η ξ β hη hξ (min_le_left ..) (min_le_right ..) hj hj'
    have hshift (k : ℕ) : f (p^(k+4))=(p:ℝ)⁻¹ * f (p^k) := endpoint_step hp k η
    have hrec := (hlocal hp).sum_add_tsum_nat_add 4
    simp_rw [hshift] at hrec
    rw [tsum_mul_left] at hrec
    change (∑ k ∈ range 4, f (p^k))+(p:ℝ)⁻¹*Z=Z at hrec
    have hinit : ∑ k ∈ range 4, f (p^k) ≤ 1+3*(4^ξ*(p:ℝ)^(-β)) := by
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,pow_zero,hone]
      linarith only [hb 1 (by decide) (by decide),hb 2 (by decide) (by decide),hb 3 (by decide) (by decide)]
    have hg : 0 < 1-(p:ℝ)⁻¹ := by rw [sub_pos,inv_lt_one₀ hpR]; linarith
    have hZ : Z ≤ (1+3*(4^ξ*(p:ℝ)^(-β)))/(1-(p:ℝ)⁻¹) := by
      apply (le_div_iff₀ hg).mpr; linarith only [hrec,hinit]
    have hinv : (1-(p:ℝ)⁻¹)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hg (by norm_num)]
      rw [show (2:ℝ)⁻¹=1/2 by norm_num]
      have hi := inv_anti₀ (by norm_num : (0:ℝ)<2) hp2
      linarith
    have hsmall : 0 ≤ 3*(4^ξ*(p:ℝ)^(-β)) := by positivity
    have hgeom : (1-(p:ℝ)⁻¹)⁻¹ = 1+(p:ℝ)⁻¹ + ((p:ℝ)⁻¹)^2*(1-(p:ℝ)⁻¹)⁻¹ := by
      linear_combination (1+(p:ℝ)⁻¹) * inv_mul_cancel₀ hg.ne'
    have hB : (p:ℝ)^(-β) ≤ (p:ℝ)^(-β') :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right ..))
    have hB2 : ((p:ℝ)⁻¹)^2 ≤ (p:ℝ)^(-β') := by
      rw [show ((p:ℝ)⁻¹)^2 = (p:ℝ)^(-(2:ℝ)) by rw [Real.rpow_neg hpR.le,Real.rpow_two,inv_pow]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left ..))
    apply hZ.trans
    rw [div_eq_mul_inv,add_mul,one_mul]
    nth_rw 1 [hgeom]
    dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left hinv (sq_nonneg ((p:ℝ)⁻¹)),
      mul_le_mul_of_nonneg_left hinv hsmall,hB2,
      mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (4:ℝ)^ξ)]
  have hs := (Real.summable_nat_rpow.mpr (by linarith : -β' < -1)).mul_left D
  obtain ⟨A,hA,hM⟩ := Erdos12Proof.prime_reciprocal_error_bound
  let K := Real.exp (A + ∑' p : ℕ, D*(p:ℝ)^(-β'))
  refine ⟨K,(Real.exp_pos _).le,?_⟩
  intro N hN
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hrec : ∑ p ∈ N.primesBelow, (p:ℝ)⁻¹ ≤ Real.log (Real.log N)+A := by
    apply le_trans (b := Erdos12Proof.primeReciprocalSum (N:ℝ))
    · simp only [Erdos12Proof.primeReciprocalSum,Nat.floor_natCast,one_div]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      have hp' := Nat.mem_primesBelow.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.2.pos,hp'.1.le⟩,hp'.2⟩
    · linarith only [(abs_le.mp (hM N hN')).2]
  obtain ⟨_,he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hone hmul
    (fun hp => by simpa only [Real.norm_of_nonneg (hpos _)] using hlocal hp) N
  have hind := (hasSum_subtype_iff_indicator (s := N.smoothNumbers) (f := f)).mp he
  calc
    _ = ∑ n ∈ range N, N.smoothNumbers.indicator f n := by
      refine sum_congr rfl fun n hn => ?_
      obtain rfl | hpos' := Nat.eq_zero_or_pos n
      · rw [Set.indicator_apply]; split_ifs
        · rfl
        · exact hzero
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hpos' (mem_range.mp hn))]
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p^k) :=
      (hind.summable.sum_le_tsum _ (fun n _ => Set.indicator_nonneg (fun k _ => hpos k) n)).trans_eq hind.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp ((p:ℝ)⁻¹+D*(p:ℝ)^(-β')) := by
      refine prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => hpos _) fun p hp => ?_
      exact (hprime (Nat.prime_of_mem_primesBelow hp)).trans (by linarith only [Real.add_one_le_exp ((p:ℝ)⁻¹+D*(p:ℝ)^(-β'))])
    _ = Real.exp ((∑ p ∈ N.primesBelow, (p:ℝ)⁻¹)+ ∑ p ∈ N.primesBelow, D*(p:ℝ)^(-β')) := by rw [← Real.exp_sum,sum_add_distrib]
    _ ≤ Real.exp ((Real.log (Real.log N)+A) + ∑' p : ℕ, D*(p:ℝ)^(-β')) :=
      Real.exp_le_exp.mpr (add_le_add hrec (hs.sum_le_tsum _ (fun _ _ => mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
    _ = _ := by
      rw [add_assoc,Real.exp_add,Real.exp_log (Real.log_pos (by linarith : (1:ℝ)<N)),mul_comm]

/-- The logarithmic endpoint in (2.4), as used for q w₄(q)^5 in (4.4). -/
theorem weight_moment_endpoint {η : ℝ} (hη : 0 ≤ η) (h : 2*η+2 < 4*η+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ range N, weightMoment η (4*η+1) n) ≤ C*Real.log N :=
  endpoint_euler hη h

end
end KawadaWooley.QuarticWeight
