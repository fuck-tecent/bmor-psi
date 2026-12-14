import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2

/-! The pure upper-half count uses the weighted convolution from the
Perelli–Pintz short-interval development. The local-arc assembly below is
adapted from its `PerelliPintzWeightedMajor.major_estimate` and uses its same tail bound. -/
namespace TruncatedMajor
open MeasureTheory
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs
open PerelliPintzDraft PerelliPintzWindow PerelliPintzTransfer PerelliPintzWeightedMajor
open private PerelliPintzWeighted.convolution PerelliPintzWeighted.trigSum_periodic from Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2
open private PerelliPintzWeightedMajor.vSum_tail PerelliPintzWeightedMajor.majorCoeff_eq_sum
  PerelliPintzWeightedMajor.phase_periodic from Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2.MajorModel
open scoped Classical
noncomputable section

/-- In the upper half, m and k-m are in [1,N] exactly for k-N ≤ m ≤ N. -/
theorem unit_weight_upper (N k : ℕ) (hk : N < k) (hk₂ : k ≤ 2*N) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum N β ^ 2 * ee (-(k : ℝ) * β)) =
      ((2*N+1-k : ℕ) : ℂ) := by
  let I := Finset.Icc 1 N
  let w : ℕ → ℂ := fun m => if m ∈ I then 1 else 0
  have hw : w 0 = 0 := by simp [w,I]
  have hsum (θ : ℝ) : vSum N θ = PerelliPintzWeighted.trigSum w k θ := by
    unfold vSum PerelliPintzWeighted.trigSum
    simp only [w,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    congr 1
    ext n
    simp only [I,Finset.mem_Icc,Finset.mem_filter]
    omega
  simp_rw [hsum]
  have per : Function.Periodic (fun θ : ℝ => PerelliPintzWeighted.trigSum w k θ ^ 2 *
      ee (-(k : ℝ) * θ)) 1 := by
    intro θ
    change PerelliPintzWeighted.trigSum w k (θ+1)^2*ee (-(k:ℝ)*(θ+1)) = _
    have hp := PerelliPintzWeightedMajor.phase_periodic k θ
    change ee (-(k:ℝ)*(θ+1)) = ee (-(k:ℝ)*θ) at hp
    rw [PerelliPintzWeighted.trigSum_periodic w k θ, hp]
  have shift := per.intervalIntegral_add_eq (-1/2:ℝ) 0
  rw [show (-1/2:ℝ)+1=1/2 by norm_num,zero_add] at shift
  rw [shift,PerelliPintzWeighted.convolution w k k le_rfl hw]
  have pair (m : ℕ) : w m*w (k-m) = if m ∈ I ∧ k-m ∈ I then 1 else 0 := by
    by_cases hm : m∈I <;> by_cases hn : k-m∈I <;> simp [w,hm,hn]
  simp_rw [pair]
  rw [← Finset.sum_filter]
  have hI : (Finset.Icc 1 k).filter (fun m : ℕ => m∈I ∧ k-m∈I) = Finset.Icc (k-N) N := by
    ext n
    simp only [Finset.mem_filter,I,Finset.mem_Icc]
    omega
  rw [hI]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  congr 1
  omega

set_option maxHeartbeats 850000 in
/-- Local major-arc estimate with the upper-half triangular coefficient. -/
theorem major_estimate_upper {N Q k : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ)) (hk : N < k) (hk₂ : k ≤ 2*N) {D : ℝ} (hD : 0 ≤ D)
    (happrox : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.Icc (-((Q : ℝ) / N)) ((Q : ℝ) / N),
        ‖primeSum N ((a : ℝ) / q + β) ^ 2 - (coefficient q * vSum N β) ^ 2‖ ≤ D) :
    let δ := (Q : ℝ) / N
    ‖majorCoeff N Q k - ((2*N+1-k : ℕ) : ℂ) * ramSeries Q k‖ ≤
      2 * δ * (Q : ℝ) ^ 2 * D + (1 / δ) * ‖ramSeries Q k‖ := by
  intro δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hδ : 0 < δ := div_pos hQpos hNpos
  have hsmall : 2 * (Q : ℝ) ^ 2 * δ < 1 := by
    dsimp [δ]
    rw [show 2 * (Q : ℝ) ^ 2 * ((Q : ℝ) / N) = (2 * (Q : ℝ) ^ 2 * Q) / N by ring]
    exact (div_lt_one hNpos).2 hdis
  have hδhalf : δ ≤ 1 / 2 := by
    have hpow : 1 ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQreal
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hδ.le]
  let V : ℝ → ℂ := fun β => vSum N β ^ 2 * ee (-(k : ℝ) * β)
  let J : ℂ := ∫ β in (-δ)..δ, V β
  let main : ℕ → ℕ → ℂ := fun q a => coefficient q ^ 2 *
    ee (-(k : ℝ) * ((a : ℝ) / (q : ℝ)))
  let arc : ℕ → ℕ → ℂ := fun q a =>
    ∫ β in (-δ)..δ, primeSum N ((a : ℝ) / q + β) ^ 2 *
      ee (-(k : ℝ) * ((a : ℝ) / q + β))
  have heach : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ‖arc q a - J * main q a‖ ≤ (2 * δ) * D := by
    intro q hq a ha
    let f : ℝ → ℂ := fun β => primeSum N ((a : ℝ) / q + β) ^ 2 *
      ee (-(k : ℝ) * ((a : ℝ) / q + β))
    have hf : Continuous f :=
      (((cont_sharp _).comp (continuous_const.add continuous_id)).pow 2).mul
        ((continuous_ee_mul _).comp (continuous_const.add continuous_id))
    have hV : Continuous V := (continuous_vSum _).pow 2 |>.mul (continuous_ee_mul _)
    have hmodel :
        (fun β => (coefficient q * vSum N β) ^ 2 *
            ee (-(k : ℝ) * ((a : ℝ) / q + β))) = fun β => main q a * V β := by
      funext β
      rw [mul_add, ee_add]
      dsimp [main, V]
      ring
    have herr : ∀ β, f β - main q a * V β =
        (primeSum N ((a : ℝ) / q + β) ^ 2 - (coefficient q * vSum N β) ^ 2) *
          ee (-(k : ℝ) * ((a : ℝ) / q + β)) := by
      intro β
      rw [sub_mul]
      change f β - main q a * V β = f β - _
      rw [congrFun hmodel β]
    have hb : ‖∫ β in (-δ)..δ, f β - main q a * V β‖ ≤ D * |δ - (-δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hβ
      rw [herr, norm_mul, norm_ee, mul_one]
      exact happrox q hq a ha β ⟨hβ.1.le, hβ.2⟩
    have hmodel_cont : Continuous (fun β => main q a * V β) := continuous_const.mul hV
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (hmodel_cont.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hb
    rw [mul_comm J]
    exact hb.trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
  have hsums : ‖majorCoeff N Q k - J * ramSeries Q k‖ ≤ 2 * δ * (Q : ℝ) ^ 2 * D := by
    have hd : ‖majorCoeff N Q k - J * ramSeries Q k‖ =
        ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (arc q a - J * main q a)‖ := by
      rw [PerelliPintzWeightedMajor.majorCoeff_eq_sum hN hQ hdis, ramSeries, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [main]
      ring
    rw [hd]
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (arc q a - J * main q a)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 Q, (Q : ℝ) * (2 * δ * D) := by
        refine Finset.sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (2 * δ) * D :=
            Finset.sum_le_sum fun a ha => heach q hq a ha
          _ ≤ (Q : ℝ) * (2 * δ * D) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast ((Finset.card_filter_le _ _).trans
              (by simpa [Nat.card_Icc] using (Finset.mem_Icc.mp hq).2) :
              ((Finset.Icc 1 q).filter (fun a => a.Coprime q)).card ≤ Q)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
  have htail := PerelliPintzWeightedMajor.vSum_tail N k hδ hδhalf
  rw [unit_weight_upper N k hk hk₂] at htail
  have htail' : ‖J - ((2*N+1-k : ℕ) : ℂ)‖ ≤ 1 / δ := htail
  calc
    _ = ‖(majorCoeff N Q k - J * ramSeries Q k) +
          (J - ((2*N+1-k : ℕ) : ℂ)) * ramSeries Q k‖ := by congr 1; ring
    _ ≤ ‖majorCoeff N Q k - J * ramSeries Q k‖ +
          ‖J - ((2*N+1-k : ℕ) : ℂ)‖ * ‖ramSeries Q k‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ _ := add_le_add hsums (mul_le_mul_of_nonneg_right htail' (norm_nonneg _))


end
end TruncatedMajor

namespace TruncatedMajor

open Filter
open KcOmegaVeryShortAsymptotic.Basic
open PerelliPintzDraft PerelliPintzWeighted
open scoped Classical

noncomputable section

private theorem point_log_ge_one {X : ℕ} (hX : 4 ≤ X) : 1 ≤ Real.log (X : ℝ) := by
  have hX' : (4 : ℝ) ≤ X := by exact_mod_cast hX
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

private theorem point_ramSeries_eq (Q k : ℕ) :
    PerelliPintzWeightedMajor.ramSeries Q k = PerelliPintzArithmetic.ramSeries Q k := by
  simp only [PerelliPintzWeightedMajor.ramSeries, PerelliPintzWeightedMajor.coefficient,
    PerelliPintzArithmetic.ramSeries, PerelliPintzArithmetic.coefficient,
    RamanujanDivisorExpansion.E_eq, ee]

/-- Pointwise estimate for the descending half of the triangular kernel.
The local prime-sum and logarithmic budget calculations adapt the official
`PerelliPintz1993WeightedGoldbachShortIntervalL2.major_analytic` proof. -/
theorem point_bound (A B₀ : ℝ) (hA : 0 < A) (hB : 0 < B₀) (hBA : A ≤ 2 * B₀) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N →
      let Q := Nat.floor (Real.log (N : ℝ) ^ B₀)
      let u := 4 * (N : ℝ) * Real.log (N : ℝ) ^ (-A)
      let v := (N : ℝ) / (Q : ℝ)
      u ^ 2 ≤ 16 * (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-A) ∧
        (v + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-A) ∧
        ∀ k : ℕ, N < k → k ≤ 2 * N →
          ‖majorIntegral N Q k - ((2 * N + 1 - k : ℕ) : ℂ) * PerelliPintzArithmetic.ramSeries Q k‖ ≤
            u + v * ‖PerelliPintzArithmetic.ramSeries Q k‖ := by
  let d := 3 * B₀ + A + 1
  have happrox := PerelliPintzMajor.grh_approx B₀ d hB
  have hsize := PerelliPintzBudget.pp_log_budget (3 * B₀) 1 (1 / 4) (by norm_num) (by norm_num)
  filter_upwards [happrox, hsize] with N hGRH hsize
  intro hX Q u v
  change Real.log (N : ℝ) ^ (3 * B₀) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 : ℝ) at hsize
  let l := Real.log (N : ℝ)
  have hN₀ : 0 < N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hl : 1 ≤ l := point_log_ge_one hX
  have hlpos : 0 < l := by linarith
  have hrp : 1 ≤ l ^ B₀ := Real.one_le_rpow hl hB.le
  have hQ₀ : 1 ≤ Q := Nat.le_floor (by simpa using hrp)
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ₀
  have hQpos : (0 : ℝ) < Q := by linarith
  have hfloor_lo : l ^ B₀ / 2 ≤ (Q : ℝ) := (Nat.div_two_lt_floor hrp).le
  have hfloor_hi : (Q : ℝ) ≤ l ^ B₀ := Nat.floor_le (by positivity)
  have hqpow : (Q : ℝ) ^ 2 * (Q : ℝ) ≤ l ^ (3 * B₀) := by
    refine (mul_le_mul (pow_le_pow_left₀ hQpos.le hfloor_hi 2) hfloor_hi
      hQpos.le (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast (l ^ B₀) 2, ← Real.rpow_mul hlpos.le, ← Real.rpow_add hlpos]
    congr 1
    push_cast
    ring
  have hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ) := by
    rw [Real.rpow_one] at hsize
    linarith only [hsize, hqpow, hN]
  have hQle : (Q : ℝ) ≤ N := by
    have hqq : 1 ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ
    have hmul := mul_le_mul_of_nonneg_right hqq hQpos.le
    nlinarith only [hdis, hmul, hQpos]
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hpowA : l ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith)
  have huA : u ^ 2 ≤ 16 * (N : ℝ) ^ 2 * l ^ (-A) := by
    have hs := mul_le_mul_of_nonneg_left hpowA (Real.rpow_nonneg hlpos.le (-A))
    have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * (N : ℝ) ^ 2 by positivity)
    change (4 * (N : ℝ) * l ^ (-A)) ^ 2 ≤ _
    nlinarith only [hs']
  have hv₀ : 1 ≤ v := (one_le_div hQpos).2 hQle
  have hvB : v + 1 ≤ 4 * (N : ℝ) * l ^ (-B₀) := by
    have hlb : 0 < l ^ B₀ := Real.rpow_pos_of_pos hlpos _
    calc
      _ ≤ 2 * v := by linarith
      _ ≤ 2 * ((N : ℝ) / (l ^ B₀ / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN.le
          (by positivity) hfloor_lo) (by norm_num)
      _ = 4 * (N : ℝ) * l ^ (-B₀) := by
        rw [Real.rpow_neg hlpos.le]
        field_simp
        <;> ring
  have hvA : (v + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 2 * l ^ (-A) := by
    refine (pow_le_pow_left₀ (by linarith) hvB 2).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (l ^ (-B₀)) 2, ← Real.rpow_mul hlpos.le]
    rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith : -B₀ * 2 ≤ -A)) (by positivity)
  refine ⟨huA, hvA, ?_⟩
  intro k hk hk₂
  let err := 2 * (N : ℝ) ^ 2 * l ^ (1 - d)
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hlocal : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.Icc (-((Q : ℝ) / N)) ((Q : ℝ) / N),
        ‖primeSum N ((a : ℝ) / q + β) ^ 2 -
          (PerelliPintzWeightedMajor.coefficient q * PerelliPintzWeightedMajor.vSum N β) ^ 2‖ ≤
            err := by
    intro q hq a ha β hβ
    have hq' := Finset.mem_Icc.mp hq
    have hcop := (Finset.mem_filter.mp ha).2
    let z := primeSum N ((a : ℝ) / q + β)
    let w := PerelliPintzWeightedMajor.coefficient q * PerelliPintzWeightedMajor.vSum N β
    have hz : ‖z‖ ≤ (N : ℝ) * l := PerelliPintzWeightedMajor.norm_primeSum_le _ _
    have hw : ‖w‖ ≤ (N : ℝ) := by
      dsimp [w]
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul
        (PerelliPintzWeightedMajor.norm_coefficient_le_one q hq'.1)
        (PerelliPintzWeightedMajor.norm_vSum_le N β) (norm_nonneg _) (by norm_num)
    have hzw : ‖z - w‖ ≤ (N : ℝ) * l ^ (-d) :=
      hGRH q a hq'.1 hq'.2 hcop β (abs_le.mpr hβ)
    have hsum : ‖z + w‖ ≤ 2 * (N : ℝ) * l := by
      have h := mul_le_mul_of_nonneg_left hl hN.le
      exact (norm_add_le z w).trans (by linarith only [hz, hw, h])
    change ‖z ^ 2 - w ^ 2‖ ≤ err
    rw [show z ^ 2 - w ^ 2 = (z - w) * (z + w) by ring, norm_mul]
    calc
      _ ≤ ((N : ℝ) * l ^ (-d)) * (2 * (N : ℝ) * l) :=
        mul_le_mul hzw hsum (norm_nonneg _) (by positivity)
      _ = err := by
        dsimp only [err]
        rw [show 1 - d = -d + 1 by ring, Real.rpow_add hlpos, Real.rpow_one]
        ring
  have hmain := major_estimate_upper (show 1 ≤ N by omega) hQ₀ hdis hk hk₂ herr hlocal
  have hreplace : 2 * ((Q : ℝ) / N) * (Q : ℝ) ^ 2 * err ≤ u := by
    calc
      _ = 4 * (N : ℝ) * ((Q : ℝ) ^ 2 * (Q : ℝ)) * l ^ (1 - d) := by
        dsimp only [err]
        field_simp
        <;> ring
      _ ≤ 4 * (N : ℝ) * l ^ (3 * B₀) * l ^ (1 - d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by positivity))
          (Real.rpow_nonneg hlpos.le _)
      _ = 4 * (N : ℝ) * l ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hlpos]
        congr 1
        dsimp [d]
        ring
  have hv_eq : 1 / ((Q : ℝ) / N) = v := by simp [v, one_div_div]
  rw [← point_ramSeries_eq]
  exact hmain.trans (add_le_add hreplace (by rw [hv_eq]))

end

end TruncatedMajor

namespace TruncatedMajor
open Filter Finset Real
open PerelliPintzArithmetic PerelliPintzWeighted
open scoped BigOperators Classical Topology
noncomputable section

/-- Both the major-arc denominator cutoff and Euler cutoff use log X. -/
theorem comparison (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ (B : ℝ) (X H : ℕ), 8*A≤B → 4≤X →
      H≤X → (X:ℝ)^(1/3:ℝ) ≤ H →
      let Q := ⌊(log (X:ℝ))^B⌋₊
      (∑ k ∈ window X H, ‖ramSeries Q k - (singular (max 3 Q) k:ℂ)‖^2) ≤
        C*H*(log X)^(-A) := by
  obtain ⟨C,hC,h⟩ := comparison_window
  refine ⟨2*C,by positivity,?_⟩
  intro B X H hB hX hHX hroot Q
  let L := log (X:ℝ)
  have hx : (4:ℝ)≤X := by exact_mod_cast hX
  have hL : 1≤L := by
    have he : exp 1 ≤ (X:ℝ) := by linarith [exp_one_lt_d9]
    simpa [L] using log_le_log (exp_pos 1) he
  have hLp : 0<L := by linarith
  have hb : L^(8*A) ≤ L^B := rpow_le_rpow_of_exponent_le hL hB
  have ht : 1 ≤ L^(8*A) := one_le_rpow hL (by positivity)
  have hQ : 1≤Q := Nat.le_floor (ht.trans hb)
  have hlo : L^(8*A)/2 ≤ (Q:ℝ) :=
    (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ)≤2)).trans
      (Nat.div_two_lt_floor (ht.trans hb)).le
  have hpow : (Q:ℝ)^(-(1/8):ℝ) ≤ 2*L^(-A) := by
    refine (rpow_le_rpow_of_nonpos (by positivity : 0<L^(8*A)/2) hlo (by norm_num : (-(1/8):ℝ)≤0)).trans ?_
    rw [div_rpow (by positivity) (by norm_num : (0:ℝ)≤2), ← rpow_mul hLp.le,
      show 8*A*(-(1/8):ℝ) = -A by ring, rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
    have htwo : (2:ℝ)^(1/8:ℝ) ≤ 2 := by
      simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/8:ℝ)≤1)
    exact (mul_le_mul_of_nonneg_left htwo (by positivity)).trans_eq (mul_comm ..)
  have hw := h X H (max 3 Q) Q (by omega) hHX hroot (le_max_left ..) hQ
  rw [min_eq_right (le_max_right 3 Q)] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hpow (show 0≤C*(H:ℝ) by positivity)).trans_eq (by ring))

/-- Uniform error from replacing the prime exponential sum on each major arc. -/
def PointInput (A B : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, 4≤X →
    let Q := ⌊(log (X:ℝ))^B⌋₊
    ∃ u v : ℝ, u^2 ≤ 16*(X:ℝ)^2*(log X)^(-A) ∧
      (v+1)^2 ≤ 16*(X:ℝ)^2*(log X)^(-A) ∧
      ∀ k : ℕ, X<k → k≤2*X →
        ‖majorIntegral X Q k - ((2*X+1-k:ℕ):ℂ)*ramSeries Q k‖ ≤
          u+v*‖ramSeries Q k‖

private theorem combine (A : ℝ) (X H Q : ℕ) (hH : H≤X)
    (σ : ℕ → ℝ) (r : ℕ → ℂ) (u v c₁ c₂ : ℝ)
    (huA : u^2 ≤ 16*(X:ℝ)^2*(log X)^(-A))
    (hvA : (v+1)^2 ≤ 16*(X:ℝ)^2*(log X)^(-A))
    (hpoint : ∀ k : ℕ, X<k → k≤2*X →
      ‖majorIntegral X Q k - ((2*X+1-k:ℕ):ℂ)*r k‖ ≤ u+v*‖r k‖)
    (hr : (∑ k ∈ Ioc X (X+H), ‖r k‖^2) ≤ c₁*(H:ℝ))
    (hs : (∑ k ∈ window X H, ‖r k - (σ k:ℂ)‖^2) ≤ c₂*(H:ℝ)*(log X)^(-A)) :
    (∑ k ∈ window X H, ‖majorIntegral X Q k-((2*X+1-k:ℕ):ℂ)*(σ k:ℂ)‖^2) ≤
      (48+48*c₁+3*c₂)*(H:ℝ)*(X:ℝ)^2*(log X)^(-A) := by
  have hcard : (window X H).card ≤ H := by
    unfold window
    exact (card_filter_le _ _).trans (by simp)
  have hr' : (∑ k ∈ window X H, ‖r k‖^2) ≤ c₁*(H:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => sq_nonneg ‖r k‖)).trans hr
  have term (k : ℕ) (hk : k∈window X H) :
      ‖majorIntegral X Q k-((2*X+1-k:ℕ):ℂ)*(σ k:ℂ)‖^2 ≤
        3*(u^2+(v+1)^2*‖r k‖^2+(X:ℝ)^2*‖r k-(σ k:ℂ)‖^2) := by
    have hkI := mem_Ioc.mp (mem_filter.mp hk).1
    let n := 2*X+1-k
    have hn : n ≤ X := by dsimp [n]; omega
    have he : majorIntegral X Q k-(n:ℂ)*(σ k:ℂ) =
        (majorIntegral X Q k-(n:ℂ)*r k)+(n:ℂ)*(r k-(σ k:ℂ)) := by ring
    have hnorm :
        ‖majorIntegral X Q k-(n:ℂ)*(σ k:ℂ)‖ ≤ u+(v+1)*‖r k‖+(X:ℝ)*‖r k-(σ k:ℂ)‖ := by
      rw [he]
      have ht := norm_add_le (majorIntegral X Q k-(n:ℂ)*r k) ((n:ℂ)*(r k-(σ k:ℂ)))
      rw [norm_mul,Complex.norm_natCast] at ht
      have hs' := mul_le_mul_of_nonneg_right (show (n:ℝ)≤X by exact_mod_cast hn) (norm_nonneg (r k-(σ k:ℂ)))
      have hp := hpoint k hkI.1 (by omega)
      change ‖majorIntegral X Q k-(n:ℂ)*r k‖ ≤ _ at hp
      linarith only [ht,hp,hs',norm_nonneg (r k)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    nlinarith only [sq_nonneg (u-(v+1)*‖r k‖),sq_nonneg (u-(X:ℝ)*‖r k-(σ k:ℂ)‖),
      sq_nonneg ((v+1)*‖r k‖-(X:ℝ)*‖r k-(σ k:ℂ)‖)]
  have hU : ((window X H).card:ℝ)*u^2 ≤ (H:ℝ)*(16*(X:ℝ)^2*(log X)^(-A)) :=
    mul_le_mul (by exact_mod_cast hcard) huA (sq_nonneg _) (by positivity)
  have hV := mul_le_mul hvA hr' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hS := mul_le_mul_of_nonneg_left hs (sq_nonneg (X:ℝ))
  calc
    _ ≤ ∑ k ∈ window X H, 3*(u^2+(v+1)^2*‖r k‖^2+(X:ℝ)^2*‖r k-(σ k:ℂ)‖^2) := sum_le_sum term
    _ = 3*(((window X H).card:ℝ)*u^2+(v+1)^2*(∑ k ∈ window X H, ‖r k‖^2)+
          (X:ℝ)^2*(∑ k ∈ window X H, ‖r k-(σ k:ℂ)‖^2)) := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hV) hS)
      (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)

/-- Short-interval mean-square bound with the exact triangular convolution length. -/
theorem window_of_bounds (A ε B : ℝ) (hA : 0<A) (hε : 0<ε) (hB : 8*A≤B)
    (hp : PointInput A B) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H : ℕ, (X:ℝ)^(1/3+ε)≤H → H≤X →
        let Q := ⌊(log (X:ℝ))^B⌋₊
        (∑ k ∈ window X H, ‖majorIntegral X Q k-
          ((2*X+1-k:ℕ):ℂ)*(singular (max 3 Q) k:ℂ)‖^2) ≤
          C*(H:ℝ)*(X:ℝ)^2*(log X)^(-A) := by
  obtain ⟨c₁,h₁,hr⟩ := ramSeries_window_bound
  obtain ⟨c₂,h₂,hs⟩ := comparison A hA
  refine ⟨48+48*c₁+3*c₂,by positivity,?_⟩
  filter_upwards [hp,eventually_ge_atTop (4:ℕ)] with X hpt hX
  intro H hroot hH Q
  have hx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hroot' := (rpow_le_rpow_of_exponent_le hx (show (1/3:ℝ)≤1/3+ε by linarith)).trans hroot
  obtain ⟨u,v,hu,hv,he⟩ := hpt hX
  exact combine A X H Q hH (singular (max 3 Q)) (ramSeries Q) u v c₁ c₂ hu hv he
    (hr X H Q (by omega) hH hroot') (hs B X H hB hX hH hroot')

end
end TruncatedMajor

namespace TruncatedMajor

open Filter Finset MeasureTheory
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.MinorArcs
open PerelliPintzDraft PerelliPintzWeighted PerelliPintzArithmetic
open scoped Classical
noncomputable section

private def err (B : ℝ) (X H : ℕ) : ℝ :=
  let Q := ⌊(Real.log (X:ℝ))^B⌋₊
  ∑ k ∈ window X H, ‖majorIntegral X Q k -
    ((2*X+1-k:ℕ):ℂ)*(singular (max 3 Q) k:ℂ)‖^2

private theorem all_bounds (A ε : ℝ) (hA : 0<A) (hε : 0<ε) :
    ∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ X H : ℕ, 4≤X → (X:ℝ)^(1/3+ε)≤H → H≤X →
      err B X H ≤ C*((H:ℝ)*(X:ℝ)^2*(Real.log X)^(-A)) := by
  let B := 8*A
  have hb : 0<B := by dsimp [B]; positivity
  have hp : PointInput A B := by
    filter_upwards [point_bound A B hA hb (by dsimp [B]; linarith)] with X hx
    intro hX
    obtain ⟨hu,hv,hk⟩ := hx hX
    exact ⟨_,_,hu,hv,hk⟩
  obtain ⟨D,hD,h⟩ := window_of_bounds A ε B hA hε le_rfl hp
  obtain ⟨X₀,hlarge⟩ := eventually_atTop.mp h
  let wt := fun X H : ℕ => (H:ℝ)*(X:ℝ)^2*(Real.log X)^(-A)
  obtain ⟨c,hc⟩ := finite_patch (fun X H => err B X H / wt X H) X₀
  refine ⟨B,max D c,hb,hD.trans_le (le_max_left ..),?_⟩
  intro X H hX hlo hhi
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hH : (0:ℝ)<H := (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<X) _).trans_le hlo
  have hL := Real.log_pos hx
  have hwt : 0 < wt X H := by dsimp [wt]; positivity
  change err B X H ≤ _ * wt X H
  by_cases hX₀ : X₀≤X
  · have hh : err B X H ≤ D*wt X H := (hlarge X hX₀ H hlo hhi).trans_eq (by dsimp [wt]; ring)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hwt.le)
  · exact (div_le_iff₀ hwt).mp ((hc X H (by omega) (by omega)).trans (le_max_right ..))

private def arcs (X Q : ℕ) : Set ℝ :=
  {α | 0≤α ∧ α≤1 ∧ ∃ q a : ℕ, 1≤q ∧ q≤Q ∧ a≤q ∧ a.Coprime q ∧
    |α-(a:ℝ)/q|≤(Q:ℝ)/X}

private theorem arcs_eq (B : ℝ) (X : ℕ) :
    let Q := ⌊(Real.log (X:ℝ))^B⌋₊
    arcs X Q = Set.Icc (0:ℝ) 1 ∩ majorArcs X Q Q := by
  intro Q
  have e : Set.Icc (0:ℝ) 1 \ arcs X Q =
      Set.Icc (0:ℝ) 1 ∩ (majorArcs X Q Q)ᶜ := PerelliPintzTransfer.frozen_minor_eq B X
  have sub : arcs X Q ⊆ Set.Icc (0:ℝ) 1 := fun x hx => ⟨hx.1,hx.2.1⟩
  ext x
  have h := Set.ext_iff.mp e x
  simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_compl_iff] at h ⊢
  have hs : x ∈ arcs X Q → x ∈ Set.Icc (0:ℝ) 1 := fun hx => sub hx
  tauto

private theorem integral_eq (B : ℝ) (X k : ℕ) :
    let Q := ⌊(Real.log (X:ℝ))^B⌋₊
    (∫ α in arcs X Q, (primeSum X α)^2 *
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(α:ℂ))) = majorIntegral X Q k := by
  intro Q
  have hf : (fun α : ℝ => (primeSum X α)^2 *
      Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(α:ℂ))) = integrand X k := by
    funext α
    apply congrArg (fun z : ℂ => (primeSum X α)^2 * Complex.exp z)
    change -2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(α:ℂ) =
      2*(Real.pi:ℂ)*Complex.I*((-(k:ℝ)*α:ℝ):ℂ)
    push_cast
    ring
  exact congrArg₂ (fun (s : Set ℝ) (f : ℝ → ℂ) => ∫ α in s, f α) (arcs_eq B X) hf

end
end TruncatedMajor

open TruncatedMajor PerelliPintzWeighted PerelliPintzArithmetic PerelliPintzDraft

theorem Conjectures.Goldbach.ShortIntervalMajorArcTruncatedConvolution : (by
  classical
  exact
    ∀ (A ε : ℝ), 0 < A → 0 < ε →
      ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
        ∀ (X H : ℕ),
          4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
          let Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B);
          let P : ℕ := max 3 Q;
          let majorArcs : Set ℝ :=
            {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
              ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
                |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
          let S : ℝ → ℂ := fun α =>
            ∑ n ∈ Finset.Icc 1 X,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
          let sing : ℕ → ℝ := fun k =>
            2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
                (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
                  (((p : ℝ) - 1) / ((p : ℝ) - 2)));
          (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
            ‖MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume majorArcs)
              (fun α : ℝ =>
                (S α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
              (((2 * (X : ℝ) - (k : ℝ) + 1) * sing k : ℝ) : ℂ)‖ ^ 2) ≤
            C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro A ε hA hε
  obtain ⟨B,C,hB,hC,h⟩ := TruncatedMajor.all_bounds A ε hA hε
  refine ⟨B,C,hB,hC,?_⟩
  intro X H hX hlo hhi
  let Q := ⌊(Real.log (X:ℝ))^B⌋₊
  let P := max 3 Q
  change (∑ k ∈ window X H, ‖(∫ α in TruncatedMajor.arcs X Q, (primeSum X α)^2 *
    Complex.exp (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)*(α:ℂ))) -
    (((2*(X:ℝ)-(k:ℝ)+1)*singular P k : ℝ):ℂ)‖^2) ≤ _
  calc
    _ = TruncatedMajor.err B X H := by
      unfold TruncatedMajor.err
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2
      have hk₂ : k≤2*X+1 := by omega
      have hm : (((2*(X:ℝ)-(k:ℝ)+1)*singular P k : ℝ):ℂ) =
          ((2*X+1-k:ℕ):ℂ)*(singular P k : ℂ) := by
        push_cast [Nat.cast_sub hk₂]
        ring
      exact congrArg₂ (fun a b : ℂ => ‖a-b‖^2) (TruncatedMajor.integral_eq B X k) hm
    _ ≤ _ := (h X H hX hlo hhi).trans_eq (by ring)
