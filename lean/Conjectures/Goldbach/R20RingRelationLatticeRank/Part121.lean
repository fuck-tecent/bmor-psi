import Conjectures.Goldbach.R20RingRelationLatticeRank.Part120

section
namespace PrimeRelations.SignedBridge.Shortcut

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt moebius)
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def osc (t u : ℝ) := Complex.exp ((2 * ((π*t : ℝ) : ℂ) * Complex.I) * u)

private theorem shift (t u : ℝ) : (Sine.weight u : ℂ) * osc t u =
    (1/2 : ℂ) * osc t u - (1/4 : ℂ) * osc (t+1) u - (1/4 : ℂ) * osc (t-1) u := by
  have realId : Sine.weight u = (1 - cos (2 * (π*u))) / 2 := by
    rw [Sine.weight, cos_two_mul_eq_one_sub]
    ring
  let z : ℂ := ((2 * (π*u) : ℝ) : ℂ) * Complex.I
  have add : osc (t+1) u = osc t u * Complex.exp z := by
    unfold osc z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have sub : osc (t-1) u = osc t u * Complex.exp (-z) := by
    unfold osc z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [realId, add, sub, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_cos]
  simp only [Complex.cos, neg_mul, z, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem model_shift (t : ℝ) :
    Sine.anchor t = (1/2 : ℂ) * box t - (1/4 : ℂ) * box (t+1) - (1/4 : ℂ) * box (t-1) := by
  change (∫ u in (0:ℝ)..1, (Sine.weight u : ℂ) * osc t u) = _
  simp_rw [shift]
  have i (s : ℝ) : IntervalIntegrable (osc s) volume 0 1 :=
    (by unfold osc; fun_prop : Continuous (osc s)).intervalIntegrable ..
  rw [intervalIntegral.integral_sub (((i t).const_mul _).sub ((i _).const_mul _)) ((i _).const_mul _),
    intervalIntegral.integral_sub ((i _).const_mul _) ((i _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, box, osc]

private def coefficient (p q h : ℕ) (t : ℝ) :=
  ∑ n ∈ Icc 1 p, osc t (n / (p : ℝ)) * ((vonMangoldt n : ℂ) * prefixPhase q h n)

private theorem discrete_shift (p q h : ℕ) (t : ℝ) :
    sineSum p (((h/q+t/p : ℝ) : UnitCircle)) =
      (1/2 : ℂ) * coefficient p q h t - (1/4 : ℂ) * coefficient p q h (t+1)
        - (1/4 : ℂ) * coefficient p q h (t-1) := by
  unfold sineSum coefficient
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have phase : fourier (n : ℤ) (((h/q+t/p : ℝ) : UnitCircle)) =
      osc t (n / (p : ℝ)) * prefixPhase q h n := by
    rw [fourier_coe_apply, osc, prefixPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [phase, Complex.ofReal_mul]
  linear_combination (vonMangoldt n : ℂ) * prefixPhase q h n * shift t (n / (p : ℝ))

set_option maxHeartbeats 1000000 in
 
theorem sine_discrepancy (gm : PrefixGMInput) (grh : PrefixGRH)
    {p q h : ℕ} (hp : 10^20 ≤ (p : ℝ)) (hq : 0 < q) (hc : h.Coprime q)
    (cut : (q : ℝ) ≤ 1.1 * (log p)^2) {t : ℝ} (arc : |t| ≤ 2*log p/q.totient) :
    ‖sineSum p (((h/q+t/p : ℝ) : UnitCircle)) / (p : ℂ) -
      (((moebius q : ℤ) : ℂ) / q.totient) * Sine.anchor t‖ ≤
      ((log p)^2 / √p) * (q.totient + 13*log p) / 2 := by
  let M := (((moebius q : ℤ) : ℂ) / q.totient)
  let D := fun s => coefficient p q h s - M * (p : ℂ) * box s
  let E : ℝ := 0.09 * (q.totient : ℝ) * √(p : ℝ) * (log p)^2
  have raw (s : ℝ) : ‖D s‖ ≤ E * (1 + 2*π*|s|) := by
    simpa only [D,M,E,coefficient,osc,Nat.floor_natCast,Complex.ofReal_natCast] using rational_box_discrepancy gm grh hp hq hc cut s
  have pp : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp
  have nz : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp pp).ne'
  have identity : sineSum p (((h/q+t/p : ℝ) : UnitCircle)) / (p : ℂ) - M * Sine.anchor t =
      ((1/2:ℂ)*D t - (1/4:ℂ)*D (t+1) - (1/4:ℂ)*D (t-1)) / p := by
    rw [discrete_shift, model_shift]
    dsimp [D]
    field_simp
    ring
  have e0 : 0 ≤ E := by dsimp [E]; positivity
  have shifted (s : ℝ) (hs : |s| ≤ |t|+1) : ‖D s‖ ≤ E * (1 + 2*π*(|t|+1)) := by
    exact (raw s).trans (by gcongr)
  have hp1 := shifted (t+1) (by simpa using abs_add_le t 1)
  have hm1 := shifted (t-1) (by simpa using abs_sub t 1)
  have tri := (norm_sub_le ((1/2:ℂ)*D t-(1/4:ℂ)*D (t+1)) ((1/4:ℂ)*D (t-1))).trans
    (add_le_add_left (norm_sub_le ..) _)
  simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat] at tri
  have body : ‖(1/2:ℂ)*D t - (1/4:ℂ)*D (t+1) - (1/4:ℂ)*D (t-1)‖ ≤ E*(1+π+2*π*|t|) := by
    linarith only [tri, raw t, hp1, hm1]
  have fp : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have ht := (le_div_iff₀ fp).mp arc
  have lp : 0 ≤ log (p : ℝ) := (by norm_num : (0:ℝ)≤46).trans (log_bridge_range hp)
  have budget : 0.09 * q.totient * (1+π+2*π*|t|) ≤ ((q.totient:ℝ)+13*log p)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right pi_lt_d2.le fp.le,
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*π),
      mul_le_mul_of_nonneg_right pi_lt_d2.le lp, fp.le, lp]
  change ‖_ - M * _‖ ≤ _
  rw [identity, norm_div, Complex.norm_natCast, div_le_iff₀ pp]
  refine body.trans ?_
  have sqroot := sq_sqrt pp.le
  calc
    E*(1+π+2*π*|t|) = (√(p:ℝ)*(log p)^2) * (0.09 * q.totient * (1+π+2*π*|t|)) := by dsimp [E]; ring
    _ ≤ (√(p:ℝ)*(log p)^2) * (((q.totient:ℝ)+13*log p)/2) := mul_le_mul_of_nonneg_left budget (by positivity)
    _ = _ := by field_simp [(sqrt_pos.mpr pp).ne']; ring_nf; rw [sqroot]; ring

end
end PrimeRelations.SignedBridge.Shortcut
end
