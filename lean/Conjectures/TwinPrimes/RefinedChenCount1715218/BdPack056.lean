import Conjectures.TwinPrimes.RefinedChenCount1715218.BdPack054
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055

noncomputable section
open Finset Filter SwitchSqrt TwinSwitch.RChenETwo
open Goldbach.Dyadic2k.HighModulus
open scoped Classical ComplexConjugate

namespace Chen1715.High

private theorem aux_eq (E : ℕ) : aux E = BD.auxModuli E := rfl

private theorem window_bounds {Q q : ℕ} (hq : q ∈ qWindow Q) :
    0 < q ∧ Q ≤ 2*q ∧ q ≤ 3*Q :=
  ⟨(mem_Icc.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2.1,
    (mem_Icc.mp (mem_filter.mp hq).1).2⟩

private theorem expected_eq (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v : ℕ) :
    expected N T β F e q v =
      (∑ i ∈ ((Ioc N (2*N)).filter (fun i => i.Coprime (q*e))).filter (fun i => i % e = v),
        link T β F e i)/(q.totient:ℂ) := by
  unfold expected row
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter, Nat.coprime_mul_iff_right]
  tauto

 
theorem fullZero_sub_mean (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    {e : ℕ} (he : 0 < e) :
    fullZero M N Q T β F e - mean M N Q T β F e =
      ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ((M:ℂ)/q*bumpHat 0) *
        r4ZeroPair q e (Ioc N (2*N)) (link T β F e) := by
  simp only [fullZero, mean, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hq₀ := (window_bounds (mem_filter.mp hq).1).1
  rw [BD.zeroPair_sub hq₀ he (Ioc N (2*N)) (link T β F e)]
  dsimp only
  simp only [mul_sub, mul_sum, expected_eq, Complex.star_def]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

 
theorem fullZero_sub_mean_le (M N : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) {e : ℕ} (he : 0 < e) :
    (fullZero M N Q T β F e - mean M N Q T β F e).re ≤
      (4*(M:ℝ)/Q) * ∑ q ∈ outer Q e, hbClassVar (q*e) (Ioc N (2*N)) (link T β F e) := by
  obtain ⟨b, hb₁, hb₂, hb⟩ := bumpHat_zero_real
  have hb₀ : 0 ≤ b := by linarith
  rw [fullZero_sub_mean M N Q T β F he]
  simp only [Complex.re_sum, mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hqw, hc⟩ := mem_filter.mp hq
  obtain ⟨hq₀, hq₁, hq₂⟩ := window_bounds hqw
  have hqr : (0:ℝ) < q := by exact_mod_cast hq₀
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hlo : (Q:ℝ) ≤ 2*q := by exact_mod_cast hq₁
  have ht : 2*(M:ℝ)/q ≤ 4*(M:ℝ)/Q := by
    apply (div_le_div_iff₀ hqr hQr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg M)]
  let v := hbClassVar (q*e) (Ioc N (2*N)) (link T β F e)
  let g := bumpFun ((q:ℝ)/Q)
  have hgn : 0 ≤ g := bumpFun_nonneg _
  have hgl : g ≤ 1 := bumpFun_le_one _
  have hv : 0 ≤ v := BD.hbClassVar_nonneg _ _ _
  have hfac : g * ((M:ℝ)/q*b) ≤ 4*(M:ℝ)/Q := by
    calc
      _ ≤ 1 * ((M:ℝ)/q*2) :=
        mul_le_mul hgl (mul_le_mul_of_nonneg_left hb₂ (by positivity)) (by positivity) zero_le_one
      _ = 2*(M:ℝ)/q := by ring
      _ ≤ _ := ht
  rw [hb, bumpC]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (mul_le_mul_of_nonneg_left (r4_zero_pair_le hq₀ he hc _ _)
    (mul_nonneg hgn (by positivity))).trans (mul_le_mul_of_nonneg_right hfac hv)

 
theorem zero_sum_le {H M N E Q A J : ℕ} {η : ℝ}
    (hH : 0 < H) (hE : 0 < E) (hQ : 0 < Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J)
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (hBDH : R4BDHAt H N 12 1 (A+2*2^J+1) η (fun n => (F n:ℂ))) :
    (∑ e ∈ aux E, (fullZero M N Q T β F e - mean M N Q T β F e).re) ≤
      (4*(M:ℝ)/Q)*((N:ℝ)^2/Real.log H^A) := by
  have hh := BD.sum_divisor_aux_variance hH hE hQ (qWindow Q)
    (fun q hq => (window_bounds hq).2) hgeom hBDH hlog T hT β hβ
  rw [← aux_eq E] at hh
  refine (sum_le_sum fun e he => fullZero_sub_mean_le M N hQ T β F ?_).trans ?_
  · rw [aux_eq] at he
    exact hE.trans_le (BD.auxModuli_mem he).1
  · simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hh

theorem aux_card_log {α : ℝ} (hα : 0 < α) :
    ∀ᶠ H : ℕ in atTop, ∀ E : ℕ, E = 1 ∨ (H:ℝ)^α ≤ E →
      E ≤ H → (E:ℝ)/4 ≤ ((aux E).card:ℝ)*Real.log H := by
  simpa only [aux_eq] using BD.aux_card_log hα

 
theorem zero_average_le {H M N E Q A J : ℕ} {η : ℝ}
    (hH : 0 < H) (hE : 0 < E) (hQ : 0 < Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (T : Finset ℕ) (hT : T ⊆ Ioc 0 H) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^J)
    (hlog : (2:ℝ)^(2*2^J : ℕ) ≤ Real.log H)
    (hcard : (E:ℝ)/4 ≤ ((aux E).card:ℝ)*Real.log H)
    (hBDH : R4BDHAt H N 12 1 (A+1+2*2^J+1) η (fun n => (F n:ℂ))) :
    (∑ e ∈ aux E, (fullZero M N Q T β F e - mean M N Q T β F e).re) / (aux E).card ≤
      16*(M:ℝ)*N^2/(Q*E*Real.log H^A) := by
  have hℓ : 0 < Real.log H := lt_of_lt_of_le (by positivity) hlog
  have hEr : (0:ℝ) < E := by exact_mod_cast hE
  have hcard₀ : 0 < ((aux E).card:ℝ) := by
    by_contra! hl
    have hn := mul_nonpos_of_nonpos_of_nonneg hl hℓ.le
    linarith
  have hcard' : (1:ℝ)/((aux E).card:ℝ) ≤ 4*Real.log H/E := by
    apply (div_le_div_iff₀ hcard₀ hEr).mpr
    linarith only [hcard]
  calc
    _ ≤ ((4*(M:ℝ)/Q)*((N:ℝ)^2/Real.log H^(A+1)))/(aux E).card :=
      div_le_div_of_nonneg_right (zero_sum_le hH hE hQ hgeom T hT β F hβ hlog hBDH) hcard₀.le
    _ = ((4*(M:ℝ)/Q)*((N:ℝ)^2/Real.log H^(A+1))) * (1/(aux E).card) := by ring
    _ ≤ ((4*(M:ℝ)/Q)*((N:ℝ)^2/Real.log H^(A+1))) * (4*Real.log H/E) :=
      mul_le_mul_of_nonneg_left hcard' (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp [hℓ.ne', hEr.ne', show (Q:ℝ) ≠ 0 by exact_mod_cast hQ.ne']
      ring

theorem bdh_available582 (hgrh : DirichletGRH) (A : ℕ) {η : ℝ} (hη : 0 < η) :
    R4Available582 (fun H N F => R4BDHAt H N 12 1 A η (fun n => (F n:ℂ))) := by
  filter_upwards [r4_short_bdh582.{0} hgrh 12 1 A (by norm_num) hη]
    with H h d P p t j hg g hk
  exact h (Fin d) P univ t p j hg g (fun i _ => hk i)

end Chen1715.High
end
