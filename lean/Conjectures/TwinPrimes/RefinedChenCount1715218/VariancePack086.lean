import Conjectures.TwinPrimes.RefinedChenCount1715218.GeometryPack059
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.PoissonPack085
import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack080
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartVariancePhysical

noncomputable section
open Finset Filter Real TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.High

theorem variance_scales {H M N Q R S E : ℕ}
    (h : Geometry.Physical H M N Q R S) (he : (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ)) :
    E ≤ N ∧ Q ≤ N ∧ (Q:ℝ) ≤ M*(H:ℝ)^(-(1/10^7:ℝ)) ∧
    (Q:ℝ)*E*(H:ℝ)^(1/(2*10^7):ℝ) ≤ N := by
  have hx : (1:ℝ) ≤ H := by exact_mod_cast h.mPos.trans h.mLe
  have hx0 := zero_lt_one.trans_le hx
  have heN : (E:ℝ) ≤ N := he.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/10^9:ℝ) ≤ 333/1000)).trans
      h.shortLower)
  have hQN : (Q:ℝ) ≤ N := (le_mul_of_one_le_right (Nat.cast_nonneg Q)
    (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/10^7))).trans h.shortSlack
  refine ⟨Nat.cast_le.mp heN, Nat.cast_le.mp hQN, ?_, ?_⟩
  · rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h.shortSlack.trans (Nat.cast_le.mpr h.shortOrder)
  · refine le_trans ?_ h.shortSlack
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q)
    calc
      _ ≤ (H:ℝ)^(1/10^9:ℝ)*(H:ℝ)^(1/(2*10^7):ℝ) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem variance_linked {H M N Q R S : ℕ}
    (h : Geometry.Physical H M N Q R S) : bulkT R S ⊆ Ioc 0 H := by
  intro t ht
  have hw := mem_Icc.mp (mem_filter.mp ht).1
  exact mem_Ioc.mpr ⟨(Nat.mul_pos h.rPos h.sPos).trans_le hw.1,
    hw.2.trans (by rw [← mul_assoc]; exact h.linkedUpper)⟩

theorem variance_weights {H M N Q R S B K : ℕ} {u : ℝ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (h : Geometry.Physical H M N Q R S) (hb : ColumnWeight H R S B u β)
    (hf : ShortWeight H N K F) :
    (∀ i ∈ Ioc N (2*N), |F i| ≤ (H:ℝ)^(B+8)) ∧
    (∀ t ∈ bulkT R S, ‖β t‖ ≤ (H:ℝ)^(B+8)) := by
  have hx : (1:ℝ) ≤ H := by exact_mod_cast h.mPos.trans h.mLe
  have hx0 := zero_lt_one.trans_le hx
  have hl := Real.log_nonneg hx
  have hdiv (n : ℕ) (hn : n ≤ H) : (n.divisors.card:ℝ) ≤ H :=
    Nat.cast_le.mpr ((Nat.card_divisors_le_self n).trans hn)
  constructor
  · intro i hi
    have hiH : i ≤ H := by
      have := (mem_Ioc.mp hi).2
      have := h.shortUpper
      omega
    have hlog : log H ≤ (H:ℝ) := (log_le_sub_one_of_pos hx0).trans (by linarith)
    calc
      _ ≤ (log H*(i.divisors.card:ℝ))^4 := hf.size i hi
      _ ≤ ((H:ℝ)*H)^4 := by gcongr; exact (Nat.card_divisors_le_self i).trans hiH
      _ = (H:ℝ)^8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx (by omega)
  · intro t ht
    have htH := (mem_Ioc.mp (variance_linked h ht)).2
    exact (hb.size t ht).trans ((pow_le_pow_left₀ (by positivity) (hdiv t htH) _).trans
      (pow_le_pow_right₀ hx (by omega)))

theorem variance_odd {H N K : ℕ} {F : ℕ → ℝ} (hl : 11 ≤ log H)
    (hK : 1 ≤ K) (hf : ShortWeight H N K F) :
    ∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i := by
  intro i hi hn
  apply Nat.not_even_iff_odd.mp
  intro he
  have hp := hf.rough i hi hn 2 Nat.prime_two (even_iff_two_dvd.mp he)
  have hlog : log H ≤ log H^K := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ log H) hK
  norm_num at hp
  linarith

theorem variance_cutoff_sum {H M N Q R S E A : ℕ} {g : ℕ → ℂ}
    (h : Geometry.Physical H M N Q R S) (he : (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ))
    (hE : 0 < E) (hl : 0 < log H) (hg : ∀ e ∈ aux E, ‖g e‖ ≤ log H^(-(A:ℝ))) :
    (∑ e ∈ aux E, ‖g e‖) ≤ (M:ℝ)*N^2/(Q*log H^A) := by
  have hc : (aux E).card ≤ E := by
    unfold aux
    split
    · simp; omega
    · refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
  obtain ⟨heN,hQN,_⟩ := variance_scales h he
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr h.qPos
  have hsize : ((aux E).card:ℝ) ≤ (M:ℝ)*N^2/Q := by
    rw [le_div_iff₀ hq]
    exact_mod_cast (show (aux E).card * Q ≤ M*N^2 from
      (Nat.mul_le_mul (hc.trans heN) hQN).trans
        (by rw [← pow_two]; exact Nat.le_mul_of_pos_left _ h.mPos))
  apply (sum_le_sum hg).trans
  rw [sum_const, nsmul_eq_mul, Real.rpow_neg hl.le, Real.rpow_natCast,
    ← div_eq_mul_inv, ← div_div]
  exact div_le_div_of_nonneg_right hsize (by positivity)

end Chen1715.High
end

end PartVariancePhysical

section PartVarianceCut

noncomputable section
open Finset Filter Real ChenSwitch TwinSwitch.RChenDisp TwinSwitch.RChenETwo Chen1715.Pascadi
open scoped Classical

namespace Chen1715.High

theorem variance_cut_pairs (A B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N Q R S Z K : ℕ} {u : ℝ} {β : ℕ → ℂ} {F : ℕ → ℝ},
      Geometry.Physical H M N Q R S → 0 < Z → (H:ℝ)^δ*baseModulus Q R S/M ≤ Z →
      ColumnWeight H R S B u β → ShortWeight H N K F →
      ‖rawCut (shortWeight N F) β M N Q R S (freqs (2*Z)) (cutoffWeight Z)‖ ≤
        (N:ℝ)^2/(Q*log H^A) →
      (∑ e ∈ aux 1, ‖weightedPairs N Q (bulkT R S) β F e (pairCount M) -
        weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖) ≤
        2*((M:ℝ)*N^2/(Q*log H^A)) := by
  filter_upwards [eventually_gt_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually
    (eventually_weightedPairs_poisson_smooth_error A (B+8) hδ)] with H hH hp
  intro M N Q R S Z K u β F h hZ hcut hb hf hr
  have hx : (1:ℝ) < H := by exact_mod_cast hH
  have hl := Real.log_pos hx
  have htwo (n : ℕ) (hn : n ≤ H) : (n:ℝ) ≤ 2*(H:ℝ) :=
    (Nat.cast_le.mpr hn).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨hf',hb'⟩ := variance_weights h hb hf
  have he : ((1:ℕ):ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx.le (by norm_num)
  have herr := variance_cutoff_sum (A := A)
    (g := fun e => weightedPairs N Q (bulkT R S) β F e (poissonSmoothError M Z))
    h he zero_lt_one hl fun e _ =>
      hp (e := e) (Subset.refl (bulkT R S)) β F hZ h.mPos h.rPos h.sPos
        (htwo N h.nLe) (htwo Q h.qLe) (htwo R h.rLe) (htwo S h.sLe) hcut hf' hb'
  simp only [aux, ite_true, sum_singleton] at herr ⊢
  rw [two_mul, weightedPairs_poisson_smooth M Z N Q R S β F]
  refine (norm_add_le _ _).trans (add_le_add ?_ herr)
  rw [norm_mul, Complex.norm_natCast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg M)

end Chen1715.High
end

end PartVarianceCut

section PartVarianceExpand

noncomputable section
open Finset SwitchSqrt TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.High

theorem smoothVariance_eq (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) :
    smoothVariance M N Q T β F e =
      (smooth M Q e (count N T β F e) (count N T β F e)).re -
      2*(smooth M Q e (count N T β F e) (center N T β F e)).re +
      (smooth M Q e (center N T β F e) (center N T β F e)).re := by
  have hmul (x : ℝ) (z : ℂ) : (bumpC x*z).re = bumpFun x*z.re := by
    rw [bumpC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [smoothVariance, smooth, Complex.re_sum, hmul, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun v _ => sum_congr rfl fun m _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem variance_algebra (a b c d p z : ℂ) :
    a.re - 2*b.re + c.re ≤
      ‖a-p‖ + ‖p-z‖ + ‖d-z‖ + d.re + 2*‖b‖ + ‖c‖ := by
  have h₁ := Complex.re_le_norm (a-p)
  have h₂ := Complex.re_le_norm (p-z)
  have h₃ := Complex.re_le_norm (-(d-z))
  have h₄ := Complex.re_le_norm (-b)
  have h₅ := Complex.re_le_norm c
  simp only [Complex.sub_re, Complex.neg_re, norm_neg] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,h₅]

private theorem variance_algebra_mean (a b c d p z m : ℂ) :
    a.re - 2*b.re + c.re ≤
      ‖a-p‖ + ‖p-z‖ + ‖d-z‖ + (d-m).re + 2*‖b-m‖ + ‖c-m‖ := by
  have h := variance_algebra (a-m) (b-m) (c-m) (d-m) (p-m) (z-m)
  rw [show a-m-(p-m) = a-p by ring, show p-m-(z-m) = p-z by ring,
    show d-m-(z-m) = d-z by ring] at h
  simp only [Complex.sub_re] at h ⊢
  linarith only [h]

theorem smoothVariance_le (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e : ℕ) (p z : ℂ) :
    smoothVariance M N Q T β F e ≤
      ‖smooth M Q e (count N T β F e) (count N T β F e) - p‖ +
      ‖p - z‖ + ‖fullZero M N Q T β F e - z‖ +
      (fullZero M N Q T β F e - mean M N Q T β F e).re +
      2*‖smooth M Q e (count N T β F e) (center N T β F e) - mean M N Q T β F e‖ +
      ‖smooth M Q e (center N T β F e) (center N T β F e) - mean M N Q T β F e‖ := by
  rw [smoothVariance_eq]
  exact variance_algebra_mean _ _ _ _ _ _ _

theorem variance_sum {M N Q E : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    {D : ℝ} (p z : ℕ → ℂ)
    (hactual : (∑ e ∈ aux E, ‖smooth M Q e (count N T β F e) (count N T β F e) - p e‖) ≤ D)
    (hpairs : (∑ e ∈ aux E, ‖p e - z e‖) ≤ 2*D)
    (hzero : (∑ e ∈ aux E, ‖fullZero M N Q T β F e - z e‖) ≤ D)
    (hBD : (∑ e ∈ aux E, (fullZero M N Q T β F e - mean M N Q T β F e).re) ≤ 4*D)
    (hmixed : (∑ e ∈ aux E, ‖smooth M Q e (count N T β F e) (center N T β F e) -
      mean M N Q T β F e‖) ≤ D)
    (hcenter : (∑ e ∈ aux E, ‖smooth M Q e (center N T β F e) (center N T β F e) -
      mean M N Q T β F e‖) ≤ D) :
    (∑ e ∈ aux E, smoothVariance M N Q T β F e) ≤ 11*D := by
  refine (sum_le_sum fun e _ => smoothVariance_le M N Q T β F e (p e) (z e)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [hactual,hpairs,hzero,hBD,hmixed,hcenter]

theorem variance_raw_sum {H M N Q E A : ℕ} (hE : 0 < E) (_hl : 0 ≤ Real.log H)
    {r : ℕ → ℂ} (hr : ∀ e ∈ aux E, ‖r e‖ ≤ (N:ℝ)^2/(Q*E*Real.log H^A)) :
    (∑ e ∈ aux E, ‖(M:ℂ)*r e‖) ≤ (M:ℝ)*N^2/(Q*Real.log H^A) := by
  have hcard : (aux E).card ≤ E := by
    unfold aux
    split
    · simp; omega
    · refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
  calc
    _ ≤ ∑ _e ∈ aux E, (M:ℝ)*((N:ℝ)^2/(Q*E*Real.log H^A)) := by
      refine sum_le_sum fun e he => ?_
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hr e he) (by positivity)
    _ = ((aux E).card:ℝ)*((M:ℝ)*((N:ℝ)^2/(Q*E*Real.log H^A))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (E:ℝ)*((M:ℝ)*((N:ℝ)^2/(Q*E*Real.log H^A))) := by gcongr
    _ = _ := by
      have he : (E:ℝ) ≠ 0 := by positivity
      rw [show (Q:ℝ)*E*Real.log H^A = E*(Q*Real.log H^A) by ring,
        ← div_div, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
        ← mul_div_assoc]
      field_simp

theorem variance_log_saving (H M N Q A : ℕ) (hl : 11 ≤ Real.log H) :
    11*((M:ℝ)*N^2/(Q*Real.log H^(A+1))) ≤ (M:ℝ)*N^2/(Q*Real.log H^A) := by
  have hlog : 0 < Real.log H := by linarith
  calc
    _ ≤ Real.log H*((M:ℝ)*N^2/(Q*Real.log H^(A+1))) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [pow_succ (Real.log H) A, ← mul_assoc, ← div_div, mul_div_cancel₀ _ hlog.ne']

end Chen1715.High
end

end PartVarianceExpand

section PartVarianceCombine

noncomputable section
open Finset TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.High

theorem variance_combine {H M N Q R S E A : ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (hl : 11 ≤ Real.log H)
    (hactual : (∑ e ∈ aux E, ‖smooth M Q e (count N (bulkT R S) β F e)
      (count N (bulkT R S) β F e) - weightedPairs N Q (bulkT R S) β F e (pairCount M)‖) ≤
      (M:ℝ)*N^2/(Q*Real.log H^(A+1)))
    (hzero : (∑ e ∈ aux E, ‖fullZero M N Q (bulkT R S) β F e -
      weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖) ≤
      (M:ℝ)*N^2/(Q*Real.log H^(A+1)))
    (hBD : (∑ e ∈ aux E, (fullZero M N Q (bulkT R S) β F e -
      mean M N Q (bulkT R S) β F e).re) ≤ (4*(M:ℝ)/Q)*((N:ℝ)^2/Real.log H^(A+1)))
    (hmixed : (∑ e ∈ aux E, ‖smooth M Q e (count N (bulkT R S) β F e)
      (center N (bulkT R S) β F e) - mean M N Q (bulkT R S) β F e‖) ≤
      (M:ℝ)*N^2/(Q*Real.log H^(A+1)))
    (hcenter : (∑ e ∈ aux E, ‖smooth M Q e (center N (bulkT R S) β F e)
      (center N (bulkT R S) β F e) - mean M N Q (bulkT R S) β F e‖) ≤
      (M:ℝ)*N^2/(Q*Real.log H^(A+1)))
    (hpairs : (∑ e ∈ aux E, ‖weightedPairs N Q (bulkT R S) β F e (pairCount M) -
      weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖) ≤
      2*((M:ℝ)*N^2/(Q*Real.log H^(A+1)))) :
    (∑ e ∈ aux E, smoothVariance M N Q (bulkT R S) β F e) ≤
      (M:ℝ)*N^2/(Q*Real.log H^A) := by
  let T := bulkT R S
  let p (e : ℕ) := weightedPairs N Q T β F e (pairCount M)
  let z (e : ℕ) := weightedPairs N Q T β F e (fun q t u _ _ => jointZero M q t u)
  refine le_trans ?_ (variance_log_saving H M N Q A hl)
  exact variance_sum p z hactual hpairs hzero (hBD.trans_eq (by ring)) hmixed hcenter

theorem variance_pairs_of_raw {H M N Q R S E Z A : ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    (hl : 0 ≤ Real.log H) (hE : 0 < E)
    (hpoisson : (∑ e ∈ aux E, ‖weightedPairs N Q (bulkT R S) β F e (poissonError M Z)‖) ≤
      (M:ℝ)*N^2/(Q*Real.log H^A))
    (hraw : ∀ e ∈ aux E, ‖Li.rawE (shortWeight N F) (supportedWeight (bulkT R S) e β)
        e M N Q R S Z (-3*(M:ℝ))‖ ≤ (N:ℝ)^2/(Q*E*Real.log H^A)) :
    (∑ e ∈ aux E, ‖weightedPairs N Q (bulkT R S) β F e (pairCount M) -
      weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖) ≤
      2*((M:ℝ)*N^2/(Q*Real.log H^A)) := by
  let T := bulkT R S
  let r (e : ℕ) := Li.rawE (shortWeight N F) (supportedWeight T e β)
    e M N Q R S Z (-3*(M:ℝ))
  have hsum := variance_raw_sum (r := r) (M := M) hE hl hraw
  rw [two_mul]
  refine le_trans ?_ (add_le_add hsum hpoisson)
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [weightedPairs_poisson M Z N Q R S e (Subset.refl T) β F]
  exact norm_add_le _ _

end Chen1715.High
end

end PartVarianceCombine
