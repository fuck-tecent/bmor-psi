import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Conjectures.Goldbach.Ogp00ElliottAll.Part04
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Conjectures.Goldbach.Ogp00ElliottAll.Part07
import Conjectures.Goldbach.Ogp00ElliottAll.Part09

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.ChebyshevElementary
namespace AllScalesEPSElliott
open Real Finset Filter
noncomputable section

theorem thetaModFive_sum (x : ℝ) :
    thetaModFive true x + thetaModFive false x = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  simpa [thetaModFive,primesTo] using
    (sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊) (fun p => p % 5 = 1)
      (fun p => log (p:ℝ)))

theorem chebyshev_upper_of_modFive (h : ModFiveThetaInput) :
    ∃ C > (0:ℝ), ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x ≤ C*x := by
  obtain ⟨c,hc,B,hB,he⟩ := h.estimate
  obtain ⟨T,hT⟩ := eventually_atTop.1 he
  let C := 1+2*B+Chebyshev.theta (max 1 T)
  refine ⟨C, by dsimp [C]; positivity [Chebyshev.theta_nonneg (max 1 T)], ?_⟩
  intro x hx
  by_cases hTx : T ≤ x
  · have ht := (abs_le.mp (hT x hTx true)).2
    have hf := (abs_le.mp (hT x hTx false)).2
    simp only [↓reduceIte,Bool.false_eq_true] at ht hf
    have e := mul_le_of_le_one_right (mul_nonneg hB.le (by linarith : 0 ≤ x))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _) : -c * √(log x) ≤ 0))
    have rest := mul_nonneg (Chebyshev.theta_nonneg (max 1 T)) (by linarith : 0 ≤ x)
    rw [← thetaModFive_sum]
    dsimp [C]
    linarith only [ht,hf,e,rest]
  · have hmono := Chebyshev.theta_mono (show x ≤ max 1 T from
      (le_of_not_ge hTx).trans (le_max_right _ _))
    apply hmono.trans
    calc
      _ ≤ C := by dsimp [C]; linarith only [hB]
      _ ≤ C*x := le_mul_of_one_le_right (by dsimp [C]; positivity [Chebyshev.theta_nonneg (max 1 T)]) hx

theorem weighted_prime_power_sum_upper (h : ModFiveThetaInput) :
    ∃ C > (0:ℝ), ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, log n) ≤ C*x := by
  obtain ⟨C,hC,hbound⟩ := chebyshev_upper_of_modFive h
  let b := log 2
  have hb : 0 < b := log_pos (by norm_num)
  refine ⟨C*(1+16/b^2), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  let N := ⌊log x / b⌋₊
  have hN : (N:ℝ) ≤ log x / b := Nat.floor_le (div_nonneg (log_nonneg hx) hb.le)
  have hlog := log_le_rpow_div hx0.le (by norm_num : 0 < (1/4:ℝ))
  have haux : (N:ℝ)*b ≤ 4*x^(1/4:ℝ) := by
    have h₁ := (le_div_iff₀ hb).mp hN
    linarith only [h₁,hlog]
  have hsq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg N) hb.le) haux
  have hpow : (x^(1/4:ℝ))^2 * √x = x := by
    rw [← rpow_mul_natCast hx0.le, sqrt_eq_rpow, ← rpow_add hx0]
    norm_num
  have hsq' := mul_le_mul_of_nonneg_right hsq (sqrt_nonneg x)
  have hlen : (N:ℝ)*((N:ℝ)*√x) ≤ 16*x/b^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hb)]
    nlinarith only [hsq',hpow]
  rw [Chebyshev.sum_PrimePow_eq_sum_sum _ hx0.le]
  have heq (k : ℕ) : (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, log ((p^k : ℕ):ℝ)) =
      k * Chebyshev.theta (x^(1/(k:ℝ))) := by
    simp [Chebyshev.theta,log_pow,mul_sum]
  simp_rw [heq]
  by_cases hz : N = 0
  · change (∑ k ∈ Icc 1 N, _) ≤ _
    rw [hz]
    simp
    positivity
  have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hz
  change (∑ k ∈ Icc 1 N, _) ≤ _
  rw [← add_sum_Ioc_eq_sum_Icc hn]
  simp only [Nat.cast_one,div_one,rpow_one,one_mul]
  have hsum : (∑ k ∈ Ioc 1 N, (k:ℝ)*Chebyshev.theta (x^(1/(k:ℝ)))) ≤
      (N:ℝ)*((N:ℝ)*(C*√x)) := by
    calc
      _ ≤ ∑ _k ∈ Ioc 1 N, (N:ℝ)*(C*√x) := by
        apply sum_le_sum
        intro k hk
        have hkle : (k:ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hk).2
        have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (mem_Ioc.mp hk).1
        apply mul_le_mul hkle _ (Chebyshev.theta_nonneg _) (by positivity)
        apply (hbound _ (one_le_rpow hx (by positivity))).trans
        rw [sqrt_eq_rpow]
        gcongr
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
        gcongr
        exact Nat.sub_le _ _
  have hlen' := mul_le_mul_of_nonneg_left hlen hC.le
  calc
    _ ≤ C*x + (N:ℝ)*((N:ℝ)*(C*√x)) := add_le_add (hbound x hx) hsum
    _ ≤ C*x + C*(16*x/b^2) := by linarith only [hlen']
    _ = _ := by ring

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.ElementaryMeanLog
namespace AllScalesEPSElliott
open Finset Real
noncomputable section

private def primePowerLog : ArithmeticFunction ℝ :=
  ⟨fun n => if IsPrimePow n then log n else 0, by simp⟩

private def positivePart (g : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else g n, by simp⟩

private theorem log_point_le_convolution (g : ℕ → ℝ)
    (hg : ∀ n, 0 < n → g n ∈ Set.Icc 0 1)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b)
    {n : ℕ} (hn : n ≠ 0) :
    g n * log n ≤ (positivePart g * primePowerLog) n := by
  classical
  let pair (p : ℕ) := (n / p^n.factorization p, p^n.factorization p)
  have prime {p : ℕ} (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have expPos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (prime hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have pairs : n.primeFactors.image pair ⊆ n.divisorsAntidiagonal := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    apply Nat.mem_divisorsAntidiagonal.mpr
    exact ⟨Nat.div_mul_cancel (Nat.ordProj_dvd n p),hn⟩
  have inj : Set.InjOn pair n.primeFactors := by
    intro p hp q hq he
    have eql := congrArg (fun z : ℕ × ℕ => z.2.minFac) he
    simpa only [pair,(prime hp).pow_minFac (expPos hp).ne',
      (prime hq).pow_minFac (expPos hq).ne'] using eql
  let weight (z : ℕ × ℕ) := positivePart g z.1 * primePowerLog z.2
  rw [ArithmeticFunction.mul_apply]
  change _ ≤ ∑ z ∈ n.divisorsAntidiagonal, weight z
  trans ∑ z ∈ n.primeFactors.image pair, weight z
  · rw [sum_image inj,log_nat_eq_sum_factorization]
    change g n * (∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p) ≤ _
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    let d := p^n.factorization p
    have hd : 0 < d := pow_pos (prime hp).pos _
    have hpd : IsPrimePow d := (prime hp).isPrimePow.pow (expPos hp).ne'
    have hq : 0 < n/d := Nat.ordCompl_pos p hn
    have hcop : d.Coprime (n/d) := (Nat.coprime_ordCompl (prime hp) hn).pow_left _
    have hmul := hm d (n/d) hd hq hcop
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at hmul
    have hle : g n ≤ g (n/d) := hmul.trans_le (mul_le_of_le_one_left (hg _ hq).1 (hg _ hd).2)
    change _ ≤ (if n/d = 0 then 0 else g (n/d)) * (if IsPrimePow d then log d else 0)
    simp only [hq.ne',hpd,↓reduceIte,d,Nat.cast_pow,log_pow]
    exact mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (prime hp).one_le)))
  · apply sum_le_sum_of_subset_of_nonneg pairs
    intro z hz _
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    have hz₁ : z.1 ≠ 0 := fun hh => hn (by simpa [hh] using he.symm)
    have hz₂ : z.2 ≠ 0 := fun hh => hn (by simpa [hh] using he.symm)
    change 0 ≤ (if z.1 = 0 then 0 else g z.1) * (if IsPrimePow z.2 then log z.2 else 0)
    simp only [hz₁,↓reduceIte]
    apply mul_nonneg (hg _ (Nat.pos_of_ne_zero hz₁)).1
    split
    · exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz₂)
    · exact le_rfl

theorem elementary_log_moment (hθ : ModFiveThetaInput) :
    ∃ C > (0:ℝ), ∀ (g : ℕ → ℝ), (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    ∀ X : ℝ, 1 ≤ X →
      (∑ n ∈ Icc 1 ⌊X⌋₊, g n*log n) ≤ C*X*(∑ n ∈ Icc 1 ⌊X⌋₊, g n/n) := by
  obtain ⟨C,hC,hbound⟩ := weighted_prime_power_sum_upper hθ
  refine ⟨C,hC,?_⟩
  intro g hg hm X hX
  let N := ⌊X⌋₊
  change (∑ n ∈ Ioc 0 N, g n*log n) ≤ C*X*(∑ n ∈ Ioc 0 N, g n/n)
  refine (sum_le_sum fun n hn => log_point_le_convolution g hg hm (mem_Ioc.mp hn).1.ne').trans ?_
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum,mul_sum]
  apply sum_le_sum
  intro m hmem
  obtain ⟨hmpos,hmle⟩ := mem_Ioc.mp hmem
  have hmreal : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hy : 1 ≤ N/m := (Nat.one_le_div_iff hmpos).mpr hmle
  have hsum := hbound ((N/m:ℕ):ℝ) (by exact_mod_cast hy)
  simp only [Nat.floor_natCast,sum_filter] at hsum
  change (if m = 0 then 0 else g m) *
    (∑ n ∈ Ioc 0 (N/m), if IsPrimePow n then log n else 0) ≤ _
  simp only [hmpos.ne',↓reduceIte]
  have hdiv : (↑(N/m):ℝ) ≤ X/m := Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hmreal.le)
  calc
    _ ≤ g m*(C*(X/m)) := mul_le_mul_of_nonneg_left
      (hsum.trans (mul_le_mul_of_nonneg_left hdiv hC.le)) (hg _ hmpos).1
    _ = _ := by ring

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.ElementaryMeanEuler
namespace AllScalesEPSElliott
open Real Filter Finset
noncomputable section

theorem mertens_upper_all (h : MertensInput) :
    ∃ K : ℝ, ∀ X : ℝ, 2 ≤ X → primeMass (primesTo X) ≤ log (log X) + K := by
  obtain ⟨M,B,hB,hest⟩ := h.estimate
  obtain ⟨T,hT⟩ := eventually_atTop.mp hest
  refine ⟨max (M+B/log 2) (primeMass (primesTo T)-log (log 2)),?_⟩
  intro X hX
  have hlog : log 2 ≤ log X := log_le_log (by norm_num) hX
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  by_cases he : T ≤ X
  · have hle := (abs_le.mp (hT X he)).2
    have hdiv := div_le_div_of_nonneg_left hB.le h₂ hlog
    linarith only [hle,hdiv,le_max_left (M+B/log 2) (primeMass (primesTo T)-log (log 2))]
  · have hle := primeMass_mono (Nat.primesLE_mono (Nat.floor_mono (le_of_not_ge he)))
    change primeMass (primesTo X) ≤ primeMass (primesTo T) at hle
    have hl₂ := log_le_log h₂ hlog
    linarith only [hle,hl₂,le_max_right (M+B/log 2) (primeMass (primesTo T)-log (log 2))]

private def harmonicTerm (g : ℕ → ℝ) (n : ℕ) := g n / n

private theorem primeSeries (g : ℕ → ℝ) (hg : ∀ n, 0 < n → g n ∈ Set.Icc 0 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖harmonicTerm g (p^k)‖ ≤ (p:ℝ)⁻¹ ^ k := by
  have h : 0 ≤ g (p^k) := (hg _ (pow_pos hp.pos _)).1
  rw [harmonicTerm,Real.norm_eq_abs,abs_of_nonneg (div_nonneg h (Nat.cast_nonneg _)),
    div_eq_mul_inv,Nat.cast_pow,inv_pow]
  exact mul_le_of_le_one_left (by positivity) (hg _ (pow_pos hp.pos _)).2

private theorem localEuler_bound (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg : ∀ n, 0 < n → g n ∈ Set.Icc 0 1) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, harmonicTerm g (p^k)) ≤ exp (g p/p + 2*((p:ℝ)^2)⁻¹) := by
  let r := (p:ℝ)⁻¹
  have hrlt : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hrhalf : r ≤ 1/2 := by
    simpa only [r,one_div] using inv_anti₀ (by norm_num : 0 < (2:ℝ)) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hgeom := hasSum_geometric_of_lt_one hr0 hrlt
  have hsum := hgeom.summable.of_norm_bounded (primeSeries g hg hp)
  have htail : (∑' k : ℕ, harmonicTerm g (p^(k+2))) ≤ (1-r)⁻¹*r^2 := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hgeom.mul_right (r^2))
    intro k
    simpa only [pow_add,r] using primeSeries g hg hp (k+2)
  have hinv : (1-r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hrlt) (by norm_num)]
    linarith only [hrhalf]
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
  change g 1/(1:ℕ) + g p/p + _ ≤ _
  rw [hg1,Nat.cast_one,div_one]
  apply le_trans _ (Real.add_one_le_exp _)
  have h := htail.trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg r))
  dsimp [r] at h
  rw [inv_pow] at h
  linarith only [h]

theorem elementary_harmonic_moment (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (g : ℕ → ℝ), g 1 = 1 →
    (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    ∀ X : ℝ, 2 ≤ X → (∑ n ∈ Icc 1 ⌊X⌋₊, g n/n) ≤
      C*log X * exp (-(∑ p ∈ primesTo X, (1-g p)/p)) := by
  obtain ⟨K,hK⟩ := mertens_upper_all hM
  let V := ∑' n : ℕ, ((n:ℝ)^2)⁻¹
  have hV := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  refine ⟨exp (K+2*V),exp_pos _,?_⟩
  intro g hg1 hg hm X hX
  let N := ⌊X⌋₊
  have hmul {m n : ℕ} (hh : m.Coprime n) :
      harmonicTerm g (m*n) = harmonicTerm g m * harmonicTerm g n := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [harmonicTerm]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [harmonicTerm]
    simp [harmonicTerm,hm _ _ hmpos hnpos hh,div_mul_div_comm]
  have hseries := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=harmonicTerm g) (by simp [harmonicTerm,hg1]) (fun {m n} hh => hmul hh)
    (fun {p} hp => (summable_geometric_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).of_norm_bounded
      (fun k => (norm_norm _).trans_le (primeSeries g hg hp k))) (N+1)
  let S := Icc 1 N
  have smooth (n : ℕ) (hn : n ∈ S) : n ∈ (N+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hsum := hseries.2.summable.sum_le_tsum (S.subtype (· ∈ (N+1).smoothNumbers))
    (fun i _ => div_nonneg (hg _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers i.2))).1
      (Nat.cast_nonneg i.val))
  change _ ≤ ∑' i : (N+1).smoothNumbers, harmonicTerm g i at hsum
  rw [hseries.2.tsum_eq] at hsum
  change _ ≤ ∏ p ∈ primesTo X, ∑' k : ℕ, harmonicTerm g (p^k) at hsum
  refine le_trans ?_ (hsum.trans ?_)
  · exact le_of_eq (sum_subtype_of_mem (harmonicTerm g) smooth).symm
  calc
    _ ≤ ∏ p ∈ primesTo X, exp (g p/p+2*((p:ℝ)^2)⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hpp := Nat.prime_of_mem_primesLE hp
        exact tsum_nonneg fun k => div_nonneg (hg _ (pow_pos hpp.pos _)).1 (Nat.cast_nonneg _)
      · intro p hp
        exact localEuler_bound g hg1 hg (Nat.prime_of_mem_primesLE hp)
    _ = exp (∑ p ∈ primesTo X, (g p/p+2*((p:ℝ)^2)⁻¹)) := (exp_sum ..).symm
    _ ≤ _ := by
      have hmert := hK X hX
      have hv : (∑ p ∈ primesTo X, ((p:ℝ)^2)⁻¹) ≤ V := hV.sum_le_tsum _ (fun _ _ => by positivity)
      have hId : (∑ p ∈ primesTo X, g p/p) + (∑ p ∈ primesTo X, (1-g p)/p) =
          primeMass (primesTo X) := by
        rw [← sum_add_distrib,primeMass]
        apply sum_congr rfl
        intro p _
        ring
      conv_rhs => rw [← exp_log (log_pos (show 1 < X by linarith))]
      rw [← exp_add,← exp_add,exp_le_exp,sum_add_distrib,← mul_sum]
      linarith only [hv,hmert,hId]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.ElementaryMean
namespace AllScalesEPSElliott
open Finset Real
noncomputable section

theorem elementary_halberstam_richert_upper (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ X : ℝ, 2 ≤ X → ∀ g : ℕ → ℝ, g 1 = 1 →
    (∀ n, 0 < n → g n ∈ Set.Icc 0 1) →
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a*g b) →
    (1/X)*(∑ n ∈ Icc 1 ⌊X⌋₊, g n) ≤ C*exp (-(∑ p ∈ primesTo X, (1-g p)/p)) := by
  obtain ⟨A,hA,hlog⟩ := elementary_log_moment hθ
  obtain ⟨B,hB,hEuler⟩ := elementary_harmonic_moment hM
  refine ⟨(A+1)*B,by positivity,?_⟩
  intro X hX g hg1 hg hm
  have hXp : 0 < X := by linarith
  have hl : 0 < log X := log_pos (by linarith)
  let S := Icc 1 ⌊X⌋₊
  let Δ := ∑ p ∈ primesTo X, (1-g p)/p
  have h₁ := hlog g hg hm X (by linarith)
  change (∑ n ∈ S, g n*log n) ≤ A*X*(∑ n ∈ S, g n/n) at h₁
  have h₂ := hEuler g hg1 hg hm X hX
  change (∑ n ∈ S, g n / n) ≤ B*log X*exp (-Δ) at h₂
  have h₃ : (∑ n ∈ S, g n)*log X ≤
      (∑ n ∈ S, g n*log n) + X*(∑ n ∈ S, g n/n) := by
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hnpos := (mem_Icc.mp hn).1
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hnpos
    have ht := log_le_sub_one_of_pos (div_pos hXp hnr)
    rw [log_div hXp.ne' hnr.ne'] at ht
    have hineq : log X ≤ log n + X/n := by linarith only [ht]
    calc
      _ ≤ g n*(log n+X/n) := mul_le_mul_of_nonneg_left hineq (hg n hnpos).1
      _ = _ := by ring
  have h₄ : (∑ n ∈ S, g n)*log X ≤ ((A+1)*X)*(B*log X*exp (-Δ)) := by
    calc
      _ ≤ A*X*(∑ n ∈ S, g n/n) + X*(∑ n ∈ S, g n/n) := by linarith only [h₃,h₁]
      _ = ((A+1)*X)*(∑ n ∈ S, g n/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  change (1/X)*(∑ n ∈ S, g n) ≤ (A+1)*B*exp (-Δ)
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ hXp]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ _ := h₄
    _ = _ := by ring

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.CaseOne
namespace AllScalesEPSElliott
open Real Finset
noncomputable section

theorem case1_large_defect_unnormalized (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (X L lam : ℝ), 2 ≤ X → 0 < L →
    ∀ (f₁ f₂ : ℕ → ℂ), IsOneBoundedMultiplicative f₁ → IsOneBoundedMultiplicative f₂ →
    lam * log L ≤ max (amplitudeDefect f₁ X) (amplitudeDefect f₂ X) →
    ∀ (h l : ℕ) (b : ℤ), (1/X) * ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤
      C*L^(-lam) + h/X := by
  obtain ⟨C,hC,hMean⟩ := elementary_halberstam_richert_upper hθ hM
  refine ⟨C,hC,?_⟩
  intro X L lam hX hL f₁ f₂ h₁ h₂ hdef h l b
  have hx : 0 < X := by linarith
  have hsingle (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
      (hδ : lam * log L ≤ amplitudeDefect f X) :
      (1/X)*(∑ n ∈ Icc 1 ⌊X⌋₊, ‖f n‖) ≤ C*L^(-lam) := by
    have he := hMean X hX (fun n => ‖f n‖) (by simp [hf.1])
      (fun n hn => ⟨norm_nonneg _,hf.2.1 _ hn⟩)
      (fun a b ha hb hc => by rw [hf.2.2 _ _ ha hb hc,norm_mul])
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [rpow_def_of_pos hL,exp_le_exp]
    change -amplitudeDefect f X ≤ _
    linarith only [hδ]
  have hbnd := elliottProgressionSum_norm_bounds h₁ h₂ X h l b
  rcases le_max_iff.mp hdef with hd | hd
  · have hu := (mul_le_mul_of_nonneg_left hbnd.1 (by positivity : 0 ≤ 1/X)).trans (hsingle _ h₁ hd)
    exact hu.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hx.le))
  · have hu := mul_le_mul_of_nonneg_left hbnd.2 (by positivity : 0 ≤ 1/X)
    rw [mul_add] at hu
    exact hu.trans (add_le_add (hsingle _ h₂ hd) (by rw [one_div,inv_mul_eq_div]))

theorem case1_large_defect_normalized (hθ : ModFiveThetaInput) (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ (X L lam ε β : ℝ), 2 ≤ X → 1 ≤ L → L ≤ X →
    lam + 1/100 ≤ 1 → ε + β ≤ lam →
    ∀ (f₁ f₂ : ℕ → ℂ), IsOneBoundedMultiplicative f₁ → IsOneBoundedMultiplicative f₂ →
    lam * log L ≤ max (amplitudeDefect f₁ X) (amplitudeDefect f₂ X) →
    ∀ (h l : ℕ) (b : ℤ), (h:ℝ) ≤ L^(1/100:ℝ) → (l:ℝ) ≤ L^ε →
    (l/X)*‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ C*L^(-β) := by
  obtain ⟨C,hC,he⟩ := case1_large_defect_unnormalized hθ hM
  refine ⟨C+1,by positivity,?_⟩
  intro X L lam ε β hX hL hLX hlam hβε f₁ f₂ h₁ h₂ hd h l b hh hl
  have hx : 0 < X := by linarith
  have hLp : 0 < L := by linarith
  have hshift : (h:ℝ)/X ≤ L^(-lam) := by
    rw [rpow_neg hLp.le,← one_div,div_le_div_iff₀ hx (rpow_pos_of_pos hLp _),one_mul]
    calc
      _ ≤ L^(1/100:ℝ)*L^lam := mul_le_mul_of_nonneg_right hh (rpow_nonneg hLp.le _)
      _ = L^(lam+1/100) := by rw [rpow_add hLp,mul_comm]
      _ ≤ L^((1:ℝ)) := rpow_le_rpow_of_exponent_le hL hlam
      _ ≤ X := by simpa using hLX
  have hu := he X L lam hX hLp f₁ f₂ h₁ h₂ hd h l b
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f₁ f₂ X h l b‖) := by ring
    _ ≤ L^ε*((C+1)*L^(-lam)) := by
      apply mul_le_mul hl _ (by positivity) (rpow_nonneg hLp.le _)
      linarith only [hu,hshift]
    _ = (C+1)*L^(ε-lam) := by rw [sub_eq_add_neg,rpow_add hLp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.RateAssembly
namespace AllScalesEPSElliott
open Filter Real
noncomputable section

theorem rate_of_small_defect_estimate (hθ : ModFiveThetaInput) (hM : MertensInput)
    {A lam K : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam) (hlam' : lam ≤ 1/100) (hK : 0 < K)
    (hcase : ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (f g : ℕ → ℂ) (h l : ℕ) (b : ℤ),
      L = elliottScaleL A (1/40) f X → 3 ≤ X →
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      1 ≤ h → (h:ℝ) ≤ L^(1/100:ℝ) → 1 ≤ l → (l:ℝ) < L^lam →
      max (amplitudeDefect f X) (amplitudeDefect g X) < lam*log L →
      (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ K*L^(-lam)) :
    ∃ C > (0:ℝ), ElliottUnnormalizedRate A lam C := by
  obtain ⟨C₁,h₁,H₁⟩ := case1_large_defect_unnormalized hθ hM
  obtain ⟨L₀,h₀⟩ := eventually_atTop.mp hcase
  let T := max 1 L₀
  have hT : 1 ≤ T := le_max_left ..
  have hT' : 0 < T^lam := rpow_pos_of_pos (zero_lt_one.trans_le hT) _
  let C := max (max K (C₁+1)) (max 2 (T^lam))
  refine ⟨C,lt_of_lt_of_le hK ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro X hX f g hf hg h l b hh hcap hl
  let L := elliottScaleL A (1/40) f X
  have hXp : 0 < X := by linarith
  obtain ⟨hL,hLX,_⟩ := elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1/40:ℝ))
    (fun p hp => hf.2.1 p hp.pos)
  change 1 ≤ L at hL
  change L ≤ X at hLX
  change (h:ℝ) ≤ L^_ at hcap
  change _ ≤ C*L^(-lam)
  have hLp := zero_lt_one.trans_le hL
  have hpow : 0 ≤ L^(-lam) := rpow_nonneg hLp.le _
  have hle (D : ℝ) (hd : D ≤ C) : D*L^(-lam) ≤ C*L^(-lam) :=
    mul_le_mul_of_nonneg_right hd hpow
  by_cases small : L < T
  · have hb := (elliottProgressionSum_norm_bounds hf hg X h l b).1
    have hsum : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖f n‖) ≤ X := by
      have hh := Finset.sum_le_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => hf.2.1 n (Finset.mem_Icc.mp hn).1)
      simpa [Nat.card_Icc] using hh.trans (show (∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, (1:ℝ)) ≤ X by
        simpa [Nat.card_Icc] using Nat.floor_le hXp.le)
    have hunit : (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ 1 := by
      rw [one_div,inv_mul_eq_div,div_le_one hXp]
      exact hb.trans hsum
    refine hunit.trans (le_trans ?_ (hle _ ((le_max_right ..).trans (le_max_right ..))))
    rw [rpow_neg hLp.le, ← div_eq_mul_inv,one_le_div (rpow_pos_of_pos hLp _)]
    exact rpow_le_rpow hLp.le small.le hlam.le
  have hshift : (h:ℝ)/X ≤ L^(-lam) := by
    rw [rpow_neg hLp.le, ← one_div, div_le_div_iff₀ hXp (rpow_pos_of_pos hLp lam),one_mul]
    calc
      _ ≤ L^(1/100:ℝ)*L^lam := mul_le_mul_of_nonneg_right hcap (rpow_nonneg hLp.le _)
      _ ≤ L^(1:ℝ) := by rw [← rpow_add hLp]; exact rpow_le_rpow_of_exponent_le hL (by linarith)
      _ ≤ X := by simpa using hLX
  by_cases big : L^lam ≤ (l : ℝ)
  · have H := large_modulus_unnormalized hXp hLp hf.2.1 hg.2.1 h l b big
    have h1 : (1:ℝ)/X ≤ h/X := by gcongr; exact_mod_cast hh
    have HC := hle 2 ((le_max_left ..).trans (le_max_right ..))
    linarith only [H,h1,hshift,HC]
  by_cases hd : lam*log L ≤ max (amplitudeDefect f X) (amplitudeDefect g X)
  · have H := H₁ X L lam (by linarith) hLp f g hf hg hd h l b
    have HC := hle (C₁+1) ((le_max_right ..).trans (le_max_left ..))
    linarith only [H,hshift,HC]
  exact (h₀ L ((le_max_right ..).trans (le_of_not_gt small)) X f g h l b rfl hX hf hg hh hcap hl
    (lt_of_not_ge big) (lt_of_not_ge hd)).trans (hle K ((le_max_left ..).trans (le_max_left ..)))

theorem normalized_of_uniform_rate {A lam C X : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam)
    (hC : 0 ≤ C) (rate : ElliottUnnormalizedRate A lam C) (hX : 3 ≤ X) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (h l : ℕ) (b : ℤ) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hh' : (h:ℝ) ≤ (elliottScaleL A (1/40) f X)^(1/100 : ℝ))
    (hl' : (l:ℝ) ≤ (elliottScaleL A (1/40) f X)^(lam/4)) :
    (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ C * (
      exp (-(1/40) * (lam/2) * elliottMStar f X) + (log X)^(-(lam/2)/A)) := by
  let L := elliottScaleL A (1/40) f X
  have hL := (elliott_scale_range hX hA (by norm_num : (0:ℝ) ≤ 1/40) (fun p hp => hf.2.1 p hp.pos)).1
  have hXp : 0 < X := by linarith
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f g X h l b‖) := by ring
    _ ≤ L^(lam/4)*(C*L^(-lam)) :=
      mul_le_mul hl' (rate X hX f g hf hg h l b hh hh' hl) (by positivity) (rpow_nonneg (by linarith : 0 ≤ L) _)
    _ = C*L^(lam/4-lam) := by rw [sub_eq_add_neg,rpow_add (zero_lt_one.trans_le hL)]; ring
    _ ≤ C*L^(-(lam/2)) := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (by linarith)) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (elliott_scale_rhs (by linarith) (by positivity) f) hC

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.FixedRate
namespace AllScalesEPSElliott
open Real
noncomputable section

theorem fixed_h_l_of_rate {A lam C : ℝ} (hA : 1000 ≤ A) (hlam : 0 < lam)
    (hlam' : lam ≤ 1/100) (hC : 0 < C) (rate : ElliottUnnormalizedRate A lam C)
    (h l : ℕ) (hh : 1 ≤ h) (hl : 1 ≤ l) :
    ∃ K > (0:ℝ), ∀ (X : ℝ), 3 ≤ X → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g → ∀ b : ℤ,
        (l/X)*‖elliottProgressionSum f g X h l b‖ ≤ K * (exp (-(1/40)*(lam/2)*elliottMStar f X)
          + (log X)^(-(lam/2)/A)) := by
  have hhr : (0:ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  have hlr : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
  refine ⟨(l:ℝ)*(C+h),by positivity,?_⟩
  intro X hX f g hf hg b
  let L := elliottScaleL A (1/40) f X
  have hL := (elliott_scale_range hX (by linarith only [hA]) (by norm_num : 0 ≤ (1/40:ℝ))
    (fun p hp => hf.2.1 p hp.pos)).1
  change 1 ≤ L at hL
  have hLp := zero_lt_one.trans_le hL
  have hXp : 0 < X := by linarith
  have H : (1/X)*‖elliottProgressionSum f g X h l b‖ ≤ (C+h)*L^(-(lam/2)) := by
    by_cases hok : (h:ℝ) ≤ L^(1/100 : ℝ)
    · exact (rate X hX f g hf hg h l b hh hok hl).trans (mul_le_mul
        (le_add_of_nonneg_right hhr.le) (rpow_le_rpow_of_exponent_le hL (by linarith))
        (rpow_nonneg hLp.le _) (by positivity))
    · have hb := (elliottProgressionSum_norm_bounds hf hg X h l b).1
      have he : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖f n‖) ≤ X := by
        refine (Finset.sum_le_sum (fun n hn => hf.2.1 n (Finset.mem_Icc.mp hn).1)).trans ?_
        simpa [Nat.card_Icc] using Nat.floor_le hXp.le
      have hh' := (rpow_le_rpow_of_exponent_le hL (by linarith : lam/2 ≤ 1/100)).trans (le_of_not_ge hok)
      apply le_trans (b := 1)
      · rw [one_div,inv_mul_eq_div,div_le_one hXp]
        exact hb.trans he
      · rw [rpow_neg hLp.le, ← div_eq_mul_inv,one_le_div (rpow_pos_of_pos hLp _)]
        linarith
  calc
    _ = (l:ℝ)*((1/X)*‖elliottProgressionSum f g X h l b‖) := by ring
    _ ≤ (l:ℝ)*((C+h)*L^(-(lam/2))) := mul_le_mul_of_nonneg_left H hlr.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (elliott_scale_rhs (by linarith) (by positivity) f) (by positivity)

end
end AllScalesEPSElliott
