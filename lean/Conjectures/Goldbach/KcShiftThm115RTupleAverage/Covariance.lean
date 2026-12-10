import Conjectures.Goldbach.KcShiftThm115RTupleAverage.UniformVaughanMain
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallEulerWeights
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairMoment

open Finset Filter KcShiftP71.TypeI

namespace KcShiftTuple

private theorem normalizer_ratio {z : ℝ} (hz : 4 ≤ z) {N : ℤ} (hN : N ≠ 0) (hzN : (N.natAbs:ℝ) ≤ z) :
    |EzM z N.natAbs / smallNormalizer z - 1| ≤ 2/z := by
  obtain ⟨_,_,hm⟩ := small_normalizer_bound
  have hU := (hm z (by linarith)).1
  have h := B5.EzM_close z hz N.natAbs (Int.natAbs_ne_zero.mpr hN) (fun p hp =>
    (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.dvd_of_mem_primeFactors hp) :
    (p:ℝ) ≤ N.natAbs).trans hzN)
  have he : KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 = smallNormalizer z := by
    rw [B5.PiP_P0_one]
    unfold smallNormalizer B5.aH
    rw [←prod_filter]
    congr 1
    ext p
    simp only [primesTo,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
    constructor
    · rintro ⟨_,hp,hz'⟩; exact ⟨⟨hp.pos,hz'⟩,hp⟩
    · rintro ⟨⟨_,hz'⟩,hp⟩; exact ⟨hz',hp,hz'⟩
  rw [he] at h
  rw [div_sub_one hU.ne',abs_div,abs_of_pos hU,div_le_iff₀ hU,mul_comm]; exact h

/-- The high-prime correction in a two-Vaughan or single-Vaughan main term.
The estimate is uniform in the higher cutoff, so both mixed orientations
use the same lower-cutoff main term. -/
theorem normalized_band (r : ℕ) (hr : r ≤ 2) {N : ℤ} (hN : N ≠ 0)
    {c b κ : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ L : ℝ in atTop, ∀ a : Fin r → ℕ, Function.Injective a →
      (∀ i, 0 < a i ∧ a i ≤ ⌈c*L^b⌉₊) →
      ∀ z : ℝ, L^κ ≤ z →
      |(EzM z N.natAbs / smallNormalizer z)^r *
        (∏ p ∈ range (⌊z⌋₊+1), if ⌊L^κ⌋₊ < p then tupleFactor N a p else 1) - 1| ≤ A/L^κ := by
  obtain ⟨C,hC,hband⟩ := uniform_euler_band r hN c b κ hc hb hκ
  refine ⟨4*C+6,by positivity,?_⟩
  filter_upwards [hband,(tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop
    (max 4 (N.natAbs:ℝ)))] with L hband hL
  intro a hi ha z hz
  let w := L^κ
  let t := EzM z N.natAbs/smallNormalizer z
  let F := ∏ p ∈ range (⌊z⌋₊+1), if ⌊w⌋₊ < p then tupleFactor N a p else 1
  have hw : 4 ≤ w := (le_max_left _ _).trans hL
  have hw0 : 0 < w := by linarith
  have hz' := hw.trans hz
  have hratio : |t-1| ≤ 2/w := (normalizer_ratio hz' hN (((le_max_right _ _).trans hL).trans hz)).trans
    (div_le_div_of_nonneg_left (by norm_num) hw0 hz)
  have hor : 2/w ≤ 1 := (div_le_one hw0).mpr (by linarith)
  obtain ⟨hl,hu⟩ := abs_le.mp (hratio.trans hor)
  have htp : 0 ≤ t := by linarith
  have ht : t ≤ 2 := by linarith
  have hbound : |t^r| ≤ 4 := by interval_cases r <;> simp [sq,abs_of_nonneg htp] <;> nlinarith [mul_self_le_mul_self htp ht]
  have hpow : |t^r-1| ≤ 6/w := by
    interval_cases r
    · simp; positivity
    · simpa using hratio.trans (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 6) hw0.le)
    · rw [show t^2-1 = (t-1)*(t+1) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ t+1)]
      exact (mul_le_mul hratio (by linarith : t+1 ≤ 3) (by linarith) (by positivity)).trans_eq (by ring)
  have hf : |F-1| ≤ C/w := hband a hi ha _
  change |t^r*F-1| ≤ _
  rw [show t^r*F-1 = t^r*(F-1)+(t^r-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul hbound hf (abs_nonneg _) (by norm_num)) hpow).trans_eq (by dsimp [w]; ring)

/-- Four correlations with a common main term control the off-diagonal
contribution even when a local factor makes that main term zero. -/
theorem covariance_from_correlations {ι : Type*} (Q : Finset ι) (ρ H₁ H₂ B₁ B₂ : ι → ℝ)
    (M x y z ε δ : ℝ) (hx : |x-1| ≤ δ) (hy : |y-1| ≤ δ) (hz : |z-1| ≤ δ)
    (hHH : |(∑ q ∈ Q, ρ q*H₁ q*H₂ q)-M*x| ≤ ε)
    (hHB : |(∑ q ∈ Q, ρ q*H₁ q*B₂ q)-M*y| ≤ ε)
    (hBH : |(∑ q ∈ Q, ρ q*B₁ q*H₂ q)-M*z| ≤ ε)
    (hBB : |(∑ q ∈ Q, ρ q*B₁ q*B₂ q)-M| ≤ ε) :
    |∑ q ∈ Q, ρ q*(H₁ q-B₁ q)*(H₂ q-B₂ q)| ≤ 4*ε+3*|M| * δ := by
  let mean := fun f g : ι → ℝ => ∑ q ∈ Q, ρ q*f q*g q
  let u := mean H₁ H₂-M*x
  let v := mean H₁ B₂-M*y
  let s := mean B₁ H₂-M*z
  let t := mean B₁ B₂-M
  have he : (∑ q ∈ Q, ρ q*(H₁ q-B₁ q)*(H₂ q-B₂ q)) =
      u-v-s+t+M*((x-1)-(y-1)-(z-1)) := by
    dsimp [u,v,s,t,mean]
    simp only [mul_sub,sub_mul,sum_sub_distrib]; ring
  rw [he]
  have hyz := (abs_sub ((x-1)-(y-1)) (z-1)).trans (add_le_add (abs_sub (x-1) (y-1)) (le_refl |z-1|))
  change |(x-1)-(y-1)-(z-1)| ≤ |x-1|+|y-1|+|z-1| at hyz
  have hxyz := hyz.trans (add_le_add (add_le_add hx hy) hz)
  have he₁ := (abs_sub u v).trans (add_le_add hHH hHB)
  have he₂ := (abs_sub (u-v) s).trans (add_le_add he₁ hBH)
  have he₃ := (abs_add_le (u-v-s) t).trans (add_le_add he₂ hBB)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add he₃ (mul_le_mul_of_nonneg_left hxyz (abs_nonneg M))).trans_eq (by ring)


/-- Exact normalized product between two sieve cutoffs. -/
theorem normalized_sieve_band {r : ℕ} (N : ℤ) (a : Fin r → ℕ) {w z : ℝ}
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    let F := fun p : ℕ => 1-((roots N a p).card:ℝ)/((p:ℝ)-1)
    (smallNormalizer z / smallNormalizer w)^r * (∏ p ∈ primesTo z \ primesTo w, F p) =
    ∏ p ∈ range (⌊z⌋₊+1), if ⌊w⌋₊ < p then tupleFactor N a p else 1 := by
  classical
  intro F
  let P := primesTo z \ primesTo w
  let g := fun p : ℕ => (1-1/(p:ℝ))⁻¹
  have hsub : primesTo w ⊆ primesTo z := by
    intro p hp; obtain ⟨hl,hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hl).1,(mem_Ioc.mp hl).2.trans (Nat.floor_mono hwz)⟩,hpr⟩
  have hfac : smallNormalizer z = (∏ p ∈ P, g p)*smallNormalizer w := (prod_sdiff hsub).symm
  obtain ⟨_,_,hpos⟩ := small_normalizer_bound
  rw [hfac,mul_div_cancel_right₀ _ (hpos w hw).1.ne',←prod_pow,←prod_mul_distrib]
  have hset : P = (range (⌊z⌋₊+1)).filter (fun p : ℕ => ⌊w⌋₊ < p ∧ p.Prime) := by
    ext p
    simp only [P, Finset.mem_sdiff, primesTo,mem_filter,mem_Ioc,mem_range,Nat.lt_succ_iff]
    by_cases hp : p.Prime
    · simp [hp, hp.pos]
    · simp [hp]
  rw [hset,prod_filter]
  apply prod_congr rfl; intro p _
  by_cases hp : p.Prime
  · have hp₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have h0 : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp₁.le)
    by_cases hh : ⌊w⌋₊ < p <;> simp [hp,hh,tupleFactor,g,F,inv_pow,mul_comm]
  · simp [hp,tupleFactor]


/-- After division by the small cutoff, the full and mixed Euler products
have the same low-prime main term. This identity includes a zero low factor. -/
theorem common_euler_main {r : ℕ} (N : ℤ) (a : Fin r → ℕ) {w z : ℝ}
    (hw : 2 ≤ w) (hwz : w ≤ z) (G : ℝ) :
    let F := ∏ p ∈ primesTo z \ primesTo w, (1-((roots N a p).card:ℝ)/((p:ℝ)-1))
    (G*F) * EzM z N.natAbs ^ r =
      (G*smallNormalizer w ^ r) * ((EzM z N.natAbs / smallNormalizer z)^r *
        (∏ p ∈ range (⌊z⌋₊+1), if ⌊w⌋₊ < p then tupleFactor N a p else 1)) := by
  intro F
  obtain ⟨_,_,hpos⟩ := small_normalizer_bound
  rw [← normalized_sieve_band N a hw hwz]
  dsimp only [F]
  rw [div_pow,div_pow]
  field_simp [(hpos w hw).1.ne',(hpos z (hw.trans hwz)).1.ne']

/-- Uniform replacement of one or both divisor main terms in the prime sum. -/
theorem pair_vaughan_main {ζ D : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1) (hD : 0 < D)
    {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    let L := Real.log x
    let z := Real.exp (L^ζ)
    let U := x^(1/10:ℝ)
    let E := EzM z N.natAbs
    ∀ (S : Finset ℕ) (f g : ℕ → ℕ), (∀ q ∈ S, 0 < f q ∧ (f q:ℝ) ≤ x) →
      (∀ q ∈ S, 0 < g q ∧ (g q:ℝ) ≤ x) → ∀ full : Bool,
      |(∑ q ∈ S, Bp z U (f q)*(if full then Bp z U (g q) else 1)) -
        S.card*(E*(if full then E else 1))| ≤ S.card*(C*L^(-D)) := by
  obtain ⟨B,hB,hsmall⟩ := small_normalizer_bound
  obtain ⟨A,hA,hmain⟩ := uniform_vaughan_main hζ hζ' (show 0 < D+1 by linarith) hN hne
  let K := A*(4*B+A)+A
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hmain,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ).comp Real.tendsto_log_atTop)).eventually
      (eventually_ge_atTop (max 4 (N.natAbs:ℝ)))] with x hmain hL hz
  intro L z U E S f g hf hg full
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hz4 : 4 ≤ z := (le_max_left _ _).trans hz
  have hUz := hsmall z (by linarith)
  have he := normalizer_ratio hz4 hN ((le_max_right _ _).trans hz)
  have hu : |E| ≤ 2*B*L := by
    change |E/smallNormalizer z-1| ≤ 2/z at he
    have h2 : 2/z ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h := abs_le.mp (he.trans h2)
    have hlow : 0 ≤ E/smallNormalizer z := by linarith
    have hhigh : E/smallNormalizer z ≤ 2 := by linarith
    rw [abs_of_nonneg (by simpa using (le_div_iff₀ hUz.1).mp hlow : 0 ≤ E)]
    have hh := (div_le_iff₀ hUz.1).mp hhigh
    have hlo : L^ζ ≤ L := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hζ'.le
    have hlog : Real.log z = L^ζ := Real.log_exp _
    rw [hlog] at hUz
    nlinarith [mul_le_mul_of_nonneg_left hlo hB.le]
  let t := L^(-(D+1))
  have ht : 0 ≤ t := Real.rpow_nonneg hL0.le _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have htL : t*L=L^(-D) := by
    rw [show t=L^(-(D+1)) from rfl,←Real.rpow_add_one hL0.ne']; congr 1; ring
  have hA' : A ≤ K := le_add_of_nonneg_left (by positivity)
  rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro q hq
  have one (n : ℕ) (hn : 0 < n ∧ (n:ℝ) ≤ x) : |Bp z U n-E| ≤ A*t := by
    simpa only [Bp_eq] using hmain n hn.1 hn.2
  have hf' := one _ (hf q hq)
  have hg' := one _ (hg q hq)
  have hK : A*(4*B+A) ≤ K := le_add_of_nonneg_right hA.le
  cases full
  · simp only [Bool.false_eq_true,↓reduceIte,mul_one]
    rw [←htL]
    exact hf'.trans ((mul_le_mul_of_nonneg_right hA' ht).trans
      (by nlinarith [mul_nonneg (mul_nonneg hA.le ht) (sub_nonneg.mpr hL),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hA') ht) hL0.le]))
  · simp only [↓reduceIte]
    have hbg := (abs_sub_abs_le_abs_sub (Bp z U (g q)) E).trans hg'
    have hbg' : |Bp z U (g q)| ≤ (2*B+A)*L := by
      nlinarith [mul_le_mul_of_nonneg_left ht1 hA.le,mul_le_mul_of_nonneg_left hL hA.le]
    rw [show Bp z U (f q)*Bp z U (g q)-E*E =
      (Bp z U (f q)-E)*Bp z U (g q)+E*(Bp z U (g q)-E) by ring,←htL]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul hf' hbg' (abs_nonneg _) (mul_nonneg hA.le ht))
      (mul_le_mul hu hg' (abs_nonneg _) (by positivity))).trans
    dsimp [K]; nlinarith [mul_nonneg (mul_nonneg hA.le ht) hL0.le]

end KcShiftTuple
