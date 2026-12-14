import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoDirectionPower
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureIntegral
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTilt
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressure

/- TwoWiener -/
section

/-!
Finite integer-frequency expansions for polynomial detectors. The coefficient bound
uses Parseval on the unit circle (Mathlib.Analysis.Polynomial.Fourier). Frequencies
are collected by summing on fibers, which can only decrease the sum of norms.
-/

namespace Lin2
open Finset LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate

theorem unit_coeff_le (p : Polynomial ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ M) (k : ℕ) : ‖p.coeff k‖ ≤ M := by
  by_cases hk : k ∈ p.support
  · apply (sq_le_sq₀ (norm_nonneg _) hM).mp
    refine le_trans (single_le_sum (f := fun i => ‖p.coeff i‖ ^ 2)
      (fun i _ => sq_nonneg _) hk) ?_
    rw [Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    apply Real.circleAverage_mono_on_of_le_circle ((p.continuous.norm.pow 2).continuousOn.circleIntegrable')
    intro x hx
    exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (hp x (by simpa using hx))
  · simpa [not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hk)] using hM

/-- A finite Fourier expansion of bandwidth D with absolute coefficient sum at most B. -/
def Wiener (f : ℝ → ℂ) (D : ℕ) (B : ℝ) : Prop :=
  ∃ c : ℤ → ℂ, (∀ x : ℝ, f x = ∑ h ∈ Icc (-(D:ℤ)) D, c h * phase ((h:ℝ)*x)) ∧
    (∑ h ∈ Icc (-(D:ℤ)) D, ‖c h‖) ≤ B

namespace Wiener

theorem collect {ι : Type*} (s : Finset ι) (n : ι → ℤ) (b : ι → ℂ)
    {f : ℝ → ℂ} {D : ℕ} {B : ℝ} (hd : ∀ i ∈ s, (n i).natAbs ≤ D)
    (hf : ∀ x : ℝ, f x = ∑ i ∈ s, b i * phase ((n i:ℝ)*x))
    (hb : (∑ i ∈ s, ‖b i‖) ≤ B) : Wiener f D B := by
  have hm : ∀ i ∈ s, n i ∈ Icc (-(D:ℤ)) D := by
    intro i hi
    have := hd i hi
    rw [mem_Icc]
    omega
  refine ⟨fun h => ∑ i ∈ s with n i = h, b i, ?_, ?_⟩
  · intro x
    rw [hf, ← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  · rw [← sum_fiberwise_of_maps_to hm] at hb
    exact (sum_le_sum fun h _ => norm_sum_le _ b).trans hb

theorem mono {f : ℝ → ℂ} {D E : ℕ} {B C : ℝ} (hf : Wiener f D B)
    (hd : D ≤ E) (hb : B ≤ C) : Wiener f E C := by
  obtain ⟨c, he, hc⟩ := hf
  apply collect (Icc (-(D:ℤ)) D) id c _ he (hc.trans hb)
  intro i hi
  rw [mem_Icc] at hi
  change i.natAbs ≤ E
  omega

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {D : ℕ} {B : ι → ℝ}
    (hf : ∀ i ∈ s, Wiener (f i) D (B i)) :
    Wiener (fun x => ∑ i ∈ s, f i x) D (∑ i ∈ s, B i) := by
  unfold Wiener at hf
  choose! c he hc using hf
  refine ⟨fun h => ∑ i ∈ s, c i h, ?_, ?_⟩
  · intro x
    simp only [sum_mul]
    rw [sum_comm (s := Icc (-(D:ℤ)) D)]
    exact sum_congr rfl fun i hi => he i hi x
  · refine (sum_le_sum fun h _ => norm_sum_le s (fun i => c i h)).trans ?_
    rw [sum_comm]
    exact sum_le_sum hc

theorem mul {f g : ℝ → ℂ} {D E : ℕ} {B C : ℝ}
    (hf : Wiener f D B) (hg : Wiener g E C) :
    Wiener (fun x => f x * g x) (D + E) (B * C) := by
  obtain ⟨b, hfb, hb⟩ := hf
  obtain ⟨c, hgc, hc⟩ := hg
  refine collect (Icc (-(D:ℤ)) D ×ˢ Icc (-(E:ℤ)) E) (fun i => i.1 + i.2)
    (fun i => b i.1 * c i.2) ?_ ?_ ?_
  · intro i hi
    simp only [mem_product, mem_Icc] at hi
    omega
  · intro x
    rw [hfb, hgc, sum_product, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [Int.cast_add, add_mul, phase_add]
    ring
  · rw [sum_product]
    simp_rw [norm_mul]
    rw [← sum_mul_sum]
    exact mul_le_mul hb hc (sum_nonneg fun _ _ => norm_nonneg _)
      (le_trans (sum_nonneg fun _ _ => norm_nonneg _) hb)

theorem pow_one {f : ℝ → ℂ} {D : ℕ} (hf : Wiener f D 1) (k : ℕ) :
    Wiener (fun x => f x ^ k) (k * D) 1 := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro x
      simp [phase]
    · simp
  | succ k ih =>
    simpa only [Nat.succ_mul, pow_succ, one_mul] using ih.mul hf

theorem poly {f : ℝ → ℂ} {D : ℕ} (hf : Wiener f D 1)
    (p : Polynomial ℂ) {M : ℝ} (hM : 0 ≤ M) (hp : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ M) :
    Wiener (fun x => p.eval (f x)) (p.natDegree * D) (((p.natDegree:ℝ)+1)*M) := by
  have hw : ∀ k : ℕ, ∃ c : ℤ → ℂ,
      (∀ x : ℝ, f x ^ k = ∑ h ∈ Icc (-(↑(k*D):ℤ)) (↑(k*D):ℤ), c h * phase ((h:ℝ)*x)) ∧
        (∑ h ∈ Icc (-(↑(k*D):ℤ)) (↑(k*D):ℤ), ‖c h‖) ≤ 1 := hf.pow_one
  choose c he hs using hw
  let A (k : ℕ) := Icc (-(↑(k*D):ℤ)) (↑(k*D):ℤ)
  refine collect ((range (p.natDegree+1)).sigma A) (fun i => i.2)
    (fun i => p.coeff i.1 * c i.1 i.2) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hk, hj⟩ := mem_sigma.mp hi
    have hm := Nat.mul_le_mul_right D (Nat.lt_succ_iff.mp (mem_range.mp hk))
    have := mem_Icc.mp hj
    omega
  · intro x
    rw [Polynomial.eval_eq_sum_range, sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [he, mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  · rw [sum_sigma]
    calc
      _ ≤ ∑ _k ∈ range (p.natDegree+1), M := by
        refine sum_le_sum fun k _ => ?_
        simp_rw [norm_mul]
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (hs k) (norm_nonneg _)).trans
          (by rw [mul_one]; exact unit_coeff_le p hM hp k)
      _ = _ := by simp

theorem projection (u : ℂ) (hu : ‖u‖ = 1) (L : ℕ) :
    Wiener (fun x => ((conj u * z L x).re : ℂ)) (2^(L+1)) 1 := by
  refine collect (Icc 1 L ×ˢ (univ : Finset Bool))
    (fun i => if i.2 then (jump i.1 : ℤ) else -(jump i.1 : ℤ))
    (fun i => ((if i.2 then conj u else u) * (L:ℂ)⁻¹) / 2) ?_ ?_ ?_
  · intro i hi
    have hi' := (mem_Icc.mp (mem_product.mp hi).1).2
    have h : jump i.1 ≤ 2^(L+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hi')
    split <;> simpa using h
  · intro x
    have he : ((conj u * z L x).re : ℂ) =
        (conj u * z L x + conj (conj u * z L x)) / 2 := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [he, sum_product]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast,
      Int.cast_neg, neg_mul, phase_neg, sum_add_distrib, ← mul_sum, z, map_mul, map_sum,
      map_inv₀, map_natCast, starRingEnd_self_apply]
    ring
  · rw [sum_product]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, norm_div, norm_mul,
      Complex.norm_conj, hu, norm_inv, Complex.norm_natCast, Complex.norm_ofNat, one_mul,
      sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    by_cases h : L = 0
    · simp [h]
    · have hL : (L:ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
      norm_num

end Wiener

theorem wiener_poly (p : Polynomial ℂ) (u : ℂ) (hu : ‖u‖ = 1) (L : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hp : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ M) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ), 0 ∈ s ∧
      (∀ h ∈ s, h.natAbs ≤ p.natDegree * 2^(L+1)) ∧
      (∀ x : ℝ, p.eval ((conj u * z L x).re : ℂ) = ∑ h ∈ s, c h * phase ((h:ℝ)*x)) ∧
      (∑ h ∈ s, ‖c h‖) ≤ ((p.natDegree:ℝ)+1)*M := by
  obtain ⟨c, he, hb⟩ := (Wiener.projection u hu L).poly p hM hp
  refine ⟨_, c, ?_, ?_, he, hb⟩
  · simp
  · intro h hh
    rw [mem_Icc] at hh
    omega

end Lin2

end

/- TwoDirectionSingle -/
section

/-! A single polynomial detector. The orthogonality argument is adapted
from TwoDetectI, following Conjectures.Goldbach.ContinuousParseval. -/

namespace Lin2
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate

private lemma int_phase (h : ℤ) : (∫ x in (0:ℝ)..1, phase ((h:ℝ)*x)) =
    if h = 0 then 1 else 0 := by
  by_cases h0 : h = 0
  · simp [h0, phase]
  have hc : (h:ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast h0)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  have he (x : ℝ) : phase ((h:ℝ)*x) =
      Complex.exp ((h:ℂ) * (2 * Real.pi * Complex.I) * (x:ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I, h0]

theorem Detector.norm_zero {N : ℕ} {A : Set ℝ} (P : Detector N A) :
    ‖P.coeff 0‖ = ∫ x in line, P.val x := by
  have he : ((∫ x in line, P.val x : ℝ) : ℂ) = P.coeff 0 := by
    rw [← integral_complex_ofReal, line, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [P.expansion]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, int_phase]
      simp [P.zero_mem]
    · intro i _
      exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _
  rw [← he, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg P.nonneg)]

namespace Pressure

def sector (u : ℂ) (r : ℝ) (L : ℕ) : Set ℝ :=
  {x | ((99785298/100000000)*r + (1/50)*u.re)/(1+1/50) ≤ (conj u * z L x).re}

private theorem unit_projection {u : ℂ} (hu : ‖u‖ = 1) (L : ℕ) (x : ℝ) :
    |(conj u * z L x).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, hu, one_mul]
  exact z_bound L x

theorem Test.single {α r : ℝ} {u : ℂ} (ht : Test α r u) (hu : ‖u‖ = 1)
    (ha : 0 ≤ α) (ha' : α ≤ 1) : DigitalOn α (sector u r) := by
  obtain ⟨p, T, B, G, A, hT, hb, hg, hA, hr, hx, hz⟩ := ht
  let P := p.map (algebraMap ℝ ℂ)
  obtain ⟨η, hη, hη', h⟩ := direction_power ha ha' hb hg hT P.natDegree
    (C := 1+10*(A.card:ℝ)) (by positivity)
  refine ⟨η, hη, hη', ?_⟩
  filter_upwards [h] with N hN Z hZ hZ'
  obtain ⟨k, hk, hkL, hfreq, hcost⟩ := hN Z hZ hZ'
  let F (x : ℝ) := p.eval (conj u * z (len N) x).re ^ k
  have hc : Continuous F := by
    unfold F
    exact Continuous.pow ((Polynomial.continuous p).comp (by unfold z phase; fun_prop)) _
  have hI : (∫ x in line, F x) ≤ Real.exp (-((k:ℝ)*T)*B) * (1+10*(A.card:ℝ)) := by
    apply integral_le hA hc (by positivity) hkL
    intro x
    obtain ⟨a, ha₀, ha₁⟩ := hx _ (unit_projection hu (len N) x)
    refine ⟨a, ha₀, ?_⟩
    unfold F
    rw [mul_assoc, Real.exp_nat_mul, ← hk.pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha₁ _
  have hcirc (w : ℂ) (hw : ‖w‖ = 1) :
      ‖(P ^ k).eval w‖ ≤ Real.exp ((k:ℝ)*T*G) := by
    rw [Polynomial.eval_pow, norm_pow, mul_assoc, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz w hw) _
  obtain ⟨s, c, h0, hs, he, hc'⟩ := wiener_poly (P^k) u hu (len N)
    (Real.exp_pos _).le hcirc
  rw [Polynomial.natDegree_pow] at hs hc'
  have hexp (x : ℝ) : (F x : ℂ) = ∑ i ∈ s, c i * phase ((i:ℝ)*x) := by
    rw [← he, Polynomial.eval_pow]
    unfold F P
    rw [Complex.ofReal_pow, Polynomial.eval_map]
    congr 1
    exact (Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) _).symm
  let D : Detector N (sector u r (len N)) :=
    ⟨F, s, c, h0, fun i hi => (hs i hi).trans hfreq, fun _ => hk.pow_nonneg _,
      fun _ hi => one_le_pow₀ (hr _ hi), hexp⟩
  refine ⟨D, ?_⟩
  rw [Detector.good, D.norm_zero]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hI (sq_nonneg _)) ?_) hcost
  rw [Nat.cast_mul] at hc'
  exact hc'

end Pressure
end Lin2

end

/- TwoDirectionCover -/
section

/-! Add detectors on a finite covering, extending each coefficient sequence by zero. -/

namespace Lin2
open Finset Filter LinnikK3Outside.SteppedVariance

private theorem merge_detectors {ι : Type} [Fintype ι] [Nonempty ι] {N Z : ℕ} {A : ι → Set ℝ}
    {S : Set ℝ} (h : ∀ x ∈ S, ∃ i, x ∈ A i) (D : ∀ i, Detector N (A i)) :
    ∃ E : Detector N S, (Z:ℝ)^2 * ‖E.coeff 0‖ + E.total ≤
      ∑ i, ((Z:ℝ)^2 * ‖(D i).coeff 0‖ + (D i).total) := by
  let F := univ.biUnion fun i => (D i).freq
  let V (x : ℝ) := ∑ i, (D i).val x
  let b (i : ι) (k : ℤ) := if k ∈ (D i).freq then (D i).coeff k else 0
  let c (k : ℤ) := ∑ i, b i k
  have hsub (i : ι) : (D i).freq ⊆ F :=
    fun _ hk => mem_biUnion.mpr ⟨i, mem_univ i, hk⟩
  have hsmall (k : ℤ) (hk : k ∈ F) : k.natAbs ≤ N := by
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hk
    exact (D i).small k hi
  have hnonneg (x : ℝ) : 0 ≤ V x := sum_nonneg fun i _ => (D i).nonneg x
  have hdet (x : ℝ) (hx : x ∈ S) : 1 ≤ V x := by
    obtain ⟨i, hi⟩ := h x hx
    exact ((D i).detects x hi).trans (single_le_sum
      (f := fun j => (D j).val x) (fun j _ => (D j).nonneg x) (mem_univ i))
  have hexp (x : ℝ) : (V x:ℂ) = ∑ k ∈ F, c k * phase ((k:ℝ)*x) := by
    simp only [V, c, Complex.ofReal_sum, sum_mul]
    rw [sum_comm (s := F)]
    refine sum_congr rfl fun i _ => ?_
    rw [(D i).expansion]
    apply sum_subset_zero_on_sdiff (hsub i)
    · intro k hk
      simp [b, (mem_sdiff.mp hk).2]
    · intro k hk
      simp [b, hk]
  have hcost : (∑ k ∈ F, ‖c k‖) ≤ ∑ i, (D i).total := by
    refine (sum_le_sum fun k _ => norm_sum_le univ (fun i => b i k)).trans ?_
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    symm
    apply sum_subset_zero_on_sdiff (hsub i)
    · intro k hk
      simp [b, (mem_sdiff.mp hk).2]
    · intro k hk
      simp [b, hk]
  have hzero : ‖c 0‖ ≤ ∑ i, ‖(D i).coeff 0‖ := by
    refine (norm_sum_le univ (fun i => b i 0)).trans_eq ?_
    exact sum_congr rfl fun i _ => by simp [b, (D i).zero_mem]
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h₀ : 0 ∈ F := hsub i (D i).zero_mem
  refine ⟨⟨V,F,c,h₀,hsmall,hnonneg,hdet,hexp⟩, ?_⟩
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hzero (sq_nonneg _)) hcost

theorem finite_cover {α r : ℝ} {ι : Type} [Fintype ι] [Nonempty ι]
    (A : ι → ℕ → Set ℝ) (h : ∀ L x, x ∈ band L r → ∃ i, x ∈ A i L)
    (hd : ∀ i, DigitalOn α (A i)) : Digital α r := by
  unfold DigitalOn at hd
  choose η hpos hle hD using hd
  obtain ⟨j, -, hj⟩ := univ.exists_min_image η univ_nonempty
  have hη : 0 < η j / 2 := half_pos (hpos j)
  refine ⟨η j / 2, hη, by linarith [hle j], ?_⟩
  filter_upwards [eventually_all.mpr hD, Pressure.absorb_const (Fintype.card ι) 0 hη]
    with N hN hcard Z hy hz
  choose D hgood using fun i => hN i Z hy hz
  obtain ⟨E, hE⟩ := merge_detectors (Z := Z) (A := fun i => A i (len N)) (h (len N)) D
  have hZ : 1 ≤ (Z:ℝ) := by
    have := Trunc.y_pos N
    exact_mod_cast (by omega : 1 ≤ Z)
  have hc : (Fintype.card ι:ℝ) ≤ (Z:ℝ)^(η j/2) := by simpa using hcard Z hy
  refine ⟨E, hE.trans ?_⟩
  calc
    _ ≤ ∑ _i : ι, (Z:ℝ)^(1-η j) := by
      refine sum_le_sum fun i hi => le_trans (hgood i) ?_
      exact Real.rpow_le_rpow_of_exponent_le hZ (sub_le_sub_left (hj i hi) 1)
    _ = (Fintype.card ι : ℝ) * (Z:ℝ)^(1-η j) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (Z:ℝ)^(η j/2) * (Z:ℝ)^(1-η j) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hZ)]; ring_nf

end Lin2

end

/- TwoDirection -/
section

/-! The upper semicircle tests and their conjugates cover the tilted level set. -/

namespace Lin2.Pressure
open scoped ComplexConjugate

theorem Test.conjugate {α r : ℝ} {u : ℂ} (h : Test α r u) : Test α r (conj u) := by
  obtain ⟨p,T,B,G,A,hT,hb,hg,hA,hp,hr,hc⟩ := h
  exact ⟨p,T,B,G,A,hT,hb,hg,fun a ha => (hA a ha).conjugate,
    by rw [Complex.conj_re]; exact hp,hr,hc⟩

theorem digital_of_tests {α r : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (h : ∀ i : Fin 25, Test α r (net[i.val]!).val) : Digital α r := by
  let v (j : Fin 25 × Bool) := if j.2 then conj (net[j.1.val]!).val else (net[j.1.val]!).val
  refine finite_cover (fun j => sector (v j) r) ?_ ?_
  · intro L x hx
    obtain ⟨i,b,hs⟩ := tilt_cover (L := L) (x := x) (s := r) hx
    refine ⟨(i,b), ?_⟩
    change ((99785298/100000000)*r + (1/50)*(v (i,b)).re)/(1+1/50) ≤
      (conj (v (i,b)) * z L x).re
    rw [show (v (i,b)).re = (net[i.val]!).val.re by cases b <;> simp [v]]
    exact hs
  · rintro ⟨i,b⟩
    have hn := Dir.norm_val (net_ok i.val i.isLt)
    cases b
    · exact (h i).single hn ha ha'
    · exact (h i).conjugate.single (by rw [Complex.norm_conj]; exact hn) ha ha'

end Lin2.Pressure

end
