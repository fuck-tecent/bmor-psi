import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurPrimeDefs
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsLevel

/- TwoSchurPrimeKernel -/
section

/-! Partially completed Fejér kernels. Adapted from kronos-00,
LinnikK3GrhOutsideL2Mass.BadMinorArc, boxRow_spectrum and rowDeviation.
A real shift is kept in both phases. The second short variable remains
restricted throughout, so a nonzero frequency only pays for prime divisors. -/
namespace Lin2.SchurPrime
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open LinnikK3Outside.BadMinorArc (T fejer fejer_nonneg fejer_even fejer_continuous
  tent tent_zero tent_range mem_band fejer_expansion dirichletBlock)
open Schur (phase_eq sym circ circ_coe sym_eq int_on val_cont modes dirichlet_eq)
noncomputable section
variable {N : ℕ} {A : Set ℝ}

def kernel (M : ℕ) (I R : Finset ℕ) (s x y : ℝ) : ℝ :=
  ∑ n ∈ I, ∑ p ∈ R, fejer (2*M) ((n:ℤ) • ((x+s:ℝ):T) - (p:ℤ) • ((y+s:ℝ):T))

theorem kernel_cont (M : ℕ) (I R : Finset ℕ) (s : ℝ) :
    Continuous (Function.uncurry (kernel M I R s)) := by
  unfold kernel Function.uncurry
  exact continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun p _ =>
    (fejer_continuous _).comp (by fun_prop)

theorem kernel_nn (M : ℕ) (I R : Finset ℕ) (s x y : ℝ) :
    0 ≤ kernel M I R s x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejer_nonneg _ _

theorem kernel_symm (M : ℕ) (R : Finset ℕ) (s x y : ℝ) :
    kernel M R R s x y = kernel M R R s y x := by
  unfold kernel
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
  rw [← neg_sub, fejer_even]

theorem kernel_mono (M : ℕ) {I R : Finset ℕ} (hR : R ⊆ I) (s x y : ℝ) :
    kernel M R R s x y ≤ kernel M I R s x y :=
  sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => sum_nonneg fun _ _ => fejer_nonneg _ _

def row (M Z : ℕ) (R : Finset ℕ) (s : ℝ) (P : Detector N A) (x : ℝ) : ℝ :=
  ∫ y in line, kernel M (Ico Z (2*Z)) R s x y * P.val y

def coeff (P : Detector N A) (s : ℝ) (r : ℤ) : ℂ :=
  fourier (-r) (s:T) * sym P r

theorem coeff_norm (P : Detector N A) (s : ℝ) (r : ℤ) :
    ‖coeff P s r‖ = ‖sym P r‖ := by
  rw [coeff, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

private theorem coeff_integral (P : Detector N A) (s : ℝ) (r : ℤ) :
    (∫ y in line, fourier (-r) ((y+s:ℝ):T) * (P.val y:ℂ)) = coeff P s r := by
  have hh : (∫ y in line, fourier (-r) (y:T) * (P.val y:ℂ)) = sym P r := by
    rw [← sym_eq P, LinnikK3Outside.BadMinorArc.boxSymbol, fourierCoeff,
      AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.integral_preimage 0, zero_add]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [circ_coe, smul_eq_mul]
  rw [coeff, ← hh, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [AddCircle.coe_add, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

private theorem fourier_sub_smul (r a b : ℤ) (x y : T) :
    fourier r (a • x - b • y) =
      fourier (r*a) x * fourier (-(r*b)) y := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, smul_smul,
    AddCircle.toCircle_add, Circle.coe_mul, neg_zsmul]

theorem row_spectrum (M Z : ℕ) (R : Finset ℕ) (s : ℝ) (P : Detector N A) (x : ℝ) :
    (row M Z R s P x : ℂ) = ∑ n ∈ Ico Z (2*Z), ∑ p ∈ R,
      ∑ r ∈ Schur.allModes M, ((tent (2*M) r : ℂ) * fourier (r*(n:ℤ)) ((x+s:ℝ):T)) *
        coeff P s (r*(p:ℤ)) := by
  let I := Ico Z (2*Z)
  let J := Schur.allModes M
  let F (n p : ℕ) (r : ℤ) (y : ℝ) :=
    ((tent (2*M) r : ℂ) * fourier (r*(n:ℤ)) ((x+s:ℝ):T)) *
      (fourier (-(r*(p:ℤ))) ((y+s:ℝ):T) * (P.val y : ℂ))
  have hF (n p : ℕ) (r : ℤ) : IntegrableOn (F n p r) line := by
    apply int_on (Set.Subset.refl _)
    have hc := val_cont P
    unfold F
    fun_prop
  have hsum (y : ℝ) : ((kernel M I R s x y * P.val y : ℝ) : ℂ) =
      ∑ n ∈ I, ∑ p ∈ R, ∑ r ∈ J, F n p r y := by
    simp only [kernel, Complex.ofReal_mul, Complex.ofReal_sum, J, Schur.allModes, sum_mul,
      fejer_expansion]
    refine sum_congr rfl fun n _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    unfold F
    rw [fourier_sub_smul]
    ring
  rw [row, ← integral_complex_ofReal]
  refine (integral_congr_ae (ae_of_all _ hsum)).trans ?_
  rw [integral_finsetSum I (fun n _ => integrable_finsetSum R (fun p _ =>
    integrable_finsetSum J (fun r _ => hF n p r)))]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum R (fun p _ => integrable_finsetSum J (fun r _ => hF n p r))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum J (fun r _ => hF n p r)]
  refine sum_congr rfl fun r _ => ?_
  dsimp only [F]
  rw [integral_const_mul, coeff_integral]
private theorem norm_short_side (Z : ℕ) (r : ℤ) (x : T) :
    ‖∑ n ∈ Ico Z (2*Z), fourier (r*(n:ℤ)) x‖ = ‖dirichletBlock Z (r • x)‖ := by
  have h :
      (∑ n ∈ Ico Z (2*Z), fourier (r*(n:ℤ)) x) =
      fourier (r*(Z:ℤ)) x * dirichletBlock Z (r • x) := by
    rw [dirichletBlock, mul_sum]
    refine sum_bij (fun n _ ↦ n-Z) ?_ ?_ ?_ ?_
    · intro n hn
      rw [mem_Ico] at hn
      exact mem_range.mpr (by omega)
    · intro a ha b hb he
      rw [mem_Ico] at ha hb
      omega
    · intro n hn
      have hh := mem_range.mp hn
      exact ⟨n+Z,mem_Ico.mpr (by omega),by omega⟩
    · intro n hn
      have hcast : ((n-Z : ℕ) : ℤ) = (n:ℤ) - Z := by
        exact Nat.cast_sub (mem_Ico.mp hn).1
      have hc : fourier ((n-Z : ℕ) : ℤ) (r • x) =
          fourier (((n-Z : ℕ) : ℤ)*r) x := by simp only [fourier_apply, smul_smul]
      rw [hc, ← fourier_add]
      simp only [fourier_apply, hcast]
      have he : r*(n:ℤ) = r*(Z:ℤ)+((n:ℤ)-Z)*r := by ring
      rw [he]
  rw [h, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

theorem row_bound {M : ℕ} (hM : 0 < M) {Z : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Ico Z (2*Z)) (s : ℝ) (P : Detector N A) (x : ℝ) :
    row M Z R s P x ≤ (Z:ℝ)^2 * ‖P.coeff 0‖ +
      ∑ p ∈ R, ∑ r ∈ modes M, ‖sym P (r*(p:ℤ))‖ * ‖B Z ((r.natAbs:ℝ)*(x+s))‖ := by
  have hzero : (0:ℤ) ∈ Schur.allModes M := mem_band.mpr (by change 0 < 2*M; omega)
  let J := modes M
  let I := Ico Z (2*Z)
  have he :
      (row M Z R s P x : ℂ) = ((Z:ℂ)*R.card) * coeff P s 0 +
        ∑ p ∈ R, ∑ r ∈ J, ((tent (2*M) r : ℂ) * coeff P s (r*(p:ℤ))) *
          ∑ n ∈ I, fourier (r*(n:ℤ)) ((x+s:ℝ):T) := by
    rw [row_spectrum, show Schur.allModes M = insert 0 J from (insert_erase hzero).symm]
    have hJ : 0 ∉ J := notMem_erase _ _
    simp only [sum_insert hJ, zero_mul, tent_zero (show 0 < 2*M by omega),
      Complex.ofReal_one, fourier_zero, one_mul, sum_add_distrib, sum_const,
      Nat.card_Ico, show 2*Z-Z = Z by omega, nsmul_eq_mul]
    congr 1
    · ring
    · rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  refine (Complex.re_le_norm (row M Z R s P x : ℂ)).trans ?_
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hcard : (R.card:ℝ) ≤ (Z:ℝ) := by
      have hh := card_le_card hR
      rw [Nat.card_Ico] at hh
      exact_mod_cast (show R.card ≤ Z by omega)
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, coeff_norm,
      Schur.sym, ite_eq_left P.zero_mem, sq]
    gcongr
  · refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun r _ => ?_
    rw [norm_mul, norm_mul, norm_short_side, dirichlet_eq, coeff_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_range ..).1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (tent_range ..).2) (norm_nonneg _)

end
end Lin2.SchurPrime

end

/- TwoSchurPrimeRow -/
section

/-! Schur rows with fixed translate and prime second index. -/
namespace Lin2.SchurPrime
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open Schur (val_cont int_on int_pair sym modes)
noncomputable section
variable {N M Z : ℕ} {A : Set ℝ} {R : Finset ℕ}

theorem row_integrable (ha : A ⊆ line) (M Z : ℕ) (R : Finset ℕ) (s : ℝ) (P : Detector N A)
    {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => ‖f x‖ ^ 2 * row M Z R s P x) A := by
  have hg : Continuous (fun p : ℝ × ℝ => ‖f p.1‖ ^ 2 * (kernel M (Ico Z (2*Z)) R s p.1 p.2 * P.val p.2)) :=
    ((hf.comp continuous_fst).norm.pow 2).mul
      ((kernel_cont M (Ico Z (2*Z)) R s).mul ((val_cont P).comp continuous_snd))
  have h := (int_pair ha (Set.Subset.refl line) hg).integral_prod_left
  simp only [integral_const_mul] at h
  exact h

theorem count_pairs (hpR : ∀ p ∈ R, p.Prime) (M : ℕ) (h : ℤ) :
    ((R ×ˢ modes M).filter (fun i => h = i.2 * (i.1:ℤ))).card ≤
      h.natAbs.primeFactors.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨p,r⟩ hi
    obtain ⟨hpr,he⟩ := mem_filter.mp hi
    obtain ⟨hp,hr⟩ := mem_product.mp hpr
    change h = r * (p:ℤ) at he
    have hpl : 0 < p := (hpR _ hp).pos
    have hrn : r ≠ 0 := (mem_erase.mp hr).1
    have hn : (p:ℤ) ≠ 0 := by omega
    change p ∈ h.natAbs.primeFactors
    rw [Nat.mem_primeFactors]
    refine ⟨hpR _ hp, ?_⟩
    constructor
    · rw [he, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left p r.natAbs
    · rw [he]
      exact Int.natAbs_ne_zero.mpr (mul_ne_zero hrn hn)
  · rintro ⟨p,r⟩ hi ⟨q,s⟩ hj h
    change p = q at h
    subst q
    have hp : 0 < p := (hpR _ (mem_product.mp (mem_filter.mp hi).1).1).pos
    have hr : r * (p:ℤ) = s * (p:ℤ) := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    exact Prod.ext rfl (mul_right_cancel₀ (by omega : (p:ℤ) ≠ 0) hr)

theorem sym_total (hpR : ∀ p ∈ R, p.Prime) (M : ℕ) (P : Detector N A) :
    (∑ p ∈ R, ∑ r ∈ modes M, ‖sym P (r*(p:ℤ))‖) ≤
      ∑ h ∈ P.freq, (h.natAbs.primeFactors.card:ℝ) * ‖P.coeff h‖ := by
  have hh (q : ℤ) : ‖sym P q‖ =
      ∑ h ∈ P.freq, if h = q then ‖P.coeff h‖ else 0 := by
    rw [sum_ite_eq']
    unfold sym
    split <;> simp
  simp_rw [hh]
  rw [← sum_product', sum_comm]
  refine sum_le_sum fun h _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_pairs hpR M h) (norm_nonneg _)

theorem row_charge (hM : 0 < M) (hpR : ∀ p ∈ R, p.Prime)
    (hR : R ⊆ Ico Z (2*Z)) (s : ℝ)
    (hA : MeasurableSet A) (ha : A ⊆ line) (P : Detector N A)
    {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ}
    (h0 : (∫ x in A, ‖f x‖ ^ 2) ≤ K)
    (h1 : ∀ r : ℕ, 0 < r → r*Z ≤ N →
      (∫ x in A, ‖f x‖ ^ 2 * ‖B Z ((r:ℝ)*(x+s))‖) ≤ K) :
    (∫ x in A, ‖f x‖ ^ 2 * row M Z R s P x) ≤ K * P.primeCost Z := by
  have hK : 0 ≤ K := (integral_nonneg fun x => sq_nonneg ‖f x‖).trans h0
  let I := R
  let J := modes M
  let c := (Z:ℝ)^2 * ‖P.coeff 0‖
  let g := fun (p : ℕ) (r : ℤ) (x : ℝ) =>
    (‖f x‖ ^ 2 * ‖B Z ((r.natAbs:ℝ)*(x+s))‖) * ‖sym P (r*(p:ℤ))‖
  have ig (p : ℕ) (r : ℤ) : IntegrableOn (g p r) A := by
    apply int_on ha
    exact ((hf.norm.pow 2).mul ((continuous_B Z).comp
      (continuous_const.mul (continuous_id'.add continuous_const))).norm).mul continuous_const
  have i0 : IntegrableOn (fun x => ‖f x‖ ^ 2 * c) A :=
    int_on ha ((hf.norm.pow 2).mul continuous_const)
  have i1 (p : ℕ) : IntegrableOn (fun x => ∑ r ∈ J, g p r x) A :=
    integrable_finsetSum _ fun r _ => ig p r
  have hstep (p : ℕ) (hp : p ∈ I) (r : ℤ) (hr : r ∈ J) :
      (∫ x in A, g p r x) ≤ K * ‖sym P (r*(p:ℤ))‖ := by
    dsimp [g]
    rw [integral_mul_const]
    by_cases h : r * (p:ℤ) ∈ P.freq
    · have hn : r * (p:ℤ) ∈ P.freq := h
      have hs := P.small _ hn
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hs
      have hl := (Nat.mul_le_mul_left r.natAbs (mem_Ico.mp (hR hp)).1).trans hs
      exact mul_le_mul_of_nonneg_right (h1 _ (Int.natAbs_pos.mpr (mem_erase.mp hr).1) hl)
        (norm_nonneg _)
    · rw [sym, ite_eq_right h, norm_zero, mul_zero, mul_zero]
  calc
    _ ≤ ∫ x in A, (‖f x‖ ^ 2 * c + ∑ p ∈ I, ∑ r ∈ J, g p r x) := by
      refine setIntegral_mono_on (row_integrable ha M Z R s P hf)
        (i0.add (integrable_finsetSum I fun p _ => i1 p)) hA fun x _ => ?_
      apply (mul_le_mul_of_nonneg_left (row_bound hM hR s P x) (sq_nonneg ‖f x‖)).trans_eq
      simp only [mul_add, mul_sum, I, J, g, c, mul_comm, mul_left_comm]
    _ ≤ K * c + ∑ p ∈ I, ∑ r ∈ J, K * ‖sym P (r*(p:ℤ))‖ := by
      rw [integral_add i0 (integrable_finsetSum I fun p _ => i1 p), integral_mul_const,
        integral_finsetSum I (fun p _ => i1 p)]
      refine add_le_add (mul_le_mul_of_nonneg_right h0 (by unfold c; positivity)) ?_
      refine sum_le_sum fun p hp => ?_
      rw [integral_finsetSum J (fun r _ => ig p r)]
      exact sum_le_sum (hstep p hp)
    _ ≤ K * P.primeCost Z := by
      simp only [← mul_sum, Detector.primeCost, mul_add, c]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sym_total hpR M P) hK)

end
end Lin2.SchurPrime

namespace Lin2
open Finset

theorem primeFactors_le_log {n N : ℕ} (hn : n ≤ N) :
    n.primeFactors.card ≤ Nat.log 2 N := by
  by_cases hz : n = 0
  · simp [hz]
  apply Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ _ := (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd n)).trans hn

theorem Detector.primeCost_le {N Z : ℕ} {A : Set ℝ} {P : Detector N A}
    {η : ℝ} (h : P.good Z η) :
    P.primeCost Z ≤ ((Nat.log 2 N:ℝ)+1) * (Z:ℝ)^(1-η) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [primeCost, mul_add, total, mul_sum]
  refine add_le_add (le_mul_of_one_le_left (by positivity) (by simp)) ?_
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact le_trans (Nat.cast_le.mpr (primeFactors_le_log (P.small _ hi))) (by simp)

end Lin2

end

/- TwoSchurPrimeGram -/
section

/-! Shifted tests on a finite prime set. The Schur argument uses a
symmetric kernel before completing one side of the row.
Adapted from kronos-00, LinnikK3GrhOutsideL2Mass.BadMinorArc,
weightedModeTest and boxMode_lowRows. -/
namespace Lin2.SchurPrime
open Finset MeasureTheory
open LinnikK3Outside.BadMinorArc (T fejer tent fejer_expansion fejer_nonneg fejer_continuous)
open Schur (int_on int_pair allModes)
open scoped ComplexConjugate
noncomputable section

variable {A : Set ℝ}

def test (R : Finset ℕ) (s : ℝ) (c : ℕ → ℝ → ℂ) (r : ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ R, c n x * fourier (r*(n:ℤ)) ((x+s:ℝ):T)

theorem test_cont (R : Finset ℕ) (s : ℝ) (c : ℕ → ℝ → ℂ) (hc : ∀ n, Continuous (c n)) (r : ℤ) :
    Continuous (test R s c r) :=
  continuous_finsetSum _ (fun n _ => (hc n).mul ((fourier _).continuous.comp
    ((AddCircle.continuous_mk' 1).comp (continuous_id'.add continuous_const))))

private theorem split_smul (r a b : ℤ) (x y : T) :
    fourier r (a • x - b • y) =
      fourier (r*a) x * fourier (-(r*b)) y := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, smul_smul,
    AddCircle.toCircle_add, Circle.coe_mul, neg_zsmul]

def gram (M : ℕ) (R : Finset ℕ) (s : ℝ) (c : ℕ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ R, ∑ j ∈ R,
    (c n p.1 * conj (c j p.2)) * (fejer (2*M) ((n:ℤ) • ((p.1+s:ℝ):T) - (j:ℤ) • ((p.2+s:ℝ):T)) : ℂ)

theorem gram_cont (M : ℕ) (R : Finset ℕ) (s : ℝ) (c : ℕ → ℝ → ℂ) (hc : ∀ n, Continuous (c n)) :
    Continuous (gram M R s c) := by
  unfold gram
  refine continuous_finsetSum _ (fun n _ => continuous_finsetSum _ (fun j _ => ?_))
  exact (((hc n).comp continuous_fst).mul (Complex.continuous_conj.comp
    ((hc j).comp continuous_snd))).mul
    (Complex.continuous_ofReal.comp ((fejer_continuous (2*M)).comp (by fun_prop)))

theorem gram_eq (ha : A ⊆ line) (M : ℕ) (R : Finset ℕ) (s : ℝ) (c : ℕ → ℝ → ℂ)
    (hc : ∀ n, Continuous (c n)) :
    ((∑ r ∈ allModes M, tent (2*M) r * ‖∫ x in A, test R s c r x‖^2 : ℝ) : ℂ) =
      ∫ p, gram M R s c p ∂((volume.restrict A).prod (volume.restrict A)) := by
  let μ : Measure ℝ := volume.restrict A
  let H (r : ℤ) (p : ℝ × ℝ) := (tent (2*M) r : ℂ) * (test R s c r p.1 * conj (test R s c r p.2))
  have hH (r : ℤ) : Continuous (H r) := by
    exact continuous_const.mul (((test_cont R s c hc r).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((test_cont R s c hc r).comp continuous_snd)))
  have hRow (r : ℤ) : ((tent (2*M) r * ‖∫ x in A, test R s c r x‖^2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ, H r p ∂(μ.prod μ) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    dsimp only [H]
    rw [integral_const_mul,
      integral_prod_mul (test R s c r) (fun y => conj (test R s c r y)), integral_conj]
    unfold μ
    ring
  rw [Complex.ofReal_sum]
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun r _ => int_pair ha ha (hH r))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  have hpoint (r : ℤ) (n j : ℕ) :
      ((tent (2*M) r : ℂ) * ((c n p.1 * fourier (r*(n:ℤ)) ((p.1+s:ℝ):T)) *
        conj (c j p.2 * fourier (r*(j:ℤ)) ((p.2+s:ℝ):T)))) =
      (c n p.1 * conj (c j p.2)) *
        ((tent (2*M) r : ℂ) * fourier r ((n:ℤ) • ((p.1+s:ℝ):T) - (j:ℤ) • ((p.2+s:ℝ):T))) := by
    rw [map_mul, ← fourier_neg, split_smul]
    ring
  have hrow (r : ℤ) : H r p =
      ∑ n ∈ R, ∑ j ∈ R, ((tent (2*M) r : ℂ) *
        ((c n p.1 * fourier (r*(n:ℤ)) ((p.1+s:ℝ):T)) * conj (c j p.2 * fourier (r*(j:ℤ)) ((p.2+s:ℝ):T)))) := by
    unfold H test
    rw [map_sum, sum_mul]
    simp only [mul_sum]
  simp only [hrow, gram, fejer_expansion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact sum_congr rfl (fun r _ => hpoint r n j)

def quad (M : ℕ) (R : Finset ℕ) (s : ℝ) (f : ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  kernel M R R s p.1 p.2 * (‖f p.1‖ * ‖f p.2‖)

theorem quad_cont (M : ℕ) (R : Finset ℕ) (s : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (quad M R s f) :=
  (kernel_cont M R R s).mul ((hf.norm.comp continuous_fst).mul (hf.norm.comp continuous_snd))

theorem gram_le (ha : A ⊆ line) (M : ℕ) (R : Finset ℕ) (s : ℝ) (c : ℕ → ℝ → ℂ)
    (hc : ∀ n, Continuous (c n)) {f : ℝ → ℂ} (hf : Continuous f)
    (hb : ∀ n ∈ R, ∀ x, ‖c n x‖ ≤ ‖f x‖) :
    (∑ r ∈ allModes M, tent (2*M) r * ‖∫ x in A, test R s c r x‖^2) ≤
      ∫ p, quad M R s f p ∂((volume.restrict A).prod (volume.restrict A)) := by
  have hG := int_pair ha ha (gram_cont M R s c hc)
  have hrepr := congrArg Complex.re (gram_eq ha M R s c hc)
  have heq : (∫ p, gram M R s c p ∂((volume.restrict A).prod (volume.restrict A))).re =
      ∫ p, (gram M R s c p).re ∂((volume.restrict A).prod (volume.restrict A)) :=
    (integral_re hG).symm
  rw [Complex.ofReal_re, heq] at hrepr
  rw [hrepr]
  refine integral_mono (int_pair ha ha (Complex.continuous_re.comp (gram_cont M R s c hc))) (int_pair ha ha (quad_cont M R s hf))
    fun p => ?_
  refine (Complex.re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  unfold quad kernel
  simp only [sum_mul]
  apply sum_le_sum
  intro n hn
  refine (norm_sum_le ..).trans (sum_le_sum ?_)
  intro j hj
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejer_nonneg ..), Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hb n hn _) (hb j hj _) (norm_nonneg _) (norm_nonneg _)) (fejer_nonneg ..)

end
end Lin2.SchurPrime

end

/- TwoSchurPrime -/
section

/-! A direct dual Type II estimate. Based on the Fejér kernel argument
of kronos-00 in LinnikK3GrhOutsideL2Mass.BadMinorArc. We retain the
test function in the row integral and use the detector only on the other
coordinate. -/
namespace Lin2
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate
noncomputable section
namespace SchurPrime
open Schur (val_cont int_pair int_on)

theorem kernel_left_cont (M : ℕ) (I R : Finset ℕ) (s x : ℝ) :
    Continuous (kernel M I R s x) := by
  change Continuous (Function.uncurry (kernel M I R s) ∘ (fun y : ℝ => (x, y)))
  exact (kernel_cont M I R s).comp (continuous_const.prodMk continuous_id')

theorem kernel_left_le {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ line)
    (P : Detector N A) (M : ℕ) {Z : ℕ} {R : Finset ℕ} (hR : R ⊆ Ico Z (2*Z)) (s x : ℝ) :
    (∫ y in A, kernel M R R s x y) ≤ row M Z R s P x := by
  have hx := kernel_left_cont M R R s x
  have hp := (kernel_left_cont M (Ico Z (2*Z)) R s x).mul (val_cont P)
  calc
    _ ≤ ∫ y in A, kernel M (Ico Z (2*Z)) R s x y * P.val y := by
      refine setIntegral_mono_on (int_on ha hx) (int_on ha hp) hA fun y hy => ?_
      exact (kernel_mono M hR s x y).trans (le_mul_of_one_le_right (kernel_nn ..) (P.detects y hy))
    _ ≤ row M Z R s P x :=
      setIntegral_mono_set (int_on (Set.Subset.refl line) hp)
        (Filter.Eventually.of_forall fun y => mul_nonneg (kernel_nn ..) (P.nonneg y))
        (Filter.Eventually.of_forall fun _ => fun hy => ha hy)

theorem quad_le {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ line)
    (P : Detector N A) {f : ℝ → ℂ} (hf : Continuous f) (M : ℕ) {Z : ℕ} {R : Finset ℕ}
    (hR : R ⊆ Ico Z (2*Z)) (s : ℝ) :
    (∫ p, quad M R s f p ∂((volume.restrict A).prod (volume.restrict A))) ≤
      ∫ x in A, ‖f x‖ ^ 2 * row M Z R s P x := by
  let μ : Measure ℝ := volume.restrict A
  let g := fun p : ℝ × ℝ => kernel M R R s p.1 p.2 * ‖f p.1‖ ^ 2
  have hg : Continuous g := (kernel_cont M R R s).mul ((hf.norm.comp continuous_fst).pow 2)
  have ig : Integrable g (μ.prod μ) := int_pair ha ha hg
  have igs : Integrable (fun p => g p.swap) (μ.prod μ) := int_pair ha ha (hg.comp continuous_swap)
  have hsymm : (∫ p, g p.swap ∂(μ.prod μ)) = ∫ p, g p ∂(μ.prod μ) :=
    integral_prod_swap g
  have hsq : 2 * (∫ p, quad M R s f p ∂(μ.prod μ)) ≤
      (∫ p, g p ∂(μ.prod μ)) + ∫ p, g p.swap ∂(μ.prod μ) := by
    rw [← integral_const_mul, ← integral_add ig igs]
    refine integral_mono ((int_pair ha ha (quad_cont M R s hf)).const_mul 2) (ig.add igs) ?_
    intro p
    change 2 * (kernel M R R s p.1 p.2 * (‖f p.1‖ * ‖f p.2‖)) ≤
      kernel M R R s p.1 p.2 * ‖f p.1‖ ^ 2 + kernel M R R s p.2 p.1 * ‖f p.2‖ ^ 2
    rw [kernel_symm M R s p.2 p.1]
    nlinarith only [mul_nonneg (kernel_nn M R R s p.1 p.2) (sq_nonneg (‖f p.1‖ - ‖f p.2‖))]
  rw [hsymm] at hsq
  calc
    _ ≤ ∫ p, g p ∂(μ.prod μ) := by
      change (∫ p, quad M R s f p ∂(μ.prod μ)) ≤ _
      linarith only [hsq]
    _ ≤ _ := by
      rw [integral_prod g ig]
      refine integral_mono ig.integral_prod_left (row_integrable ha M Z R s P hf) ?_
      intro x
      change (∫ y in A, kernel M R R s x y * ‖f x‖ ^ 2) ≤ _
      rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (kernel_left_le hA ha P M hR s x) (sq_nonneg _)

end SchurPrime
open SchurPrime
open Schur (tent_pad int_on phase_eq)

theorem schur_prime {N M Z : ℕ} (hM : 0 < M) {R : Finset ℕ} (hR : R ⊆ Ico Z (2*Z))
    (hpR : ∀ p ∈ R, p.Prime) (s : ℝ)
    {a b : ℕ → ℂ} (hb : ∀ p ∈ R, ‖b p‖ ≤ 1)
    {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ line) (P : Detector N A)
    {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ}
    (h0 : (∫ x in A, ‖f x‖ ^ 2) ≤ K)
    (h1 : ∀ r : ℕ, 0 < r → r*Z ≤ N →
      (∫ x in A, ‖f x‖ ^ 2 * ‖B Z ((r:ℝ)*(x+s))‖) ≤ K) :
    ‖∫ x in A, conj (f x) * (∑ m ∈ Icc 1 M, ∑ p ∈ R,
      a m * b p * phase (((m*p:ℕ):ℝ)*(x+s)))‖ ^ 2 ≤
      2 * (∑ m ∈ Icc 1 M, ‖a m‖ ^ 2) * K * P.primeCost Z
    := by
  let c := fun (p : ℕ) (x : ℝ) => conj (f x) * b p
  have hc (p : ℕ) : Continuous (c p) :=
    (Complex.continuous_conj.comp hf).mul continuous_const
  have hb' (p : ℕ) (hp : p ∈ R) (x : ℝ) : ‖c p x‖ ≤ ‖f x‖ := by
    unfold c
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb p hp)
  let V := fun r : ℤ => ∫ x in A, test R s c r x
  have hpoint (x : ℝ) :
      conj (f x) * (∑ m ∈ Icc 1 M, ∑ p ∈ R,
        a m * b p * phase (((m*p:ℕ):ℝ)*(x+s))) =
      ∑ m ∈ Icc 1 M, a m * test R s c (m:ℤ) x := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [test, mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [phase_eq, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
    dsimp only [c]
    ring
  have hdual :
      (∫ x in A, conj (f x) * (∑ m ∈ Icc 1 M, ∑ p ∈ R,
        a m * b p * phase (((m*p:ℕ):ℝ)*(x+s)))) =
      ∑ m ∈ Icc 1 M, a m * V (m:ℤ) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall hpoint)).trans ?_
    have hi (m : ℕ) : IntegrableOn (fun x => a m * test R s c (m:ℤ) x) A :=
      int_on ha ((test_cont R s c hc (m:ℤ)).const_mul (a m))
    rw [integral_finsetSum (Icc 1 M) (fun m _ => hi m)]
    exact sum_congr rfl fun m _ => integral_const_mul ..
  have hu : ‖∑ m ∈ Icc 1 M, a m * V (m:ℤ)‖ ≤
      ∑ m ∈ Icc 1 M, ‖a m‖ * ‖V (m:ℤ)‖ := by
    simpa only [norm_mul] using (norm_sum_le (Icc 1 M) (fun m : ℕ => a m * V (m:ℤ)))
  have hv : (∑ m ∈ Icc 1 M, ‖V (m:ℤ)‖ ^ 2) ≤ 2 * (K * P.primeCost Z) :=
    (tent_pad hM V).trans (mul_le_mul_of_nonneg_left
      ((gram_le ha M R s c hc hf hb').trans
        ((quad_le hA ha P hf M hR s).trans (row_charge hM hpR hR s hA ha P hf h0 h1))) (by norm_num))
  rw [hdual]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq (Icc 1 M) (fun m => ‖a m‖)
    (fun m => ‖V (m:ℤ)‖)).trans ?_
  apply (mul_le_mul_of_nonneg_left hv (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  ring

end
end Lin2

end
