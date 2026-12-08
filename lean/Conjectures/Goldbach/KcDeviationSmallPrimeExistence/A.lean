import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareySingularSeries

/-!
K-C Prop 3W (small prime existence) under GRH (a theorem here: LFunction_eq_zero_re from Main).

Route: smoothed circle method with the short variable as the minor-arc variable.
* kA H = sum of kw t e(t a) over t in [1, H] (H = floor N^theta), minor arcs from
  VinogradovPolylogMinorSaving at level P = (Nat.log 2 (H+2))^20.
* kY X = sum of W(n/X) kw n e(n a) over [1, X], X = 4 floor N, W a smooth bump equal to 1 on
  [11/50, 39/50]; the model kYr replaces kw by the Ramanujan truncation krho P.
* Bessel: the mean square over n of (R(n) - M(n)) is at most the integral of |kA|^2 |kY - kYr|^2,
  which is O(X H^2 / log X) (minor arcs: Vinogradov; major arcs: SingleNGallagherMajorArcGrh).
* M(n) = H * kSp P n + small (GRH progressions), and kSp P n (= truncatedSingular) is at least
  S(n)/4 outside O(N / z) even n, z = Nat.log 4 P, which is of size loglog N.
-/

open Finset

noncomputable section

namespace KcSpe

-- @@ defs

/-- prime weight -/
def kw (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- additive character, definitionally SingleN2sMain.e -/
def kee (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- smooth bump centred at 1/2: equal to 1 on [11/50, 39/50], support (1/5, 4/5) -/
def kbump : ContDiffBump (1 / 2 : ℝ) := ⟨7 / 25, 3 / 10, by norm_num, by norm_num⟩

def kWb (x : ℝ) : ℝ := kbump x

/-- short prime exponential sum -/
def kA (H : ℕ) (α : ℝ) : ℂ := ∑ t ∈ Icc 1 H, (kw t : ℂ) * kee ((t : ℝ) * α)

/-- smoothed long prime exponential sum (the P of SingleNGallagherMajorArcGrh with W = kWb) -/
def kY (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, ((kWb ((n : ℝ) / (X : ℝ)) * kw n : ℝ) : ℂ) * kee ((n : ℝ) * α)

/-- smoothed sum of the weight alone -/
def kT (X : ℕ) (β : ℝ) : ℂ := ∑ n ∈ Icc 1 X, ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * kee ((n : ℝ) * β)

/-- Ramanujan sum c_r(n) (definitionally SingleN2sMain.ramanujanSum) -/
def kc (r n : ℕ) : ℂ :=
  ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), kee (((b * n : ℕ) : ℝ) / (r : ℝ))

/-- mu(r)/phi(r) as a complex number -/
def kmf (r : ℕ) : ℂ := ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ)

/-- truncated Ramanujan expansion of the von Mangoldt function -/
def krho (P n : ℕ) : ℂ := ∑ r ∈ Icc 1 P, kmf r * kc r n

/-- the model long sum -/
def kYr (P X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * krho P n * kee ((n : ℝ) * α)

/-- truncated singular series -/
def kSp (P n : ℕ) : ℂ := ∑ r ∈ Icc 1 P, kmf r ^ 2 * kc r n

/-- the two short convolutions of the statement and their models -/
def kRm (H n : ℕ) : ℝ := ∑ t ∈ Icc 1 H, kw t * kw (n - t)
def kRp (H n : ℕ) : ℝ := ∑ t ∈ Icc 1 H, kw t * kw (n + t)
def kMm (P H n : ℕ) : ℂ := ∑ t ∈ Icc 1 H, (kw t : ℂ) * krho P (n - t)
def kMp (P H n : ℕ) : ℂ := ∑ t ∈ Icc 1 H, (kw t : ℂ) * krho P (n + t)

/-- parameters -/
def kH (θ N : ℝ) : ℕ := Nat.floor (N ^ θ)
def kX (N : ℝ) : ℕ := 4 * Nat.floor N
def kP (H : ℕ) : ℕ := (Nat.log 2 (H + 2)) ^ 20
def kz (P : ℕ) : ℕ := Nat.log 4 P

theorem loglog_pos {N : ℝ} (hN : 16 ≤ N) : 0 < Real.log (Real.log N) := by
  have h1 : (1 : ℝ) < Real.log N := by
    have he : Real.exp 1 < 16 := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 : Real.log (Real.exp 1) < Real.log N :=
      Real.log_lt_log (Real.exp_pos 1) (by linarith)
    simpa using h2
  exact Real.log_pos h1

theorem small_range {N N0 : ℝ} (hN : 16 ≤ N) (hNN0 : N ≤ N0) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))) :
    (s.card : ℝ) ≤ (2 * Real.log (Real.log N0)) * N / Real.log (Real.log N) := by
  have hpos := loglog_pos hN
  have hlogpos : 0 < Real.log N := by
    have := Real.log_pos (show (1 : ℝ) < N by linarith)
    exact this
  have hmono : Real.log (Real.log N) ≤ Real.log (Real.log N0) :=
    Real.log_le_log hlogpos (Real.log_le_log (by linarith) hNN0)
  have hcard : (s.card : ℝ) ≤ 2 * N := by
    have h1 : s.card ≤ (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).card :=
      Finset.card_le_card hs
    rw [Nat.card_Icc] at h1
    have h2 : (Nat.floor (2 * N) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have h3 : s.card ≤ Nat.floor (2 * N) := by omega
    calc (s.card : ℝ) ≤ (Nat.floor (2 * N) : ℝ) := by exact_mod_cast h3
      _ ≤ 2 * N := h2
  rw [le_div_iff₀ hpos]
  calc (s.card : ℝ) * Real.log (Real.log N) ≤ (2 * N) * Real.log (Real.log N0) :=
        mul_le_mul hcard hmono hpos.le (by linarith)
    _ = 2 * Real.log (Real.log N0) * N := by ring

/-- bounded N absorbed into C (proved in work/auto/Reduction.lean) -/
theorem reduction (H : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/15 < θ → θ < 1 → ∃ (cθ C N0 : ℝ), 0 < cθ ∧ 0 < C ∧ ∀ N : ℝ, N0 ≤ N → 16 ≤ N → let h := N ^ θ; (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ ¬ ((∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n - t)) ≥ cθ * h * S n ∧ (∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n + t)) ≥ cθ * h * S n))).card : ℝ) ≤ C * N / Real.log (Real.log N))) : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/15 < θ → θ < 1 → ∃ (cθ C : ℝ), 0 < cθ ∧ 0 < C ∧ ∀ N : ℝ, 16 ≤ N → let h := N ^ θ; (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ ¬ ((∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n - t)) ≥ cθ * h * S n ∧ (∑ t ∈ Finset.Icc 1 (Nat.floor h), w t * w (n + t)) ≥ cθ * h * S n))).card : ℝ) ≤ C * N / Real.log (Real.log N)) := by
  classical
  intro w twin C2 S θ h1 h2
  have H' := H θ h1 h2
  obtain ⟨c, C, N0, hc, hC, hH⟩ := H'
  have hL : Real.log (Real.log (max N0 16)) ≤ |Real.log (Real.log (max N0 16))| := le_abs_self _
  refine ⟨c, C + 2 * |Real.log (Real.log (max N0 16))| + 1, hc, by positivity, ?_⟩
  intro N hN h
  have hpos := loglog_pos hN
  by_cases hNN0 : N0 ≤ N
  · refine le_trans (hH N hNN0 hN) ?_
    apply div_le_div_of_nonneg_right _ hpos.le
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have := abs_nonneg (Real.log (Real.log (max N0 16)))
    linarith
  · have hle : N ≤ max N0 16 := le_trans (le_of_lt (not_le.mp hNN0)) (le_max_left _ _)
    refine le_trans (small_range hN hle _ (Finset.filter_subset _ _)) ?_
    apply div_le_div_of_nonneg_right _ hpos.le
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    linarith

-- @@ bump

/-- kWb is smooth, takes values in [0, 1], vanishes outside [1/5, 4/5] and is 1 on
[11/50, 39/50].  From ContDiffBump.contDiff / nonneg / le_one / support_eq /
one_of_mem_closedBall (rIn = 7/25, rOut = 3/10, centre 1/2). -/
theorem kWb_props :
    (∀ j : ℕ, ContDiff ℝ j kWb) ∧ (∀ x : ℝ, 0 ≤ kWb x) ∧ (∀ x : ℝ, kWb x ≤ 1) ∧
      Function.support kWb ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) ∧
      (∀ x : ℝ, 11 / 50 ≤ x → x ≤ 39 / 50 → kWb x = 1) := by
  have hin : kbump.rIn = 7 / 25 := rfl
  have hout : kbump.rOut = 3 / 10 := rfl
  refine ⟨fun j => ?_, fun x => kbump.nonneg, fun x => kbump.le_one, ?_, ?_⟩
  · exact kbump.contDiff
  · intro x hx
    have h : x ∈ Function.support (kbump : ℝ → ℝ) := hx
    rw [kbump.support_eq, hout, Real.ball_eq_Ioo] at h
    obtain ⟨h1, h2⟩ := h
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · intro x h1 h2
    show kbump x = 1
    apply kbump.one_of_mem_closedBall
    rw [hin, Real.closedBall_eq_Icc]
    constructor <;> norm_num <;> linarith

-- @@ parseval

open Complex in
theorem parseval_kee_add (a b : ℝ) : kee a * kee b = kee (a + b) := by
  unfold kee; rw [← Complex.exp_add]; congr 1; push_cast; ring

open Complex in
theorem parseval_kee_conj (a : ℝ) : (starRingEnd ℂ) (kee a) = kee (-a) := by
  unfold kee; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem parseval_kee_cont (j : ℤ) : Continuous (fun α : ℝ => kee ((j : ℝ) * α)) := by
  unfold kee; fun_prop

open Complex in
theorem parseval_int (j : ℤ) :
    ∫ α in (0 : ℝ)..1, kee ((j : ℝ) * α) = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [kee]
  · have hc : (2 * (Real.pi : ℂ) * (j : ℂ) * I) ≠ 0 := by
      simp [h, Real.pi_ne_zero, Complex.I_ne_zero]
    have hf : (fun α : ℝ => kee ((j : ℝ) * α)) =
        fun α : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * (j : ℂ) * I) * (α : ℂ)) := by
      funext α; unfold kee; congr 1; push_cast; ring
    rw [hf, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * (j : ℂ) * I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I j using 2; ring
    simp [h1]

theorem parseval_l2 (K : Finset ℤ) (c : ℤ → ℂ) :
    ∫ α in (0 : ℝ)..1, ‖∑ k ∈ K, c k * kee ((k : ℝ) * α)‖ ^ 2 = ∑ k ∈ K, ‖c k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ α : ℝ, (((‖∑ k ∈ K, c k * kee ((k : ℝ) * α)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ k ∈ K, ∑ l ∈ K, (c k * (starRingEnd ℂ) (c l)) * kee (((k - l : ℤ) : ℝ) * α) := by
    intro α
    push_cast
    rw [← Complex.mul_conj']
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [map_mul, parseval_kee_conj]
    calc c k * kee ((k : ℝ) * α) * ((starRingEnd ℂ) (c l) * kee (-((l : ℝ) * α)))
        = c k * (starRingEnd ℂ) (c l) * (kee ((k : ℝ) * α) * kee (-((l : ℝ) * α))) := by ring
      _ = _ := by rw [parseval_kee_add]; congr 2; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · have hl : ∀ l ∈ K, (∫ α in (0 : ℝ)..1,
          c k * (starRingEnd ℂ) (c l) * kee (((k - l : ℤ) : ℝ) * α)) =
          if k = l then c k * (starRingEnd ℂ) (c l) else 0 := by
        intro l _
        rw [intervalIntegral.integral_const_mul, parseval_int]
        by_cases hkl : k = l
        · simp [hkl]
        · have : k - l ≠ 0 := sub_ne_zero.mpr hkl
          simp [hkl, this]
      rw [Finset.sum_congr rfl hl, Finset.sum_ite_eq K k]
      simp only [hk, ↓reduceIte]
      rw [Complex.mul_conj']
      push_cast; rfl
    · intro l _
      exact ((parseval_kee_cont (k - l)).const_mul _).intervalIntegrable _ _
  · intro k _
    exact (continuous_finsetSum _ (fun l _ =>
      (parseval_kee_cont (k - l)).const_mul _)).intervalIntegrable _ _

theorem parseval_regroup {ι : Type*} (S : Finset ι) (f : ι → ℤ) (a : ι → ℂ) (K : Finset ℤ)
    (hK : ∀ p ∈ S, f p ∈ K) :
    ∫ α in (0 : ℝ)..1, ‖∑ p ∈ S, a p * kee ((f p : ℝ) * α)‖ ^ 2 =
      ∑ k ∈ K, ‖∑ p ∈ S with f p = k, a p‖ ^ 2 := by
  have h : ∀ α : ℝ, ∑ p ∈ S, a p * kee ((f p : ℝ) * α) =
      ∑ k ∈ K, (∑ p ∈ S with f p = k, a p) * kee ((k : ℝ) * α) := by
    intro α
    rw [← Finset.sum_fiberwise_of_maps_to hK]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2]
  simp_rw [h]
  exact parseval_l2 K _

theorem parseval_final {ι : Type*} (S : Finset ι) (f : ι → ℤ) (a : ι → ℂ) (I : Finset ℕ)
    (g : ℕ → ℂ) (hg : ∀ n ∈ I, ∑ p ∈ S with f p = (n : ℤ), a p = g n) :
    ∑ n ∈ I, ‖g n‖ ^ 2 ≤ ∫ α in (0 : ℝ)..1, ‖∑ p ∈ S, a p * kee ((f p : ℝ) * α)‖ ^ 2 := by
  classical
  rw [parseval_regroup S f a (S.image f ∪ I.image (fun n : ℕ => (n : ℤ)))
    (fun p hp => Finset.mem_union_left _ (Finset.mem_image_of_mem f hp))]
  calc ∑ n ∈ I, ‖g n‖ ^ 2
      = ∑ k ∈ I.image (fun n : ℕ => (n : ℤ)), ‖∑ p ∈ S with f p = k, a p‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
        exact Finset.sum_congr rfl (fun n hn => by rw [hg n hn])
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun _ _ _ => by positivity)

/-- Bessel for the product of two trigonometric polynomials (difference convolution).
The product kA-type sum times the second sum is a trigonometric polynomial whose n-th
coefficient (n in I) is the inner sum; orthogonality of kee (k a) on [0, 1] gives that the
integral of the squared norm equals the sum of all squared coefficients. -/
theorem bessel_minus (H X : ℕ) (u : ℕ → ℝ) (v : ℕ → ℂ) (I : Finset ℕ)
    (hI : ∀ n ∈ I, ∀ t ∈ Icc 1 H, t ≤ n ∧ n - t ∈ Icc 1 X) :
    ∑ n ∈ I, ‖∑ t ∈ Icc 1 H, (u t : ℂ) * v (n - t)‖ ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖∑ t ∈ Icc 1 H, (u t : ℂ) * kee ((t : ℝ) * α)‖ ^ 2 *
        ‖∑ m ∈ Icc 1 X, v m * kee ((m : ℝ) * α)‖ ^ 2 := by
  have hint : ∀ α : ℝ, ‖∑ t ∈ Icc 1 H, (u t : ℂ) * kee ((t : ℝ) * α)‖ ^ 2 *
      ‖∑ m ∈ Icc 1 X, v m * kee ((m : ℝ) * α)‖ ^ 2 =
      ‖∑ p ∈ Icc 1 H ×ˢ Icc 1 X, ((u p.1 : ℂ) * v p.2) *
        kee ((((p.1 : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)‖ ^ 2 := by
    intro α
    rw [← mul_pow, ← norm_mul, Finset.sum_mul_sum, Finset.sum_product]
    congr 2
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun m _ => ?_))
    calc (u t : ℂ) * kee ((t : ℝ) * α) * (v m * kee ((m : ℝ) * α))
        = (u t : ℂ) * v m * (kee ((t : ℝ) * α) * kee ((m : ℝ) * α)) := by ring
      _ = _ := by rw [parseval_kee_add]; congr 2; push_cast; ring
  simp_rw [hint]
  refine parseval_final _ _ _ I _ (fun n hn => ?_)
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  obtain ⟨h1, h2⟩ := hI n hn t ht
  have hc : ∀ m ∈ Icc 1 X, (if (t : ℤ) + (m : ℤ) = (n : ℤ) then (u t : ℂ) * v m else 0) =
      if m = n - t then (u t : ℂ) * v m else 0 := by
    intro m _
    by_cases hm : m = n - t
    · have : (t : ℤ) + (m : ℤ) = (n : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd this h), ite_eq_left_iff.mpr (fun h => absurd hm h)]
    · have : (t : ℤ) + (m : ℤ) ≠ (n : ℤ) := by omega
      simp only [this, hm, ↓reduceIte]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (Icc 1 X) (n - t)]
  simp [h2]

/-- Same with the sum convolution: use the conjugate of the first polynomial (u is real). -/
theorem bessel_plus (H X : ℕ) (u : ℕ → ℝ) (v : ℕ → ℂ) (I : Finset ℕ)
    (hI : ∀ n ∈ I, ∀ t ∈ Icc 1 H, n + t ∈ Icc 1 X) :
    ∑ n ∈ I, ‖∑ t ∈ Icc 1 H, (u t : ℂ) * v (n + t)‖ ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖∑ t ∈ Icc 1 H, (u t : ℂ) * kee ((t : ℝ) * α)‖ ^ 2 *
        ‖∑ m ∈ Icc 1 X, v m * kee ((m : ℝ) * α)‖ ^ 2 := by
  have hint : ∀ α : ℝ, ‖∑ t ∈ Icc 1 H, (u t : ℂ) * kee ((t : ℝ) * α)‖ ^ 2 *
      ‖∑ m ∈ Icc 1 X, v m * kee ((m : ℝ) * α)‖ ^ 2 =
      ‖∑ p ∈ Icc 1 H ×ˢ Icc 1 X, ((u p.1 : ℂ) * v p.2) *
        kee ((((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) * α)‖ ^ 2 := by
    intro α
    rw [← Complex.norm_conj (∑ t ∈ Icc 1 H, (u t : ℂ) * kee ((t : ℝ) * α))]
    rw [← mul_pow, ← norm_mul, map_sum, Finset.sum_mul_sum, Finset.sum_product]
    congr 2
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun m _ => ?_))
    rw [map_mul, Complex.conj_ofReal, parseval_kee_conj]
    calc (u t : ℂ) * kee (-((t : ℝ) * α)) * (v m * kee ((m : ℝ) * α))
        = (u t : ℂ) * v m * (kee (-((t : ℝ) * α)) * kee ((m : ℝ) * α)) := by ring
      _ = _ := by rw [parseval_kee_add]; congr 2; push_cast; ring
  simp_rw [hint]
  refine parseval_final _ _ _ I _ (fun n hn => ?_)
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have h2 := hI n hn t ht
  have hc : ∀ m ∈ Icc 1 X, (if (m : ℤ) - (t : ℤ) = (n : ℤ) then (u t : ℂ) * v m else 0) =
      if m = n + t then (u t : ℂ) * v m else 0 := by
    intro m _
    by_cases hm : m = n + t
    · have : (m : ℤ) - (t : ℤ) = (n : ℤ) := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd this h), ite_eq_left_iff.mpr (fun h => absurd hm h)]
    · have : (m : ℤ) - (t : ℤ) ≠ (n : ℤ) := by omega
      simp only [this, hm, ↓reduceIte]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq' (Icc 1 X) (n + t)]
  simp [h2]

-- @@ minor

/-- Chebyshev: theta(H) <= log 4 * H (Chebyshev.theta_le_log4_mul_x). -/
theorem cheb_sum (H : ℕ) : ∑ t ∈ Icc 1 H, kw t ≤ Real.log 4 * (H : ℝ) := by
  have h := Chebyshev.theta_le_log4_mul_x (x := (H : ℝ)) (Nat.cast_nonneg _)
  have he : ∑ t ∈ Icc 1 H, kw t = Chebyshev.theta (H : ℝ) := by
    unfold Chebyshev.theta
    have hI : Finset.Ioc 0 H = Finset.Icc 1 H := Finset.val_inj.mp rfl
    rw [Nat.floor_natCast, Finset.sum_filter, hI]
    rfl
  rw [he]
  exact h

theorem cheb_sq (H : ℕ) (hH : 1 ≤ H) :
    ∑ t ∈ Icc 1 H, kw t ^ 2 ≤ Real.log 4 * (H : ℝ) * Real.log (H : ℝ) := by
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hterm : ∀ t ∈ Icc 1 H, kw t ^ 2 ≤ Real.log (H : ℝ) * kw t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
    have htH : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht.2
    have h0 : 0 ≤ kw t := by
      unfold kw
      split_ifs
      · exact Real.log_nonneg ht1
      · exact le_refl _
    have h1 : kw t ≤ Real.log (H : ℝ) := by
      unfold kw
      split_ifs
      · exact Real.log_le_log (by linarith) htH
      · exact hlog
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 h0
  calc ∑ t ∈ Icc 1 H, kw t ^ 2 ≤ ∑ t ∈ Icc 1 H, Real.log (H : ℝ) * kw t :=
        Finset.sum_le_sum hterm
    _ = Real.log (H : ℝ) * ∑ t ∈ Icc 1 H, kw t := by rw [Finset.mul_sum]
    _ ≤ Real.log (H : ℝ) * (Real.log 4 * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left (cheb_sum H) hlog
    _ = Real.log 4 * (H : ℝ) * Real.log (H : ℝ) := by ring

/-- Minor arcs of the short sum: VinogradovPolylogMinorSaving with A = 2 (so the arc level is
2 * 2 + 16 = 20 and Qpow 20 H = kP H; the sum over range (H+1) equals kA H since kw 0 = 0). -/
theorem minor_pointwise : ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    (∀ q ∈ Icc 1 (kP H), ∀ a ∈ range (q + 1), Nat.Coprime a q →
      (kP H : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
    ‖kA H α‖ ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ 2 := by
  obtain ⟨N, hN⟩ := Conjectures.Goldbach.VinogradovPolylogMinorSaving 2 (by norm_num)
  refine ⟨max N 3, fun H hH α h0 h1 hα => ?_⟩
  have hc : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
  rw [hc] at hN
  have hmem := hN H (le_trans (le_max_left _ _) hH) α ⟨h0, h1⟩ ?_
  · have h2 := hmem.2
    have hS : (∑ k ∈ Finset.range (H + 1), ((if Nat.Prime k then Real.log (k : ℝ) else 0 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I)) = kA H α := by
      unfold kA kee kw
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp [Nat.not_prime_zero]
      rfl
    have hr : (Real.log (H : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (H : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (Real.log_nonneg (by
        have : (3 : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans (le_max_right N 3) hH
        linarith))]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [← hS]
    refine le_trans h2 (le_of_eq ?_)
    rw [hr]
    ring
  · rintro ⟨q, a, hq1, hqP, haq, hcop, hle⟩
    have hlt := hα q (Finset.mem_Icc.mpr ⟨hq1, hqP⟩) a (Finset.mem_range.mpr (by omega)) hcop
    exact absurd hle (not_le.mpr hlt)

-- @@ smooth

theorem smooth_kee_add (x y : ℝ) : kee x * kee y = kee (x + y) := by
  unfold kee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem smooth_kee_int (m : ℤ) : kee (m : ℝ) = 1 := by
  unfold kee
  rw [← Complex.exp_int_mul_two_pi_mul_I m]
  congr 1
  push_cast
  ring

theorem smooth_kee_nat_mul (n : ℕ) (x : ℝ) : kee ((n : ℝ) * x) = kee x ^ n := by
  unfold kee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem smooth_kT_shift (X : ℕ) (β : ℝ) (k : ℤ) : kT X (β + (k : ℝ)) = kT X β := by
  unfold kT
  refine Finset.sum_congr rfl (fun n _ => ?_)
  congr 1
  have h : (n : ℝ) * (β + (k : ℝ)) = (n : ℝ) * β + (((n : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, ← smooth_kee_add, smooth_kee_int, mul_one]

theorem smooth_W2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ x h : ℝ, 0 ≤ h →
    |kWb (x + 2 * h) - 2 * kWb (x + h) + kWb x| ≤ M * h ^ 2 := by
  set f : ℝ → ℝ := (kbump : ℝ → ℝ) with hfdef
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := kbump.contDiff
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := hf.iterate_deriv 1
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (deriv f)) := h1.iterate_deriv 1
  have hd0 : Differentiable ℝ f := hf.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv f) := h1.differentiable (by simp)
  have hcs : HasCompactSupport (deriv (deriv f)) := kbump.hasCompactSupport.deriv.deriv
  obtain ⟨M, hM⟩ := Continuous.bounded_above_of_compact_support h2.continuous hcs
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨M, hM0, fun x h hh => ?_⟩
  have step1 : ∀ y : ℝ, ‖deriv f (y + h) - deriv f y‖ ≤ M * h := by
    intro y
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (s := Set.univ)
      (x := y) (y := y + h) (C := M) (fun z _ => hd1 z) (fun z _ => hM z) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    simpa [abs_of_nonneg hh] using this
  set φ : ℝ → ℝ := fun y => f (y + h) - f y with hφ
  have hφd : ∀ y, HasDerivAt φ (deriv f (y + h) - deriv f y) y := by
    intro y
    have a1 : HasDerivAt (fun y => f (y + h)) (deriv f (y + h)) y :=
      HasDerivAt.comp_add_const y h (hd0 (y + h)).hasDerivAt
    exact a1.sub (hd0 y).hasDerivAt
  have step2 := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Set.univ)
      (x := x) (y := x + h) (C := M * h) (fun z _ => (hφd z).differentiableAt)
      (fun z _ => by rw [(hφd z).deriv]; exact step1 z) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
  have e : φ (x + h) - φ x = kWb (x + 2 * h) - 2 * kWb (x + h) + kWb x := by
    simp only [hφ, hfdef, kWb]
    rw [show x + h + h = x + 2 * h by ring]
    ring
  rw [← e]
  have : ‖x + h - x‖ = h := by simp [abs_of_nonneg hh]
  rw [this] at step2
  calc |φ (x + h) - φ x| = ‖φ (x + h) - φ x‖ := (Real.norm_eq_abs _).symm
    _ ≤ M * h * h := step2
    _ = M * h ^ 2 := by ring

theorem smooth_sin (γ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ k : ℤ, δ ≤ |γ - (k : ℝ)|) :
    16 * δ ^ 2 ≤ ‖1 - kee γ‖ ^ 2 := by
  set k := round γ
  set t := γ - (k : ℝ) with ht
  have ht1 : |t| ≤ 1 / 2 := abs_sub_round γ
  have ht2 : δ ≤ |t| := hδ k
  have hkee : 1 - kee γ = ((1 - Real.cos (2 * Real.pi * γ) : ℝ) : ℂ) +
      ((- Real.sin (2 * Real.pi * γ) : ℝ) : ℂ) * Complex.I := by
    unfold kee
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hkee, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hc : Real.cos (2 * Real.pi * γ) = 1 - 2 * Real.sin (Real.pi * |t|) ^ 2 := by
    have e1 : 2 * Real.pi * γ = 2 * (Real.pi * t) + (k : ℝ) * (2 * Real.pi) := by
      rw [ht]; ring
    rw [e1, Real.cos_add_int_mul_two_pi, Real.cos_two_mul, Real.cos_sq']
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; ring
    · rw [h, mul_neg, Real.sin_neg]; ring
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * γ)
  have hpi := Real.pi_pos
  have hlow : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [abs_nonneg t])
  have e2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [e2] at hlow
  have hsq : (2 * δ) ^ 2 ≤ Real.sin (Real.pi * |t|) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

theorem smooth_vanish (X : ℕ) (hX : 1 ≤ X) (x : ℝ) (hx : x ≤ 0 ∨ (X : ℝ) ≤ x) :
    kWb (x / (X : ℝ)) = 0 := by
  by_contra hne
  have hmem := kWb_props.2.2.2.1 (show x / (X : ℝ) ∈ Function.support kWb from hne)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rcases hx with h | h
  · have : x / (X : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hX0.le
    linarith [hmem.1]
  · have : 1 ≤ x / (X : ℝ) := by rw [le_div_iff₀ hX0]; linarith
    linarith [hmem.2]

theorem smooth_sumid (X : ℕ) (hX : 1 ≤ X) (z : ℂ) :
    (1 - z) ^ 2 * ∑ n ∈ range (X + 1), ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * z ^ n =
      ∑ n ∈ range (X + 3), (((kWb ((n : ℝ) / (X : ℝ)) - 2 * kWb (((n : ℝ) - 1) / (X : ℝ)) +
        kWb (((n : ℝ) - 2) / (X : ℝ)) : ℝ) : ℂ) * z ^ n) := by
  set A : ℕ → ℂ := fun k => ∑ n ∈ range k, ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * z ^ n with hA
  have hAj : ∀ j : ℕ, A (X + 1 + j) = A (X + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, show X + 1 + (j + 1) = (X + 1 + j) + 1 by ring]
      simp only [hA]
      rw [Finset.sum_range_succ]
      rw [smooth_vanish X hX _ (Or.inr (by push_cast; linarith))]
      simp
  have hm1 : kWb ((((0 : ℕ) : ℝ) - 1) / (X : ℝ)) = 0 :=
    smooth_vanish X hX _ (Or.inl (by simp))
  have hm2 : kWb ((((0 : ℕ) : ℝ) - 2) / (X : ℝ)) = 0 :=
    smooth_vanish X hX _ (Or.inl (by norm_num))
  have hm21 : kWb (((((0 + 1 : ℕ)) : ℝ) - 2) / (X : ℝ)) = 0 :=
    smooth_vanish X hX _ (Or.inl (by norm_num))
  have e0 : ∑ n ∈ range (X + 3), ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * z ^ n = A (X + 1) := by
    rw [← hAj 2]
  have e1 : ∑ n ∈ range (X + 3), ((kWb (((n : ℝ) - 1) / (X : ℝ)) : ℝ) : ℂ) * z ^ n =
      z * A (X + 1) := by
    rw [← hAj 1, show X + 3 = (X + 1 + 1) + 1 by ring, Finset.sum_range_succ', hm1]
    simp only [hA, Finset.mul_sum]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast
    ring_nf
  have e2 : ∑ n ∈ range (X + 3), ((kWb (((n : ℝ) - 2) / (X : ℝ)) : ℝ) : ℂ) * z ^ n =
      z ^ 2 * A (X + 1) := by
    rw [show X + 3 = (X + 1) + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
      hm2, hm21]
    simp only [hA, Finset.mul_sum]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast
    ring_nf
  have split : ∑ n ∈ range (X + 3), (((kWb ((n : ℝ) / (X : ℝ)) - 2 * kWb (((n : ℝ) - 1) / (X : ℝ)) +
        kWb (((n : ℝ) - 2) / (X : ℝ)) : ℝ) : ℂ) * z ^ n) =
      ∑ n ∈ range (X + 3), ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * z ^ n
      - 2 * ∑ n ∈ range (X + 3), ((kWb (((n : ℝ) - 1) / (X : ℝ)) : ℝ) : ℂ) * z ^ n
      + ∑ n ∈ range (X + 3), ((kWb (((n : ℝ) - 2) / (X : ℝ)) : ℝ) : ℂ) * z ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast
    ring
  rw [split, e0, e1, e2]
  ring

theorem smooth_kmf_le (r : ℕ) (hr : 1 ≤ r) : ‖kmf r‖ ≤ 1 := by
  unfold kmf
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  have h1 : |(((ArithmeticFunction.moebius r : ℤ) : ℝ))| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := r)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by
    have := Nat.totient_pos.mpr (show 0 < r by omega)
    exact_mod_cast this
  rw [abs_of_pos (by linarith : (0 : ℝ) < (Nat.totient r : ℝ)), div_le_one (by linarith)]
  linarith

theorem smooth_sum_bound (P : ℕ) (F : ℕ → ℕ → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ r ∈ Icc 1 P, ∀ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), ‖F r b‖ ≤ B) :
    ‖∑ r ∈ Icc 1 P, kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), F r b‖ ≤
      (P : ℝ) ^ 2 * B := by
  have hterm : ∀ r ∈ Icc 1 P, ‖kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), F r b‖
      ≤ (P : ℝ) * B := by
    intro r hr
    have hr' := Finset.mem_Icc.mp hr
    rw [norm_mul]
    have hin := norm_sum_le_of_le ((Icc 1 r).filter (fun b => Nat.Coprime b r)) (hB r hr)
    rw [Finset.sum_const, nsmul_eq_mul] at hin
    have hc : (((Icc 1 r).filter (fun b => Nat.Coprime b r)).card : ℝ) ≤ P := by
      have := Finset.card_filter_le (Icc 1 r) (fun b => Nat.Coprime b r)
      rw [Nat.card_Icc] at this
      exact_mod_cast (show _ ≤ P by omega)
    have hk := smooth_kmf_le r hr'.1
    calc ‖kmf r‖ * ‖∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), F r b‖
        ≤ 1 * ((P : ℝ) * B) :=
          mul_le_mul hk (le_trans hin (mul_le_mul_of_nonneg_right hc hB0)) (norm_nonneg _)
            zero_le_one
      _ = (P : ℝ) * B := one_mul _
  have := norm_sum_le_of_le (Icc 1 P) hterm
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at this
  calc _ ≤ _ := this
    _ = (P : ℝ) ^ 2 * B := by push_cast; ring

theorem smooth_minor_dist (P H r b : ℕ) (α : ℝ) (hPH : P ≤ H) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hyp : ∀ q ∈ Icc 1 P, ∀ a ∈ range (q + 1), Nat.Coprime a q →
      (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|)
    (hr : r ∈ Icc 1 P) (hb : b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r)) (k : ℤ) :
    1 / (H : ℝ) ≤ |α + (b : ℝ) / (r : ℝ) - (k : ℝ)| := by
  have hr' := Finset.mem_Icc.mp hr
  have hb' := Finset.mem_filter.mp hb
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr'.1
  have hrH : (r : ℝ) ≤ H := by exact_mod_cast (le_trans hr'.2 hPH)
  have hrH' : 1 / (H : ℝ) ≤ 1 / (r : ℝ) := one_div_le_one_div_of_le hr0 hrH
  have hr1 : 0 < 1 / (r : ℝ) := by positivity
  set a' : ℤ := k * r - b with ha'
  have e : α + (b : ℝ) / (r : ℝ) - (k : ℝ) = α - (a' : ℝ) / (r : ℝ) := by
    rw [ha']
    push_cast
    field_simp
    ring
  rw [e]
  rcases lt_or_ge a' 0 with h | h
  · have h1 : (a' : ℝ) ≤ -1 := by exact_mod_cast (show a' ≤ -1 by omega)
    have h2 : (a' : ℝ) / (r : ℝ) ≤ -1 / (r : ℝ) := div_le_div_of_nonneg_right h1 hr0.le
    have h3 : -1 / (r : ℝ) = -(1 / (r : ℝ)) := by ring
    rw [abs_of_nonneg (by linarith)]
    linarith
  rcases lt_or_ge (r : ℤ) a' with h' | h'
  · have h1 : (r : ℝ) + 1 ≤ (a' : ℝ) := by exact_mod_cast (show (r : ℤ) + 1 ≤ a' by omega)
    have h2 : ((r : ℝ) + 1) / (r : ℝ) ≤ (a' : ℝ) / (r : ℝ) := div_le_div_of_nonneg_right h1 hr0.le
    have h3 : ((r : ℝ) + 1) / (r : ℝ) = 1 + 1 / (r : ℝ) := by field_simp
    rw [abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = a' := ⟨a'.toNat, Int.toNat_of_nonneg h⟩
    have hnr : n ≤ r := by omega
    have hcop : Nat.Coprime n r := by
      have hc : IsCoprime (b : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hb'.2
      have hc2 := hc.neg_left.add_mul_left_left k
      have : (n : ℤ) = -(b : ℤ) + (r : ℤ) * k := by rw [hn, ha']; ring
      rw [← this] at hc2
      exact Nat.isCoprime_iff_coprime.mp hc2
    have hlt := hyp r hr n (Finset.mem_range.mpr (by omega)) hcop
    have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by push_cast; rfl
    rw [← hn, hcast]
    have hH0 : (0 : ℝ) < H := lt_of_lt_of_le hr0 hrH
    have hP : (r : ℝ) ≤ P := by exact_mod_cast hr'.2
    have hle : 1 / (H : ℝ) ≤ (P : ℝ) / ((r : ℝ) * (H : ℝ)) := by
      rw [div_le_div_iff₀ hH0 (by positivity)]
      nlinarith
    linarith

theorem smooth_major_eq (q a r b : ℕ) (hq1 : 1 ≤ q) (ha : a ∈ Icc 1 q) (hcop : Nat.Coprime a q)
    (hr : 1 ≤ r) (hb : b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r)) (k : ℤ)
    (hm : (a : ℤ) * r + (b : ℤ) * q - k * q * r = 0) :
    r = q ∧ b = (if q = 1 then 1 else q - a) := by
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hb'' := Finset.mem_Icc.mp hb'.1
  have hqr : q ∣ r := by
    have h1 : q ∣ r * a := by
      apply Int.natCast_dvd_natCast.mp
      refine ⟨k * r - b, ?_⟩
      push_cast
      linarith
    exact hcop.symm.dvd_of_dvd_mul_right h1
  have hrq : r ∣ q := by
    have h1 : r ∣ q * b := by
      apply Int.natCast_dvd_natCast.mp
      refine ⟨k * q - a, ?_⟩
      push_cast
      linarith
    exact hb'.2.symm.dvd_of_dvd_mul_right h1
  have hrq' : r = q := Nat.dvd_antisymm hrq hqr
  subst hrq'
  refine ⟨rfl, ?_⟩
  have hq0 : (0 : ℤ) < r := by exact_mod_cast hr
  have hsum : (a : ℤ) + b = k * r := by
    have : ((a : ℤ) + b - k * r) * r = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hA1 : (1 : ℤ) ≤ a := by exact_mod_cast ha'.1
  have hA2 : (a : ℤ) ≤ r := by exact_mod_cast ha'.2
  have hB1 : (1 : ℤ) ≤ b := by exact_mod_cast hb''.1
  have hB2 : (b : ℤ) ≤ r := by exact_mod_cast hb''.2
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k * r ≤ 0 := by nlinarith
    linarith
  have hk2 : k ≤ 2 := by
    by_contra h
    have : 3 * (r : ℤ) ≤ k * r := by nlinarith
    linarith
  rcases (show k = 1 ∨ k = 2 by omega) with h | h
  · subst h
    have hq : r ≠ 1 := by
      intro h1; subst h1; omega
    rw [ite_eq_right hq]
    omega
  · subst h
    have hA : a = r := by omega
    have hB : b = r := by omega
    subst hA
    have : a = 1 := (Nat.coprime_self a).mp hcop
    rw [ite_eq_left this]
    omega

theorem smooth_major_dist (P q a r b : ℕ) (β : ℝ) (hq1 : 1 ≤ q) (hqP : q ≤ P) (ha : a ∈ Icc 1 q)
    (hcop : Nat.Coprime a q) (hβ : |β| ≤ 1 / (2 * (P : ℝ) ^ 2)) (hr : r ∈ Icc 1 P)
    (hb : b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r))
    (hne : ¬ (r = q ∧ b = (if q = 1 then 1 else q - a))) (k : ℤ) :
    1 / (2 * (P : ℝ) ^ 2) ≤ |(a : ℝ) / (q : ℝ) + β + (b : ℝ) / (r : ℝ) - (k : ℝ)| := by
  have hr' := Finset.mem_Icc.mp hr
  set m : ℤ := (a : ℤ) * r + (b : ℤ) * q - k * q * r with hmdef
  have hm : m ≠ 0 := fun h => hne (smooth_major_eq q a r b hq1 ha hcop hr'.1 hb k h)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr'.1
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (le_trans hq1 hqP)
  have e : (a : ℝ) / (q : ℝ) + (b : ℝ) / (r : ℝ) - (k : ℝ) = (m : ℝ) / ((q : ℝ) * (r : ℝ)) := by
    rw [hmdef]
    push_cast
    field_simp
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    exact_mod_cast this
  have hqr : (q : ℝ) * (r : ℝ) ≤ (P : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ P := by exact_mod_cast hqP
    have h2 : (r : ℝ) ≤ P := by exact_mod_cast hr'.2
    nlinarith
  have hd : 1 / (P : ℝ) ^ 2 ≤ |(a : ℝ) / (q : ℝ) + (b : ℝ) / (r : ℝ) - (k : ℝ)| := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * (r : ℝ))]
    calc 1 / (P : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * (r : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hqr
      _ ≤ |(m : ℝ)| / ((q : ℝ) * (r : ℝ)) :=
          div_le_div_of_nonneg_right hm1 (by positivity)
  have e2 : (a : ℝ) / (q : ℝ) + β + (b : ℝ) / (r : ℝ) - (k : ℝ) =
      ((a : ℝ) / (q : ℝ) + (b : ℝ) / (r : ℝ) - (k : ℝ)) + β := by ring
  rw [e2]
  have h3 := abs_add_le ((a : ℝ) / (q : ℝ) + (b : ℝ) / (r : ℝ) - (k : ℝ) + β) (-β)
  rw [add_neg_cancel_right, abs_neg] at h3
  have h4 : 1 / (2 * (P : ℝ) ^ 2) = 1 / (P : ℝ) ^ 2 - 1 / (2 * (P : ℝ) ^ 2) := by
    field_simp; ring
  linarith

theorem smooth_major_main (q a : ℕ) (hq1 : 1 ≤ q) (ha : a ∈ Icc 1 q) (hcop : Nat.Coprime a q) :
    (if q = 1 then 1 else q - a) ∈ (Icc 1 q).filter (fun b => Nat.Coprime b q) ∧
    ∃ k0 : ℤ, (a : ℝ) / (q : ℝ) + ((if q = 1 then 1 else q - a : ℕ) : ℝ) / (q : ℝ) = (k0 : ℝ) := by
  have ha' := Finset.mem_Icc.mp ha
  by_cases hq : q = 1
  · subst hq
    have : a = 1 := by omega
    subst this
    refine ⟨by simp, 2, ?_⟩
    norm_num
  · rw [ite_eq_right hq]
    have haq : a ≠ q := by
      intro h; subst h; exact hq ((Nat.coprime_self a).mp hcop)
    have hlt : a < q := lt_of_le_of_ne ha'.2 haq
    refine ⟨?_, 1, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Nat.coprime_self_sub_left hlt.le).mpr hcop
    · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      rw [Nat.cast_sub hlt.le]
      field_simp
      push_cast
      ring

/-- Decay of the smoothed sum: multiply by (1 - kee γ)^2 and sum by parts twice; the second
differences of kWb (n / X) are O(1 / X^2) and vanish outside [X/5 - 2, 4X/5 + 2];
|1 - kee γ| = 2 |sin (pi γ)| >= 4 dist(γ, Z). -/
theorem kT_decay : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (γ δ : ℝ), 1 ≤ X → 0 < δ →
    (∀ k : ℤ, δ ≤ |γ - (k : ℝ)|) → ‖kT X γ‖ ≤ C / ((X : ℝ) * δ ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := smooth_W2
  refine ⟨M + 1, by linarith, fun X γ δ hX hδ hγ => ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  set z := kee γ with hz
  have hz1 : ‖z‖ = 1 := by
    rw [hz]; unfold kee; exact Complex.norm_exp_ofReal_mul_I _
  set T := ∑ n ∈ range (X + 1), ((kWb ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * z ^ n with hT
  have hkT : kT X γ = T := by
    unfold kT
    rw [hT]
    refine Finset.sum_subset_zero_on_sdiff (fun n hn => ?_) (fun n hn => ?_) (fun n _ => ?_)
    · simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hn
      have : n = 0 := by omega
      subst this
      have h0 := smooth_vanish X hX 0 (Or.inl le_rfl)
      rw [zero_div] at h0
      simp [h0]
    · rw [smooth_kee_nat_mul]
  have hD : ∀ n : ℕ, ‖(((kWb ((n : ℝ) / (X : ℝ)) - 2 * kWb (((n : ℝ) - 1) / (X : ℝ)) +
        kWb (((n : ℝ) - 2) / (X : ℝ)) : ℝ) : ℂ) * z ^ n)‖ ≤ M * (1 / (X : ℝ)) ^ 2 := by
    intro n
    rw [norm_mul, norm_pow, hz1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := hM (((n : ℝ) - 2) / (X : ℝ)) (1 / (X : ℝ)) (by positivity)
    have a1 : ((n : ℝ) - 2) / (X : ℝ) + 2 * (1 / (X : ℝ)) = (n : ℝ) / (X : ℝ) := by
      field_simp; ring
    have a2 : ((n : ℝ) - 2) / (X : ℝ) + 1 / (X : ℝ) = ((n : ℝ) - 1) / (X : ℝ) := by
      field_simp; ring
    rw [a1, a2] at this
    exact this
  have hsum := norm_sum_le_of_le (range (X + 3)) (fun n _ => hD n)
  rw [← smooth_sumid X hX z, Finset.sum_const, Finset.card_range, ← hT, norm_mul,
    norm_pow] at hsum
  have hs := smooth_sin γ δ hδ.le hγ
  rw [← hz] at hs
  have hbound : (X + 3) • (M * (1 / (X : ℝ)) ^ 2) ≤ 4 * M / (X : ℝ) := by
    rw [nsmul_eq_mul]
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    rw [div_pow, one_pow, show ((X + 3 : ℕ) : ℝ) = (X : ℝ) + 3 by push_cast; ring]
    rw [show ((X : ℝ) + 3) * (M * (1 / (X : ℝ) ^ 2)) = (((X : ℝ) + 3) / (X : ℝ)) * M / (X : ℝ) by
      field_simp]
    apply div_le_div_of_nonneg_right _ hX0.le
    apply mul_le_mul_of_nonneg_right _ hM0
    rw [div_le_iff₀ hX0]; linarith
  rw [hkT]
  have hTn := norm_nonneg T
  have key : 16 * δ ^ 2 * ‖T‖ ≤ 4 * M / (X : ℝ) := by
    calc 16 * δ ^ 2 * ‖T‖ ≤ ‖1 - z‖ ^ 2 * ‖T‖ := mul_le_mul_of_nonneg_right hs hTn
      _ ≤ _ := le_trans (by exact_mod_cast hsum) hbound
  rw [le_div_iff₀ (by positivity)]
  have key2 : 16 * δ ^ 2 * ‖T‖ * (X : ℝ) ≤ 4 * M := by
    rw [le_div_iff₀ hX0] at key; exact key
  nlinarith [sq_nonneg δ]

/-- Fourier structure of the model: swap the finite sums. -/
theorem kYr_expand (P X : ℕ) (α : ℝ) :
    kYr P X α = ∑ r ∈ Icc 1 P, kmf r *
      ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), kT X (α + (b : ℝ) / (r : ℝ)) := by
  unfold kYr krho kc kT
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun n _ => ?_))
  have e : kee ((n : ℝ) * (α + (b : ℝ) / (r : ℝ))) =
      kee (((b * n : ℕ) : ℝ) / (r : ℝ)) * kee ((n : ℝ) * α) := by
    rw [smooth_kee_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

/-- On a major arc of the short sum the model equals its single main term up to O(P^6 / X):
only (r, b) = (q, q - a) (or (1, 1) when q = 1) makes a/q + b/r an integer; all other
points a/q + b/r are at distance at least 1/(q r) >= 1/P^2 from Z, so at least 1/(2P^2)
after adding β; apply kT_decay to each of at most P^2 terms. -/
theorem kYr_major : ∃ C : ℝ, 0 < C ∧ ∀ (P X q a : ℕ) (β : ℝ), 1 ≤ X → 1 ≤ q → q ≤ P →
    a ∈ Icc 1 q → Nat.Coprime a q → |β| ≤ 1 / (2 * (P : ℝ) ^ 2) →
    ‖kYr P X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ≤ C * (P : ℝ) ^ 6 / (X : ℝ) := by
  obtain ⟨C0, hC0, hdec⟩ := kT_decay
  refine ⟨4 * C0, by positivity, fun P X q a β hX hq1 hqP ha hcop hβ => ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (le_trans hq1 hqP)
  obtain ⟨hb0, k0, hk0⟩ := smooth_major_main q a hq1 ha hcop
  set b0 : ℕ := if q = 1 then 1 else q - a with hb0def
  set α : ℝ := (a : ℝ) / (q : ℝ) + β with hα
  set F : ℕ → ℕ → ℂ := fun r b =>
    kT X (α + (b : ℝ) / (r : ℝ)) - (if r = q ∧ b = b0 then kT X β else 0) with hF
  have hsplit : kYr P X α - kmf q * kT X β =
      ∑ r ∈ Icc 1 P, kmf r * ∑ b ∈ (Icc 1 r).filter (fun b => Nat.Coprime b r), F r b := by
    rw [kYr_expand]
    simp only [hF, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [Finset.sum_eq_single q]
    · congr 1
      simp only [true_and]
      rw [Finset.sum_ite_eq']
      rw [ite_eq_left hb0]
    · intro r _ hrq
      simp [hrq]
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hq1, hqP⟩) h
  rw [hsplit]
  have := smooth_sum_bound P F (C0 / ((X : ℝ) * (1 / (2 * (P : ℝ) ^ 2)) ^ 2)) (by positivity)
    (by
      intro r hr b hb
      simp only [hF]
      by_cases hrb : r = q ∧ b = b0
      · rw [ite_eq_left hrb, hrb.1, hrb.2]
        have e : α + (b0 : ℝ) / (q : ℝ) = β + (k0 : ℝ) := by
          rw [hα, ← hk0]; ring
        rw [e, smooth_kT_shift, sub_self, norm_zero]
        positivity
      · rw [ite_eq_right hrb, sub_zero]
        exact hdec X _ _ hX (by positivity)
          (fun k => smooth_major_dist P q a r b β hq1 hqP ha hcop hβ hr hb hrb k))
  calc _ ≤ _ := this
    _ = 4 * C0 * (P : ℝ) ^ 6 / (X : ℝ) := by field_simp; ring

/-- Off the major arcs every point α + b/r (r <= P) is at distance >= 1/H from Z
(this uses P <= H for the neighbours a/r - 1, a/r + 1), so kT_decay gives each term
O(H^2 / X). -/
theorem kYr_minor : ∃ C : ℝ, 0 < C ∧ ∀ (P X H : ℕ) (α : ℝ), 1 ≤ X → 1 ≤ H → P ≤ H →
    0 ≤ α → α ≤ 1 →
    (∀ q ∈ Icc 1 P, ∀ a ∈ range (q + 1), Nat.Coprime a q →
      (P : ℝ) / ((q : ℝ) * (H : ℝ)) < |α - (a : ℝ) / (q : ℝ)|) →
    ‖kYr P X α‖ ≤ C * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ) := by
  obtain ⟨C0, hC0, hdec⟩ := kT_decay
  refine ⟨C0, hC0, fun P X H α hX hH hPH hα0 hα1 hyp => ?_⟩
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rw [kYr_expand]
  have := smooth_sum_bound P (fun r b => kT X (α + (b : ℝ) / (r : ℝ)))
    (C0 / ((X : ℝ) * (1 / (H : ℝ)) ^ 2)) (by positivity)
    (fun r hr b hb => hdec X _ _ hX (by positivity)
      (fun k => smooth_minor_dist P H r b α hPH hα0 hα1 hyp hr hb k))
  calc _ ≤ _ := this
    _ = C0 * (P : ℝ) ^ 2 * (H : ℝ) ^ 2 / (X : ℝ) := by field_simp

-- @@ major

/-- GRH major-arc L2 bound for the smoothed long sum: exactly
Conjectures.Goldbach.SingleNGallagherMajorArcGrh LFunction_eq_zero_re applied to W = kWb
(hypotheses from kWb_props), after unfolding kY, kT, kmf, kw. -/
theorem major_arc : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ (X q : ℕ) (Δ : ℝ), X0 ≤ X → 1 ≤ q →
    q ^ 4 ≤ X → 1 / (X : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
    ∫ β in (-Δ)..Δ, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖kY X ((a : ℝ) / (q : ℝ) + β) - kmf q * kT X β‖ ^ 2 ≤
      C * (q : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨h1, h2, -, h3, -⟩ := kWb_props
  obtain ⟨C, hC, N0, -, hb⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh LFunction_eq_zero_re kWb h1 h2 h3
  refine ⟨C, hC, N0, fun X q Δ hX hq hqX hlo hhi => ?_⟩
  exact hb X q Δ hX hq hqX hlo hhi

-- @@ params

theorem params_poly (k : ℕ) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in Filter.atTop, C * Real.log N ^ k ≤ N ^ ε := by
  have hc : 0 < |C| + 1 := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).bound (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with N hN h1
  have hL : 0 ≤ Real.log N := Real.log_nonneg h1
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL k),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) ε)] at hN
  have hp : 0 ≤ Real.log N ^ k := pow_nonneg hL k
  calc C * Real.log N ^ k ≤ (|C| + 1) * Real.log N ^ k := by
        apply mul_le_mul_of_nonneg_right _ hp
        have := le_abs_self C
        linarith
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * N ^ ε) := by gcongr
    _ = N ^ ε := by field_simp

/-- Eventual size relations between the parameters for fixed θ in (0, 1) and any K > 0.
H is about N^θ, X about 4N, P about (θ log2 N)^20, z = Nat.log 4 P about 10 log2 (θ log2 N). -/
theorem params (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (K : ℝ) (hK : 0 < K) :
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N →
      K ≤ (kH θ N : ℝ) ∧
      K * (kP (kH θ N) : ℝ) ^ 3 * (Real.log (kX N : ℝ)) ^ 3 ≤ (kH θ N : ℝ) ∧
      K * (kP (kH θ N) : ℝ) ^ 2 * Real.sqrt (kH θ N : ℝ) *
          (Real.log (2 * (kP (kH θ N) : ℝ) * (kH θ N : ℝ))) ^ 2 ≤ (kH θ N : ℝ) ∧
      K * (Real.log (kX N : ℝ)) ^ 2 ≤ (Real.log (kH θ N : ℝ)) ^ 4 ∧
      K * (kP (kH θ N) : ℝ) ^ 4 * (kH θ N : ℝ) ^ 3 * (Real.log (kX N : ℝ)) ^ 2 ≤ (kX N : ℝ) ^ 3 ∧
      K * (kP (kH θ N) : ℝ) ^ 4 ≤ (kX N : ℝ) ∧
      K * (kH θ N : ℝ) ≤ (Nat.floor N : ℝ) ∧
      K ≤ (kz (kP (kH θ N)) : ℝ) ∧
      Real.log (Real.log N) ≤ (kz (kP (kH θ N)) : ℝ) ∧
      Real.log (Real.log N) ≤ Real.log (kX N : ℝ) := by
  have hb0 : 0 < 1 - θ := by linarith
  have ev : ∀ᶠ N : ℝ in Filter.atTop, 16 ≤ N ∧ 2 * K + 2 ≤ N ^ θ ∧
      64 * K / θ ^ 4 + 1 + 4 / θ ≤ Real.log N ∧
      K + 1 + 14 * |Real.log (θ / 4)| ≤ Real.log (Real.log N) ∧
      (K * 3 ^ 60 * 2 ^ 3 * 2) * Real.log N ^ 63 ≤ N ^ θ ∧
      (K ^ 2 * 3 ^ 80 * 2 ^ 4 * 2) * Real.log N ^ 84 ≤ N ^ θ ∧
      (2 * 3 ^ 20) * Real.log N ^ 20 ≤ N ^ (1 : ℝ) ∧
      (K * 3 ^ 80 * 2 ^ 2) * Real.log N ^ 82 ≤ N ^ (1 - θ) ∧
      (K * 3 ^ 80) * Real.log N ^ 80 ≤ N ^ (1 : ℝ) ∧
      2 * K + 1 ≤ N ^ (1 - θ) := by
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop hθ0).eventually_ge_atTop (2 * K + 2),
      Real.tendsto_log_atTop.eventually_ge_atTop (64 * K / θ ^ 4 + 1 + 4 / θ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
        (K + 1 + 14 * |Real.log (θ / 4)|),
      params_poly 63 (K * 3 ^ 60 * 2 ^ 3 * 2) θ hθ0,
      params_poly 84 (K ^ 2 * 3 ^ 80 * 2 ^ 4 * 2) θ hθ0,
      params_poly 20 (2 * 3 ^ 20) 1 one_pos,
      params_poly 82 (K * 3 ^ 80 * 2 ^ 2) (1 - θ) hb0,
      params_poly 80 (K * 3 ^ 80) 1 one_pos,
      (tendsto_rpow_atTop hb0).eventually_ge_atTop (2 * K + 1)]
      with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h16, hth, hL0, hLL0, p1, p2, p3, p4, p5, p6⟩ := hN0 N hN
  clear hN0 ev
  rw [Real.rpow_one] at p3 p5
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  set L := Real.log N with hLdef
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hK0 : 0 ≤ 64 * K / θ ^ 4 := by positivity
  have hθL : 4 / θ ≤ L := by linarith
  have hθL' : 4 ≤ θ * L := by
    have := (div_le_iff₀ hθ0).mp hθL
    linarith
  have hL1 : 1 ≤ L := by
    have : 4 ≤ 4 / θ := by rw [le_div_iff₀ hθ0]; nlinarith only [hθ0, hθ1]
    linarith
  set a := N ^ θ with ha
  set b := N ^ (1 - θ) with hbdef
  have hapos : 0 < a := Real.rpow_pos_of_pos hNpos θ
  have hab : a * b = N := by
    rw [ha, hbdef, ← Real.rpow_add hNpos]
    simp
  have haN : a ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 hθ1.le
    simpa using this
  have hloga : Real.log a = θ * L := by rw [ha, Real.log_rpow hNpos]
  set H := kH θ N with hHdef
  have hHle : (H : ℝ) ≤ a := by
    simp only [hHdef, kH]
    exact Nat.floor_le hapos.le
  have hHgt : a - 1 < (H : ℝ) := by
    have : a < (H : ℝ) + 1 := by
      simp only [hHdef, kH]
      exact Nat.lt_floor_add_one a
    linarith
  have hHhalf : a / 2 ≤ (H : ℝ) := by linarith
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hHpos : (0 : ℝ) < H := by linarith
  have hfl : N - 1 < (Nat.floor N : ℝ) := Nat.sub_one_lt_floor N
  have hX : (kX N : ℝ) = 4 * (Nat.floor N : ℝ) := by simp [kX]
  have hXge : N ≤ (kX N : ℝ) := by rw [hX]; linarith
  have hfl2 : (Nat.floor N : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hXle : (kX N : ℝ) ≤ N ^ 2 := by rw [hX]; nlinarith only [hfl2, h16]
  have hXpos : 0 < (kX N : ℝ) := by linarith
  have hlX : Real.log (kX N : ℝ) ≤ 2 * L := by
    calc Real.log (kX N : ℝ) ≤ Real.log (N ^ 2) := Real.log_le_log hXpos hXle
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hlX0 : 0 ≤ Real.log (kX N : ℝ) := Real.log_nonneg (by linarith)
  have hlXL : L ≤ Real.log (kX N : ℝ) := Real.log_le_log hNpos hXge
  have hl2lt := Real.log_two_lt_d9
  have hl2gt := Real.log_two_gt_d9
  have hlH : θ * L / 2 ≤ Real.log H := by
    have h4 : θ * L - Real.log 2 ≤ Real.log H := by
      calc θ * L - Real.log 2 = Real.log (a / 2) := by
            rw [Real.log_div hapos.ne' (by norm_num), hloga]
        _ ≤ Real.log H := Real.log_le_log (by positivity) hHhalf
    norm_num at hl2lt
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.log 2 (H + 2) := ⟨_, rfl⟩
  have hP : (kP H : ℝ) = (m : ℝ) ^ 20 := by rw [hm]; simp [kP]
  have hm_up : (m : ℝ) ≤ 3 * L := by
    have h1 : 2 ^ m ≤ H + 2 := by rw [hm]; exact Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ m ≤ (H : ℝ) + 2 := by exact_mod_cast h1
    have h3 : (H : ℝ) + 2 ≤ N ^ 2 := by nlinarith only [hHle, haN, h16]
    have h4 : (m : ℝ) * Real.log 2 ≤ 2 * L := by
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (le_trans h2 h3)
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    norm_num at hl2gt
    linarith only [h4, mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ Real.log 2 - 2 / 3)]
  have hm_lo : θ * L / 4 ≤ (m : ℝ) := by
    have h1 : H + 2 < 2 ^ (m + 1) := by rw [hm]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (H : ℝ) < (2 : ℝ) ^ (m + 1) := by
      have : ((H + 2 : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    have h3 : Real.log H < ((m : ℝ) + 1) * Real.log 2 := by
      have := Real.log_lt_log hHpos h2
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    norm_num at hl2lt
    linarith only [h3, hlH, hθL', mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)]
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hP1 : (1 : ℝ) ≤ kP H := by rw [hP]; exact one_le_pow₀ hm1
  have hPle : (kP H : ℝ) ≤ (3 * L) ^ 20 := by
    rw [hP]; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_up 20
  have hP0 : (0 : ℝ) ≤ kP H := by linarith
  have h3L : (3 * L) ^ 20 = 3 ^ 20 * L ^ 20 := by ring
  have hPN : (kP H : ℝ) ≤ N / 2 := by linarith
  have hb1 : 1 ≤ b := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · calc K * (kP H : ℝ) ^ 3 * Real.log (kX N : ℝ) ^ 3
          ≤ K * ((3 * L) ^ 20) ^ 3 * (2 * L) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPle 3) hK.le)
              (pow_le_pow_left₀ hlX0 hlX 3) (pow_nonneg hlX0 3) (by positivity)
      _ = (K * 3 ^ 60 * 2 ^ 3) * L ^ 63 := by ring
      _ ≤ a / 2 := by linarith only [p1]
      _ ≤ H := hHhalf
  · have h2PH : 2 * (kP H : ℝ) * H ≤ N ^ 2 := by
      calc 2 * (kP H : ℝ) * H ≤ 2 * (N / 2) * N :=
            mul_le_mul (by linarith) (by linarith) hHpos.le (by linarith)
        _ = N ^ 2 := by ring
    have h2PH1 : 1 ≤ 2 * (kP H : ℝ) * H := by nlinarith only [hP1, hH1]
    have hlg0 : 0 ≤ Real.log (2 * (kP H : ℝ) * H) := Real.log_nonneg h2PH1
    have hlg : Real.log (2 * (kP H : ℝ) * H) ≤ 2 * L := by
      calc Real.log (2 * (kP H : ℝ) * H) ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) h2PH
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    have hA : K * (kP H : ℝ) ^ 2 * Real.log (2 * (kP H : ℝ) * H) ^ 2 ≤ Real.sqrt H := by
      rw [Real.le_sqrt (by positivity) hHpos.le]
      calc (K * (kP H : ℝ) ^ 2 * Real.log (2 * (kP H : ℝ) * H) ^ 2) ^ 2
            = K ^ 2 * (kP H : ℝ) ^ 4 * Real.log (2 * (kP H : ℝ) * H) ^ 4 := by ring
        _ ≤ K ^ 2 * ((3 * L) ^ 20) ^ 4 * (2 * L) ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPle 4) (by positivity))
              (pow_le_pow_left₀ hlg0 hlg 4) (pow_nonneg hlg0 4) (by positivity)
        _ = (K ^ 2 * 3 ^ 80 * 2 ^ 4) * L ^ 84 := by ring
        _ ≤ a / 2 := by linarith only [p2]
        _ ≤ H := hHhalf
    calc K * (kP H : ℝ) ^ 2 * Real.sqrt H * Real.log (2 * (kP H : ℝ) * H) ^ 2
          = (K * (kP H : ℝ) ^ 2 * Real.log (2 * (kP H : ℝ) * H) ^ 2) * Real.sqrt H := by ring
      _ ≤ Real.sqrt H * Real.sqrt H := mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)
      _ = H := Real.mul_self_sqrt hHpos.le
  · have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h4θ : 0 ≤ 4 / θ := by positivity
    have hK1 : 64 * K / θ ^ 4 ≤ L ^ 2 := by linarith only [hL0, hLL, h4θ]
    have hKL : 64 * K ≤ θ ^ 4 * L ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < θ ^ 4)).mp hK1
      linarith
    have hθL2 : 0 ≤ θ * L / 2 := by linarith
    calc K * Real.log (kX N : ℝ) ^ 2 ≤ K * (2 * L) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlX0 hlX 2) hK.le
      _ ≤ θ ^ 4 * L ^ 2 * L ^ 2 / 16 := by linarith only [mul_le_mul_of_nonneg_right hKL (sq_nonneg L)]
      _ = (θ * L / 2) ^ 4 := by ring
      _ ≤ Real.log H ^ 4 := pow_le_pow_left₀ hθL2 hlH 4
  · calc K * (kP H : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (kX N : ℝ) ^ 2
          ≤ K * ((3 * L) ^ 20) ^ 4 * a ^ 3 * (2 * L) ^ 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPle 4) hK.le)
              (pow_le_pow_left₀ hHpos.le hHle 3) (by positivity) (by positivity))
              (pow_le_pow_left₀ hlX0 hlX 2) (by positivity) (by positivity)
      _ = ((K * 3 ^ 80 * 2 ^ 2) * L ^ 82) * a ^ 3 := by ring
      _ ≤ b * a ^ 3 := mul_le_mul_of_nonneg_right p4 (by positivity)
      _ ≤ b ^ 3 * a ^ 3 := mul_le_mul_of_nonneg_right (le_self_pow₀ hb1 (by norm_num)) (by positivity)
      _ = (a * b) ^ 3 := by ring
      _ = N ^ 3 := by rw [hab]
      _ ≤ (kX N : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le hXge 3
  · calc K * (kP H : ℝ) ^ 4 ≤ K * ((3 * L) ^ 20) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hPle 4) hK.le
      _ = (K * 3 ^ 80) * L ^ 80 := by ring
      _ ≤ N := p5
      _ ≤ (kX N : ℝ) := hXge
  · calc K * (H : ℝ) ≤ (b / 2) * a := by
          apply mul_le_mul (by linarith) hHle (by linarith) (by linarith)
      _ = (a * b) / 2 := by ring
      _ = N / 2 := by rw [hab]
      _ ≤ (Nat.floor N : ℝ) := by linarith
  all_goals
    have hz : 14 * Real.log m - 1 ≤ (kz (kP H) : ℝ) := by
      have h1 : kP H < 4 ^ (kz (kP H) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : (m : ℝ) ^ 20 < (4 : ℝ) ^ (kz (kP H) + 1) := by
        rw [← hP]
        exact_mod_cast h1
      have h3 : 20 * Real.log m < ((kz (kP H) : ℝ) + 1) * Real.log 4 := by
        have := Real.log_lt_log (by positivity) h2
        rw [Real.log_pow, Real.log_pow] at this
        push_cast at this
        linarith
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
      have hz0 : (0 : ℝ) ≤ kz (kP H) := Nat.cast_nonneg _
      norm_num at hl2lt
      rw [h4] at h3
      linarith only [h3, hlm, hz0, mul_le_mul_of_nonneg_left hl2lt.le (by linarith : (0 : ℝ) ≤ (kz (kP H) : ℝ) + 1)]
    have hlm : Real.log (θ / 4) + Real.log L ≤ Real.log m := by
      rw [← Real.log_mul (by positivity) hLpos.ne']
      apply Real.log_le_log (by positivity)
      have : θ / 4 * L = θ * L / 4 := by ring
      linarith
    have hc := neg_abs_le (Real.log (θ / 4))
    have hca := abs_nonneg (Real.log (θ / 4))
    have hLLL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
  · linarith
  · linarith
  · linarith

end KcSpe
end
