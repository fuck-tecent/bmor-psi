import Conjectures.Goldbach.Ogp12DiagonalPrimes.Core
import Conjectures.Goldbach.Ogp12DiagonalWeighted.EnergySaving

namespace Conjectures.Goldbach.Ogp12DiagonalPrimes_aux

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset Filter ArithmeticFunction
open scoped Classical
noncomputable section

def secondSum1 (a b : ℕ) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs a b X q c, typeII (smallCut X θ) (largeCut X) (normSq a b z)

def bilinear1Q (a b : ℕ) (Q : FormQuad) (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ p ∈ quadPairs a b Q X θ q c,
    (moebius (radForm Q.1 p.1) : ℝ) * beta (smallCut X θ) (radForm Q.2.1 p.2)

def indexWeight1 (a b : ℕ) (X θ : ℝ) (i : Σ _ : ℕ × ℤ, ℕ) : ℝ :=
  (moebius i.2 : ℝ) * beta (smallCut X θ) (normSq a b i.1 / i.2)

lemma secondSum1_eq_indices {a b : ℕ} (X θ : ℝ) (q c : ℕ) :
    secondSum1 a b X θ q c = ∑ i ∈ indices a b X θ q c, indexWeight1 a b X θ i := by
  rw [secondSum1, indices, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [typeII]
  symm
  refine sum_subset (s₁ := active a b X θ t) ?_ ?_
  · intro d hd
    obtain ⟨hdvd, hlt, _⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hdvd, hlt⟩
  · intro d hd hnot
    obtain ⟨hdvd, hlt⟩ := mem_filter.mp hd
    by_cases hs : Squarefree d
    · have ht' : normSq a b t / d ≤ smallCut X θ :=
        le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hdvd, hlt, hs, h⟩)
      simp only [indexWeight1, beta_zero ht', mul_zero]
    · simp [indexWeight1, moebius_eq_zero_of_not_squarefree hs]

theorem secondSum1_eq_bilinear1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    secondSum1 a b X θ q c =
      ∑ Q ∈ canonicalQuadruples a b,
        (1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ))) *
          bilinear1Q a b Q X θ q c := by
  rw [secondSum1_eq_indices]
  have hm : ∀ x ∈ allQuadPairs a b X θ q c, indexOfQ x.1 x.2 ∈ indices a b X θ q c := by
    intro x hx_mem
    obtain ⟨hQ, hp⟩ := mem_sigma.mp hx_mem
    exact indexOfQ_mem ha hb hab hQ hx hp
  calc
    ∑ i ∈ indices a b X θ q c, indexWeight1 a b X θ i
      = ∑ i ∈ indices a b X θ q c,
          ∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
            (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) *
              indexWeight1 a b X θ (indexOfQ x.1 x.2) := by
        refine sum_congr rfl fun i hi => ?_
        have heq : ∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
            (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) *
              indexWeight1 a b X θ (indexOfQ x.1 x.2) =
            (∑ x ∈ (allQuadPairs a b X θ q c).filter (fun x => indexOfQ x.1 x.2 = i),
              (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ)))) *
              indexWeight1 a b X θ i := by
          rw [sum_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2]
        rw [heq, fiber_weight_sum ha hb hab hi, one_mul]
    _ = ∑ x ∈ allQuadPairs a b X θ q c,
          (1 / (((autForm x.1.1).card : ℝ) * ((autForm x.1.2.1).card : ℝ))) *
            indexWeight1 a b X θ (indexOfQ x.1 x.2) :=
        sum_fiberwise_of_maps_to hm _
    _ = ∑ Q ∈ canonicalQuadruples a b,
          (1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ))) *
            bilinear1Q a b Q X θ q c := by
        rw [allQuadPairs, sum_sigma]
        refine sum_congr rfl fun Q hQ => ?_
        rw [bilinear1Q, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        congr 1
        obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
        have hm0 : 0 < radForm Q.1 p.1 := by
          have := (mem_quadPairs hA hB).mp hp |>.2.2.2.2.2.1; omega
        have hd : normSq a b (indexOfQ Q p).1 / (indexOfQ Q p).2 = radForm Q.2.1 p.2 := by
          rw [indexOfQ_norm ha hb hab hQ hp]
          exact Nat.mul_div_cancel_left _ hm0
        rw [indexWeight1, hd]
        rfl

def coefficient1Q (Q : FormQuad) (X θ : ℝ) (w z : ℤ × ℤ) : ℂ :=
  let u := (projForm Q.2.2.2 w z).toNat
  if activeAxis X u then ((beta (smallCut X θ) (radForm Q.2.1 w) : ℝ) : ℂ) else 0

lemma coefficient1Q_le {a b : ℕ} {Q : FormQuad} (hB : IsReduced a b Q.2.1)
    {X θ : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    {w : ℤ × ℤ} (hw : w ∈ directionsQ a b Q X θ) (z : ℤ × ℤ) :
    ‖coefficient1Q Q X θ w z‖ ≤ Real.log X ^ 2 := by
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hp, hle⟩ := directionQ_size hB hw
  unfold coefficient1Q
  dsimp only
  split
  next =>
    have hbeta := beta_bounds (smallCut X θ) (radForm Q.2.1 w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbeta.1]
    have hlog : Real.log (radForm Q.2.1 w) ≤ Real.log X :=
      Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.cast_le.mpr hle).trans (Nat.floor_le hx'))
    exact (hbeta.2.trans hlog).trans (le_self_pow₀ hl (by decide : 2 ≠ 0))
  next => rw [norm_zero]; exact sq_nonneg _

lemma coefficient1Q_pos_norm {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X θ : ℝ} {w z : ℤ × ℤ} (hc : coefficient1Q Q X θ w z ≠ 0) :
    0 < radForm Q.1 z := by
  by_contra! h
  have hn : (radForm Q.1 z : ℤ) = 0 := by omega
  rw [radForm_int hA] at hn
  have hsq := isReduced_sq_le hA (vec2 z)
  rw [hn] at hsq
  have hz0 : z.1 = 0 ∧ z.2 = 0 := by
    simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have hproj0 : projForm Q.2.2.2 w z = 0 := by
    simp [projForm, vec2, hz0.1, hz0.2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact hc (by simp [coefficient1Q, hproj0, activeAxis, Nat.not_prime_zero])

theorem bilinear1Q_eq_lines {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    (bilinear1Q a b Q X θ q c : ℂ) = ∑ w ∈ directionsQ a b Q X θ,
      ∑' z, coefficient1Q Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z := by
  obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  let F := fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
    coefficient1Q Q X θ t.1 t.2 * maskQ Q q c t.1 (amplitudeQ a b Q X t.1) t.2
  let S := directionsQ a b Q X θ ×ˢ discQ Q.1 X
  let T := S.filter fun t => (t.2, t.1) ∈ quadPairs a b Q X θ q c
  calc
    (bilinear1Q a b Q X θ q c : ℂ) = ∑ t ∈ T, F t := by
      rw [bilinear1Q, Complex.ofReal_sum]
      refine sum_bij' (fun p _ => (p.2, p.1)) (fun t _ => (t.2, t.1))
        ?_ (fun t ht => (mem_filter.mp ht).2) (fun _ _ => rfl) (fun _ _ => rfl) ?_
      · intro p hp
        obtain ⟨hw, hz, _⟩ := directionQ_of_pair ha hb hab hQ hx hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hz⟩, hp⟩
      · intro p hp
        obtain ⟨hom, hcm, _, _, _, hbig, _, hle, hmod, _, _⟩ := (mem_quadPairs hA hB).mp hp
        have hax : activeAxis X (projForm Q.2.2.2 p.2 p.1).toNat :=
          (directionQ_of_pair ha hb hab hQ hx hp).2.2
        rw [mul_comm] at hle hmod
        simp only [F, coefficient1Q, hax, ite_true, maskQ, amplitudeQ, hmod, hom, hbig, hle,
          and_self, true_and, Complex.ofReal_mul, Complex.ofReal_intCast]
        rw [ite_eq_left ⟨hcm, trivial⟩]
        ring
    _ = ∑ t ∈ S, F t := by
      refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
      refine of_not_not fun h => hnot (mem_filter.mpr ⟨ht, ?_⟩)
      obtain ⟨hcoeff, hmask⟩ := mul_ne_zero_iff.mp h
      obtain ⟨hmod, hamp⟩ := maskQ_ne hmask
      obtain ⟨hom, hcm, hbig, hle, hsf⟩ := amplitudeQ_bound hamp
      obtain ⟨_, hod, hcd, _, hsm, _⟩ := mem_filter.mp (mem_product.mp ht).1
      have hax : activeAxis X (projForm Q.2.2.2 t.1 t.2).toNat := by
        by_contra hc; exact hcoeff (by simp [coefficient1Q, hc])
      rw [mul_comm] at hle hmod
      exact (mem_quadPairs hA hB).mpr ⟨hom, hcm, hsf, hod, hcd, hbig, hsm, hle, hmod, hax.1, hax.2.1⟩
    _ = _ := by
      unfold S; rw [sum_product]
      refine sum_congr rfl fun w hw => Eq.symm (tsum_eq_sum ?_)
      intro z hz
      exact of_not_not fun h => hz (amplitudeQ_support hA (directionQ_size hB hw).1
        (maskQ_ne (mul_ne_zero_iff.mp h).2).2)

private lemma line_summable1Q {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X θ : ℝ} (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w) :
    Summable fun z => coefficient1Q Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z := by
  refine summable_of_ne_finset_zero (s := discQ Q.1 X) fun z hz => ?_
  exact of_not_not fun h => hz (amplitudeQ_support hA hw (maskQ_ne (mul_ne_zero_iff.mp h).2).2)

theorem averageQ_pairing1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ : ℝ} {q : ℕ} (_hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    (∑' z, coefficient1Q Q X θ w z * averageQ a b Q X q c w p z) =
      ∑' z, coefficient1Q Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z := by
  let F := fun z => coefficient1Q Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z
  let K := hp.1.toFinset
  have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
  have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hp0).symm.trans hp.2.1
  have he (z : ℤ × ℤ) : coefficient1Q Q X θ w z * averageQ a b Q X q c w p z =
      ∑ k ∈ K, p k * F (shiftQ Q.2.2.2 q w k z) := by
    rw [averageQ, tsum_eq_sum (s := K) (fun k hk => by rw [hp0 k hk, zero_mul]), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcoeff : coefficient1Q Q X θ w (shiftQ Q.2.2.2 q w k z) = coefficient1Q Q X θ w z := by
      unfold coefficient1Q; rw [(shiftQ_invariants ha hb hab hA hQ q w k z).1]
    unfold F; rw [hcoeff, mul_left_comm]
  have hfin : ∀ k ∈ K, Summable fun z => p k * F (shiftQ Q.2.2.2 q w k z) := fun k _ =>
    ((line_summable1Q hA q c hw).comp_injective
      (Equiv.addRight ((k * (q : ℤ)) • turnQ Q.2.2.2 w)).injective).mul_left (p k)
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin]
  calc
    _ = ∑ k ∈ K, p k * (∑' z, F z) := by
      refine sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      exact congrArg (p k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turnQ Q.2.2.2 w)).tsum_eq F)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

theorem averageQ_window1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w) {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    (∑' z, coefficient1Q Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z) =
      ∑ z ∈ windowQ Q (4 * X) q c w, coefficient1Q Q X θ w z * averageQ a b Q X q c w p z := by
  rw [← averageQ_pairing1 ha hb hab hA hQ hq c hw hp]
  apply tsum_eq_sum
  intro z hz
  by_contra h
  obtain ⟨hc, ha'⟩ := mul_ne_zero_iff.mp h
  exact hz ((mem_windowQ hA).mpr ⟨Nat.mul_pos hw (coefficient1Q_pos_norm hA hc),
    averageQ_support ha hb hab hA hB hQ hx q c hp ha'⟩)

theorem line_cost1Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T)
    {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : w ∈ directionsQ a b Q X θ)
    {p : ℤ → ℂ} (hp : KernelQ b Q X q w p) :
    ‖∑' z, coefficient1Q Q X θ w z * maskQ Q q c w (amplitudeQ a b Q X w) z‖ ≤
      ((windowQ Q (4 * X) q c w).card : ℝ) * (Real.log X ^ 4 / T) + T * energyQ a b Q X q c w p := by
  have hw' := (directionQ_size hB hw).1
  rw [averageQ_window1 ha hb hab hA hB hQ hx hq c hw' hp,
    ← energyQ_eq ha hb hab hA hB hQ hx hq c hw' hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ windowQ Q (4 * X) q c w,
          (Real.log X ^ 4 / T + T * ‖averageQ a b Q X q c w p z‖ ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (coefficient1Q_le hB hx hl hw z) (norm_nonneg _)).trans ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith only [sq_nonneg (Real.log X ^ 2 - T * ‖averageQ a b Q X q c w p z‖),
        sq_nonneg (Real.log X ^ 2), sq_nonneg (T * ‖averageQ a b Q X q c w p z‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        ((averageQ_summable ha hb hab hA hB hQ hx q c hw' hp).sum_le_tsum
          _ (fun _ _ => sq_nonneg _)) ht.le) _

theorem bilinear1Q_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQ : Q ∈ canonicalQuadruples a b)
    {X θ T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (hp : ∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ a b Q X θ, KernelQ b Q X q w (p q w)) :
    ∑ q ∈ unitModuli X θ c, |bilinear1Q a b Q X θ q (c q)| ≤
      12 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log (4 * X)) ^ energyExp *
        (Real.log X ^ 4 / T) +
      T * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ,
        energyQ a b Q X q (c q) w (p q w)) := by
  obtain ⟨_, _, hA, hB, hQuad⟩ := (mem_canonicalQuadruples ha hb).mp hQ
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (window_count_Q ha hb hA hB hx hθ hθ' c (directionsQ a b Q X θ))
    (by positivity : 0 ≤ Real.log X ^ 4 / T)) _)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, bilinear1Q_eq_lines ha hb hab hQ hx,
    sum_mul, mul_sum, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w hw =>
    line_cost1Q ha hb hab hA hB hQuad hx hl ht hq' (c q) hw (hp q hq w hw))

private lemma second_estimate1_alg (K j : ℕ) (C0 X L : ℝ) (hL : 0 < L) :
    C0 * X * (2 * L) ^ K * (L ^ 4 / L ^ (K + 4 + (j + 1))) +
      L ^ (K + 4 + (j + 1)) * (X / L ^ (K + 4 + (j + 1) + (j + 1))) =
      (C0 * (2 : ℝ) ^ K + 1) * (X / L ^ (j + 1)) := by
  rw [mul_pow, pow_add L (K + 4 + (j + 1)), pow_add L (K + 4), pow_add L K]
  set P2 : ℝ := (2 : ℝ) ^ K
  set L1 : ℝ := L ^ K
  set L4 : ℝ := L ^ 4
  set Lj : ℝ := L ^ (j + 1)
  have hL1 : L1 ≠ 0 := by positivity
  have hL4 : L4 ≠ 0 := by positivity
  have hLj : Lj ≠ 0 := by positivity
  field_simp

theorem second_estimate1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |secondSum1 a b X θ q (c q)| ≤ X / Real.log X ^ j := by
  intro j
  let C0 : ℝ := 12 * ((56 * (a * b) ^ 3 : ℝ) ^ 2)
  let Nq : ℕ := (canonicalQuadruples a b).card
  let m : ℕ := energyExp + 4 + (j + 1)
  have hall : ∀ᶠ X : ℝ in atTop, ∀ Q ∈ canonicalQuadruples a b, ∀ c : ℕ → ℕ,
      ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
        (∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ a b Q X θ, KernelQ b Q X q w (p q w)) ∧
        ∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ, energyQ a b Q X q (c q) w (p q w) ≤
          X / Real.log X ^ (m + (j + 1)) := by
    rw [Filter.eventually_all_finset]
    intro Q hQ
    exact energy_saving_Q ha hb hab hQ hθ hθ' (m + (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large ((Nq : ℝ) * (C0 * (2 : ℝ) ^ energyExp + 1)), hall] with X hx hl hl' he
  intro c
  have hlog := Real.log_pos hx
  have hl1 : 1 ≤ Real.log X := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hx' : 0 < X := by linarith
  have hu : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hu' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  calc
    ∑ q ∈ unitModuli X θ c, |secondSum1 a b X θ q (c q)|
      ≤ ∑ q ∈ unitModuli X θ c, ∑ Q ∈ canonicalQuadruples a b, |bilinear1Q a b Q X θ q (c q)| := by
        refine sum_le_sum fun q _ => ?_
        rw [secondSum1_eq_bilinear1 ha hb hab hx.le]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q hQ => ?_)
        obtain ⟨_, _, hA, hB, _⟩ := (mem_canonicalQuadruples ha hb).mp hQ
        have h1 : (1 : ℝ) ≤ ((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ) :=
          one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (autForm_card_pos hA))
            (Nat.one_le_cast.mpr (autForm_card_pos hB))
        rw [abs_mul, abs_of_pos (by positivity :
          0 < 1 / (((autForm Q.1).card : ℝ) * ((autForm Q.2.1).card : ℝ)))]
        exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ h1 (by positivity))
    _ = ∑ Q ∈ canonicalQuadruples a b, ∑ q ∈ unitModuli X θ c, |bilinear1Q a b Q X θ q (c q)| :=
        sum_comm
    _ ≤ ∑ _Q ∈ canonicalQuadruples a b, (C0 * (2 : ℝ) ^ energyExp + 1) * (X / Real.log X ^ (j + 1)) := by
        refine sum_le_sum fun Q hQ => ?_
        obtain ⟨p, hp, hE⟩ := he Q hQ c
        refine (bilinear1Q_bound ha hb hab hQ hx.le hl1
          (by positivity : 0 < Real.log X ^ m) hθ hθ' c p hp).trans ?_
        have hstep1 : C0 * X * (1 + Real.log (4 * X)) ^ energyExp * (Real.log X ^ 4 / Real.log X ^ m) +
            Real.log X ^ m * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ,
              energyQ a b Q X q (c q) w (p q w)) ≤
            C0 * X * (2 * Real.log X) ^ energyExp * (Real.log X ^ 4 / Real.log X ^ m) +
            Real.log X ^ m * (X / Real.log X ^ (m + (j + 1))) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' hu energyExp) (by positivity)
          · exact mul_le_mul_of_nonneg_left hE (by positivity)
        exact hstep1.trans_eq (second_estimate1_alg energyExp j C0 X (Real.log X) hlog)
    _ = (Nq : ℝ) * (C0 * (2 : ℝ) ^ energyExp + 1) * (X / Real.log X ^ (j + 1)) := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_assoc (Nq : ℝ) (C0 * (2 : ℝ) ^ energyExp + 1) (X / Real.log X ^ (j + 1))).symm
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) :=
        mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12DiagonalPrimes_aux
