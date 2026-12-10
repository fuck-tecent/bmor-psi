import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Peak
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Tail

namespace KcWide

open Filter

lemma model_eq (P : ℕ) (hP : 2 ≤ P) (x h i r : ℕ) (hx : 1 < x) (hr : h + i = r)
    (a : ℝ) :
    a * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ i /
      ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * (Real.log (x : ℝ)) ^ 2) =
    a * ((x : ℝ) * (Real.log (x : ℝ)) ^ (P - 2) / (P : ℝ) ^ r) *
      (Real.exp (-((P : ℝ) * Real.log (Real.log (x : ℝ)))) *
        ((P : ℝ) * Real.log (Real.log (x : ℝ))) ^ i / (Nat.factorial i : ℝ)) := by
  have hL : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have he : Real.exp ((P : ℝ) * Real.log (Real.log (x : ℝ))) = Real.log (x : ℝ) ^ P := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hL, Real.rpow_natCast]
  rw [Real.exp_neg, he, ← hr, pow_add, mul_pow]
  have hsplit : Real.log (x : ℝ) ^ P = Real.log (x : ℝ) ^ (P - 2) * Real.log (x : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hP]
  rw [hsplit]
  field_simp

lemma ev_two_le (P : ℕ) (hP : 2 ≤ P) (C η : ℝ) (hη : 0 < η) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ r : ℕ, (r : ℝ) ≤ C * Real.log (Real.log (x : ℝ)) →
      (2 : ℝ) ≤ η * ((x : ℝ) * (Real.log (x : ℝ)) ^ (P - 2) / (P : ℝ) ^ r) := by
  obtain ⟨x₁, hx₁⟩ := wide_pow_small P (by omega) C 1 (η / 2) one_pos (by positivity)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨max x₁ x₂, fun x hx r hr => ?_⟩
  have hpow := hx₁ x ((le_max_left _ _).trans hx) r hr
  rw [Real.rpow_one] at hpow
  have hL : 1 ≤ Real.log (x : ℝ) := hx₂ x ((le_max_right _ _).trans hx)
  have hge : 1 ≤ Real.log (x : ℝ) ^ (P - 2) := one_le_pow₀ hL
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hp r)]
  have hm := mul_le_mul_of_nonneg_left hge (mul_nonneg hη.le (Nat.cast_nonneg x))
  linarith only [hpow, hm]
end KcWide

namespace KcSliceTv

lemma normalized {f g : ℕ → ℝ} {A D η : ℝ}
    (hf : Summable f) (hg : HasSum g 1) (hg0 : ∀ i, 0 ≤ g i)
    (hA : 0 < A) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hlo : (∑' i, f i) ≤ D) (hhi : D - (∑' i, f i) ≤ η * A)
    (hL : (∑' i, |f i - A * g i|) ≤ η * A) :
    (∑' i, |f i / D - g i|) ≤ 5 * η := by
  have hs := hf.sub (hg.summable.mul_left A)
  have hsum : |(∑' i, f i) - A| ≤ η * A := by
    have h := norm_tsum_le_tsum_norm hs.norm
    simp only [Real.norm_eq_abs, hf.tsum_sub (hg.summable.mul_left A), tsum_mul_left,
      hg.tsum_eq, mul_one] at h
    exact h.trans hL
  obtain ⟨h1, h2⟩ := abs_le.mp hsum
  have h3 : A * (3 / 4) ≤ D := by nlinarith only [h1, hlo, mul_le_mul_of_nonneg_right hη hA.le]
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h3
  have hAD : |A - D| ≤ 2 * (η * A) := by
    apply abs_le.mpr
    constructor <;> nlinarith only [h1, h2, hlo, hhi, mul_nonneg hη0 hA.le]
  have hpoint (i : ℕ) :
      |f i / D - g i| ≤ (|f i - A * g i| + |A - D| * g i) / D := by
    have heq : f i / D - g i = ((f i - A * g i) + (A - D) * g i) / D := by
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hD]
    apply div_le_div_of_nonneg_right _ hD.le
    simpa only [abs_mul, abs_of_nonneg (hg0 i)] using
      abs_add_le (f i - A * g i) ((A - D) * g i)
  have htv := Summable.tsum_le_tsum hpoint ((hf.div_const D).sub hg.summable).abs
    ((hs.abs.add (hg.summable.mul_left |A - D|)).div_const D)
  rw [tsum_div_const, hs.abs.tsum_add (hg.summable.mul_left |A - D|), tsum_mul_left,
    hg.tsum_eq, mul_one] at htv
  refine htv.trans ((div_le_iff₀ hD).mpr ?_)
  nlinarith only [hL, hAD, mul_le_mul_of_nonneg_left h3 hη0, mul_nonneg hη0 hA.le]

lemma peak_tail {f g : ℕ → ℝ} {A e tF tG : ℝ} (W : Set ℕ)
    (hf : Summable f) (hg : HasSum g 1) (hf0 : ∀ i, 0 ≤ f i)
    (hg0 : ∀ i, 0 ≤ g i) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hpeak : ∀ i ∈ W, |f i - A * g i| ≤ e * A * g i)
    (hfTail : (∑' i, Wᶜ.indicator f i) ≤ tF * A)
    (hgTail : (∑' i, Wᶜ.indicator g i) ≤ tG) :
    (∑' i, |f i - A * g i|) ≤ (e + tF + tG) * A := by
  classical
  have hpoint (i : ℕ) : |f i - A * g i| ≤
      e * A * g i + Wᶜ.indicator f i + A * Wᶜ.indicator g i := by
    by_cases hi : i ∈ W
    · have hni : i ∉ Wᶜ := hi |> Set.notMem_compl_iff.mpr
      simpa only [Set.indicator_of_notMem hni, add_zero, mul_zero] using hpeak i hi
    · have hy : i ∈ Wᶜ := hi
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have h := abs_sub (f i) (A * g i)
      rw [abs_of_nonneg (hf0 i), abs_of_nonneg (mul_nonneg hA (hg0 i))] at h
      linarith only [h, mul_nonneg (mul_nonneg he hA) (hg0 i)]
  have hs := hg.summable.mul_left (e * A)
  have ht := hf.indicator Wᶜ
  have hu := (hg.summable.indicator Wᶜ).mul_left A
  have h := Summable.tsum_le_tsum hpoint (hf.sub (hg.summable.mul_left A)).abs
    ((hs.add ht).add hu)
  rw [(hs.add ht).tsum_add hu, hs.tsum_add ht, tsum_mul_left, tsum_mul_left,
    hg.tsum_eq, mul_one] at h
  nlinarith only [h, hfTail, mul_le_mul_of_nonneg_left hgTail hA]

end KcSliceTv

namespace KcSliceTv

open KcSatheShift KcBeyondPbClt Filter
open scoped Classical

noncomputable section

def countAt (b : ℤ) (r x i : ℕ) : ℝ :=
  if i ≤ r then (sliceCount b (r - i) i x : ℝ) else 0

lemma countAt_eq (b : ℤ) (r x i : ℕ) :
    countAt b r x i =
      (((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧
        ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = r+1 ∧
        i ≤ r ∧ (Int.natAbs ((p:ℤ)-b)).factorization (Pb b) = r-i)).card : ℝ) := by
  unfold countAt
  by_cases hi : i ≤ r
  · rw [ite_eq_left hi]
    unfold sliceCount shiftNat
    rw [Nat.sub_add_cancel hi]
    congr 2
    ext p
    simp only [Finset.mem_filter, hi, true_and, and_comm]
  · rw [ite_eq_right hi]
    simp only [hi, false_and, and_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]

lemma countAt_summable (b : ℤ) (r x : ℕ) : Summable (countAt b r x) := by
  apply summable_of_ne_finset_zero (s := Finset.range (r+1))
  intro i hi
  exact ite_eq_right (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)

lemma countAt_mass (b : ℤ) (hb : b ≠ 0) (r x : ℕ) :
    (∑' i, countAt b r x i) ≤ (pib b (r+1) x : ℝ) ∧
    (pib b (r+1) x : ℝ) - (∑' i, countAt b r x i) ≤ 2 := by
  have he : (∑' i, countAt b r x i) =
      ∑ h ∈ Finset.range (r+1), (sliceCount b h (r-h) x : ℝ) := by
    rw [tsum_eq_sum (f := countAt b r x) (s := Finset.range (r+1)) (fun i hi => ite_eq_right
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi :
        ¬ i ≤ r))]
    have ref := Finset.sum_range_reflect (fun h => (sliceCount b h (r-h) x : ℝ)) (r+1)
    rw [← ref]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [countAt, ite_eq_left hir, Nat.add_sub_cancel, Nat.sub_sub_self hir]
  rw [he]
  obtain ⟨ha,hbnd⟩ := pib_sub_sum_sliceCount_bounds hb r x
  exact ⟨sub_nonneg.mp ha,hbnd⟩

lemma exception_bound {b : ℤ} (hb : b ≠ 0) {j : ℕ} (hj : 1 ≤ j) (x : ℕ) :
    ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧
      ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j ∧
      (Int.natAbs ((p:ℤ)-b)).factorization (Pb b) = j)).card ≤ 2 := by
  let Q := Pb b ^ j
  let S : Finset ℕ := {Int.toNat (b + (Q : ℤ)), Int.toNat (b - (Q : ℤ))}
  apply le_trans (Finset.card_le_card (t := S) ?_) Finset.card_le_two
  intro p hp
  obtain ⟨_, hcf, hv⟩ := (Finset.mem_filter.mp hp).2
  let n := Int.natAbs ((p:ℤ)-b)
  change ArithmeticFunction.cardFactors n = j at hcf
  change n.factorization (Pb b) = j at hv
  have hn : n ≠ 0 := by
    intro he
    rw [he, ArithmeticFunction.cardFactors_zero] at hcf
    omega
  have hd : Q ∣ n := by
    change Pb b ^ j ∣ n
    rw [← hv]
    exact Nat.ordProj_dvd _ _
  obtain ⟨k, hk⟩ := hd
  have hQ : Q ≠ 0 := pow_ne_zero _ (Pb_prime hb).ne_zero
  have hk0 : k ≠ 0 := fun e => hn (by simpa only [e, mul_zero] using hk)
  have hQj : ArithmeticFunction.cardFactors Q = j := by
    simp only [Q, ArithmeticFunction.cardFactors_pow,
      ArithmeticFunction.cardFactors_apply_prime (Pb_prime hb), mul_one]
  rw [hk, ArithmeticFunction.cardFactors_mul hQ hk0, hQj] at hcf
  have hk1 : k = 1 := by
    by_contra h
    have hpr := Nat.minFac_prime h
    obtain ⟨m, hm⟩ := Nat.minFac_dvd k
    have hm0 : m ≠ 0 := fun e => hk0 (by simpa only [e, mul_zero] using hm)
    have hc := ArithmeticFunction.cardFactors_mul hpr.ne_zero hm0
    rw [ArithmeticFunction.cardFactors_apply_prime hpr, ← hm] at hc
    omega
  rw [hk1, mul_one] at hk
  have hh := Int.natAbs_eq ((p:ℤ)-b)
  change n = Q at hk
  change (p:ℤ)-b = (n:ℤ) ∨ (p:ℤ)-b = -(n:ℤ) at hh
  rw [hk] at hh
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  rcases hh with h | h
  · exact Or.inl (by rw [show b + (Q:ℤ) = (p:ℤ) by omega, Int.toNat_natCast])
  · exact Or.inr (by rw [show b - (Q:ℤ) = (p:ℤ) by omega, Int.toNat_natCast])

end
end KcSliceTv

namespace KcSliceTv

open KcSatheShift KcBeyondPbClt Filter
open scoped Classical

noncomputable section

lemma sum_tail_eq (b : ℤ) (r x : ℕ) (W : Set ℕ) :
    (∑' i, Wᶜ.indicator (countAt b r x) i) =
      ∑ i ∈ (Finset.range (r+1)).filter (fun i => i ∉ W), (sliceCount b (r-i) i x : ℝ) := by
  classical
  rw [tsum_eq_sum (s := Finset.range (r+1)) (f := Wᶜ.indicator (countAt b r x)) (by
    intro i hi
    have hle : ¬ i ≤ r := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
    simp only [Set.indicator_apply, countAt, ite_eq_right hle, ite_self])]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hir := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Set.indicator_apply, Set.mem_compl_iff, countAt, ite_eq_left hir]

lemma window_probability_tail {μ M : ℝ} (hμ : 0 < μ) (hM : 0 < M) :
    (∑' i, ({i : ℕ | |(i:ℝ) - μ| ≤ M * Real.sqrt μ} : Set ℕ)ᶜ.indicator
      (PoissonClt.poissonProb μ) i) ≤ 1 / M^2 := by
  let q := PoissonClt.poissonProb μ
  have hq : Summable q := PoissonClt.summable_poissonProb μ
  have hnon : ∀ i, 0 ≤ q i := PoissonClt.poissonProb_nonneg hμ.le
  have hdom : Summable (fun i : ℕ => if M * Real.sqrt μ ≤ |(i:ℝ) - μ| then q i else 0) := by
    apply Summable.of_nonneg_of_le _ _ hq
    · intro i
      split_ifs <;> first | exact hnon i | exact le_rfl
    · intro i
      split_ifs <;> first | exact le_rfl | exact hnon i
  refine le_trans (Summable.tsum_le_tsum (g := fun i : ℕ =>
    if M * Real.sqrt μ ≤ |(i:ℝ) - μ| then q i else 0) ?_ (hq.indicator _) hdom)
    (PoissonClt.poisson_chebyshev_tsum hμ hM)
  intro i
  simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq]
  split_ifs <;> first | exact le_rfl | exact hnon i | linarith

lemma assemble (b : ℤ) (hb : b ≠ 0) (heven : Even b)
    (C : ℝ) (hC : (Pb b : ℝ) < C) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → ∀ r : ℕ,
      ((Pb b : ℝ) + ε) * Real.log (Real.log (x:ℝ)) ≤ (r:ℝ) →
      (r:ℝ) ≤ C * Real.log (Real.log (x:ℝ)) →
      (∑' i, |countAt b r x i / (pib b (r+1) x : ℝ) -
        PoissonClt.poissonProb ((Pb b : ℝ) * Real.log (Real.log (x:ℝ))) i|) ≤ δ := by
  classical
  let P := Pb b
  have hP : 2 < P := Pb_gt_two hb heven
  have hPR : (2:ℝ) < P := by exact_mod_cast hP
  have hC1 : 1 ≤ C := by change (P:ℝ) < C at hC; linarith
  let a := mainCoeff b
  have ha : 0 < a := mainCoeff_pos hb heven
  let t := min (δ / 20) (1 / 16)
  have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
  have htδ : t ≤ δ / 20 := min_le_left _ _
  have ht1 : t ≤ 1 / 16 := min_le_right _ _
  obtain ⟨K,hK,xT,hxT⟩ := KcSliceTvTail.tail_estimate b hb heven C hC1
  let M := max 1 (max (K / (t*a)) (1/t))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hs : M ≤ M^2 := by nlinarith only [hM1, mul_nonneg hM.le (sub_nonneg.mpr hM1)]
  have hK' : K / M^2 ≤ t*a := by
    rw [div_le_iff₀ (sq_pos_of_pos hM)]
    exact (div_le_iff₀ (mul_pos ht0 ha)).mp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) |> fun h => by linarith only [h]
  have htailG : 1 / M^2 ≤ t := by
    rw [div_le_iff₀ (sq_pos_of_pos hM)]
    have hu : 1 / t ≤ M^2 := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
    linarith only [(div_le_iff₀ ht0).mp hu]
  obtain ⟨xP, hxP16, hxP⟩ := KcWide.wide_peak b hb heven C (by linarith) M hM t ht0
  obtain ⟨xE,hxE⟩ := KcWide.ev_two_le P (by omega) C (t*a) (mul_pos ht0 ha)
  have hLtop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨xL,hxL⟩ := eventually_atTop.mp (hLtop.eventually_gt_atTop
    (max 1 (M^2 * (P:ℝ) / ε^2)))
  refine ⟨max (max xT xP) (max xE xL), fun x hx r hrlo hrhi => ?_⟩
  have hX1 : xT ≤ x := by omega
  have hX2 : xP ≤ x := by omega
  have hX3 : xE ≤ x := by omega
  have hX4 : xL ≤ x := by omega
  have hx16 : 16 ≤ x := by omega
  let L2 := Real.log (Real.log (x:ℝ))
  let μ := (P:ℝ)*L2
  have hLL : max 1 (M^2 * (P:ℝ) / ε^2) < L2 := hxL x hX4
  have hLpos : 0 < L2 := zero_lt_one.trans ((le_max_left _ _).trans_lt hLL)
  have hμ : 0 < μ := mul_pos (by linarith) hLpos
  have hgap : M * Real.sqrt μ < ε * L2 := by
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right _ _).trans_lt hLL)
    have h2 := mul_lt_mul_of_pos_right h1 hLpos
    have h3 : (M * Real.sqrt μ)^2 < (ε * L2)^2 := by
      rw [mul_pow, Real.sq_sqrt hμ.le]
      dsimp only [μ]
      linarith only [h2]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
  let W := {i : ℕ | |(i:ℝ)-μ| ≤ M * Real.sqrt μ}
  let s := (x:ℝ) * Real.log (x:ℝ) ^ (P-2) / (P:ℝ)^r
  have hspos : 0 < s := by
    have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hxpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    dsimp only [s]
    positivity
  let A := a*s
  have hA : 0 < A := mul_pos ha hspos
  have hq := PoissonClt.hasSum_poissonProb μ
  have hf := countAt_summable b r x
  have hf0 (i : ℕ) : 0 ≤ countAt b r x i := by unfold countAt; split_ifs <;> positivity
  have hcentral (i : ℕ) (hi : i ∈ W) :
      |countAt b r x i - A * PoissonClt.poissonProb μ i| ≤ t * A * PoissonClt.poissonProb μ i := by
    change |(i:ℝ)-μ| ≤ M * Real.sqrt μ at hi
    change ((P:ℝ)+ε)*L2 ≤ (r:ℝ) at hrlo
    have hirR : (i:ℝ) < r := by dsimp only [μ] at hi; linarith only [(abs_le.mp hi).2, hrlo, hgap]
    have hir : i < r := by exact_mod_cast hirR
    have hh : ((r-i:ℕ):ℝ) ≤ C * L2 :=
      (by exact_mod_cast (Nat.sub_le r i) : ((r-i:ℕ):ℝ) ≤ r).trans hrhi
    have hh' := hxP x hX2 (r-i) i (by omega) hh hi
    have hm : sliceMain b (r-i) i x = A * PoissonClt.poissonProb μ i :=
      KcWide.model_eq P (by omega) x (r-i) i r (by omega) (by omega) a
    rw [hm] at hh'
    simpa only [countAt, ite_eq_left hir.le, mul_assoc] using hh'
  have htail : (∑' i, Wᶜ.indicator (countAt b r x) i) ≤ t * A := by
    rw [sum_tail_eq]
    let S := (Finset.range (r+1)).filter (fun i => i ∉ W)
    have hbound := hxT x hX1 r hrhi M hM S
      (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      (fun i hi => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))
    calc _ ≤ K / M^2 * s := hbound
      _ ≤ (t*a)*s := mul_le_mul_of_nonneg_right hK' hspos.le
      _ = _ := mul_assoc _ _ _
  have herr := peak_tail W hf hq hf0 (PoissonClt.poissonProb_nonneg hμ.le) hA.le ht0.le
    hcentral htail ((window_probability_tail hμ hM).trans htailG)
  obtain ⟨hlo, hhi⟩ := countAt_mass b hb r x
  have hex : (2:ℝ) ≤ t * A := by
    simpa only [A, mul_assoc] using hxE x hX3 r hrhi
  have h3t : t+t+t ≤ 1/4 := by linarith
  have ht3 : t*A ≤ (t+t+t)*A := mul_le_mul_of_nonneg_right (by linarith) hA.le
  exact (normalized hf hq (PoissonClt.poissonProb_nonneg hμ.le) hA (by positivity)
    h3t hlo (hhi.trans (hex.trans ht3)) herr).trans (by linarith)

end
end KcSliceTv

theorem Conjectures.Goldbach.KcOmegaSlicePoissonTv : (by
  classical
  exact
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let cnt : ℤ → ℕ → ℕ → ℕ → ℕ := fun b j x i => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j ∧ i ≤ j - 1 ∧ (Int.natAbs ((p:ℤ)-b)).factorization (P b) = j - 1 - i)).card
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, (P b : ℝ) < C → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      ((P b : ℝ) + ε) * L2 ≤ (r : ℝ) → (r : ℝ) ≤ C * L2 →
      let μ : ℝ := (P b : ℝ) * L2
      (∑' i : ℕ, |(cnt b j x i : ℝ) / (pib b j x : ℝ) - Real.exp (-μ) * μ^i / (Nat.factorial i : ℝ)| ≤ δ) ∧
      ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j ∧ (Int.natAbs ((p:ℤ)-b)).factorization (P b) = j)).card ≤ 2) := by
  classical
  dsimp only
  intro b hb heven C hC ε hε δ hδ
  obtain ⟨x0,hx0⟩ := KcSliceTv.assemble
    b hb heven C hC ε δ hε hδ
  refine ⟨x0, fun x hx j hj => ?_⟩
  intro hlo hhi
  let r := j - 1
  have hjr : j = r+1 := by dsimp only [r]; omega
  refine ⟨?_, KcSliceTv.exception_bound hb hj x⟩
  have hh := hx0 x hx r hlo hhi
  change (∑' i, |KcSliceTv.countAt b r x i / (KcSatheShift.pib b (r+1) x : ℝ) -
    KcBeyondPbClt.PoissonClt.poissonProb ((KcSatheShift.Pb b:ℝ)*Real.log (Real.log (x:ℝ))) i|) ≤ δ at hh
  refine le_trans (le_of_eq ?_) hh
  apply tsum_congr
  intro i
  rw [KcSliceTv.countAt_eq, ← hjr]
  rfl
