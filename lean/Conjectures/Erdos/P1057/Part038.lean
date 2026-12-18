import Conjectures.Erdos.P1057.Part037

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_slot_twisted_split_bivariate_test (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
      (∏ slot, twist slot (x slot).val) *
        F (candidateAllocatedFactor c L r jStar x take)
          (candidateRetainedFactor c L r jStar 1 x take)) /
        (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ) =
      ∑ e ∈ orderedSlotProductSupport
        (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
      ∑ h ∈ orderedSlotProductSupport
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
        candidateTakenComplexCoefficient c L r jStar take twist e *
          candidateRemainingComplexCoefficient c L r jStar take twist h * F e h := by
  simp only [candidate_allocated_factor_eq_taken_product,
    candidate_retained_factor_eq_remaining_product, one_mul]
  rw [ordered_slot_twisted_split_bivariate_test _
    (fun slot => take ((candidateAllocationOrder c L r).symm slot) = true)]
  simp only [sum_div, candidateTakenComplexCoefficient, candidateRemainingComplexCoefficient]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro h _
  ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_product_support_free {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (P : Finset ℕ)
    (hnonzero : ∀ i n, n ∈ choices i → n ≠ 0)
    (hfree : ∀ i n, n ∈ choices i → Disjoint n.primeFactors P)
    {n : ℕ} (hn : n ∈ orderedSlotProductSupport choices) :
    n ≠ 0 ∧ Disjoint n.primeFactors P := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
  constructor
  · exact prod_ne_zero_iff.mpr (fun i _ => hnonzero i (x i).val (x i).property)
  · apply disjoint_left.mpr
    intro p hp hP
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, hi, hpi⟩ :=
      ((Nat.prime_iff.mp hpp).dvd_finsetProd_iff (fun i => (x i).val)).mp hpdvd
    have hmem : p ∈ (x i).val.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpp, hpi, hnonzero i _ (x i).property⟩
    exact disjoint_left.mp (hfree i _ (x i).property) hmem hP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_remaining_support_free {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (r jStar : ℕ)
      (take : Fin ((candidateQIndices c L).card * r) → Bool) (n : ℕ),
      n ∈ orderedSlotProductSupport
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val) →
      n ≠ 0 ∧ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c * L))) := by
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ge_atTop (0 : ℝ)] with L hpool hL
  intro r jStar take n hn
  apply ordered_slot_product_support_free _ _ _ _ hn
  · intro slot m hm
    exact candidate_Q_slot_nonzero c L r jStar slot.val hm
  · intro slot m hm
    exact candidate_Q_slot_primeFactors_disjoint (mul_nonneg hc.le hL) hpool slot.val hm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Full
variable {G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*)
  (Δ Δ' D D' : ∀ c, A c → G → ℤ)
  (hΔ : Δ = Δ')
  (hD : ∀ c a g p, ((n g p : ℤ) ∣ D c a g ↔ (n g p : ℤ) ∣ D' c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveParameterEventEquiv
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullActiveEdgeEvent n S B A Δ D x ≃ FullActiveEdgeEvent n S B A Δ' D' x := by
  subst Δ'
  exact fullActiveDilationEventEquiv n S B A Δ D D' hD x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_parameter_auxiliary
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    (fullActiveParameterEventEquiv n S B A Δ Δ' D D' hΔ hD x e).1 = e.1 := by
  subst Δ'
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_parameter_target
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    fullActiveEdgeEventTarget n S B A Δ' D' x
        (fullActiveParameterEventEquiv n S B A Δ Δ' D D' hΔ hD x e) =
      fullActiveEdgeEventTarget n S B A Δ D x e := by
  subst Δ'
  exact full_active_dilation_target n S B A Δ D D' hD x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_parameter_weight [Fintype G]
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n S B A Δ D x) :
    fullActiveEdgeEventWeight n S B A Δ' D' ω μ ρ V x
        (fullActiveParameterEventEquiv n S B A Δ Δ' D D' hΔ hD x e) =
      fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e := by
  subst Δ'
  exact full_active_dilation_weight n S B A Δ D D' hD ω μ ρ V x e
end Full
end Bounty
end
section
open Set
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowSmooth (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - 1) / δ) * Real.smoothTransition ((16 - t) / δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISharpWindow (t : ℝ) : ℝ := if 1 < t ∧ t ≤ 16 then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def typeIIWindowCollar (δ : ℝ) : Set ℝ :=
  Icc (1 - δ) (1 + δ) ∪ Icc (16 - δ) (16 + δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_bounds (δ t : ℝ) :
    0 ≤ typeIIWindowSmooth δ t ∧ typeIIWindowSmooth δ t ≤ 1 :=
  typeII_transition_product_bounds _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 1 ∨ 16 ≤ t) :
    typeIIWindowSmooth δ t = 0 := by
  rcases ht with ht | ht
  · rw [typeIIWindowSmooth, Real.smoothTransition.zero_of_nonpos
      (show (t - 1) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]
  · rw [typeIIWindowSmooth, Real.smoothTransition.zero_of_nonpos
      (show (16 - t) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_eq_one {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc (1 + δ) (16 - δ)) : typeIIWindowSmooth δ t = 1 := by
  have h1 : 1 ≤ (t - 1) / δ := (le_div_iff₀ hδ).mpr (by linarith [ht.1])
  have h2 : 1 ≤ (16 - t) / δ := (le_div_iff₀ hδ).mpr (by linarith [ht.2])
  rw [typeIIWindowSmooth, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_support {δ t : ℝ} (hδ : 0 < δ)
    (ht : typeIIWindowSmooth δ t ≠ 0) : t ∈ Ioo 1 16 := by
  exact ⟨lt_of_not_ge (fun h => ht (typeII_window_smooth_eq_zero hδ (Or.inl h))),
    lt_of_not_ge (fun h => ht (typeII_window_smooth_eq_zero hδ (Or.inr h)))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_eq_sharp_off_collar {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∉ typeIIWindowCollar δ) : typeIIWindowSmooth δ t = typeIISharpWindow t := by
  by_cases hw : 1 < t ∧ t ≤ 16
  · have hlo : 1 + δ ≤ t := by
      by_contra h
      apply ht
      exact Or.inl ⟨by linarith [hw.1], by linarith⟩
    have hhi : t ≤ 16 - δ := by
      by_contra h
      apply ht
      exact Or.inr ⟨by linarith, by linarith [hw.2]⟩
    rw [typeII_window_smooth_eq_one hδ ⟨hlo, hhi⟩, typeIISharpWindow, if_pos hw]
  · have hout : t ≤ 1 ∨ 16 ≤ t := by
      by_cases h1 : t ≤ 1
      · exact Or.inl h1
      · exact Or.inr (le_of_lt (lt_of_not_ge (fun h => hw ⟨lt_of_not_ge h1, h⟩)))
    rw [typeII_window_smooth_eq_zero hδ hout, typeIISharpWindow, if_neg hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_ratio_sharp {x : ℝ} (hx : 0 < x) (u : ℕ) :
    typeIISharpWindow ((u : ℝ) / x) = if u ∈ arithmeticProductWindow 1 x then 1 else 0 := by
  have heq : (1 < (u : ℝ) / x ∧ (u : ℝ) / x ≤ 16) ↔ u ∈ arithmeticProductWindow 1 x := by
    rw [mem_arithmeticProductWindow_iff one_ne_zero]
    simp only [one_mul, lt_div_iff₀ hx, div_le_iff₀ hx]
  simp only [typeIISharpWindow, heq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_ratio_eq_off_boundary {x δ : ℝ} (hx : 0 < x)
    (hδ : 0 < δ) {u : ℕ} (hu : u ∉ typeIIBoundaryWindow x δ) :
    typeIIWindowSmooth δ ((u : ℝ) / x) = if u ∈ arithmeticProductWindow 1 x then 1 else 0 := by
  rw [← typeII_window_ratio_sharp hx u]
  apply typeII_window_smooth_eq_sharp_off_collar hδ
  intro ht
  apply hu
  apply (mem_typeII_boundary_window_iff hx.le hδ.le).mpr
  rcases ht with ht | ht
  · exact Or.inl ⟨(le_div_iff₀ hx).mp ht.1, (div_le_iff₀ hx).mp ht.2⟩
  · exact Or.inr ⟨(le_div_iff₀ hx).mp ht.1, (div_le_iff₀ hx).mp ht.2⟩
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_omega_le_two_log {G : Type*} (P : G → Finset ℕ) (g : G)
    (hP : ∀ p ∈ P g, p.Prime) {n : ℕ} (hn : 0 < n) :
    (physicalOmega P g (n : ℤ) : ℝ) ≤ 2 * Real.log n := by
  apply le_trans _ (primeFactors_card_le_two_log hn)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp, hpn⟩ := mem_filter.mp hp
  exact (hP p hp).mem_primeFactors (Int.natCast_dvd_natCast.mp hpn) hn.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def markedPrimePeel {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ)
    (t : G → ℕ) (g : G) (k : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (1 / (V g : ℂ)) * ∑ p ∈ P g, if p ∣ n then
    (markedDivisorWeight groups P q V (Function.update t g k) ((n / p : ℕ) : ℤ) : ℂ) *
      f (n / p) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_prime_peel_exact {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ)
    (hprime : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (hg : g ∈ groups) (k : ℕ) (ht : t g = k + 1) (n : ℕ)
    (hsq : ∀ p ∈ P g, ¬ p ^ 2 ∣ n) (f : ℕ → ℂ)
    (hf : ∀ p ∈ P g, p ∣ n → f (n / p) = f n) :
    (markedDivisorWeight groups P q V t (n : ℤ) : ℂ) * f n =
      markedPrimePeel groups P q V t g k f n := by
  rw [marked_divisor_weight_remove_prime groups P q V t hprime hdis g hg k ht n hsq]
  unfold markedPrimePeel
  push_cast
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · simp only [if_pos hpn, hf p hp hpn]
  · simp only [if_neg hpn, Complex.ofReal_zero, zero_mul]
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  (groups : Finset G)
  (P : G → Finset ℕ)
  {q v : ℝ}
  (hq0 : 0 ≤ q)
  (hq1 : q < 1)
  (hv : 0 < v)
  (V : G → ℝ)
  (t : G → ℕ)
  (T : ℕ)
  (hV : ∀ g ∈ groups, v ≤ V g)
  (ht : ∀ g ∈ groups, t g ≤ T)
  (g : G)
  (hg : g ∈ groups)
  (k : ℕ)
  (hk : k ≤ t g)
include G sharedInstance1 groups P q v hq0 hq1 hv V t T hV ht g hg k hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_prime_peel_norm_le
    (f : ℕ → ℂ) (n : ℕ) (hf : ∀ p ∈ P g, p ∣ n → f (n / p) = f n) :
    ‖markedPrimePeel groups P q V t g k f n‖ ≤
      ((physicalOmega P g (n : ℤ) : ℝ) / v) *
        (markedDivisorBound q v T) ^ groups.card * ‖f n‖ := by
  classical
  have ht' : ∀ h ∈ groups, Function.update t g k h ≤ T := by
    intro h hh
    by_cases he : h = g
    · subst h
      simpa only [Function.update_self] using hk.trans (ht g hg)
    · simpa only [Function.update_of_ne he] using ht h hh
  have hV0 : ∀ h ∈ groups, 0 ≤ V h := fun h hh => hv.le.trans (hV h hh)
  have hVg : 0 < V g := hv.trans_le (hV g hg)
  have hnorm (p : ℕ) :
      ‖(markedDivisorWeight groups P q V (Function.update t g k) ((n / p : ℕ) : ℤ) : ℂ)‖ ≤
        (markedDivisorBound q v T) ^ groups.card := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (marked_divisor_weight_nonneg groups P hq0 V _ hV0 _)]
    exact marked_divisor_weight_le_pow groups P hq0 hq1 hv V _ T hV ht' _
  have hc : (((P g).filter (fun p => p ∣ n)).card : ℝ) =
      (physicalOmega P g (n : ℤ) : ℝ) := by
    simp only [physicalOmega, physicalDivisorPool, Int.natCast_dvd_natCast]
  unfold markedPrimePeel
  rw [← sum_filter, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hVg]
  calc
    _ ≤ (1 / V g) * ∑ p ∈ (P g).filter (fun p => p ∣ n),
        ‖(markedDivisorWeight groups P q V (Function.update t g k) ((n / p : ℕ) : ℤ) : ℂ) *
          f (n / p)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / V g) * ∑ _p ∈ (P g).filter (fun p => p ∣ n),
        (markedDivisorBound q v T) ^ groups.card * ‖f n‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro p hp
      rw [norm_mul, hf p (mem_filter.mp hp).1 (mem_filter.mp hp).2]
      exact mul_le_mul_of_nonneg_right (hnorm p) (norm_nonneg _)
    _ = (1 / V g) * ((physicalOmega P g (n : ℤ) : ℝ) *
        ((markedDivisorBound q v T) ^ groups.card * ‖f n‖)) := by
      rw [sum_const, nsmul_eq_mul, hc]
    _ ≤ (1 / v) * ((physicalOmega P g (n : ℤ) : ℝ) *
        ((markedDivisorBound q v T) ^ groups.card * ‖f n‖)) := by
      apply mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hv (hV g hg))
      exact mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound q v T)) _) (norm_nonneg _))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_prime_peel_error_norm_le
    (hP : ∀ p ∈ P g, p.Prime) (f : ℕ → ℂ) (n N : ℕ)
    (hn : 0 < n) (hN : n ≤ N) (hf : ∀ p ∈ P g, p ∣ n → f (n / p) = f n) :
    ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ) * f n -
      markedPrimePeel groups P q V t g k f n‖ ≤
      ((markedDivisorBound q v T) ^ groups.card * (1 + 2 * Real.log N / v)) * ‖f n‖ := by
  have hV0 : ∀ h ∈ groups, 0 ≤ V h := fun h hh => hv.le.trans (hV h hh)
  have hw : ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ)‖ ≤
      (markedDivisorBound q v T) ^ groups.card := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (marked_divisor_weight_nonneg groups P hq0 V t hV0 _)]
    exact marked_divisor_weight_le_pow groups P hq0 hq1 hv V t T hV ht _
  have homega := physical_omega_le_two_log P g hP hn
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hN)
  have hsize : (physicalOmega P g (n : ℤ) : ℝ) / v ≤ 2 * Real.log N / v :=
    div_le_div_of_nonneg_right (homega.trans (by linarith)) hv.le
  calc
    _ ≤ ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ) * f n‖ +
        ‖markedPrimePeel groups P q V t g k f n‖ := norm_sub_le _ _
    _ ≤ (markedDivisorBound q v T) ^ groups.card * ‖f n‖ +
        (((physicalOmega P g (n : ℤ) : ℝ) / v) *
          (markedDivisorBound q v T) ^ groups.card * ‖f n‖) := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      · exact marked_prime_peel_norm_le groups P hq0 hq1 hv V t T hV ht g hg k hk f n hf
    _ ≤ (markedDivisorBound q v T) ^ groups.card * ‖f n‖ +
        ((2 * Real.log N / v) * (markedDivisorBound q v T) ^ groups.card * ‖f n‖) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hsize
        (pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound q v T)) _)
    _ = _ := by ring
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Factor
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Finset ℕ} [∀ a : PhysicalPrime P, NeZero a.2.val] {J ell : ℕ}
  (groups : Finset G) (V : G → ℝ) (L : ℕ → PhysicalMarkLists P J ell) (n : ℕ)
  (h : (a : PhysicalPrime P) → ℕ → ZMod a.2.val) (η : ℕ → ℝ) (b : PhysicalPrime P → ℝ)
  (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a = 1 - (∑ j ∈ range (n + 1), η j) / a.2.val)
  (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hb hb0 in
theorem physical_group_run_residue_factor :
    (∏ a ∈ physicalPrimeGroups P groups, b a) *
      (∏ a ∈ physicalPrimeGroups P groups,
        ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (L j)))
          (h a) η ((a.2.val : ℝ) * b a)⁻¹ (V a.1) n) =
    (∏ a ∈ physicalPrimeGroups P groups,
      (V a.1)⁻¹ ^ ghostPhaseRunCount (fun j => decide (a ∈ physicalMarkedPrimes (L j))) n) *
    poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
      (physicalPrimeGroups P groups) (range (n + 1))
      (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η := by
  unfold poolPathResidueExpectation
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a ha
  have hag : a.1 ∈ groups := by simpa [physicalPrimeGroups] using ha
  simpa only [ZMod.card, decide_eq_true_eq] using
    ghost_phase_run_history_residue_identity
      (fun j => decide (a ∈ physicalMarkedPrimes (L j))) (h a) η (V a.1) n (b a)
      (by simpa only [ZMod.card] using hb a hag) (hb0 a hag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hb hb0 in
theorem physical_partial_run_residue_factor :
    (∏ a ∈ physicalPrimeGroups P groups, b a) *
      (poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
        (physicalPrimeGroups P groupsᶜ) (range (n + 1))
        (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η *
        ∏ a ∈ physicalPrimeGroups P groups,
          ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (L j)))
            (h a) η ((a.2.val : ℝ) * b a)⁻¹ (V a.1) n) =
    (∏ a ∈ physicalPrimeGroups P groups,
      (V a.1)⁻¹ ^ ghostPhaseRunCount (fun j => decide (a ∈ physicalMarkedPrimes (L j))) n) *
    poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val) univ (range (n + 1))
      (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η := by
  have hs := physical_prime_groups_split groups (fun a : PhysicalPrime P =>
    (∑ r, activeResidueWeight (range (n + 1))
      ((range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) (h a) η r) / (a.2.val : ℝ))
  change poolPathResidueExpectation _ univ _ _ _ _ =
    poolPathResidueExpectation _ (physicalPrimeGroups P groups) _ _ _ _ *
      poolPathResidueExpectation _ (physicalPrimeGroups P groupsᶜ) _ _ _ _ at hs
  rw [hs]
  have hr := physical_group_run_residue_factor groups V L n h η b hb hb0
  linear_combination
    poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
      (physicalPrimeGroups P groupsᶜ) (range (n + 1))
      (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η * hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hb hb0 in
theorem physical_partial_run_residue_zero
    (hz : poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val) univ (range (n + 1))
      (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η = 0) :
    poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
      (physicalPrimeGroups P groupsᶜ) (range (n + 1))
      (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η *
      (∏ a ∈ physicalPrimeGroups P groups,
        ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (L j)))
          (h a) η ((a.2.val : ℝ) * b a)⁻¹ (V a.1) n) = 0 := by
  have he := physical_partial_run_residue_factor groups V L n h η b hb hb0
  rw [hz, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (prod_ne_zero_iff.mpr (fun a ha =>
    hb0 a (by simpa [physicalPrimeGroups] using ha)))
end Factor
end Bounty
end
section
open Classical
namespace Bounty
section Event
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (tag : Option (J ⊕ K))
  (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullPermutationMixedEvent n S B A Δ D tag s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonEventBornData : FullMixedCommonLocalAddress M B tag → Option (FullMixedBornData n) :=
  optionalBirthExtension (fullMixedCommonLocalEmbedding S B tag) (fullMixedEventBornData n S B A Δ D tag s e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonEventBirthLabel (a : FullMixedCommonLocalAddress M B tag) :
    Option ((g : Fin N) × P g) :=
  (fullMixedCommonEventBornData n S B A Δ D tag s e a).map (fullMixedBornPrime n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonEventBirthPerformed (a : FullMixedCommonLocalAddress M B tag) : Prop :=
  (fullMixedCommonEventBornData n S B A Δ D tag s e a).isSome = true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_event_data_embed (a : FullMixedLocalBirthAddress S B tag) :
    fullMixedCommonEventBornData n S B A Δ D tag s e (fullMixedCommonLocalEmbedding S B tag a) =
      fullMixedEventBornData n S B A Δ D tag s e a :=
  optional_birth_extension_apply _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_event_label_embed (a : FullMixedLocalBirthAddress S B tag) :
    fullMixedCommonEventBirthLabel n S B A Δ D tag s e (fullMixedCommonLocalEmbedding S B tag a) =
      fullMixedEventBirthLabel n S B A Δ D tag s e a := by
  unfold fullMixedCommonEventBirthLabel fullMixedEventBirthLabel
  rw [full_mixed_common_event_data_embed]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_event_performed_iff (a : FullMixedCommonLocalAddress M B tag) :
    fullMixedCommonEventBirthPerformed n S B A Δ D tag s e a ↔
      ∃ b, fullMixedCommonLocalEmbedding S B tag b = a ∧ fullMixedEventBirthPerformed n S B A Δ D tag s e b :=
  optional_birth_extension_performed_iff _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_event_label_extension (a : FullMixedCommonLocalAddress M B tag) :
    fullMixedCommonEventBirthLabel n S B A Δ D tag s e a =
      optionalBirthExtension (fullMixedCommonLocalEmbedding S B tag)
        (fullMixedEventBirthLabel n S B A Δ D tag s e) a :=
  optional_birth_extension_map _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_event_label_present (a : FullMixedCommonLocalAddress M B tag) :
    fullMixedCommonEventBirthPerformed n S B A Δ D tag s e a ↔
      (fullMixedCommonEventBirthLabel n S B A Δ D tag s e a).isSome = true := by
  simp only [fullMixedCommonEventBirthPerformed, fullMixedCommonEventBirthLabel, Option.isSome_map]
end Event
end Bounty
end
section
open Finset MeasureTheory
open scoped NNReal
namespace Bounty
section
variable
  (S : Finset ℕ)
  (a : ℕ → ℂ)
  {K : ℝ → ℂ}
  {C : ℝ≥0}
  (hK : LipschitzWith C K)
  (hsupp : ∀ t, 1 < |t| → K t = 0)
  (hS : ∀ n ∈ S, 0 < n)
include S a K C hK hsupp hS
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_local_kernel_error_pointwise
    {Y H v : ℝ} (hY : 0 < Y) (hH : 0 < H) (hsmall : H ≤ Y/8) (hv : Y/2 ≤ v) :
    ‖∑ n ∈ S, a n * (K (((n:ℝ)-v)/H) - K (v*Real.log ((n:ℝ)/v)/H))‖^2 ≤
      (4*H+1) * ((C:ℝ)* (16*H/Y))^2 *
        ∑ n ∈ S.filter (fun (n : ℕ) => |(n:ℝ)-v| ≤ 2*H), ‖a n‖^2 := by
  classical
  let T := S.filter (fun (n : ℕ) => |(n:ℝ)-v| ≤ 2*H)
  let b : ℕ → ℂ := fun n => K (((n:ℝ)-v)/H) - K (v*Real.log ((n:ℝ)/v)/H)
  have hv0 : 0 < v := by linarith
  have hHv : H ≤ v := by linarith
  have heq : (∑ n ∈ S, a n*b n) = ∑ n ∈ T, a n*b n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnt
    have hz : b n = 0 := by
      by_contra hne
      apply hnt
      exact mem_filter.mpr ⟨hn, additive_log_kernel_difference_support hsupp
        (by exact_mod_cast hS n hn) hv0 hH hHv hne⟩
    rw [hz, mul_zero]
  change ‖∑ n ∈ S, a n*b n‖^2 ≤ _
  rw [heq]
  have hb : ∀ n ∈ T, ‖b n‖ ≤ (C:ℝ)*(16*H/Y) := by
    intro n hn
    have hp := lipschitz_log_kernel_comparison hK hY hH (by norm_num : 0 ≤ (2:ℝ))
      hv (by linarith : 2*H≤Y/4) (mem_filter.mp hn).2
    convert hp using 1; ring
  have hcf : 0 ≤ (C:ℝ)*(16*H/Y) := by positivity
  have he := finite_complex_kernel_error_bound T a b hcf hb
  apply he.trans
  have hc := short_nat_interval_card S hH.le (v := v)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    (sum_nonneg (fun n _ => sq_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_local_kernel_error_integral
    {Y H : ℝ} (hY : 0 < Y) (hH : 0 < H) (hsmall : H ≤ Y/8) :
    (∫ v in Set.Icc (Y/2) (3*Y),
      ‖∑ n ∈ S, a n * (K (((n:ℝ)-v)/H) - K (v*Real.log ((n:ℝ)/v)/H))‖^2) ≤
      (4*H+1) * ((C:ℝ)*(16*H/Y))^2 * (4*H) * (∑ n ∈ S, ‖a n‖^2) := by
  classical
  let b : ℕ → ℝ → ℝ := fun n =>
    (Set.Icc ((n:ℝ)-2*H) ((n:ℝ)+2*H)).indicator (fun _ => ‖a n‖^2)
  have hi (n : ℕ) : Integrable (b n) := by
    exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hn (n : ℕ) (v : ℝ) : 0 ≤ b n v := by
    dsimp only [b]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hb (v : ℝ) :
      (∑ n ∈ S.filter (fun (n : ℕ) => |(n:ℝ)-v| ≤ 2*H), ‖a n‖^2) =
        ∑ n ∈ S, b n v := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    have he : |(n:ℝ)-v| ≤ 2*H ↔ v ∈ Set.Icc ((n:ℝ)-2*H) ((n:ℝ)+2*H) := by
      rw [abs_le, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [b, Set.indicator_apply, he]
  have hsum : Integrable (fun v => ∑ n ∈ S, b n v) := integrable_finsetSum S (fun n _ => hi n)
  have hint : (∫ v : ℝ, ∑ n ∈ S, b n v) = 4*H*(∑ n ∈ S, ‖a n‖^2) := by
    rw [integral_finsetSum S (fun n _ => hi n), mul_sum]
    apply sum_congr rfl
    intro n hn
    dsimp only [b]
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith : (n:ℝ)-2*H≤(n:ℝ)+2*H), smul_eq_mul]
    ring
  have hcoef : 0 ≤ (4*H+1)*((C:ℝ)*(16*H/Y))^2 := by positivity
  calc
    _ ≤ ∫ v in Set.Icc (Y/2) (3*Y),
        (4*H+1)*((C:ℝ)*(16*H/Y))^2*(∑ n ∈ S, b n v) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => sq_nonneg _))
        ((hsum.const_mul _).integrableOn)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      rw [← hb]
      exact finite_local_kernel_error_pointwise S a hK hsupp hS hY hH hsmall hv.1
    _ = (4*H+1)*((C:ℝ)*(16*H/Y))^2 *
        (∫ v in Set.Icc (Y/2) (3*Y), ∑ n ∈ S, b n v) := integral_const_mul _ _
    _ ≤ (4*H+1)*((C:ℝ)*(16*H/Y))^2 * (∫ v : ℝ, ∑ n ∈ S, b n v) := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      exact setIntegral_le_integral hsum (Filter.Eventually.of_forall (fun v =>
        sum_nonneg (fun n _ => hn n v)))
    _ = _ := by rw [hint]; ring
end
end Bounty
end
section
open Finset MeasureTheory
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localMellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localLogConvolution (S : Finset ℕ) (a : ℕ → ℂ) (H v : ℝ) : ℂ :=
  ∑ n ∈ S, a n * localMellinKernelSchwartz (v * Real.log ((n:ℝ)/v) / H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_kernel_fourier_inversion (x : ℝ) :
    localMellinKernelSchwartz x =
      ∫ ξ : ℝ, Complex.exp (((2*Real.pi*ξ*x:ℝ):ℂ)*Complex.I) *
        𝓕 localMellinKernelSchwartz ξ := by
  have hi := congrArg (fun f : SchwartzMap ℝ ℂ => f x)
    (FourierPair.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ) (F := SchwartzMap ℝ ℂ)
      localMellinKernelSchwartz)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  change (∫ ξ : ℝ, Complex.exp (((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*Complex.I) •
    𝓕 localMellinKernelSchwartz ξ) = localMellinKernelSchwartz x at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_kernel_scaled_fourier_inversion (x : ℝ) {c : ℝ} (hc : 0 < c) :
    localMellinKernelSchwartz x = (c:ℂ) *
      ∫ t : ℝ, Complex.exp (((2*Real.pi*(c*t)*x:ℝ):ℂ)*Complex.I) *
        𝓕 localMellinKernelSchwartz (c*t) := by
  have hs := Measure.integral_comp_mul_left
    (fun ξ : ℝ => Complex.exp (((2*Real.pi*ξ*x:ℝ):ℂ)*Complex.I) *
      𝓕 localMellinKernelSchwartz ξ) c
  rw [abs_of_pos (inv_pos.mpr hc), ← local_kernel_fourier_inversion, Complex.real_smul] at hs
  rw [hs]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_kernel_logarithmic_inversion {w v H : ℝ}
    (hw : 0 < w) (hv : 0 < v) (hH : 0 < H) :
    localMellinKernelSchwartz (v*Real.log (w/v)/H) =
      ((H/(2*Real.pi*v):ℝ):ℂ) * ∫ t : ℝ,
        Complex.exp (((-t*Real.log v:ℝ):ℂ)*Complex.I) *
          Complex.exp (((t*Real.log w:ℝ):ℂ)*Complex.I) *
            𝓕 localMellinKernelSchwartz ((H/(2*Real.pi*v))*t) := by
  rw [local_kernel_scaled_fourier_inversion _ (show 0 < H/(2*Real.pi*v) by positivity)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← Complex.exp_add, Real.log_div hw.ne' hv.ne']
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hH.ne', Complex.ofReal_ne_zero.mpr hv.ne']
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_representation (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) {v H : ℝ} (hv : 0 < v) (hH : 0 < H) :
    localLogConvolution S a H v = ((H/(2*Real.pi*v):ℝ):ℂ) *
      ∫ t : ℝ, Complex.exp (((-t*Real.log v:ℝ):ℂ)*Complex.I) *
        localMellinPolynomial S a t * 𝓕 localMellinKernelSchwartz ((H/(2*Real.pi*v))*t) := by
  let c : ℝ := H/(2*Real.pi*v)
  have hc : 0 < c := by dsimp [c]; positivity
  have hint := (𝓕 localMellinKernelSchwartz).integrable.comp_mul_left' hc.ne'
  have hi (n : ℕ) : Integrable (fun t : ℝ => a n *
      (Complex.exp (((-t*Real.log v:ℝ):ℂ)*Complex.I) *
        Complex.exp (((t*Real.log n:ℝ):ℂ)*Complex.I) * 𝓕 localMellinKernelSchwartz (c*t))) := by
    apply (hint.norm.const_mul ‖a n‖).mono'
    · have hh : Continuous (fun t : ℝ => a n *
        (Complex.exp (((-t*Real.log v:ℝ):ℂ)*Complex.I) *
          Complex.exp (((t*Real.log n:ℝ):ℂ)*Complex.I) * 𝓕 localMellinKernelSchwartz (c*t))) := by
        fun_prop
      exact hh.aestronglyMeasurable
    · filter_upwards [] with t
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_rfl
  unfold localLogConvolution
  calc
    _ = (c:ℂ) * ∑ n ∈ S, a n * ∫ t : ℝ,
        Complex.exp (((-t*Real.log v:ℝ):ℂ)*Complex.I) *
          Complex.exp (((t*Real.log n:ℝ):ℂ)*Complex.I) * 𝓕 localMellinKernelSchwartz (c*t) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      rw [local_kernel_logarithmic_inversion (by exact_mod_cast hS n hn) hv hH]
      dsimp [c]
      ring
    _ = (c:ℂ) * ∫ t : ℝ, ∑ n ∈ S, a n *
        (Complex.exp (((-t*Real.log v:ℝ):ℂ)*Complex.I) *
          Complex.exp (((t*Real.log n:ℝ):ℂ)*Complex.I) * 𝓕 localMellinKernelSchwartz (c*t)) := by
      rw [integral_finsetSum S (fun n _ => hi n)]
      simp only [integral_const_mul]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [localMellinPolynomial, mul_sum, sum_mul]
      apply sum_congr rfl
      intro n hn
      ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def groupMarkedListsAtSplit {G : Type*}
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) (S : Finset G) :
    GroupMarkedListsAt P t n ≃
      GroupMarkedListsAt (fun g : S => P g.val) (fun g : S => t g.val) n ×
      GroupMarkedListsAt (fun g : {g // g ∉ S} => P g.val) (fun g : {g // g ∉ S} => t g.val) n := by
  classical
  exact (groupMarkedListsAtEquiv P t n).trans
    ((Equiv.piEquivPiSubtypeProd (fun g => g ∈ S)
      (fun g => Fin (t g) ↪ ↥(physicalDivisorPool P g n))).trans
      (Equiv.prodCongr
        (groupMarkedListsAtEquiv (fun g : S => P g.val) (fun g : S => t g.val) n).symm
        (groupMarkedListsAtEquiv (fun g : {g // g ∉ S} => P g.val)
          (fun g : {g // g ∉ S} => t g.val) n).symm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_selected_sum {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) (S : Finset G)
    (b : GroupMarkedLists (fun g : S => P g.val) (fun g : S => t g.val) → ℂ) :
    (∑ L : GroupMarkedListsAt P t n, b (fun g : S => L.val g.val)) =
      ∑ x : GroupMarkedListsAt (fun g : S => P g.val) (fun g : S => t g.val) n ×
        GroupMarkedListsAt (fun g : {g // g ∉ S} => P g.val) (fun g : {g // g ∉ S} => t g.val) n,
        b x.1.val := by
  classical
  exact Fintype.sum_equiv (groupMarkedListsAtSplit P t n S) _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_selected_card {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) (S : Finset G) :
    Nat.card (GroupMarkedListsAt P t n) =
      Nat.card (GroupMarkedListsAt (fun g : S => P g.val) (fun g : S => t g.val) n) *
      Nat.card (GroupMarkedListsAt (fun g : {g // g ∉ S} => P g.val)
        (fun g : {g // g ∉ S} => t g.val) n) := by
  classical
  rw [Nat.card_congr (groupMarkedListsAtSplit P t n S), Nat.card_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_group_marked_sum_selected_average
    {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ)
    (S : Finset G)
    (b : GroupMarkedLists (fun g : S => P g.val) (fun g : S => t g.val) → ℂ) :
    weightedGroupMarkedSum P q V t n (fun L => b (fun g : S => L g.val)) =
      (markedDivisorWeight univ P q V t n : ℂ) *
        groupMarkedAverage (fun g : S => P g.val) (fun g : S => t g.val) n b := by
  classical
  rw [weightedGroupMarkedSum, group_marked_selected_sum,
    marked_divisor_weight_eq_fiber_mass, group_marked_selected_card P t n S]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul,
    Nat.card_eq_fintype_card, groupMarkedAverage]
  by_cases hz : Fintype.card (GroupMarkedListsAt (fun g : S => P g.val) (fun g : S => t g.val) n) = 0
  · let : IsEmpty (GroupMarkedListsAt (fun g : S => P g.val) (fun g : S => t g.val) n) :=
      Fintype.card_eq_zero_iff.mp hz
    simp only [Fintype.sum_empty, mul_zero]
  · have hne : (Fintype.card (GroupMarkedListsAt (fun g : S => P g.val) (fun g : S => t g.val) n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hz
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    simp only [← Nat.card_eq_fintype_card] at hne ⊢
    field_simp [hne]
    congr 2
    ext L
    simp only [mem_univ]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_congr_divisor_pools {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n m : ℤ) (b : GroupMarkedLists P t → ℂ)
    (hpool : ∀ g, physicalDivisorPool P g n = physicalDivisorPool P g m) :
    groupMarkedAverage P t n b = groupMarkedAverage P t m b := by
  classical
  have hc : Nat.card (GroupMarkedListsAt P t n) = Nat.card (GroupMarkedListsAt P t m) := by
    rw [group_marked_lists_at_card, group_marked_lists_at_card]
    apply prod_congr rfl
    intro g _
    simp only [physicalOmega, hpool g]
  have hp (L : GroupMarkedLists P t) :
      (∀ g s, ((L g s).val : ℤ) ∣ n) ↔ (∀ g s, ((L g s).val : ℤ) ∣ m) := by
    constructor
    · intro h g s
      have hm : (L g s).val ∈ physicalDivisorPool P g n :=
        mem_filter.mpr ⟨(L g s).property, h g s⟩
      rw [hpool g] at hm
      exact (mem_filter.mp hm).2
    · intro h g s
      have hm : (L g s).val ∈ physicalDivisorPool P g m :=
        mem_filter.mpr ⟨(L g s).property, h g s⟩
      rw [← hpool g] at hm
      exact (mem_filter.mp hm).2
  unfold groupMarkedAverage
  simp only [← Nat.card_eq_fintype_card, hc]
  congr 1
  rw [group_marked_sum_eq_indicator, group_marked_sum_eq_indicator]
  apply sum_congr rfl
  intro L _
  simp only [hp L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_selected_average_div_prime
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (t : G → ℕ) (S : Finset G)
    (hprime : ∀ g ∈ S, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (hg : g ∉ S) {p n : ℕ} (hp : p ∈ P g) (hpr : p.Prime) (hpn : p ∣ n)
    (b : GroupMarkedLists (fun h : S => P h.val) (fun h : S => t h.val) → ℂ) :
    groupMarkedAverage (fun h : S => P h.val) (fun h : S => t h.val) ((n / p : ℕ) : ℤ) b =
      groupMarkedAverage (fun h : S => P h.val) (fun h : S => t h.val) (n : ℤ) b := by
  apply group_marked_average_congr_divisor_pools
  intro h
  have hne : g ≠ h.val := by intro he; exact hg (he.symm ▸ h.property)
  exact physical_divisor_pool_div_other_prime P h.val (hprime h.val h.property)
    hpr (fun hph => disjoint_left.mp (hdis hne) hp hph) hpn
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localMellinAmplitude (j : ℕ) (v u : ℝ) : ℂ :=
  ((typeIISmoothRho 2 u * Real.exp (-u) : ℝ) : ℂ) *
    𝓕 localMellinKernelSchwartz (Real.exp (-u)*v/(2*Real.pi)) *
      (((1+v^2)^((j : ℝ)/4) : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_contDiff (j : ℕ) (v : ℝ) :
    ContDiff ℝ ∞ (localMellinAmplitude j v) := by
  have hρ := typeII_smooth_rho_contDiff 2
  have hf := (𝓕 localMellinKernelSchwartz).smooth ⊤
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold localMellinAmplitude
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_zero (j : ℕ) (v u : ℝ)
    (hu : u ∉ Set.Icc (-3) 3) : localMellinAmplitude j v u = 0 := by
  have hρ : typeIISmoothRho 2 u = 0 := by
    apply typeII_smooth_rho_eq_zero
    intro h
    apply hu
    constructor <;> linarith [h.1,h.2]
  simp only [localMellinAmplitude, hρ, zero_mul, Complex.ofReal_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_compact (j : ℕ) (v : ℝ) :
    HasCompactSupport (localMellinAmplitude j v) :=
  HasCompactSupport.intro isCompact_Icc (fun u hu => local_mellin_amplitude_zero j v u hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localMellinAmplitudeSchwartz (j : ℕ) (v : ℝ) : SchwartzMap ℝ ℂ :=
  (local_mellin_amplitude_compact j v).toSchwartzMap (local_mellin_amplitude_contDiff j v)
end Bounty
end
section
namespace Bounty
variable {J K : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonIndexStage
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : Fin (steps.length + 1) :=
  match fullMixedCommonBirthOrder M B steps i with
  | .inl _ => 0
  | .inr a => a.1.succ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_index_stage_val
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    (fullMixedCommonIndexStage M B steps i).val =
      fullMixedCommonBirthStage M B steps (fullMixedCommonBirthOrder M B steps i) := by
  unfold fullMixedCommonIndexStage
  cases fullMixedCommonBirthOrder M B steps i <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_index_stage_monotone : Monotone (fullMixedCommonIndexStage M B steps) := by
  intro i j hij
  apply Fin.le_iff_val_le_val.mpr
  simp only [full_mixed_common_index_stage_val]
  exact full_mixed_common_order_stage_monotone M B steps hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_index_stage_zero_iff
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) :
    fullMixedCommonIndexStage M B steps i = 0 ↔
      ∃ a, fullMixedCommonBirthOrder M B steps i = Sum.inl a := by
  unfold fullMixedCommonIndexStage
  cases h : fullMixedCommonBirthOrder M B steps i with
  | inl a => simp
  | inr a => simp
end Bounty
end
section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichlet_polynomial_hasDerivAt (s : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt
      (fun t => ∑ n ∈ s, c n * Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I))
      (∑ n ∈ s, (c n * ((Real.log (n : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)) t := by
  apply HasDerivAt.fun_sum
  intro n _
  have hd : HasDerivAt
      (fun y : ℝ => ((Real.log (n : ℝ) : ℂ) * Complex.I) * y)
      ((Real.log (n : ℝ) : ℂ) * Complex.I) t := by
    simpa only [mul_one, id_eq] using!
      ((hasDerivAt_id (t : ℂ)).const_mul ((Real.log (n : ℝ) : ℂ) * Complex.I)).comp_ofReal
  have he := ((Complex.hasDerivAt_exp _).comp t hd).const_mul (c n)
  simpa only [Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc, Function.comp_apply] using! he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichlet_derivative_coefficient_energy (s : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) :
    (∑ n ∈ s, ‖c n * ((Real.log (n : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      (Real.log N) ^ 2 * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hs n hn).1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hlog0 := Real.log_nonneg hn1
  have hlog := Real.log_le_log hn0 (show (n : ℝ) ≤ N by exact_mod_cast (hs n hn).2)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0,
    Complex.norm_I, mul_one, mul_pow]
  have hsq := (sq_le_sq₀ hlog0 (hlog0.trans hlog)).mpr hlog
  nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖c n‖)]
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def integerIntervalPhase (a b : ℤ) (φ : ℝ → ℝ) (n : ℤ) : ℂ :=
  if n ∈ Icc a b then Complex.exp ((φ (n:ℝ):ℂ)*Complex.I) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_phase_support (a b : ℤ) (φ : ℝ → ℝ) (n : ℤ)
    (hn : n ∉ Icc a b) : integerIntervalPhase a b φ n = 0 := by
  simp only [integerIntervalPhase, if_neg hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_phase_norm (a b : ℤ) (φ : ℝ → ℝ) (n : ℤ) :
    ‖integerIntervalPhase a b φ n‖ ≤ 1 := by
  unfold integerIntervalPhase
  split_ifs
  · rw [Complex.norm_exp_ofReal_mul_I]
  · simp only [norm_zero, zero_le_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_phase_sum (a b : ℤ) (φ : ℝ → ℝ) :
    (∑ n ∈ Icc a b, integerIntervalPhase a b φ n) =
      ∑ n ∈ Icc a b, Complex.exp ((φ (n:ℝ):ℂ)*Complex.I) := by
  apply sum_congr rfl
  intro n hn
  simp only [integerIntervalPhase, if_pos hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_interval_phase_correlation (a b h : ℤ) (φ : ℝ → ℝ) (hh : 0 ≤ h) :
    finiteShiftCorrelation (Icc a b) (integerIntervalPhase a b φ) h =
      ∑ n ∈ Icc a (b-h), Complex.exp (((φ ((n:ℝ)+(h:ℝ))-φ (n:ℝ)):ℂ)*Complex.I) := by
  classical
  have hsub : Icc a (b-h) ⊆ Icc a b := by
    intro n hn
    have hn' := mem_Icc.mp hn
    apply mem_Icc.mpr
    omega
  unfold finiteShiftCorrelation
  rw [← sum_subset hsub (fun n hn hnnot => ?_)]
  · apply sum_congr rfl
    intro n hn
    have hn' := mem_Icc.mp hn
    have hns : n ∈ Icc a b := hsub hn
    have hnh : n+h ∈ Icc a b := by apply mem_Icc.mpr; omega
    simp only [integerIntervalPhase, if_pos hns, if_pos hnh,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have hnh : n+h ∉ Icc a b := by
      intro hnh
      apply hnnot
      have hn' := mem_Icc.mp hn
      have hnh' := mem_Icc.mp hnh
      apply mem_Icc.mpr
      omega
    rw [integer_interval_phase_support a b φ (n+h) hnh, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_phase_van_der_corput_subinterval (A B a b H : ℤ) (φ : ℝ → ℝ)
    (hAB : A ≤ B) (hAa : A ≤ a) (hbB : b ≤ B)
    (hH : 1 ≤ H) (hHN : H ≤ B-A+1) :
    ‖∑ n ∈ Icc a b, Complex.exp ((φ (n:ℝ):ℂ)*Complex.I)‖^2 ≤
      2*((B-A+1:ℤ):ℝ)^2/(H:ℝ) + (4*((B-A+1:ℤ):ℝ)/(H:ℝ)) *
        ∑ h ∈ Icc (1:ℤ) (H-1),
          ‖∑ n ∈ Icc a (b-h), Complex.exp (((φ ((n:ℝ)+(h:ℝ))-φ (n:ℝ)):ℂ)*Complex.I)‖ := by
  let f := integerIntervalPhase a b φ
  have hsub : Icc a b ⊆ Icc A B := by
    intro n hn
    have hn' := mem_Icc.mp hn
    apply mem_Icc.mpr
    omega
  have hsupp (n : ℤ) (hn : n ∉ Icc A B) : f n = 0 :=
    integer_interval_phase_support a b φ n (fun h => hn (hsub h))
  have hsum : (∑ n ∈ Icc A B, f n) =
      ∑ n ∈ Icc a b, Complex.exp ((φ (n:ℝ):ℂ)*Complex.I) := by
    rw [← sum_subset hsub (fun n hn hnnot => integer_interval_phase_support a b φ n hnnot)]
    exact integer_interval_phase_sum a b φ
  have hcorr (h : ℤ) : finiteShiftCorrelation (Icc A B) f h =
      finiteShiftCorrelation (Icc a b) f h := by
    unfold finiteShiftCorrelation
    symm
    apply sum_subset hsub
    intro n hn hnnot
    have hz : f n = 0 := integer_interval_phase_support a b φ n hnnot
    rw [hz, map_zero, mul_zero]
  have hv := integer_interval_van_der_corput_unit A B H f hAB hH hHN hsupp
    (fun n hn => integer_interval_phase_norm a b φ n)
  rw [hsum] at hv
  apply hv.trans_eq
  congr 2
  apply sum_congr rfl
  intro h hh
  rw [hcorr, integer_interval_phase_correlation a b h φ (by have := (mem_Icc.mp hh).1; omega)]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem first_derivative_range_sum_bound (f : ℕ → ℝ) (N : ℕ) (k : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hband : ∀ n < N, (k : ℝ)+δ ≤ f (n+1)-f n ∧
      f (n+1)-f n ≤ (k : ℝ)+1-δ)
    (hmono : MonotoneOn (fun n => f (n+1)-f n) (Set.Iio N) ∨
      AntitoneOn (fun n => f (n+1)-f n) (Set.Iio N)) :
    ‖∑ n ∈ range N, realUnitPhase (f n)‖ ≤ 2/δ := by
  apply discrete_unit_phase_sum_bound (fun n => realUnitPhase (f n))
    (fun n => f (n+1)-f n-k) N hδ hδhalf
  · intro n hn
    exact (real_unit_phase_norm _).le
  · intro n hn
    exact real_unit_phase_increment (f n) (f (n+1)) k
  · intro n hn
    have hb := hband n hn
    constructor <;> linarith
  · rcases hmono with hm | hm
    · left
      intro a ha b hb hab
      exact sub_le_sub_right (hm ha hb hab) _
    · right
      intro a ha b hb hab
      exact sub_le_sub_right (hm ha hb hab) _
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_first_derivative_sum_bound (f : ℕ → ℝ) (a b : ℕ) (k : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    (hband : ∀ n ∈ Icc a b, (k : ℝ)+δ ≤ f (n+1)-f n ∧ f (n+1)-f n ≤ k+1-δ)
    (hmono : MonotoneOn (fun n => f (n+1)-f n) (Set.Icc a b)) :
    ‖∑ n ∈ Icc a b, realUnitPhase (f n)‖ ≤ 2/δ := by
  have he := discrete_unit_phase_sum_bound
    (fun n => realUnitPhase (f (a+n)))
    (fun n => f (a+n+1)-f (a+n)-k) (b+1-a) hδ hδhalf
    (fun n _ => (real_unit_phase_norm _).le)
    (fun n _ => by
      simpa only [Nat.add_assoc,realUnitPhase] using
        real_unit_phase_increment (f (a+n)) (f (a+n+1)) k)
    (fun n hn => by
      have h := hband (a+n) (mem_Icc.mpr ⟨by omega,by omega⟩)
      constructor <;> linarith)
    (Or.inl (by
      intro i hi j hj hij
      change i < b+1-a at hi
      change j < b+1-a at hj
      have h := hmono (a := a+i) (b := a+j) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
      exact sub_le_sub_right h k))
  have hset : Icc a b = Ico a (b+1) := by
    ext n
    simp only [mem_Icc,mem_Ico]
    omega
  rw [hset,sum_Ico_eq_sum_range]
  exact he
end Bounty
end
section
open Finset Set
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeReciprocalPolynomial (P : Finset ℕ) (b : P → ℂ) (t : ℝ) : ℂ :=
  ∑ p : P, (b p / (p.val : ℂ)) *
    Complex.exp (((Real.log (p.val : ℝ) * t : ℝ) : ℂ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primeExceptionalTimes (P : Finset ℕ) (b : P → ℂ) (η R : ℝ) : Set ℝ :=
  {t | |t| ≤ R ∧ η < ‖primeReciprocalPolynomial P b t‖}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeExceptionalIntervals (P : Finset ℕ) (b : P → ℂ)
    (η R : ℝ) : Finset ℤ :=
  occupiedUnitIntervals (Finset.Icc (-(⌈R⌉₊ : ℤ) - 1) (⌈R⌉₊ : ℤ))
    (primeExceptionalTimes P b η R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_primeExceptionalIntervals (P : Finset ℕ) (b : P → ℂ)
    (η R : ℝ) (i : ℤ) :
    i ∈ primeExceptionalIntervals P b η R ↔
      ∃ t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1),
        |t| ≤ R ∧ η < ‖primeReciprocalPolynomial P b t‖ := by
  rw [primeExceptionalIntervals, mem_occupiedUnitIntervals]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨t, ht, hR, _⟩ := h
    have hc : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have htl : -R ≤ t := (abs_le.mp hR).1
    have htr : t ≤ R := (abs_le.mp hR).2
    apply Finset.mem_Icc.mpr
    constructor
    · have hl : -(⌈R⌉₊ : ℝ) - 1 ≤ (i : ℝ) := by linarith [ht.2]
      exact_mod_cast hl
    · have hr : (i : ℝ) ≤ (⌈R⌉₊ : ℝ) := by linarith [ht.1]
      exact_mod_cast hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_window_bounds (R : ℝ) (i : ℤ)
    (hi : i ∈ Finset.Icc (-(⌈R⌉₊ : ℤ) - 1) (⌈R⌉₊ : ℤ)) :
    -(⌈R⌉₊ : ℝ) - 1 ≤ (i : ℝ) ∧ (i : ℝ) + 2 ≤ (⌈R⌉₊ : ℝ) + 2 := by
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hi
  constructor
  · exact_mod_cast hl
  · have h : (i : ℝ) ≤ (⌈R⌉₊ : ℝ) := by exact_mod_cast hr
    linarith
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_dirichlet_polynomial_energy {ι : Type*}
    (indices : Finset ι) (x : ι → ℝ) (support : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) {U E : ℝ} (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hsep : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → 1 ≤ |x i - x j|)
    (hspan : ∀ i ∈ indices, ∀ j ∈ indices, |x i - x j| ≤ N)
    (hkernel : ∀ z : ℝ, |z| ≤ N →
      ‖∑ n ∈ support, Complex.exp ((Real.log (n : ℝ) * z : ℝ) * Complex.I)‖ ≤
        U / (1 + |z|) + E) :
    (∑ i ∈ indices, ‖∑ n ∈ support, c n *
      Complex.exp ((Real.log (n : ℝ) * x i : ℝ) * Complex.I)‖ ^ 2) ≤
      (U * (1 + 2 * (1 + Real.log N)) + (indices.card : ℝ) * E) *
        ∑ n ∈ support, ‖c n‖ ^ 2 := by
  have hcs (f : ℕ → ℂ) : (∑ n : ↥support, f n) = ∑ n ∈ support, f n :=
    Finset.sum_coe_sort support f
  have hrs (f : ℕ → ℝ) : (∑ n : ↥support, f n) = ∑ n ∈ support, f n :=
    Finset.sum_coe_sort support f
  have his (f : ι → ℝ) : (∑ i : ↥indices, f i) = ∑ i ∈ indices, f i :=
    Finset.sum_coe_sort indices f
  have h := sparse_exponential_polynomial_energy (I := ↥indices) (X := ↥support)
    (fun i => x i) (fun n => Real.log (n.val : ℝ)) (fun n => c n) N hU hE
    (fun i j hij => hsep i i.property j j.property (fun he => hij (Subtype.ext he)))
    (fun i j => hspan i i.property j j.property)
    (fun z hz => by
      rw [hcs (fun n => Complex.exp ((Real.log (n : ℝ) * z : ℝ) * Complex.I))]
      exact hkernel z hz)
  have hp (i : ι) : (∑ n : ↥support, c n *
      Complex.exp ((Real.log (n.val : ℝ) * x i : ℝ) * Complex.I)) =
      ∑ n ∈ support, c n * Complex.exp ((Real.log (n : ℝ) * x i : ℝ) * Complex.I) :=
    hcs (fun n => c n * Complex.exp ((Real.log (n : ℝ) * x i : ℝ) * Complex.I))
  simp_rw [hp] at h
  rw [hrs (fun n => ‖c n‖ ^ 2)] at h
  rw [his (fun i => ‖∑ n ∈ support, c n *
    Complex.exp ((Real.log (n : ℝ) * x i : ℝ) * Complex.I)‖ ^ 2)] at h
  simpa only [Fintype.card_coe] using h
end Bounty
end
section
namespace Bounty
section
variable
  (hs : List ℝ)
  (u c : ℝ)
  (k : ℕ)
  (x lo hi : ℝ)
  (hhs : ∀ h ∈ hs, 0 ≤ h)
  (hlo : 0 < lo)
  (hxlo : lo ≤ x+c)
  (hxhi : x+c+hs.sum ≤ hi)
include hs u c k x lo hi hhs hlo hxlo hxhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_logarithmic_difference_abs_bounds_on_box
     :
    (hs.prod * |u| * ((k+hs.length).factorial:ℝ)) / hi^(k+hs.length+1) ≤
      |mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x| ∧
    |mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x| ≤
      (hs.prod * |u| * ((k+hs.length).factorial:ℝ)) / lo^(k+hs.length+1) := by
  have hx : 0 < x+c := lt_of_lt_of_le hlo hxlo
  have hsum : 0 ≤ hs.sum := List.sum_nonneg hhs
  have htop : 0 < x+c+hs.sum := by linarith
  have hprod : 0 ≤ hs.prod := List.prod_nonneg hhs
  have hn : 0 ≤ hs.prod * |u| * ((k+hs.length).factorial:ℝ) := by positivity
  obtain ⟨hl, hu⟩ := mixed_logarithmic_difference_abs_bounds hs u c k x hhs hx
  constructor
  · refine le_trans ?_ hl
    exact div_le_div_of_nonneg_left hn (by positivity)
      (pow_le_pow_left₀ (le_of_lt htop) hxhi _)
  · refine le_trans hu ?_
    exact div_le_div_of_nonneg_left hn (by positivity)
      (pow_le_pow_left₀ (le_of_lt hlo) hxlo _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_logarithmic_difference_positive_bounds_on_box
    (hsign : 0 ≤ u * (-1:ℝ)^(k+hs.length)) :
    (hs.prod * |u| * ((k+hs.length).factorial:ℝ)) / hi^(k+hs.length+1) ≤
      mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x ∧
    mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x ≤
      (hs.prod * |u| * ((k+hs.length).factorial:ℝ)) / lo^(k+hs.length+1) := by
  have hh := mixed_logarithmic_difference_abs_bounds_on_box hs u c k x lo hi hhs hlo hxlo hxhi
  rwa [abs_of_nonneg (mixed_logarithmic_difference_nonneg hs u c k x hhs
    (lt_of_lt_of_le hlo hxlo) hsign)] at hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_logarithmic_difference_negative_bounds_on_box
    (hsign : u * (-1:ℝ)^(k+hs.length) ≤ 0) :
    -((hs.prod * |u| * ((k+hs.length).factorial:ℝ)) / lo^(k+hs.length+1)) ≤
      mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x ∧
    mixedForwardDifference hs (logarithmicDerivativeChain u c (k+1)) x ≤
      -((hs.prod * |u| * ((k+hs.length).factorial:ℝ)) / hi^(k+hs.length+1)) := by
  have hh := mixed_logarithmic_difference_abs_bounds_on_box hs u c k x lo hi hhs hlo hxlo hxhi
  rw [abs_of_nonpos (mixed_logarithmic_difference_nonpos hs u c k x hhs
    (lt_of_lt_of_le hlo hxlo) hsign)] at hh
  constructor <;> linarith [hh.1, hh.2]
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem derivative_order_scalar_power_saving (B C N ε : ℝ) (k : ℕ)
    (hN : 1 ≤ N) (hε : 0 < ε) (hk : 2 ≤ k) (hC : 4 ≤ C)
    (hpow : 2 ≤ N^(ε/(2*(k : ℝ)))) (hB : B ≤ C*N^(-(ε/4))) :
    vanDerCorputScalarBound (Nat.floor (N^(ε/(2*(k : ℝ)))) : ℝ) B (k-2) ≤
      5^(k-2)*C*N^(-((ε/(2*(k : ℝ)))/(2:ℝ)^(k-2))) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 0 ≤ ε/(2*(k : ℝ)) := by positivity
  have hle : ε/(2*(k : ℝ)) ≤ ε/4 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  apply van_der_corput_floor_power_saving B C N (ε/(2*(k : ℝ))) (k-2) hN hθ hC hpow
  exact hB.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hle)) (by linarith))
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSharedAux {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell) :
    PhysicalAuxLabels P (fun g => univ \ C g) :=
  fun g j => L g (Sum.inl j.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_state_mass_shared_split {G : Type*} [Fintype G] {J ell : ℕ}
    (V : G → ℝ) (C : G → Finset (Fin J)) :
    physicalStateMass V J ell =
      (∏ g, 1 / V g ^ (J - (C g).card)) * physicalCompletionMass V C ell := by
  classical
  rw [physicalStateMass, physicalCompletionMass, ← prod_mul_distrib]
  apply prod_congr rfl
  intro g _
  have hc : (C g).card ≤ J := (card_le_card (subset_univ _)).trans_eq (by simp)
  rw [one_div_mul_one_div, ← pow_add]
  congr 2
  omega
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (C : G → Finset (Fin J))
  (L : PhysicalMarkLists P J ell)
include G sharedInstance1 P J ell V C L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_aux_mass  :
    physicalAuxMass V (fun g => univ \ C g) (physicalSharedAux C L) =
      (∏ g, 1 / V g ^ (J - (C g).card)) / (physicalSharedFactor C L : ℝ) := by
  classical
  simp only [physicalAuxMass, physicalSharedAux, physicalLabelLaw, physicalSharedFactor,
    Nat.cast_prod, Fintype.prod_sigma, mul_inv, prod_mul_distrib,
    prod_const, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, div_eq_mul_inv, inv_pow, prod_inv_distrib, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_joint_normalization  :
    physicalStateMass V J ell * physicalCompletionMass V C ell /
        (physicalSharedFactor C L : ℝ) =
      physicalAuxMass V (fun g => univ \ C g) (physicalSharedAux C L) *
        physicalCompletionMass V C ell ^ 2 := by
  rw [physical_state_mass_shared_split V C, physical_shared_aux_mass]
  ring
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_aux_eq_of_compatible {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) {L R : PhysicalMarkLists P J ell}
    (h : physicalSharedCompatible C L R) : physicalSharedAux C L = physicalSharedAux C R := by
  funext g j
  exact h g j.val (mem_sdiff.mp j.property).2
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Set MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_polynomial_mean_square_le (s : Finset ℕ) (w : ℕ → ℂ)
    {U R V : ℝ} (hU : 1 ≤ U) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hband : ∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U)
    (henergy : (∑ n ∈ s, ‖w n‖ ^ 2) ≤ V / U) :
    (∫ t in Set.Icc (-R) R, ‖∑ n ∈ s, w n *
      Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤
      (72 * Real.pi * (1 + 2 * (1 + Real.log ⌈2 * U⌉₊)) + 1) * V := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hN : (⌈2 * U⌉₊ : ℝ) ≤ 3 * U := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * U)
    linarith
  have hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ ⌈2 * U⌉₊ := by
    intro n hn
    constructor
    · exact_mod_cast hU.trans (hband n hn).1
    · exact_mod_cast (hband n hn).2.trans (Nat.le_ceil (2 * U))
  have hraw := dirichlet_polynomial_mean_square s w ⌈2 * U⌉₊ (-R) R (by linarith) hs
  rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← integral_Icc_eq_integral_Ioc] at hraw
  have hlog := Real.log_natCast_nonneg ⌈2 * U⌉₊
  have hcoef : (R - -R) + 4 * (⌈2 * U⌉₊ : ℝ) * (1 + Real.log ⌈2 * U⌉₊) ≤
      (2 + 12 * (1 + Real.log ⌈2 * U⌉₊)) * U := by
    have hh := mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ 1 + Real.log ⌈2 * U⌉₊)
    nlinarith
  have hpref : 2 + 12 * (1 + Real.log ⌈2 * U⌉₊) ≤
      72 * Real.pi * (1 + 2 * (1 + Real.log ⌈2 * U⌉₊)) + 1 := by
    have hpi := Real.pi_gt_three
    have hh := mul_nonneg (by linarith : 0 ≤ 144 * Real.pi - 12) hlog
    nlinarith
  have hV : 0 ≤ V := by
    have hh : 0 ≤ V / U := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans henergy
    simpa only [zero_mul] using (le_div_iff₀ hU0).mp hh
  calc
    _ ≤ ((R - -R) + 4 * (⌈2 * U⌉₊ : ℝ) * (1 + Real.log ⌈2 * U⌉₊)) *
        ∑ n ∈ s, ‖w n‖ ^ 2 := hraw
    _ ≤ ((2 + 12 * (1 + Real.log ⌈2 * U⌉₊)) * U) * (V / U) :=
      mul_le_mul hcoef henergy (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = (2 + 12 * (1 + Real.log ⌈2 * U⌉₊)) * V := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hpref hV
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadic_polynomial_mean_square_power {c C : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ) (w : ℕ → ℂ) (U R : ℝ),
      1 ≤ U → 0 ≤ R → R ≤ U → Real.log U ≤ c * L →
      (∀ n ∈ s, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
      (∑ n ∈ s, ‖w n‖ ^ 2) ≤ L ^ C / U →
      (∫ t in Set.Icc (-R) R, ‖∑ n ∈ s, w n *
        Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤ L ^ (C + 2) := by
  filter_upwards [eventually_sparse_logarithmic_prefactor_le_square hc,
    eventually_gt_atTop (0 : ℝ)] with L hbudget hL
  intro s w U R hU hR hRU hlog hband henergy
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hNpos : 0 < ⌈2 * U⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hNU : (⌈2 * U⌉₊ : ℝ) ≤ 4 * U := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * U)
    linarith
  have hpref := hbudget U ⌈2 * U⌉₊ hU0 hNpos hNU hlog
  calc
    _ ≤ (72 * Real.pi * (1 + 2 * (1 + Real.log ⌈2 * U⌉₊)) + 1) * L ^ C :=
      dyadic_polynomial_mean_square_le s w hU hR hRU hband henergy
    _ ≤ L ^ (2 : ℕ) * L ^ C := mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hL.le C)
    _ = L ^ (C + 2) := by rw [← Real.rpow_two, ← Real.rpow_add hL]; congr 1; ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Filter Finset
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_mellin_bounded_norm (S : Finset ℕ) (f : ℕ → ℂ)
    (u U B : ℝ) (hU : 1 ≤ U) (hB : 0 ≤ B)
    (hS : ∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*U)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ B) :
    ‖∑ n ∈ S, harmonicMellinWeight u n*f n‖ ≤ 2*B := by
  have hh := finite_dyadic_mellin_zeta_norm S f u U B 0 hU hB hS (by
    intro n hn
    have hnpos : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hU).trans_le (hS n hn).1
    simpa only [zero_add, pow_one, ArithmeticFunction.zeta_apply_ne hnpos.ne', Nat.cast_one, mul_one]
      using hf n hn)
  simpa only [pow_zero, mul_one] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roughBand_mellin_global_norm (U A B W u : ℝ) (hU : 1 ≤ U)
    (hUA : U ≤ A) (hAB : A ≤ B) (hBU : B ≤ 2*U)
    (q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ roughBand A B W, harmonicMellinWeight u n*χ (n : ZMod q)‖ ≤ 2 := by
  have hA : 0 ≤ A := le_trans (by linarith) hUA
  have hB : 0 ≤ B := hA.trans hAB
  have hh := finite_dyadic_mellin_bounded_norm (roughBand A B W)
    (fun n => χ (n : ZMod q)) u U 1 hU zero_le_one (by
      intro n hn
      have hi := mem_Ioc.mp (mem_filter.mp hn).1
      exact ⟨hUA.trans ((Nat.floor_lt hA).mp hi.1).le,
        ((Nat.le_floor_iff hB).mp hi.2).trans hBU⟩)
    (fun n _ => χ.norm_le_one (n : ZMod q))
  simpa only [mul_one] using hh
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalUnsharedCoordinate {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J))
    (u : GroupMarkedLists P (fun g => ell + (C g).card))
    (g : G) (s : PhysicalSlots J ell) (hs : s ∈ physicalUnsharedSlots (C g)) : P g :=
  u g ((physicalGroupUnsharedIndex (C g)).symm ⟨s, hs⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_coordinate_embedding {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell)
    (g : G) (s : PhysicalSlots J ell) (hs : s ∈ physicalUnsharedSlots (C g)) :
    physicalUnsharedCoordinate C (physicalGroupUnsharedEmbedding C L) g s hs = L g s := by
  change L g ((physicalGroupUnsharedIndex (C g))
    ((physicalGroupUnsharedIndex (C g)).symm ⟨s, hs⟩)).val = _
  rw [Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_aux_union_unshared {G : Type*} [DecidableEq G] {J ell : ℕ}
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (i : RepeatedBigFlatIndex G J ell) (hi : i ∈ A ∪ B) :
    i.2 ∈ physicalUnsharedSlots (repeatedBigAuxCut A B i.1) := by
  rw [physicalUnsharedSlots, mem_compl]
  intro hs
  obtain ⟨j, hj, he⟩ := (physical_mem_shared_slots_iff _ _).mp hs
  apply hj
  apply (mem_repeatedBigAuxCut A B i.1 j).mpr
  have hie : i = ⟨i.1, Sum.inl j⟩ := Sigma.ext rfl (heq_of_eq he)
  rwa [← hie]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeUnsharedRestriction {G : Type*} [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (A B T : Finset (RepeatedBigFlatIndex G J ell)) (hT : T ⊆ A ∪ B)
    (u : GroupMarkedLists P (fun g => ell + (repeatedBigAuxCut A B g).card)) :
    ∀ i : T, P i.val.1 :=
  fun i => physicalUnsharedCoordinate (repeatedBigAuxCut A B) u i.val.1 i.val.2
    (repeated_big_aux_union_unshared A B i.val (hT i.property))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_unshared_restriction_embedding {G : Type*} [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (A B T : Finset (RepeatedBigFlatIndex G J ell)) (hT : T ⊆ A ∪ B)
    (L : PhysicalMarkLists P J ell) :
    physicalPrimeUnsharedRestriction A B T hT
      (physicalGroupUnsharedEmbedding (repeatedBigAuxCut A B) L) =
      finiteCoordinateRestrict T (repeatedBigFlatEquiv P J ell (fun g s => L g s)) := by
  funext i
  exact physical_unshared_coordinate_embedding (repeatedBigAuxCut A B) L i.val.1 i.val.2 _
end Bounty
end
section
open scoped Classical
namespace Bounty
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_pow_length_le_rpow {L A : ℝ} (hL : 0 < L) {J n : ℕ}
    (hJ : (J : ℝ) ≤ A * Real.log L) :
    (4 : ℝ) ^ (J * n) ≤ L ^ (A * n * Real.log 4) := by
  have h4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  calc
    _ = Real.exp (((J : ℝ) * n) * Real.log 4) := by
      rw [← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp ((A * Real.log L * n) * Real.log 4) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg n)) h4
    _ = _ := by rw [Real.rpow_def_of_pos hL]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_polynomial_div_exp_power {c : ℝ} (hc : 0 < c) (A a D : ℝ) :
    ∀ᶠ L : ℝ in atTop, A * L ^ a / Real.exp (L ^ c) ≤ L ^ (-D) := by
  filter_upwards [eventually_mul_rpow_le_exp_rpow (a+D) A hc,
    eventually_gt_atTop (0 : ℝ)] with L hbound hL
  rw [Real.rpow_neg hL.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL D)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    _ = A * L ^ (a+D) := by rw [Real.rpow_add hL]; ring
    _ ≤ _ := by simpa only [one_mul] using hbound
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_replacement_error_envelope {E D ε : ℝ}
    (hE : 0 ≤ E) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hD : D ≤ E*ε^2) :
    Real.sqrt D * Real.sqrt E + Real.sqrt (2*(E+D)) * Real.sqrt D ≤ 3*E*ε := by
  have hs : (Real.sqrt E)^2 = E := Real.sq_sqrt hE
  have hDE : D ≤ E := hD.trans (by
    have hsq : ε^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ hε hε1 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hE])
  have hd : Real.sqrt D ≤ Real.sqrt E*ε :=
    (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hε)).mpr (by nlinarith)
  have he : Real.sqrt (2*(E+D)) ≤ 2*Real.sqrt E :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  calc
    _ ≤ (Real.sqrt E*ε)*Real.sqrt E + (2*Real.sqrt E)*(Real.sqrt E*ε) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
        (mul_le_mul he hd (Real.sqrt_nonneg _) (by positivity))
    _ = 3*(Real.sqrt E)^2*ε := by ring
    _ = _ := by rw [hs]
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAuxFourierMultiplier
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (x : ℝ) : ℂ :=
  ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
    (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
      bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
      bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
      fourier (-(k * (∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)))
        (x : AddCircle (1 : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_split
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (x : ℝ) :
    physicalAuxFourierMultiplier P V A B hU hAB k bA bB x =
      ∑ a : (∀ i : A, P i.val.1), ∑ b : (∀ i : B, P i.val.1),
        ((finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a : ℂ) * bA a) *
        ((finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b : ℂ) * bB b) *
        fourier (-(k * ((∏ i : A, (a i).val) * (∏ i : B, (b i).val) : ℕ)))
          (x : AddCircle (1 : ℝ)) := by
  unfold physicalAuxFourierMultiplier
  rw [repeated_big_aux_split_sum P A B hU hAB]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [repeatedBigAuxSplitEquiv_symm_mass, repeatedBigAuxSplitEquiv_symm_label_prod]
  simp only [Equiv.apply_symm_apply, Complex.ofReal_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_averaged_shift_fourier
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (S T : Finset ℤ) (f g : ℤ → ℂ) :
    (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
        bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
        ∑ n ∈ S, let δ : ℤ := k * (∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)
          if n+δ ∈ T then conj (f n)*g (n+δ) else 0) =
      ∫ x in (0 : ℝ)..1, conj (finiteFourierSum S f x) * finiteFourierSum T g x *
        physicalAuxFourierMultiplier P V A B hU hAB k bA bB x := by
  exact finite_averaged_shift_fourier univ
    (fun aux => (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
      bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
      bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)
    (fun aux => k * (∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)) S T f g
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_major_energy_cover (S : Finset ℤ) (f : ℤ → ℂ)
    {k : ℤ} {L q U V : ℝ} (hk : k ≠ 0) (hU : 0 < U) (hV : 0 < V)
    (hscale : L^q ≤ U*V) :
    let Q := ⌊L^q⌋₊
    let N := Q*(k.natAbs+1)
    let w := L^q/(|(k : ℝ)| * (U*V))
    (∫ x in productMajorArcSet k L q U V ∩ Set.Ioc 0 1,
      ‖finiteFourierSum S f x‖^2) ≤
    ∑ r ∈ Icc 1 Q, ∑ u ∈ Icc (-(N : ℤ)) (N : ℤ),
      ∫ x in Set.Icc (-(u : ℝ)/((k : ℝ)*r)-w) (-(u : ℝ)/((k : ℝ)*r)+w),
        ‖finiteFourierSum S f x‖^2 := by
  classical
  dsimp only
  let s := (Icc 1 ⌊L^q⌋₊).product
    (Icc (-((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ)) ((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ))
  let C (i : ℕ × ℤ) := Set.Icc
    (-(i.2 : ℝ)/((k : ℝ)*i.1)-L^q/(|(k : ℝ)| * (U*V)))
    (-(i.2 : ℝ)/((k : ℝ)*i.1)+L^q/(|(k : ℝ)| * (U*V)))
  have hc := (continuous_finiteFourierSum S f).norm.pow 2
  have hb := finite_cover_integral_le volume s
    (productMajorArcSet k L q U V ∩ Set.Ioc 0 1) C
    (fun x => ‖finiteFourierSum S f x‖^2)
    ((product_major_arc_set_measurable k L q U V).inter measurableSet_Ioc)
    (fun _ _ => measurableSet_Icc) (fun _ => sq_nonneg _)
    (hc.integrableOn_Ioc.mono_set Set.inter_subset_right)
    (fun _ _ => hc.integrableOn_Icc) ?_
  · apply hb.trans_eq
    exact Finset.sum_finset_product s (Icc 1 ⌊L^q⌋₊)
      (fun _ => Icc (-((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ))
        ((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℤ))
      (fun _ => mem_product)
  · intro x hx
    obtain ⟨r, u, hr, hu, hclose⟩ := product_major_arc_finite_cover hk hU hV hscale
      ⟨hx.2.1.le, hx.2.2⟩ hx.1
    refine ⟨(r,u), mem_product.mpr ⟨hr,hu⟩, ?_⟩
    dsimp only [C, Set.mem_Icc]
    have hh := abs_le.mp hclose
    constructor <;> linarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_eq_sum_residual_gcd_slices {r : ℕ} (hr : 0 < r)
    (N : Finset ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ N, F n) = ∑ d ∈ r.divisors, ∑ n ∈ N.filter (fun n => n.gcd r = d), F n := by
  exact (sum_fiberwise_of_maps_to
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n r, hr.ne'⟩) F).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_phased_conjugate_norm {I : Type*} [Fintype I]
    (P : I → Finset ℕ) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (ζ : ℝ) (x : ∀ i, P i) :
    ‖(starRingEnd ℂ) (primeProductCellCharacter P h d χ x) *
      physicalPhase ζ (∏ i, (x i).val)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj, physical_phase_norm, mul_one]
  exact prime_product_cell_character_norm P h d χ x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_phased_conjugate_range {I : Type*} [Fintype I]
    (P : I → Finset ℕ) {h : ℝ} (hh : 0 < h) (d : ℤ)
    {Q : ℕ} (χ : BoundedPrimitiveCharacter Q) (ζ : ℝ) (x : ∀ i, P i)
    (hpos : 0 < ∏ i, (x i).val)
    (hx : (starRingEnd ℂ) (primeProductCellCharacter P h d χ x) *
      physicalPhase ζ (∏ i, (x i).val) ≠ 0) :
    Real.exp (((d : ℝ)-1)*h) < (∏ i, (x i).val : ℕ) ∧
      (∏ i, (x i).val : ℕ) ≤ Real.exp ((d : ℝ)*h) := by
  have hchar : primeProductCellCharacter P h d χ x ≠ 0 := by
    intro he
    exact hx (by rw [he, map_zero, zero_mul])
  exact (upper_log_cell_nat_eq_iff hh hpos d).mp (prime_cell_character_mem P h d χ x hchar)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_retained_log_cells_card {X : Type*} [Fintype X]
    (μ z : X → ℝ) {h ξ L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hz : ∀ x, 0 ≤ z x ∧ z x ≤ L) :
    ((finiteRetainedCells μ (fun x => upperLogCell h (z x)) ξ).card : ℝ) ≤ L/h+2 := by
  have hcard : (finiteRetainedCells μ (fun x => upperLogCell h (z x)) ξ).card ≤
      (finiteOccupiedCells (fun x => upperLogCell h (z x))).card := card_filter_le _ _
  have hr := upper_log_occupied_cells_card_real_le z hh hL hz
  exact (Nat.cast_le.mpr hcard).trans (by simpa only [sub_zero] using hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_retained_cell_expansion_cost {I : Type*} [Fintype I] [dI : DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (Q : ℕ) {h ξ L : ℝ}
    (hh : 0 < h) (hξ : 0 < ξ) (hL : 0 ≤ L)
    (hrange : ∀ x : (∀ i, P i),
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L) :
    (∑ d ∈ primeProductRetainedCells P V h ξ, ∑ _χ : BoundedPrimitiveCharacter Q,
      ‖((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun z => upperLogCell h (Real.log (∏ i, (z i).val : ℕ))) d : ℝ) : ℂ)‖) ≤
      (L / h + 2) * (Q * Q : ℕ) / ξ := by
  cases Subsingleton.elim dI (Classical.typeDecidableEq I)
  have hc : ((primeProductRetainedCells P V h ξ).card : ℝ) ≤ L / h + 2 :=
    finite_retained_log_cells_card
      (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun z : (∀ i, P i) => Real.log (∏ i, (z i).val : ℕ)) hh hL hrange
  exact (prime_cell_expansion_cost P V Q h _ hξ
    (fun _ hd => prime_product_retained_cell_mass P V h ξ hd)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hξ.le)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_character_bound_of_prime_bound (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : 0 < jStar) (S : Finset ℕ) {d : ℕ}
    (χ : DirichletCharacter ℂ d) (h : ℕ) (X H : ℝ) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hprime : ∀ y : ∀ slot, candidateQRestChoices c L r jStar hr slot,
      ‖∑ p ∈ ((candidateQBand (c*L) 0).filter (fun p =>
        p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y ∈ S)).filter
          (fun p => p.Coprime h), χ (p : ZMod d)‖ ≤
        (X / (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y : ℝ)) * H) :
    ‖∑ n ∈ S.filter (fun n => n.Coprime h),
      (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod d)‖ ≤
        X * H * candidateQRestHarmonicMass c L r jStar hr := by
  classical
  let N : ℝ := (r.factorial : ℝ)^(candidateQIndices c L).card
  have hN : 0 < N := by dsimp only [N]; positivity
  have hn : ‖(1 / (N : ℂ))‖ = 1/N := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have heq := candidate_Q_zero_character_window_split c L r jStar hr hj S χ h (fun _ => 1)
  simp only [mul_one] at heq
  rw [heq, ← Complex.ofReal_pow]
  change ‖(1 / (N : ℂ)) * _‖ ≤ _
  rw [norm_mul, hn]
  calc
    _ ≤ (1/N) * ∑ y : ∀ slot, candidateQRestChoices c L r jStar hr slot,
        ‖if (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y).Coprime h then
          χ (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y : ZMod d) *
            ∑ p ∈ ((candidateQBand (c*L) 0).filter (fun p =>
              p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y ∈ S)).filter
                (fun p => p.Coprime h), χ (p : ZMod d)
        else 0‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1/N) * ∑ y : ∀ slot, candidateQRestChoices c L r jStar hr slot,
        (X / (orderedSlotProduct (candidateQRestChoices c L r jStar hr) y : ℝ)) * H := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro y _
      split_ifs with hy
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hprime y)
      · simp only [norm_zero]
        positivity
    _ = _ := by
      rw [candidate_Q_rest_harmonic_eq_tuple_sum, mul_sum, mul_sum]
      apply sum_congr rfl
      intro y _
      dsimp only [N]
      ring
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeActivePhase {I : Type*} (P : I → Finset ℕ)
    (active : Finset I) (ζ Θ : ℝ) (x : ∀ i, P i) : ℂ :=
  primeTuplePhase ζ Θ (∏ i ∈ active, (x i).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_active_phase_norm {I : Type*} (P : I → Finset ℕ)
    (active : Finset I) (ζ Θ : ℝ) (x : ∀ i, P i) :
    ‖primeActivePhase P active ζ Θ x‖ = 1 :=
  prime_tuple_phase_norm ζ Θ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_asymmetric_grouped_block_bound {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (P : G → Finset ℕ) (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hP : ∀ g p, p ∈ P g → 0 < p)
    (hmass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (probes tails : ∀ g, Finset (I g)) (hpt : ∀ g, Disjoint (probes g) (tails g))
    (m ell : ℕ) (hm : 0 < m) (hp : ∀ g, (probes g).card = m) (ht : ∀ g, (tails g).card = ell)
    (s t : Finset G) (hst : Disjoint s t) (active : Finset (Sigma I))
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset (Sigma I) → Finset ℤ) (ζ Θ : ℝ)
    (f g : (∀ g, I g → P g) → ℂ)
    (hf : ∀ a, finiteGroupSlotSymmetric a f) (hg : ∀ a, finiteGroupSlotSymmetric a g)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ S ∈ (s.sigma probes).powerset, ∀ T ∈ (t.sigma probes).powerset,
      ∀ A ∈ cleanNonemptySubsets (s.sigma probes \ S),
      ∀ B ∈ cleanNonemptySubsets (t.sigma probes \ T),
        ‖cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h keptA keptB ζ Θ A B)
            (finiteCoordinateComponent (fun a : Sigma I => physicalLabelLaw V a.1) S (s.sigma probes).toList
              (finiteGroupedTailTest (physicalLabelLaw V) tails f))
            (finiteCoordinateComponent (fun a : Sigma I => physicalLabelLaw V a.1) T (t.sigma probes).toList
              (finiteGroupedTailTest (physicalLabelLaw V) tails g)) -
          cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
            (finiteCoordinateComponent (fun a : Sigma I => physicalLabelLaw V a.1) S (s.sigma probes).toList
              (finiteGroupedTailTest (physicalLabelLaw V) tails f))
            (finiteCoordinateComponent (fun a : Sigma I => physicalLabelLaw V a.1) T (t.sigma probes).toList
              (finiteGroupedTailTest (physicalLabelLaw V) tails g))‖ ≤
        ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
          (finiteCoordinateComponent (fun a : Sigma I => physicalLabelLaw V a.1) S (s.sigma probes).toList
            (finiteGroupedTailTest (physicalLabelLaw V) tails f))) *
          Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (finiteCoordinateComponent (fun a : Sigma I => physicalLabelLaw V a.1) T (t.sigma probes).toList
              (finiteGroupedTailTest (physicalLabelLaw V) tails g)))) :
    ‖cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) tails f) (finiteGroupedTailTest (physicalLabelLaw V) tails g) -
      ∑ A ∈ cleanNonemptySubsets (s.sigma probes), ∑ B ∈ cleanNonemptySubsets (t.sigma probes),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h keptA keptB ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) tails f) (finiteGroupedTailTest (physicalLabelLaw V) tails g)‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ s.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((s.sigma probes).card + (t.sigma probes).card) * ε) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) g) := by
  have hμ : ∀ g (x : P g), 0 ≤ physicalLabelLaw V g x :=
    physical_label_law_nonneg V (fun g => (hV g).le)
  have hmμ : ∀ g, ∑ x : P g, physicalLabelLaw V g x = 1 :=
    fun g => physical_label_law_sum V g (hV g) (hmass g)
  have hnμ : ∀ g (x : P g), physicalLabelLaw V g x ≠ 0 := by
    intro g x
    unfold physicalLabelLaw
    apply div_ne_zero one_ne_zero
    exact mul_ne_zero (hV g).ne' (by exact_mod_cast (hP g x.val x.property).ne')
  let rootInlineArg0 := physicalLabelLaw (P := P) V
  let rootInlineArg1 := hmμ
  let rootInlineArg2 := hnμ
  let rootInlineArg3 := primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ
  let rootInlineArg4 := fun x => (prime_active_phase_norm (fun a : Sigma I => P a.1) active ζ Θ x).le
  let rootInlineArg5 := fun A B => primeAsymmetricValue (fun a : Sigma I => P a.1) (fun a => V a.1)
    (active \ (A ∪ B)) A B Q h (keptA A) (keptB B) ζ Θ
  let μ := rootInlineArg0
  let hmass := rootInlineArg1
  let hμnz := rootInlineArg2
  let k := rootInlineArg3
  let hk := rootInlineArg4
  let F := rootInlineArg5
  have hUV : Disjoint (s.sigma probes) (t.sigma probes) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp hst (mem_sigma.mp ha).1 (mem_sigma.mp hb).1
  exact finite_asymmetric_signed_block_envelope (fun a : Sigma I => μ a.1)
    (fun a x => hμ a.1 x) (fun a => hmass a.1) active (s.sigma probes) (t.sigma probes)
    hUV (fun a x => hμnz a.1 x) k hk F (finiteGroupedTailTest μ tails f)
    (finiteGroupedTailTest μ tails g) _ _ _ _
    (finite_flatten_tail_norm_le μ hμ hmass tails f)
    (finite_flatten_tail_norm_le μ hμ hmass tails g)
    (finite_flatten_probe_tail_norm μ hμ hmass probes tails hpt m ell hm hp ht s f hf)
    (finite_flatten_probe_tail_norm μ hμ hmass probes tails hpt m ell hm hp ht t g hg)
    ε hε herr
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Physical
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_global_ghost_row (j : I) (D : Fin N → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (H : (g : Fin N) → Finset ↥(P g))
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (a : (g : Fin N) → ↥(P g) → Bool) (hV : ∀ g, V g ≠ 0)
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :
    globalBirthJointCutRawRow
      (fun g => GlobalBirthRawStep.visit (a := a g) (fun _ => 0) (β g)
        (1 - retention j) (V g) ρ (hV g) B) B B (physicalFullContinuation D L F)
      (fun g => (H g, boundedOrderedTupleToFinite (q g))) =
    physicalFullLedgerRow C k ω β retention ρ V (some (.inl j)) F
      (H, physicalFullMemoryState D L q) := by
  exact full_mixed_raw_ghost_continuation (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    (fun j H x e => physicalFullGlobalEdgePhase (C j) (k j) H (ω j)
      (fun g p => β g p / V g) ρ V x e) ω β retention ρ V a hV j F
    (H, physicalFullMemoryState D L q)
end Physical
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalBoundedMarkState {N : ℕ} (P : Fin N → Finset ℕ) (J ell B : ℕ) :=
  PhysicalMarkLists P J ell × ((g : Fin N) → Finset ↥(P g)) ×
    ((g : Fin N) → BoundedOrderedTuple (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBoundedMarkEncode {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (s : PhysicalBoundedMarkState P J ell B) :
    FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B :=
  (s.2.1, physicalFullMemoryState C s.1 s.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkRawExtension {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (F : PhysicalBoundedMarkState P J ell B → ℂ) (R : PhysicalMarkLists P J ell)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val)) : ℂ :=
  if h : ∀ g, (s g).2.1 ≤ B then
    F (R, (fun g => (s g).1),
      fun g => ⟨⟨(s g).2.1, Nat.lt_succ_of_le (h g)⟩, (s g).2.2⟩)
  else 0
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} {P : G → Type*} (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g)))
  (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)
  [Fintype G] (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEvent_cap_support_iff (hs : productTotalMemory s ≤ b)
    (e : FullActiveEdgeEvent n S b A Δ D s) :
    fullActiveEdgeEventWeight n S b A Δ D ω μ ρ V s e ≠ 0 ↔
      fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V (productStateCapEmbed h s)
        (fullActiveEdgeEventCapEquiv n S A Δ D h s e) ≠ 0 ∧
      productTotalMemory (fullActiveEdgeEventTarget n S B A Δ D (productStateCapEmbed h s)
        (fullActiveEdgeEventCapEquiv n S A Δ D h s e)) ≤ b := by
  rw [fullActiveEdgeEventWeight_cap n S A Δ D h s ω μ ρ V hs e]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEventWeight_cap_of_ne_zero
    (e : FullActiveEdgeEvent n S b A Δ D s)
    (hw : fullActiveEdgeEventWeight n S b A Δ D ω μ ρ V s e ≠ 0) :
    fullActiveEdgeEventWeight n S b A Δ D ω μ ρ V s e =
      fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V (productStateCapEmbed h s)
        (fullActiveEdgeEventCapEquiv n S A Δ D h s e) := by
  have hs : productTotalMemory s ≤ b := by
    by_contra hs
    apply hw
    rw [fullActiveEdgeEventWeight_full_caps]
    simp only [hs, false_and, if_false]
  rw [fullActiveEdgeEventWeight_cap n S A Δ D h s ω μ ρ V hs e]
  exact if_pos ((fullActiveEdgeEvent_cap_support_iff n S A Δ D h s ω μ ρ V hs e).mp hw).2
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J : Type uJ} {K : Type uK} {G : Type uG} {P : G → Type uP}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullPermutationMixedEventCapEmbed (k : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b) :
    FullPermutationMixedEvent n S b A Δ D k s →
      FullPermutationMixedEvent n S B A Δ D k (productStateCapEmbed h s) :=
  match k with
  | none => id
  | some (.inl _) => fun e => ⟨coupledGhostEventCapEmbed h s e.down⟩
  | some (.inr j) => fullActiveEdgeEventCapEquiv n (S j) (A j) (Δ j) (D j) h s
variable [Fintype G] [DecidableEq G]
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteSafePathPhase {K : Type uK} {X : Type uX} {Y : Type uY}
    (E : K → X → Type uE) (F : K → Y → Type uF)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (w : ∀ k x, E k x → ℝ) (v : ∀ k y, F k y → ℝ)
    (height : Y → ℕ) (b : ℕ) (e : X → Y) (P : X → Prop)
    (closed : ∀ k x, P x → ∀ a : FiniteNonzeroEvent E w k x, P (t k x a.val))
    (δ : ∀ k x, P x → FiniteNonzeroEvent E w k x ≃
      FiniteSelectedEvent F (finiteSafeEventPredicate F u v height b) k (e x))
    (ht : ∀ k x (hx : P x) a, e (t k x a.val) = u k (e x) (δ k x hx a).val)
    (ks : List K) (phase : ∀ y, FiniteEventPath F u ks y → ℂ) :
    ∀ x, FiniteEventPath E t ks x → ℂ :=
  finiteSupportedPathPhase E F t u w (finiteSafeEventPredicate F u v height b)
    e P closed δ ht ks phase
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_safe_path_action_transport {K : Type uK} {X : Type uX} {Y : Type uY}
    (E : K → X → Type uE) (F : K → Y → Type uF)
    [∀ k x, Fintype (E k x)] [∀ k y, Fintype (F k y)]
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (w : ∀ k x, E k x → ℝ) (v : ∀ k y, F k y → ℝ)
    (height : Y → ℕ) (b : ℕ) (e : X → Y) (P : X → Prop)
    (closed : ∀ k x, P x → ∀ a : FiniteNonzeroEvent E w k x, P (t k x a.val))
    (δ : ∀ k x, P x → FiniteNonzeroEvent E w k x ≃
      FiniteSelectedEvent F (finiteSafeEventPredicate F u v height b) k (e x))
    (ht : ∀ k x (hx : P x) a, e (t k x a.val) = u k (e x) (δ k x hx a).val)
    (hw : ∀ k x (hx : P x) a, v k (e x) (δ k x hx a).val = w k x a.val)
    (ks : List K) (phase : ∀ y, FiniteEventPath F u ks y → ℂ)
    (f : Y → ℂ) (x : X) (hx : P x) (hheight : height (e x) ≤ b) :
    finiteEventPathAction E t w ks
        (finiteSafePathPhase E F t u w v height b e P closed δ ht ks phase)
        (fun x => f (e x)) x =
      finiteEventPathAction F u v ks
        (fun y p => if finiteEventPathMaximum F u height ks y p ≤ b then phase y p else 0)
        f (e x) := by
  let Q := finiteSafeEventPredicate F u v height b
  let _ : ∀ k y, Fintype (FiniteSelectedEvent F Q k y) := finiteSelectedEventFintype F Q
  exact (finite_supported_path_action_transport E F t u w v Q e P closed δ ht hw
    ks phase f x hx).trans
      ((finite_event_path_action_selected F u Q v ks phase f (e x)).trans
        (finite_event_path_action_safe F u v height b ks phase f (e x) hheight).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_action_sub_safe {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) [∀ k x, Fintype (E k x)]
    (t : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (height : X → ℕ) (b : ℕ) (ks : List K)
    (phase : ∀ x, FiniteEventPath E t ks x → ℂ) (f : X → ℂ) (x : X) :
    finiteEventPathAction E t w ks phase f x -
      finiteEventPathAction E t w ks
        (fun x p => if finiteEventPathMaximum E t height ks x p ≤ b then phase x p else 0) f x =
      finiteEventPathAction E t w ks
        (fun x p => if b < finiteEventPathMaximum E t height ks x p then phase x p else 0) f x := by
  unfold finiteEventPathAction
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : finiteEventPathMaximum E t height ks x p ≤ b
  · simp only [if_pos hp, if_neg (not_lt.mpr hp), mul_zero, zero_mul, sub_self]
  · simp only [if_neg hp, if_pos (Nat.lt_of_not_ge hp), mul_zero, zero_mul, sub_zero]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_product_prefix_filter (K X m : ℕ) (hm : 0 < m)
    (T : Finset ℕ) (hT : T ⊆ range (2 ^ K)) :
    (range (min (2 ^ K) (X / m + 1))).filter (fun n => n ∈ T) =
      T.filter (fun n => m * n ≤ X) := by
  ext n
  simp only [mem_filter, mem_range, lt_min_iff, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨_, hn⟩, hnT⟩
    refine ⟨hnT, ?_⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm).mp hn
  · rintro ⟨hnT, hprod⟩
    refine ⟨⟨mem_range.mp (hT hnT), ?_⟩, hnT⟩
    exact (Nat.le_div_iff_mul_le hm).mpr (by simpa only [Nat.mul_comm] using hprod)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve_product_upper (Q : Finset ℕ) {D R N V : ℝ}
    (hD : 0 < D) (hR : 1 ≤ R)
    (hQD : ∀ q ∈ Q, D ≤ (q : ℝ)) (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (K X : ℕ) (S T : Finset ℕ) (hSpos : ∀ m ∈ S, 0 < m)
    (hT : T ⊆ range (2 ^ K)) (a b : ℕ → ℂ) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hS : ∀ m ∈ S, (m : ℝ) ≤ N) (hcol : ∀ n ∈ range (2 ^ K), (n : ℝ) ≤ V) :
    (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
      ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n => m * n ≤ X),
        a m * b n * χ ((m * n : ℕ) : ZMod q)‖) ≤
      (K + 1 : ℝ) * ((6 + 8 * Real.pi) / D) *
        Real.sqrt ((N + R ^ 2) * (V + R ^ 2) *
          (∑ m ∈ S, ‖a m‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) := by
  classical
  let κ : ℕ → ℕ := fun m => min (2 ^ K) (X / m + 1)
  let b' : ℕ → ℂ := fun n => if n ∈ T then b n else 0
  have henergy : (∑ n ∈ range (2 ^ K), ‖b' n‖ ^ 2) = ∑ n ∈ T, ‖b n‖ ^ 2 := by
    calc
      _ = ∑ n ∈ T, ‖b' n‖ ^ 2 := by
        symm
        apply sum_subset hT
        intro n hn hnT
        simp [b', hnT]
      _ = _ := sum_congr rfl (fun n hn => by simp [b', hn])
  have hrow (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ) (hm : m ∈ S) :
      (∑ n ∈ range (κ m), a m * b' n * χ ((m * n : ℕ) : ZMod q)) =
        ∑ n ∈ T.filter (fun n => m * n ≤ X),
          a m * b n * χ ((m * n : ℕ) : ZMod q) := by
    simp only [b', mul_ite, ite_mul, mul_zero, zero_mul]
    rw [← sum_filter]
    rw [dyadic_product_prefix_filter K X m (hSpos m hm) T hT]
  have h := multiplicative_large_sieve_dyadic_prefix Q hD hR hQD hQR K S κ
    (fun m _ => min_le_left _ _) a b' hN hV hS hcol
  rw [henergy] at h
  convert h using 1
  apply sum_congr rfl
  intro q hq
  congr 1
  apply sum_congr rfl
  intro χ hχ
  congr 1
  symm
  exact sum_congr rfl (hrow q χ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_product_window_eq_sub {E : Type*} [AddCommGroup E]
    (A B : ℕ) (hAB : A ≤ B) (T : Finset ℕ) (m : ℕ) (w : ℕ → E) :
    (∑ n ∈ T.filter (fun n => A < m * n ∧ m * n ≤ B), w n) =
      (∑ n ∈ T.filter (fun n => m * n ≤ B), w n) -
        ∑ n ∈ T.filter (fun n => m * n ≤ A), w n := by
  have hset : T.filter (fun n => A < m * n ∧ m * n ≤ B) =
      T.filter (fun n => m * n ≤ B) \ T.filter (fun n => m * n ≤ A) := by
    ext n
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hnT, hnA, hnB⟩
      exact ⟨⟨hnT, hnB⟩, fun h => (not_le_of_gt hnA) h.2⟩
    · rintro ⟨⟨hnT, hnB⟩, hnA⟩
      exact ⟨hnT, Nat.lt_of_not_ge (fun h => hnA ⟨hnT, h⟩), hnB⟩
  rw [hset, sum_sdiff_eq_sub]
  intro n hn
  obtain ⟨hnT, hnA⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnT, hnA.trans hAB⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve_product_window (Q : Finset ℕ) {D R N V : ℝ}
    (hD : 0 < D) (hR : 1 ≤ R)
    (hQD : ∀ q ∈ Q, D ≤ (q : ℝ)) (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (K A B : ℕ) (S T : Finset ℕ) (hSpos : ∀ m ∈ S, 0 < m)
    (hT : T ⊆ range (2 ^ K)) (a b : ℕ → ℂ) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hS : ∀ m ∈ S, (m : ℝ) ≤ N) (hcol : ∀ n ∈ range (2 ^ K), (n : ℝ) ≤ V) :
    (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
      ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n => A < m * n ∧ m * n ≤ B),
        a m * b n * χ ((m * n : ℕ) : ZMod q)‖) ≤
      2 * (K + 1 : ℝ) * ((6 + 8 * Real.pi) / D) *
        Real.sqrt ((N + R ^ 2) * (V + R ^ 2) *
          (∑ m ∈ S, ‖a m‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) := by
  by_cases hAB : A ≤ B
  · have hdiff (q : ℕ) (χ : DirichletCharacter ℂ q) :
        (∑ m ∈ S, ∑ n ∈ T.filter (fun n => A < m * n ∧ m * n ≤ B),
          a m * b n * χ ((m * n : ℕ) : ZMod q)) =
        (∑ m ∈ S, ∑ n ∈ T.filter (fun n => m * n ≤ B),
          a m * b n * χ ((m * n : ℕ) : ZMod q)) -
        (∑ m ∈ S, ∑ n ∈ T.filter (fun n => m * n ≤ A),
          a m * b n * χ ((m * n : ℕ) : ZMod q)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro m hm
      exact sum_product_window_eq_sub A B hAB T m _
    have htri :
        (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
          ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n => A < m * n ∧ m * n ≤ B),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖) ≤
        (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
          ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n => m * n ≤ B),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖) +
        (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
          ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n => m * n ≤ A),
            a m * b n * χ ((m * n : ℕ) : ZMod q)‖) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      rw [← mul_add, ← sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ hχ
      rw [hdiff]
      exact norm_sub_le _ _
    have hB := multiplicative_large_sieve_product_upper Q hD hR hQD hQR
      K B S T hSpos hT a b hN hV hS hcol
    have hA := multiplicative_large_sieve_product_upper Q hD hR hQD hQR
      K A S T hSpos hT a b hN hV hS hcol
    have h := htri.trans (add_le_add hB hA)
    nlinarith only [h]
  · have hempty (m : ℕ) : T.filter (fun n => A < m * n ∧ m * n ≤ B) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn
      omega
    simp only [hempty, sum_empty, sum_const_zero, norm_zero, mul_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve_product_window_real (Q : Finset ℕ) {D R N V A B : ℝ}
    (hD : 0 < D) (hR : 1 ≤ R)
    (hQD : ∀ q ∈ Q, D ≤ (q : ℝ)) (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (K : ℕ) (S T : Finset ℕ) (hSpos : ∀ m ∈ S, 0 < m)
    (hT : T ⊆ range (2 ^ K)) (a b : ℕ → ℂ) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hS : ∀ m ∈ S, (m : ℝ) ≤ N) (hcol : ∀ n ∈ range (2 ^ K), (n : ℝ) ≤ V) :
    (∑ q ∈ Q, 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q,
      ‖∑ m ∈ S, ∑ n ∈ T.filter (fun n : ℕ => A < (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ B),
        a m * b n * χ ((m * n : ℕ) : ZMod q)‖) ≤
      2 * (K + 1 : ℝ) * ((6 + 8 * Real.pi) / D) *
        Real.sqrt ((N + R ^ 2) * (V + R ^ 2) *
          (∑ m ∈ S, ‖a m‖ ^ 2) * ∑ n ∈ T, ‖b n‖ ^ 2) := by
  have h := multiplicative_large_sieve_product_window Q hD hR hQD hQR
    K ⌊A⌋₊ ⌊B⌋₊ S T hSpos hT a b hN hV hS hcol
  simpa only [Nat.floor_lt hA, Nat.le_floor_iff hB, Nat.cast_mul] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullObservedRow (before after : Fin N → Finset (Fin J)) : Option (I ⊕ K) →
    (PhysicalMarkObservation P ell C →
      FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) →
    FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ :=
  fullMixedObservedRow (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    (fun j H x e => physicalFullGlobalEdgePhase (C j) (k j) H (ω j)
      (fun g p => β g p / V g) ρ V x e) ω (fun g p => β g p / V g) retention ρ V
      (physicalFullEventObservation C k before after)
end Physical
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitiveCharacterBlockNorm_dyadic_moduli (Q : Finset ℕ)
    (V : (q : ℕ) → DirichletCharacter ℂ q → ℂ) :
    primitiveCharacterBlockNorm Q V =
      ∑ k ∈ dyadicNatIndices Q, primitiveCharacterBlockNorm (dyadicNatBucket Q k) V := by
  exact (sum_dyadicNatBuckets Q
    (fun q => 1 / (q.totient : ℝ) * ∑ χ ∈ primitiveCharacters q, ‖V q χ‖)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitiveCharacterBlockNorm_le_dyadic_blocks (Q S T : Finset ℕ)
    (F : ℕ → ℕ → (q : ℕ) → DirichletCharacter ℂ q → ℂ) {B : ℝ}
    (hblock : ∀ k ∈ dyadicNatIndices Q, ∀ i ∈ dyadicNatIndices S,
      ∀ j ∈ dyadicNatIndices T,
      primitiveCharacterBlockNorm (dyadicNatBucket Q k)
        (∑ m ∈ dyadicNatBucket S i, ∑ n ∈ dyadicNatBucket T j, F m n) ≤ B) :
    primitiveCharacterBlockNorm Q (∑ m ∈ S, ∑ n ∈ T, F m n) ≤
      ((dyadicNatIndices Q).card : ℝ) * (dyadicNatIndices S).card *
        (dyadicNatIndices T).card * B := by
  rw [primitiveCharacterBlockNorm_dyadic_moduli]
  calc
    _ ≤ ∑ k ∈ dyadicNatIndices Q, ∑ i ∈ dyadicNatIndices S,
        ∑ j ∈ dyadicNatIndices T, B := by
      apply sum_le_sum
      intro k hk
      rw [← sum_dyadicNatBuckets_bilinear S T F]
      apply (subadditive_finset_sum_le _
        (primitiveCharacterBlockNorm_zero _) (primitiveCharacterBlockNorm_add_le _) _ _).trans
      apply sum_le_sum
      intro i hi
      apply (subadditive_finset_sum_le _
        (primitiveCharacterBlockNorm_zero _) (primitiveCharacterBlockNorm_add_le _) _ _).trans
      exact sum_le_sum (fun j hj => hblock k hk i hi j hj)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complementary_conductor_sum_le_character_blockNorm {Ω : Type*}
    (Q : Finset ℕ) (h : ℕ) (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ)
    (V : (q : ℕ) → DirichletCharacter ℂ q → ℂ)
    (hV : ∀ f ∈ Q, ∀ χ : DirichletCharacter ℂ f,
      (∑ t ∈ T.filter (fun t => (value t).Coprime h), μ t * χ (value t : ZMod f)) = V f χ) :
    (∑ f ∈ Q, complementaryConductorNormTerm f h T μ value / (f.totient : ℝ)) ≤
      primitiveCharacterBlockNorm Q V := by
  classical
  unfold primitiveCharacterBlockNorm
  apply sum_le_sum
  intro f hf
  rw [div_eq_mul_inv, mul_comm, one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold complementaryConductorNormTerm
  calc
    _ = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
        (fun χ => χ.IsPrimitive ∧ χ ≠ 1), ‖V f χ‖ := by
      apply sum_congr rfl
      intro χ hχ
      rw [hV f hf χ]
    _ ≤ ∑ χ ∈ primitiveCharacters f, ‖V f χ‖ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun χ _ _ => norm_nonneg _)
      intro χ hχ
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hχ).2.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_large_mass_le_uniform_complementary (c L q : ℝ)
    (r jStar N R : ℕ) {X Y : ℝ} (hX : 1 ≤ X) (hNX : (N : ℝ) ≤ X)
    (hY : 0 ≤ Y)
    (hbound : ∀ h ∈ (Icc 1 N).filter Squarefree,
      (∑ f ∈ Icc (max 2 (R + 1)) (N / h),
        complementaryConductorNormTerm f h (arithmeticProductWindow 1 (Real.exp L))
          (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
            (f.totient : ℝ)) ≤ Y) :
    candidateLargePrimitiveTypeIMass c L q r jStar N R ≤
      ((2 * primeEulerProductUpperConstant) * Real.log (2 * X)) * Y := by
  apply (candidate_large_primitive_mass_le_complementary c L q r jStar N R).trans
  calc
    _ ≤ ∑ h ∈ (Icc 1 N).filter Squarefree, (1 / (h.totient : ℝ)) * Y := by
      apply sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (hbound h hh) (by positivity)
    _ = (∑ h ∈ (Icc 1 N).filter Squarefree, 1 / (h.totient : ℝ)) * Y :=
      (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (totient_sieve_squarefree_mass_le_log N hX hNX) hY
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_admissible_component_slice_error_le {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, ∑ x, μ i x = 1)
    (active U V S T A B : Finset I) (hU : U ⊆ active) (hV : V ⊆ active) (hUV : Disjoint U V)
    (hA : A ⊆ U \ S) (hB : B ⊆ V \ T)
    (KA : (∀ i : A, X i.1) → (∀ i : A, X i.1) → ℂ)
    (KB : (∀ i : B, X i.1) → (∀ i : B, X i.1) → ℂ)
    (phase : (∀ i : ↥(active \ (A ∪ B)), X i.1) →
      (∀ i : A, X i.1) → (∀ i : B, X i.1) → ℂ)
    (f g : (∀ i, X i) → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hfree : ∀ c, ∀ (u : (∀ i : A, X i.1) → ℂ) (v : (∀ i : B, X i.1) → ℂ),
      ‖finiteTwoKernelPairingError
        (finiteProductWeight (fun i : A => μ i.1)) (finiteProductWeight (fun i : B => μ i.1))
        KA KB (phase c) u v‖ ≤
      ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun i : A => μ i.1)) u) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun i : B => μ i.1)) v)) :
    ‖cleanRawPairing (finiteProductWeight μ)
        (fun x => phase (finiteCoordinateRestrict (active \ (A ∪ B)) x)
          (finiteCoordinateRestrict A x) (finiteCoordinateRestrict B x))
        (finiteCoordinateComponent μ S U.toList (finiteCoordinateComponent μ ∅ activeᶜ.toList f))
        (finiteCoordinateComponent μ T V.toList (finiteCoordinateComponent μ ∅ activeᶜ.toList g)) -
      cleanKernelPairing (finiteProductWeight μ)
        (finiteAsymmetricKernel μ (active \ (A ∪ B)) A B (fun c a b => finiteTwoKernelAverage
          (finiteProductWeight (fun i : A => μ i.1)) (finiteProductWeight (fun i : B => μ i.1))
          KA KB a b (phase c)))
        (finiteCoordinateComponent μ S U.toList (finiteCoordinateComponent μ ∅ activeᶜ.toList f))
        (finiteCoordinateComponent μ T V.toList (finiteCoordinateComponent μ ∅ activeᶜ.toList g))‖ ≤
      ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
        (finiteCoordinateComponent μ S U.toList (finiteCoordinateComponent μ ∅ activeᶜ.toList f))) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ)
          (finiteCoordinateComponent μ T V.toList (finiteCoordinateComponent μ ∅ activeᶜ.toList g))) := by
  have hAU : A ⊆ U := fun i hi => (mem_sdiff.mp (hA hi)).1
  have hBV : B ⊆ V := fun i hi => (mem_sdiff.mp (hB hi)).1
  have hAa : A ⊆ active := hAU.trans hU
  have hBa : B ⊆ active := hBV.trans hV
  have hAB : Disjoint A B := hUV.mono hAU hBV
  obtain ⟨hsA, hsB, hsT, _, hAT, hBT, hc⟩ := finite_active_four_partition active A B hAa hBa hAB
  obtain ⟨F, hF⟩ := finite_four_component_factors_shared_b μ hmass
    (active \ (A ∪ B)) A B activeᶜ hsA hsB hsT hAB hAT hBT hc U S hA f
  obtain ⟨G, hG⟩ := finite_four_component_factors_shared_a μ hmass
    (active \ (A ∪ B)) A B activeᶜ hsA hsB hsT hAB hAT hBT hc V T hB g
  apply finite_four_asymmetric_pairing_error_le μ hμ hmass
    (active \ (A ∪ B)) A B activeᶜ hsA hsB hsT hAB hAT hBT hc KA KB phase _ _ F G hF hG ε hε
  intro c
  simpa only [finiteWeightedEnergy, Complex.norm_conj] using
    hfree c (G c) (fun b => (starRingEnd ℂ) (F c b))
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_shifted_prime_supply {c q δ : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsmall : (6 / 5 : ℝ) * c ≤ δ) (C : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (S : Finset ℕ),
      S ⊆ arithmeticProductWindow 1 (Real.exp L) →
      (∀ u ∈ S, (2 * u + 1).Prime) →
      Real.exp L * L ^ (-C) ≤ (∑ u ∈ S, candidateCoefficient c L q r jStar u) →
      ∃ P : Finset ℕ,
        P ⊆ primeBand (2 * Real.exp L) (33 * Real.exp L) ∧
        Real.exp ((1 - σ) * L) ≤ (P.card : ℝ) ∧
        ∀ p ∈ P, ∀ t : ℕ, t.Prime → t ∣ p - 1 → (t : ℝ) ≤ Real.exp (δ * L) := by
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hsmall
  have hlarge : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ Real.exp (δ * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ)).eventually_ge_atTop 2
  filter_upwards [eventually_candidate_subset_card_lower hc hr hq0 hq1 C hσ,
    eventually_candidate_coefficient_primeFactors_range hc hsmall,
    hlarge, eventually_ge_atTop (0 : ℝ)] with L hcard hsmooth htwo hL
  intro jStar S hS hprime hmass
  let T := S.filter (fun u => candidateCoefficient c L q r jStar u ≠ 0)
  have hTS : T ⊆ S := filter_subset _ _
  have hTmass : (∑ u ∈ T, candidateCoefficient c L q r jStar u) =
      ∑ u ∈ S, candidateCoefficient c L q r jStar u := sum_filter_ne_zero _
  have hTcard := hcard jStar T (hTS.trans hS) (by rwa [hTmass])
  let P := T.image (fun u => 2 * u + 1)
  have hPcard : P.card = T.card := by
    apply card_image_of_injective
    intro u v huv
    change 2 * u + 1 = 2 * v + 1 at huv
    omega
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨hlo, hhi⟩ := (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp (hS (hTS hu))
    simp only [one_mul] at hlo hhi
    have he : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
    apply (mem_primeBand_iff (by positivity) (by positivity) _).mpr
    refine ⟨hprime u (hTS hu), ?_, ?_⟩ <;> push_cast <;> nlinarith
  · simpa only [hPcard] using hTcard
  · intro p hp t ht hdiv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    have hdiv' : t ∣ 2 * u := by simpa only [Nat.add_sub_cancel] using hdiv
    rcases ht.dvd_mul.mp hdiv' with ht2 | htu
    · have ht_eq : t = 2 := (Nat.dvd_prime Nat.prime_two).mp ht2 |>.resolve_left ht.ne_one
      simpa only [ht_eq, Nat.cast_ofNat] using htwo
    · have hu0 : u ≠ 0 := by
        have hw := (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp (hS (hTS hu))
        intro hz
        simp only [hz, Nat.cast_zero, mul_zero] at hw
        linarith [Real.exp_pos L]
      exact (hsmooth q r jStar u (mem_filter.mp hu).2 t
        (Nat.mem_primeFactors.mpr ⟨ht, htu, hu0⟩)).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateShiftedPrimeMassSupply : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∃ (c q C : ℝ) (r jStar : ℕ),
      0 < c ∧ 0 < r ∧ 0 ≤ q ∧ q < 1 ∧ (6 / 5 : ℝ) * c ≤ δ ∧
      ∀ᶠ L : ℝ in atTop, ∃ S : Finset ℕ,
        S ⊆ arithmeticProductWindow 1 (Real.exp L) ∧
        (∀ u ∈ S, (2 * u + 1).Prime) ∧
        Real.exp L * L ^ (-C) ≤ (∑ u ∈ S, candidateCoefficient c L q r jStar u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_smooth_supply_of_candidate_prime_mass (hM : CandidateShiftedPrimeMassSupply) :
    WideSmoothShiftedPrimeSupply := by
  apply wide_smooth_supply_of_exponential_scale
  intro δ hδ hδsmall σ hσ
  obtain ⟨c, q, C, r, jStar, hc, hr, hq0, hq1, hsmall, hmass⟩ := hM δ hδ hδsmall
  filter_upwards [hmass,
    eventually_candidate_shifted_prime_supply hc hr hq0 hq1 hsmall C hσ]
    with L hS hshift
  obtain ⟨S, hS, hprime, hmass⟩ := hS
  exact hshift jStar S hS hprime hmass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_prime_mass_and_zero_free
    (hM : CandidateShiftedPrimeMassSupply) (hZ : PrimitiveZeroFreeHalfPlane) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_wide_smooth_primes_and_zero_free (wide_smooth_supply_of_candidate_prime_mass hM) hZ
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
end
