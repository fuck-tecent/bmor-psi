import Conjectures.Erdos.P1017.Final06

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- HypergraphNibbleRpowRound
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prospectiveDegree_exceptional_mean_rpow_bounds (H : Finset (Finset V))
    (U W : Finset V) (p L D c : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p < 1) (hc : 0 ≤ c)
    (hsupport : ∀ e ∈ H, e ⊆ U) (huniform : ∀ e ∈ H, e.card = r)
    (hdegree : ∀ u ∈ U, u ∉ W → L ≤ (degree H u : ℝ) ∧ (degree H u : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) (v : V) :
    (degree (removeVertices H W) v : ℝ) * ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * D)) ≤
        (∑ X, CliqueSampling.weight (fun _ => p) X * prospectiveDegree H X v) ∧
      (∑ X, CliqueSampling.weight (fun _ => p) X * prospectiveDegree H X v) ≤
        (degree (removeVertices H W) v : ℝ) *
          ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c)) +
          ((degree H v : ℝ) - degree (removeVertices H W) v) := by
  classical
  let P := H.filter (fun e => v ∈ e)
  let Q := (removeVertices H W).filter (fun e => v ∈ e)
  let f (e : Finset V) : ℝ := (1 - p) ^ (blockers H v e).card
  have hsub : Q ⊆ P := by
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
      (Finset.mem_filter.mp he).2⟩
  have hbound (e : Finset V) (he : e ∈ Q) :
      (1 - p) ^ (((r - 1 : ℕ) : ℝ) * D) ≤ f e ∧
      f e ≤ (1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c) := by
    obtain ⟨heR, hev⟩ := Finset.mem_filter.mp he
    obtain ⟨heH, heW⟩ := Finset.mem_filter.mp heR
    apply edge_exposure_rpow_bounds H v e p L D c r hp hp1 hc hev (huniform e heH) _ hcodegree
    intro u hu
    have hue := (Finset.mem_erase.mp hu).2
    exact hdegree u (hsupport e heH hue) (fun huW => Finset.disjoint_left.mp heW hue huW)
  have hnonneg (e : Finset V) : 0 ≤ f e := pow_nonneg (sub_nonneg.mpr hp1.le) _
  have hone (e : Finset V) : f e ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith)
  have hsplit : (∑ e ∈ P, f e) = (∑ e ∈ Q, f e) + ∑ e ∈ P \ Q, f e := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hsub]
  have hlow : (Q.card : ℝ) * ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * D)) ≤ ∑ e ∈ Q, f e := by
    calc
      _ = ∑ e ∈ Q, ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * D)) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun e he => (hbound e he).1)
  have hhigh : (∑ e ∈ Q, f e) ≤ (Q.card : ℝ) *
      ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c)) := by
    calc
      _ ≤ ∑ e ∈ Q, ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c)) := Finset.sum_le_sum (fun e he => (hbound e he).2)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hrestlo : 0 ≤ ∑ e ∈ P \ Q, f e := Finset.sum_nonneg (fun e _ => hnonneg e)
  have hresthi : (∑ e ∈ P \ Q, f e) ≤ (P.card : ℝ) - Q.card := by
    calc
      _ ≤ ∑ e ∈ P \ Q, (1 : ℝ) := Finset.sum_le_sum (fun e _ => hone e)
      _ = _ := by simp [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [prospectiveDegree_expectation, ← Finset.sum_filter]
  change (Q.card : ℝ) * _ ≤ (∑ e ∈ P, f e) ∧ (∑ e ∈ P, f e) ≤ (Q.card : ℝ) * _ + ((P.card : ℝ) - Q.card)
  constructor <;> linarith
theorem residual_regular_rpow_outside (H : Finset (Finset V)) (X : Finset V → Bool)
    (U W : Finset V) (p L D c t a : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p < 1) (hc : 0 ≤ c)
    (hsupport : ∀ e ∈ H, e ⊆ U) (huniform : ∀ e ∈ H, e.card = r)
    (hdegree : ∀ u ∈ U, u ∉ W → L ≤ (degree H u : ℝ) ∧ (degree H u : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) :
    ∀ v ∈ survivors H X U, v ∉ nextExceptions H X U W p t a →
      (L - a) * ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * D)) - t ≤ (degree (residual H X) v : ℝ) ∧
        (degree (residual H X) v : ℝ) ≤
          D * ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c)) + a + t := by
  have hlo : 0 ≤ (1 - p) ^ (((r - 1 : ℕ) : ℝ) * D) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hhi : 0 ≤ (1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c) :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  classical
  intro v hv hex
  have hnot : v ∉ W ∧ v ∉ damaged H W a ∧ v ∉ badDegrees H X p t := by
    simpa only [nextExceptions, Finset.mem_inter, hv, true_and, Finset.mem_union, not_or, and_assoc] using hex
  have hprior := hdegree v (Finset.mem_filter.mp hv).1 hnot.1
  have hloss : (degree H v : ℝ) - degree (removeVertices H W) v < a := by
    by_contra h
    exact hnot.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩)
  have hmean := prospectiveDegree_exceptional_mean_rpow_bounds H U W p L D c r hp hp1 hc
    hsupport huniform hdegree hcodegree v
  have hconcentration : |prospectiveDegree H X v -
      ∑ Y, CliqueSampling.weight (fun _ => p) Y * prospectiveDegree H Y v| < t := by
    rw [prospectiveDegree_expectation, ← Finset.sum_filter]
    by_contra h
    exact hnot.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩)
  have hactual : (degree (residual H X) v : ℝ) = prospectiveDegree H X v := by
    rw [residual_degree_eq_survival_mul]
    have hsurvive : untouched H X {v} = 1 := by
      unfold untouched
      split_ifs with h
      · rfl
      · exact (h (Finset.mem_filter.mp hv).2).elim
    rw [hsurvive, one_mul]
  have hgoodlo : L - a ≤ (degree (removeVertices H W) v : ℝ) := by linarith
  have hgoodhi : (degree (removeVertices H W) v : ℝ) ≤ D := by
    have hmono : (degree (removeVertices H W) v : ℝ) ≤ degree H v := by
      exact_mod_cast removeVertices_degree_le H W v
    exact hmono.trans hprior.2
  have hmullo := mul_le_mul_of_nonneg_right hgoodlo hlo
  have hmulhi := mul_le_mul_of_nonneg_right hgoodhi hhi
  have habs := abs_lt.mp hconcentration
  rw [hactual]
  constructor <;> linarith
omit [Fintype V] in
theorem active_survivor_mean_rpow_upper (H : Finset (Finset V)) (U W : Finset V)
    (p L : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hlower : ∀ v ∈ U, v ∉ W → L ≤ (degree H v : ℝ)) :
    (∑ v ∈ U, (1 - p) ^ degree H v) ≤ U.card * (1 - p) ^ L + W.card := by
  classical
  have hfactor : 0 ≤ (1 - p) ^ L := (Real.rpow_pos_of_pos (by linarith) _).le
  have hterm (v : V) (hv : v ∈ U) :
      (1 - p) ^ degree H v ≤ (1 - p) ^ L + (if v ∈ W then 1 else 0) := by
    by_cases hW : v ∈ W
    · simp only [hW, ↓reduceIte]
      have hpow : (1 - p) ^ degree H v ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    · simp only [hW, ↓reduceIte, add_zero]
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (hlower v hv hW)
  have hcount : (∑ v ∈ U, if v ∈ W then (1 : ℝ) else 0) ≤ W.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simpa using (show ((U ∩ W).card : ℝ) ≤ W.card from by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith
theorem exists_regular_rpow_round (H : Finset (Finset V)) (U W : Finset V)
    (p L D M c t s A B a : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (ht : 0 < t) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hsupport : ∀ e ∈ H, e ⊆ U) (huniform : ∀ e ∈ H, e.card = r)
    (hdegree : ∀ v, (degree H v : ℝ) ≤ M)
    (hregular : ∀ v ∈ U, v ∉ W → L ≤ (degree H v : ℝ) ∧ (degree H v : ℝ) ≤ D)
    (hcodegree : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ c)
    (hbudget : p * Fintype.card V * (M + Fintype.card V * c) / s ^ 2 +
      (p * (r * c) * (r * M) * M * Fintype.card V / t ^ 2) / B +
      (p ^ 2 * r ^ 2 * M * H.card) / A < 1) :
    ∃ X : Finset V → Bool,
      ((survivors H X U).card : ℝ) < U.card * ((1 - p) ^ L) + W.card + s ∧
      ((nextExceptions H X U W p t a).card : ℝ) < W.card + r * M * W.card / a + B ∧
      ((wasted H X U).card : ℝ) < A ∧
      (∀ e ∈ residual H X, e ⊆ survivors H X U) ∧
      (retained H X : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ v ∈ survivors H X U, v ∉ nextExceptions H X U W p t a →
        (L - a) * ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * D)) - t ≤ (degree (residual H X) v : ℝ) ∧
          (degree (residual H X) v : ℝ) ≤
            D * ((1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c)) + a + t) := by
  obtain ⟨X, hlive, hbad, hwaste⟩ := exists_good_round H p M c t s A B r hp hp1.le hM hc
    ht hs hA hB huniform hdegree hcodegree hbudget
  have hlive' : |((survivors H X U).card : ℝ) - ∑ v ∈ U, (1 - p) ^ degree H v| < s := by
    rw [survivorCount_active H X U hsupport, survivor_mean_active H p U hsupport] at hlive
    convert hlive using 1
    congr 1
    ring
  have hmean := active_survivor_mean_rpow_upper H U W p L hp hp1
    (fun v hv hvW => (hregular v hv hvW).1)
  have hexceptions := nextExceptions_card_bound H X U W p t a M r ha huniform hdegree
  have hwaste_subset : wasted H X U ⊆ wasted H X Finset.univ := by
    intro v hv
    obtain ⟨hvU, hvnot⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hvnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hvU, (Finset.mem_filter.mp h).2⟩))
    · exact hvnot (Finset.mem_union_right _ h)
  have hwaste_le : ((wasted H X U).card : ℝ) ≤ (wasted H X Finset.univ).card := by
    exact_mod_cast Finset.card_le_card hwaste_subset
  refine ⟨X, ?_, ?_, hwaste_le.trans_lt hwaste,
    residual_supported_on_survivors H X U hsupport, retained_pairwise_disjoint H X, ?_⟩
  · have h := (abs_lt.mp hlive').2
    linarith
  · linarith
  · exact residual_regular_rpow_outside H X U W p L D c t a r hp hp1 hc hsupport huniform
      hregular hcodegree
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleBudget
section
noncomputable section
namespace Erdos1017.HypergraphNibble
theorem normalized_round_budget (P C ε D N E : ℝ) (r T : ℕ)
    (hP : 0 < P) (hC : 0 < C) (hε : 0 < ε) (hD : 0 < D) (hN : 0 < N) (hr : 0 < r)
    (hE : E ≤ C * D * N)
    (hsmall : P * ε ^ (2 * T + 4) + P * (r : ℝ) ^ 2 * C ^ 2 * ε ^ (T + 2) < 1 / 4)
    (hlarge : P * C / (ε ^ 2 * N) < 1 / 4) :
    (P / D) * N * (C * D + N * (ε ^ (2 * T + 6) * D)) / (ε * N) ^ 2 +
      ((P / D) * (r * (ε ^ (2 * T + 6) * D)) * (r * (C * D)) * (C * D) * N /
        (ε * D) ^ 2) / (ε ^ (T + 2) * N) +
      ((P / D) ^ 2 * r ^ 2 * (C * D) * E) / (4 * P ^ 2 * r ^ 2 * C ^ 2 * N) < 1 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hpow1 : ε ^ (2 * T + 6) = ε ^ (2 * T + 4) * ε ^ 2 := by
    rw [← pow_add]
  have hpow2 : ε ^ (2 * T + 6) = ε ^ (T + 2) * ε ^ (T + 2) * ε ^ 2 := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hfirst : (P / D) * N * (C * D + N * (ε ^ (2 * T + 6) * D)) / (ε * N) ^ 2 =
      P * C / (ε ^ 2 * N) + P * ε ^ (2 * T + 4) := by
    rw [hpow1]
    field_simp
  have hsecond : ((P / D) * (r * (ε ^ (2 * T + 6) * D)) * (r * (C * D)) * (C * D) * N /
      (ε * D) ^ 2) / (ε ^ (T + 2) * N) = P * (r : ℝ) ^ 2 * C ^ 2 * ε ^ (T + 2) := by
    rw [hpow2]
    field_simp
  have hthird : ((P / D) ^ 2 * r ^ 2 * (C * D) * E) / (4 * P ^ 2 * r ^ 2 * C ^ 2 * N) =
      E / (4 * C * D * N) := by
    field_simp
  rw [hfirst, hsecond, hthird]
  have hlast : E / (4 * C * D * N) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleNormalizedStep
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem exists_normalized_round (H : Finset (Finset V)) (U W : Finset V)
    (r T i : ℕ) (θ C ε D : ℝ) (hr : 0 < r) (hi : i < T)
    (hθ : 0 < θ) (hC : 0 < C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 < D)
    (hN : 0 < Fintype.card V)
    (hprob : (θ / idealDegree r θ i) / D < 1)
    (hsmall : smallErrorBudget r T θ C ε i < 1 / 4)
    (hlarge : (θ / idealDegree r θ i) * C / (ε ^ 2 * Fintype.card V) < 1 / 4)
    (hsupport : ∀ e ∈ H, e ⊆ U) (huniform : ∀ e ∈ H, e.card = r)
    (hmax : ∀ v, (degree H v : ℝ) ≤ C * D)
    (hcodegree : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ ε ^ (2 * T + 6) * D)
    (hregular : ∀ v ∈ U, v ∉ W →
      (degreeEnvelopes r T θ ε D i).1 * D ≤ (degree H v : ℝ) ∧
        (degree H v : ℝ) ≤ (degreeEnvelopes r T θ ε D i).2 * D)
    (hactive : (U.card : ℝ) ≤ activeEnvelope r T θ (r * C) ε D i * Fintype.card V)
    (hexceptions : (W.card : ℝ) ≤ (r * C + 2) ^ i * ε ^ (T + 2 - i) * Fintype.card V) :
    ∃ X : Finset V → Bool,
      ((survivors H X U).card : ℝ) ≤ activeEnvelope r T θ (r * C) ε D (i + 1) * Fintype.card V ∧
      ((nextExceptions H X U W ((θ / idealDegree r θ i) / D) (ε * D) (ε * D)).card : ℝ) ≤
        (r * C + 2) ^ (i + 1) * ε ^ (T + 2 - (i + 1)) * Fintype.card V ∧
      ((wasted H X U).card : ℝ) <
        4 * (θ / idealDegree r θ i) ^ 2 * r ^ 2 * C ^ 2 * Fintype.card V ∧
      (∀ v ∈ survivors H X U,
        v ∉ nextExceptions H X U W ((θ / idealDegree r θ i) / D) (ε * D) (ε * D) →
          (degreeEnvelopes r T θ ε D (i + 1)).1 * D ≤ (degree (residual H X) v : ℝ) ∧
            (degree (residual H X) v : ℝ) ≤ (degreeEnvelopes r T θ ε D (i + 1)).2 * D) := by
  classical
  let N : ℝ := Fintype.card V
  let P := θ / idealDegree r θ i
  let l := (degreeEnvelopes r T θ ε D i).1
  let d := (degreeEnvelopes r T θ ε D i).2
  have hNR : 0 < N := by dsimp [N]; exact_mod_cast hN
  have hP : 0 < P := div_pos hθ (Real.exp_pos _)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hE : (H.card : ℝ) ≤ C * D * N := by
    have hsum : (r : ℝ) * H.card = ∑ v : V, (degree H v : ℝ) := by
      exact_mod_cast (sum_degrees H r huniform).symm
    have hb : (∑ v : V, (degree H v : ℝ)) ≤ N * (C * D) := by
      calc
        _ ≤ ∑ _v : V, C * D := Finset.sum_le_sum (fun v _ => hmax v)
        _ = _ := by simp [N]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hmul := mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card)
    rw [hsum] at hmul
    nlinarith
  have hbudget := normalized_round_budget P C ε D N H.card r T hP hC hε hD hNR hr hE hsmall hlarge
  obtain ⟨X, hlive, hbad, hwaste, _, _, hreg⟩ := exists_regular_rpow_round H U W
    (P / D) (l * D) (d * D) (C * D) (ε ^ (2 * T + 6) * D) (ε * D) (ε * N)
    (4 * P ^ 2 * r ^ 2 * C ^ 2 * N) (ε ^ (T + 2) * N) (ε * D) r
    (div_pos hP hD).le hprob (mul_pos hC hD).le (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hsupport huniform hmax hregular hcodegree hbudget
  refine ⟨X, ?_, ?_, hwaste, ?_⟩
  · have hfactor : 0 ≤ (1 - P / D) ^ (l * D) := (Real.rpow_pos_of_pos (by linarith [hprob]) _).le
    have hmul := mul_le_mul_of_nonneg_right hactive hfactor
    have hnext : activeEnvelope r T θ (r * C) ε D (i + 1) * N =
        (activeEnvelope r T θ (r * C) ε D i * N) * (1 - P / D) ^ (l * D) +
          ((r * C + 2) ^ i * ε ^ (T + 2 - i) * N) + ε * N := by
      simp only [activeEnvelope]
      dsimp [P, l]
      rw [mul_comm (degreeEnvelopes r T θ ε D i).1 D]
      ring
    rw [hnext]
    linarith
  · have hcoef : 0 ≤ 1 + (r : ℝ) * C / ε := by positivity
    have hmul := mul_le_mul_of_nonneg_right hexceptions hcoef
    have hstep := mul_le_mul_of_nonneg_right
      (exception_envelope_step ε (r * C) T i hε hε1 (by positivity) hi) hNR.le
    have hcancel : (r : ℝ) * (C * D) * W.card / (ε * D) = (W.card : ℝ) * (r * C / ε) := by field_simp
    rw [hcancel] at hbad
    nlinarith
  · intro v hv hvW
    have h := hreg v hv hvW
    have hloeq : (l * D - ε * D) * (1 - P / D) ^ (((r - 1 : ℕ) : ℝ) * (d * D)) - ε * D =
        (degreeEnvelopes r T θ ε D (i + 1)).1 * D := by
      simp only [degreeEnvelopes]
      dsimp [l, d, P]
      have he : ((r - 1 : ℕ) : ℝ) * ((degreeEnvelopes r T θ ε D i).2 * D) =
          D * (((r - 1 : ℕ) : ℝ) * (degreeEnvelopes r T θ ε D i).2) := by ring
      rw [he]
      ring
    have hhieq : d * D * (1 - P / D) ^
        (((r - 1 : ℕ) : ℝ) * (l * D - ε ^ (2 * T + 6) * D) -
          ((r - 1 : ℕ) : ℝ) ^ 2 * (ε ^ (2 * T + 6) * D)) + ε * D + ε * D =
        (degreeEnvelopes r T θ ε D (i + 1)).2 * D := by
      simp only [degreeEnvelopes]
      dsimp [l, d, P]
      have he : ((r - 1 : ℕ) : ℝ) * ((degreeEnvelopes r T θ ε D i).1 * D - ε ^ (2 * T + 6) * D) -
          ((r - 1 : ℕ) : ℝ) ^ 2 * (ε ^ (2 * T + 6) * D) =
          D * (((r - 1 : ℕ) : ℝ) * ((degreeEnvelopes r T θ ε D i).1 - ε ^ (2 * T + 6)) -
            ((r - 1 : ℕ) : ℝ) ^ 2 * ε ^ (2 * T + 6)) := by ring
      rw [he]
      ring
    rw [hloeq, hhieq] at h
    exact h
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleRun
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def residualRounds (H : Finset (Finset V)) : List (Finset V → Bool) → Finset (Finset V)
  | [] => H
  | X :: xs => residualRounds (residual H X) xs
theorem residualRounds_subset (H : Finset (Finset V)) (xs : List (Finset V → Bool)) :
    residualRounds H xs ⊆ H := by
  induction xs generalizing H with
  | nil => exact Finset.Subset.refl _
  | cons X xs ih => exact (ih (residual H X)).trans (Finset.filter_subset _ _)
theorem residualRounds_supported (H : Finset (Finset V)) (U : Finset V)
    (xs : List (Finset V → Bool)) (hsupport : ∀ e ∈ H, e ⊆ U) :
    ∀ e ∈ residualRounds H xs, e ⊆ activeRounds H U xs := by
  induction xs generalizing H U with
  | nil => exact hsupport
  | cons X xs ih =>
    exact ih (residual H X) (survivors H X U)
      (residual_supported_on_survivors H X U hsupport)
theorem residualRounds_append (H : Finset (Finset V)) (xs : List (Finset V → Bool)) (X : Finset V → Bool) :
    residualRounds H (xs ++ [X]) = residual (residualRounds H xs) X := by
  induction xs generalizing H with
  | nil => rfl
  | cons Y xs ih => exact ih (residual H Y)
theorem activeRounds_append (H : Finset (Finset V)) (U : Finset V)
    (xs : List (Finset V → Bool)) (X : Finset V → Bool) :
    activeRounds H U (xs ++ [X]) = survivors (residualRounds H xs) X (activeRounds H U xs) := by
  induction xs generalizing H U with
  | nil => rfl
  | cons Y xs ih => exact ih (residual H Y) (survivors H Y U)
theorem wasteRounds_append (H : Finset (Finset V)) (U : Finset V)
    (xs : List (Finset V → Bool)) (X : Finset V → Bool) :
    wasteRounds H U (xs ++ [X]) = wasteRounds H U xs +
      (wasted (residualRounds H xs) X (activeRounds H U xs)).card := by
  induction xs generalizing H U with
  | nil => simp [wasteRounds, residualRounds, activeRounds]
  | cons Y xs ih => simp only [List.cons_append, wasteRounds, ih, residualRounds, activeRounds, Nat.add_assoc]
omit [Fintype V] in
private theorem degree_mono {H K : Finset (Finset V)} (h : K ⊆ H) (v : V) : degree K v ≤ degree H v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
omit [Fintype V] in
private theorem codegree_mono {H K : Finset (Finset V)} (h : K ⊆ H) (u v : V) : codegree K u v ≤ codegree H u v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
theorem exists_scheduled_rounds (H : Finset (Finset V)) (W : Finset V)
    (r T : ℕ) (θ C ε D : ℝ) (hr : 0 < r) (hθ : 0 < θ) (hC : 0 < C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 < D) (hN : 0 < Fintype.card V)
    (huniform : ∀ e ∈ H, e.card = r) (hmax : ∀ v, (degree H v : ℝ) ≤ C * D)
    (hcodegree : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ ε ^ (2 * T + 6) * D)
    (hregular : ∀ v, v ∉ W → (1 - ε ^ (2 * T + 6)) * D ≤ (degree H v : ℝ) ∧
      (degree H v : ℝ) ≤ (1 + ε ^ (2 * T + 6)) * D)
    (hW : (W.card : ℝ) ≤ ε ^ (2 * T + 6) * Fintype.card V)
    (hprob : ∀ i : Fin T, (θ / idealDegree r θ i) / D < 1)
    (hsmall : ∀ i : Fin T, smallErrorBudget r T θ C ε i < 1 / 4)
    (hlarge : ∀ i : Fin T, (θ / idealDegree r θ i) * C / (ε ^ 2 * Fintype.card V) < 1 / 4) :
    ∃ xs : List (Finset V → Bool), xs.length = T ∧
      ((activeRounds H Finset.univ xs).card : ℝ) ≤ activeEnvelope r T θ (r * C) ε D T * Fintype.card V ∧
      (wasteRounds H Finset.univ xs : ℝ) ≤
        (∑ i ∈ Finset.range T, 4 * (θ / idealDegree r θ i) ^ 2 * r ^ 2 * C ^ 2) * Fintype.card V := by
  classical
  have hNR : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hind : ∀ i ≤ T, ∃ (xs : List (Finset V → Bool)) (W' : Finset V), xs.length = i ∧
      (∀ v ∈ activeRounds H Finset.univ xs, v ∉ W' →
        (degreeEnvelopes r T θ ε D i).1 * D ≤ (degree (residualRounds H xs) v : ℝ) ∧
          (degree (residualRounds H xs) v : ℝ) ≤ (degreeEnvelopes r T θ ε D i).2 * D) ∧
      ((activeRounds H Finset.univ xs).card : ℝ) ≤ activeEnvelope r T θ (r * C) ε D i * Fintype.card V ∧
      (W'.card : ℝ) ≤ (r * C + 2) ^ i * ε ^ (T + 2 - i) * Fintype.card V ∧
      (wasteRounds H Finset.univ xs : ℝ) ≤
        (∑ j ∈ Finset.range i, 4 * (θ / idealDegree r θ j) ^ 2 * r ^ 2 * C ^ 2) * Fintype.card V := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨[], W, rfl, ?_, ?_, ?_, ?_⟩
      · simpa only [activeRounds, residualRounds, degreeEnvelopes] using (fun v (_ : v ∈ Finset.univ) => hregular v)
      · simp [activeRounds, activeEnvelope]
      · simpa using hW.trans (mul_le_mul_of_nonneg_right (initial_exception_envelope ε T hε.le hε1) hNR)
      · simp [wasteRounds]
    | succ i ih =>
      intro hi
      have hiT : i < T := by omega
      obtain ⟨xs, W', hlen, hreg, hact, hexc, hwaste⟩ := ih (by omega)
      have hsub := residualRounds_subset H xs
      have hmax' : ∀ v, (degree (residualRounds H xs) v : ℝ) ≤ C * D := by
        intro v
        have hmono : (degree (residualRounds H xs) v : ℝ) ≤ degree H v := by exact_mod_cast degree_mono hsub v
        exact hmono.trans (hmax v)
      have hcode' : ∀ u v, u ≠ v → (codegree (residualRounds H xs) u v : ℝ) ≤ ε ^ (2 * T + 6) * D := by
        intro u v huv
        have hmono : (codegree (residualRounds H xs) u v : ℝ) ≤ codegree H u v := by exact_mod_cast codegree_mono hsub u v
        exact hmono.trans (hcodegree u v huv)
      obtain ⟨X, hact', hexc', hwaste', hreg'⟩ := exists_normalized_round (residualRounds H xs)
        (activeRounds H Finset.univ xs) W' r T i θ C ε D hr hiT hθ hC hε hε1 hD hN
        (hprob ⟨i, hiT⟩) (hsmall ⟨i, hiT⟩) (hlarge ⟨i, hiT⟩)
        (residualRounds_supported H Finset.univ xs (fun _ _ => Finset.subset_univ _))
        (fun e he => huniform e (hsub he)) hmax' hcode' hreg hact hexc
      refine ⟨xs ++ [X], nextExceptions (residualRounds H xs) X (activeRounds H Finset.univ xs)
        W' ((θ / idealDegree r θ i) / D) (ε * D) (ε * D), by simp [hlen], ?_, ?_, hexc', ?_⟩
      · simpa only [residualRounds_append, activeRounds_append] using hreg'
      · simpa only [activeRounds_append] using hact'
      · rw [wasteRounds_append, Nat.cast_add, Finset.sum_range_succ, add_mul]
        exact add_le_add hwaste hwaste'.le
  obtain ⟨xs, _, hlen, _, hact, _, hwaste⟩ := hind T le_rfl
  exact ⟨xs, hlen, hact, hwaste⟩
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNearPerfectWithOrder
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
private theorem schedule_cost_identity (r : ℕ) (θ C : ℝ) (i : ℕ) :
    4 * (θ / idealDegree r θ i) ^ 2 * (r : ℝ) ^ 2 * C ^ 2 =
      4 * θ ^ 2 * (r : ℝ) ^ 2 * C ^ 2 * Real.exp (2 * ((r - 1 : ℕ) : ℝ) * θ * i) := by
  have hpow : (θ / idealDegree r θ i) ^ 2 =
      θ ^ 2 * Real.exp (2 * ((r - 1 : ℕ) : ℝ) * θ * i) := by
    unfold idealDegree
    rw [show -((r - 1 : ℕ) : ℝ) * θ * i = -(((r - 1 : ℕ) : ℝ) * θ * i) by ring,
      Real.exp_neg, div_inv_eq_mul, mul_pow, ← Real.exp_nat_mul]
    congr 1
    congr 1
    ring
  rw [hpow]
  ring
theorem near_perfect_matching_with_order (r : ℕ) (C δ : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ γ D₀ N₀ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D₀ ∧ 0 < N₀ ∧
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (D : ℝ),
        D₀ ≤ D → N₀ ≤ n →
        (∀ e ∈ H, e.card = r) →
        (∀ v, (degree H v : ℝ) ≤ C * D) →
        (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ γ * D) →
        (∀ v, v ∉ W → (1 - γ) * D ≤ (degree H v : ℝ) ∧ (degree H v : ℝ) ≤ (1 + γ) * D) →
        (W.card : ℝ) ≤ γ * n →
        ∃ M : Finset (Finset (Fin n)), M ⊆ H ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (1 - δ) * n / r ≤ (M.card : ℝ) := by
  obtain ⟨h, T, hh, hT, _, hsmall, hcost⟩ := exists_ideal_schedule r C δ hδ
  let θ : ℝ := h / T
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hθ : 0 < θ := div_pos hh hTR
  have hθT : θ * T = h := by dsimp [θ]; field_simp
  have hβ : Real.exp (-θ * T) < δ / 2 := by
    rw [neg_mul, hθT]
    linarith
  obtain ⟨ε, D₀, N₀, hε, hε1, hD₀, hN₀, hparams⟩ := exists_schedule_thresholds r T θ C (δ / 2) hθ hβ
  have hγ : 0 < ε ^ (2 * T + 6) := pow_pos hε _
  have hγ1 : ε ^ (2 * T + 6) < 1 := pow_lt_one₀ hε.le hε1 (by omega)
  refine ⟨ε ^ (2 * T + 6), D₀, N₀, hγ, hγ1, hD₀, hN₀, ?_⟩
  intro n H W D hDmin hNmin huniform hmax hcodegree hregular hW
  have hD : 0 < D := hD₀.trans_le hDmin
  have hnR : (0 : ℝ) < n := hN₀.trans_le hNmin
  have hn : 0 < n := by exact_mod_cast hnR
  have hpar := hparams D hDmin n hNmin
  have hmax' : ∀ v, (degree H v : ℝ) ≤ C * D := hmax
  obtain ⟨xs, _, hactive, hwaste⟩ := exists_scheduled_rounds H W r T θ C ε D (by omega) hθ
    (by linarith) hε hε1.le hD (by simpa using hn) huniform hmax' hcodegree hregular
    (by simpa using hW) (fun i => (hpar.2.1 i).2.1)
    (fun i => (hpar.2.1 i).2.2.1) (fun i => by simpa using (hpar.2.1 i).2.2.2)
  have hsum : (∑ i ∈ Finset.range T, 4 * (θ / idealDegree r θ i) ^ 2 * (r : ℝ) ^ 2 * C ^ 2) < δ / 4 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [schedule_cost_identity]
    exact hcost
  have haccount := matchingRounds_accounting H Finset.univ xs r (by omega)
    (fun _ _ => Finset.subset_univ _) huniform
  simp only [Finset.card_univ, Fintype.card_fin] at haccount
  have haccountR : (r : ℝ) * (matchingRounds H xs).card + (activeRounds H Finset.univ xs).card +
      (wasteRounds H Finset.univ xs : ℝ) = n := by exact_mod_cast haccount
  have hactive' : ((activeRounds H Finset.univ xs).card : ℝ) < (δ / 2) * n := by
    have hmul := mul_lt_mul_of_pos_right hpar.2.2 hnR
    have hbound : ((activeRounds H Finset.univ xs).card : ℝ) ≤ activeEnvelope r T θ (r * C) ε D T * n := by
      simpa using hactive
    exact hbound.trans_lt hmul
  have hwaste' : (wasteRounds H Finset.univ xs : ℝ) < (δ / 4) * n := by
    have hbound : (wasteRounds H Finset.univ xs : ℝ) ≤
        (∑ i ∈ Finset.range T, 4 * (θ / idealDegree r θ i) ^ 2 * (r : ℝ) ^ 2 * C ^ 2) * n := by
      simpa using hwaste
    exact hbound.trans_lt (mul_lt_mul_of_pos_right hsum hnR)
  refine ⟨matchingRounds H xs, matchingRounds_subset H xs, matchingRounds_pairwise_disjoint H xs, ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < r by omega))).mpr
  nlinarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNearPerfectMatching
section
noncomputable section
namespace Erdos1017.HypergraphNibble
theorem degree_le_pow_card {n : ℕ} (H : Finset (Finset (Fin n))) (v : Fin n) :
    degree H v ≤ 2 ^ n := by
  have h := Finset.card_le_card (Finset.subset_univ (H.filter (fun e => v ∈ e)))
  simpa only [degree, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h
theorem near_perfect_matching_with_exceptions (r : ℕ) (C δ : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ γ D₀ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D₀ ∧
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (W : Finset (Fin n)) (D : ℝ),
        D₀ ≤ D → (∀ e ∈ H, e.card = r) →
        (∀ v, (degree H v : ℝ) ≤ C * D) →
        (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ γ * D) →
        (∀ v, v ∉ W → (1 - γ) * D ≤ (degree H v : ℝ) ∧ (degree H v : ℝ) ≤ (1 + γ) * D) →
        (W.card : ℝ) ≤ γ * n →
        ∃ M : Finset (Finset (Fin n)), M ⊆ H ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (1 - δ) * n / r ≤ (M.card : ℝ) := by
  obtain ⟨γ, D₁, N₀, hγ, hγ1, hD₁, _, hmatching⟩ := near_perfect_matching_with_order r C δ hr hC hδ
  obtain ⟨N, hN⟩ := exists_nat_gt N₀
  let D₀ : ℝ := max D₁ (((2 : ℝ) ^ N + 1) / (1 - γ))
  have hD₀ : 0 < D₀ := hD₁.trans_le (le_max_left _ _)
  refine ⟨γ, D₀, hγ, hγ1, hD₀, ?_⟩
  intro n H W D hD huniform hmax hcodegree hregular hW
  by_cases hn : n = 0
  · subst n
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hWlt : (W.card : ℝ) < n := lt_of_le_of_lt hW (by nlinarith)
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ W := by
    by_contra h
    push Not at h
    have hWeq : W = Finset.univ := by ext v; simp [h v]
    simp only [hWeq, Finset.card_univ, Fintype.card_fin] at hWlt
    exact (lt_irrefl _ hWlt)
  have horder : N₀ ≤ (n : ℝ) := by
    by_contra h
    have hnN : n ≤ N := by
      have : (n : ℝ) < N := (lt_of_not_ge h).trans hN
      exact_mod_cast this.le
    have hdeg : (degree H v : ℝ) ≤ (2 : ℝ) ^ N := by
      have hnat := (degree_le_pow_card H v).trans (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnN)
      exact_mod_cast hnat
    have hscale : ((2 : ℝ) ^ N + 1) / (1 - γ) ≤ D := (le_max_right _ _).trans hD
    have hscale' := mul_le_mul_of_nonneg_left hscale (sub_pos.mpr hγ1).le
    have hcancel : (1 - γ) * (((2 : ℝ) ^ N + 1) / (1 - γ)) = (2 : ℝ) ^ N + 1 := by
      field_simp [(sub_pos.mpr hγ1).ne']
    rw [hcancel] at hscale'
    have hlow := (hregular v hv).1
    linarith
  exact hmatching n H W D ((le_max_left _ _).trans hD) horder huniform hmax hcodegree hregular hW
theorem near_perfect_matching (r : ℕ) (C δ : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ γ D₀ : ℝ, 0 < γ ∧ 0 < D₀ ∧
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (D : ℝ), D₀ ≤ D →
        (∀ e ∈ H, e.card = r) →
        (∀ v, (degree H v : ℝ) < C * D) →
        (∀ u v, u ≠ v → (codegree H u v : ℝ) < γ * D) →
        ((Finset.univ.filter (fun v => ¬((1 - γ) * D ≤ (degree H v : ℝ) ∧
          (degree H v : ℝ) ≤ (1 + γ) * D))).card : ℝ) ≤ γ * n →
        ∃ M : Finset (Finset (Fin n)), M ⊆ H ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (1 - δ) * n / r ≤ (M.card : ℝ) := by
  classical
  obtain ⟨γ, D₀, hγ, _, hD₀, hmatching⟩ := near_perfect_matching_with_exceptions r C δ hr hC hδ
  refine ⟨γ, D₀, hγ, hD₀, ?_⟩
  intro n H D hD huniform hmax hcodegree hbad
  let W := Finset.univ.filter (fun v => ¬((1 - γ) * D ≤ (degree H v : ℝ) ∧
    (degree H v : ℝ) ≤ (1 + γ) * D))
  apply hmatching n H W D hD huniform (fun v => (hmax v).le)
    (fun u v huv => (hcodegree u v huv).le) _ hbad
  intro v hv
  simpa only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hv
end Erdos1017.HypergraphNibble
end
end
-- HypergraphMatchingTransport
section
noncomputable section
namespace Erdos1017.HypergraphNibble
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
def relabel (e : V ≃ W) (H : Finset (Finset V)) : Finset (Finset W) :=
  H.image (fun s => s.map e.toEmbedding)
omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem relabel_injective (e : V ≃ W) : Function.Injective (fun s : Finset V => s.map e.toEmbedding) :=
  Finset.map_injective e.toEmbedding
omit [Fintype V] [Fintype W] in
theorem degree_relabel (e : V ≃ W) (H : Finset (Finset V)) (v : V) :
    degree (relabel e H) (e v) = degree H v := by
  have hfilter : (relabel e H).filter (fun s => e v ∈ s) =
      (H.filter (fun s => v ∈ s)).image (fun s => s.map e.toEmbedding) := by
    ext s
    simp only [relabel, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv⟩
      exact ⟨a, ⟨ha, by simpa using hv⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hv⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa using hv⟩
  unfold degree
  rw [hfilter, Finset.card_image_of_injective _ (relabel_injective e)]
omit [Fintype V] [Fintype W] in
theorem codegree_relabel (e : V ≃ W) (H : Finset (Finset V)) (v w : V) :
    codegree (relabel e H) (e v) (e w) = codegree H v w := by
  have hfilter : (relabel e H).filter (fun s => e v ∈ s ∧ e w ∈ s) =
      (H.filter (fun s => v ∈ s ∧ w ∈ s)).image (fun s => s.map e.toEmbedding) := by
    ext s
    simp only [relabel, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hv, hw⟩
      exact ⟨a, ⟨ha, by simpa using hv, by simpa using hw⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hv, hw⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa using hv, by simpa using hw⟩
  unfold codegree
  rw [hfilter, Finset.card_image_of_injective _ (relabel_injective e)]
theorem near_perfect_matching_fintype (r : ℕ) (C δ : ℝ)
    (hr : 2 ≤ r) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ γ D₀ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < D₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (W : Finset V) (D : ℝ),
        D₀ ≤ D → (∀ e ∈ H, e.card = r) →
        (∀ v, (degree H v : ℝ) ≤ C * D) →
        (∀ v w, v ≠ w → (codegree H v w : ℝ) ≤ γ * D) →
        (∀ v, v ∉ W → (1 - γ) * D ≤ (degree H v : ℝ) ∧ (degree H v : ℝ) ≤ (1 + γ) * D) →
        (W.card : ℝ) ≤ γ * Fintype.card V →
        ∃ M : Finset (Finset V), M ⊆ H ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
          (1 - δ) * Fintype.card V / r ≤ (M.card : ℝ) := by
  classical
  obtain ⟨γ, D₀, hγ, hγ1, hD₀, hmatch⟩ := near_perfect_matching_with_exceptions r C δ hr hC hδ
  refine ⟨γ, D₀, hγ, hγ1, hD₀, ?_⟩
  intro V _ _ H W D hD huniform hmax hcodegree hregular hW
  let e := Fintype.equivFin V
  obtain ⟨M, hM, hdisj, hcard⟩ := hmatch (Fintype.card V) (relabel e H) (W.map e.toEmbedding) D hD
    (by rintro s hs; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs; simpa using huniform a ha)
    (by intro v; obtain ⟨v, rfl⟩ := e.surjective v
        simpa only [degree_relabel] using hmax v)
    (by intro v w hvw
        obtain ⟨v, rfl⟩ := e.surjective v
        obtain ⟨w, rfl⟩ := e.surjective w
        simpa only [codegree_relabel] using hcodegree v w (fun h => hvw (by rw [h])))
    (by intro v hv
        obtain ⟨v, rfl⟩ := e.surjective v
        have hv' : v ∉ W := by simpa using hv
        simpa only [degree_relabel] using hregular v hv')
    (by simpa using hW)
  refine ⟨relabel e.symm M, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp (hM ha)
    subst a
    have heq : Finset.map e.symm.toEmbedding (Finset.map e.toEmbedding b) = b := by
      ext v
      simp
    rwa [heq]
  · intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have hab : a ≠ b := fun h => hst (by rw [h])
    have hd := hdisj ha hb hab
    simpa only [Function.onFun, id_eq, Finset.disjoint_map] using hd
  · simpa only [relabel, Finset.card_image_of_injective _ (relabel_injective e.symm)] using hcard
end Erdos1017.HypergraphNibble
end
end
-- HypergraphDegreePruning
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def highDegrees (H : Finset (Finset V)) (C D : ℝ) : Finset V :=
  Finset.univ.filter (fun v => C * D < (degree H v : ℝ))
theorem pruned_degree_le (H : Finset (Finset V)) (C D : ℝ) (hCD : 0 ≤ C * D) (v : V) :
    (degree (removeVertices H (highDegrees H C D)) v : ℝ) ≤ C * D := by
  by_cases hv : v ∈ highDegrees H C D
  · have hzero : degree (removeVertices H (highDegrees H C D)) v = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heH, hev⟩ := Finset.mem_filter.mp he
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp heH).2 hev hv
    simpa only [hzero, Nat.cast_zero] using hCD
  · have hbound : (degree H v : ℝ) ≤ C * D := by
      simpa only [highDegrees, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hv
    have hmono : (degree (removeVertices H (highDegrees H C D)) v : ℝ) ≤ degree H v := by
      exact_mod_cast removeVertices_degree_le H (highDegrees H C D) v
    exact hmono.trans hbound
theorem highDegrees_incidence_bound (H : Finset (Finset V)) (μ : V → ℝ)
    (C D : ℝ) (hC : 1 ≤ C) (hD : 0 < D) (hμ : ∀ v, μ v ≤ (C - 1) * D) :
    D * (∑ v ∈ highDegrees H C D, (degree H v : ℝ)) ≤
      C * ∑ v : V, ((degree H v : ℝ) - μ v) ^ 2 := by
  have hpoint (v : V) (hv : v ∈ highDegrees H C D) :
      D * (degree H v : ℝ) ≤ C * ((degree H v : ℝ) - μ v) ^ 2 := by
    have hv := (Finset.mem_filter.mp hv).2
    have hm := hμ v
    let z : ℝ := (degree H v : ℝ) - μ v
    have hz : D ≤ z := by dsimp [z]; nlinarith
    have hdeg : (degree H v : ℝ) ≤ C * z := by
      have hmul := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hC)
      dsimp [z] at *
      nlinarith
    have hsq : D * z ≤ z ^ 2 := by nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hdeg hD.le
    have hm2 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ C)
    dsimp [z] at *
    nlinarith
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ v ∈ highDegrees H C D, C * ((degree H v : ℝ) - μ v) ^ 2 :=
      Finset.sum_le_sum hpoint
    _ ≤ ∑ v : V, C * ((degree H v : ℝ) - μ v) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := (Finset.mul_sum ..).symm
theorem pruned_total_degree_loss (H : Finset (Finset V)) (μ : V → ℝ)
    (r : ℕ) (C D : ℝ) (hC : 1 ≤ C) (hD : 0 < D)
    (huniform : ∀ e ∈ H, e.card = r) (hμ : ∀ v, μ v ≤ (C - 1) * D) :
    D * (∑ v : V, ((degree H v : ℝ) - degree (removeVertices H (highDegrees H C D)) v)) ≤
      r * C * ∑ v : V, ((degree H v : ℝ) - μ v) ^ 2 := by
  let W := highDegrees H C D
  have hcard : (H.card : ℝ) - (removeVertices H W).card ≤ ∑ v ∈ W, (degree H v : ℝ) := by
    have h := removeVertices_edge_loss H W
    have hsub : (removeVertices H W).card ≤ H.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcast : ((H.card - (removeVertices H W).card : ℕ) : ℝ) ≤ ∑ v ∈ W, (degree H v : ℝ) := by
      exact_mod_cast h
    rwa [Nat.cast_sub hsub] at hcast
  have hsum : (∑ v : V, (degree H v : ℝ)) = r * (H.card : ℝ) := by
    exact_mod_cast sum_degrees H r huniform
  have hsum' : (∑ v : V, (degree (removeVertices H W) v : ℝ)) = r * ((removeVertices H W).card : ℝ) := by
    exact_mod_cast sum_degrees (removeVertices H W) r (fun e he => huniform e (Finset.mem_filter.mp he).1)
  have hbound := highDegrees_incidence_bound H μ C D hC hD hμ
  have hm := mul_le_mul_of_nonneg_left hcard (mul_nonneg (Nat.cast_nonneg r) hD.le)
  have hm' := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  rw [Finset.sum_sub_distrib, hsum, hsum']
  dsimp only [W] at *
  nlinarith
theorem pruned_damaged_count (H : Finset (Finset V)) (μ : V → ℝ)
    (r : ℕ) (C D a : ℝ) (hC : 1 ≤ C) (hD : 0 < D)
    (huniform : ∀ e ∈ H, e.card = r) (hμ : ∀ v, μ v ≤ (C - 1) * D) :
    D * a * (damaged H (highDegrees H C D) a).card ≤
      r * C * ∑ v : V, ((degree H v : ℝ) - μ v) ^ 2 := by
  have hnonneg (v : V) : 0 ≤ (degree H v : ℝ) - degree (removeVertices H (highDegrees H C D)) v := by
    have h : (degree (removeVertices H (highDegrees H C D)) v : ℝ) ≤ degree H v := by
      exact_mod_cast removeVertices_degree_le H (highDegrees H C D) v
    linarith
  have hsum : a * (damaged H (highDegrees H C D) a).card ≤
      ∑ v : V, ((degree H v : ℝ) - degree (removeVertices H (highDegrees H C D)) v) := by
    calc
      _ = ∑ v ∈ damaged H (highDegrees H C D) a, a := by simp [mul_comm]
      _ ≤ ∑ v ∈ damaged H (highDegrees H C D) a,
          ((degree H v : ℝ) - degree (removeVertices H (highDegrees H C D)) v) :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnonneg v)
  have hmul := mul_le_mul_of_nonneg_left hsum hD.le
  have hbound := pruned_total_degree_loss H μ r C D hC hD huniform hμ
  calc
    _ ≤ D * (∑ v : V, ((degree H v : ℝ) - degree (removeVertices H (highDegrees H C D)) v)) := by
      simpa only [mul_assoc] using hmul
    _ ≤ _ := hbound
end Erdos1017.HypergraphNibble
end
end
-- TransversalHypergraphBounds
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
theorem degree_eq (hk : 2 ≤ k) (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (v : Coordinate k A) :
    HypergraphNibble.degree (hypergraph G) v = ((assignments G).filter (fun X => v ∈ edges X)).card := by
  have hfilter : (hypergraph G).filter (fun e => v ∈ e) =
      ((assignments G).filter (fun X => v ∈ edges X)).image edges := by
    ext e
    simp only [hypergraph, Finset.mem_filter, Finset.mem_image]
    aesop
  unfold HypergraphNibble.degree
  rw [hfilter, Finset.card_image_of_injective _ (edges_injective hk)]
theorem codegree_eq (hk : 2 ≤ k) (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (v w : Coordinate k A) :
    HypergraphNibble.codegree (hypergraph G) v w =
      ((assignments G).filter (fun X => v ∈ edges X ∧ w ∈ edges X)).card := by
  have hfilter : (hypergraph G).filter (fun e => v ∈ e ∧ w ∈ e) =
      ((assignments G).filter (fun X => v ∈ edges X ∧ w ∈ edges X)).image edges := by
    ext e
    simp only [hypergraph, Finset.mem_filter, Finset.mem_image]
    aesop
  unfold HypergraphNibble.codegree
  rw [hfilter, Finset.card_image_of_injective _ (edges_injective hk)]
theorem degree_le (hk : 2 ≤ k) (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (v : Coordinate k A) : HypergraphNibble.degree (hypergraph G) v ≤ Fintype.card A ^ (k - 2) := by
  rw [degree_eq hk]
  let F := (assignments G).filter (fun X => v ∈ edges X)
  by_cases hF : F.Nonempty
  · obtain ⟨X, hX⟩ := hF
    have hv := (mem_edges_iff X v).mp (Finset.mem_filter.mp hX).2
    have hsub : F ⊆ fixed {v.1.1, v.2.1} X := by
      intro Y hY
      have hw := (mem_edges_iff Y v).mp (Finset.mem_filter.mp hY).2
      apply (mem_fixed _ _ _).mpr
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hw.2.1.trans hv.2.1.symm
      · exact hw.2.2.trans hv.2.2.symm
    have hcard := Finset.card_le_card hsub
    simpa only [fixed_card, Finset.card_pair hv.1.ne] using hcard
  · have hz : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ _
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _
omit [Fintype A] in
theorem three_roles {X : Fin k → A} {v w : Coordinate k A}
    (hv : v ∈ edges X) (hw : w ∈ edges X) (hvw : v ≠ w) :
    3 ≤ ({v.1.1, v.2.1, w.1.1, w.2.1} : Finset (Fin k)).card := by
  have hv := (mem_edges_iff X v).mp hv
  have hw := (mem_edges_iff X w).mp hw
  have hextra : w.1.1 ∉ ({v.1.1, v.2.1} : Finset (Fin k)) ∨
      w.2.1 ∉ ({v.1.1, v.2.1} : Finset (Fin k)) := by
    by_contra h
    push Not at h
    have hleft := h.1
    have hright := h.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hleft hright
    have hroles : w.1.1 = v.1.1 ∧ w.2.1 = v.2.1 := by
      rcases hleft with hleft | hleft <;> rcases hright with hright | hright <;>
        simp_all
      all_goals omega
    apply hvw
    apply Prod.ext
    · apply Prod.ext hroles.1.symm
      exact hv.2.1.symm.trans (by simpa only [hroles.1] using hw.2.1)
    · apply Prod.ext hroles.2.symm
      exact hv.2.2.symm.trans (by simpa only [hroles.2] using hw.2.2)
  rcases hextra with h | h
  · have hsub : ({v.1.1, v.2.1, w.1.1} : Finset (Fin k)) ⊆ {v.1.1, v.2.1, w.1.1, w.2.1} := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at *
      tauto
    have hc := Finset.card_le_card hsub
    have hne1 : w.1.1 ≠ v.1.1 := fun heq => h (by simp [heq])
    have hne2 : w.1.1 ≠ v.2.1 := fun heq => h (by simp [heq])
    simpa [hv.1.ne, hne1, hne1.symm, hne2, hne2.symm] using hc
  · have hsub : ({v.1.1, v.2.1, w.2.1} : Finset (Fin k)) ⊆ {v.1.1, v.2.1, w.1.1, w.2.1} := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at *
      tauto
    have hc := Finset.card_le_card hsub
    have hne1 : w.2.1 ≠ v.1.1 := fun heq => h (by simp [heq])
    have hne2 : w.2.1 ≠ v.2.1 := fun heq => h (by simp [heq])
    simpa [hv.1.ne, hne1, hne1.symm, hne2, hne2.symm] using hc
theorem codegree_le [Nonempty A] (hk : 2 ≤ k)
    (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (v w : Coordinate k A) (hvw : v ≠ w) :
    HypergraphNibble.codegree (hypergraph G) v w ≤ Fintype.card A ^ (k - 3) := by
  rw [codegree_eq hk]
  let F := (assignments G).filter (fun X => v ∈ edges X ∧ w ∈ edges X)
  by_cases hF : F.Nonempty
  · obtain ⟨X, hX⟩ := hF
    have hv := (mem_edges_iff X v).mp (Finset.mem_filter.mp hX).2.1
    have hw := (mem_edges_iff X w).mp (Finset.mem_filter.mp hX).2.2
    let S : Finset (Fin k) := {v.1.1, v.2.1, w.1.1, w.2.1}
    have hthree : 3 ≤ S.card := three_roles (Finset.mem_filter.mp hX).2.1 (Finset.mem_filter.mp hX).2.2 hvw
    have hsub : F ⊆ fixed S X := by
      intro Y hY
      have hv' := (mem_edges_iff Y v).mp (Finset.mem_filter.mp hY).2.1
      have hw' := (mem_edges_iff Y w).mp (Finset.mem_filter.mp hY).2.2
      apply (mem_fixed _ _ _).mpr
      intro i hi
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact hv'.2.1.trans hv.2.1.symm
      · exact hv'.2.2.trans hv.2.2.symm
      · exact hw'.2.1.trans hw.2.1.symm
      · exact hw'.2.2.trans hw.2.2.symm
    exact (Finset.card_le_card hsub).trans (by
      rw [fixed_card]
      exact Nat.pow_le_pow_right (by exact Fintype.card_pos) (by omega))
  · have hz : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ _
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _
end Erdos1017.TransversalClique
end
end
-- HypergraphMeanMatching
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
theorem near_perfect_matching_of_squared_error (r : ℕ) (C₀ δ : ℝ)
    (hr : 2 ≤ r) (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) :
    ∃ η D₀ : ℝ, 0 < η ∧ 0 < D₀ ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Finset (Finset V))
        (μ : V → ℝ) (W : Finset V) (D : ℝ),
        D₀ ≤ D → (∀ e ∈ H, e.card = r) →
        (∀ v, μ v ≤ C₀ * D) →
        (∀ v w, v ≠ w → (codegree H v w : ℝ) ≤ η * D) →
        (∀ v, v ∉ W → (1 - η) * D ≤ (degree H v : ℝ) ∧ (degree H v : ℝ) ≤ (1 + η) * D) →
        (W.card : ℝ) ≤ η * Fintype.card V →
        (∑ v : V, ((degree H v : ℝ) - μ v) ^ 2) ≤ η * Fintype.card V * D ^ 2 →
        ∃ M : Finset (Finset V), M ⊆ H ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
          (1 - δ) * Fintype.card V / r ≤ (M.card : ℝ) := by
  classical
  let C := C₀ + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  obtain ⟨γ, D₀, hγ, hγ1, hD₀, hmatch⟩ := near_perfect_matching_fintype r C δ hr hC hδ
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let η := min (γ / 4) (γ ^ 2 / (8 * r * C))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ γ / 4 := min_le_left _ _
  have hη2 : 8 * r * C * η ≤ γ ^ 2 := by
    have h := min_le_right (γ / 4) (γ ^ 2 / (8 * r * C))
    have hden : 0 < 8 * (r : ℝ) * C := by positivity
    have h' := (le_div_iff₀ hden).mp h
    dsimp only [η]
    nlinarith
  refine ⟨η, D₀, hη, hD₀, ?_⟩
  intro V _ _ H μ W D hD huniform hμ hcodegree hregular hW hsquare
  have hDpos : 0 < D := hD₀.trans_le hD
  let K := removeVertices H (highDegrees H C D)
  let B := damaged H (highDegrees H C D) (γ * D / 2)
  have hμ' : ∀ v, μ v ≤ (C - 1) * D := by simpa only [C, add_sub_cancel_right] using hμ
  have hdam := pruned_damaged_count H μ r C D (γ * D / 2) hC hDpos huniform hμ'
  have hB : (B.card : ℝ) ≤ γ * Fintype.card V / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hsquare
      (mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (by linarith : 0 ≤ C))
    have hbound := hdam.trans hmul
    have hcoef := mul_le_mul_of_nonneg_right hη2
      (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)
    apply le_of_mul_le_mul_left (a := γ * D ^ 2 / 2) ?_ (by positivity)
    dsimp only [B]
    nlinarith
  obtain ⟨M, hM, hdisj, hcard⟩ := hmatch V K (W ∪ B) D hD
    (fun e he => huniform e (Finset.mem_filter.mp he).1)
    (fun v => pruned_degree_le H C D (by positivity) v)
    (by
      intro v w hvw
      have hmono : codegree K v w ≤ codegree H v w := by
        apply Finset.card_le_card
        intro e he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
          (Finset.mem_filter.mp he).2⟩
      have hmono' : (codegree K v w : ℝ) ≤ codegree H v w := by exact_mod_cast hmono
      have htol : η * D ≤ γ * D := by nlinarith
      exact hmono'.trans ((hcodegree v w hvw).trans htol))
    (by
      intro v hv
      have hvW : v ∉ W := fun h => hv (Finset.mem_union_left B h)
      have hvB : v ∉ B := fun h => hv (Finset.mem_union_right W h)
      have hsmall : (degree H v : ℝ) - degree K v < γ * D / 2 := by
        simpa only [B, damaged, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hvB
      have hmono : (degree K v : ℝ) ≤ degree H v := by
        exact_mod_cast removeVertices_degree_le H (highDegrees H C D) v
      obtain ⟨hlow, hupp⟩ := hregular v hvW
      constructor <;> nlinarith)
    (by
      have hunion : ((W ∪ B).card : ℝ) ≤ W.card + B.card := by exact_mod_cast Finset.card_union_le W B
      have horder := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
      nlinarith)
  exact ⟨M, hM.trans (Finset.filter_subset _ _), hdisj, hcard⟩
end Erdos1017.HypergraphNibble
end
end
-- HypergraphActiveTransport
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def onVertices (H : Finset (Finset V)) (U : Finset V) : Finset (Finset U) :=
  H.image (fun e => e.subtype (fun v => v ∈ U))
omit [Fintype V] in
theorem onVertices_map (H : Finset (Finset V)) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) :
    (onVertices H U).image (fun e => e.map (Function.Embedding.subtype (fun v => v ∈ U))) = H := by
  ext e
  simp only [onVertices, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    simpa only [Finset.subtype_map_of_mem (hsupport b hb)] using hb
  · intro he
    exact ⟨e.subtype _, ⟨e, he, rfl⟩, Finset.subtype_map_of_mem (hsupport e he)⟩
omit [Fintype V] in
theorem onVertices_injOn (H : Finset (Finset V)) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) :
    Set.InjOn (fun e : Finset V => e.subtype (fun v => v ∈ U)) H := by
  intro e he f hf h
  have hmap := congrArg (fun s => s.map (Function.Embedding.subtype (fun v => v ∈ U))) h
  simpa only [Finset.subtype_map_of_mem (hsupport e he), Finset.subtype_map_of_mem (hsupport f hf)] using hmap
omit [Fintype V] in
theorem degree_onVertices (H : Finset (Finset V)) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) (v : U) :
    degree (onVertices H U) v = degree H v := by
  have hfilter : (onVertices H U).filter (fun e => v ∈ e) =
      (H.filter (fun e => v.val ∈ e)).image (fun e => e.subtype (fun v => v ∈ U)) := by
    ext e
    simp only [onVertices, Finset.mem_filter, Finset.mem_image]
    aesop
  unfold degree
  rw [hfilter]
  apply Finset.card_image_of_injOn
  exact (onVertices_injOn H U hsupport).mono (Finset.filter_subset _ _)
omit [Fintype V] in
theorem codegree_onVertices (H : Finset (Finset V)) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) (v w : U) :
    codegree (onVertices H U) v w = codegree H v w := by
  have hfilter : (onVertices H U).filter (fun e => v ∈ e ∧ w ∈ e) =
      (H.filter (fun e => v.val ∈ e ∧ w.val ∈ e)).image (fun e => e.subtype (fun v => v ∈ U)) := by
    ext e
    simp only [onVertices, Finset.mem_filter, Finset.mem_image]
    aesop
  unfold codegree
  rw [hfilter]
  apply Finset.card_image_of_injOn
  exact (onVertices_injOn H U hsupport).mono (Finset.filter_subset _ _)
omit [Fintype V] in
theorem matching_onVertices (H : Finset (Finset V)) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U)
    (M : Finset (Finset U)) (hM : M ⊆ onVertices H U)
    (hdisj : (M : Set (Finset U)).PairwiseDisjoint id) :
    ∃ P : Finset (Finset V), P ⊆ H ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧ P.card = M.card := by
  let e := Function.Embedding.subtype (fun v => v ∈ U)
  refine ⟨M.image (fun s => s.map e), ?_, ?_, Finset.card_image_of_injective _ (Finset.map_injective e)⟩
  · have hsub : M.image (fun s => s.map e) ⊆
        (onVertices H U).image (fun s => s.map e) := Finset.image_subset_image hM
    exact hsub.trans (by rw [onVertices_map H U hsupport])
  · intro s hs t ht hst
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have hab : a ≠ b := fun h => hst (by rw [h])
    simpa only [Function.onFun, id_eq, Finset.disjoint_map] using hdisj ha hb hab
end Erdos1017.HypergraphNibble
end
end
-- TransversalCliqueMatching
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def graphEdges (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj] : Finset (Coordinate k A) :=
  Finset.univ.filter (fun v => v.1.1 < v.2.1 ∧ G.Adj v.1 v.2)
theorem hypergraph_supported (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (e : Finset (Coordinate k A)) (he : e ∈ hypergraph G) : e ⊆ graphEdges G := by
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp he
  intro v hv
  have hv := (mem_edges_iff X v).mp hv
  have hreal := (Finset.mem_filter.mp hX).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hv.1, ?_⟩
  have h := hreal (v.1.1, v.2.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1⟩)
  simpa only [hv.2.1, hv.2.2] using h
theorem assignments_of_matching (hk : 2 ≤ k)
    (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (M : Finset (Finset (Coordinate k A))) (hM : M ⊆ hypergraph G)
    (hdisj : (M : Set (Finset (Coordinate k A))).PairwiseDisjoint id) :
    ∃ T : Finset (Fin k → A), T ⊆ assignments G ∧
      (T : Set (Fin k → A)).PairwiseDisjoint edges ∧ T.card = M.card := by
  let T := (assignments G).filter (fun X => edges X ∈ M)
  have himage : T.image edges = M := by
    ext e
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨X, ⟨_, hX⟩, rfl⟩
      exact hX
    · intro he
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp (hM he)
      exact ⟨X, ⟨hX, he⟩, rfl⟩
  refine ⟨T, Finset.filter_subset _ _, ?_, ?_⟩
  · intro X hX Y hY hXY
    exact hdisj (Finset.mem_filter.mp hX).2 (Finset.mem_filter.mp hY).2
      ((edges_injective hk).ne hXY)
  · rw [← himage, Finset.card_image_of_injective _ (edges_injective hk)]
theorem exists_matching_of_squared_error (k : ℕ) (hk : 3 ≤ k) (C₀ δ : ℝ)
    (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) :
    ∃ η D₀ : ℝ, 0 < η ∧ 0 < D₀ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (G : SimpleGraph (Fin k × Fin n)) [DecidableRel G.Adj]
          (μ : Coordinate k (Fin n) → ℝ) (W : Finset (Coordinate k (Fin n))) (D : ℝ),
          D₀ ≤ D →
          (∀ v ∈ graphEdges G, μ v ≤ C₀ * D) →
          (n : ℝ) ^ (k - 3) ≤ η * D →
          (∀ v ∈ graphEdges G, v ∉ W →
            (1 - η) * D ≤ (HypergraphNibble.degree (hypergraph G) v : ℝ) ∧
              (HypergraphNibble.degree (hypergraph G) v : ℝ) ≤ (1 + η) * D) →
          ((W ∩ graphEdges G).card : ℝ) ≤ η * (graphEdges G).card →
          (∑ v ∈ graphEdges G, ((HypergraphNibble.degree (hypergraph G) v : ℝ) - μ v) ^ 2) ≤
            η * (graphEdges G).card * D ^ 2 →
          ∃ T : Finset (Fin k → Fin n), T ⊆ assignments G ∧
            (T : Set (Fin k → Fin n)).PairwiseDisjoint edges ∧
              (1 - δ) * (graphEdges G).card / k.choose 2 ≤ (T.card : ℝ) := by
  have hr : 2 ≤ k.choose 2 := (by decide : 2 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hk)
  obtain ⟨η, D₀, hη, hD₀, hmatch⟩ :=
    HypergraphNibble.near_perfect_matching_of_squared_error (k.choose 2) C₀ δ hr hC₀ hδ
  refine ⟨η, D₀, hη, hD₀, ?_⟩
  intro n hn G _ μ W D hD hμ hcodegree hregular hW hsquare
  let : NeZero n := ⟨by omega⟩
  let U := graphEdges G
  let H := hypergraph G
  have hsupp : ∀ e ∈ H, e ⊆ U := hypergraph_supported G
  have hWcard : ((W.subtype (fun v => v ∈ U)).card : ℝ) ≤ η * Fintype.card U := by
    simpa only [Finset.card_subtype, Finset.filter_mem_eq_inter, Fintype.card_coe] using hW
  obtain ⟨M, hM, hdisj, hcard⟩ := hmatch U (HypergraphNibble.onVertices H U)
    (fun v => μ v) (W.subtype (fun v => v ∈ U)) D hD
    (by
      rintro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      have hmap := Finset.subtype_map_of_mem (hsupp a ha)
      have h := congrArg Finset.card hmap
      simpa only [Finset.card_map, hypergraph_uniform G a ha] using h)
    (fun v => hμ v v.property)
    (by
      intro v w hvw
      rw [HypergraphNibble.codegree_onVertices H U hsupp]
      have hbound : (HypergraphNibble.codegree H v w : ℝ) ≤ (n : ℝ) ^ (k - 3) := by
        have h := codegree_le (by omega : 2 ≤ k) G v w (Subtype.val_injective.ne hvw)
        simp only [Fintype.card_fin] at h
        exact_mod_cast h
      exact hbound.trans hcodegree)
    (by
      intro v hv
      rw [HypergraphNibble.degree_onVertices H U hsupp]
      apply hregular v v.property
      simpa only [Finset.mem_subtype] using hv)
    hWcard
    (by
      simp only [HypergraphNibble.degree_onVertices H U hsupp, Fintype.card_coe]
      have hsum : (∑ v : U, ((HypergraphNibble.degree H v : ℝ) - μ v) ^ 2) =
          ∑ v ∈ U, ((HypergraphNibble.degree H v : ℝ) - μ v) ^ 2 :=
        Finset.sum_coe_sort U (fun v : Coordinate k (Fin n) => ((HypergraphNibble.degree H v : ℝ) - μ v) ^ 2)
      rw [hsum]
      exact hsquare)
  obtain ⟨P, hP, hPdisj, hPcard⟩ := HypergraphNibble.matching_onVertices H U hsupp M hM hdisj
  obtain ⟨T, hT, hTdisj, hTcard⟩ := assignments_of_matching (by omega) G P hP hPdisj
  refine ⟨T, hT, hTdisj, ?_⟩
  simpa only [Fintype.card_coe, hTcard, hPcard] using hcard
end Erdos1017.TransversalClique
end
end
-- BernoulliConditionalMoments
section
noncomputable section
namespace Erdos1017.BernoulliFamily
open scoped BigOperators
variable {V I : Type*} [Fintype V] [DecidableEq V]
theorem base_first_moment (F : Finset I) (S : I → Finset V) (B : Finset V) (p : V → ℝ)
    (hdisj : ∀ i ∈ F, Disjoint B (S i)) :
    (∑ X, CliqueSampling.weight p X *
      (BernoulliPresence.present X B * ((retained F S X).card : ℝ))) =
      (∏ v ∈ B, p v) * mean F S p := by
  simp only [retained_card, Finset.mul_sum, mean]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [BernoulliPresence.present_mul]
  rw [BernoulliPresence.expectation, Finset.prod_union (hdisj i hi)]
theorem base_second_moment (F : Finset I) (S : I → Finset V) (B : Finset V) (p : V → ℝ)
    (hdisj : ∀ i ∈ F, Disjoint B (S i)) :
    (∑ X, CliqueSampling.weight p X *
      (BernoulliPresence.present X B * ((retained F S X).card : ℝ) ^ 2)) =
      (∏ v ∈ B, p v) *
        (∑ X, CliqueSampling.weight p X * ((retained F S X).card : ℝ) ^ 2) := by
  have hsquare (X : V → Bool) : ((retained F S X).card : ℝ) ^ 2 =
      ∑ i ∈ F, ∑ j ∈ F, BernoulliPresence.present X (S i) * BernoulliPresence.present X (S j) := by
    rw [retained_card, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hsquare, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  have hdisj' := Finset.disjoint_union_right.mpr ⟨hdisj i hi, hdisj j hj⟩
  simp_rw [BernoulliPresence.present_mul]
  rw [BernoulliPresence.expectation, BernoulliPresence.expectation, Finset.prod_union hdisj']
theorem base_variance (F : Finset I) (S : I → Finset V) (B : Finset V) (p : V → ℝ)
    (hdisj : ∀ i ∈ F, Disjoint B (S i)) :
    (∑ X, CliqueSampling.weight p X *
      (BernoulliPresence.present X B * (((retained F S X).card : ℝ) - mean F S p) ^ 2)) =
      (∏ v ∈ B, p v) *
        (∑ X, CliqueSampling.weight p X * (((retained F S X).card : ℝ) - mean F S p) ^ 2) := by
  have hpoly (X : V → Bool) :
      CliqueSampling.weight p X *
        (BernoulliPresence.present X B * (((retained F S X).card : ℝ) - mean F S p) ^ 2) =
      CliqueSampling.weight p X * (BernoulliPresence.present X B * ((retained F S X).card : ℝ) ^ 2) -
        2 * mean F S p * (CliqueSampling.weight p X *
          (BernoulliPresence.present X B * ((retained F S X).card : ℝ))) +
        (mean F S p) ^ 2 * (CliqueSampling.weight p X * BernoulliPresence.present X B) := by ring
  have hpoly' (X : V → Bool) :
      CliqueSampling.weight p X * (((retained F S X).card : ℝ) - mean F S p) ^ 2 =
      CliqueSampling.weight p X * ((retained F S X).card : ℝ) ^ 2 -
        2 * mean F S p * (CliqueSampling.weight p X * ((retained F S X).card : ℝ)) +
        (mean F S p) ^ 2 * CliqueSampling.weight p X := by ring
  simp_rw [hpoly, hpoly']
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    base_first_moment F S B p hdisj, base_second_moment F S B p hdisj,
    BernoulliPresence.expectation, expectation, CliqueSampling.bernoulli_total]
  ring
end Erdos1017.BernoulliFamily
end
end
-- TransversalMoments
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u : ℕ}
def partProbability (q : Fin (t + u) × Fin (t + u) → ℝ)
    (v : Coordinate (t + u) A) : ℝ := q (v.1.1, v.2.1)
def extensionProbability (q : Fin (t + u) × Fin (t + u) → ℝ) : ℝ :=
  ∏ e ∈ SharedBasePattern.extensionEdges t u, q e
omit [Fintype A] in
theorem support_probability (x : Fin t → A) (y : Fin u → A)
    (q : Fin (t + u) × Fin (t + u) → ℝ) :
    (∏ v ∈ support x y, partProbability q v) = extensionProbability q := by
  rw [support, Finset.prod_image (coordinate_injective _).injOn]
  rfl
omit [Fintype A] in
theorem mean_partProbability (F : Finset (Fin u → A)) (x : Fin t → A)
    (q : Fin (t + u) × Fin (t + u) → ℝ) :
    BernoulliFamily.mean F (support x) (partProbability q) = F.card * extensionProbability q := by
  simp only [BernoulliFamily.mean, support_probability, Finset.sum_const, nsmul_eq_mul]
omit [DecidableEq A] in
theorem family_card_le (F : Finset (Fin u → A)) : F.card ≤ Fintype.card A ^ u := by
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ F)
theorem variance_le_scale (F : Finset (Fin u → A)) (x : Fin t → A)
    (p : Coordinate (t + u) A → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    (∑ X, CliqueSampling.weight p X *
      (((BernoulliFamily.retained F (support x) X).card : ℝ) - BernoulliFamily.mean F (support x) p) ^ 2) ≤
      (Fintype.card A : ℝ) ^ u * ((u : ℝ) * (Fintype.card A : ℝ) ^ (u - 1)) := by
  apply (variance_le F x p hp).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast family_card_le F
theorem deviation_mass_le [Nonempty A] (hu : 0 < u)
    (F : Finset (Fin u → A)) (x : Fin t → A)
    (p : Coordinate (t + u) A → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (τ : ℝ) (hτ : 0 < τ) :
    (∑ X, if τ * (Fintype.card A : ℝ) ^ u ≤
      |((BernoulliFamily.retained F (support x) X).card : ℝ) - BernoulliFamily.mean F (support x) p| then
      CliqueSampling.weight p X else 0) ≤ (u : ℝ) / (τ ^ 2 * Fintype.card A) := by
  let n : ℝ := Fintype.card A
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hbound := BernoulliFamily.deviation_mass F (support x) p hp
    ((u : ℝ) * n ^ (u - 1)) (τ * n ^ u) (by positivity) (fun y _ => by
      dsimp only [n]
      exact_mod_cast overlap_card_le F x y)
  have hcard : (F.card : ℝ) ≤ n ^ u := by
    dsimp only [n]
    exact_mod_cast family_card_le F
  have hbound := hbound.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hpow : n ^ (u - 1) * n = n ^ u := by
    rw [← pow_succ]
    congr 1
    omega
  apply (le_div_iff₀ (by positivity : 0 < τ ^ 2 * n)).mpr
  apply le_of_mul_le_mul_left (a := n ^ u * n ^ (u - 1)) ?_ (by positivity)
  calc
    _ = (τ * n ^ u) ^ 2 * (∑ X, if τ * n ^ u ≤
        |((BernoulliFamily.retained F (support x) X).card : ℝ) - BernoulliFamily.mean F (support x) p| then
        CliqueSampling.weight p X else 0) := by rw [← hpow]; ring
    _ ≤ n ^ u * ((u : ℝ) * n ^ (u - 1)) := hbound
    _ = _ := by ring
end Erdos1017.TransversalThinning
end
end
-- RetainedExtensionMoments
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u : ℕ}
def baseSupport (x : Fin t → A) : Finset (Coordinate (t + u) A) :=
  (MultipartiteExtension.completeEdges t).image
    (fun e => ((Fin.castAdd u e.1, x e.1), (Fin.castAdd u e.2, x e.2)))
omit [Fintype A] in
theorem baseSupport_disjoint (x : Fin t → A) (y : Fin u → A) :
    Disjoint (baseSupport (u := u) x) (support x y) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp hv
  obtain ⟨f, hf, hfv⟩ := Finset.mem_image.mp hw
  have heq := (congrArg (fun q => q.2.1.val) he).trans (congrArg (fun q => q.2.1.val) hfv).symm
  have hbound := (Finset.mem_filter.mp hf).2
  simp only [Fin.val_castAdd, coordinate] at heq
  omega
theorem present_baseSupport (x : Fin t → A) (X : Coordinate (t + u) A → Bool) :
    BernoulliPresence.present X (baseSupport x) = if BaseRetained x X then 1 else 0 := by
  have heq : (∀ v ∈ baseSupport (u := u) x, X v = true) ↔ BaseRetained x X := by
    constructor
    · intro h i j hij
      exact h _ (Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
    · intro h v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact h e.1 e.2 (Finset.mem_filter.mp he).2
  simp only [BernoulliPresence.present, heq]
def baseProbability (q : Fin (t + u) × Fin (t + u) → ℝ) : ℝ :=
  ∏ e ∈ MultipartiteExtension.completeEdges t, q (Fin.castAdd u e.1, Fin.castAdd u e.2)
omit [Fintype A] in
theorem baseSupport_probability (x : Fin t → A) (q : Fin (t + u) × Fin (t + u) → ℝ) :
    (∏ v ∈ baseSupport (u := u) x, partProbability q v) = baseProbability (t := t) q := by
  rw [baseSupport, Finset.prod_image]
  · rfl
  · intro e _ f _ h
    apply Prod.ext
    · exact Fin.ext (congrArg (fun q => q.1.1.val) h)
    · exact Fin.ext (congrArg (fun q => q.2.1.val) h)
def retainedSquaredError (F : (Fin t → A) → Finset (Fin u → A))
    (p : Coordinate (t + u) A → ℝ) (X : Coordinate (t + u) A → Bool) : ℝ :=
  ∑ x : Fin t → A, BernoulliPresence.present X (baseSupport x) *
    (((BernoulliFamily.retained (F x) (support x) X).card : ℝ) -
      BernoulliFamily.mean (F x) (support x) p) ^ 2
theorem retainedSquaredError_expectation_le
    (F : (Fin t → A) → Finset (Fin u → A))
    (q : Fin (t + u) × Fin (t + u) → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    (∑ X, CliqueSampling.weight (partProbability q) X *
      retainedSquaredError F (partProbability q) X) ≤
      baseProbability (t := t) q * (Fintype.card A : ℝ) ^ t *
        ((Fintype.card A : ℝ) ^ u * ((u : ℝ) * (Fintype.card A : ℝ) ^ (u - 1))) := by
  have hq0 : 0 ≤ baseProbability (t := t) q :=
    Finset.prod_nonneg (fun e _ => (hq _).1)
  simp only [retainedSquaredError, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin t → A, baseProbability (t := t) q *
        ((Fintype.card A : ℝ) ^ u * ((u : ℝ) * (Fintype.card A : ℝ) ^ (u - 1))) := by
      apply Finset.sum_le_sum
      intro x _
      rw [BernoulliFamily.base_variance (F x) (support x) (baseSupport x) (partProbability q)
        (fun y _ => baseSupport_disjoint x y), baseSupport_probability]
      exact mul_le_mul_of_nonneg_left (variance_le_scale (F x) x (partProbability q) (fun v => hq _)) hq0
    _ = _ := by simp; ring
def retainedBases (B : Finset (Fin t → A)) (X : Coordinate (t + u) A → Bool) : Finset (Fin t → A) :=
  BernoulliFamily.retained B (baseSupport (u := u)) X
theorem retainedBases_expectation (B : Finset (Fin t → A))
    (q : Fin (t + u) × Fin (t + u) → ℝ) :
    (∑ X, CliqueSampling.weight (partProbability q) X * ((retainedBases B X).card : ℝ)) =
      B.card * baseProbability (t := t) q := by
  simp only [retainedBases]
  rw [BernoulliFamily.expectation]
  simp only [BernoulliFamily.mean, baseSupport_probability, Finset.sum_const, nsmul_eq_mul]
end Erdos1017.TransversalThinning
end
end
-- TransversalBaseDegree
section
noncomputable section
namespace Erdos1017.TransversalClique
open TransversalThinning
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def baseEdge (x : Fin 2 → A) : Coordinate (2 + u) A :=
  ((Fin.castAdd u 0, x 0), (Fin.castAdd u 1, x 1))
omit [DecidableEq A] in
theorem mem_assignments_iff {k : ℕ} (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (X : Fin k → A) : X ∈ assignments G ↔
      ∀ i j : Fin k, i < j → G.Adj (i, X i) (j, X j) := by
  simp only [assignments, MultipartiteCounting.assignments, Finset.mem_filter,
    Finset.mem_univ, true_and, MultipartiteExtension.completeEdges]
  constructor
  · intro h i j hij
    exact h (i, j) hij
  · intro h e he
    exact h e.1 e.2 he
omit [Fintype A] in
theorem baseEdge_mem_iff (x : Fin 2 → A) (X : Fin (2 + u) → A) :
    baseEdge x ∈ edges X ↔ ∀ i : Fin 2, X (Fin.castAdd u i) = x i := by
  rw [mem_edges_iff]
  constructor
  · rintro ⟨_, h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1
  · intro h
    exact ⟨by change (0 : ℕ) < 1; omega, h 0, h 1⟩
theorem degree_baseEdge (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (x : Fin 2 → A) :
    HypergraphNibble.degree (hypergraph G) (baseEdge x) = (extensions G x).card := by
  rw [degree_eq (by omega)]
  symm
  apply Finset.card_bij (fun y _ => (Fin.addCases x y : Fin (2 + u) → A))
  · intro y hy
    apply Finset.mem_filter.mpr
    refine ⟨(mem_assignments_iff G _).mpr (Finset.mem_filter.mp hy).2, ?_⟩
    exact (baseEdge_mem_iff x _).mpr (fun i => by simp only [Fin.addCases_left])
  · intro y _ z _ h
    funext i
    have heq := congrArg (fun X => X (Fin.natAdd 2 i)) h
    simpa only [Fin.addCases_right] using heq
  · intro X hX
    have hbase := (baseEdge_mem_iff x X).mp (Finset.mem_filter.mp hX).2
    let y : Fin u → A := fun i => X (Fin.natAdd 2 i)
    have heq : (Fin.addCases x y : Fin (2 + u) → A) = X := by
      funext i
      have h := Fin.addCases_castAdd_natAdd X i
      simpa only [hbase] using h
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    change MultipartiteExtension.Realizes G (Fin.addCases x y)
    rw [heq]
    exact (mem_assignments_iff G X).mp (Finset.mem_filter.mp hX).1
omit [Fintype A] in
theorem baseSupport_two (x : Fin 2 → A) :
    baseSupport (u := u) x = {baseEdge x} := by
  have h : MultipartiteExtension.completeEdges 2 = {(0, 1)} := by decide
  simp only [baseSupport, h, Finset.image_singleton, baseEdge]
omit [Fintype A] [DecidableEq A] in
theorem baseEdge_injective : Function.Injective (baseEdge (u := u) (A := A)) := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun v => v.1.2) h
  · exact congrArg (fun v => v.2.2) h
end Erdos1017.TransversalClique
end
end
-- MultipartiteBaseMoments
section
noncomputable section
namespace Erdos1017.MultipartiteExtension
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u : ℕ}
def bases (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] : Finset (Fin t → A) :=
  Finset.univ.filter (fun x => ∀ i j : Fin t, i < j →
    G.Adj (Fin.castAdd u i, x i) (Fin.castAdd u j, x j))
def baseDensity (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] : ℝ :=
  ∏ e ∈ SharedBasePattern.baseEdges t u,
    (G.edgeDensity (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2) : ℝ)
def extensionDensity (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] : ℝ :=
  ∏ e ∈ SharedBasePattern.extensionEdges t u,
    (G.edgeDensity (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2) : ℝ)
omit [DecidableEq A] in
theorem mem_bases_of_extension (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (x : Fin t → A) (y : Fin u → A) (h : extensionRelation G x y) : x ∈ bases G := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro i j hij
  have hh := h (Fin.castAdd u i) (Fin.castAdd u j) hij
  simpa only [Fin.addCases_left] using hh
omit [DecidableEq A] in
theorem count_eq_zero_of_not_base (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (x : Fin t → A) (hx : x ∉ bases G) : CliqueExtension.count (extensionRelation G) x = 0 := by
  rw [CliqueExtension.count_eq_sum]
  apply Finset.sum_eq_zero
  intro y _
  exact ite_eq_right (fun h => hx (mem_bases_of_extension G x y h))
omit [DecidableEq A] in
theorem sum_bases_count (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] :
    (∑ x ∈ bases G, CliqueExtension.count (extensionRelation G) x) =
      ∑ x : Fin t → A, CliqueExtension.count (extensionRelation G) x := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact count_eq_zero_of_not_base G x hx
omit [DecidableEq A] in
theorem sum_bases_count_sq (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] :
    (∑ x ∈ bases G, CliqueExtension.count (extensionRelation G) x ^ 2) =
      ∑ x : Fin t → A, CliqueExtension.count (extensionRelation G) x ^ 2 := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [count_eq_zero_of_not_base G x hx]
  norm_num
theorem base_count_error [Nonempty A]
    (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : ∀ i j : Fin (t + u), i < j →
      G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j)) :
    |((bases G).card : ℝ) - (Fintype.card A : ℝ) ^ t * baseDensity G| ≤
      (completeEdges t).card * ε * (Fintype.card A : ℝ) ^ t := by
  have h := MultipartiteCounting.labelled_pattern_error G (Fin.castAdd u) (completeEdges t) hε
    (fun _ he => (Finset.mem_filter.mp he).2)
    (fun _ he => hreg _ _ (Finset.mem_filter.mp he).2)
  have hcard : ((bases G).card : ℝ) = ∑ x : Fin t → A, ∏ e ∈ completeEdges t,
      if G.Adj (Fin.castAdd u e.1, x e.1) (Fin.castAdd u e.2, x e.2) then (1 : ℝ) else 0 := by
    simp only [Finset.prod_boole, bases, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro x _
    have heq : (∀ e ∈ completeEdges t,
        G.Adj (Fin.castAdd u e.1, x e.1) (Fin.castAdd u e.2, x e.2)) ↔
        ∀ i j : Fin t, i < j → G.Adj (Fin.castAdd u i, x i) (Fin.castAdd u j, x j) := by
      simp [completeEdges]
    by_cases hx : ∀ i j : Fin t, i < j → G.Adj (Fin.castAdd u i, x i) (Fin.castAdd u j, x j)
    · simp only [ite_eq_left hx, ite_eq_left (heq.mpr hx)]
    · simp only [ite_eq_right hx, ite_eq_right (fun hr => hx (heq.mp hr))]
  rw [hcard, baseDensity, SharedBasePattern.product_base]
  exact h
end Erdos1017.MultipartiteExtension
end
end
-- MultipartiteExtensionConcentration
section
noncomputable section
namespace Erdos1017.MultipartiteExtension
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {t u : ℕ}
def prediction (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] : ℝ :=
  (Fintype.card A : ℝ) ^ u * extensionDensity G
omit [DecidableEq A] in
theorem prediction_bounds (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] :
    0 ≤ prediction G ∧ prediction G ≤ (Fintype.card A : ℝ) ^ u := by
  have h0 : ∀ e ∈ SharedBasePattern.extensionEdges t u,
      0 ≤ (G.edgeDensity (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2) : ℝ) := by
    intro e _
    exact_mod_cast G.edgeDensity_nonneg (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2)
  have h1 : extensionDensity G ≤ 1 := Finset.prod_le_one₀ h0 (by
    intro e _
    exact_mod_cast G.edgeDensity_le_one (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2))
  exact ⟨mul_nonneg (by positivity) (Finset.prod_nonneg h0),
    mul_le_of_le_one_right (by positivity) h1⟩
theorem exceptional_extension_bound (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hreg : ∀ i j : Fin (t + u), i < j →
      G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j)) :
    τ ^ 2 * (((bases G).filter (fun x =>
      τ ≤ |CliqueExtension.count (extensionRelation G) x - prediction G|)).card : ℝ) ≤
      ε * (Fintype.card A : ℝ) ^ (t + u + u) *
        ((SharedBasePattern.edges t u).card + 2 * (completeEdges (t + u)).card +
          3 * (completeEdges t).card : ℝ) := by
  let n : ℝ := Fintype.card A
  let μ := prediction G
  let ν := n ^ t * baseDensity G
  let e₀ := (completeEdges t).card * ε * n ^ t
  let e₁ := (completeEdges (t + u)).card * ε * n ^ (t + u)
  let e₂ := (SharedBasePattern.edges t u).card * ε * n ^ (t + u + u)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hμ : 0 ≤ μ ∧ μ ≤ n ^ u := prediction_bounds G
  have he₀ : 0 ≤ e₀ := by dsimp [e₀]; positivity
  have he₁ : 0 ≤ e₁ := by dsimp [e₁]; positivity
  have hbase : |((bases G).card : ℝ) - ν| ≤ e₀ := base_count_error G hε hreg
  have hfirst : |(∑ x ∈ bases G, CliqueExtension.count (extensionRelation G) x) - ν * μ| ≤ e₁ := by
    rw [sum_bases_count]
    have h := first_moment_error G hε hreg
    rw [SharedBasePattern.product_complete] at h
    simpa only [ν, μ, prediction, baseDensity, extensionDensity, n, e₁, pow_add,
      mul_assoc, mul_left_comm, mul_comm] using h
  have hsecond : |(∑ x ∈ bases G, CliqueExtension.count (extensionRelation G) x ^ 2) - ν * μ ^ 2| ≤ e₂ := by
    rw [sum_bases_count_sq]
    have h := second_moment_error G hε hreg
    rw [SharedBasePattern.product_double_factor t u
      (fun e => (G.edgeDensity (MultipartiteCounting.part e.1)
        (MultipartiteCounting.part e.2) : ℝ))] at h
    simpa only [ν, μ, prediction, baseDensity, extensionDensity, n, e₂, pow_add,
      mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using h
  have hb := abs_le.mp hbase
  have hf := abs_le.mp hfirst
  have hs := abs_le.mp hsecond
  have hfirst' : (bases G).card * μ - (e₁ + μ * e₀) ≤
      ∑ x ∈ bases G, CliqueExtension.count (extensionRelation G) x := by
    have hmul := mul_le_mul_of_nonneg_right hb.2 hμ.1
    nlinarith
  have hsecond' : (∑ x ∈ bases G, ∑ y, ∑ z,
      if extensionRelation G x y ∧ extensionRelation G x z then (1 : ℝ) else 0) ≤
      (bases G).card * μ ^ 2 + (e₂ + μ ^ 2 * e₀) := by
    simp_rw [← CliqueExtension.count_sq]
    have hmul := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg μ)
    nlinarith
  have hc := CliqueExtension.exceptional_bases_le (extensionRelation G) (bases G)
    μ τ (e₁ + μ * e₀) (e₂ + μ ^ 2 * e₀) hμ.1 hτ hfirst' hsecond'
  have hm₁ := mul_le_mul_of_nonneg_right hμ.2 he₁
  have hm₂ : μ ^ 2 * e₀ ≤ (n ^ u) ^ 2 * e₀ := by
    apply mul_le_mul_of_nonneg_right _ he₀
    nlinarith [pow_nonneg hn u]
  calc
    _ ≤ (e₂ + μ ^ 2 * e₀) + 2 * μ * (e₁ + μ * e₀) := hc
    _ ≤ e₂ + 2 * n ^ u * e₁ + 3 * (n ^ u) ^ 2 * e₀ := by nlinarith
    _ = _ := by dsimp [e₀, e₁, e₂, n]; simp only [pow_add, pow_two]; ring
end Erdos1017.MultipartiteExtension
end
end
-- MultipartiteTypicalExtensions
section
noncomputable section
namespace Erdos1017.MultipartiteExtension
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {t u : ℕ}
def errorCoefficient (t u : ℕ) : ℝ :=
  (SharedBasePattern.edges t u).card + 2 * (completeEdges (t + u)).card +
    3 * (completeEdges t).card
omit [DecidableEq A] in
theorem prediction_lower (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i j : Fin (t + u), i < j →
      δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j)) :
    (Fintype.card A : ℝ) ^ u * δ ^ (SharedBasePattern.extensionEdges t u).card ≤ prediction G := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Finset.prod_le_prod₀
    (s := SharedBasePattern.extensionEdges t u) (f := fun _ => δ)
    (g := fun e => (G.edgeDensity (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2) : ℝ))
    (fun _ _ => hδ) (by
      intro e he
      exact hd _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  simpa only [Finset.prod_const, extensionDensity] using h
theorem relative_exception_bound (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {ε δ γ ζ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hγ : 0 < γ)
    (htolerance : ε * errorCoefficient t u ≤
      ζ * γ ^ 2 * (δ ^ (SharedBasePattern.extensionEdges t u).card) ^ 2)
    (hreg : ∀ i j : Fin (t + u), i < j →
      G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j))
    (hd : ∀ i j : Fin (t + u), i < j →
      δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j)) :
    (((bases G).filter (fun x => γ * prediction G ≤
      |CliqueExtension.count (extensionRelation G) x - prediction G|)).card : ℝ) ≤
      ζ * (Fintype.card A : ℝ) ^ t := by
  let n : ℝ := Fintype.card A
  let D := δ ^ (SharedBasePattern.extensionEdges t u).card
  let M := ((bases G).filter (fun x => γ * prediction G ≤
    |CliqueExtension.count (extensionRelation G) x - prediction G|)).card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hD : 0 < D := pow_pos hδ _
  have hμ := prediction_bounds G
  have hlower : n ^ u * D ≤ prediction G := prediction_lower G hδ.le hd
  have hraw := exceptional_extension_bound G hε (mul_nonneg hγ.le hμ.1) hreg
  have hscale : (γ * n ^ u * D) ^ 2 ≤ (γ * prediction G) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlower hγ.le
    have hpos : 0 ≤ γ * n ^ u * D := by positivity
    nlinarith
  have hscale' := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg M)
  have htol := mul_le_mul_of_nonneg_right htolerance (pow_nonneg hn.le (t + u + u))
  apply le_of_mul_le_mul_left (a := (γ * n ^ u * D) ^ 2) ?_ (by positivity)
  calc
    _ ≤ (γ * prediction G) ^ 2 * M := hscale'
    _ ≤ ε * n ^ (t + u + u) * errorCoefficient t u := hraw
    _ ≤ (ζ * γ ^ 2 * D ^ 2) * n ^ (t + u + u) := by nlinarith [htol]
    _ = _ := by simp only [pow_add, pow_two]; ring
theorem exists_extension_tolerance (t u : ℕ) (δ γ ζ : ℝ)
    (hδ : 0 < δ) (hγ : 0 < γ) (hζ : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ), 0 < n →
      ∀ (G : SimpleGraph (Fin (t + u) × Fin n)) [DecidableRel G.Adj]
        (ε : ℝ), 0 ≤ ε → ε < ε₀ →
        (∀ i j : Fin (t + u), i < j →
          G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j)) →
        (∀ i j : Fin (t + u), i < j →
          δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j)) →
        (((bases G).filter (fun x => γ * prediction G ≤
          |CliqueExtension.count (extensionRelation G) x - prediction G|)).card : ℝ) ≤
            ζ * (n : ℝ) ^ t := by
  let C := errorCoefficient t u
  let D := δ ^ (SharedBasePattern.extensionEdges t u).card
  let ε₀ := ζ * γ ^ 2 * D ^ 2 / (C + 1)
  have hC : 0 ≤ C := by dsimp [C, errorCoefficient]; positivity
  have hD : 0 < D := pow_pos hδ _
  have hden : 0 < C + 1 := by linarith
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro n hn G _ ε hε hsmall hreg hd
  let : NeZero n := ⟨by omega⟩
  have htol : ε * C ≤ ζ * γ ^ 2 * D ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hsmall hden
    have heq : ε₀ * (C + 1) = ζ * γ ^ 2 * D ^ 2 := by
      dsimp [ε₀]
      exact div_mul_cancel₀ _ (ne_of_gt hden)
    rw [heq] at hmul
    nlinarith
  simpa only [Fintype.card_fin] using relative_exception_bound G hε hδ hγ htol hreg hd
end Erdos1017.MultipartiteExtension
end
end
-- ThinningTypicalBases
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u : ℕ}
def typicalBases (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (γ : ℝ) : Finset (Fin t → A) :=
  (MultipartiteExtension.bases G).filter (fun x =>
    |CliqueExtension.count (MultipartiteExtension.extensionRelation G) x -
      MultipartiteExtension.prediction G| < γ * MultipartiteExtension.prediction G)
end Erdos1017.TransversalThinning
end
end
-- NormalizedThinningMean
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u : ℕ}
def pairDensity (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (e : Fin (t + u) × Fin (t + u)) : ℝ :=
  G.edgeDensity (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2)
def normalizedProbability (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (α : ℝ) (e : Fin (t + u) × Fin (t + u)) : ℝ :=
  if e.1 = e.2 then 0 else α / pairDensity G e
def degreeScale (n u m : ℕ) (α : ℝ) : ℝ := (n : ℝ) ^ u * α ^ m
omit [DecidableEq A] in
theorem normalizedProbability_bounds (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {α δ : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (t + u), i < j → δ ≤ pairDensity G (i, j))
    (e : Fin (t + u) × Fin (t + u)) :
    0 ≤ normalizedProbability G α e ∧ normalizedProbability G α e ≤ 1 := by
  by_cases he : e.1 = e.2
  · simp only [normalizedProbability, ite_eq_left he]
    norm_num
  · have hfloor : δ ≤ pairDensity G e := by
      rcases lt_or_gt_of_ne he with hlt | hgt
      · exact hd _ _ hlt
      · simpa only [pairDensity, SimpleGraph.edgeDensity_comm] using hd _ _ hgt
    have hpos : 0 < pairDensity G e := hδ.trans_le hfloor
    rw [normalizedProbability, ite_eq_right he]
    exact ⟨div_nonneg hα hpos.le, (div_le_one hpos).mpr (hαδ.trans hfloor)⟩
omit [DecidableEq A] in
theorem prediction_normalized (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (α : ℝ)
    (hd : ∀ i j : Fin (t + u), i < j → 0 < pairDensity G (i, j)) :
    MultipartiteExtension.prediction G * extensionProbability (normalizedProbability G α) =
      degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges t u).card α := by
  have hpoint (e : Fin (t + u) × Fin (t + u)) (he : e ∈ SharedBasePattern.extensionEdges t u) :
      pairDensity G e * normalizedProbability G α e = α := by
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hpos := hd _ _ hlt
    rw [normalizedProbability, ite_eq_right hlt.ne]
    exact mul_div_cancel₀ α hpos.ne'
  unfold MultipartiteExtension.prediction MultipartiteExtension.extensionDensity extensionProbability degreeScale
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  change (Fintype.card A : ℝ) ^ u * (∏ e ∈ SharedBasePattern.extensionEdges t u,
    pairDensity G e * normalizedProbability G α e) = _
  rw [Finset.prod_congr rfl hpoint, Finset.prod_const]
theorem mean_le_uniform_multiplier [Nonempty A]
    (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (t + u), i < j → δ ≤ pairDensity G (i, j))
    (x : Fin t → A) :
    BernoulliFamily.mean (extensions G x) (support x) (partProbability (normalizedProbability G α)) ≤
      (1 + (δ ^ (SharedBasePattern.extensionEdges t u).card)⁻¹) *
        degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges t u).card α := by
  let m := (SharedBasePattern.extensionEdges t u).card
  let q := normalizedProbability G α
  let P := extensionProbability q
  have hP : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro e _
    dsimp [q, normalizedProbability]
    split_ifs
    · exact le_rfl
    · apply div_nonneg hα
      dsimp only [pairDensity]
      exact_mod_cast G.edgeDensity_nonneg _ _
  have hcard : ((extensions G x).card : ℝ) ≤ (Fintype.card A : ℝ) ^ u := by
    exact_mod_cast family_card_le (extensions G x)
  have hμ := mul_le_mul_of_nonneg_right hcard hP
  have hpred := MultipartiteExtension.prediction_lower G hδ.le hd
  have hpred' := mul_le_mul_of_nonneg_right hpred hP
  have hnorm := prediction_normalized G α (fun i j hij => hδ.trans_le (hd i j hij))
  have hD : 0 ≤ degreeScale (Fintype.card A) u m α := by dsimp [degreeScale]; positivity
  have hδm : 0 < δ ^ m := pow_pos hδ _
  have hbound : (Fintype.card A : ℝ) ^ u * P ≤
      (δ ^ m)⁻¹ * degreeScale (Fintype.card A) u m α := by
    rw [hnorm] at hpred'
    rw [mul_comm ((δ ^ m)⁻¹)]
    apply (le_mul_inv_iff₀ hδm).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hpred'
  rw [mean_partProbability]
  change ((extensions G x).card : ℝ) * P ≤ _
  have hfinal := hμ.trans hbound
  nlinarith
theorem typical_mean_close (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (α γ : ℝ) (hα : 0 ≤ α)
    (hd : ∀ i j : Fin (t + u), i < j → 0 < pairDensity G (i, j))
    (x : Fin t → A) (hx : x ∈ typicalBases G γ) :
    |BernoulliFamily.mean (extensions G x) (support x) (partProbability (normalizedProbability G α)) -
      degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges t u).card α| ≤
      γ * degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges t u).card α := by
  let q := normalizedProbability G α
  have hq : 0 ≤ extensionProbability q := by
    apply Finset.prod_nonneg
    intro e he
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    change 0 ≤ normalizedProbability G α e
    rw [normalizedProbability, ite_eq_right hlt.ne]
    exact div_nonneg hα (hd _ _ hlt).le
  have htyp := (Finset.mem_filter.mp hx).2
  have h := mul_le_mul_of_nonneg_right htyp.le hq
  rw [mean_partProbability, extensions_card]
  rw [← prediction_normalized G α hd, ← sub_mul, abs_mul, abs_of_nonneg hq]
  nlinarith
end Erdos1017.TransversalThinning
end
end
-- RetainedBaseCounts
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
open TransversalClique
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
omit [Fintype A] in
theorem baseSupport_two_disjoint (x y : Fin 2 → A) (hxy : x ≠ y) :
    Disjoint (baseSupport (u := u) x) (baseSupport y) := by
  rw [baseSupport_two, baseSupport_two, Finset.disjoint_singleton]
  exact (baseEdge_injective (u := u)).ne hxy
theorem retainedBases_variance_le (B : Finset (Fin 2 → A))
    (p : Coordinate (2 + u) A → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    (∑ X, CliqueSampling.weight p X *
      (((retainedBases B X).card : ℝ) - BernoulliFamily.mean B (baseSupport (u := u)) p) ^ 2) ≤ B.card := by
  apply (BernoulliFamily.variance_le B (baseSupport (u := u)) p hp 1 ?_).trans (by simp)
  intro x _
  have hsub : B.filter (fun y => ¬Disjoint (baseSupport (u := u) x) (baseSupport y)) ⊆ {x} := by
    intro y hy
    apply Finset.mem_singleton.mpr
    by_contra hxy
    exact (Finset.mem_filter.mp hy).2 (baseSupport_two_disjoint x y (fun h => hxy h.symm))
  exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
omit [DecidableEq A] in
theorem mem_part_iff {k : ℕ} (i : Fin k) (v : Fin k × A) :
    v ∈ MultipartiteCounting.part i ↔ v.1 = i := by
  rcases v with ⟨j, a⟩
  simp [MultipartiteCounting.part, eq_comm]
omit [DecidableEq A] in
theorem bases_two_card (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj] :
    (MultipartiteExtension.bases (t := 2) G).card =
      (G.interedges (MultipartiteCounting.part (Fin.castAdd u 0))
        (MultipartiteCounting.part (Fin.castAdd u 1))).card := by
  apply Finset.card_bij (fun x _ => baseEdge (u := u) x)
  · intro x hx
    have hbase := (Finset.mem_filter.mp hx).2
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨(mem_part_iff _ _).mpr rfl, (mem_part_iff _ _).mpr rfl, hbase 0 1 (by decide)⟩
  · intro x _ y _ h
    exact baseEdge_injective h
  · intro v hv
    obtain ⟨hleft, hright, hadj⟩ := (G.mem_interedges_iff).mp hv
    have hleft := (mem_part_iff _ _).mp hleft
    have hright := (mem_part_iff _ _).mp hright
    let x : Fin 2 → A := fun i => if i = 0 then v.1.2 else v.2.2
    have heq : baseEdge (u := u) x = v := by
      apply Prod.ext
      · exact Prod.ext hleft.symm (by simp [baseEdge, x])
      · exact Prod.ext hright.symm (by simp [baseEdge, x])
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
    have hAdj : G.Adj (Fin.castAdd u 0, x 0) (Fin.castAdd u 1, x 1) := by
      change G.Adj (Fin.castAdd u 0, v.1.2) (Fin.castAdd u 1, v.2.2)
      convert hadj using 1
      · exact Prod.ext hleft.symm rfl
      · exact Prod.ext hright.symm rfl
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact hAdj | (simp only [Fin.lt_def] at hij; omega)
omit [DecidableEq A] in
theorem bases_two_card_density [Nonempty A]
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj] :
    ((MultipartiteExtension.bases (t := 2) G).card : ℝ) =
      (Fintype.card A : ℝ) ^ 2 * pairDensity G (Fin.castAdd u 0, Fin.castAdd u 1) := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hdensity : pairDensity G (Fin.castAdd u 0, Fin.castAdd u 1) =
      ((MultipartiteExtension.bases (t := 2) G).card : ℝ) / (Fintype.card A : ℝ) ^ 2 := by
    rw [bases_two_card]
    simp only [pairDensity, SimpleGraph.edgeDensity, Rel.edgeDensity, MultipartiteCounting.part,
      Finset.card_map, Finset.card_univ, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, pow_two,
      SimpleGraph.interedges]
  rw [hdensity]
  field_simp
theorem normalized_retainedBases_expectation [Nonempty A]
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj] (α : ℝ)
    (hdensity : 0 < pairDensity G (Fin.castAdd u 0, Fin.castAdd u 1)) :
    (∑ X, CliqueSampling.weight (partProbability (normalizedProbability G α)) X *
      ((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ)) =
      α * (Fintype.card A : ℝ) ^ 2 := by
  rw [retainedBases_expectation, bases_two_card_density]
  have hcomplete : MultipartiteExtension.completeEdges 2 = {(0, 1)} := by decide
  simp only [baseProbability, hcomplete, Finset.prod_singleton, normalizedProbability]
  rw [ite_eq_right (by intro h; have hval := congrArg Fin.val h; change (0 : ℕ) = 1 at hval; omega)]
  field_simp [hdensity.ne']
end Erdos1017.TransversalThinning
end
end
-- ThinningBaseSelection
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
omit [DecidableEq A] [Nonempty A] in
theorem normalized_baseProbability_le (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hd : δ ≤ pairDensity G (Fin.castAdd u 0, Fin.castAdd u 1)) :
    baseProbability (t := 2) (normalizedProbability G α) ≤ α / δ := by
  have hcomplete : MultipartiteExtension.completeEdges 2 = {(0, 1)} := by decide
  have hne : Fin.castAdd u (0 : Fin 2) ≠ Fin.castAdd u 1 := by
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  simp only [baseProbability, hcomplete, Finset.prod_singleton, normalizedProbability, ite_eq_right hne]
  apply (div_le_div_iff₀ (hδ.trans_le hd) hδ).mpr
  nlinarith [mul_nonneg hα (sub_nonneg.mpr hd)]
def baseSamplingScore (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (B : Finset (Fin 2 → A)) (α a b c : ℝ) (X : Coordinate (2 + u) A → Bool) : ℝ :=
  (((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ) -
      α * (Fintype.card A : ℝ) ^ 2) ^ 2 / a ^ 2 +
    ((retainedBases B X).card : ℝ) / b +
    retainedSquaredError (extensions G) (partProbability (normalizedProbability G α)) X / c
def baseSamplingBudget (n u : ℕ) (α δ ζ a b c : ℝ) : ℝ :=
  (n : ℝ) ^ 2 / a ^ 2 + ((α / δ) * ζ * (n : ℝ) ^ 2) / b +
    ((α / δ) * (n : ℝ) ^ 2 * ((n : ℝ) ^ u * ((u : ℝ) * (n : ℝ) ^ (u - 1)))) / c
theorem baseSamplingScore_expectation
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    {α δ ζ : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (2 + u), i < j → δ ≤ pairDensity G (i, j))
    (B : Finset (Fin 2 → A)) (hB : (B.card : ℝ) ≤ ζ * (Fintype.card A : ℝ) ^ 2)
    (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    (∑ X, CliqueSampling.weight (partProbability (normalizedProbability G α)) X *
      baseSamplingScore G B α a b c X) ≤
      baseSamplingBudget (Fintype.card A) u α δ ζ a b c := by
  classical
  let q := normalizedProbability G α
  let p : Coordinate (2 + u) A → ℝ := partProbability q
  let n : ℝ := Fintype.card A
  let Q := MultipartiteExtension.bases (t := 2) G
  let Z (X : Coordinate (2 + u) A → Bool) : ℝ :=
    (((retainedBases Q X).card : ℝ) - α * n ^ 2) ^ 2 / a ^ 2 +
      ((retainedBases B X).card : ℝ) / b + retainedSquaredError (extensions G) p X / c
  have hprob : ∀ v, 0 ≤ p v ∧ p v ≤ 1 := fun v => normalizedProbability_bounds G hα hαδ hδ hd _
  have hd0 := hd (Fin.castAdd u 0) (Fin.castAdd u 1) (by change (0 : ℕ) < 1; omega)
  have hpbase := normalized_baseProbability_le G hα hδ hd0
  have hmean : BernoulliFamily.mean Q (baseSupport (u := u)) p = α * n ^ 2 := by
    rw [← BernoulliFamily.expectation]
    exact normalized_retainedBases_expectation G α (hδ.trans_le hd0)
  have horder := retainedBases_variance_le Q p hprob
  rw [hmean] at horder
  have hQ : (Q.card : ℝ) ≤ n ^ 2 := by
    have h := Finset.card_le_card (Finset.subset_univ Q)
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
      (show (Q.card : ℝ) ≤ Fintype.card (Fin 2 → A) by exact_mod_cast h)
  have horder := horder.trans hQ
  have hbad : (∑ X, CliqueSampling.weight p X * ((retainedBases B X).card : ℝ)) ≤
      (α / δ) * ζ * n ^ 2 := by
    rw [retainedBases_expectation]
    have hmul := mul_le_mul_of_nonneg_left hpbase (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
    have hmul' := mul_le_mul_of_nonneg_right hB (div_nonneg hα hδ.le)
    dsimp only [q, n] at *
    nlinarith
  have hsquare := retainedSquaredError_expectation_le (extensions G) q
    (fun e => normalizedProbability_bounds G hα hαδ hδ hd e)
  have hsquare' : (∑ X, CliqueSampling.weight p X * retainedSquaredError (extensions G) p X) ≤
      (α / δ) * n ^ 2 * (n ^ u * ((u : ℝ) * n ^ (u - 1))) := by
    apply hsquare.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpbase (by positivity)) (by positivity)
  change (∑ X, CliqueSampling.weight p X * Z X) ≤ _
  have hEZ : (∑ X, CliqueSampling.weight p X * Z X) ≤
      n ^ 2 / a ^ 2 + ((α / δ) * ζ * n ^ 2) / b +
        ((α / δ) * n ^ 2 * (n ^ u * ((u : ℝ) * n ^ (u - 1)))) / c := by
    have h1 := div_le_div_of_nonneg_right horder (sq_nonneg a)
    have h2 := div_le_div_of_nonneg_right hbad hb.le
    have h3 := div_le_div_of_nonneg_right hsquare' hc.le
    have hexpand : (∑ X, CliqueSampling.weight p X * Z X) =
        (∑ X, CliqueSampling.weight p X * (((retainedBases Q X).card : ℝ) - α * n ^ 2) ^ 2) / a ^ 2 +
        (∑ X, CliqueSampling.weight p X * ((retainedBases B X).card : ℝ)) / b +
        (∑ X, CliqueSampling.weight p X * retainedSquaredError (extensions G) p X) / c := by
      simp only [Z, mul_add, mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hexpand]
    exact add_le_add (add_le_add h1 h2) h3
  exact hEZ
theorem exists_base_sampling_control
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    {α δ ζ : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (2 + u), i < j → δ ≤ pairDensity G (i, j))
    (B : Finset (Fin 2 → A)) (hB : (B.card : ℝ) ≤ ζ * (Fintype.card A : ℝ) ^ 2)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbudget : (Fintype.card A : ℝ) ^ 2 / a ^ 2 +
      ((α / δ) * ζ * (Fintype.card A : ℝ) ^ 2) / b +
      ((α / δ) * (Fintype.card A : ℝ) ^ 2 *
        ((Fintype.card A : ℝ) ^ u * ((u : ℝ) * (Fintype.card A : ℝ) ^ (u - 1)))) / c < 1) :
    ∃ X : Coordinate (2 + u) A → Bool,
      |((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ) -
        α * (Fintype.card A : ℝ) ^ 2| < a ∧
      ((retainedBases B X).card : ℝ) < b ∧
      retainedSquaredError (extensions G) (partProbability (normalizedProbability G α)) X < c := by
  classical
  let q := normalizedProbability G α
  let p : Coordinate (2 + u) A → ℝ := partProbability q
  let n : ℝ := Fintype.card A
  let Q := MultipartiteExtension.bases (t := 2) G
  let Z (X : Coordinate (2 + u) A → Bool) : ℝ :=
    (((retainedBases Q X).card : ℝ) - α * n ^ 2) ^ 2 / a ^ 2 +
      ((retainedBases B X).card : ℝ) / b + retainedSquaredError (extensions G) p X / c
  have hprob : ∀ v, 0 ≤ p v ∧ p v ≤ 1 := fun v => normalizedProbability_bounds G hα hαδ hδ hd _
  have hEZ : (∑ X, CliqueSampling.weight p X * Z X) < 1 :=
    (baseSamplingScore_expectation G hα hαδ hδ hd B hB a b c hb hc).trans_lt hbudget
  obtain ⟨X, hX⟩ : ∃ X, Z X < 1 := by
    by_contra h
    push Not at h
    have hsum : 1 ≤ ∑ X, CliqueSampling.weight p X * Z X := by
      calc
        1 = ∑ X, CliqueSampling.weight p X := (CliqueSampling.bernoulli_total p).symm
        _ ≤ _ := Finset.sum_le_sum (fun X _ => by
          simpa using mul_le_mul_of_nonneg_left (h X) (CliqueSampling.weight_nonneg p hprob X))
    exact (not_lt_of_ge hsum) hEZ
  have h0 : 0 ≤ (((retainedBases Q X).card : ℝ) - α * n ^ 2) ^ 2 / a ^ 2 := by positivity
  have h1 : 0 ≤ ((retainedBases B X).card : ℝ) / b := by positivity
  have h2 : 0 ≤ retainedSquaredError (extensions G) p X / c := by
    apply div_nonneg _ hc.le
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg _ (sq_nonneg _)
    unfold BernoulliPresence.present
    split_ifs <;> norm_num
  change _ + _ + _ < 1 at hX
  refine ⟨X, ?_, ?_, ?_⟩
  · have hsq : (((retainedBases Q X).card : ℝ) - α * n ^ 2) ^ 2 < a ^ 2 :=
      (div_lt_one (sq_pos_of_pos ha)).mp (by linarith)
    nlinarith [sq_abs (((retainedBases Q X).card : ℝ) - α * n ^ 2),
      abs_nonneg (((retainedBases Q X).card : ℝ) - α * n ^ 2)]
  · exact (div_lt_one hb).mp (by linarith)
  · exact (div_lt_one hc).mp (by linarith)
end Erdos1017.TransversalThinning
end
end
-- GraphRelabelRegularity
section
noncomputable section
namespace Erdos1017.GraphRelabel
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
omit [DecidableEq V] [DecidableEq W] in
theorem edgeDensity_comap (G : SimpleGraph W) [DecidableRel G.Adj]
    (e : V ≃ W) (s t : Finset V) :
    (G.comap e).edgeDensity s t = G.edgeDensity (s.map e.toEmbedding) (t.map e.toEmbedding) := by
  have hinter : ((G.comap e).interedges s t).map (e.toEmbedding.prodMap e.toEmbedding) =
      G.interedges (s.map e.toEmbedding) (t.map e.toEmbedding) := by
    ext v
    simp only [Finset.mem_map, SimpleGraph.mem_interedges_iff, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩
    · rintro ⟨⟨a, ha, hleft⟩, ⟨b, hb, hright⟩, hab⟩
      refine ⟨(a, b), ⟨ha, hb, ?_⟩, ?_⟩
      · change e a = v.1 at hleft
        change e b = v.2 at hright
        rw [hleft, hright]
        exact hab
      · exact Prod.ext hleft hright
  have hcard := congrArg Finset.card hinter
  simp only [Finset.card_map, SimpleGraph.interedges] at hcard
  simp only [SimpleGraph.edgeDensity, Rel.edgeDensity, hcard, Finset.card_map]
omit [DecidableEq V] [DecidableEq W] in
theorem isUniform_comap (G : SimpleGraph W) [DecidableRel G.Adj]
    (e : V ≃ W) (s t : Finset V) (ε : ℝ)
    (h : G.IsUniform ε (s.map e.toEmbedding) (t.map e.toEmbedding)) :
    (G.comap e).IsUniform ε s t := by
  intro s' hs t' ht hs' ht'
  have hreg := h (Finset.map_subset_map.mpr hs) (Finset.map_subset_map.mpr ht)
    (by simpa only [Finset.card_map] using hs') (by simpa only [Finset.card_map] using ht')
  simpa only [edgeDensity_comap] using hreg
end Erdos1017.GraphRelabel
namespace Erdos1017.MultipartiteCounting
variable {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ}
def roleEquiv (σ : Equiv.Perm (Fin k)) : (Fin k × A) ≃ (Fin k × A) :=
  Equiv.prodCongr σ (Equiv.refl A)
omit [Fintype A] [DecidableEq A] in
theorem roleEquiv_refl : roleEquiv (A := A) (Equiv.refl (Fin k)) = Equiv.refl (Fin k × A) := by
  ext v <;> rfl
omit [DecidableEq A] in
theorem part_map_roleEquiv (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (part (A := A) i).map (roleEquiv σ).toEmbedding = part (σ i) := by
  ext ⟨j, a⟩
  simp [part, roleEquiv, Equiv.eq_symm_apply]
omit [DecidableEq A] in
theorem role_regular (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin k)) (ε : ℝ)
    (h : ∀ i j : Fin k, i < j → G.IsUniform ε (part i) (part j))
    (i j : Fin k) (hij : i < j) :
    (G.comap (roleEquiv σ)).IsUniform ε (part i) (part j) := by
  apply GraphRelabel.isUniform_comap
  rw [part_map_roleEquiv, part_map_roleEquiv]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hgt
  · exact h _ _ hlt
  · exact (h _ _ hgt).symm
omit [DecidableEq A] in
theorem role_density (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin k)) (δ : ℝ)
    (h : ∀ i j : Fin k, i < j → δ ≤ G.edgeDensity (part i) (part j))
    (i j : Fin k) (hij : i < j) :
    δ ≤ (G.comap (roleEquiv σ)).edgeDensity (part i) (part j) := by
  rw [GraphRelabel.edgeDensity_comap, part_map_roleEquiv, part_map_roleEquiv]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hgt
  · exact h _ _ hlt
  · rw [SimpleGraph.edgeDensity_comm]
    exact h _ _ hgt
end Erdos1017.MultipartiteCounting
end
end
-- ThinningRoleEquiv
section
noncomputable section
namespace Erdos1017.TransversalThinning
variable {k : ℕ} {A : Type*}
def roleCoordinate (σ : Equiv.Perm (Fin k)) (v : Coordinate k A) : Coordinate k A :=
  if (v.1.1 < v.2.1 ↔ σ v.1.1 < σ v.2.1) then
    ((σ v.1.1, v.1.2), (σ v.2.1, v.2.2))
  else ((σ v.2.1, v.2.2), (σ v.1.1, v.1.2))
theorem roleCoordinate_leftInverse (σ : Equiv.Perm (Fin k)) :
    Function.LeftInverse (roleCoordinate (A := A) σ.symm) (roleCoordinate σ) := by
  rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩
  by_cases hij : i < j
  · by_cases hσ : σ i < σ j
    · simp [roleCoordinate, hij, hσ]
    · have hσ' : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hσ) (σ.injective.ne hij.ne).symm
      have hji : ¬j < i := not_lt_of_ge hij.le
      simp [roleCoordinate, hij, hσ, hσ', hji]
  · by_cases hσ : σ i < σ j
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (fun h => hσ.ne (by rw [h]))
      have hσ' : ¬σ j < σ i := not_lt_of_ge hσ.le
      simp [roleCoordinate, hij, hσ, hσ', hji]
    · simp [roleCoordinate, hij, hσ]
def roleCoordinateEquiv (σ : Equiv.Perm (Fin k)) : Coordinate k A ≃ Coordinate k A where
  toFun := roleCoordinate σ
  invFun := roleCoordinate σ.symm
  left_inv := roleCoordinate_leftInverse σ
  right_inv := by
    intro v
    simpa only [Equiv.symm_symm] using roleCoordinate_leftInverse (A := A) σ.symm v
theorem roleCoordinateEquiv_refl (v : Coordinate k A) :
    roleCoordinateEquiv (Equiv.refl (Fin k)) v = v := by
  simp [roleCoordinateEquiv, roleCoordinate]
theorem roleCoordinate_of_lt (σ : Equiv.Perm (Fin k)) (v : Coordinate k A) (hv : v.1.1 < v.2.1) :
    roleCoordinate σ v = if σ v.1.1 < σ v.2.1 then
      ((σ v.1.1, v.1.2), (σ v.2.1, v.2.2))
    else ((σ v.2.1, v.2.2), (σ v.1.1, v.1.2)) := by
  simp only [roleCoordinate, hv, true_iff]
end Erdos1017.TransversalThinning
end
end
-- BernoulliReindex
section
noncomputable section
namespace Erdos1017.CliqueSampling
open scoped BigOperators
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
theorem expectation_reindex (e : V ≃ W) (p : W → ℝ) (f : (V → Bool) → ℝ) :
    (∑ X : W → Bool, weight p X * f (fun v => X (e v))) =
      ∑ Y : V → Bool, weight (fun v => p (e v)) Y * f Y := by
  let E := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  apply Fintype.sum_equiv E
  intro X
  have hweight : weight p X = weight (fun v => p (e v)) (E X) := by
    apply Fintype.prod_equiv e.symm
    intro w
    simp only [E, Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
  have heq : E X = fun v => X (e v) := by rfl
  rw [hweight, heq]
end Erdos1017.CliqueSampling
end
end
-- ThinningRoleTransport
section
noncomputable section
namespace Erdos1017.TransversalThinning
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
omit [Fintype A] [DecidableEq A] in
theorem thinned_role_comap (G : SimpleGraph (Fin k × A))
    (σ : Equiv.Perm (Fin k)) (X : Coordinate k A → Bool) :
    (thinned G X).comap (MultipartiteCounting.roleEquiv σ) =
      thinned (G.comap (MultipartiteCounting.roleEquiv σ))
        (fun v => X (roleCoordinateEquiv σ v)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i < j
  · by_cases hσ : σ i < σ j
    · simp [thinned, MultipartiteCounting.roleEquiv, roleCoordinateEquiv, roleCoordinate,
        hij, hσ, not_lt_of_ge hij.le, not_lt_of_ge hσ.le]
    · have hσ' : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hσ) (σ.injective.ne hij.ne).symm
      simp [thinned, MultipartiteCounting.roleEquiv, roleCoordinateEquiv, roleCoordinate,
        hij, hσ, hσ', not_lt_of_ge hij.le]
  · by_cases hji : j < i
    · by_cases hσ : σ i < σ j
      · simp [thinned, MultipartiteCounting.roleEquiv, roleCoordinateEquiv, roleCoordinate,
          hij, hji, hσ, not_lt_of_ge hσ.le]
      · have hσ' : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hσ) (σ.injective.ne hji.ne.symm).symm
        simp [thinned, MultipartiteCounting.roleEquiv, roleCoordinateEquiv, roleCoordinate,
          hij, hji, hσ, hσ']
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp [thinned, MultipartiteCounting.roleEquiv]
end Erdos1017.TransversalThinning
end
end
-- TransversalRoleHypergraph
section
noncomputable section
namespace Erdos1017.TransversalThinning
variable {k : ℕ} {A : Type*}
theorem roleCoordinate_lt_iff (σ : Equiv.Perm (Fin k)) (v : Coordinate k A) :
    (roleCoordinate σ v).1.1 < (roleCoordinate σ v).2.1 ↔ v.1.1 < v.2.1 := by
  rcases v with ⟨⟨i, a⟩, ⟨j, b⟩⟩
  by_cases hij : i < j
  · by_cases hσ : σ i < σ j
    · simp [roleCoordinate, hij, hσ]
    · have hσ' : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hσ) (σ.injective.ne hij.ne).symm
      simp [roleCoordinate, hij, hσ, hσ']
  · by_cases hσ : σ i < σ j
    · simp [roleCoordinate, hij, hσ, not_lt_of_ge hσ.le]
    · simp [roleCoordinate, hij, hσ]
end Erdos1017.TransversalThinning
namespace Erdos1017.TransversalClique
open TransversalThinning
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
omit [DecidableEq A] in
theorem mem_assignments_distinct (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (X : Fin k → A) : X ∈ assignments G ↔
      ∀ i j : Fin k, i ≠ j → G.Adj (i, X i) (j, X j) := by
  rw [mem_assignments_iff]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact h i j hij
    · exact (h j i hji).symm
  · intro h i j hij
    exact h i j hij.ne
omit [DecidableEq A] in
theorem assignments_role_iff (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin k)) (X : Fin k → A) :
    X ∈ assignments (G.comap (MultipartiteCounting.roleEquiv σ)) ↔
      (fun i => X (σ.symm i)) ∈ assignments G := by
  rw [mem_assignments_distinct, mem_assignments_distinct]
  constructor
  · intro h i j hij
    have h' := h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    simpa only [SimpleGraph.comap_adj, MultipartiteCounting.roleEquiv, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.apply_symm_apply, Prod.map_apply] using h'
  · intro h i j hij
    have h' := h (σ i) (σ j) (σ.injective.ne hij)
    simpa only [SimpleGraph.comap_adj, MultipartiteCounting.roleEquiv, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.symm_apply_apply, Prod.map_apply] using h'
omit [Fintype A] in
theorem edges_role_map (σ : Equiv.Perm (Fin k)) (X : Fin k → A) :
    (edges X).map (roleCoordinateEquiv σ).toEmbedding = edges (fun i => X (σ.symm i)) := by
  have hmem (v : Coordinate k A) : v ∈ edges X ↔
      roleCoordinateEquiv σ v ∈ edges (fun i => X (σ.symm i)) := by
    rw [mem_edges_iff, mem_edges_iff]
    simp only [roleCoordinateEquiv, Equiv.coe_fn_mk]
    have hlt := roleCoordinate_lt_iff σ v
    by_cases hv : v.1.1 < v.2.1
    · rw [roleCoordinate_of_lt σ v hv] at hlt ⊢
      split_ifs <;> simp_all [Equiv.symm_apply_apply, and_comm]
    · have hnot : ¬(roleCoordinate σ v).1.1 < (roleCoordinate σ v).2.1 := mt hlt.mp hv
      simp only [hv, hnot, false_and]
  ext w
  obtain ⟨v, rfl⟩ := (roleCoordinateEquiv (A := A) σ).surjective w
  simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hmem v
theorem hypergraph_role (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin k)) :
    HypergraphNibble.relabel (roleCoordinateEquiv σ)
      (hypergraph (G.comap (MultipartiteCounting.roleEquiv σ))) = hypergraph G := by
  ext e
  simp only [HypergraphNibble.relabel, hypergraph, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨X, hX, rfl⟩, rfl⟩
    rw [edges_role_map]
    exact ⟨_, (assignments_role_iff G σ X).mp hX, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    let X : Fin k → A := fun i => Y (σ i)
    have hX : X ∈ assignments (G.comap (MultipartiteCounting.roleEquiv σ)) := by
      rw [assignments_role_iff]
      simpa only [X, Equiv.apply_symm_apply] using hY
    refine ⟨edges X, ⟨X, hX, rfl⟩, ?_⟩
    rw [edges_role_map]
    simp only [X, Equiv.apply_symm_apply]
theorem degree_role (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin k)) (v : Coordinate k A) :
    HypergraphNibble.degree (hypergraph (G.comap (MultipartiteCounting.roleEquiv σ))) v =
      HypergraphNibble.degree (hypergraph G) (roleCoordinateEquiv σ v) := by
  rw [← hypergraph_role G σ, HypergraphNibble.degree_relabel]
end Erdos1017.TransversalClique
end
end
-- NormalizedThinningRoles
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
omit [DecidableEq A] in
theorem pairDensity_role (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin (2 + u))) (e : Fin (2 + u) × Fin (2 + u)) :
    pairDensity (G.comap (MultipartiteCounting.roleEquiv σ)) e = pairDensity G (σ e.1, σ e.2) := by
  simp only [pairDensity, GraphRelabel.edgeDensity_comap, MultipartiteCounting.part_map_roleEquiv]
omit [DecidableEq A] in
theorem normalizedProbability_symm (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (α : ℝ) (i j : Fin (2 + u)) :
    normalizedProbability G α (i, j) = normalizedProbability G α (j, i) := by
  simp only [normalizedProbability, pairDensity, eq_comm, SimpleGraph.edgeDensity_comm]
omit [DecidableEq A] in
theorem normalizedProbability_role (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (α : ℝ) (σ : Equiv.Perm (Fin (2 + u))) (v : Coordinate (2 + u) A) :
    partProbability (normalizedProbability G α) (roleCoordinateEquiv σ v) =
      partProbability (normalizedProbability (G.comap (MultipartiteCounting.roleEquiv σ)) α) v := by
  have heq : v.1.1 = v.2.1 ↔ σ v.1.1 = σ v.2.1 := σ.injective.eq_iff.symm
  simp only [roleCoordinateEquiv, Equiv.coe_fn_mk, roleCoordinate]
  split_ifs
  · simp only [partProbability, normalizedProbability, pairDensity_role, heq]
  · rw [partProbability, normalizedProbability_symm]
    simp only [partProbability, normalizedProbability, pairDensity_role, heq]
end Erdos1017.TransversalThinning
end
end
-- TransversalEdgeCharts
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def pairRoleEquiv (i j : Fin (2 + u)) : Equiv.Perm (Fin (2 + u)) :=
  let a := Fin.castAdd u (0 : Fin 2)
  let b := Fin.castAdd u (1 : Fin 2)
  (Equiv.swap a i).trans (Equiv.swap (Equiv.swap a i b) j)
theorem pairRoleEquiv_second (i j : Fin (2 + u)) :
    pairRoleEquiv i j (Fin.castAdd u 1) = j := by simp [pairRoleEquiv]
theorem pairRoleEquiv_first (i j : Fin (2 + u)) (hij : i ≠ j) :
    pairRoleEquiv i j (Fin.castAdd u 0) = i := by
  let a := Fin.castAdd u (0 : Fin 2)
  let b := Fin.castAdd u (1 : Fin 2)
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; change (0 : ℕ) = 1 at hv; omega
  have hne : i ≠ Equiv.swap a i b := by
    have h : Equiv.swap a i a ≠ Equiv.swap a i b := (Equiv.swap a i).injective.ne hab
    simpa only [Equiv.swap_apply_left] using h
  simp only [pairRoleEquiv, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hne hij
def edgeBase (v : Coordinate (2 + u) A) : Fin 2 → A :=
  fun i => if i = 0 then v.1.2 else v.2.2
def edgeChart (v : Coordinate (2 + u) A) :
    Equiv.Perm (Fin (2 + u)) × (Fin 2 → A) :=
  (pairRoleEquiv v.1.1 v.2.1, edgeBase v)
def chartEdge (c : Equiv.Perm (Fin (2 + u)) × (Fin 2 → A)) : Coordinate (2 + u) A :=
  roleCoordinateEquiv c.1 (baseEdge c.2)
omit [Fintype A] [DecidableEq A] in
theorem chartEdge_edgeChart (v : Coordinate (2 + u) A) (hv : v.1.1 < v.2.1) :
    chartEdge (edgeChart v) = v := by
  change roleCoordinate (pairRoleEquiv v.1.1 v.2.1) (baseEdge (edgeBase v)) = v
  rw [roleCoordinate_of_lt _ _ (by change (0 : ℕ) < 1; omega)]
  simp [baseEdge, pairRoleEquiv_first _ _ hv.ne, pairRoleEquiv_second, hv, edgeBase]
theorem sum_chart_le (U : Finset (Coordinate (2 + u) A))
    (hU : ∀ v ∈ U, v.1.1 < v.2.1)
    (f : Equiv.Perm (Fin (2 + u)) → (Fin 2 → A) → ℝ) (hf : ∀ σ x, 0 ≤ f σ x) :
    (∑ v ∈ U, f (edgeChart v).1 (edgeChart v).2) ≤
      ∑ σ : Equiv.Perm (Fin (2 + u)), ∑ x : Fin 2 → A, f σ x := by
  have hinj : Set.InjOn (edgeChart (u := u) (A := A)) U := by
    intro v hv w hw h
    have heq := congrArg chartEdge h
    simpa only [chartEdge_edgeChart v (hU v hv), chartEdge_edgeChart w (hU w hw)] using heq
  have hprod : (∑ c : Equiv.Perm (Fin (2 + u)) × (Fin 2 → A), f c.1 c.2) =
      ∑ σ : Equiv.Perm (Fin (2 + u)), ∑ x : Fin 2 → A, f σ x :=
    Fintype.sum_prod_type (fun c => f c.1 c.2)
  rw [← hprod]
  rw [← Finset.sum_image (f := fun c => f c.1 c.2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hf c.1 c.2)
omit [Fintype A] [DecidableEq A] in
theorem baseRetained_two_iff (x : Fin 2 → A) (X : Coordinate (2 + u) A → Bool) :
    BaseRetained x X ↔ X (baseEdge x) = true := by
  constructor
  · intro h
    exact h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact h | (simp only [Fin.lt_def] at hij; omega)
omit [DecidableEq A] in
theorem edgeChart_base_retained (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (X : Coordinate (2 + u) A → Bool) (v : Coordinate (2 + u) A)
    (hv : v ∈ graphEdges (thinned G X)) :
    BaseRetained (edgeChart v).2 (fun w => X (roleCoordinateEquiv (edgeChart v).1 w)) := by
  have hv := (Finset.mem_filter.mp hv).2
  apply (baseRetained_two_iff _ _).mpr
  rw [← chartEdge, chartEdge_edgeChart v hv.1]
  exact ((thinned_adj_iff G X hv.1 _ _).mp hv.2).2
omit [DecidableEq A] in
theorem edgeChart_mem_bases (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (v : Coordinate (2 + u) A) (hv : v ∈ graphEdges G) :
    (edgeChart v).2 ∈ MultipartiteExtension.bases
      (G.comap (MultipartiteCounting.roleEquiv (edgeChart v).1)) := by
  have hv := (Finset.mem_filter.mp hv).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try { simp only [Fin.lt_def] at hij; omega }
  change G.Adj ((edgeChart v).1 (Fin.castAdd u 0), edgeBase v 0)
    ((edgeChart v).1 (Fin.castAdd u 1), edgeBase v 1)
  simpa [edgeChart, edgeBase, pairRoleEquiv_first _ _ hv.1.ne, pairRoleEquiv_second] using hv.2
theorem degree_edgeChart (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (X : Coordinate (2 + u) A → Bool) (v : Coordinate (2 + u) A)
    (hv : v.1.1 < v.2.1) :
    HypergraphNibble.degree (hypergraph (thinned G X)) v =
      (extensions (thinned (G.comap (MultipartiteCounting.roleEquiv (edgeChart v).1))
        (fun w => X (roleCoordinateEquiv (edgeChart v).1 w))) (edgeChart v).2).card := by
  have h := degree_role (thinned G X) (edgeChart v).1 (baseEdge (edgeChart v).2)
  have heq : roleCoordinateEquiv (edgeChart v).1 (baseEdge (edgeChart v).2) = v := chartEdge_edgeChart v hv
  simpa only [thinned_role_comap, degree_baseEdge, heq] using h.symm
end Erdos1017.TransversalClique
end
end
