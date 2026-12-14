import Conjectures.Erdos.P838.PosetBand

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α β : Type*} {s : Finset α} {R : α → α → Prop} {π a : α → ℝ}

theorem OptimalLaw.eq_of_cost_eq {q : Finset α → ℝ} (hπ : IsLaw s π)
    (h : OptimalLaw s R π a q) {u : α → ℝ} (hu : Feasible s R u)
    (he : cost s π u = cost s π a) : ∀ i ∈ s, u i = a i := by
  intro j hj
  by_contra hju
  let b := marginal s R q
  have hb : ∑ i ∈ s, u i * b i ≤ 1 := by
    change ∑ i ∈ s, u i * marginal s R q i ≤ 1
    rw [sum_mul_marginal, ← h.total]
    refine Finset.sum_le_sum fun C hC => ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu.bound C hC) (h.nonneg C hC)
  have hrewrite (i : α) (hi : i ∈ s) : π i * (u i / a i - 1) = u i * b i - π i := by
    rw [mul_sub, mul_one]
    congr 1
    rw [h.marginal_eq i hi]
    field_simp [(h.feasible.pos i hi).ne']
    exact mul_comm _ _
  have hcomp (i : α) (hi : i ∈ s) :
      π i * Real.log (u i / a i) ≤ u i * b i - π i := by
    rw [← hrewrite i hi]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (hu.pos i hi) (h.feasible.pos i hi))) (hπ.pos i hi).le
  have hcomp' : π j * Real.log (u j / a j) < u j * b j - π j := by
    rw [← hrewrite j hj]
    have hne : u j / a j ≠ 1 :=
      fun h' => hju ((div_eq_iff (h.feasible.pos j hj).ne').mp h' |>.trans (one_mul _))
    exact mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos
      (div_pos (hu.pos j hj) (h.feasible.pos j hj)) hne) (hπ.pos j hj)
  have hsum := Finset.sum_lt_sum hcomp ⟨j, hj, hcomp'⟩
  have hlog : (∑ i ∈ s, π i * Real.log (u i / a i)) = cost s π a - cost s π u := by
    unfold cost
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_div (hu.pos i hi).ne' (h.feasible.pos i hi).ne', mul_sub]
    ring
  rw [hlog, he, sub_self, Finset.sum_sub_distrib, hπ.total] at hsum
  linarith

theorem OptimalLaw.eq_one_of_antichain {q : Finset α → ℝ} (hπ : IsLaw s π)
    (h : OptimalLaw s R π a q) (hanti : ∀ i ∈ s, ∀ j ∈ s, ¬ R i j) :
    ∀ i ∈ s, a i = 1 := by
  have h₀ : Feasible s R (fun _ => 1) := by
    refine ⟨fun _ _ => zero_lt_one, ?_⟩
    intro C hC
    obtain ⟨hsub, hpair⟩ := mem_chains.mp hC
    have hcard : C.card ≤ 1 := Finset.card_le_one.mpr <| by
      intro i hi j hj
      by_contra hne
      exact (hpair hi hj hne).elim (hanti i (hsub hi) j (hsub hj)) (hanti j (hsub hj) i (hsub hi))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hc : cost s π (fun _ => 1) = 0 := by simp [cost]
  have he : cost s π (fun _ => 1) = cost s π a :=
    le_antisymm (hc ▸ cost_nonneg hπ h.feasible) (h.minimal _ h₀)
  intro i hi
  exact (h.eq_of_cost_eq hπ h₀ he i hi).symm

theorem OptimalLaw.expected_chain_cost {q : Finset α → ℝ} (h : OptimalLaw s R π a q)
    (g : α → ℝ) : (∑ C ∈ chains s R, q C * ∑ i ∈ C, a i * g i) = ∑ i ∈ s, π i * g i := by
  rw [← sum_mul_marginal]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h.marginal_eq i hi]
  ring

theorem OptimalLaw.expected_chain_entropy {q : Finset α → ℝ} (h : OptimalLaw s R π a q) :
    (∑ C ∈ chains s R, q C * ∑ i ∈ C, a i * -Real.log (a i)) = cost s π a :=
  h.expected_chain_cost _

def divergence (s : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ i ∈ s, p i * Real.log (p i / q i)

private theorem hellinger_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p → 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ p * Real.log (p / q) + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [Real.sq_sqrt hq]
  have hq' := hpq hp'
  have hz : 0 < Real.sqrt q / Real.sqrt p := div_pos (Real.sqrt_pos.2 hq') (Real.sqrt_pos.2 hp')
  have hs := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hp
  rw [Real.log_div (Real.sqrt_pos.2 hq').ne' (Real.sqrt_pos.2 hp').ne',
    Real.log_sqrt hq, Real.log_sqrt hp] at hs
  rw [Real.log_div hp'.ne' hq'.ne']
  have he : p * (Real.sqrt q / Real.sqrt p - 1) = Real.sqrt p * Real.sqrt q - p := by
    nth_rw 1 [← Real.sq_sqrt hp]
    field_simp [(Real.sqrt_pos.2 hp').ne']
    rw [mul_sub, Real.mul_self_sqrt hp]
  rw [he] at hs
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

theorem hellinger_le_divergence {p q : α → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hpositive : ∀ i ∈ s, 0 < p i → 0 < q i) (ht : ∑ i ∈ s, p i = ∑ i ∈ s, q i) :
    ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 ≤ divergence s p q := by
  have h := Finset.sum_le_sum fun i hi => hellinger_term (hp i hi) (hq i hi) (hpositive i hi)
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ht, sub_self, add_zero, divergence] using h

theorem entropy_ge_one_sub_max {p : α → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (ht : ∑ i ∈ s, p i = 1) {j : α} (hm : ∀ i ∈ s, p i ≤ p j) :
    1 - p j ≤ ∑ i ∈ s, p i * -Real.log (p i) := by
  rw [← one_mul (1 - p j), ← ht, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hp i hi).eq_or_lt with he | he
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ (hp i hi)
  linarith [hm i hi, Real.log_le_sub_one_of_pos he]

private theorem sqrt_term_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p - q| ≤ 2 * (Real.sqrt p * |Real.sqrt p - Real.sqrt q|) +
      (Real.sqrt p - Real.sqrt q)^2 := by
  have hdiff : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have hsum : Real.sqrt p + Real.sqrt q ≤ 2 * Real.sqrt p + |Real.sqrt p - Real.sqrt q| := by
    linarith [neg_abs_le (Real.sqrt p - Real.sqrt q)]
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc
    _ ≤ |Real.sqrt p - Real.sqrt q| * (2 * Real.sqrt p + |Real.sqrt p - Real.sqrt q|) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = _ := by rw [mul_add, ← sq, sq_abs]; ring

theorem discrepancy_le_divergence {p q : α → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hpositive : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hpt : ∑ i ∈ s, p i = 1) (hqt : ∑ i ∈ s, q i = 1) {j : α} (hj : j ∈ s) :
    ∑ i ∈ s, |p i - q i| ≤
      4 * Real.sqrt (divergence s p q) * Real.sqrt (1 - p j) + 2 * divergence s p q := by
  let d : α → ℝ := fun i => Real.sqrt (p i) - Real.sqrt (q i)
  let T := s.erase j
  have hsub : T ⊆ s := Finset.erase_subset _ _
  have hwhole : 0 ≤ divergence s p q :=
    (Finset.sum_nonneg fun i _ => sq_nonneg (d i)).trans
      (hellinger_le_divergence hp hq hpositive (hpt.trans hqt.symm))
  have htail : ∑ i ∈ T, (d i)^2 ≤ divergence s p q :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (d i))).trans
      (hellinger_le_divergence hp hq hpositive (hpt.trans hqt.symm))
  have hptail : ∑ i ∈ T, p i = 1 - p j := by
    have h := Finset.sum_erase_add s p hj
    rw [hpt] at h
    linarith
  have hzero : ∑ i ∈ T, (p i - q i) = -(p j - q j) := by
    have h := Finset.sum_erase_add s (fun i => p i - q i) hj
    rw [Finset.sum_sub_distrib (s := s), hpt, hqt, sub_self] at h
    linarith
  have hjabs : |p j - q j| ≤ ∑ i ∈ T, |p i - q i| := by
    rw [← abs_neg, ← hzero]
    exact Finset.abs_sum_le_sum_abs _ _
  have hcs : ∑ i ∈ T, Real.sqrt (p i) * |d i| ≤
      Real.sqrt (1 - p j) * Real.sqrt (divergence s p q) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt T (fun i => Real.sqrt (p i)) (fun i => |d i|)
    have hp' : ∑ i ∈ T, (Real.sqrt (p i)) ^ 2 = 1 - p j := by
      rw [← hptail]
      exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hp i (hsub hi))
    rw [hp'] at h
    simp only [sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail) (Real.sqrt_nonneg _))
  have hT : ∑ i ∈ T, |p i - q i| ≤
      2 * (∑ i ∈ T, Real.sqrt (p i) * |d i|) + (∑ i ∈ T, (d i)^2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => sqrt_term_bound (hp i (hsub hi)) (hq i (hsub hi))
  have hall := Finset.sum_erase_add s (fun i => |p i - q i|) hj
  nlinarith

theorem entropy_le_cross_entropy {p q : α → ℝ} (hp : ∀ i ∈ s, 0 < p i)
    (hq : ∀ i ∈ s, 0 < q i) (hqt : ∑ i ∈ s, q i ≤ 1) :
    ∑ i ∈ s, p i * -Real.log (p i) ≤
      (∑ i ∈ s, p i * -Real.log (q i)) - (∑ i ∈ s, p i) * Real.log (∑ i ∈ s, p i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let P := ∑ i ∈ s, p i
  have hP : 0 < P := Finset.sum_pos hp hs
  have hpoint (i : α) (hi : i ∈ s) :
      p i * (Real.log P + Real.log (q i) - Real.log (p i)) ≤ P * q i - p i := by
    have harg := div_pos (mul_pos hP (hq i hi)) (hp i hi)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg) (hp i hi).le
    rw [Real.log_div (mul_pos hP (hq i hi)).ne' (hp i hi).ne', Real.log_mul hP.ne' (hq i hi).ne'] at h
    refine h.trans_eq ?_
    rw [mul_sub, mul_one]
    field_simp [(hp i hi).ne']
  have hsum := Finset.sum_le_sum hpoint
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have h₂ : (∑ i ∈ s, P * q i) ≤ P := by
    rw [← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hqt hP.le
  simp only [mul_neg, Finset.sum_neg_distrib]
  change -(∑ i ∈ s, p i * Real.log (p i)) ≤ -(∑ i ∈ s, p i * Real.log (q i)) - P * Real.log P
  change P * Real.log P + (∑ i ∈ s, p i * Real.log (q i)) - (∑ i ∈ s, p i * Real.log (p i)) ≤
    (∑ i ∈ s, P * q i) - P at hsum
  linarith

theorem entropy_le_card_bound {p : α → ℝ} (hp : ∀ i ∈ s, 0 < p i) {H : ℕ} (hH : 0 < H)
    (hc : s.card ≤ H) : ∑ i ∈ s, p i * -Real.log (p i) ≤
    (∑ i ∈ s, p i) * Real.log (H : ℝ) - (∑ i ∈ s, p i) * Real.log (∑ i ∈ s, p i) := by
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hw : ∑ i ∈ s, (H : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hHr]
    exact_mod_cast hc
  simpa only [Real.log_inv, neg_neg, ← Finset.sum_mul] using
    entropy_le_cross_entropy hp (fun _ _ => inv_pos.mpr hHr) hw

theorem entropy_le_partial_cross_entropy {p q : α → ℝ} {G : Finset α}
    (hp : ∀ i ∈ s, 0 < p i) (hpt : ∑ i ∈ s, p i = 1) (hG : G ⊆ s)
    (hq : ∀ i ∈ G, 0 < q i) (hqt : ∑ i ∈ G, q i ≤ 1) {H : ℕ} (hH : 0 < H) (hc : s.card ≤ H) :
    (∑ i ∈ s, p i * -Real.log (p i)) ≤
      (∑ i ∈ G, p i * -Real.log (q i)) +
        Real.negMulLog (∑ i ∈ G, p i) + Real.negMulLog (1 - ∑ i ∈ G, p i) +
          (1 - ∑ i ∈ G, p i) * Real.log (H : ℝ) := by
  have hgood := entropy_le_cross_entropy (fun i hi => hp i (hG hi)) hq hqt
  have hbad := entropy_le_card_bound (fun i hi => hp i (Finset.mem_sdiff.mp hi).1) hH
    ((Finset.card_le_card (Finset.sdiff_subset : s \ G ⊆ s)).trans hc)
  have hsplit_pi := Finset.sum_sdiff hG (f := p)
  have hsplit := Finset.sum_sdiff hG (f := fun i => p i * -Real.log (p i))
  rw [hpt] at hsplit_pi
  have he : ∑ i ∈ s \ G, p i = 1 - ∑ i ∈ G, p i := by linarith
  rw [he] at hbad
  rw [← hsplit]
  unfold Real.negMulLog
  linarith

theorem entropy_of_distinguished {p : α → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    {j : α} (hj : j ∈ s) {H : ℕ} (hH : 0 < H) (hc : (s.erase j).card ≤ H) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤
      Real.negMulLog (p j) + Real.negMulLog (1 - p j) + (1 - p j) * Real.log (H : ℝ) := by
  let T := s.erase j
  let U := T.filter fun i => 0 < p i
  have hsub : U ⊆ T := Finset.filter_subset _ _
  have hU := entropy_le_card_bound (s := U) (fun i hi => (Finset.mem_filter.mp hi).2) hH
    ((Finset.card_le_card hsub).trans hc)
  have he (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i ∈ U, f (p i) = ∑ i ∈ T, f (p i) := by
    refine Finset.sum_subset hsub fun i hi hn => ?_
    have hn' : ¬ 0 < p i := fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [le_antisymm (le_of_not_gt hn') (hp i (Finset.mem_of_mem_erase hi)), hf]
  have hmass := Finset.sum_erase_add s p hj
  rw [ht] at hmass
  have hmt : ∑ i ∈ T, p i = 1 - p j := by linarith
  have hsum := Finset.sum_erase_add s (fun i => Real.negMulLog (p i)) hj
  have hU' : ∑ i ∈ T, Real.negMulLog (p i) ≤
      (1 - p j) * Real.log (H : ℝ) - (1 - p j) * Real.log (1 - p j) := by
    rw [← he Real.negMulLog (by simp), ← hmt]
    have hId : (∑ i ∈ U, p i) = ∑ i ∈ T, p i := by simpa only [id_eq] using he id rfl
    rw [← hId]
    simpa only [Real.negMulLog, neg_mul, mul_neg, id_eq] using hU
  unfold Real.negMulLog at *
  linarith

theorem mean_binary_entropy_le {w z : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hwt : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    ∑ i ∈ s, w i * (Real.negMulLog (z i) + Real.negMulLog (1 - z i) + z i * c) ≤
      Real.negMulLog (∑ i ∈ s, w i * z i) + Real.negMulLog (1 - ∑ i ∈ s, w i * z i) +
        (∑ i ∈ s, w i * z i) * c := by
  have h₁ := Real.concaveOn_negMulLog.le_map_sum hw hwt (fun i hi => (hz i hi).1)
  have h₂ := Real.concaveOn_negMulLog.le_map_sum hw hwt (fun i hi => sub_nonneg.mpr (hz i hi).2)
  simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hwt] at h₁ h₂
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  linarith

theorem mean_discrepancy_bound {T : Finset β} {w : β → ℝ} {S : β → Finset α} {p q : β → α → ℝ}
    {j : β → α} (hw : ∀ t ∈ T, 0 ≤ w t) (hj : ∀ t ∈ T, j t ∈ S t)
    (hp : ∀ t ∈ T, ∀ i ∈ S t, 0 ≤ p t i) (hq : ∀ t ∈ T, ∀ i ∈ S t, 0 ≤ q t i)
    (hpos : ∀ t ∈ T, ∀ i ∈ S t, 0 < p t i → 0 < q t i)
    (hpt : ∀ t ∈ T, ∑ i ∈ S t, p t i = 1) (hqt : ∀ t ∈ T, ∑ i ∈ S t, q t i = 1) :
    (∑ t ∈ T, w t * ∑ i ∈ S t, |p t i - q t i|) ≤
      4 * Real.sqrt (∑ t ∈ T, w t * divergence (S t) (p t) (q t)) *
        Real.sqrt (∑ t ∈ T, w t * (1 - p t (j t))) +
      2 * (∑ t ∈ T, w t * divergence (S t) (p t) (q t)) := by
  let d := fun t => divergence (S t) (p t) (q t)
  let a := fun t => 1 - p t (j t)
  have hd (t : β) (ht : t ∈ T) : 0 ≤ d t :=
    (Finset.sum_nonneg fun i _ => sq_nonneg (Real.sqrt (p t i) - Real.sqrt (q t i))).trans
      (hellinger_le_divergence (hp t ht) (hq t ht) (hpos t ht) ((hpt t ht).trans (hqt t ht).symm))
  have ha (t : β) (ht : t ∈ T) : 0 ≤ a t := by
    have h := Finset.single_le_sum (hp t ht) (hj t ht)
    rw [hpt t ht] at h
    exact sub_nonneg.mpr h
  have hcs : ∑ t ∈ T, w t * (Real.sqrt (d t) * Real.sqrt (a t)) ≤
      Real.sqrt (∑ t ∈ T, w t * d t) * Real.sqrt (∑ t ∈ T, w t * a t) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt T (fun t => Real.sqrt (w t * d t)) (fun t => Real.sqrt (w t * a t))
    have he₁ : ∑ t ∈ T, (Real.sqrt (w t * d t))^2 = ∑ t ∈ T, w t * d t :=
      Finset.sum_congr rfl fun t ht => Real.sq_sqrt (mul_nonneg (hw t ht) (hd t ht))
    have he₂ : ∑ t ∈ T, (Real.sqrt (w t * a t))^2 = ∑ t ∈ T, w t * a t :=
      Finset.sum_congr rfl fun t ht => Real.sq_sqrt (mul_nonneg (hw t ht) (ha t ht))
    rw [he₁, he₂] at h
    refine le_trans ?_ h
    refine le_of_eq (Finset.sum_congr rfl fun t ht => ?_)
    rw [Real.sqrt_mul (hw t ht), Real.sqrt_mul (hw t ht)]
    calc
      _ = (Real.sqrt (w t) * Real.sqrt (w t)) * (Real.sqrt (d t) * Real.sqrt (a t)) := by
        rw [Real.mul_self_sqrt (hw t ht)]
      _ = _ := by ring
  have hs := Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
    (discrepancy_le_divergence (hp t ht) (hq t ht) (hpos t ht) (hpt t ht) (hqt t ht) (hj t ht)) (hw t ht)
  change (∑ t ∈ T, w t * ∑ i ∈ S t, |p t i - q t i|) ≤
    4 * Real.sqrt (∑ t ∈ T, w t * d t) * Real.sqrt (∑ t ∈ T, w t * a t) + 2 * (∑ t ∈ T, w t * d t)
  have he (t : β) : w t * (4 * Real.sqrt (d t) * Real.sqrt (a t) + 2 * d t) =
      4 * (w t * (Real.sqrt (d t) * Real.sqrt (a t))) + 2 * (w t * d t) := by ring
  change (∑ t ∈ T, w t * ∑ i ∈ S t, |p t i - q t i|) ≤
    ∑ t ∈ T, w t * (4 * Real.sqrt (d t) * Real.sqrt (a t) + 2 * d t) at hs
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  nlinarith

theorem binary_entropy_le_sqrt {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    Real.negMulLog e + Real.negMulLog (1 - e) + e * c ≤ 2 * Real.sqrt e + e * (1 + c) := by
  have htail := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr he.2)
  have h₁ : Real.negMulLog e ≤ 2 * Real.sqrt e := by
    rcases he.1.eq_or_lt with h | h
    · simp [← h]
    have hs := Real.sqrt_pos.2 h
    have hz := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv, Real.log_sqrt h.le] at hz
    have hmul := mul_le_mul_of_nonneg_left hz h.le
    have heq : e * (Real.sqrt e)⁻¹ = Real.sqrt e := by
      nth_rw 1 [← Real.sq_sqrt h.le]
      field_simp [hs.ne']
    rw [mul_sub, mul_one, heq] at hmul
    unfold Real.negMulLog
    nlinarith
  linarith

theorem binary_entropy_le_of_le {e b : ℝ} (he : 0 ≤ e) (heb : e ≤ b) (hb : 0 < b) (hb₁ : b ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) : Real.negMulLog e + Real.negMulLog (1 - e) + e * c ≤ b * (2 + c - Real.log b) := by
  have htail := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr (heb.trans hb₁))
  have hbLog := Real.log_nonpos hb.le hb₁
  have h₁ : Real.negMulLog e ≤ b - b * Real.log b := by
    rcases he.eq_or_lt with h | h
    · rw [← h, Real.negMulLog_zero]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hbLog]
    have hz := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb h)) he
    rw [Real.log_div hb.ne' h.ne', mul_sub, mul_sub, mul_one] at hz
    have heq : e * (b / e) = b := by field_simp [h.ne']
    rw [heq] at hz
    have hh := mul_le_mul_of_nonneg_right heb (neg_nonneg.mpr hbLog)
    unfold Real.negMulLog
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right heb hc]

end Erdos838.Poset
