import Conjectures.Goldbach.KcOmegaNestedSieveBound.BetaProbability
import Conjectures.Goldbach.KcOmegaMertensSums

namespace KcNestedSieve

open Filter Finset
open scoped BigOperators Classical

noncomputable section

lemma WindowHyp.window_mono {b : ℤ} {K : ℕ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v)
    {i j : ℕ} (hi : 7 ≤ i) (hij : i ≤ j) (hj : j ≤ K) : W i ⊆ W j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => rw [Nat.add_zero]
  | succ n ih =>
    have hstep := h.mono (i + n) (mem_Icc.mpr ⟨by omega, by omega⟩)
    intro p hp
    exact hstep (ih (by omega) (by omega) hp)

def windowColor {K : ℕ} (W : ℕ → Finset ℕ) (p : ℕ) : Option (Box K) :=
  if h : ∃ k ∈ Icc 7 K, p ∈ W k then
    some ⟨Nat.find h, (Nat.find_spec h).1⟩
  else none

lemma windowColor_none {K : ℕ} (hK : 7 ≤ K) {b : ℤ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v) (p : ℕ) :
    windowColor (K := K) W p = none ↔ p ∉ W K := by
  unfold windowColor
  split_ifs with hmem
  · obtain ⟨i, hi, hpi⟩ := hmem
    have hpk := h.window_mono (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 le_rfl hpi
    simp [hpk]
  · have hpk : p ∉ W K := fun hp => hmem ⟨K, mem_Icc.mpr ⟨hK, le_rfl⟩, hp⟩
    simp [hpk]

lemma windowColor_some {K : ℕ} {b : ℤ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v)
    (p : ℕ) (i : Box K) :
    windowColor W p = some i ↔ p ∈ W i ∧ ((i : ℕ) = 7 ∨ p ∉ W ((i : ℕ) - 1)) := by
  have hi := mem_Icc.mp i.property
  unfold windowColor
  split_ifs with hmem
  · have hfind := Nat.find_spec hmem
    constructor
    · intro he
      have heq : Nat.find hmem = (i : ℕ) :=
        congrArg Subtype.val (Option.some.inj he)
      refine ⟨heq ▸ hfind.2, ?_⟩
      by_cases h7 : (i : ℕ) = 7
      · exact Or.inl h7
      · refine Or.inr fun hp => (Nat.find_min hmem (m := (i : ℕ) - 1) (by omega)) ?_
        exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp⟩
    · rintro ⟨hp, hpred⟩
      have hle := Nat.find_min' hmem ⟨i.property, hp⟩
      have hf := mem_Icc.mp hfind.1
      apply congrArg some
      apply Subtype.ext
      change Nat.find hmem = (i : ℕ)
      rcases hpred with h7 | hnot
      · omega
      · by_contra hne
        exact hnot (h.window_mono hf.1 (by omega) (by omega) hfind.2)
  · exact ⟨by simp, fun hp => (hmem ⟨i, i.property, hp.1⟩).elim⟩

lemma mem_window_iff_color {K : ℕ} {b : ℤ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v)
    (k : Box K) (p : ℕ) :
    p ∈ W k ↔ Option.elim (windowColor (K := K) W p) False (fun i => (i : ℕ) ≤ k) := by
  cases hc : windowColor (K := K) W p with
  | none =>
    have hk := mem_Icc.mp k.property
    exact iff_of_false (fun hp => (windowColor_none (hk.1.trans hk.2) h p).mp hc
      (h.window_mono hk.1 hk.2 le_rfl hp)) (by simp)
  | some i =>
    change p ∈ W k ↔ (i : ℕ) ≤ k
    have hi := mem_Icc.mp i.property
    have hk := mem_Icc.mp k.property
    have hpi := (windowColor_some h p i).mp hc
    refine ⟨fun hp => ?_, fun hik => h.window_mono hi.1 hik hk.2 hpi.1⟩
    by_contra hle
    rcases hpi.2 with h7 | hnot
    · omega
    · exact hnot (h.window_mono hk.1 (by omega) (by omega) hp)

def colorFiber {ι : Type*} [DecidableEq ι] (c : ℕ → ι) (S : Finset ℕ) (i : ι) :
    Finset ℕ := S.filter fun p => c p = i

def colorMass {ι : Type*} [DecidableEq ι] (c : ℕ → ι) (S : Finset ℕ) (i : ι) : ℝ :=
  ∑ p ∈ colorFiber c S i, 1 / (p : ℝ)

def occupancy {K : ℕ} (W : ℕ → Finset ℕ) (A : Finset ℕ) (i : Box K) : ℕ :=
  (colorFiber (windowColor W) A (some i)).card

lemma occupancy_prefix {b : ℤ} {K : ℕ} {x C : ℝ} {W Wp : ℕ → Finset ℕ}
    {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v) (A : Finset ℕ) (k : Box K) :
    (A.filter (fun p => p ∈ W k)).card =
      ∑ i : Box K, if (i : ℕ) ≤ k then occupancy W A i else 0 := by
  rw [card_eq_sum_card_fiberwise (f := windowColor W) (t := univ)
    (fun _ _ => mem_univ _), Fintype.sum_option]
  have hf (i : Option (Box K)) :
      ((A.filter (fun p => p ∈ W k)).filter (fun p => windowColor W p = i)) =
        if Option.elim i False (fun j => (j : ℕ) ≤ k) then colorFiber (windowColor W) A i
        else ∅ := by
    ext p
    simp only [mem_filter, colorFiber]
    by_cases hc : windowColor (K := K) W p = i
    · rw [(mem_window_iff_color h k p), hc]
      split_ifs <;> simp_all
    · split_ifs <;> simp only [hc, and_false, mem_filter, notMem_empty, iff_self]
  have hnone : (((A.filter (fun p => p ∈ W k)).filter
      (fun p => windowColor (K := K) W p = none)).card : ℕ) = 0 := by
    rw [hf none]
    have hn : ¬ Option.elim (none : Option (Box K)) False (fun j => (j : ℕ) ≤ k) := fun h => h
    rw [if_neg hn, card_empty]
  rw [hnone, zero_add]
  refine sum_congr (s₁ := (univ : Finset (Box K))) rfl fun i _ => ?_
  rw [hf (some i)]
  unfold occupancy
  by_cases hi : (i : ℕ) ≤ (k : ℕ)
  · rw [if_pos (show Option.elim (some i) False (fun j => (j : ℕ) ≤ k) from hi), if_pos hi]
  · rw [if_neg (show ¬ Option.elim (some i) False (fun j => (j : ℕ) ≤ k) from hi),
      if_neg hi, card_empty]

def boxCount {K : ℕ} (m : ℕ) (n : Box K → ℕ) : Option (Box K) → ℕ
  | none => m - degree n
  | some i => n i

def complementBoxes (m K : ℕ) : Finset (Box K → ℕ) :=
  (boxes m K).filter (fun n => degree n ≤ m ∧ ¬ crosses n)

def complementPolynomial (m K : ℕ) (z : Option (Box K) → ℝ) : ℝ :=
  (m.factorial : ℝ) * ∑ n ∈ complementBoxes m K,
    ∏ i, z i ^ boxCount m n i / ((boxCount m n i).factorial : ℝ)

def targetMass {K : ℕ} (v : ℕ → ℝ) : Option (Box K) → ℝ
  | none => 1 - v K
  | some i => increment v i

lemma complementPolynomial_target {m K : ℕ} {v : ℕ → ℝ} (hK : 7 ≤ K) :
    complementPolynomial m K (targetMass v) = 1 - trueBeta m K v := by
  rw [trueBeta_complement m K v (sum_increment hK v), complementPolynomial, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.prod_option, prod_div_distrib]
  simp only [boxCount, targetMass, probabilityTerm, degree]
  rw [div_mul_div_comm]
  ring

lemma complementPolynomial_close (m K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z w : Option (Box K) → ℝ,
      (∀ i, 0 ≤ z i ∧ z i ≤ 2) → (∀ i, 0 ≤ w i ∧ w i ≤ 2) →
      (∀ i, |z i - w i| < δ) →
      complementPolynomial m K z ≤ complementPolynomial m K w + ε := by
  have hc : Continuous (complementPolynomial m K) := by
    unfold complementPolynomial
    fun_prop
  have hu : UniformContinuousOn (complementPolynomial m K)
      (Set.Icc (0 : Option (Box K) → ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ, hδ, fun z w hz hw hd => ?_⟩
  have hdist : dist z w < δ := (dist_pi_lt_iff hδ).mpr (fun i => by
    simpa only [Real.dist_eq] using hd i)
  have hclose := hbound z ⟨fun i => (hz i).1, fun i => (hz i).2⟩
    w ⟨fun i => (hw i).1, fun i => (hw i).2⟩ hdist
  rw [Real.dist_eq, abs_lt] at hclose
  linarith

set_option maxHeartbeats 600000 in
lemma squarefree_box_mass_le (m K : ℕ) (W : ℕ → Finset ℕ) (P : Finset ℕ)
    {L : ℝ} (hL : 0 < L) :
    (∑ A ∈ (P.powersetCard m).filter (fun A => ¬ crosses (occupancy (K := K) W A)),
      ∏ p ∈ A, 1 / (p : ℝ)) ≤
      complementPolynomial m K (fun i => colorMass (windowColor W) P i / L) *
        L ^ m / (m.factorial : ℝ) := by
  let c := windowColor (K := K) W
  let S := (P.powersetCard m).filter (fun A => ¬ crosses (occupancy (K := K) W A))
  let f := fun A : Finset ℕ => ∏ p ∈ A, 1 / (p : ℝ)
  have hcard (A : Finset ℕ) (hA : A.card = m) :
      (colorFiber c A none).card + degree (occupancy (K := K) W A) = m := by
    have h := card_eq_sum_card_fiberwise (f := c) (s := A) (t := univ) (fun _ _ => mem_univ _)
    rw [Fintype.sum_option, hA] at h
    exact h.symm
  have hmaps : ∀ A ∈ S, occupancy W A ∈ complementBoxes m K := by
    intro A hA
    obtain ⟨hAp, hno⟩ := mem_filter.mp hA
    have hsum := hcard A (mem_powersetCard.mp hAp).2
    have hn : degree (occupancy (K := K) W A) ≤ m := by omega
    refine mem_filter.mpr ⟨?_, hn, hno⟩
    rw [boxes, Fintype.mem_piFinset]
    intro i
    have hi : occupancy (K := K) W A i ≤ degree (occupancy (K := K) W A) :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact mem_range.mpr (by omega)
  change ∑ A ∈ S, f A ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps f]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hLpow : L ^ m ≠ 0 := pow_ne_zero m hL.ne'
  have hsum :
      complementPolynomial m K (fun i => colorMass c P i / L) * L ^ m / (m.factorial : ℝ) =
        ∑ n ∈ complementBoxes m K,
          ∏ i, colorMass c P i ^ boxCount m n i / ((boxCount m n i).factorial : ℝ) := by
    unfold complementPolynomial
    rw [show ∀ a : ℝ, (m.factorial : ℝ) * a * L ^ m / (m.factorial : ℝ) = a * L ^ m by
      intro a; field_simp, sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have hd := (mem_filter.mp hn).2.1
    have hn' : ∑ i, boxCount m n i = m := by
      rw [Fintype.sum_option]
      change m - degree n + degree n = m
      exact Nat.sub_add_cancel hd
    calc
      _ = (∏ i, (colorMass c P i ^ boxCount m n i / ((boxCount m n i).factorial : ℝ)) /
          L ^ boxCount m n i) * L ^ m := by
        congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [div_pow, div_right_comm]
      _ = _ := by rw [prod_div_distrib, prod_pow_eq_pow_sum, hn', div_mul_cancel₀ _ hLpow]
  rw [hsum]
  refine sum_le_sum fun n hn => ?_
  let T := S.filter (fun A => occupancy W A = n)
  let U := Fintype.piFinset (fun i => (colorFiber c P i).powersetCard (boxCount m n i))
  let g := fun A : Finset ℕ => fun i => colorFiber c A i
  have hg : Set.InjOn g (T : Set (Finset ℕ)) := by
    intro A _ B _ he
    ext p
    have h := congrFun he (c p)
    change colorFiber c A (c p) = colorFiber c B (c p) at h
    have hmem : p ∈ colorFiber c A (c p) ↔ p ∈ colorFiber c B (c p) := by rw [h]
    simpa only [colorFiber, mem_filter, and_true] using hmem
  have hsub : T.image g ⊆ U := by
    intro G hG
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hG
    obtain ⟨hAS, hnA⟩ := mem_filter.mp hA
    have hAP := mem_powersetCard.mp (mem_filter.mp hAS).1
    rw [Fintype.mem_piFinset]
    intro i
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro p hp
      exact mem_filter.mpr ⟨hAP.1 (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    · cases i with
      | none =>
        have hh := hcard A hAP.2
        rw [hnA] at hh
        change (colorFiber c A none).card = m - degree n
        omega
      | some i => exact congrFun hnA i
  change ∑ A ∈ T, f A ≤ _
  calc
    _ = ∑ A ∈ T, ∏ i, ∏ p ∈ g A i, 1 / (p : ℝ) := by
      refine sum_congr rfl fun A _ => ?_
      exact (prod_fiberwise A c (fun p : ℕ => 1 / (p : ℝ))).symm
    _ = ∑ G ∈ T.image g, ∏ i, ∏ p ∈ G i, 1 / (p : ℝ) :=
      (sum_image (f := fun G : Option (Box K) → Finset ℕ =>
        ∏ i, ∏ p ∈ G i, 1 / (p : ℝ)) hg).symm
    _ ≤ ∑ G ∈ U, ∏ i, ∏ p ∈ G i, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ i, KcOMS.elemSym (boxCount m n i) (colorFiber c P i) :=
      (prod_univ_sum (fun i => (colorFiber c P i).powersetCard (boxCount m n i))
        (fun _ G => ∏ p ∈ G, 1 / (p : ℝ))).symm
    _ ≤ _ := prod_le_prod₀ (fun i _ => KcOMS.elemSym_nonneg _ _)
      (fun i _ => KcOMS.elemSym_le_pow _ _)

end
end KcNestedSieve
