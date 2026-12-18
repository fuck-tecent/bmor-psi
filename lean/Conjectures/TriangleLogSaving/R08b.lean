import Mathlib

namespace R08bAux

lemma integral_indicator_Icc_le (a δ L : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) :
    (∫ τ in (0 : ℝ)..L,
      Set.indicator (Set.Icc a (a + 2 * δ)) (fun _ => (1 : ℝ)) τ) ≤ 2 * δ := by
  rw [intervalIntegral.integral_of_le hL]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have hmono : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) L ∩ Set.Icc a (a + 2 * δ)) ≤
      MeasureTheory.volume.real (Set.Icc a (a + 2 * δ)) := by
    refine MeasureTheory.measureReal_mono Set.inter_subset_right ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  refine hmono.trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith

lemma intervalIntegrable_indicator_Icc (a δ L : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (Set.indicator (Set.Icc a (a + 2 * δ))
      (fun _ => (1 : ℝ))) MeasureTheory.volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  have hmeas : Measurable (Set.indicator (Set.Icc a (a + 2 * δ))
      (fun _ : ℝ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Icc
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc a (a + 2 * δ)
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

lemma integral_indicator_Icc_eq_zero (a δ L : ℝ) (hL : 0 ≤ L)
    (hdis : ¬ (Set.Ioc (0 : ℝ) L ∩ Set.Icc a (a + 2 * δ)).Nonempty) :
    (∫ τ in (0 : ℝ)..L,
      Set.indicator (Set.Icc a (a + 2 * δ)) (fun _ => (1 : ℝ)) τ) = 0 := by
  rw [intervalIntegral.integral_of_le hL]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have hemp : Set.Ioc (0 : ℝ) L ∩ Set.Icc a (a + 2 * δ) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hdis
  rw [hemp]
  simp

lemma card_le_of_separated_Icc {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) {smin lo hi : ℝ}
    (hs : 0 < smin) (hlo : lo ≤ hi)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → smin ≤ |f x - f y|)
    (hbound : ∀ x ∈ s, lo ≤ f x ∧ f x ≤ hi) :
    (s.card : ℝ) ≤ (hi - lo) / smin + 1 := by
  let g : α → ℕ := fun x => ⌊(f x - lo) / smin⌋₊
  have hmem : ∀ x ∈ s, g x ∈ Finset.range (⌊(hi - lo) / smin⌋₊ + 1) := by
    intro x hx
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hbound x hx).2 lo) hs.le
  have hinj : Set.InjOn g s := by
    intro x hx y hy hxy
    by_contra hne
    have hsep' := hsep x hx y hy hne
    rcases le_total (f x) (f y) with hle | hle
    · have hpos : smin ≤ f y - f x := by
        have habs : |f x - f y| = f y - f x := by
          rw [abs_of_nonpos (by linarith : f x - f y ≤ 0)]
          ring
        rwa [habs] at hsep'
      have hsub : f y - lo = (f x - lo) + (f y - f x) := by ring
      have hdiv : (f x - lo) / smin + 1 ≤ (f y - lo) / smin := by
        rw [hsub, add_div]
        have hfxnon : 0 ≤ (f x - lo) / smin :=
          div_nonneg (sub_nonneg.mpr (hbound x hx).1) hs.le
        have hdivsep : 1 ≤ (f y - f x) / smin := by
          rw [le_div_iff₀ hs]
          simpa [one_mul] using hpos
        linarith
      have hfloor : g x + 1 ≤ g y := by
        dsimp [g]
        rw [← Nat.floor_add_one (by
          exact div_nonneg (sub_nonneg.mpr (hbound x hx).1) hs.le)]
        exact Nat.floor_mono hdiv
      omega
    · have hpos : smin ≤ f x - f y := by
        have habs : |f x - f y| = f x - f y := by
          rw [abs_of_nonneg (by linarith : 0 ≤ f x - f y)]
        rwa [habs] at hsep'
      have hsub : f x - lo = (f y - lo) + (f x - f y) := by ring
      have hdiv : (f y - lo) / smin + 1 ≤ (f x - lo) / smin := by
        rw [hsub, add_div]
        have hfynon : 0 ≤ (f y - lo) / smin :=
          div_nonneg (sub_nonneg.mpr (hbound y hy).1) hs.le
        have hdivsep : 1 ≤ (f x - f y) / smin := by
          rw [le_div_iff₀ hs]
          simpa [one_mul] using hpos
        linarith
      have hfloor : g y + 1 ≤ g x := by
        dsimp [g]
        rw [← Nat.floor_add_one (by
          exact div_nonneg (sub_nonneg.mpr (hbound y hy).1) hs.le)]
        exact Nat.floor_mono hdiv
      omega
  have hcard := Finset.card_le_card_of_injOn g hmem hinj
  rw [Finset.card_range] at hcard
  have hle : (s.card : ℝ) ≤ (⌊(hi - lo) / smin⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard
  have hfl : (⌊(hi - lo) / smin⌋₊ : ℝ) ≤ (hi - lo) / smin :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hlo) hs.le)
  linarith

end R08bAux

theorem Conjectures.TriangleLogSaving.R08b : (∀ (δ Llen smin : ℝ) (nR nQ : ℕ) (R : Fin nR → ℝ) (Q : Fin nQ → ℝ),
  0 < δ → 0 < Llen → 0 < smin →
  (∀ i j : Fin nR, i ≠ j → smin ≤ |R i - R j|) →
  let coll : ℝ → ℕ := fun τ0 =>
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin nR × Fin nQ => |R p.1 - (Q p.2 + τ0)| ≤ δ)).card
  (1 / Llen) * (∫ τ0 in (0 : ℝ)..Llen, (coll τ0 : ℝ))
    ≤ (2 * δ / Llen) * (nQ : ℝ) * ((Llen + 2 * δ) / smin + 2)) := by
  classical
  intro δ Llen smin nR nQ R Q hδ hL hs hsep
  let coll : ℝ → ℕ := fun τ0 =>
    ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin nR × Fin nQ => |R p.1 - (Q p.2 + τ0)| ≤ δ)).card
  change (1 / Llen) * (∫ τ0 in (0 : ℝ)..Llen, (coll τ0 : ℝ))
    ≤ (2 * δ / Llen) * (nQ : ℝ) * ((Llen + 2 * δ) / smin + 2)
  let a : Fin nR × Fin nQ → ℝ := fun p => R p.1 - Q p.2 - δ
  let F : Fin nR × Fin nQ → ℝ → ℝ := fun p τ =>
    Set.indicator (Set.Icc (a p) (a p + 2 * δ)) (fun _ => (1 : ℝ)) τ
  have hF_eq : ∀ (p : Fin nR × Fin nQ) (τ : ℝ),
      (if |R p.1 - (Q p.2 + τ)| ≤ δ then (1 : ℝ) else 0) = F p τ := by
    intro p τ
    by_cases h : |R p.1 - (Q p.2 + τ)| ≤ δ
    · have hmem : τ ∈ Set.Icc (a p) (a p + 2 * δ) := by
        rw [Set.mem_Icc]
        change R p.1 - Q p.2 - δ ≤ τ ∧ τ ≤ R p.1 - Q p.2 - δ + 2 * δ
        have habs := abs_le.mp h
        constructor <;> linarith [habs.1, habs.2]
      rw [if_pos h]
      dsimp [F]
      rw [Set.indicator_of_mem hmem]
    · have hnot : τ ∉ Set.Icc (a p) (a p + 2 * δ) := by
        intro hmem
        rw [Set.mem_Icc] at hmem
        change R p.1 - Q p.2 - δ ≤ τ ∧ τ ≤ R p.1 - Q p.2 - δ + 2 * δ at hmem
        apply h
        rw [abs_le]
        constructor <;> linarith [hmem.1, hmem.2]
      rw [if_neg h]
      dsimp [F]
      rw [Set.indicator_of_notMem hnot]
  have hcoll : ∀ τ : ℝ, (coll τ : ℝ) =
      ∑ i : Fin nR, ∑ j : Fin nQ,
        (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0) := by
    intro τ
    dsimp [coll]
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
  let Ij : Fin nQ → Finset (Fin nR) := fun j =>
    Finset.univ.filter (fun i =>
      (Set.Ioc (0 : ℝ) Llen ∩ Set.Icc (a (i, j)) (a (i, j) + 2 * δ)).Nonempty)
  have hJcard : ∀ j : Fin nQ,
      ((Ij j).card : ℝ) ≤ (Llen + 2 * δ) / smin + 2 := by
    intro j
    have hlo : Q j - δ ≤ Q j + Llen + δ := by linarith [hδ.le, hL.le]
    have hbound : ∀ i ∈ Ij j, Q j - δ ≤ R i ∧ R i ≤ Q j + Llen + δ := by
      intro i hi
      dsimp [Ij] at hi
      rcases Finset.mem_filter.mp hi with ⟨_, hne⟩
      rcases hne with ⟨τ, hτ⟩
      rw [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc] at hτ
      rcases hτ with ⟨⟨hτ0, hτL⟩, ⟨hτa, hτb⟩⟩
      dsimp [a] at hτa hτb
      constructor <;> linarith
    have hcard := R08bAux.card_le_of_separated_Icc (Ij j) R hs hlo
      (fun i1 _ i2 _ hne => hsep i1 i2 hne) hbound
    have hdiff : Q j + Llen + δ - (Q j - δ) = Llen + 2 * δ := by ring
    rw [hdiff] at hcard
    linarith
  have htermInt : ∀ (i : Fin nR) (j : Fin nQ),
      IntervalIntegrable
        (fun τ : ℝ => if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)
        MeasureTheory.volume 0 Llen := by
    intro i j
    have hpfun : (fun τ : ℝ => if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0) =
        F (i, j) := by
      funext τ
      exact hF_eq (i, j) τ
    rw [hpfun]
    exact R08bAux.intervalIntegrable_indicator_Icc (a (i, j)) δ Llen hL.le
  have hIntegralEq : (∫ τ in (0 : ℝ)..Llen, (coll τ : ℝ)) =
      ∑ j : Fin nQ, ∑ i : Fin nR,
        (∫ τ in (0 : ℝ)..Llen,
          (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) := by
    have hstep1 : (∫ τ in (0 : ℝ)..Llen, (coll τ : ℝ)) =
        ∑ i : Fin nR, ∫ τ in (0 : ℝ)..Llen,
          (∑ j : Fin nQ,
            (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) := by
      rw [show (fun τ : ℝ => (coll τ : ℝ)) =
          fun τ : ℝ => ∑ i : Fin nR, ∑ j : Fin nQ,
            (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0) by
        funext τ
        exact hcoll τ]
      rw [intervalIntegral.integral_finsetSum]
      intro i _
      have hpi : (∑ j : Fin nQ,
          (fun τ : ℝ => if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) =
          (fun τ : ℝ => ∑ j : Fin nQ,
            (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) := by
        funext τ
        rw [Finset.sum_apply]
      rw [← hpi]
      exact IntervalIntegrable.sum Finset.univ (fun j _ => htermInt i j)
    calc
      (∫ τ in (0 : ℝ)..Llen, (coll τ : ℝ)) =
          ∑ i : Fin nR, ∫ τ in (0 : ℝ)..Llen,
            (∑ j : Fin nQ,
              (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) := hstep1
      _ = ∑ i : Fin nR, ∑ j : Fin nQ,
            (∫ τ in (0 : ℝ)..Llen,
              (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_finsetSum]
        intro j _
        exact htermInt i j
      _ = ∑ j : Fin nQ, ∑ i : Fin nR,
            (∫ τ in (0 : ℝ)..Llen,
              (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)) := Finset.sum_comm
  have hperj : ∀ j : Fin nQ,
      (∑ i : Fin nR,
        (∫ τ in (0 : ℝ)..Llen,
          (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)))
      ≤ 2 * δ * ((Llen + 2 * δ) / smin + 2) := by
    intro j
    have hterm : ∀ i : Fin nR,
        (∫ τ in (0 : ℝ)..Llen,
          (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0))
        ≤ (if i ∈ Ij j then 2 * δ else 0) := by
      intro i
      have hpfun : (fun τ : ℝ => if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0) =
          F (i, j) := by
        funext τ
        exact hF_eq (i, j) τ
      by_cases hi : i ∈ Ij j
      · rw [if_pos hi, hpfun]
        simpa [F] using
          R08bAux.integral_indicator_Icc_le (a (i, j)) δ Llen hL.le hδ.le
      · rw [if_neg hi, hpfun]
        have hdis : ¬ (Set.Ioc (0 : ℝ) Llen ∩
            Set.Icc (a (i, j)) (a (i, j) + 2 * δ)).Nonempty := by
          intro hne
          apply hi
          change i ∈ Finset.univ.filter (fun i =>
            (Set.Ioc (0 : ℝ) Llen ∩ Set.Icc (a (i, j)) (a (i, j) + 2 * δ)).Nonempty)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hzero := R08bAux.integral_indicator_Icc_eq_zero (a (i, j)) δ Llen hL.le hdis
        simpa [F] using hzero.le
    calc
      (∑ i : Fin nR,
        (∫ τ in (0 : ℝ)..Llen,
          (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)))
          ≤ ∑ i : Fin nR, (if i ∈ Ij j then 2 * δ else 0) :=
            Finset.sum_le_sum (fun i _ => hterm i)
      _ = 2 * δ * ((Ij j).card : ℝ) := by
        rw [← Finset.sum_filter]
        have hset : (Finset.univ.filter (fun i : Fin nR => i ∈ Ij j)) = Ij j := by
          ext i
          simp
        rw [hset, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ 2 * δ * ((Llen + 2 * δ) / smin + 2) := by
        exact mul_le_mul_of_nonneg_left (hJcard j) (by linarith [hδ])
  have hboundIntegral : (∫ τ in (0 : ℝ)..Llen, (coll τ : ℝ)) ≤
      (nQ : ℝ) * (2 * δ * ((Llen + 2 * δ) / smin + 2)) := by
    rw [hIntegralEq]
    calc
      (∑ j : Fin nQ, ∑ i : Fin nR,
        (∫ τ in (0 : ℝ)..Llen,
          (if |R i - (Q j + τ)| ≤ δ then (1 : ℝ) else 0)))
          ≤ ∑ j : Fin nQ, (2 * δ * ((Llen + 2 * δ) / smin + 2)) :=
            Finset.sum_le_sum (fun j _ => hperj j)
      _ = (nQ : ℝ) * (2 * δ * ((Llen + 2 * δ) / smin + 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (1 / Llen) * (∫ τ0 in (0 : ℝ)..Llen, (coll τ0 : ℝ))
        ≤ (1 / Llen) * ((nQ : ℝ) * (2 * δ * ((Llen + 2 * δ) / smin + 2))) := by
          apply mul_le_mul_of_nonneg_left hboundIntegral
          positivity
    _ = (2 * δ / Llen) * (nQ : ℝ) * ((Llen + 2 * δ) / smin + 2) := by
      field_simp [hL.ne']
