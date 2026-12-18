import Conjectures.TriangleLogSaving.SV3.LargeH

open Real Filter Finset Set MeasureTheory
open scoped Topology Classical
open LixiangAnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.SV3Aux

namespace Conjectures.TriangleLogSaving.F04bAux

noncomputable section

private def BoundedMeasOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, |f x| ≤ M

private lemma BoundedMeasOn.integrableOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : BoundedMeasOn f (Set.Icc a b)) : IntegrableOn f (Set.Icc a b) := by
  rcases hf with ⟨hm, M, _, hM⟩
  refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa [Real.norm_eq_abs] using hM x hx

private lemma BoundedMeasOn.zero (S : Set ℝ) : BoundedMeasOn (fun _ => (0 : ℝ)) S :=
  ⟨measurable_const, 0, le_rfl, fun _ _ => by simp⟩

private lemma BoundedMeasOn.const (c : ℝ) (S : Set ℝ) : BoundedMeasOn (fun _ => c) S :=
  ⟨measurable_const, |c|, abs_nonneg c, fun _ _ => le_rfl⟩

private lemma BoundedMeasOn.add {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedMeasOn f S) (hg : BoundedMeasOn g S) :
    BoundedMeasOn (fun x => f x + g x) S := by
  rcases hf with ⟨hmf, Mf, hMf0, hMf⟩
  rcases hg with ⟨hmg, Mg, hMg0, hMg⟩
  refine ⟨hmf.add hmg, Mf + Mg, by linarith, fun x hx => ?_⟩
  exact (abs_add_le _ _).trans (by exact add_le_add (hMf x hx) (hMg x hx))

private lemma BoundedMeasOn.mul {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedMeasOn f S) (hg : BoundedMeasOn g S) :
    BoundedMeasOn (fun x => f x * g x) S := by
  rcases hf with ⟨hmf, Mf, hMf0, hMf⟩
  rcases hg with ⟨hmg, Mg, hMg0, hMg⟩
  refine ⟨hmf.mul hmg, Mf * Mg, mul_nonneg hMf0 hMg0, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hMf x hx) (hMg x hx) (abs_nonneg _) hMf0

private lemma BoundedMeasOn.sq {f : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedMeasOn f S) : BoundedMeasOn (fun x => f x ^ 2) S := by
  have h_eq : (fun x => f x ^ 2) = fun x => f x * f x := by funext x; ring
  rw [h_eq]
  exact hf.mul hf

private lemma BoundedMeasOn.const_mul (c : ℝ) {f : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedMeasOn f S) : BoundedMeasOn (fun x => c * f x) S :=
  (BoundedMeasOn.const c S).mul hf

private lemma BoundedMeasOn.finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) {S : Set ℝ}
    (hF : ∀ i ∈ s, BoundedMeasOn (F i) S) :
    BoundedMeasOn (fun x => ∑ i ∈ s, F i x) S := by
  induction s using Finset.induction_on with
  | empty => simpa using BoundedMeasOn.zero S
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma l2_integral_triangle {a b : ℝ} {f g : ℝ → ℝ}
    (hf : BoundedMeasOn f (Set.Icc a b)) (hg : BoundedMeasOn g (Set.Icc a b)) :
    Real.sqrt (∫ x in Set.Icc a b, (f x + g x) ^ 2) ≤
      Real.sqrt (∫ x in Set.Icc a b, f x ^ 2) + Real.sqrt (∫ x in Set.Icc a b, g x ^ 2) := by
  set S := Set.Icc a b
  set A := ∫ x in S, f x ^ 2
  set B := ∫ x in S, f x * g x
  set C := ∫ x in S, g x ^ 2
  have hA : 0 ≤ A := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hC : 0 ≤ C := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hif2 : IntegrableOn (fun x => f x ^ 2) S := hf.sq.integrableOn_Icc
  have hig2 : IntegrableOn (fun x => g x ^ 2) S := hg.sq.integrableOn_Icc
  have hifg : IntegrableOn (fun x => f x * g x) S := (hf.mul hg).integrableOn_Icc
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x in S, (t * f x - g x) ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 + (-(2 * t)) * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    have h1 : IntegrableOn (fun x => t ^ 2 * f x ^ 2) S := hif2.const_mul (t ^ 2)
    have h2 : IntegrableOn (fun x => -(2 * t) * (f x * g x)) S := hifg.const_mul (-(2 * t))
    have h12 : IntegrableOn (fun x => t ^ 2 * f x ^ 2 + -(2 * t) * (f x * g x)) S := h1.add h2
    rw [hexp, MeasureTheory.integral_add h12 hig2, MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hq := hquad ((C + 1) / (2 * B))
        rw [hA0] at hq
        exact absurd hq (by
          have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
          linarith)
      rw [hA0, hB0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (B / A)
      have hrew : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hrew] at hq
      have h1 : B ^ 2 / A ≤ C := by linarith
      exact ((div_le_iff₀ hApos).mp h1).trans_eq (mul_comm C A)
  have hB_le : B ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA]
    calc B ≤ |B| := le_abs_self B
      _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hcs
  have hsum_eq : (∫ x in S, (f x + g x) ^ 2) = A + 2 * B + C := by
    have hexp : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    have h2fg : IntegrableOn (fun x => 2 * (f x * g x)) S := hifg.const_mul 2
    have h12 : IntegrableOn (fun x => f x ^ 2 + 2 * (f x * g x)) S := hif2.add h2fg
    rw [hexp, MeasureTheory.integral_add h12 hig2, MeasureTheory.integral_add hif2 h2fg,
      MeasureTheory.integral_const_mul]
  rw [hsum_eq]
  have hsq_le : A + 2 * B + C ≤ (Real.sqrt A + Real.sqrt C) ^ 2 := by
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
    nlinarith
  calc Real.sqrt (A + 2 * B + C)
      ≤ Real.sqrt ((Real.sqrt A + Real.sqrt C) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt A + Real.sqrt C := Real.sqrt_sq (by positivity)

private lemma l2_integral_sum_le {a b : ℝ} {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ t, BoundedMeasOn (F i) (Set.Icc a b)) :
    Real.sqrt (∫ x in Set.Icc a b, (∑ i ∈ t, F i x) ^ 2) ≤
      ∑ i ∈ t, Real.sqrt (∫ x in Set.Icc a b, F i x ^ 2) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => (∑ i ∈ insert k s, F i x) ^ 2) =
        fun x => (F k x + ∑ i ∈ s, F i x) ^ 2 := by
      funext x; rw [Finset.sum_insert hk]
    rw [h1, Finset.sum_insert hk]
    have hbm_k := hF k (Finset.mem_insert_self k s)
    have hbm_s := BoundedMeasOn.finset_sum s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have htri := l2_integral_triangle hbm_k hbm_s
    have hih := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    linarith

private lemma svDelta_boundedMeasOn {X H : ℝ} (hX : 0 < X) (hH : 0 < H) {d : ℕ} (hd : 1 ≤ d) :
    BoundedMeasOn (fun x : ℝ => svDelta (x / (d : ℝ)) (H / (d : ℝ))) (Set.Icc X (2 * X)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hQ_mono : Monotone svQ := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
      fun _ _ _ => by unfold svSq; split_ifs <;> norm_num
  have hmeas : Measurable (fun x : ℝ => svDelta (x / (d : ℝ)) (H / (d : ℝ))) := by
    have hm1 : Measurable (fun x : ℝ => svQ (x / (d : ℝ) + H / (d : ℝ))) :=
      hQ_mono.measurable.comp ((measurable_id.div_const (d : ℝ)).add_const (H / (d : ℝ)))
    have hm2 : Measurable (fun x : ℝ => svQ (x / (d : ℝ))) :=
      hQ_mono.measurable.comp (measurable_id.div_const (d : ℝ))
    exact (hm1.sub hm2).sub_const _
  refine ⟨hmeas, H / (d : ℝ) + 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x / (d : ℝ) := div_nonneg (by linarith [hx.1]) hd_pos.le
  have hh0 : 0 ≤ H / (d : ℝ) := by positivity
  have hfl_le : ⌊x / (d : ℝ)⌋₊ ≤ ⌊x / (d : ℝ) + H / (d : ℝ)⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊x / (d : ℝ) + H / (d : ℝ)⌋₊ :=
    Finset.Icc_subset_Icc_right hfl_le
  have hQ_nn : 0 ≤ svQ (x / (d : ℝ) + H / (d : ℝ)) - svQ (x / (d : ℝ)) := by
    unfold svQ
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq)
      fun _ _ _ => by unfold svSq; split_ifs <;> norm_num]
  have hQ_ub : svQ (x / (d : ℝ) + H / (d : ℝ)) - svQ (x / (d : ℝ)) ≤ H / (d : ℝ) + 1 := by
    unfold svQ
    have hsd : Finset.Icc 1 ⌊x / (d : ℝ) + H / (d : ℝ)⌋₊ \ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ =
        Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + H / (d : ℝ)⌋₊ := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← Finset.sum_sdiff_eq_sub hsub, hsd]
    calc _ ≤ ∑ _k ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + H / (d : ℝ)⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
      _ = (⌊x / (d : ℝ) + H / (d : ℝ)⌋₊ : ℝ) - (⌊x / (d : ℝ)⌋₊ : ℝ) := by
          simp [Nat.cast_sub hfl_le]
      _ ≤ H / (d : ℝ) + 1 := by
          linarith [Nat.floor_le (by linarith : 0 ≤ x / (d : ℝ) + H / (d : ℝ)),
            Nat.lt_floor_add_one (x / (d : ℝ))]
  have hmean_ub : (6 / Real.pi ^ 2) * (H / (d : ℝ)) ≤ H / (d : ℝ) := by
    have : 6 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
    nlinarith
  unfold svDelta
  rw [abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * (H / (d : ℝ)) by positivity]

private lemma f04b_small_h_cont {X H : ℝ} (hX : 2 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X)
    {d : ℕ} (hd : 1 ≤ d) (hdH : H < (d : ℝ)) :
    (∫ x in Set.Icc X (2 * X), svDelta (x / (d : ℝ)) (H / (d : ℝ)) ^ 2) / X ≤
      8 * (H / (d : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  set h := H / (d : ℝ)
  have hh0 : 0 < h := by positivity
  have hh1 : h < 1 := (div_lt_one hd_pos).mpr hdH
  set M := ⌊3 * X / (d : ℝ)⌋₊
  let ind : ℕ → ℝ → ℝ := fun k x =>
    (Set.Ico ((k : ℝ) * (d : ℝ) - H) ((k : ℝ) * (d : ℝ))).indicator (fun _ => (1 : ℝ)) x
  let G : ℝ → ℝ := fun x => 2 * (∑ k ∈ Finset.Icc 1 M, ind k x) + 2 * h ^ 2
  have hpt : ∀ x ∈ Set.Icc X (2 * X), svDelta (x / (d : ℝ)) h ^ 2 ≤ G x := by
    intro x hx
    have hx0 : 0 ≤ x / (d : ℝ) := div_nonneg (by linarith [hx.1]) hd_pos.le
    have hfl_le : ⌊x / (d : ℝ)⌋₊ ≤ ⌊x / (d : ℝ) + h⌋₊ := Nat.floor_mono (by linarith)
    have hfl_ub : ⌊x / (d : ℝ) + h⌋₊ ≤ ⌊x / (d : ℝ)⌋₊ + 1 := by
      have hlt : x / (d : ℝ) + h < ((⌊x / (d : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.lt_floor_add_one (x / (d : ℝ))]
      have hlt2 := (Nat.floor_lt (by linarith)).mpr hlt
      omega
    have hsub : Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊x / (d : ℝ) + h⌋₊ :=
      Finset.Icc_subset_Icc_right hfl_le
    have hsd : Finset.Icc 1 ⌊x / (d : ℝ) + h⌋₊ \ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ =
        Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + h⌋₊ := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdiff_eq : svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ)) =
        ∑ k ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + h⌋₊, svSq k := by
      unfold svQ; rw [← Finset.sum_sdiff_eq_sub hsub, hsd]
    have hdiff_nn : 0 ≤ svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ)) := by
      rw [hdiff_eq]; exact Finset.sum_nonneg fun _ _ => by unfold svSq; split_ifs <;> norm_num
    have hdiff_le1 : svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ)) ≤ 1 := by
      rw [hdiff_eq]
      calc _ ≤ ∑ _k ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + h⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
        _ = ((⌊x / (d : ℝ) + h⌋₊ - ⌊x / (d : ℝ)⌋₊ : ℕ) : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast (show ⌊x / (d : ℝ) + h⌋₊ - ⌊x / (d : ℝ)⌋₊ ≤ 1 by omega)
    have hdiff_ind : svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ)) ≤ ∑ k ∈ Finset.Icc 1 M, ind k x := by
      rw [hdiff_eq]
      have hsubM : Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + h⌋₊ ⊆ Finset.Icc 1 M := by
        intro k hk
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
        refine ⟨by omega, hk.2.trans ?_⟩
        exact Nat.floor_mono (by
          dsimp only [h]; rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith [hx.2]) hd_pos.le)
      calc _ ≤ ∑ k ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊x / (d : ℝ) + h⌋₊, ind k x := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Ioc] at hk
            have hk_gt : x / (d : ℝ) < (k : ℝ) := (Nat.floor_lt hx0).mp hk.1
            have hk_le : (k : ℝ) ≤ x / (d : ℝ) + h :=
              (Nat.le_floor_iff (by linarith)).mp hk.2
            have hmem : x ∈ Set.Ico ((k : ℝ) * (d : ℝ) - H) ((k : ℝ) * (d : ℝ)) := by
              refine ⟨?_, ?_⟩
              · have h1 : (k : ℝ) * (d : ℝ) ≤ (x / (d : ℝ) + H / (d : ℝ)) * (d : ℝ) :=
                  mul_le_mul_of_nonneg_right hk_le hd_pos.le
                have h2 : (x / (d : ℝ) + H / (d : ℝ)) * (d : ℝ) = x + H := by
                  field_simp [hd_pos.ne']
                linarith
              · have h1 : (x / (d : ℝ)) * (d : ℝ) < (k : ℝ) * (d : ℝ) :=
                  mul_lt_mul_of_pos_right hk_gt hd_pos
                rwa [div_mul_cancel₀ x hd_pos.ne'] at h1
            dsimp only [ind]; rw [Set.indicator_of_mem hmem]
            unfold svSq; split_ifs <;> norm_num
        _ ≤ ∑ k ∈ Finset.Icc 1 M, ind k x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubM fun k _ _ => by
              dsimp only [ind]; exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    have h6pi : 6 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
    have hsq1 : (svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ))) ^ 2 ≤
        svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ)) := by nlinarith
    have hsq2 : ((6 / Real.pi ^ 2) * h) ^ 2 ≤ h ^ 2 := by
      have : (6 / Real.pi ^ 2) * h ≤ h := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * h by positivity]
    dsimp only [svDelta, G]
    nlinarith [sq_nonneg ((svQ (x / (d : ℝ) + h) - svQ (x / (d : ℝ))) + (6 / Real.pi ^ 2) * h)]
  have hi_l : IntegrableOn (fun x => svDelta (x / (d : ℝ)) h ^ 2) (Set.Icc X (2 * X)) :=
    (svDelta_boundedMeasOn hX0 hH0 hd).sq.integrableOn_Icc
  have hi_ind : ∀ k : ℕ, IntegrableOn (ind k) (Set.Icc X (2 * X)) := fun k =>
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        dsimp only [ind]
        by_cases hx : x ∈ Set.Ico ((k : ℝ) * (d : ℝ) - H) ((k : ℝ) * (d : ℝ))
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx])
  have hi_sum_gen : ∀ s : Finset ℕ, IntegrableOn (fun x => ∑ k ∈ s, ind k x) (Set.Icc X (2 * X)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun x => ∑ k ∈ insert a s, ind k x) = fun x => ind a x + ∑ k ∈ s, ind k x := by
        funext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hi_ind a).add ih
  have hint_sum_gen : ∀ s : Finset ℕ,
      (∫ x in Set.Icc X (2 * X), ∑ k ∈ s, ind k x) = ∑ k ∈ s, ∫ x in Set.Icc X (2 * X), ind k x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (fun x => ∑ k ∈ insert a s, ind k x) = fun x => ind a x + ∑ k ∈ s, ind k x := by
        funext x; exact Finset.sum_insert ha
      rw [h1, MeasureTheory.integral_add (hi_ind a) (hi_sum_gen s), ih, Finset.sum_insert ha]
  have hi_sum : IntegrableOn (fun x => ∑ k ∈ Finset.Icc 1 M, ind k x) (Set.Icc X (2 * X)) :=
    hi_sum_gen (Finset.Icc 1 M)
  have hi_2sum : IntegrableOn (fun x => 2 * ∑ k ∈ Finset.Icc 1 M, ind k x) (Set.Icc X (2 * X)) :=
    hi_sum.const_mul 2
  have hi_c : IntegrableOn (fun _x : ℝ => 2 * h ^ 2) (Set.Icc X (2 * X)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hi_G : IntegrableOn G (Set.Icc X (2 * X)) := hi_2sum.add hi_c
  have hint_ind : ∀ k : ℕ, (∫ x in Set.Icc X (2 * X), ind k x) ≤ H := by
    intro k
    set a_k : ℝ := (k : ℝ) * (d : ℝ) - H
    set b_k : ℝ := (k : ℝ) * (d : ℝ)
    have hab_k : a_k ≤ b_k := by dsimp only [a_k, b_k]; linarith
    have hi_univ : Integrable ((Set.Ico a_k b_k).indicator (fun _ => (1 : ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Ico
    have hle_u : (∫ x in Set.Icc X (2 * X), (Set.Ico a_k b_k).indicator (fun _ => (1 : ℝ)) x) ≤
        ∫ x in (Set.univ : Set ℝ), (Set.Ico a_k b_k).indicator (fun _ => (1 : ℝ)) x :=
      MeasureTheory.setIntegral_mono_set hi_univ.integrableOn
        (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => by norm_num) x)
        (Eventually.of_forall (Set.subset_univ _))
    have hrhs : (∫ x in (Set.univ : Set ℝ), (Set.Ico a_k b_k).indicator (fun _ => (1 : ℝ)) x) = H := by
      rw [MeasureTheory.setIntegral_univ, MeasureTheory.integral_indicator measurableSet_Ico,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hab_k]
      dsimp only [a_k, b_k]; ring
    exact hle_u.trans_eq hrhs
  have hint_G : (∫ x in Set.Icc X (2 * X), G x) ≤ 8 * X * h := by
    dsimp only [G]
    rw [MeasureTheory.integral_add hi_2sum hi_c,
      MeasureTheory.integral_const_mul,
      hint_sum_gen (Finset.Icc 1 M),
      MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith : X ≤ 2 * X)]
    have hsum_le : (∑ k ∈ Finset.Icc 1 M, ∫ x in Set.Icc X (2 * X), ind k x) ≤ (M : ℝ) * H := by
      calc _ ≤ ∑ _k ∈ Finset.Icc 1 M, H := Finset.sum_le_sum fun k _ => hint_ind k
        _ = (M : ℝ) * H := by simp
    have hMH : (M : ℝ) * H ≤ 3 * X * h := by
      have hM : (M : ℝ) ≤ 3 * X / (d : ℝ) := Nat.floor_le (by positivity)
      calc (M : ℝ) * H ≤ (3 * X / (d : ℝ)) * H := mul_le_mul_of_nonneg_right hM hH0.le
        _ = 3 * X * h := by dsimp only [h]; ring
    have hh2 : h ^ 2 ≤ h := by nlinarith
    nlinarith
  have hint_le := (MeasureTheory.setIntegral_mono_on hi_l hi_G measurableSet_Icc hpt).trans hint_G
  calc (∫ x in Set.Icc X (2 * X), svDelta (x / (d : ℝ)) h ^ 2) / X
      ≤ (8 * X * h) / X := div_le_div_of_nonneg_right hint_le hX0.le
    _ = 8 * h := by field_simp [hX0.ne']

private lemma f04b_scale_int {X H : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    (∫ x in Set.Icc X (2 * X), svDelta (x / (d : ℝ)) (H / (d : ℝ)) ^ 2) / X =
      (∫ u in Set.Icc (X / (d : ℝ)) (2 * (X / (d : ℝ))), svDelta u (H / (d : ℝ)) ^ 2) /
        (X / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1 : (∫ x in Set.Icc X (2 * X), svDelta (x / (d : ℝ)) (H / (d : ℝ)) ^ 2) =
      (d : ℝ) * ∫ u in Set.Icc (X / (d : ℝ)) (2 * (X / (d : ℝ))), svDelta u (H / (d : ℝ)) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
      ← intervalIntegral.integral_of_le (by
        have : X / (d : ℝ) ≤ 2 * (X / (d : ℝ)) := by linarith [show 0 < X / (d : ℝ) by positivity]
        exact this)]
    have hcomp := intervalIntegral.integral_comp_div (f := fun u => svDelta u (H / (d : ℝ)) ^ 2)
      (a := X) (b := 2 * X) hd_pos.ne'
    simpa only [mul_div_assoc, smul_eq_mul] using hcomp
  rw [h1]
  field_simp [hX.ne', hd_pos.ne']

private lemma f04b_err_expansion {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (_hHX : H ≤ X)
    {N : ℕ} (hN : ⌊2 * X + H⌋₊ ≤ N) {x : ℝ} (hx : x ∈ Set.Icc X (2 * X)) :
    (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, svV 1 q) - svM 1 * H =
      (∑ d ∈ Finset.Icc 1 N, svC 1 d * svDelta (x / (d : ℝ)) (H / (d : ℝ))) -
        H * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0) := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hH0 : 0 ≤ H := by linarith
  have hIcc_eq : Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊ := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc_eq]
  have hsum_v : (∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, svV 1 q) =
      ∑ d ∈ Finset.Icc 1 N, svC 1 d * (svQ ((x + H) / (d : ℝ)) - svQ (x / (d : ℝ))) := by
    have hstep1 : (∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊, svV 1 q) =
        ∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊x + H⌋₊,
          ∑ d ∈ Finset.Icc 1 N, if d ∣ q then svC 1 d * svSq (q / d) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := by
        have := (Finset.mem_Ioc.mp hq).1; omega
      have hqN : q ≤ N := by
        have h1 := (Finset.mem_Ioc.mp hq).2
        have h2 : ⌊x + H⌋₊ ≤ ⌊2 * X + H⌋₊ := Nat.floor_mono (by linarith [hx.2])
        omega
      rw [svV_conv one_pos (by omega)]
      have hdiv_sub : q.divisors ⊆ Finset.Icc 1 N := by
        intro d hd
        have hd_pos := Nat.pos_of_mem_divisors hd
        have hd_le := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        exact Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hqN⟩
      rw [← Finset.sum_subset hdiv_sub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd := Nat.dvd_of_mem_divisors hd
        simp only [hdvd, ↓reduceIte, svSq]
        split_ifs <;> ring
      · intro d _ hd_not
        have hndvd : ¬ d ∣ q := fun hdvd => hd_not (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩)
        simp [hndvd]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hfl_le : ⌊x / (d : ℝ)⌋₊ ≤ ⌊(x + H) / (d : ℝ)⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
    have hQ_sub : svQ ((x + H) / (d : ℝ)) - svQ (x / (d : ℝ)) =
        ∑ k ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + H) / (d : ℝ)⌋₊, svSq k := by
      unfold svQ
      have hsub : Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊(x + H) / (d : ℝ)⌋₊ :=
        Finset.Icc_subset_Icc_right hfl_le
      have hsd : Finset.Icc 1 ⌊(x + H) / (d : ℝ)⌋₊ \ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊ =
          Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + H) / (d : ℝ)⌋₊ := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [← Finset.sum_sdiff_eq_sub hsub, hsd]
    rw [hQ_sub]
    refine Finset.sum_nbij (fun q => q / d) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
      rcases hq with ⟨⟨hql, hqr⟩, ⟨k, rfl⟩⟩
      rw [Nat.mul_div_cancel_left k (by omega)]
      constructor
      · rw [Nat.floor_lt (by positivity)]
        have hlt : x < ((d * k : ℕ) : ℝ) := (Nat.floor_lt hx0).mp hql
        push_cast at hlt
        exact (div_lt_iff₀ hd_pos).mpr (by linarith)
      · rw [Nat.le_floor_iff (by positivity)]
        have hle : ((d * k : ℕ) : ℝ) ≤ x + H := (Nat.le_floor_iff (by linarith)).mp hqr
        push_cast at hle
        exact (le_div_iff₀ hd_pos).mpr (by linarith)
    · intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp hq₁).2
      have h2 := (Finset.mem_filter.mp hq₂).2
      calc q₁ = d * (q₁ / d) := (Nat.mul_div_cancel' h1).symm
        _ = d * (q₂ / d) := by rw [heq]
        _ = q₂ := Nat.mul_div_cancel' h2
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Ioc] at hk
      refine ⟨d * k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩),
        Nat.mul_div_cancel_left k (by omega)⟩
      · rw [Nat.floor_lt hx0]
        have hlt : x / (d : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).mp hk.1
        have := (div_lt_iff₀ hd_pos).mp hlt
        push_cast; linarith
      · rw [Nat.le_floor_iff (by linarith)]
        have hle : (k : ℝ) ≤ (x + H) / (d : ℝ) := (Nat.le_floor_iff (by positivity)).mp hk.2
        have := (le_div_iff₀ hd_pos).mp hle
        push_cast; linarith
    · intro q _; rfl
  have hM_split : svM 1 * H =
      (∑ d ∈ Finset.Icc 1 N, svC 1 d * ((6 / Real.pi ^ 2) * (H / (d : ℝ)))) +
        H * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0) := by
    have hsum_c := svC_div_summable one_pos
    have hsplit := (hsum_c.sum_add_tsum_compl (s := Finset.range (N + 1))).symm
    have hcompl : (∑' d : ↥(Finset.range (N + 1) : Set ℕ)ᶜ, svC 1 (d : ℕ) / ((d : ℕ) : ℝ)) =
        ∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0 := by
      rw [tsum_subtype ((Finset.range (N + 1) : Set ℕ)ᶜ) (fun r : ℕ => svC 1 r / (r : ℝ))]
      refine tsum_congr fun r => ?_
      simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
      by_cases hlt : N < r
      · have hnr : ¬ r < N + 1 := by omega
        simp only [hnr, hlt, not_false_eq_true, ↓reduceIte]
      · have hnr : r < N + 1 := by omega
        simp only [hnr, hlt, not_true_eq_false, ↓reduceIte]
    have hrange_eq : (∑ d ∈ Finset.range (N + 1), svC 1 d / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 N, svC 1 d / (d : ℝ) := by
      rw [Finset.sum_range_succ']
      have h0 : svC 1 0 / ((0 : ℕ) : ℝ) = 0 := by simp [svC]
      rw [h0, add_zero]
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; dsimp only at h; omega
      · intro d hd; simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        exact ⟨d - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro k _; rfl
    unfold svM
    rw [hsplit, hcompl, hrange_eq]
    have hdist : (6 / Real.pi ^ 2) * (∑ d ∈ Finset.Icc 1 N, svC 1 d / (d : ℝ)) * H =
        ∑ d ∈ Finset.Icc 1 N, svC 1 d * ((6 / Real.pi ^ 2) * (H / (d : ℝ))) := by
      rw [mul_comm _ H, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    linarith
  rw [hsum_v, hM_split]
  have hsub_sum : (∑ d ∈ Finset.Icc 1 N, svC 1 d * (svQ ((x + H) / (d : ℝ)) - svQ (x / (d : ℝ)))) -
      (∑ d ∈ Finset.Icc 1 N, svC 1 d * ((6 / Real.pi ^ 2) * (H / (d : ℝ)))) =
      ∑ d ∈ Finset.Icc 1 N, svC 1 d * svDelta (x / (d : ℝ)) (H / (d : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold svDelta
    rw [add_div]
    ring
  linarith

private lemma f04b_cont_variance (hRH : RiemannHypothesisProp) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℝ), 2 ≤ X → 1 ≤ H → H ≤ X →
      (1 / X) * (∫ x in X..(2 * X),
        ((∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, svV 1 q) - svM 1 * H) ^ 2) ≤
        C * Real.rpow H (1 / 2 + δ) := by
  obtain ⟨C_sm, hCsm, H_sm⟩ := sv_small_h_variance
  obtain ⟨C_lg, hClg, H_lg⟩ := sv_large_h_variance hRH hδ
  set K := max C_sm C_lg
  have hK : 0 < K := lt_of_lt_of_le hCsm (le_max_left _ _)
  have hDelta : ∀ {Y h : ℝ}, 1 ≤ h → h ≤ Y →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ K * h ^ ((1 / 2 : ℝ) + δ) := by
    intro Y h hh1 hhY
    by_cases hle : h ≤ Y ^ (1 / 6 : ℝ)
    · have h1 := H_sm (hh1.trans hhY) hh1 hle
      have hpow : Real.sqrt h ≤ h ^ ((1 / 2 : ℝ) + δ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
      exact h1.trans (mul_le_mul (le_max_left _ _) hpow (Real.sqrt_nonneg _) hK.le)
    · exact (H_lg hh1 hhY (not_le.mp hle).le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨C₄, hC₄, HC₄⟩ := svC_summable_bound (s := 1 / 4) (by norm_num)
  set B := max (Real.sqrt K) (Real.sqrt 8)
  have hB : 0 < B := lt_of_lt_of_le (Real.sqrt_pos.mpr hK) (le_max_left _ _)
  have hP1 : svP (1 / 4) 1 = 1 := by simp [svP]
  refine ⟨(B * C₄) ^ 2, by positivity, ?_⟩
  intro X H hX hH1 hHX
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := by linarith
  set err : ℝ → ℝ := fun x => (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, svV 1 q) - svM 1 * H
  have hint_eq : (1 / X) * (∫ x in X..(2 * X), err x ^ 2) =
      (∫ x in Set.Icc X (2 * X), err x ^ 2) / X := by
    rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, one_div, inv_mul_eq_div]
  rw [hint_eq]
  have hd_bd : ∀ d : ℕ, 1 ≤ d →
      Real.sqrt ((∫ x in Set.Icc X (2 * X), svDelta (x / (d : ℝ)) (H / (d : ℝ)) ^ 2) / X) ≤
        B * H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    by_cases hdH : (d : ℝ) ≤ H
    · have h1 : (1 : ℝ) ≤ H / (d : ℝ) := (one_le_div hd_pos).mpr hdH
      have h2 : H / (d : ℝ) ≤ X / (d : ℝ) := div_le_div_of_nonneg_right hHX hd_pos.le
      have hsc := f04b_scale_int (H := H) hX0 hd
      have hvar := hsc.le.trans (hDelta h1 h2)
      have hpow_le : (H / (d : ℝ)) ^ ((1 / 2 : ℝ) + δ) ≤
          H ^ ((1 / 2 : ℝ) + δ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow hH0.le hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
      have hsq_rt : Real.sqrt (H ^ ((1 / 2 : ℝ) + δ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) =
          H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hH0.le, ← Real.rpow_mul hd_pos.le]
        congr 1 <;> congr 1 <;> ring
      calc Real.sqrt _ ≤ Real.sqrt (K * (H / (d : ℝ)) ^ ((1 / 2 : ℝ) + δ)) :=
            Real.sqrt_le_sqrt hvar
        _ ≤ Real.sqrt (K * (H ^ ((1 / 2 : ℝ) + δ) * (d : ℝ) ^ (-(1 / 2 : ℝ)))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpow_le hK.le)
        _ = Real.sqrt K * (H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) := by
            rw [Real.sqrt_mul hK.le, hsq_rt]
        _ ≤ B * (H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = _ := by ring
    · have hlt : H < (d : ℝ) := not_le.mp hdH
      have hvar := f04b_small_h_cont hX hH1 hHX hd hlt
      have hHd_le1 : H / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hlt.le
      have h2 : Real.sqrt (8 * (H / (d : ℝ))) = Real.sqrt 8 * (H / (d : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        congr 1
        exact Real.sqrt_eq_rpow _
      have h3 : (H / (d : ℝ)) ^ (1 / 2 : ℝ) ≤ (H / (d : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hHd_le1 (by norm_num)
      have h4 : (H / (d : ℝ)) ^ (1 / 4 : ℝ) ≤
          H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.div_rpow hH0.le hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      calc Real.sqrt _ ≤ Real.sqrt (8 * (H / (d : ℝ))) := Real.sqrt_le_sqrt hvar
        _ = Real.sqrt 8 * (H / (d : ℝ)) ^ (1 / 2 : ℝ) := h2
        _ ≤ B * (H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul (le_max_right _ _) (h3.trans h4) (by positivity) hB.le
        _ = _ := by ring
  let R_tail : ℕ → ℝ := fun N =>
    H * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0)
  have hR_tend : Tendsto (fun N : ℕ => |R_tail N|) atTop (𝓝 0) := by
    have hsum_c := svC_div_summable one_pos
    have htend_part : Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (N + 1), svC 1 d / (d : ℝ))
        atTop (𝓝 (∑' d : ℕ, svC 1 d / (d : ℝ))) :=
      (hsum_c.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have htail_eq : ∀ N : ℕ, (∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0) =
        (∑' d : ℕ, svC 1 d / (d : ℝ)) - ∑ d ∈ Finset.range (N + 1), svC 1 d / (d : ℝ) := by
      intro N
      have h1 := (hsum_c.sum_add_tsum_compl (s := Finset.range (N + 1))).symm
      have hcompl : (∑' d : ↥(Finset.range (N + 1) : Set ℕ)ᶜ, svC 1 (d : ℕ) / ((d : ℕ) : ℝ)) =
          ∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0 := by
        rw [tsum_subtype ((Finset.range (N + 1) : Set ℕ)ᶜ) (fun r : ℕ => svC 1 r / (r : ℝ))]
        refine tsum_congr fun r => ?_
        simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
        by_cases hlt : N < r
        · have hnr : ¬ r < N + 1 := by omega
          simp only [hnr, hlt, not_false_eq_true, ↓reduceIte]
        · have hnr : r < N + 1 := by omega
          simp only [hnr, hlt, not_true_eq_false, ↓reduceIte]
      linarith
    have htend0 : Tendsto (fun N : ℕ => ∑' d : ℕ, if N < d then svC 1 d / (d : ℝ) else 0) atTop (𝓝 0) := by
      simp_rw [htail_eq]
      have hsub0 : (∑' d : ℕ, svC 1 d / (d : ℝ)) - (∑' d : ℕ, svC 1 d / (d : ℝ)) = 0 := sub_self _
      rw [← hsub0]
      exact tendsto_const_nhds.sub htend_part
    have hR0 : Tendsto R_tail atTop (𝓝 0) := by
      dsimp only [R_tail]
      simpa using htend0.const_mul (H * (6 / Real.pi ^ 2))
    simpa using hR0.abs
  have hbound_N : ∀ N : ℕ, ⌊2 * X + H⌋₊ ≤ N →
      Real.sqrt ((∫ x in Set.Icc X (2 * X), err x ^ 2) / X) ≤
        B * C₄ * H ^ ((1 / 4 : ℝ) + δ / 2) + |R_tail N| := by
    intro N hN
    let F : ℕ → ℝ → ℝ := fun d x => svC 1 d * svDelta (x / (d : ℝ)) (H / (d : ℝ))
    let Sx : ℝ → ℝ := fun x => ∑ d ∈ Finset.Icc 1 N, F d x
    have hrew : (∫ x in Set.Icc X (2 * X), err x ^ 2) =
        ∫ x in Set.Icc X (2 * X), (Sx x + (-R_tail N)) ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hexp := f04b_err_expansion hX hH1 hHX hN hx
      dsimp only [err, Sx, F, R_tail]
      rw [hexp]; ring
    rw [hrew, Real.sqrt_div (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)]
    have hbm_F : ∀ d ∈ Finset.Icc 1 N, BoundedMeasOn (F d) (Set.Icc X (2 * X)) := fun d hd =>
      (svDelta_boundedMeasOn hX0 hH0 (Finset.mem_Icc.mp hd).1).const_mul (svC 1 d)
    have hbm_Sx : BoundedMeasOn Sx (Set.Icc X (2 * X)) :=
      BoundedMeasOn.finset_sum (Finset.Icc 1 N) F hbm_F
    have htri1 := l2_integral_triangle hbm_Sx (BoundedMeasOn.const (-R_tail N) (Set.Icc X (2 * X)))
    have htri2 := l2_integral_sum_le (Finset.Icc 1 N) F hbm_F
    have hconst_term : Real.sqrt (∫ _x in Set.Icc X (2 * X), (-R_tail N) ^ 2) / Real.sqrt X =
        |R_tail N| := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : X ≤ 2 * X),
        show 2 * X - X = X by ring, neg_sq,
        Real.sqrt_mul hX0.le, Real.sqrt_sq_eq_abs,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hX0).ne']
    have hsum_term : (∑ d ∈ Finset.Icc 1 N,
          Real.sqrt (∫ x in Set.Icc X (2 * X), F d x ^ 2)) / Real.sqrt X ≤
        B * C₄ * H ^ ((1 / 4 : ℝ) + δ / 2) := by
      rw [Finset.sum_div]
      have hstep : ∀ d ∈ Finset.Icc 1 N,
          Real.sqrt (∫ x in Set.Icc X (2 * X), F d x ^ 2) / Real.sqrt X ≤
          (B * H ^ ((1 / 4 : ℝ) + δ / 2)) * (|svC 1 d| * (d : ℝ) ^ (-(1 / 4 : ℝ))) := by
        intro d hd
        have hfact : (∫ x in Set.Icc X (2 * X), F d x ^ 2) =
            svC 1 d ^ 2 * ∫ x in Set.Icc X (2 * X), svDelta (x / (d : ℝ)) (H / (d : ℝ)) ^ 2 := by
          rw [← MeasureTheory.integral_const_mul]
          congr 1; funext x; dsimp only [F]; ring
        rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_div_assoc,
          ← Real.sqrt_div (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)]
        have hdb := hd_bd d (Finset.mem_Icc.mp hd).1
        calc |svC 1 d| * Real.sqrt _
            ≤ |svC 1 d| * (B * H ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hdb (abs_nonneg _)
          _ = _ := by ring
      calc (∑ d ∈ Finset.Icc 1 N, Real.sqrt (∫ x in Set.Icc X (2 * X), F d x ^ 2) / Real.sqrt X)
          ≤ ∑ d ∈ Finset.Icc 1 N,
              (B * H ^ ((1 / 4 : ℝ) + δ / 2)) * (|svC 1 d| * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
            Finset.sum_le_sum hstep
        _ = (B * H ^ ((1 / 4 : ℝ) + δ / 2)) *
              ∑ d ∈ Finset.Icc 1 N, |svC 1 d| * (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (B * H ^ ((1 / 4 : ℝ) + δ / 2)) * ∑' d : ℕ, |svC 1 d| * (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              ((HC₄ 1 one_pos).1.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
        _ ≤ (B * H ^ ((1 / 4 : ℝ) + δ / 2)) * (C₄ * svP (1 / 4) 1) :=
            mul_le_mul_of_nonneg_left (HC₄ 1 one_pos).2 (by positivity)
        _ = B * C₄ * H ^ ((1 / 4 : ℝ) + δ / 2) := by rw [hP1]; ring
    have h1 : Real.sqrt (∫ x in Set.Icc X (2 * X), (Sx x + (-R_tail N)) ^ 2) / Real.sqrt X ≤
        Real.sqrt (∫ x in Set.Icc X (2 * X), Sx x ^ 2) / Real.sqrt X + |R_tail N| := by
      calc _ ≤ (Real.sqrt (∫ x in Set.Icc X (2 * X), Sx x ^ 2) +
            Real.sqrt (∫ _x in Set.Icc X (2 * X), (-R_tail N) ^ 2)) / Real.sqrt X :=
          div_le_div_of_nonneg_right htri1 (Real.sqrt_nonneg _)
        _ = _ := by rw [add_div, hconst_term]
    have h2 : Real.sqrt (∫ x in Set.Icc X (2 * X), Sx x ^ 2) / Real.sqrt X ≤
        (∑ d ∈ Finset.Icc 1 N, Real.sqrt (∫ x in Set.Icc X (2 * X), F d x ^ 2)) / Real.sqrt X :=
      div_le_div_of_nonneg_right htri2 (Real.sqrt_nonneg _)
    linarith
  have hsqrt_le : Real.sqrt ((∫ x in Set.Icc X (2 * X), err x ^ 2) / X) ≤
      B * C₄ * H ^ ((1 / 4 : ℝ) + δ / 2) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hR_tend)
      (eventually_atTop.mpr ⟨⌊2 * X + H⌋₊, hbound_N⟩)
  have hvar_nn : 0 ≤ (∫ x in Set.Icc X (2 * X), err x ^ 2) / X :=
    div_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) hX0.le
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt hvar_nn] at hsq
  have hpow2 : (H ^ ((1 / 4 : ℝ) + δ / 2)) ^ (2 : ℕ) = H ^ ((1 / 2 : ℝ) + δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; congr 1; push_cast; ring
  calc (∫ x in Set.Icc X (2 * X), err x ^ 2) / X
      ≤ (B * C₄ * H ^ ((1 / 4 : ℝ) + δ / 2)) ^ 2 := hsq
    _ = (B * C₄) ^ 2 * (H ^ ((1 / 4 : ℝ) + δ / 2)) ^ 2 := by ring
    _ = (B * C₄) ^ 2 * H ^ ((1 / 2 : ℝ) + δ) := by rw [hpow2]

private lemma inv_sq_sum_le_three_quarters (M : ℕ) :
    (∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 3 / 4 := by
  by_cases hM2 : M < 2
  · have : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this]; norm_num
  · have hM_ge2 : 2 ≤ M := by omega
    have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : (∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / 2 := by
      have hterm : ∀ k ∈ Finset.Icc 3 M,
          (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          linarith
        have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hk_pos.ne', hkm_pos.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos hkm_pos hk_pos) (by nlinarith)
      have htel : (∑ k ∈ Finset.Icc 3 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) ≤ 1 / 2 := by
        by_cases hM3 : M < 3
        · have : Finset.Icc 3 M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this]; norm_num
        · have hre : (∑ k ∈ Finset.Icc 3 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
              ∑ j ∈ Finset.range (M - 2), (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ)) := by
            refine Finset.sum_nbij (fun k => k - 3) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ h
              simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
              dsimp only at h; omega
            · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
              exact ⟨j + 3, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
            · intro k hk; simp only [Finset.mem_Icc] at hk
              have h1 : ((k - 3 + 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                have hk_eq : k - 3 + 2 = k - 1 := by omega
                rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
              have h2 : ((k - 3 + 3 : ℕ) : ℝ) = (k : ℝ) := by
                have : k - 3 + 3 = k := by omega
                exact_mod_cast this
              rw [h1, h2]
          rw [hre]
          have hsub := Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) (M - 2)
          have hcast_eq : (∑ j ∈ Finset.range (M - 2),
              (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ))) =
              (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) - 1 / ((M - 2 + 2 : ℕ) : ℝ) := by
            simpa only [show ∀ j : ℕ, j + 1 + 2 = j + 3 from fun j => by omega] using hsub
          rw [hcast_eq]
          have hnn : (0 : ℝ) ≤ 1 / ((M - 2 + 2 : ℕ) : ℝ) := by positivity
          norm_num at hnn ⊢; linarith
      exact (Finset.sum_le_sum hterm).trans htel
    have h2sq : (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [h2sq]; linarith

private lemma f04b_c1_pos (hRH : RiemannHypothesisProp) : 0 < svM 1 := by
  by_contra hle
  push Not at hle
  obtain ⟨C, hC, Hvar⟩ := f04b_cont_variance hRH (δ := 1 / 4) (by norm_num)
  set X : ℝ := max 1000 (100 * C + 1)
  have hX1000 : 1000 ≤ X := le_max_left _ _
  have hXC : 100 * C + 1 ≤ X := le_max_right _ _
  have hX2 : 2 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hub := Hvar X X hX2 hX1 le_rfl
  set err : ℝ → ℝ := fun x => (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + X⌋₊, svV 1 q) - svM 1 * X
  have hpt_lb : ∀ x ∈ Set.Icc X (2 * X), X / 10 ≤ err x := by
    intro x hx
    have hIcc_eq : Finset.Icc (⌊x⌋₊ + 1) ⌊x + X⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x + X⌋₊ := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsum_ge : (∑ q ∈ Finset.Ioc ⌊x⌋₊ ⌊x + X⌋₊, svSq q) ≤
        ∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + X⌋₊, svV 1 q := by
      rw [hIcc_eq]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq0 : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
      unfold svSq svV
      by_cases hsf : Squarefree q
      · simp only [hsf, eq_true (Nat.coprime_one_right q), and_self, ↓reduceIte]
        have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hq0
        have htot_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
        have hge1 : 1 ≤ (q : ℝ) / (Nat.totient q : ℝ) := (one_le_div htot_pos).mpr htot_le
        nlinarith
      · simp only [hsf, false_and, ↓reduceIte, le_rfl]
    set a := ⌊x⌋₊
    set b := ⌊x + X⌋₊
    have hab : a ≤ b := Nat.floor_mono (by linarith)
    set M := ⌊Real.sqrt (3 * X)⌋₊
    have hnsq_sub : (Finset.Ioc a b).filter (fun q => ¬ Squarefree q) ⊆
        (Finset.Icc 2 M).biUnion (fun k => (Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc] at hq ⊢
      have hq0 : 0 < q := by omega
      have hnot : ¬ ∀ p : ℕ, p.Prime → ¬ p * p ∣ q := by
        intro hall; exact hq.2 (Nat.squarefree_iff_prime_squarefree.mpr hall)
      push Not at hnot
      obtain ⟨p, hp, hpp⟩ := hnot
      have hp2 : 2 ≤ p := hp.two_le
      have hpsq : p ^ 2 ∣ q := by simpa [sq] using hpp
      have hp_le_M : p ≤ M := by
        rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
        have hq_le : (q : ℝ) ≤ 3 * X := by
          have h1 : (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast hq.1.2
          have h2 : (b : ℝ) ≤ x + X := Nat.floor_le (by linarith [hx.1])
          linarith [hx.2]
        have hp2_le : (p : ℝ) ^ 2 ≤ 3 * X := by
          have : (p ^ 2 : ℕ) ≤ q := Nat.le_of_dvd hq0 hpsq
          have hcast : ((p ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        exact Real.le_sqrt_of_sq_le hp2_le
      exact ⟨p, ⟨hp2, hp_le_M⟩, hq.1, hpsq⟩
    have hcard_mul : ∀ k ∈ Finset.Icc 2 M,
        (((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card : ℝ) ≤ (X + 1) / (k : ℝ) ^ 2 + 1 := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2_pos : 0 < k ^ 2 := by positivity
      have hk2_rpos : (0 : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hk2_pos
      have hcard_le : ((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card ≤
          (Finset.Ioc (a / k ^ 2) (b / k ^ 2)).card := by
        refine Finset.card_le_card_of_injOn (fun q => q / k ^ 2) ?_ ?_
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
          rcases hq with ⟨⟨hqa, hqb⟩, ⟨m, rfl⟩⟩
          rw [Nat.mul_div_cancel_left m hk2_pos]
          refine ⟨?_, ?_⟩
          · by_contra hle_m
            push Not at hle_m
            have : k ^ 2 * m ≤ k ^ 2 * (a / k ^ 2) := Nat.mul_le_mul_left _ hle_m
            have h2 := Nat.mul_div_le a (k ^ 2)
            omega
          · exact Nat.le_div_iff_mul_le hk2_pos |>.mpr (by rw [mul_comm]; exact hqb)
        · intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
          calc q₁ = k ^ 2 * (q₁ / k ^ 2) := (Nat.mul_div_cancel' h1).symm
            _ = k ^ 2 * (q₂ / k ^ 2) := by rw [heq]
            _ = q₂ := Nat.mul_div_cancel' h2
      have hcard_nat : ((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card ≤ b / k ^ 2 - a / k ^ 2 := by
        simpa [Nat.card_Ioc] using hcard_le
      have hdiv_le : a / k ^ 2 ≤ b / k ^ 2 := Nat.div_le_div_right hab
      have hreal1 : (((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card : ℝ) ≤
          (b / k ^ 2 : ℕ) - (a / k ^ 2 : ℕ) := by
        have hcast : (((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card : ℝ) ≤
            ((b / k ^ 2 - a / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        rwa [Nat.cast_sub hdiv_le] at hcast
      have hb_div : ((b / k ^ 2 : ℕ) : ℝ) ≤ (b : ℝ) / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ hk2_rpos]
        exact_mod_cast (show (b / k ^ 2) * k ^ 2 ≤ b from by rw [mul_comm]; exact Nat.mul_div_le b (k ^ 2))
      have ha_div : (a : ℝ) / (k : ℝ) ^ 2 - 1 ≤ ((a / k ^ 2 : ℕ) : ℝ) := by
        have hlt : a < (a / k ^ 2 + 1) * k ^ 2 := by
          have := Nat.lt_div_mul_add hk2_pos (a := a)
          linarith
        have hcast : (a : ℝ) < (((a / k ^ 2 : ℕ) : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast hlt
        have := (div_lt_iff₀ hk2_rpos).mpr hcast
        linarith
      have hba : (b : ℝ) - (a : ℝ) ≤ X + 1 := by
        linarith [Nat.floor_le (by linarith [hx.1] : 0 ≤ x + X), Nat.lt_floor_add_one x]
      calc (((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card : ℝ)
          ≤ (b / k ^ 2 : ℕ) - (a / k ^ 2 : ℕ) := hreal1
        _ ≤ (b : ℝ) / (k : ℝ) ^ 2 - ((a : ℝ) / (k : ℝ) ^ 2 - 1) := by linarith
        _ = ((b : ℝ) - (a : ℝ)) / (k : ℝ) ^ 2 + 1 := by ring
        _ ≤ (X + 1) / (k : ℝ) ^ 2 + 1 := by
            linarith [div_le_div_of_nonneg_right hba hk2_rpos.le]
    have hnsq_card : (((Finset.Ioc a b).filter (fun q => ¬ Squarefree q)).card : ℝ) ≤
        (X + 1) * (3 / 4) + (M : ℝ) := by
      have h1 := (Finset.card_le_card hnsq_sub).trans Finset.card_biUnion_le
      have h2 : (((Finset.Ioc a b).filter (fun q => ¬ Squarefree q)).card : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 M, (((Finset.Ioc a b).filter (fun q => k ^ 2 ∣ q)).card : ℝ) := by
        exact_mod_cast h1
      calc _ ≤ ∑ k ∈ Finset.Icc 2 M, ((X + 1) / (k : ℝ) ^ 2 + 1) :=
            h2.trans (Finset.sum_le_sum hcard_mul)
        _ = (X + 1) * (∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ^ 2) +
              ((Finset.Icc 2 M).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (X + 1) * (3 / 4) + (M : ℝ) := by
            have hinv := inv_sq_sum_le_three_quarters M
            have hcardM : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
              have : (Finset.Icc 2 M).card ≤ M := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            nlinarith
    have hsq_eq : (∑ q ∈ Finset.Ioc a b, svSq q) =
        (((Finset.Ioc a b).filter (fun q => Squarefree q)).card : ℝ) := by
      unfold svSq
      rw [Finset.sum_boole]
    have hpart : ((Finset.Ioc a b).filter (fun q => Squarefree q)).card +
        ((Finset.Ioc a b).filter (fun q => ¬ Squarefree q)).card = (Finset.Ioc a b).card :=
      Finset.card_filter_add_card_filter_not _
    have htot_ge : X - 1 ≤ ((Finset.Ioc a b).card : ℝ) := by
      rw [Nat.card_Ioc, Nat.cast_sub hab]
      linarith [Nat.lt_floor_add_one (x + X), Nat.floor_le (by linarith [hx.1] : 0 ≤ x)]
    have hM_le : (M : ℝ) ≤ X / 10 := by
      calc (M : ℝ) ≤ Real.sqrt (3 * X) := Nat.floor_le (Real.sqrt_nonneg _)
        _ ≤ X / 10 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hpart_r : (((Finset.Ioc a b).filter (fun q => Squarefree q)).card : ℝ) +
        (((Finset.Ioc a b).filter (fun q => ¬ Squarefree q)).card : ℝ) =
        ((Finset.Ioc a b).card : ℝ) := by exact_mod_cast hpart
    have hsq_ge : X / 10 ≤ ∑ q ∈ Finset.Ioc a b, svSq q := by
      rw [hsq_eq]; linarith
    have hneg_m : 0 ≤ -svM 1 * X := by nlinarith
    dsimp only [err]
    linarith
  have hbm_err : BoundedMeasOn err (Set.Icc X (2 * X)) := by
    have hsum_v_eq : ∀ x ∈ Set.Icc X (2 * X),
        err x = (∑ d ∈ Finset.Icc 1 ⌊2 * X + X⌋₊, svC 1 d * svDelta (x / (d : ℝ)) (X / (d : ℝ))) -
          X * (6 / Real.pi ^ 2) * (∑' d : ℕ, if ⌊2 * X + X⌋₊ < d then svC 1 d / (d : ℝ) else 0) :=
      fun x hx => f04b_err_expansion hX2 hX1 le_rfl le_rfl hx
    have hV_mono : Monotone (fun u : ℝ => ∑ q ∈ Finset.Icc 1 ⌊u⌋₊, svV 1 q) := fun u₁ u₂ hu =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hu))
        fun _ _ _ => by unfold svV; split_ifs <;> positivity
    have herr_eq : err = fun x =>
        (∑ q ∈ Finset.Icc 1 ⌊x + X⌋₊, svV 1 q) - (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, svV 1 q) - svM 1 * X := by
      funext x
      have hfl : ⌊x⌋₊ ≤ ⌊x + X⌋₊ := Nat.floor_mono (by linarith)
      have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + X⌋₊ := Finset.Icc_subset_Icc_right hfl
      have hsd : Finset.Icc 1 ⌊x + X⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Icc (⌊x⌋₊ + 1) ⌊x + X⌋₊ := by
        ext q; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      dsimp only [err]; rw [← Finset.sum_sdiff_eq_sub hsub, hsd]
    have hm_err : Measurable err := by
      rw [herr_eq]
      exact ((hV_mono.measurable.comp (measurable_id.add_const X)).sub hV_mono.measurable).sub_const _
    have hbm_rhs := (BoundedMeasOn.finset_sum (Finset.Icc 1 ⌊2 * X + X⌋₊)
      (fun d x => svC 1 d * svDelta (x / (d : ℝ)) (X / (d : ℝ)))
      fun d hd => (svDelta_boundedMeasOn hX0 hX0 (Finset.mem_Icc.mp hd).1).const_mul (svC 1 d)).add
      (BoundedMeasOn.const (-(X * (6 / Real.pi ^ 2) *
        (∑' d : ℕ, if ⌊2 * X + X⌋₊ < d then svC 1 d / (d : ℝ) else 0))) (Set.Icc X (2 * X)))
    rcases hbm_rhs with ⟨_, M_bd, hM_nn, hM_le⟩
    refine ⟨hm_err, M_bd, hM_nn, fun x hx => ?_⟩
    have := hM_le x hx
    rw [hsum_v_eq x hx]; simpa only [sub_eq_add_neg] using this
  have hlb_int : X ^ 2 / 100 ≤ (1 / X) * (∫ x in X..(2 * X), err x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, one_div, inv_mul_eq_div]
    have hconst_le : (∫ _x in Set.Icc X (2 * X), (X / 10) ^ 2) ≤
        ∫ x in Set.Icc X (2 * X), err x ^ 2 :=
      MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hbm_err.sq.integrableOn_Icc measurableSet_Icc fun x hx =>
        pow_le_pow_left₀ (by positivity) (hpt_lb x hx) 2
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith : X ≤ 2 * X),
      show 2 * X - X = X by ring] at hconst_le
    calc X ^ 2 / 100 = (X * (X / 10) ^ 2) / X := by field_simp [hX0.ne']; ring
      _ ≤ (∫ x in Set.Icc X (2 * X), err x ^ 2) / X := div_le_div_of_nonneg_right hconst_le hX0.le
  have hrpow_le : Real.rpow X (1 / 2 + 1 / 4) ≤ X := by
    calc Real.rpow X (1 / 2 + 1 / 4) ≤ Real.rpow X 1 :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hcontr : X ^ 2 / 100 ≤ C * X :=
    hlb_int.trans (hub.trans (mul_le_mul_of_nonneg_left hrpow_le hC.le))
  nlinarith

end

end Conjectures.TriangleLogSaving.F04bAux

open Conjectures.TriangleLogSaving.SV3Aux
open Conjectures.TriangleLogSaving.F04bAux

theorem Conjectures.TriangleLogSaving.F04b : (RiemannHypothesis →
  ∀ (δ : ℝ), 0 < δ →
  ∃ (C : ℝ) (c1 : ℝ), 0 < C ∧ 0 < c1 ∧
    ∀ (X H : ℝ), 2 ≤ X → 1 ≤ H → H ≤ X →
      let v1 : ℕ → ℝ := fun q =>
        if q = 0 then 0
        else (if Squarefree q then 1 else 0) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2
      let err : ℝ → ℝ := fun x =>
        (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, v1 q) - c1 * H
      (1 / X) * (∫ x in X..(2 * X), (err x) ^ 2) ≤ C * Real.rpow H (1 / 2 + δ)) := by
  intro hRH_m δ hδ
  have hRH : RiemannHypothesisProp := riemannHypothesisProp_iff_mathlib.mpr hRH_m
  obtain ⟨C, hC, Hvar⟩ := f04b_cont_variance hRH hδ
  refine ⟨C, svM 1, hC, f04b_c1_pos hRH, ?_⟩
  intro X H hX hH1 hHX v1 err
  have hv1 : v1 = svV 1 := by
    funext q
    dsimp only [v1]
    unfold svV
    by_cases hq : q = 0
    · subst hq; simp [not_squarefree_zero]
    · by_cases hsf : Squarefree q
      · simp only [hq, hsf, eq_true (Nat.coprime_one_right q), and_self, ↓reduceIte]; ring
      · simp only [hq, hsf, false_and, ↓reduceIte]; ring
  have herr : err = fun x => (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, svV 1 q) - svM 1 * H := by
    funext x; dsimp only [err]; rw [hv1]
  rw [herr]
  exact Hvar X H hX hH1 hHX
