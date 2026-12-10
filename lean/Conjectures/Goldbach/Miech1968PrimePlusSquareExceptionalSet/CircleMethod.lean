import Conjectures.Goldbach.Miech1968PrimePlusSquareExceptionalSet.SingularSeries
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Mathlib

namespace Conjectures.Goldbach.Miech1968

open scoped BigOperators Classical
open Complex MeasureTheory Finset Filter Topology ArithmeticFunction
open Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux hiding
  e e_zero e_add norm_e e_int integral_e_int

noncomputable section

/-! ### Shifted orthogonality and Bessel's inequality on `Ioc Δ (Δ + 1)` -/

private lemma integrableOn_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    IntegrableOn (fun α => ∑ i ∈ s, f i α) t volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : E)) t volume)
  | insert a s ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      funext α; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {t : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t volume) :
    (∫ α in t, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in t, f i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun α => ∑ i ∈ insert a s, f i α) = fun α => f a α + ∑ i ∈ s, f i α := by
      funext α; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma integral_e_int_shift (Δ : ℝ) (k : ℤ) :
    ∫ α in Set.Ioc Δ (Δ + 1), e ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith : Δ ≤ Δ + 1)]
  have hper : Function.Periodic (fun α : ℝ => e ((k : ℝ) * α)) 1 := by
    intro α
    dsimp only
    have : (k : ℝ) * (α + 1) = (k : ℝ) * α + (k : ℝ) := by ring
    rw [this, e_add_int]
  have heq := hper.intervalIntegral_add_eq Δ 0
  rw [zero_add] at heq
  rw [heq, integral_e_int]

lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * starRingEnd ℂ w).re + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma parseval_Ioc_shift (Δ : ℝ) (N : ℕ) (c : ℕ → ℂ) :
    (∫ α in Set.Ioc Δ (Δ + 1), ‖∑ n ∈ Finset.Icc 1 N, c n * e ((n : ℝ) * α)‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  let H : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, c n * e ((n : ℝ) * α)
  have hre_eq : ∀ α : ℝ, ‖H α‖ ^ 2 =
      (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        c n * starRingEnd ℂ (c m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re := by
    intro α
    have hmul : ((‖H α‖ ^ 2 : ℝ) : ℂ) = H α * starRingEnd ℂ (H α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : ‖H α‖ ^ 2 = (H α * starRingEnd ℂ (H α)).re := by
      rw [← hmul, Complex.ofReal_re]
    rw [hre]
    congr 1
    dsimp only [H]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, conj_e]
    have he : e ((n : ℝ) * α) * e (-((m : ℝ) * α)) = e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc c n * e ((n : ℝ) * α) * (starRingEnd ℂ (c m) * e (-((m : ℝ) * α)))
        = c n * starRingEnd ℂ (c m) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by ring
      _ = c n * starRingEnd ℂ (c m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by rw [he]
  have hint_term : ∀ n m : ℕ,
      IntegrableOn (fun α : ℝ => c n * starRingEnd ℂ (c m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))
        (Set.Ioc Δ (Δ + 1)) volume := fun n m =>
    (continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_sum : IntegrableOn (fun α : ℝ => ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
      c n * starRingEnd ℂ (c m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) (Set.Ioc Δ (Δ + 1)) volume :=
    integrableOn_finset_sum' _ fun n _ => integrableOn_finset_sum' _ fun m _ => hint_term n m
  calc ∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2
      = ∫ α in Set.Ioc Δ (Δ + 1), (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          c n * starRingEnd ℂ (c m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re :=
        setIntegral_congr_fun measurableSet_Ioc fun α _ => hre_eq α
    _ = (∫ α in Set.Ioc Δ (Δ + 1), ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          c n * starRingEnd ℂ (c m) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re :=
        integral_re hint_sum
    _ = (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          c n * starRingEnd ℂ (c m) * ∫ α in Set.Ioc Δ (Δ + 1), e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re := by
        congr 1
        rw [integral_finset_sum' _ fun n _ => integrableOn_finset_sum' _ fun m _ => hint_term n m]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_finset_sum' _ fun m _ => hint_term n m]
        refine Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    _ = (∑ n ∈ Finset.Icc 1 N, ((‖c n‖ ^ 2 : ℝ) : ℂ)).re := by
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_eq_single n]
        · rw [sub_self, integral_e_int_shift, if_pos rfl, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro m _ hne
          have hsub : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
          rw [integral_e_int_shift, if_neg hsub, mul_zero]
        · intro h; exact absurd hn h
    _ = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by rw [← Complex.ofReal_sum, Complex.ofReal_re]

lemma bessel_Ioc_shift (Δ : ℝ) (N : ℕ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ioc Δ (Δ + 1)) volume)
    (hg2 : IntegrableOn (fun α => ‖g α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume) :
    ∑ n ∈ Finset.Icc 1 N, ‖∫ α in Set.Ioc Δ (Δ + 1), g α * e (-(n : ℝ) * α)‖ ^ 2 ≤
      ∫ α in Set.Ioc Δ (Δ + 1), ‖g α‖ ^ 2 := by
  let c : ℕ → ℂ := fun n => ∫ α in Set.Ioc Δ (Δ + 1), g α * e (-(n : ℝ) * α)
  let H : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, c n * e ((n : ℝ) * α)
  have hH_cont : Continuous H :=
    cont_finset_sum _ fun n _ => continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))
  have hH2_int : IntegrableOn (fun α => ‖H α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume :=
    ((hH_cont.norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcross_int_c : IntegrableOn (fun α => g α * starRingEnd ℂ (H α)) (Set.Ioc Δ (Δ + 1)) volume := by
    have hbdd : ∃ K : ℝ, ∀ α ∈ Set.Icc Δ (Δ + 1), ‖starRingEnd ℂ (H α)‖ ≤ K := by
      have hc : Continuous (fun α => ‖starRingEnd ℂ (H α)‖) := (continuous_conj.comp hH_cont).norm
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨K, fun α hα => by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hK α hα⟩
    obtain ⟨K, hK⟩ := hbdd
    refine Integrable.mono' (hg.norm.const_mul (max K 0)) ?_ ?_
    · exact hg.aestronglyMeasurable.mul (continuous_conj.comp hH_cont).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hK α (Set.Ioc_subset_Icc_self hα)).trans (le_max_left _ _)) (norm_nonneg _)
  have hcross_int : IntegrableOn (fun α => 2 * (g α * starRingEnd ℂ (H α)).re) (Set.Ioc Δ (Δ + 1)) volume :=
    hcross_int_c.re.const_mul 2
  have hdiff_nonneg : 0 ≤ ∫ α in Set.Ioc Δ (Δ + 1), ‖g α - H α‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun α _ => sq_nonneg _
  have hexp : ∫ α in Set.Ioc Δ (Δ + 1), ‖g α - H α‖ ^ 2 =
      (∫ α in Set.Ioc Δ (Δ + 1), ‖g α‖ ^ 2) -
      (∫ α in Set.Ioc Δ (Δ + 1), 2 * (g α * starRingEnd ℂ (H α)).re) +
      (∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2) := by
    have hpt : ∀ α : ℝ, ‖g α - H α‖ ^ 2 = ‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (H α)).re + ‖H α‖ ^ 2 :=
      fun α => complex_norm_sub_sq (g α) (H α)
    have hsub_int : IntegrableOn (fun α => ‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (H α)).re)
        (Set.Ioc Δ (Δ + 1)) volume := hg2.sub hcross_int
    simp_rw [hpt]
    rw [integral_add hsub_int hH2_int, integral_sub hg2 hcross_int]
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun α => starRingEnd ℂ (c n) * (g α * e (-(n : ℝ) * α)))
      (Set.Ioc Δ (Δ + 1)) volume := by
    intro n
    have hge : IntegrableOn (fun α => g α * e (-(n : ℝ) * α)) (Set.Ioc Δ (Δ + 1)) volume := by
      refine hg.norm.mono' ?_ ?_
      · exact hg.aestronglyMeasurable.mul
          (e_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · filter_upwards with α
        rw [norm_mul, norm_e, mul_one]
    exact hge.const_mul _
  have hcross_val : ∫ α in Set.Ioc Δ (Δ + 1), 2 * (g α * starRingEnd ℂ (H α)).re =
      2 * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    rw [integral_const_mul]
    congr 1
    rw [show (∫ α in Set.Ioc Δ (Δ + 1), (g α * starRingEnd ℂ (H α)).re) =
        (∫ α in Set.Ioc Δ (Δ + 1), g α * starRingEnd ℂ (H α)).re from integral_re hcross_int_c]
    have hfun : ∀ α : ℝ, g α * starRingEnd ℂ (H α) =
        ∑ n ∈ Finset.Icc 1 N, starRingEnd ℂ (c n) * (g α * e (-(n : ℝ) * α)) := by
      intro α
      dsimp only [H]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, conj_e]
      have : -((n : ℝ) * α) = -(n : ℝ) * α := by ring
      rw [this]; ring
    simp_rw [hfun]
    rw [integral_finset_sum' _ fun n _ => hterm_int n]
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N, ∫ α in Set.Ioc Δ (Δ + 1),
        starRingEnd ℂ (c n) * (g α * e (-(n : ℝ) * α))) =
        ∑ n ∈ Finset.Icc 1 N, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum_eq, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hexp, hcross_val, parseval_Ioc_shift] at hdiff_nonneg
  linarith

/-! ### Major arc geometry on `Ioc Δ (Δ + 1)` -/

def majIdx (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q).biUnion fun q =>
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).image fun a => (q, a)

lemma mem_majIdx {Q : ℕ} {x : ℕ × ℕ} :
    x ∈ majIdx Q ↔ 1 ≤ x.1 ∧ x.1 ≤ Q ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp only [majIdx, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨⟨ha1, haq⟩, hcop⟩, rfl⟩
    exact ⟨hq1, hqQ, ha1, haq, hcop⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨x.1, ⟨h1, h2⟩, x.2, ⟨⟨h3, h4⟩, h5⟩, rfl⟩

lemma sum_majIdx {α : Type*} [AddCommMonoid α] (Q : ℕ) (f : ℕ × ℕ → α) :
    ∑ x ∈ majIdx Q, f x =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), f (q, a) := by
  unfold majIdx
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image]
    intro a₁ _ a₂ _ h
    exact (Prod.mk.inj h).2
  · intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨a₂, _, h⟩ := Finset.mem_image.mp hx2
    exact hne (Prod.mk.inj h).1.symm

def arcIoc (Δ : ℝ) (x : ℕ × ℕ) : Set ℝ :=
  Set.Ioc ((x.2 : ℝ) / (x.1 : ℝ) - Δ) ((x.2 : ℝ) / (x.1 : ℝ) + Δ)

lemma arcIoc_subset {Q : ℕ} {Δ : ℝ} (hΔ_pos : 0 < Δ) (h2Δ : 2 * Δ < 1 / (Q : ℝ))
    {x : ℕ × ℕ} (hx : x ∈ majIdx Q) :
    arcIoc Δ x ⊆ Set.Ioc Δ (Δ + 1) := by
  obtain ⟨hq1, hqQ, ha1, haq, _⟩ := mem_majIdx.mp hx
  have hqpos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (show 0 < x.1 by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hlo : 1 / (Q : ℝ) ≤ (x.2 : ℝ) / (x.1 : ℝ) := by
    calc 1 / (Q : ℝ) ≤ 1 / (x.1 : ℝ) := one_div_le_one_div_of_le hqpos (by exact_mod_cast hqQ)
      _ ≤ (x.2 : ℝ) / (x.1 : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast ha1) hqpos.le
  have hhi : (x.2 : ℝ) / (x.1 : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast haq)
  intro α hα
  exact ⟨by linarith [hα.1], by linarith [hα.2]⟩

lemma arcIoc_disjoint {Q : ℕ} {Δ : ℝ} (h2Δ : 2 * Δ < 1 / ((Q : ℝ) ^ 2))
    {x y : ℕ × ℕ} (hx : x ∈ majIdx Q) (hy : y ∈ majIdx Q) (hne : x ≠ y) :
    Disjoint (arcIoc Δ x) (arcIoc Δ y) := by
  obtain ⟨hx1, hxQ, _, _, hxcop⟩ := mem_majIdx.mp hx
  obtain ⟨hy1, hyQ, _, _, hycop⟩ := mem_majIdx.mp hy
  have hxpos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (show 0 < x.1 by omega)
  have hypos : (0 : ℝ) < (y.1 : ℝ) := by exact_mod_cast (show 0 < y.1 by omega)
  have hdiff_ne : (x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ) ≠ 0 := by
    intro h0
    have heq : x.2 * y.1 = y.2 * x.1 := by exact_mod_cast sub_eq_zero.mp h0
    have hd1 : x.1 ∣ y.1 := by
      have : x.1 ∣ x.2 * y.1 := ⟨y.2, by linarith⟩
      exact hxcop.symm.dvd_of_dvd_mul_left this
    have hd2 : y.1 ∣ x.1 := by
      have : y.1 ∣ y.2 * x.1 := ⟨x.2, by linarith⟩
      exact hycop.symm.dvd_of_dvd_mul_left this
    have hqeq : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    have haeq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y.1) (by rw [heq, hqeq])
    exact hne (Prod.ext hqeq haeq)
  have habs_ge1 : (1 : ℝ) ≤ |(x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| :=
      Int.one_le_abs hdiff_ne
    exact_mod_cast h1
  have hsep : 1 / ((Q : ℝ) ^ 2) ≤ |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have heq : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        ((x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)) / ((x.1 : ℝ) * (y.1 : ℝ)) := by
      field_simp [hxpos.ne', hypos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hxpos hypos)]
    have hden_le : (x.1 : ℝ) * (y.1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by exact_mod_cast hxQ) (by exact_mod_cast hyQ) hypos.le (Nat.cast_nonneg Q)
    calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((x.1 : ℝ) * (y.1 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hxpos hypos) hden_le
      _ ≤ |(x.2 : ℝ) * (y.1 : ℝ) - (y.2 : ℝ) * (x.1 : ℝ)| / ((x.1 : ℝ) * (y.1 : ℝ)) :=
          div_le_div_of_nonneg_right habs_ge1 (mul_pos hxpos hypos).le
  rw [Set.disjoint_left]
  intro α hαx hαy
  have hx_abs : |α - (x.2 : ℝ) / (x.1 : ℝ)| ≤ Δ := abs_le.mpr ⟨by linarith [hαx.1], by linarith [hαx.2]⟩
  have hy_abs : |α - (y.2 : ℝ) / (y.1 : ℝ)| ≤ Δ := abs_le.mpr ⟨by linarith [hαy.1], by linarith [hαy.2]⟩
  have htri : |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| ≤ 2 * Δ := by
    have : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        (α - (y.2 : ℝ) / (y.1 : ℝ)) - (α - (x.2 : ℝ) / (x.1 : ℝ)) := by ring
    rw [this]
    linarith [abs_sub (α - (y.2 : ℝ) / (y.1 : ℝ)) (α - (x.2 : ℝ) / (x.1 : ℝ))]
  linarith

/-! ### Circle representation and major-arc main/tail evaluation -/

noncomputable def repCount (N M n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M,
    if m ^ 2 < n ∧ n - m ^ 2 ≤ N then
      W_fn (((n - m ^ 2 : ℕ) : ℝ) / (N : ℝ)) * θw (n - m ^ 2) * phi_fn ((m : ℝ) / (M : ℝ))
    else 0

lemma exists_prime_plus_square_of_repCount_pos {N M n : ℕ} (hpos : 0 < repCount N M n) :
    ∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n := by
  by_contra hnone
  push Not at hnone
  have hzero : repCount N M n = 0 := by
    unfold repCount
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hcond
    · have hnp : ¬ Nat.Prime (n - m ^ 2) := fun hp => hnone (n - m ^ 2) m hp (by omega)
      simp [θw, hnp]
    · rfl
  linarith

lemma repCount_eq_circle_integral (N M n : ℕ) (Δ : ℝ) :
    (repCount N M n : ℂ) =
      ∫ α in Set.Ioc Δ (Δ + 1), P_sum W_fn N α * S_phi_fn phi_fn M α * e (-(n : ℝ) * α) := by
  have hexp : ∀ α : ℝ, P_sum W_fn N α * S_phi_fn phi_fn M α * e (-(n : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 N,
        ((W_fn ((k : ℝ) / (N : ℝ)) * θw k * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold P_sum S_phi_fn
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : e ((k : ℝ) * α) * e ((m : ℝ) ^ 2 * α) * e (-(n : ℝ) * α) =
        e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add, ← e_add]; congr 1; push_cast; ring
    calc ((W_fn ((k : ℝ) / (N : ℝ)) * θw k : ℝ) : ℂ) * e ((k : ℝ) * α) *
          ((phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * α)) * e (-(n : ℝ) * α)
        = ((W_fn ((k : ℝ) / (N : ℝ)) * θw k * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
            (e ((k : ℝ) * α) * e ((m : ℝ) ^ 2 * α) * e (-(n : ℝ) * α)) := by push_cast; ring
      _ = _ := by rw [he]
  have hint_t : ∀ m k : ℕ, IntegrableOn (fun α : ℝ =>
      ((W_fn ((k : ℝ) / (N : ℝ)) * θw k * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
        e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * α)) (Set.Ioc Δ (Δ + 1)) volume := fun m k =>
    (continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioc fun α _ => hexp α]
  rw [integral_finset_sum' _ fun m _ => integrableOn_finset_sum' _ fun k _ => hint_t m k]
  unfold repCount
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum' _ fun k _ => hint_t m k]
  have hinner : ∀ k ∈ Finset.Icc 1 N,
      (∫ α in Set.Ioc Δ (Δ + 1),
        ((W_fn ((k : ℝ) / (N : ℝ)) * θw k * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * α)) =
      if (k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) = 0 then
        ((W_fn ((k : ℝ) / (N : ℝ)) * θw k * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ)
      else 0 := by
    intro k _
    rw [integral_const_mul, integral_e_int_shift]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner]
  by_cases hcond : m ^ 2 < n ∧ n - m ^ 2 ≤ N
  · rw [if_pos hcond, Finset.sum_eq_single (n - m ^ 2)]
    · have h0 : ((n - m ^ 2 : ℕ) : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) = 0 := by
        have hm2 : (m ^ 2 : ℕ) ≤ n := hcond.1.le
        have hcast : ((n - m ^ 2 : ℕ) : ℤ) = (n : ℤ) - ((m ^ 2 : ℕ) : ℤ) := Int.ofNat_sub hm2
        rw [hcast]; push_cast; ring
      rw [if_pos h0]
    · intro k _ hne
      have hne0 : (k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) ≠ 0 := by
        intro h0
        apply hne
        have : (k : ℤ) + ((m ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; linarith
        have : k + m ^ 2 = n := by exact_mod_cast this
        omega
      rw [if_neg hne0]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, hcond.2⟩) hnot
  · rw [if_neg hcond, Complex.ofReal_zero]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hne0 : (k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) ≠ 0 := by
      intro h0
      have : (k : ℤ) + ((m ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; linarith
      have : k + m ^ 2 = n := by exact_mod_cast this
      exact hcond ⟨by omega, by omega⟩
    rw [if_neg hne0]

lemma W_fn_eq_one_of_Icc {x : ℝ} (hlo : 2 / 5 ≤ x) (hhi : x ≤ 3 / 5) : W_fn x = 1 := by
  apply W_bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp only [W_bump]
  constructor <;> linarith

lemma phi_sum_ge_tenth {M : ℕ} (hM : 40 ≤ M) :
    (M : ℝ) / 10 ≤ ∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ)) := by
  let lo : ℕ := Nat.ceil ((11 : ℝ) / 16 * (M : ℝ))
  let hi : ℕ := Nat.floor ((13 : ℝ) / 16 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 M := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    have h1 : 1 ≤ lo := by
      have : (0 : ℝ) < 11 / 16 * (M : ℝ) := by positivity
      exact Nat.ceil_pos.mpr this
    have h2 : hi ≤ M := Nat.floor_le_of_le (by linarith)
    omega
  have hone : ∀ m ∈ Finset.Icc lo hi, phi_fn ((m : ℝ) / (M : ℝ)) = 1 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    apply phi_bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [phi_bump]
    have hm_lo : 11 / 16 * (M : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm.1)
    have hm_hi : (m : ℝ) ≤ 13 / 16 * (M : ℝ) :=
      (show (m : ℝ) ≤ (hi : ℝ) by exact_mod_cast hm.2).trans (Nat.floor_le (by positivity))
    have hd1 : 11 / 16 ≤ (m : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr hm_lo
    have hd2 : (m : ℝ) / (M : ℝ) ≤ 13 / 16 := (div_le_iff₀ hMpos).mpr hm_hi
    constructor <;> linarith
  have hcard : (M : ℝ) / 10 ≤ ((Finset.Icc lo hi).card : ℝ) := by
    have hlo_le : (lo : ℝ) ≤ 11 / 16 * (M : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hhi_ge : 13 / 16 * (M : ℝ) - 1 ≤ (hi : ℝ) := by
      linarith [Nat.lt_floor_add_one (13 / 16 * (M : ℝ))]
    have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hle : lo ≤ hi := by
      have : (lo : ℝ) ≤ (hi : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  calc (M : ℝ) / 10 ≤ ((Finset.Icc lo hi).card : ℝ) := hcard
    _ = ∑ _m ∈ Finset.Icc lo hi, (1 : ℝ) := by simp
    _ = ∑ m ∈ Finset.Icc lo hi, phi_fn ((m : ℝ) / (M : ℝ)) :=
        Finset.sum_congr rfl fun m hm => (hone m hm).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => phi_fn_nonneg _

lemma major_full_eval {N M Q n : ℕ} (hN : 20 ≤ N) (hM2 : M ^ 2 ≤ N / 10)
    (hn_lo : N / 2 + 1 ≤ n) (hn_hi : n ≤ 11 * N / 20) :
    (∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
            e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) =
      ∑ q ∈ Finset.Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M,
            (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ)) := by
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      (∫ β in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
        M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
          e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) =
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) *
          e ((((a : ℤ) * ((m : ℤ) ^ 2 - (n : ℤ)) : ℤ) : ℝ) / (q : ℝ)) := by
    intro a _
    have hexp : ∀ β : ℝ,
        M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
          e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 N,
            ((W_fn ((k : ℝ) / (N : ℝ)) * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
              e ((((a : ℤ) * ((m : ℤ) ^ 2 - (n : ℤ)) : ℤ) : ℝ) / (q : ℝ)) *
              e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * β) := by
      intro β
      unfold M_arc_fn S_phi_fn
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : e ((k : ℝ) * β) * e ((m : ℝ) ^ 2 * ((a : ℝ) / (q : ℝ) + β)) *
            e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
          e ((((a : ℤ) * ((m : ℤ) ^ 2 - (n : ℤ)) : ℤ) : ℝ) / (q : ℝ)) *
            e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * β) := by
        rw [← e_add, ← e_add, ← e_add]
        congr 1
        push_cast; ring
      calc (W_fn ((k : ℝ) / (N : ℝ)) : ℂ) * e ((k : ℝ) * β) *
            ((phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * ((a : ℝ) / (q : ℝ) + β))) *
            e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
          = ((W_fn ((k : ℝ) / (N : ℝ)) * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
              (e ((k : ℝ) * β) * e ((m : ℝ) ^ 2 * ((a : ℝ) / (q : ℝ) + β)) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by push_cast; ring
        _ = _ := by rw [he]; ring
    have hint_mk : ∀ m k : ℕ, IntegrableOn (fun β : ℝ =>
        ((W_fn ((k : ℝ) / (N : ℝ)) * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          e ((((a : ℤ) * ((m : ℤ) ^ 2 - (n : ℤ)) : ℤ) : ℝ) / (q : ℝ)) *
          e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * β))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) volume := fun m k =>
      (continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [setIntegral_congr_fun measurableSet_Ioc fun β _ => hexp β, integral_const_mul]
    congr 1
    rw [integral_finset_sum' _ fun m _ => integrableOn_finset_sum' _ fun k _ => hint_mk m k]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [integral_finset_sum' _ fun k _ => hint_mk m k]
    have hm2_le : m ^ 2 ≤ N / 10 := (Nat.pow_le_pow_left hm.2 2).trans hM2
    have hnm_pos : 1 ≤ n - m ^ 2 := by omega
    have hnm_le : n - m ^ 2 ≤ N := by omega
    have hW1 : W_fn (((n - m ^ 2 : ℕ) : ℝ) / (N : ℝ)) = 1 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      refine W_fn_eq_one_of_Icc ?_ ?_
      · rw [le_div_iff₀ hNpos]
        have hnat : 2 * N ≤ 5 * (n - m ^ 2) := by omega
        have hreal : (2 * N : ℝ) ≤ 5 * ((n - m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      · rw [div_le_iff₀ hNpos]
        have hnat : 5 * (n - m ^ 2) ≤ 3 * N := by omega
        have hreal : 5 * ((n - m ^ 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hnat
        linarith
    have hstep : ∀ k ∈ Finset.Icc 1 N,
        (∫ β in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
          ((W_fn ((k : ℝ) / (N : ℝ)) * phi_fn ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
            e ((((a : ℤ) * ((m : ℤ) ^ 2 - (n : ℤ)) : ℤ) : ℝ) / (q : ℝ)) *
            e ((((k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) : ℤ) : ℝ) * β)) =
        if k = n - m ^ 2 then
          (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) *
            e ((((a : ℤ) * ((m : ℤ) ^ 2 - (n : ℤ)) : ℤ) : ℝ) / (q : ℝ))
        else 0 := by
      intro k _
      rw [integral_const_mul]
      have hIoc : Set.Ioc (-1 / 2 : ℝ) (1 / 2) = Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := by norm_num
      rw [hIoc, integral_e_int_shift]
      by_cases hk : k = n - m ^ 2
      · subst hk
        have h0 : ((n - m ^ 2 : ℕ) : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) = 0 := by
          have hcast : ((n - m ^ 2 : ℕ) : ℤ) = (n : ℤ) - ((m ^ 2 : ℕ) : ℤ) := Int.ofNat_sub (by omega)
          rw [hcast]; push_cast; ring
        rw [if_pos h0, if_pos rfl, mul_one, hW1, one_mul]
      · have hne0 : (k : ℤ) + (m : ℤ) ^ 2 - (n : ℤ) ≠ 0 := by
          intro h0
          have : (k : ℤ) + ((m ^ 2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; linarith
          have : k + m ^ 2 = n := by exact_mod_cast this
          exact hk (by omega)
        rw [if_neg hne0, if_neg hk, mul_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
    simp [Finset.mem_Icc.mpr ⟨hnm_pos, hnm_le⟩]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  rfl

lemma major_main_sub_singSeries_le {K0 K1 : ℝ} (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hbdd : ∀ x, |phi_fn x| ≤ K0) (hlip : ∀ x y, |phi_fn x - phi_fn y| ≤ K1 * |x - y|)
    {M Q n : ℕ} (hM : 1 ≤ M) :
    let ΦM : ℝ := ∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))
    ‖(∑ q ∈ Finset.Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M,
            (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ))) -
      ((ΦM * singSeries Q n : ℝ) : ℂ)‖ ≤ (K1 + 2 * K0) * (Q : ℝ) ^ 2 := by
  intro ΦM
  have hsing : ((ΦM * singSeries Q n : ℝ) : ℂ) =
      ∑ q ∈ Finset.Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          (((ΦM / (q : ℝ) : ℝ) : ℂ) * quadArithSum q n) := by
    unfold singSeries
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have h := moebius_div_totient_mul_quadArithSum q n hq1
    calc ((ΦM * singTerm q n : ℝ) : ℂ)
        = (ΦM : ℂ) * (singTerm q n : ℂ) := by push_cast; rfl
      _ = (ΦM : ℂ) * (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            (quadArithSum q n / (q : ℂ))) := by rw [h]
      _ = ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            (((ΦM / (q : ℝ) : ℝ) : ℂ) * quadArithSum q n) := by push_cast; ring
  rw [hsing, ← Finset.sum_sub_distrib]
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          (∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ))) -
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          (((ΦM / (q : ℝ) : ℝ) : ℂ) * quadArithSum q n)‖ ≤
      (K1 + 2 * K0) * (q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [← mul_sub, norm_mul]
    have hgroup : ∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ)) =
        ∑ x ∈ Finset.range q,
          (((∑ m ∈ (Finset.Icc 1 M).filter (fun m => HMod.hMod m q = x), phi_fn ((m : ℝ) / (M : ℝ))) : ℝ) : ℂ) *
            ramanujanSum q ((x : ℤ) ^ 2 - (n : ℤ)) := by
      have hpart : Finset.Icc 1 M =
          (Finset.range q).biUnion (fun x => (Finset.Icc 1 M).filter (fun m => HMod.hMod m q = x)) := by
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hm; exact ⟨HMod.hMod m q, Nat.mod_lt m hq1, hm, rfl⟩
        · rintro ⟨_, _, hm, _⟩; exact hm
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmod : HMod.hMod m q = x := (Finset.mem_filter.mp hm).2
        have hdvd : (q : ℤ) ∣ (((m : ℤ) ^ 2 - (n : ℤ)) - ((x : ℤ) ^ 2 - (n : ℤ))) := by
          have hm1 : (m : ℤ) ≡ (x : ℤ) [ZMOD q] := by
            rw [Int.natCast_modEq_iff]
            change HMod.hMod m q = HMod.hMod x q
            rw [hmod, Nat.mod_eq_of_lt (by rw [← hmod]; exact Nat.mod_lt m hq1)]
          obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hm1.pow 2)
          exact ⟨-t, by linarith⟩
        rw [ramanujanSum_mod q hdvd]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
    rw [hgroup]
    unfold quadArithSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcoeff : ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ ≤
        1 / (Nat.totient q : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos]
      refine div_le_div_of_nonneg_right ?_ hphi_pos.le
      by_cases hsq : Squarefree q
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    have hsum_x : ‖∑ x ∈ Finset.range q,
        ((((∑ m ∈ (Finset.Icc 1 M).filter (fun m => HMod.hMod m q = x), phi_fn ((m : ℝ) / (M : ℝ))) : ℝ) : ℂ) *
            ramanujanSum q ((x : ℤ) ^ 2 - (n : ℤ)) -
          ((ΦM / (q : ℝ) : ℝ) : ℂ) * ramanujanSum q ((x : ℤ) ^ 2 - (n : ℤ)))‖ ≤
        (q : ℝ) * ((K1 + 2 * K0) * (Nat.totient q : ℝ)) := by
      calc ‖∑ x ∈ Finset.range q, _‖
          ≤ ∑ x ∈ Finset.range q, ‖((((∑ m ∈ (Finset.Icc 1 M).filter (fun m => HMod.hMod m q = x),
                phi_fn ((m : ℝ) / (M : ℝ))) : ℝ) : ℂ) - ((ΦM / (q : ℝ) : ℝ) : ℂ)) *
              ramanujanSum q ((x : ℤ) ^ 2 - (n : ℤ))‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun x _ => by rw [← sub_mul]
        _ ≤ ∑ _x ∈ Finset.range q, ((K1 + 2 * K0) * (Nat.totient q : ℝ)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have hmod_x : HMod.hMod x q = x := Nat.mod_eq_of_lt (Finset.mem_range.mp hx)
            have hdiff := sum_phi_mod_diff hK0 hK1 hbdd hlip M q x hM hq1
            have hfilt_eq : (Finset.Icc 1 M).filter (fun m => HMod.hMod m q = x) =
                (Finset.Icc 1 M).filter (fun m => HMod.hMod m q = HMod.hMod x q) := by
              ext m; simp [hmod_x]
            rw [hfilt_eq]
            exact mul_le_mul hdiff (norm_ramanujanSum_le q _) (norm_nonneg _) (by positivity)
        _ = (q : ℝ) * ((K1 + 2 * K0) * (Nat.totient q : ℝ)) := by simp
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    calc ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ * ‖∑ x ∈ Finset.range q, _‖
        ≤ (1 / (Nat.totient q : ℝ)) * ((q : ℝ) * ((K1 + 2 * K0) * (Nat.totient q : ℝ))) :=
          mul_le_mul hcoeff hsum_x (norm_nonneg _) (by positivity)
      _ = (K1 + 2 * K0) * (q : ℝ) := by field_simp [hphi_pos.ne']
  calc ‖∑ q ∈ Finset.Icc 1 Q, _‖
      ≤ ∑ q ∈ Finset.Icc 1 Q, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((K1 + 2 * K0) * (q : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((K1 + 2 * K0) * (Q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (by positivity)
    _ = (K1 + 2 * K0) * (Q : ℝ) ^ 2 := by simp; ring

lemma norm_S_phi_le (M : ℕ) (θ : ℝ) : ‖S_phi_fn phi_fn M θ‖ ≤ (M : ℝ) := by
  unfold S_phi_fn
  calc ‖∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ)‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖(phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_fn_nonneg _), norm_e, mul_one]
        exact phi_fn_le_one _
    _ = (M : ℝ) := by simp

lemma major_tail_bound {KW2 : ℝ} (hKW2 : 0 ≤ KW2)
    (hW2nd : ∀ x h : ℝ, |W_fn (x + 2 * h) - 2 * W_fn (x + h) + W_fn x| ≤ KW2 * h ^ 2)
    {N M Q n : ℕ} (hN : 20 ≤ N) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hM2 : M ^ 2 ≤ N)
    {Δ : ℝ} (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ))) :
    ‖∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ((∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
            M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
              e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
         (∫ β in Set.Ioc Δ (1 / 2 : ℝ),
            M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
              e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))))‖ ≤
      KW2 * (Q : ℝ) ^ 2 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    rw [hΔ_eq]
    have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hinv_sq_pos : ∫ β in Set.Ioc Δ (1 / 2 : ℝ), (β ^ 2)⁻¹ ≤ 1 / Δ := by
    rw [← intervalIntegral.integral_of_le hΔ_le]
    have hderiv : ∀ x ∈ Set.uIcc Δ (1 / 2 : ℝ), HasDerivAt (fun t : ℝ => -t⁻¹) ((x ^ 2)⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le hΔ_le] at hx
      have hx0 : x ≠ 0 := (hΔ_pos.trans_le hx.1).ne'
      have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (- -(x ^ 2)⁻¹) x := (hasDerivAt_inv hx0).neg
      simpa only [neg_neg] using h1
    have hint : IntervalIntegrable (fun β : ℝ => (β ^ 2)⁻¹) volume Δ (1 / 2 : ℝ) :=
      ContinuousOn.intervalIntegrable (fun x hx => by
        rw [Set.uIcc_of_le hΔ_le] at hx
        exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hΔ_pos.trans_le hx.1).ne')).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, one_div]
    linarith
  have hinv_sq_neg : ∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), (β ^ 2)⁻¹ ≤ 1 / Δ := by
    rw [← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -Δ)]
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (-Δ), HasDerivAt (fun t : ℝ => -t⁻¹) ((x ^ 2)⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : x ≠ 0 := (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hΔ_pos)).ne
      have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (- -(x ^ 2)⁻¹) x := (hasDerivAt_inv hx0).neg
      simpa only [neg_neg] using h1
    have hint : IntervalIntegrable (fun β : ℝ => (β ^ 2)⁻¹) volume (-1 / 2 : ℝ) (-Δ) :=
      ContinuousOn.intervalIntegrable (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact ((continuousAt_id.pow 2).inv₀
          (pow_ne_zero 2 (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hΔ_pos)).ne)).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, one_div]
    simp only [inv_neg, neg_neg]
    have hhalf : (-1 / 2 : ℝ)⁻¹ = -2 := by norm_num
    linarith
  have hpt : ∀ (q a : ℕ), 1 ≤ q → ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 →
      ‖M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
        e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤
      (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (β ^ 2)⁻¹ := by
    intro q a hq β hβ0 hβ
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hV := norm_V_le hKW2 W_fn_support hW2nd hN hβ0 hβ
    have hmoeb : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree q
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    have hM_le : ‖M_arc_fn W_fn N q β‖ ≤ (1 / (Nat.totient q : ℝ)) * (KW2 / (16 * (N : ℝ) * β ^ 2)) := by
      unfold M_arc_fn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos]
      exact mul_le_mul (div_le_div_of_nonneg_right hmoeb hphi_pos.le) hV (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, norm_e, mul_one]
    calc ‖M_arc_fn W_fn N q β‖ * ‖S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖
        ≤ ((1 / (Nat.totient q : ℝ)) * (KW2 / (16 * (N : ℝ) * β ^ 2))) * (M : ℝ) :=
          mul_le_mul hM_le (norm_S_phi_le M _) (norm_nonneg _) (by positivity)
      _ = (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (β ^ 2)⁻¹ := by
          rw [inv_eq_one_div]; ring
  have hq_bound : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖(∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
          M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
            e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
       (∫ β in Set.Ioc Δ (1 / 2 : ℝ),
          M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
            e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)))‖ ≤
      KW2 * (Q : ℝ) / (Nat.totient q : ℝ) := by
    intro q hq a _
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    let F : ℝ → ℂ := fun β =>
      M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
        e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
    have hcont : Continuous F :=
      ((M_arc_continuous W_fn N q).mul
        ((S_phi_continuous phi_fn M).comp (continuous_const.add continuous_id))).mul
        (e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))
    have hint1 : IntegrableOn (fun β : ℝ => (β ^ 2)⁻¹) (Set.Ioc (-1 / 2 : ℝ) (-Δ)) volume := by
      refine ContinuousOn.integrableOn_Icc (fun x hx => ?_) |>.mono_set Set.Ioc_subset_Icc_self
      exact ((continuousAt_id.pow 2).inv₀
        (pow_ne_zero 2 (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hΔ_pos)).ne)).continuousWithinAt
    have hint2 : IntegrableOn (fun β : ℝ => (β ^ 2)⁻¹) (Set.Ioc Δ (1 / 2 : ℝ)) volume := by
      refine ContinuousOn.integrableOn_Icc (fun x hx => ?_) |>.mono_set Set.Ioc_subset_Icc_self
      exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 (hΔ_pos.trans_le hx.1).ne')).continuousWithinAt
    have hb1 : ‖∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), F β‖ ≤
        (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (1 / Δ) := by
      calc ‖∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), F β‖
          ≤ ∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), ‖F β‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
              (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (β ^ 2)⁻¹ := by
            refine setIntegral_mono_on (hcont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (hint1.const_mul _) measurableSet_Ioc fun β hβ => ?_
            exact hpt q a hq1 β (lt_of_le_of_lt hβ.2 (neg_lt_zero.mpr hΔ_pos)).ne
              (abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
        _ = (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) *
              ∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), (β ^ 2)⁻¹ := integral_const_mul _ _
        _ ≤ (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (1 / Δ) :=
            mul_le_mul_of_nonneg_left hinv_sq_neg (by positivity)
    have hb2 : ‖∫ β in Set.Ioc Δ (1 / 2 : ℝ), F β‖ ≤
        (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (1 / Δ) := by
      calc ‖∫ β in Set.Ioc Δ (1 / 2 : ℝ), F β‖
          ≤ ∫ β in Set.Ioc Δ (1 / 2 : ℝ), ‖F β‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ β in Set.Ioc Δ (1 / 2 : ℝ),
              (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (β ^ 2)⁻¹ := by
            refine setIntegral_mono_on (hcont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (hint2.const_mul _) measurableSet_Ioc fun β hβ => ?_
            exact hpt q a hq1 β (hΔ_pos.trans hβ.1).ne'
              (abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
        _ = (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) *
              ∫ β in Set.Ioc Δ (1 / 2 : ℝ), (β ^ 2)⁻¹ := integral_const_mul _ _
        _ ≤ (KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (1 / Δ) :=
            mul_le_mul_of_nonneg_left hinv_sq_pos (by positivity)
    have hM2R : (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hM2
    calc ‖(∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), F β) + (∫ β in Set.Ioc Δ (1 / 2 : ℝ), F β)‖
        ≤ ‖∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ), F β‖ + ‖∫ β in Set.Ioc Δ (1 / 2 : ℝ), F β‖ := norm_add_le _ _
      _ ≤ 2 * ((KW2 * (M : ℝ) / (16 * (N : ℝ) * (Nat.totient q : ℝ))) * (1 / Δ)) := by linarith
      _ = KW2 * (Q : ℝ) / (Nat.totient q : ℝ) * ((M : ℝ) ^ 2 / (N : ℝ)) := by
          rw [hΔ_eq]; field_simp [hNpos.ne', hphi_pos.ne', hQpos.ne', hMpos.ne']; ring
      _ ≤ KW2 * (Q : ℝ) / (Nat.totient q : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hNpos).mpr hM2R) (by positivity)
      _ = KW2 * (Q : ℝ) / (Nat.totient q : ℝ) := mul_one _
  calc ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), _‖
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), ‖_‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_sum_le _ _)
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          (KW2 * (Q : ℝ) / (Nat.totient q : ℝ)) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun a ha => hq_bound q hq a ha
    _ = ∑ q ∈ Finset.Icc 1 Q, (KW2 * (Q : ℝ)) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hcard := card_coprime_Icc q hq1
        have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        field_simp [hphi_pos.ne']
    _ = KW2 * (Q : ℝ) ^ 2 := by simp; ring

/-! ### Minor-arc supremum bound for `S_phi_fn` -/

lemma minor_S_phi_sup {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))))
    {M Q : ℕ} (hQ : 1 ≤ Q) (hQM : 8 * Q ^ 2 ≤ M)
    {Δ : ℝ} (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ)))
    {α : ℝ} (hα_Ioc : α ∈ Set.Ioc Δ (Δ + 1))
    (hα_not : α ∉ ⋃ x ∈ majIdx Q, arcIoc Δ x) :
    ‖S_phi_fn phi_fn M α‖ ≤ 2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ)) := by
  have hM2 : 2 ≤ M := by nlinarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α (n := M) (by omega)
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq1 : 1 ≤ q := r.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hcop : Int.gcd a q = 1 := r.reduced
  have hrcast : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
  set β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
    have h1 : |β| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by
      dsimp only [β]
      rwa [← hrcast]
    exact h1.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hbound := hPois M q a α hM2 hq1 hr_den hcop hβ_le
  have hsqrtM_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) / Real.sqrt (Q : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hQpos)]
    have hQleM : (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show Q ≤ M by nlinarith)
    calc Real.sqrt (M : ℝ) * Real.sqrt (Q : ℝ)
        ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQleM) (Real.sqrt_nonneg _)
      _ = (M : ℝ) := Real.mul_self_sqrt hMpos.le
  have hden_ge : (Q : ℝ) ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by
    by_cases hqQ : Q < q
    · have h1 : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ.le
      have h2 : (1 : ℝ) ≤ 1 + (M : ℝ) ^ 2 * |β| := by linarith [mul_nonneg (sq_nonneg (M : ℝ)) (abs_nonneg β)]
      nlinarith
    · push Not at hqQ
      have hβ_ge : Δ ≤ |β| := by
        by_contra hlt
        push Not at hlt
        have ha_ge0 : 0 ≤ a := by
          by_contra hneg
          push Not at hneg
          have ha_le : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
          have hdiv_le : (a : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right ha_le hqpos.le
          have hbig : 1 / (q : ℝ) < β := by dsimp only [β]; linarith [hα_Ioc.1]
          have h1 : 1 / ((q : ℝ) * (M : ℝ)) < 1 / (q : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) hqpos]; nlinarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM2]
          linarith [le_abs_self β]
        have ha_le_q : a ≤ (q : ℤ) := by
          by_contra hgt
          push Not at hgt
          have ha_ge : (q : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ a by omega)
          have hdiv_ge : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
            have : ((q : ℝ) + 1) / (q : ℝ) = 1 + 1 / (q : ℝ) := by field_simp [hqpos.ne']
            rw [← this]
            exact div_le_div_of_nonneg_right ha_ge hqpos.le
          have h2Δ_lt : 2 * Δ < 1 / (q : ℝ) := by
            rw [hΔ_eq, mul_one_div]
            have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
            rw [div_lt_div_iff₀ (by positivity) hqpos]
            nlinarith [show (8 : ℝ) ≤ (M : ℝ) by exact_mod_cast (show 8 ≤ M by nlinarith)]
          have hneg_β : 1 / (q : ℝ) - Δ ≤ -β := by dsimp only [β]; linarith [hα_Ioc.2]
          have habs_big : Δ < |β| := by
            have := neg_le_abs β
            linarith
          linarith
        by_cases ha0 : a = 0
        · have hβ_eq : β = α := by dsimp only [β]; rw [ha0]; simp
          rw [hβ_eq, abs_of_pos (hΔ_pos.trans hα_Ioc.1)] at hlt
          linarith [hα_Ioc.1]
        · have ha_pos : 1 ≤ a.toNat := by omega
          have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_ge0
          have hcop_nat : Nat.Coprime a.toNat q := by
            have hna : a.toNat = a.natAbs := by omega
            rw [hna]
            exact hcop
          have hmem_idx : (q, a.toNat) ∈ majIdx Q :=
            mem_majIdx.mpr ⟨hq1, hqQ, ha_pos, by omega, hcop_nat⟩
          have hmem_arc : α ∈ arcIoc Δ (q, a.toNat) := by
            have hcastR : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast ha_cast
            have habs' := abs_lt.mp hlt
            exact ⟨by dsimp only [β] at habs'; rw [hcastR]; linarith,
              by dsimp only [β] at habs'; rw [hcastR]; linarith⟩
          exact hα_not (Set.mem_biUnion hmem_idx hmem_arc)
      have hM_ge : (8 : ℝ) * (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hQM
      have hprod : (Q : ℝ) ≤ (M : ℝ) ^ 2 * Δ := by
        rw [hΔ_eq, mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      have h1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq1
      have h2 : (M : ℝ) ^ 2 * Δ ≤ (M : ℝ) ^ 2 * |β| := mul_le_mul_of_nonneg_left hβ_ge (sq_nonneg _)
      nlinarith
  have hmain_le : (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) ≤ (M : ℝ) / Real.sqrt (Q : ℝ) :=
    div_le_div_of_nonneg_left hMpos.le (Real.sqrt_pos.mpr hQpos) (Real.sqrt_le_sqrt hden_ge)
  calc ‖S_phi_fn phi_fn M α‖
      ≤ C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ)) := hbound
    _ ≤ C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ) + (M : ℝ) / Real.sqrt (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain_le hsqrtM_le) hCpois.le
    _ = 2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ)) := by ring

/-! ### Major/minor arc decomposition helpers -/

private def majU_set (Q : ℕ) (Δ : ℝ) : Set ℝ :=
  ⋃ x ∈ majIdx Q, arcIoc Δ x

private def minS_set (Q : ℕ) (Δ : ℝ) : Set ℝ :=
  Set.Ioc Δ (Δ + 1) \ majU_set Q Δ

private def g_min_fn (N M Q : ℕ) (Δ : ℝ) : ℝ → ℂ :=
  Set.indicator (minS_set Q Δ) (fun α => P_sum W_fn N α * S_phi_fn phi_fn M α)

private def g_repl_fn (N M Q : ℕ) (Δ : ℝ) : ℝ → ℂ := fun α =>
  ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
    (fun α => (P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α) α

private def g_maj_fn (N M Q : ℕ) (Δ : ℝ) : ℝ → ℂ := fun α =>
  ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
    (fun α => M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α

private def E_min_fn (N M Q : ℕ) (Δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc Δ (Δ + 1), g_min_fn N M Q Δ α * e (-(n : ℝ) * α)

private def E_repl_fn (N M Q : ℕ) (Δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc Δ (Δ + 1), g_repl_fn N M Q Δ α * e (-(n : ℝ) * α)

private lemma majU_measurableSet (Q : ℕ) (Δ : ℝ) : MeasurableSet (majU_set Q Δ) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc

private lemma minS_measurableSet (Q : ℕ) (Δ : ℝ) : MeasurableSet (minS_set Q Δ) :=
  measurableSet_Ioc.diff (majU_measurableSet Q Δ)

private lemma g_decomp_on_Ioc {N M Q : ℕ} {Δ : ℝ} (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2))
    {α : ℝ} (hα : α ∈ Set.Ioc Δ (Δ + 1)) :
    P_sum W_fn N α * S_phi_fn phi_fn M α =
      g_min_fn N M Q Δ α + g_repl_fn N M Q Δ α + g_maj_fn N M Q Δ α := by
  by_cases hmem : α ∈ majU_set Q Δ
  · obtain ⟨x₀, hx₀, hαx₀⟩ := Set.mem_iUnion₂.mp hmem
    have hnot_min : α ∉ minS_set Q Δ := fun h => h.2 hmem
    have hmin0 : g_min_fn N M Q Δ α = 0 := Set.indicator_of_notMem hnot_min _
    have hrepl_eq : g_repl_fn N M Q Δ α =
        (P_sum W_fn N α - M_arc_fn W_fn N x₀.1 (α - (x₀.2 : ℝ) / (x₀.1 : ℝ))) * S_phi_fn phi_fn M α := by
      unfold g_repl_fn
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hαx₀ _
      · intro y hy hne
        exact Set.indicator_of_notMem
          (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀) _
      · intro h; exact absurd hx₀ h
    have hmaj_eq : g_maj_fn N M Q Δ α =
        M_arc_fn W_fn N x₀.1 (α - (x₀.2 : ℝ) / (x₀.1 : ℝ)) * S_phi_fn phi_fn M α := by
      unfold g_maj_fn
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hαx₀ _
      · intro y hy hne
        exact Set.indicator_of_notMem
          (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀) _
      · intro h; exact absurd hx₀ h
    rw [hmin0, hrepl_eq, hmaj_eq]; ring
  · have hmin1 : g_min_fn N M Q Δ α = P_sum W_fn N α * S_phi_fn phi_fn M α :=
      Set.indicator_of_mem (show α ∈ minS_set Q Δ from ⟨hα, hmem⟩) _
    have hrepl0 : g_repl_fn N M Q Δ α = 0 :=
      Finset.sum_eq_zero fun x hx =>
        Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _
    have hmaj0 : g_maj_fn N M Q Δ α = 0 :=
      Finset.sum_eq_zero fun x hx =>
        Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _
    rw [hmin1, hrepl0, hmaj0, add_zero, add_zero]

private lemma g_repl_norm_sq_eq {N M Q : ℕ} {Δ : ℝ} (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) (α : ℝ) :
    ‖g_repl_fn N M Q Δ α‖ ^ 2 =
      ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
        (fun α => ‖(P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α‖ ^ 2) α := by
  by_cases hmem : α ∈ majU_set Q Δ
  · obtain ⟨x₀, hx₀, hαx₀⟩ := Set.mem_iUnion₂.mp hmem
    have hL : g_repl_fn N M Q Δ α =
        (P_sum W_fn N α - M_arc_fn W_fn N x₀.1 (α - (x₀.2 : ℝ) / (x₀.1 : ℝ))) * S_phi_fn phi_fn M α := by
      unfold g_repl_fn
      rw [Finset.sum_eq_single x₀]
      · exact Set.indicator_of_mem hαx₀ _
      · intro y hy hne
        exact Set.indicator_of_notMem
          (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀) _
      · intro h; exact absurd hx₀ h
    rw [hL, Finset.sum_eq_single x₀]
    · rw [Set.indicator_of_mem hαx₀]
    · intro y hy hne
      rw [Set.indicator_of_notMem
        (fun hαy => Set.disjoint_left.mp (arcIoc_disjoint h2Δ_lt_Q2 hy hx₀ hne) hαy hαx₀)]
    · intro h; exact absurd hx₀ h
  · have hL : g_repl_fn N M Q Δ α = 0 := Finset.sum_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _
    rw [hL, norm_zero, zero_pow (by norm_num)]
    symm
    exact Finset.sum_eq_zero fun x hx =>
      Set.indicator_of_notMem (fun hαx => hmem (Set.mem_biUnion hx hαx)) _

private lemma g_min_integrable (N M Q : ℕ) (Δ : ℝ) :
    IntegrableOn (g_min_fn N M Q Δ) (Set.Ioc Δ (Δ + 1)) volume ∧
    IntegrableOn (fun α => ‖g_min_fn N M Q Δ α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := by
  have hPS_cont : Continuous (fun α => P_sum W_fn N α * S_phi_fn phi_fn M α) :=
    (P_sum_continuous W_fn N).mul (S_phi_continuous phi_fn M)
  refine ⟨(hPS_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (minS_measurableSet Q Δ), ?_⟩
  have hpt : ∀ α, ‖g_min_fn N M Q Δ α‖ ^ 2 =
      Set.indicator (minS_set Q Δ) (fun α => ‖P_sum W_fn N α * S_phi_fn phi_fn M α‖ ^ 2) α := by
    intro α; unfold g_min_fn; by_cases h : α ∈ minS_set Q Δ <;> simp [h]
  simp_rw [hpt]
  exact (((hPS_cont.norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (minS_measurableSet Q Δ)

private lemma g_repl_integrable {N M Q : ℕ} {Δ : ℝ} (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) :
    IntegrableOn (g_repl_fn N M Q Δ) (Set.Ioc Δ (Δ + 1)) volume ∧
    IntegrableOn (fun α => ‖g_repl_fn N M Q Δ α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume := by
  have hrepl_term_cont : ∀ x : ℕ × ℕ, Continuous (fun α =>
      (P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α) := fun x =>
    ((P_sum_continuous W_fn N).sub
      ((M_arc_continuous W_fn N x.1).comp (continuous_id.sub continuous_const))).mul (S_phi_continuous phi_fn M)
  constructor
  · exact integrableOn_finset_sum' _ fun x _ =>
      ((hrepl_term_cont x).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  · simp_rw [g_repl_norm_sq_eq h2Δ_lt_Q2]
    exact integrableOn_finset_sum' _ fun x _ =>
      (((hrepl_term_cont x).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc

private lemma E_min_L2_bound {C_pois : ℝ} (hC_pois_pos : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))))
    {N M Q : ℕ} {Δ : ℝ} (hN4 : 4 ≤ N) (hQ_pos : 1 ≤ Q) (h8Q2_le_M : 8 * Q ^ 2 ≤ M)
    (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ))) :
    ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2 ≤
      8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * Real.log (N : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  obtain ⟨hg_min_int, hg_min2_int⟩ := g_min_integrable N M Q Δ
  have hbes := bessel_Ioc_shift Δ N hg_min_int hg_min2_int
  have hP_int : ∫ α in Set.Ioc Δ (Δ + 1), ‖P_sum W_fn N α‖ ^ 2 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by linarith : Δ ≤ Δ + 1)]
    have hper : Function.Periodic (fun α => ‖P_sum W_fn N α‖ ^ 2) 1 := fun α => by
      dsimp only; rw [P_sum_periodic]
    have heq := hper.intervalIntegral_add_eq Δ 0
    rw [zero_add] at heq
    rw [heq]
    exact parseval_P_le N (by omega)
  have hpt_min : ∀ α ∈ Set.Ioc Δ (Δ + 1),
      ‖g_min_fn N M Q Δ α‖ ^ 2 ≤ (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 * ‖P_sum W_fn N α‖ ^ 2 := by
    intro α hα
    by_cases hm : α ∈ minS_set Q Δ
    · have hnot : α ∉ ⋃ x ∈ majIdx Q, arcIoc Δ x := hm.2
      have hS := minor_S_phi_sup hC_pois_pos hPois hQ_pos h8Q2_le_M hΔ_eq hα hnot
      have hval : g_min_fn N M Q Δ α = P_sum W_fn N α * S_phi_fn phi_fn M α := Set.indicator_of_mem hm _
      rw [hval, norm_mul, mul_pow, mul_comm (‖P_sum W_fn N α‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS 2) (sq_nonneg _)
    · have h0 : g_min_fn N M Q Δ α = 0 := Set.indicator_of_notMem hm _
      rw [h0, norm_zero, zero_pow (by norm_num)]
      positivity
  have hP2_int : IntegrableOn (fun α => ‖P_sum W_fn N α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume :=
    (((P_sum_continuous W_fn N).norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2
      ≤ ∫ α in Set.Ioc Δ (Δ + 1), ‖g_min_fn N M Q Δ α‖ ^ 2 := hbes
    _ ≤ ∫ α in Set.Ioc Δ (Δ + 1),
          (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 * ‖P_sum W_fn N α‖ ^ 2 :=
        setIntegral_mono_on hg_min2_int (hP2_int.const_mul _) measurableSet_Ioc hpt_min
    _ = (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 *
          ∫ α in Set.Ioc Δ (Δ + 1), ‖P_sum W_fn N α‖ ^ 2 := integral_const_mul _ _
    _ ≤ (2 * C_pois * ((M : ℝ) / Real.sqrt (Q : ℝ))) ^ 2 * (2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hP_int (sq_nonneg _)
    _ = 8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * Real.log (N : ℝ) := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hQpos.le]; ring

private lemma E_repl_L2_bound {C_gal : ℝ} (hC_gal_pos : 0 < C_gal) {N_gal : ℕ}
    (hGal : ∀ (N q : ℕ) (Δ : ℝ), N_gal ≤ N → 1 ≤ q → q ^ 4 ≤ N →
      1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      ∫ β in (-Δ)..Δ,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 ≤
        C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)
    {N M Q : ℕ} {Δ : ℝ} (hN_gal : N_gal ≤ N) (hQ_pos : 1 ≤ Q) (hM_pos : 1 ≤ M)
    (hQ_pow4_le : Q ^ 4 ≤ N) (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ)))
    (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) (h2Δ_lt_Q : 2 * Δ < 1 / (Q : ℝ))
    (hΔ_ge_invN : 1 / (N : ℝ) ≤ Δ) (hΔ_le_half : ∀ q : ℕ, 1 ≤ q → q ≤ Q → Δ ≤ 1 / (2 * (q : ℝ))) :
    ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2 ≤
      C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  obtain ⟨hg_repl_int, hg_repl2_int⟩ := g_repl_integrable (N := N) (M := M) h2Δ_lt_Q2
  have hbes := bessel_Ioc_shift Δ N hg_repl_int hg_repl2_int
  have hrepl_term_cont : ∀ x : ℕ × ℕ, Continuous (fun α =>
      (P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) * S_phi_fn phi_fn M α) := fun x =>
    ((P_sum_continuous W_fn N).sub
      ((M_arc_continuous W_fn N x.1).comp (continuous_id.sub continuous_const))).mul (S_phi_continuous phi_fn M)
  have hint_eq : (∫ α in Set.Ioc Δ (Δ + 1), ‖g_repl_fn N M Q Δ α‖ ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ β in Set.Ioc (-Δ) Δ,
            ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
              S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    simp_rw [g_repl_norm_sq_eq h2Δ_lt_Q2]
    have hint_sq : ∀ x ∈ majIdx Q, IntegrableOn (fun α => Set.indicator (arcIoc Δ x)
        (fun α => ‖(P_sum W_fn N α - M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ))) *
          S_phi_fn phi_fn M α‖ ^ 2) α) (Set.Ioc Δ (Δ + 1)) volume := fun x _ =>
      (((hrepl_term_cont x).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
    rw [integral_finset_sum' _ hint_sq]
    rw [sum_majIdx]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
    have hx : (q, a) ∈ majIdx Q := by
      rw [Finset.mem_Icc] at hq
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      exact mem_majIdx.mpr ⟨hq.1, hq.2, ha.1.1, ha.1.2, ha.2⟩
    have hmeas_arc : MeasurableSet (arcIoc Δ (q, a)) := measurableSet_Ioc
    rw [setIntegral_indicator hmeas_arc,
      Set.inter_eq_right.mpr (arcIoc_subset hΔ_pos h2Δ_lt_Q hx)]
    unfold arcIoc
    rw [← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - Δ ≤ (a : ℝ) / (q : ℝ) + Δ),
      ← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun α => ‖(P_sum W_fn N α - M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ))) * S_phi_fn phi_fn M α‖ ^ 2)
      ((a : ℝ) / (q : ℝ)) (a := -Δ) (b := Δ)
    simpa [add_sub_cancel_left, sub_eq_add_neg] using hshift.symm
  have hper_q : ∀ q ∈ Finset.Icc 1 Q,
      (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in Set.Ioc (-Δ) Δ,
          ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
            S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
      (M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hq4N : q ^ 4 ≤ N := (Nat.pow_le_pow_left hqQ 4).trans hQ_pow4_le
    have hgal_q := hGal N q Δ hN_gal hq1 hq4N hΔ_ge_invN (hΔ_le_half q hq1 hqQ)
    have hpt_a : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (∫ β in Set.Ioc (-Δ) Δ,
          ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
            S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
        (M : ℝ) ^ 2 * intervalIntegral (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
          (-Δ) Δ volume := by
      intro a _
      rw [← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ), ← intervalIntegral.integral_const_mul]
      have hcontL : Continuous (fun β => ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β) *
          S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) :=
        (((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id) |>.sub
          (M_arc_continuous W_fn N q)).mul
          ((S_phi_continuous phi_fn M).comp (continuous_const.add continuous_id))).norm.pow 2
      have hcontR : Continuous (fun β => (M : ℝ) ^ 2 * ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) :=
        continuous_const.mul ((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).sub
          (M_arc_continuous W_fn N q)).norm.pow 2)
      refine intervalIntegral.integral_mono_on (by linarith) (hcontL.intervalIntegrable _ _)
        (hcontR.intervalIntegrable _ _) fun β _ => ?_
      rw [norm_mul, mul_pow, mul_comm ((M : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_S_phi_le M _) 2) (sq_nonneg _)
    calc ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), _
        ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            (M : ℝ) ^ 2 * intervalIntegral (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
              (-Δ) Δ volume := Finset.sum_le_sum hpt_a
      _ = (M : ℝ) ^ 2 * intervalIntegral (fun β =>
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ volume := by
          rw [← Finset.mul_sum]
          congr 1
          rw [intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
          have hint_a : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              IntegrableOn (fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                (Set.Ioc (-Δ) Δ) volume := fun a _ =>
            ((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).sub
              (M_arc_continuous W_fn N q)).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          rw [integral_finset_sum' _ hint_a]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
      _ ≤ (M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hgal_q (sq_nonneg _)
  calc ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2
      ≤ ∫ α in Set.Ioc Δ (Δ + 1), ‖g_repl_fn N M Q Δ α‖ ^ 2 := hbes
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), _ := hint_eq
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hper_q
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((M : ℝ) ^ 2 * (C_gal * (Q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
        have hnn : 0 ≤ (M : ℝ) ^ 2 * (C_gal * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by positivity
        have heq1 : (M : ℝ) ^ 2 * (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
            (q : ℝ) * ((M : ℝ) ^ 2 * (C_gal * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
        have heq2 : (M : ℝ) ^ 2 * (C_gal * (Q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
            (Q : ℝ) * ((M : ℝ) ^ 2 * (C_gal * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hqQ hnn
    _ = (Q : ℝ) * ((M : ℝ) ^ 2 * (C_gal * (Q : ℝ) * (1 / (8 * (Q : ℝ) * (M : ℝ))) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
        simp [hΔ_eq]
    _ = (1 / 8 : ℝ) * (C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hQpos.ne', hMpos.ne']
    _ ≤ C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have : 0 ≤ C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
        linarith

private lemma repCount_decomp_bound {Kφ0 Kφ1 KW2 : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hKW2 : 0 ≤ KW2)
    (hφbdd : ∀ x, |phi_fn x| ≤ Kφ0)
    (hφlip : ∀ x y, |phi_fn x - phi_fn y| ≤ Kφ1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W_fn (x + 2 * h) - 2 * W_fn (x + h) + W_fn x| ≤ KW2 * h ^ 2)
    {N M Q n : ℕ} {Δ : ℝ} (hN20 : 20 ≤ N) (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q)
    (hM_sq_le : M ^ 2 ≤ N / 10) (hΔ_eq : Δ = 1 / (8 * (Q : ℝ) * (M : ℝ)))
    (h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2)) (h2Δ_lt_Q : 2 * Δ < 1 / (Q : ℝ))
    (hΔ_le_half : Δ ≤ 1 / 2)
    (hn_lo : N / 2 + 1 ≤ n) (hn_hi : n ≤ 11 * N / 20) :
    ‖(repCount N M n : ℂ) -
        (((∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))) * singSeries Q n : ℝ) : ℂ) -
        E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ ≤
      (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have hM_sq_le_N : M ^ 2 ≤ N := hM_sq_le.trans (Nat.div_le_self N 10)
  obtain ⟨hg_min_int, _⟩ := g_min_integrable N M Q Δ
  obtain ⟨hg_repl_int, _⟩ := g_repl_integrable (N := N) (M := M) h2Δ_lt_Q2
  have hmaj_term_cont : ∀ x : ℕ × ℕ, Continuous (fun α =>
      M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) := fun x =>
    ((M_arc_continuous W_fn N x.1).comp (continuous_id.sub continuous_const)).mul (S_phi_continuous phi_fn M)
  have hrc := repCount_eq_circle_integral N M n Δ
  have hint_gmin_e : IntegrableOn (fun α => g_min_fn N M Q Δ α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    refine hg_min_int.norm.mono' ?_ ?_
    · exact hg_min_int.aestronglyMeasurable.mul
        (e_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards with α; rw [norm_mul, norm_e, mul_one]
  have hint_grepl_e : IntegrableOn (fun α => g_repl_fn N M Q Δ α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    refine hg_repl_int.norm.mono' ?_ ?_
    · exact hg_repl_int.aestronglyMeasurable.mul
        (e_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards with α; rw [norm_mul, norm_e, mul_one]
  have hint_gmaj_term : ∀ x : ℕ × ℕ, IntegrableOn (fun α =>
      Set.indicator (arcIoc Δ x) (fun α =>
        M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    intro x
    have heq : (fun α => Set.indicator (arcIoc Δ x) (fun α =>
        M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α)) =
        Set.indicator (arcIoc Δ x) (fun α =>
          M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α * e (-(n : ℝ) * α)) := by
      funext α; by_cases h : α ∈ arcIoc Δ x <;> simp [h]
    rw [heq]
    exact (((hmaj_term_cont x).mul (e_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have hint_gmaj_e : IntegrableOn (fun α => g_maj_fn N M Q Δ α * e (-(n : ℝ) * α))
      (Set.Ioc Δ (Δ + 1)) volume := by
    have : (fun α => g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) = fun α =>
        ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
          (fun α => M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α) := by
      funext α; unfold g_maj_fn; rw [Finset.sum_mul]
    rw [this]
    exact integrableOn_finset_sum' _ fun x _ => hint_gmaj_term x
  have hsplit_int : (repCount N M n : ℂ) =
      E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n +
        ∫ α in Set.Ioc Δ (Δ + 1), g_maj_fn N M Q Δ α * e (-(n : ℝ) * α) := by
    rw [hrc]
    have hpt : ∀ α ∈ Set.Ioc Δ (Δ + 1),
        P_sum W_fn N α * S_phi_fn phi_fn M α * e (-(n : ℝ) * α) =
        g_min_fn N M Q Δ α * e (-(n : ℝ) * α) +
        g_repl_fn N M Q Δ α * e (-(n : ℝ) * α) +
        g_maj_fn N M Q Δ α * e (-(n : ℝ) * α) := by
      intro α hα; rw [g_decomp_on_Ioc h2Δ_lt_Q2 hα]; ring
    have hsum12 : IntegrableOn (fun α =>
        g_min_fn N M Q Δ α * e (-(n : ℝ) * α) + g_repl_fn N M Q Δ α * e (-(n : ℝ) * α))
        (Set.Ioc Δ (Δ + 1)) volume := hint_gmin_e.add hint_grepl_e
    rw [setIntegral_congr_fun measurableSet_Ioc hpt,
      integral_add hsum12 hint_gmaj_e, integral_add hint_gmin_e hint_grepl_e]
    rfl
  have hmaj_eval : (∫ α in Set.Ioc Δ (Δ + 1), g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) =
      (∑ q ∈ Finset.Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ))) -
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ((∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
           (∫ β in Set.Ioc Δ (1 / 2 : ℝ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))))) := by
    rw [← major_full_eval hN20 hM_sq_le hn_lo hn_hi]
    have h1 : (∫ α in Set.Ioc Δ (Δ + 1), g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) =
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            ∫ β in Set.Ioc (-Δ) Δ,
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
      have hfun : (fun α => g_maj_fn N M Q Δ α * e (-(n : ℝ) * α)) = fun α =>
          ∑ x ∈ majIdx Q, Set.indicator (arcIoc Δ x)
            (fun α => M_arc_fn W_fn N x.1 (α - (x.2 : ℝ) / (x.1 : ℝ)) * S_phi_fn phi_fn M α) α *
              e (-(n : ℝ) * α) := by
        funext α; unfold g_maj_fn; rw [Finset.sum_mul]
      rw [hfun, integral_finset_sum' _ fun x _ => hint_gmaj_term x, sum_majIdx]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
      have hx : (q, a) ∈ majIdx Q := by
        rw [Finset.mem_Icc] at hq; rw [Finset.mem_filter, Finset.mem_Icc] at ha
        exact mem_majIdx.mpr ⟨hq.1, hq.2, ha.1.1, ha.1.2, ha.2⟩
      have hind : (fun α => Set.indicator (arcIoc Δ (q, a))
          (fun α => M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ)) * S_phi_fn phi_fn M α) α * e (-(n : ℝ) * α)) =
          Set.indicator (arcIoc Δ (q, a))
            (fun α => M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ)) * S_phi_fn phi_fn M α * e (-(n : ℝ) * α)) := by
        funext α; by_cases h : α ∈ arcIoc Δ (q, a) <;> simp [h]
      have hmeas_arc : MeasurableSet (arcIoc Δ (q, a)) := measurableSet_Ioc
      rw [hind, setIntegral_indicator hmeas_arc,
        Set.inter_eq_right.mpr (arcIoc_subset hΔ_pos h2Δ_lt_Q hx)]
      unfold arcIoc
      rw [← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - Δ ≤ (a : ℝ) / (q : ℝ) + Δ),
        ← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ)]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun α => M_arc_fn W_fn N q (α - (a : ℝ) / (q : ℝ)) * S_phi_fn phi_fn M α * e (-(n : ℝ) * α))
        ((a : ℝ) / (q : ℝ)) (a := -Δ) (b := Δ)
      simpa [add_sub_cancel_left, sub_eq_add_neg] using hshift.symm
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcont_β : Continuous (fun β : ℝ =>
        M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
          e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
      ((M_arc_continuous W_fn N q).mul
        ((S_phi_continuous phi_fn M).comp (continuous_const.add continuous_id))).mul
        (e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))
    rw [← intervalIntegral.integral_of_le (by linarith : -Δ ≤ Δ),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      ← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -Δ),
      ← intervalIntegral.integral_of_le hΔ_le_half]
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_β.intervalIntegrable (μ := volume) (-1 / 2) (-Δ)) (hcont_β.intervalIntegrable (μ := volume) (-Δ) Δ)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_β.intervalIntegrable (μ := volume) (-1 / 2) Δ) (hcont_β.intervalIntegrable (μ := volume) Δ (1 / 2))
    rw [← hs2, ← hs1]; ring
  have hmain_b := major_main_sub_singSeries_le hKφ0 hKφ1 hφbdd hφlip (M := M) (Q := Q) (n := n) hM1
  have htail_b := major_tail_bound hKW2 hW2nd hN20 hM1 hQ1 hM_sq_le_N (n := n) (Δ := Δ) hΔ_eq
  have heq : (repCount N M n : ℂ) -
      (((∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))) * singSeries Q n : ℝ) : ℂ) -
      E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n =
      ((∑ q ∈ Finset.Icc 1 Q,
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc 1 M, (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ramanujanSum q ((m : ℤ) ^ 2 - (n : ℤ))) -
        (((∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))) * singSeries Q n : ℝ) : ℂ)) -
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ((∫ β in Set.Ioc (-1 / 2 : ℝ) (-Δ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
           (∫ β in Set.Ioc Δ (1 / 2 : ℝ),
              M_arc_fn W_fn N q β * S_phi_fn phi_fn M ((a : ℝ) / (q : ℝ) + β) *
                e (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))))) := by
    rw [hsplit_int, hmaj_eval]; ring
  rw [heq]
  calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (Kφ1 + 2 * Kφ0) * (Q : ℝ) ^ 2 + KW2 * (Q : ℝ) ^ 2 := add_le_add hmain_b htail_b
    _ = (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 := by ring

/-! ### Block exceptional set theorem on `Icc (N / 2 + 1) (11 * N / 20)` -/

theorem block_exceptional_count
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 100 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        (((Finset.Icc (N / 2 + 1) (11 * N / 20)).filter (fun n =>
          ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n)).card : ℝ) ≤
          C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨C_gal, hC_gal_pos, N_gal, _, hGal⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH W_fn W_fn_contDiff W_fn_nonneg W_fn_support
  obtain ⟨C_pois, hC_pois_pos, hPois_full⟩ :=
    Conjectures.Goldbach.SingleNSmoothQuadraticPoisson phi_fn phi_fn_contDiff phi_fn_nonneg phi_fn_support
  have hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) :=
    fun M q a θ hM hq hqM hcop => (hPois_full M q a θ hM hq hqM hcop).1
  have hW_supp01 : Function.support W_fn ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(W_fn_support hx).1], by linarith [(W_fn_support hx).2]⟩
  have hphi_supp01 : Function.support phi_fn ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(phi_fn_support hx).1], by linarith [(phi_fn_support hx).2]⟩
  obtain ⟨_, _, KW2, _, _, hKW2, _, _, hW2nd⟩ := bump_bounds W_fn_contDiff hW_supp01
  obtain ⟨Kφ0, Kφ1, _, hKφ0, hKφ1, _, hφbdd, hφlip, _⟩ := bump_bounds phi_fn_contDiff hphi_supp01
  obtain ⟨C_ss, N_ss, hC_ss_pos, _, hSS⟩ := singSeries_small_count A hA
  obtain ⟨C_log1, hC_log1_pos, hLog1⟩ := rpow_log_le_rpow_mul (A + 7) (1 / 16 : ℝ) (by positivity) (by norm_num)
  obtain ⟨C_log2, hC_log2_pos, hLog2⟩ := rpow_log_le_rpow_mul (A + 8) (7 / 16 : ℝ) (by positivity) (by norm_num)
  obtain ⟨C_log3, hC_log3_pos, hLog3⟩ := rpow_log_le_rpow_mul 3 (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let c0 : ℝ := Real.exp (-19) / 20
  have hc0_pos : 0 < c0 := by positivity
  let K_pt : ℝ := Kφ1 + 2 * Kφ0 + KW2 + 1
  have hK_pt_pos : 0 < K_pt := by positivity
  let N_pt : ℕ := Nat.ceil ((10 * K_pt * C_log3 / c0) ^ 8) + 1
  let N₀ : ℕ := max (max N_gal N_ss) (max (10 ^ 8) N_pt)
  have hN₀_ge : 100 ≤ N₀ := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  let C_min : ℝ := (16 / c0 ^ 2) * (16 * C_pois ^ 2 * 20 * 2 * C_log1)
  let C_rep : ℝ := (16 / c0 ^ 2) * (C_gal * 20 * C_log2)
  refine ⟨C_ss + C_min + C_rep, N₀, by positivity, hN₀_ge, fun N hN => ?_⟩
  have hN_gal : N_gal ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_ss : N_ss ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_big : 10 ^ 8 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_pt : N_pt ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  let L : ℝ := Real.log (N : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have : Real.exp 1 ≤ (N : ℝ) := by
      have : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
      linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := by linarith
  let M : ℕ := Nat.sqrt (N / 10)
  let Q : ℕ := Nat.floor ((N : ℝ) ^ (1 / 16 : ℝ))
  let Δ : ℝ := 1 / (8 * (Q : ℝ) * (M : ℝ))
  have hM_sq_le : M ^ 2 ≤ N / 10 := by simpa [sq] using Nat.sqrt_le (N / 10)
  have hM_sq_le_N : M ^ 2 ≤ N := hM_sq_le.trans (Nat.div_le_self N 10)
  have hM_ge40 : 40 ≤ M := by
    have : 40 ^ 2 ≤ N / 10 := by omega
    exact Nat.le_sqrt.mpr this
  have hM_ge_sq : (N : ℝ) / 20 ≤ (M : ℝ) ^ 2 := by
    have hlt : N / 10 < (M + 1) ^ 2 := by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (N / 10)
    have h1 : (N : ℝ) / 10 - 1 ≤ ((N / 10 : ℕ) : ℝ) := by
      have : N ≤ 10 * (N / 10) + 9 := by omega
      have : (N : ℝ) ≤ 10 * ((N / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast this
      linarith
    have h2 : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (M : ℝ) ^ 2 := by
      have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge40
      push_cast; nlinarith only [hM40]
    have h3 : ((N / 10 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt.le
    have hNbig : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
    nlinarith only [h1, h2, h3, hNbig]
  have hM_ge_quarter_sqrt : Real.sqrt (N : ℝ) / 5 ≤ (M : ℝ) := by
    have hsq : (Real.sqrt (N : ℝ) / 5) ^ 2 ≤ (M : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hNpos.le]; linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)] at h1
  have hN16_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    have h216 : (2 : ℝ) ^ (16 : ℝ) ≤ (N : ℝ) := by
      have hnat : (65536 : ℕ) ≤ N := by omega
      norm_num; exact hnat
    have h := Real.rpow_le_rpow (by positivity) h216 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hQ_pos : 1 ≤ Q := by have : 2 ≤ Q := Nat.le_floor hN16_ge2; omega
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have hQ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 16 : ℝ))]
  have hQ_pow4_le : Q ^ 4 ≤ N := by
    have hreal : (Q : ℝ) ^ 4 ≤ (N : ℝ) := by
      calc (Q : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast hreal
  have h8Q2_le_M : 8 * Q ^ 2 ≤ M := by
    have hreal : (8 * (Q : ℝ) ^ 2) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have hQ4 : (Q : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc (Q : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4
          _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num
      have hN34 : (64 * 20 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        have h108 : (10 ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
        have h106 : (10 ^ 6 : ℝ) = ((10 ^ 8 : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [show (10 ^ 8 : ℝ) = (10 ^ 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
          norm_num
        have hle := Real.rpow_le_rpow (by positivity) h108 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        linarith
      have h64 : 64 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / 20 := by
        have hmul := mul_le_mul_of_nonneg_left hN34 (Real.rpow_nonneg hNpos.le (1 / 4 : ℝ))
        rw [← Real.rpow_add hNpos] at hmul
        norm_num at hmul
        linarith
      calc (8 * (Q : ℝ) ^ 2) ^ 2 = 64 * (Q : ℝ) ^ 4 := by ring
        _ ≤ 64 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
        _ ≤ (N : ℝ) / 20 := h64
        _ ≤ (M : ℝ) ^ 2 := hM_ge_sq
    have h1 := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)] at h1
    exact_mod_cast h1
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2Δ_lt_Q2 : 2 * Δ < 1 / ((Q : ℝ) ^ 2) := by
    dsimp only [Δ]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h8 : (8 : ℝ) * (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast h8Q2_le_M
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
    nlinarith only [h8, hQ1]
  have h2Δ_lt_Q : 2 * Δ < 1 / (Q : ℝ) :=
    h2Δ_lt_Q2.trans_le (one_div_le_one_div_of_le hQpos
      (by nlinarith only [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_pos]))
  have hΔ_ge_invN : 1 / (N : ℝ) ≤ Δ := by
    dsimp only [Δ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 8 * (Q : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h8 : (8 : ℝ) * (Q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast h8Q2_le_M
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      nlinarith only [h8, hQ1, hMpos]
    have h2 : (M : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hM_sq_le_N
    linarith
  have hΔ_le_half : ∀ q : ℕ, 1 ≤ q → q ≤ Q → Δ ≤ 1 / (2 * (q : ℝ)) := by
    intro q hq1 hqQ
    dsimp only [Δ]
    refine one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * q by omega)) ?_
    have hqQ' : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge40
    nlinarith only [hqQ', hM40, hQpos]
  -- Apply L2 bounds for E_min and E_repl
  have hE_min_L2 : ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2 ≤
      8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L :=
    E_min_L2_bound hC_pois_pos hPois (by omega) hQ_pos h8Q2_le_M rfl
  have hE_repl_L2 : ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2 ≤
      C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2 :=
    E_repl_L2_bound hC_gal_pos hGal hN_gal hQ_pos (by omega) hQ_pow4_le rfl
      h2Δ_lt_Q2 h2Δ_lt_Q hΔ_ge_invN hΔ_le_half
  -- Pointwise lower bound on main term vs pointwise errors
  let ΦM : ℝ := ∑ m ∈ Finset.Icc 1 M, phi_fn ((m : ℝ) / (M : ℝ))
  have hΦM_ge : (M : ℝ) / 10 ≤ ΦM := phi_sum_ge_tenth hM_ge40
  have hpt_err_small : (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 ≤ c0 * (M : ℝ) / (2 * L ^ 3) := by
    have hL3 : L ^ 3 ≤ C_log3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      simpa using hLog3 (N : ℝ) hN2
    have hN_pt_r : (10 * K_pt * C_log3 / c0) ^ 8 ≤ (N : ℝ) := by
      have h1 : (Nat.ceil ((10 * K_pt * C_log3 / c0) ^ 8) : ℝ) ≤ (N : ℝ) := by
        have : Nat.ceil ((10 * K_pt * C_log3 / c0) ^ 8) ≤ N := le_trans (by omega) hN_pt
        exact_mod_cast this
      exact (Nat.le_ceil _).trans h1
    have hN18 : 10 * K_pt * C_log3 / c0 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hN_pt_r (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    have hQ2_le : (Q : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
        _ = (N : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; norm_num
    have hprod_le : (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 * (2 * L ^ 3) ≤ c0 * (M : ℝ) := by
      have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
      have hsplit : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = Real.sqrt (N : ℝ) := by
        rw [hsqrt_eq, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      have h1 : 2 * K_pt * C_log3 ≤ c0 / 5 * (N : ℝ) ^ (1 / 8 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hN18 hc0_pos.le
        rw [div_mul_cancel₀ _ hc0_pos.ne'] at hmul
        linarith
      calc (Kφ1 + 2 * Kφ0 + KW2) * (Q : ℝ) ^ 2 * (2 * L ^ 3)
          ≤ K_pt * (N : ℝ) ^ (1 / 8 : ℝ) * (2 * (C_log3 * (N : ℝ) ^ (1 / 4 : ℝ))) := by
            refine mul_le_mul (mul_le_mul (by dsimp [K_pt]; linarith) hQ2_le (sq_nonneg _) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (2 * K_pt * C_log3) * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (c0 / 5 * (N : ℝ) ^ (1 / 8 : ℝ)) * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c0 * (Real.sqrt (N : ℝ) / 5) := by
            rw [← hsplit]; ring
        _ ≤ c0 * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge_quarter_sqrt hc0_pos.le
    exact (le_div_iff₀ (by positivity)).mpr hprod_le
  -- Partition exceptional integers in the block into 3 bad sets
  let E_blk := (Finset.Icc (N / 2 + 1) (11 * N / 20)).filter (fun n =>
    ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n)
  let B_ss := (Finset.Icc 1 N).filter (fun n => singSeries Q n < Real.exp (-19) / (2 * L ^ 3))
  let B_min := (Finset.Icc 1 N).filter (fun n => c0 * (M : ℝ) / (4 * L ^ 3) ≤ ‖E_min_fn N M Q Δ n‖)
  let B_rep := (Finset.Icc 1 N).filter (fun n => c0 * (M : ℝ) / (4 * L ^ 3) ≤ ‖E_repl_fn N M Q Δ n‖)
  have hΔ_le_half' : Δ ≤ 1 / 2 := (hΔ_le_half 1 le_rfl hQ_pos).trans (by norm_num)
  have hsub_bad : E_blk ⊆ B_ss ∪ (B_min ∪ B_rep) := by
    intro n hn
    have hblk := (Finset.mem_filter.mp hn).1
    have hno := (Finset.mem_filter.mp hn).2
    have hn_Icc : n ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc] at hblk ⊢; omega
    by_cases hss_bad : singSeries Q n < Real.exp (-19) / (2 * L ^ 3)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_Icc, hss_bad⟩)
    · have hss_ge : Real.exp (-19) / (2 * L ^ 3) ≤ singSeries Q n := le_of_not_gt hss_bad
      have hrep0 : repCount N M n = 0 := by
        by_contra hne
        have hnn : 0 ≤ repCount N M n := by
          unfold repCount
          refine Finset.sum_nonneg fun m _ => ?_
          split_ifs
          · refine mul_nonneg (mul_nonneg (W_fn_nonneg _) ?_) (phi_fn_nonneg _)
            unfold θw; split_ifs with hp
            · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
            · exact le_rfl
          · exact le_rfl
        exact hno (exists_prime_plus_square_of_repCount_pos (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hmain_ge : c0 * (M : ℝ) / L ^ 3 ≤ ΦM * singSeries Q n := by
        calc c0 * (M : ℝ) / L ^ 3
            = ((M : ℝ) / 10) * (Real.exp (-19) / (2 * L ^ 3)) := by dsimp only [c0]; ring
          _ ≤ ΦM * singSeries Q n :=
              mul_le_mul hΦM_ge hss_ge (by positivity) (by linarith [hMpos])
      have hdec := repCount_decomp_bound hKφ0 hKφ1 hKW2 hφbdd hφlip hW2nd
        (by omega) (by omega) hQ_pos hM_sq_le rfl h2Δ_lt_Q2 h2Δ_lt_Q hΔ_le_half'
        (Finset.mem_Icc.mp hblk).1 (Finset.mem_Icc.mp hblk).2
      change ‖(repCount N M n : ℂ) - ((ΦM * singSeries Q n : ℝ) : ℂ) -
        E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ ≤ _ at hdec
      rw [hrep0, Complex.ofReal_zero, zero_sub] at hdec
      have htri : ΦM * singSeries Q n - ‖E_min_fn N M Q Δ n‖ - ‖E_repl_fn N M Q Δ n‖ ≤
          ‖-((ΦM * singSeries Q n : ℝ) : ℂ) - E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ := by
        have h1 : ‖((ΦM * singSeries Q n : ℝ) : ℂ)‖ = ΦM * singSeries Q n := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [show 0 < c0 * (M : ℝ) / L ^ 3 by positivity])]
        have h2 : ‖((ΦM * singSeries Q n : ℝ) : ℂ)‖ - ‖E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n‖ ≤
            ‖-((ΦM * singSeries Q n : ℝ) : ℂ) - E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n‖ := by
          have heq : -((ΦM * singSeries Q n : ℝ) : ℂ) - E_min_fn N M Q Δ n - E_repl_fn N M Q Δ n =
              -(((ΦM * singSeries Q n : ℝ) : ℂ) + (E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n)) := by ring
          rw [heq, norm_neg]
          have hrev := norm_add_le (((ΦM * singSeries Q n : ℝ) : ℂ) +
            (E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n)) (-(E_min_fn N M Q Δ n + E_repl_fn N M Q Δ n))
          rw [add_neg_cancel_right, norm_neg] at hrev
          linarith
        linarith [norm_add_le (E_min_fn N M Q Δ n) (E_repl_fn N M Q Δ n)]
      have hdiv2 : c0 * (M : ℝ) / (2 * L ^ 3) = (1 / 2 : ℝ) * (c0 * (M : ℝ) / L ^ 3) := by ring
      have hdiv4 : c0 * (M : ℝ) / (4 * L ^ 3) = (1 / 2 : ℝ) * (c0 * (M : ℝ) / (2 * L ^ 3)) := by ring
      have hsum_ge : c0 * (M : ℝ) / (2 * L ^ 3) ≤ ‖E_min_fn N M Q Δ n‖ + ‖E_repl_fn N M Q Δ n‖ := by linarith
      by_cases h1 : c0 * (M : ℝ) / (4 * L ^ 3) ≤ ‖E_min_fn N M Q Δ n‖
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_Icc, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn_Icc, by linarith⟩))
  -- Bound the 3 bad set cardinalities
  have hB_ss : (B_ss.card : ℝ) ≤ C_ss * (N : ℝ) / L ^ A := hSS N hN_ss
  have hthr_pos : 0 < c0 * (M : ℝ) / (4 * L ^ 3) := by positivity
  have hB_min : (B_min.card : ℝ) ≤ C_min * (N : ℝ) / L ^ A := by
    have hmark : (B_min.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 ≤
        8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L := by
      calc (B_min.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2
          = ∑ _n ∈ B_min, (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := by simp
        _ ≤ ∑ n ∈ B_min, ‖E_min_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => pow_le_pow_left₀ hthr_pos.le (Finset.mem_filter.mp hn).2 2
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖E_min_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ 8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L := hE_min_L2
    have hQinv : 1 / (Q : ℝ) ≤ 2 / (N : ℝ) ^ (1 / 16 : ℝ) := by
      rw [div_le_div_iff₀ hQpos (Real.rpow_pos_of_pos hNpos _)]
      linarith
    have hLA7 : L ^ (A + 7) ≤ C_log1 * (N : ℝ) ^ (1 / 16 : ℝ) := hLog1 (N : ℝ) hN2
    have hLA7_eq : L ^ (A + 7) = L ^ A * L ^ 7 := by
      rw [Real.rpow_add hL_pos, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hstep1 : (B_min.card : ℝ) ≤
        (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (L ^ 7 / (N : ℝ) ^ (1 / 16 : ℝ))) := by
      have hdiv := (le_div_iff₀ (pow_pos hthr_pos 2)).mpr hmark
      calc (B_min.card : ℝ)
          ≤ (8 * C_pois ^ 2 * ((M : ℝ) ^ 2 / (Q : ℝ)) * (N : ℝ) * L) / (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := hdiv
        _ = (16 / c0 ^ 2) * (8 * C_pois ^ 2 * (N : ℝ) * L ^ 7 * (1 / (Q : ℝ))) := by
            field_simp [hc0_pos.ne', hMpos.ne', hL_pos.ne', hQpos.ne']; ring
        _ ≤ (16 / c0 ^ 2) * (8 * C_pois ^ 2 * (N : ℝ) * L ^ 7 * (2 / (N : ℝ) ^ (1 / 16 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQinv (by positivity)) (by positivity)
        _ = (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (L ^ 7 / (N : ℝ) ^ (1 / 16 : ℝ))) := by ring
    have hstep2 : L ^ 7 / (N : ℝ) ^ (1 / 16 : ℝ) ≤ C_log1 / L ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hL_pos _)]
      have : L ^ 7 * L ^ A = L ^ (A + 7) := by rw [hLA7_eq]; ring
      linarith
    calc (B_min.card : ℝ)
        ≤ (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (L ^ 7 / (N : ℝ) ^ (1 / 16 : ℝ))) := hstep1
      _ ≤ (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (C_log1 / L ^ A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (by positivity)) (by positivity)
      _ ≤ C_min * (N : ℝ) / L ^ A := by
          dsimp only [C_min]
          have hnn : 0 ≤ (16 / c0 ^ 2) * (16 * C_pois ^ 2 * C_log1 * (N : ℝ) / L ^ A) := by positivity
          have heq1 : (16 / c0 ^ 2) * (16 * C_pois ^ 2 * (N : ℝ) * (C_log1 / L ^ A)) =
              (16 / c0 ^ 2) * (16 * C_pois ^ 2 * C_log1 * (N : ℝ) / L ^ A) := by ring
          have heq2 : (16 / c0 ^ 2) * (16 * C_pois ^ 2 * 20 * 2 * C_log1) * (N : ℝ) / L ^ A =
              40 * ((16 / c0 ^ 2) * (16 * C_pois ^ 2 * C_log1 * (N : ℝ) / L ^ A)) := by ring
          linarith
  have hB_rep : (B_rep.card : ℝ) ≤ C_rep * (N : ℝ) / L ^ A := by
    have hmark : (B_rep.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 ≤
        C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2 := by
      calc (B_rep.card : ℝ) * (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2
          = ∑ _n ∈ B_rep, (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := by simp
        _ ≤ ∑ n ∈ B_rep, ‖E_repl_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => pow_le_pow_left₀ hthr_pos.le (Finset.mem_filter.mp hn).2 2
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖E_repl_fn N M Q Δ n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2 := hE_repl_L2
    have hdiv := (le_div_iff₀ (pow_pos hthr_pos 2)).mpr hmark
    have hQM_div : (Q : ℝ) / (M : ℝ) ≤ 5 / (N : ℝ) ^ (7 / 16 : ℝ) := by
      rw [div_le_div_iff₀ hMpos (Real.rpow_pos_of_pos hNpos _)]
      calc (Q : ℝ) * (N : ℝ) ^ (7 / 16 : ℝ)
          ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hQ_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
        _ ≤ 5 * (M : ℝ) := by linarith
    have hLA8 : L ^ (A + 8) ≤ C_log2 * (N : ℝ) ^ (7 / 16 : ℝ) := hLog2 (N : ℝ) hN2
    have hLA8_eq : L ^ (A + 8) = L ^ A * L ^ 8 := by
      rw [Real.rpow_add hL_pos, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hstep2 : L ^ 8 / (N : ℝ) ^ (7 / 16 : ℝ) ≤ C_log2 / L ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hL_pos _)]
      have : L ^ 8 * L ^ A = L ^ (A + 8) := by rw [hLA8_eq]; ring
      linarith
    calc (B_rep.card : ℝ)
        ≤ (C_gal * (Q : ℝ) * (M : ℝ) * (N : ℝ) * L ^ 2) / (c0 * (M : ℝ) / (4 * L ^ 3)) ^ 2 := hdiv
      _ = (16 / c0 ^ 2) * (C_gal * (N : ℝ) * ((Q : ℝ) / (M : ℝ)) * L ^ 8) := by
          field_simp [hc0_pos.ne', hMpos.ne', hL_pos.ne']; ring
      _ ≤ (16 / c0 ^ 2) * (C_gal * (N : ℝ) * (5 / (N : ℝ) ^ (7 / 16 : ℝ)) * L ^ 8) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQM_div (by positivity)) (by positivity)) (by positivity)
      _ = (16 / c0 ^ 2) * (C_gal * 5 * (N : ℝ) * (L ^ 8 / (N : ℝ) ^ (7 / 16 : ℝ))) := by ring
      _ ≤ (16 / c0 ^ 2) * (C_gal * 5 * (N : ℝ) * (C_log2 / L ^ A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (by positivity)) (by positivity)
      _ ≤ C_rep * (N : ℝ) / L ^ A := by
          dsimp only [C_rep]
          have hnn : 0 ≤ (16 / c0 ^ 2) * (C_gal * C_log2 * (N : ℝ) / L ^ A) := by positivity
          have heq1 : (16 / c0 ^ 2) * (C_gal * 5 * (N : ℝ) * (C_log2 / L ^ A)) =
              5 * ((16 / c0 ^ 2) * (C_gal * C_log2 * (N : ℝ) / L ^ A)) := by ring
          have heq2 : (16 / c0 ^ 2) * (C_gal * 20 * C_log2) * (N : ℝ) / L ^ A =
              20 * ((16 / c0 ^ 2) * (C_gal * C_log2 * (N : ℝ) / L ^ A)) := by ring
          linarith
  -- Final union bound
  have hcard_union : (E_blk.card : ℝ) ≤ (B_ss.card : ℝ) + (B_min.card : ℝ) + (B_rep.card : ℝ) := by
    have h1 : E_blk.card ≤ (B_ss ∪ (B_min ∪ B_rep)).card := Finset.card_le_card hsub_bad
    have h2 : (B_ss ∪ (B_min ∪ B_rep)).card ≤ B_ss.card + (B_min ∪ B_rep).card := Finset.card_union_le _ _
    have h3 : (B_min ∪ B_rep).card ≤ B_min.card + B_rep.card := Finset.card_union_le _ _
    have hnat : E_blk.card ≤ B_ss.card + B_min.card + B_rep.card := by omega
    exact_mod_cast hnat
  calc (E_blk.card : ℝ)
      ≤ (B_ss.card : ℝ) + (B_min.card : ℝ) + (B_rep.card : ℝ) := hcard_union
    _ ≤ C_ss * (N : ℝ) / L ^ A + C_min * (N : ℝ) / L ^ A + C_rep * (N : ℝ) / L ^ A := by linarith
    _ = (C_ss + C_min + C_rep) * (N : ℝ) / L ^ A := by ring

end

end Conjectures.Goldbach.Miech1968
