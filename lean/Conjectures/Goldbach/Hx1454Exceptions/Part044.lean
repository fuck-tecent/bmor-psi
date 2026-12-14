import Conjectures.Goldbach.Hx1454Exceptions.Part000
import Conjectures.Goldbach.Hx1454Exceptions.Part001
import Conjectures.Goldbach.Hx1454Exceptions.Part002
import Conjectures.Goldbach.Hx1454Exceptions.Part003
import Conjectures.Goldbach.Hx1454Exceptions.Part004
import Conjectures.Goldbach.Hx1454Exceptions.Part005
import Conjectures.Goldbach.Hx1454Exceptions.Part006
import Conjectures.Goldbach.Hx1454Exceptions.Part007
import Conjectures.Goldbach.Hx1454Exceptions.Part008
import Conjectures.Goldbach.Hx1454Exceptions.Part009
import Conjectures.Goldbach.Hx1454Exceptions.Part010
import Conjectures.Goldbach.Hx1454Exceptions.Part011
import Conjectures.Goldbach.Hx1454Exceptions.Part012
import Conjectures.Goldbach.Hx1454Exceptions.Part013
import Conjectures.Goldbach.Hx1454Exceptions.Part017
import Conjectures.Goldbach.Hx1454Exceptions.Part020
import Conjectures.Goldbach.Hx1454Exceptions.Part043

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19 -/
section
namespace HXEXAudit
open ArithmeticFunction GoldbachDensityTransfer HXEX19

theorem positive_phase {n : ℕ} (hn : 0 < n) :
    HasSum (fun q : ℕ =>
      (((moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          Complex.exp (2 * Real.pi * Complex.I * n * (a : ℂ) / q))
      (singularSeries n : ℂ) := by
  simpa only [ramanujanMass, GoldbachDensity.rationalPhase, Complex.star_def,
    map_mul, map_div₀, map_pow, map_sum, map_intCast, map_natCast, map_neg,
    map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul,
    mul_neg, neg_neg, div_pow] using (singularSeries_hasSum hn).star

theorem positive_summands (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) =
      mangoldtConvolution n := by
  unfold mangoldtConvolution
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
  · intro k hk h
    have hk' := Finset.mem_range.mp hk
    have ne : ¬ (1 ≤ k ∧ k < n) := mt Finset.mem_Ico.mpr h
    rcases show k = 0 ∨ k = n by omega with rfl | rfl <;> simp

theorem paper_transfer {ε : ℝ} (hε : 0 < ε)
    (hMS : ∃ A : ℝ, ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
      ∑ n ∈ Finset.Ioc Y (2 * Y),
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ A * (Y : ℝ) ^ (19 / 8 + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) := by
  apply exceptionalCount_of_meanSquare19_8 hε
  simpa only [positive_summands, sq_abs] using hMS

theorem paper_mean_square_of_three_moments {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    {ε : ℝ} (hε : 0 < ε) (h : ExtendedModel.MomentInput ψ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε) := by
  simp only [positive_summands, sq_abs]
  exact RealScales.all_real _ (fun _ => sq_nonneg _) (by linarith)
    (ExtendedModel.mean_square_of_three_moments hψ hε h)

theorem paper_bounds_of_arc_estimates {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    {ε : ℝ} (hε : 0 < ε) (h : ArcChoice.Bounds ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) := by
  have hm := ArcChoice.momentInput_of_bounds hψ h
  exact ⟨paper_mean_square_of_three_moments hψ hε hm,
    ExtendedModel.exceptionalCount_of_three_moments hψ hε hm⟩

theorem paper_bounds_of_two {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) {ε : ℝ} (hε : 0 < ε) (h : ArcChoice.TwoBounds ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_arc_estimates hψ hε (ArcChoice.bounds_of_two hψ hm hε h)

theorem paper_bounds_of_high {ψ : ℝ → ℝ} (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) {ε : ℝ} (hε : 0 < ε)
    (hs : ArcChoice.ShortError ψ) (hh : ArcChoice.HighFourth ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_two hψ hm hε (ArcChoice.two_of_short hψ hm hε
    (ArcChoice.fourth_of_high hψ hm hε hs hh) hs)

theorem paper_bounds_of_grh_and_high {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hh : ArcChoice.HighFourth ψ ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_high hψ hm hε (Damped.short_error hg hψ hreg) hh

theorem paper_bounds_of_grh_and_grid {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hgrid : ArcChoice.GridCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_high hg hψ hm hreg hε (ArcChoice.high_of_grid hψ hm hε hgrid)

theorem paper_bounds_of_grh_and_critical {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hcrit : ArcChoice.CriticalCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_grid hg hψ hm hreg hε
    (ArcChoice.grid_of_critical hg hψ hreg (by positivity) hcrit)

theorem paper_bounds_of_grh_and_products {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hprod : Boxes.ProductCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_critical hg hψ hm hreg hε
    (Boxes.critical_of_products hψ hm (by positivity) hprod)

theorem deviations_of_grh_and_products {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hprod : Boxes.ProductCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 := by
  obtain ⟨C,hC,h⟩ := (paper_bounds_of_grh_and_products hg hψ hm hreg hε hprod).1
  refine ⟨C,hC,?_⟩
  intro x hx H hH
  apply (le_div_iff₀ (by positivity : 0 < H^2)).mpr
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (h x hx)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun n : ℕ => H < |(∑ k ∈ Finset.Ico 1 n,
      vonMangoldt k * vonMangoldt (n-k)) - (n:ℝ)*singularSeries n|) _)
    (fun _ _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro n hn
  exact pow_le_pow_left₀ hH.le (Finset.mem_filter.mp hn).2.le 2

theorem paper_bounds_of_grh_and_flat {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hflat : Boxes.FlatCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_products hg hψ hm hreg hε
    ((Boxes.products_iff_flat hψ hm (by positivity)).mpr hflat)

theorem deviations_of_grh_and_flat {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hflat : Boxes.FlatCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 :=
  deviations_of_grh_and_products hg hψ hm hreg hε
    ((Boxes.products_iff_flat hψ hm (by positivity)).mpr hflat)

theorem paper_bounds_of_grh_and_narrow {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hnarrow : Boxes.NarrowCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_flat hg hψ hm hreg hε
    ((Boxes.flat_iff_narrow hψ hm (by positivity)).mpr hnarrow)

theorem deviations_of_grh_and_narrow {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hnarrow : Boxes.NarrowCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 :=
  deviations_of_grh_and_flat hg hψ hm hreg hε
    ((Boxes.flat_iff_narrow hψ hm (by positivity)).mpr hnarrow)

theorem paper_bounds_of_grh_and_five {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hfive : Boxes.FiveCount ψ (ε/2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) :=
  paper_bounds_of_grh_and_narrow hg hψ hm hreg hε
    ((Boxes.narrow_iff_five hψ hm (by positivity)).mpr hfive)

theorem deviations_of_grh_and_five {ψ : ℝ → ℝ}
    (hg : HXEX19.DirichletGRH) (hψ : ExtendedModel.Cutoff ψ)
    (hm : AntitoneOn ψ (Set.Ici 0)) (hreg : ContDiffOn ℝ 1 ψ (Set.Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (hfive : Boxes.FiveCount ψ (ε/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 :=
  deviations_of_grh_and_narrow hg hψ hm hreg hε
    ((Boxes.narrow_iff_five hψ hm (by positivity)).mpr hfive)

open scoped ContDiff

theorem fixed_cutoff : ∃ ψ : ℝ → ℝ, ExtendedModel.Cutoff ψ ∧
    AntitoneOn ψ (Set.Ici 0) ∧ ContDiffOn ℝ 1 ψ (Set.Icc 0 1) := by
  let ψ := fun x : ℝ => Real.smoothTransition (2-2*x)
  have h : ContDiff ℝ ∞ ψ := by
    apply Real.smoothTransition.contDiff.comp
    fun_prop
  refine ⟨ψ,⟨?_,?_⟩,?_,(h.of_le (by simp)).contDiffOn⟩
  · intro x _ hx
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x _ y _ hxy
    exact Real.smoothTransition.monotone (by linarith)

theorem paper_bounds_of_grh (hg : HXEX19.DirichletGRH) {ε : ℝ} (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n - k)) -
          (n : ℝ) * singularSeries n| ^ 2 ≤ C * x ^ (19 / 8 + ε)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε)) := by
  obtain ⟨ψ,hψ,hm,hreg⟩ := fixed_cutoff
  exact paper_bounds_of_grh_and_five hg hψ hm hreg hε (Boxes.five_count hψ hm (by positivity))

theorem deviations_of_grh (hg : HXEX19.DirichletGRH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ H : ℝ, 0 < H →
      (((Finset.Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (fun n =>
        H < |(∑ k ∈ Finset.Ico 1 n, vonMangoldt k * vonMangoldt (n-k)) -
          (n:ℝ)*singularSeries n|)).card : ℝ) ≤ C * x^(19/8+ε) / H^2 := by
  obtain ⟨ψ,hψ,hm,hreg⟩ := fixed_cutoff
  exact deviations_of_grh_and_five hg hψ hm hreg hε (Boxes.five_count hψ hm (by positivity))

open HXEX19.GraphBounds

theorem primitive_for_row {V : Type*} (p : Path V ℕ) (hp : Separated p)
    (hs : p.s.Prime) (ht : p.t.Prime) (hl : p.l.Prime) (hf : p.f.Prime) :
    IsCoprime ((p.s : ℤ) * p.l) ((p.t : ℤ) * p.f) :=
  PathArithmetic.primitive_of_primes hs hl ht hf hp.1 hp.2.2.1 hp.2.2.2 hp.2.1

theorem boundary_exponents_exist :
    ∃ p : HXEX19.EndpointPowers.Params, p.fourth = 19 / 4 ∧
      p.row (3 / 2) (3 / 2) = 0 ∧ p.zStar = 3 / 2 := by
  let p : HXEX19.EndpointPowers.Params :=
    ⟨1/20, 0, 0, 1/20, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num⟩
  have h : p.Boundary (3/2) (3/2) := by
    norm_num [HXEX19.EndpointPowers.Params.Boundary, p]
  obtain ⟨_, _, _, _, hz, _, _, hf⟩ := p.boundary_scales h
  exact ⟨p, hf, (p.equality_iff (by norm_num) le_rfl hz.ge).mpr h, hz⟩

end HXEXAudit
end
