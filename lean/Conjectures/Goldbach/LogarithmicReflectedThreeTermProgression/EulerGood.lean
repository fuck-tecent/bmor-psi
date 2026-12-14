import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Global
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Euler

/-! Large-prime divisors of signed offsets and the correlation Euler product. -/
noncomputable section
namespace ShortAP
open Finset Filter

def EulerGood (X : ℕ) (δ : ℝ) (v : ℤ) : Prop :=
  v ≠ 0 ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ D X < p ∧ p ∣ v.natAbs) →
    (∑ p ∈ S, 1 / ((p:ℝ)-1)) ≤ δ

theorem EulerGood.neg {X : ℕ} {δ : ℝ} {v : ℤ} (h : EulerGood X δ v) :
    EulerGood X δ (-v) :=
  ⟨neg_ne_zero.mpr h.1, by simpa only [Int.natAbs_neg] using h.2⟩

theorem EulerGood.mono {X : ℕ} {δ ε : ℝ} {v : ℤ} (h : EulerGood X δ v) (he : δ ≤ ε) :
    EulerGood X ε v :=
  ⟨h.1, fun S hs => (h.2 S hs).trans he⟩

theorem EulerGood.mul {X : ℕ} {δ ε : ℝ} {v w : ℤ} (h : EulerGood X δ v) (g : EulerGood X ε w) :
    EulerGood X (δ+ε) (v*w) := by
  refine ⟨mul_ne_zero h.1 g.1, fun S hs => ?_⟩
  rw [← sum_filter_add_sum_filter_not S (fun p => p ∣ v.natAbs)]
  refine add_le_add (h.2 _ ?_) (g.2 _ ?_)
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1, (hs p hp).2.1, hd⟩
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,hD,hpw⟩ := hs p hp
    rw [Int.natAbs_mul] at hpw
    exact ⟨hpr, hD, (hpr.dvd_mul.mp hpw).resolve_left hd⟩

theorem EulerGood.prod {ι : Type*} {X : ℕ} {δ : ℝ} {s : Finset ι} {f : ι → ℤ}
    (hs : ∀ i ∈ s, EulerGood X δ (f i)) :
    EulerGood X (s.card * δ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, Nat.cast_zero, zero_mul, prod_empty]
    refine ⟨one_ne_zero, fun S hS => ?_⟩
    have hempty : S = ∅ := eq_empty_of_forall_notMem fun p hp =>
      (hS p hp).1.not_dvd_one (hS p hp).2.2
    simp [hempty]
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (hs i (mem_insert_self ..)).mul (ih fun j hj => hs j (mem_insert_of_mem hj))

theorem euler_L_top : Tendsto L atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n)] with X hX
  exact Nat.le_log_of_pow_le (by decide) hX

theorem eventually_eulerGood_short (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ L X ^ C → EulerGood X δ v := by
  filter_upwards [euler_L_top.eventually (FixedCluster.prime_divisor_tail C hδ)] with X hX
  exact fun v hv h => ⟨hv, hX _ (Int.natAbs_ne_zero.mpr hv) h⟩

private theorem good_exp {X M : ℕ} {C δ : ℝ} {v : ℤ} (hC : 0 ≤ C) (hD : 0 < D X)
    (hv : EulerGood X δ v) :
    FixedCluster.corrEuler (D X) M v.natAbs C ≤ Real.exp (C * (2 / (D X : ℝ) + δ)) := by
  let S := (Nat.primesLE M).filter (D X < ·)
  have hd := hv.2 (S.filter (· ∣ v.natAbs)) fun p hp => by
    obtain ⟨hp, hpv⟩ := mem_filter.mp hp
    obtain ⟨hp, hpD⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp).2, hpD, hpv⟩
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add (FixedCluster.euler_square_tail hD M) hd) hC))
  rw [sum_filter (fun p => p ∣ v.natAbs), ← sum_add_distrib, mul_sum, Real.exp_sum]
  unfold FixedCluster.corrEuler
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    have hpos : 0 < (p:ℝ) - 1 := by linarith
    split_ifs <;> positivity
  · intro p _
    refine le_trans ?_ (Real.add_one_le_exp _)
    split_ifs <;> apply le_of_eq <;> ring

theorem corrEuler_good {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ (M : ℕ) (v : ℤ), EulerGood X δ v →
      FixedCluster.corrEuler (D X) M v.natAbs C ≤ 1+ε := by
  let δ := Real.log (1 + ε) / (2 * (C + 1))
  have hδ : 0 < δ := div_pos (Real.log_pos (by linarith)) (by positivity)
  have ht : Tendsto D atTop atTop := FixedCluster.cut_tendsto.comp euler_L_top
  have htr : Tendsto (fun X => (D X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  refine ⟨δ,hδ, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    htr.eventually (eventually_ge_atTop (2/δ))] with X hD ht
  intro M v hv
  have hdiv : 2 / (D X : ℝ) ≤ δ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hD), mul_comm]
    exact (div_le_iff₀ hδ).mp ht
  refine (good_exp hC hD hv).trans ?_
  apply (Real.exp_le_exp.mpr ?_).trans (Real.exp_log (by linarith : 0 < 1 + ε)).le
  have heq : δ * (2 * (C + 1)) = Real.log (1 + ε) := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hdiv hC]

theorem corrEuler_good_roots {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ {ι : Type} [Fintype ι],
      Fintype.card ι ≤ 32 → ∀ r : ι → ℤ,
      (∀ i j, i ≠ j → EulerGood X δ (r i - r j)) → ∀ M : ℕ, ∃ V : ℕ,
        (∀ i j, i ≠ j → (r i - r j).natAbs ∣ V) ∧
        FixedCluster.corrEuler (D X) M V H ≤ 1 + ε := by
  classical
  obtain ⟨δ,hδ,h⟩ := corrEuler_good hH.le hε
  refine ⟨δ/1024, by positivity, ?_⟩
  filter_upwards [h] with X hh
  intro ι _ hk r hr M
  let s := (univ : Finset (ι × ι)).filter fun ij => ij.1 ≠ ij.2
  let f : ι × ι → ℤ := fun ij => r ij.1 - r ij.2
  have hs : s.card ≤ 1024 := by
    apply (card_filter_le _ _).trans
    rw [card_univ, Fintype.card_prod]
    exact Nat.mul_le_mul hk hk
  have hgood : EulerGood X δ (∏ ij ∈ s, f ij) := by
    refine (EulerGood.prod (X := X) (δ := δ/1024)
      (fun ij hij => hr ij.1 ij.2 (mem_filter.mp hij).2)).mono ?_
    have hs' : (s.card:ℝ) ≤ 1024 := by exact_mod_cast hs
    nlinarith
  refine ⟨_, ?_, hh M _ hgood⟩
  exact fun i j hij => Int.natAbs_dvd_natAbs.mpr
    (dvd_prod_of_mem f (show (i,j) ∈ s from mem_filter.mpr ⟨mem_univ _, hij⟩))

end ShortAP
