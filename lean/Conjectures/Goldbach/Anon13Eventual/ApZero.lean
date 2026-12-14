import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Goldbach.SkolemMahlerLech1953LinearRecurrenceZeroSet

/-!
SPDX-License-Identifier: Apache-2.0

A single integer multiple of the tuple of bases is integral. Its monic
polynomial gives a recurrence whose values lie in a finite free subgroup
of the complex numbers. Applying the integer zero-set theorem to every
coordinate at once leaves only arithmetic progressions to rule out.
-/

namespace AP
open Finset Filter Polynomial

private theorem tuple_algebraic {ι : Type} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) : IsAlgebraic ℤ z := by
  have h : ∀ i, IsAlgebraic ℤ (z i) :=
    fun i => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hz i)
  choose P hP hroot using h
  refine ⟨∏ i, P i, prod_ne_zero_iff.mpr fun i _ => hP i, ?_⟩
  funext i
  let π := Pi.evalAlgHom ℤ (fun _ : ι => ℂ) i
  change π (aeval z (∏ j, P j)) = 0
  rw [← aeval_algHom_apply, map_prod]
  exact prod_eq_zero (mem_univ i) (hroot i)

private theorem power_rec {ι : Type} [Fintype ι] [Nonempty ι] (a w : ι → ℂ)
    (hw : IsIntegral ℤ w) :
    ∃ (k : ℕ) (c : Fin k → ℤ), 1 ≤ k ∧ ∀ n : ℕ,
      powerSum a w (n+k) = ∑ j, c j • powerSum a w (n+j.val) := by
  let p := minpoly ℤ w
  have hp : p.Monic := minpoly.monic hw
  refine ⟨p.natDegree, (fun j => -p.coeff j.val), minpoly.natDegree_pos hw, ?_⟩
  have hpow : w ^ p.natDegree = ∑ j : Fin p.natDegree, (-p.coeff j.val) • w ^ j.val := by
    have hv : aeval w p = 0 := minpoly.aeval ℤ w
    rw [aeval_eq_sum_range, sum_range_succ, hp.coeff_natDegree, one_smul,
      ← Fin.sum_univ_eq_sum_range] at hv
    simp only [neg_smul, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hv)
  intro n
  unfold powerSum
  simp_rw [smul_sum]
  rw [sum_comm (s := (univ : Finset (Fin p.natDegree)))]
  refine sum_congr rfl fun i _ => ?_
  have hi := congrFun hpow i
  simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply] at hi
  rw [pow_add, hi]
  simp only [mul_sum, pow_add, mul_smul_comm]

private theorem zero_step_int {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℤ)
    (u : ℕ → ℤ) (hr : ∀ n, u (n+k) = ∑ j, c j * u (n + j.val)) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, u n = 0 → ∀ r : ℕ, u (n + M*r) = 0 := by
  obtain ⟨F, n₀, M, R, hM, _, hZ⟩ :=
    Conjectures.Goldbach.SkolemMahlerLech1953LinearRecurrenceZeroSet k c u hk hr
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_gt_atTop (F.sup id)] with n hn hu r
  have hF : n ∉ F := fun h => (not_le_of_gt hn) (le_sup (f := id) h)
  obtain ⟨h₀, hm⟩ := ((hZ n).mp hu).resolve_left hF
  exact (hZ _).mpr (Or.inr ⟨h₀.trans (Nat.le_add_right _ _), by
    rwa [Nat.add_mul_mod_self_left]⟩)

private theorem zero_step_module {V : Type} [AddCommGroup V] [Module ℤ V]
    [Module.Finite ℤ V] [Module.Free ℤ V] {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℤ)
    (u : ℕ → V) (hr : ∀ n, u (n+k) = ∑ j, c j • u (n+j.val)) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, u n = 0 → ∀ r : ℕ, u (n + M*r) = 0 := by
  classical
  let b := Module.Free.chooseBasis ℤ V
  have hcoord (i : Module.Free.ChooseBasisIndex ℤ V) :=
    zero_step_int hk c (fun n => b.coord i (u n)) (by
      intro n
      rw [hr, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id])
  choose m hm h using hcoord
  refine ⟨∏ i, m i, prod_pos fun i _ => hm i, ?_⟩
  filter_upwards [(eventually_all_finset univ).mpr (fun i _ => h i)] with n hn hu r
  apply b.ext_elem
  intro i
  change b.coord i _ = b.coord i 0
  rw [map_zero]
  obtain ⟨s, hs⟩ := dvd_prod_of_mem m (mem_univ i)
  rw [hs, mul_assoc]
  exact hn i (mem_univ i) (by rw [hu,map_zero]) (s*r)

private theorem zero_step_complex {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℤ)
    (u : ℕ → ℂ) (hr : ∀ n, u (n+k) = ∑ j, c j • u (n+j.val)) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, u n = 0 → ∀ r : ℕ, u (n + M*r) = 0 := by
  let S := Set.range (fun j : Fin k => u j.val)
  let V := Submodule.span ℤ S
  have : Module.Finite ℤ V := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have hu (n : ℕ) : u n ∈ V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < k
      · exact Submodule.subset_span (s := S) ⟨⟨n, hn⟩, rfl⟩
      rw [← Nat.sub_add_cancel (le_of_not_gt hn), hr]
      refine V.sum_mem fun j _ => V.smul_mem _ (ih _ ?_)
      omega
  let v (n : ℕ) : V := ⟨u n, hu n⟩
  have hv (n : ℕ) : v (n+k) = ∑ j, c j • v (n+j.val) := by
    apply V.subtype_injective
    rw [map_sum]
    simp only [map_zsmul, Submodule.subtype_apply, v, hr n]
  obtain ⟨M, hM, h⟩ := zero_step_module hk c v hv
  refine ⟨M, hM, ?_⟩
  filter_upwards [h] with n hn hx r
  exact congrArg Subtype.val (hn (Subtype.ext hx) r)

private theorem no_vanishing_progression {ι : Type} [Fintype ι] [Nonempty ι]
    (a z : ι → ℂ) (hs : Sep z) (ha : ∀ i, a i ≠ 0) {M : ℕ} (hM : 0 < M)
    (n : ℕ) (h : ∀ r : ℕ, powerSum a z (n + M*r) = 0) : False := by
  let e := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℂ := fun i => z (e i) ^ M
  let v : Fin (Fintype.card ι) → ℂ := fun i => a (e i) * z (e i) ^ n
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hs.2 _ _ (e.injective.ne hne) M hM hij
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro r
    rw [← h r.val]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp only [v, f, pow_add, pow_mul, mul_assoc]
  let i := e.symm (Classical.arbitrary ι)
  exact (mul_ne_zero (ha (e i)) (pow_ne_zero n (hs.1 (e i)))) (congrFun hv i)

theorem nonzero_tail {ι : Type} [Fintype ι] [Nonempty ι] (a z : ι → ℂ)
    (hs : Sep z) (ha : ∀ i, a i ≠ 0) (hz : ∀ i, IsAlgebraic ℚ (z i)) :
    ∀ᶠ n : ℕ in atTop, powerSum a z n ≠ 0 := by
  obtain ⟨d, hd, hw⟩ := (tuple_algebraic z hz).exists_integral_multiple
  have hzero (n : ℕ) : powerSum a (d • z) n = 0 ↔ powerSum a z n = 0 := by
    have he : powerSum a (d • z) n = (d:ℂ)^n * powerSum a z n := by
      unfold powerSum
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, zsmul_eq_mul, mul_pow, mul_left_comm]
    rw [he, mul_eq_zero, or_iff_right (pow_ne_zero n (Int.cast_ne_zero.mpr hd))]
  obtain ⟨k, c, hk, hr⟩ := power_rec a (d • z) hw
  obtain ⟨M, hM, h⟩ := zero_step_complex hk c _ hr
  filter_upwards [h] with n hn hz'
  exact no_vanishing_progression a z hs ha hM n fun r => (hzero _).mp (hn ((hzero n).mpr hz') r)

end AP
