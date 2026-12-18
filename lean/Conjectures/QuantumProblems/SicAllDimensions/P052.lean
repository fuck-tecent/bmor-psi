import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

namespace SIC.LiesOverCompat
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {v : NumberField.InfinitePlace K} {w : NumberField.InfinitePlace L} [w.LiesOver v]
noncomputable abbrev completionMap : v.Completion →+* w.Completion :=
  AbsoluteValue.Completion.map v.1 w.1
theorem continuous_completionMap : Continuous (completionMap (v := v) (w := w)) :=
  AbsoluteValue.Completion.continuous_map v.1 w.1
noncomputable scoped instance instAlgebraCompletion : Algebra v.Completion w.Completion :=
  AbsoluteValue.Completion.algebraOfLiesOver v.1 w.1
scoped instance instIsScalarTowerCompletion : IsScalarTower K v.Completion w.Completion :=
  inferInstanceAs <| letI := AbsoluteValue.Completion.algebraOfLiesOver v.1 w.1
    IsScalarTower K v.Completion w.Completion
scoped instance instContinuousSMulCompletion : ContinuousSMul v.Completion w.Completion :=
  inferInstanceAs <| letI := AbsoluteValue.Completion.algebraOfLiesOver v.1 w.1
    ContinuousSMul v.Completion w.Completion
end SIC.LiesOverCompat

section
namespace SIC
open Finset
private theorem four_not_dvd_one_add_sq (y : ℕ) : ¬ 4 ∣ 1 + y ^ 2 := by
  intro hd
  have hz : ∀ z : ZMod 4, 1 + z ^ 2 ≠ 0 := by decide
  apply hz (y : ZMod 4)
  simpa using (ZMod.natCast_eq_zero_iff (1 + y ^ 2) 4).mpr hd
private theorem geom_sum_mul_sub_one (q x : ℕ) (hx : 1 ≤ x) :
    (∑ i ∈ range q, x ^ i) * (x - 1) + 1 = x ^ q := by
  simpa [Nat.sub_add_cancel hx] using geom_sum_mul_add (x - 1) q
private theorem prime_dvd_geom_sum_imp_dvd_sub_one (q x : ℕ) (hq : q.Prime) (hx : 1 < x)
    (ht : q ∣ ∑ i ∈ range q, x ^ i) : q ∣ x - 1 := by
  have hgeom := geom_sum_mul_sub_one q x hx.le
  have ht0 : ((∑ i ∈ range q, x ^ i : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ht
  have hcast : (x : ZMod q) ^ q = 1 := by
    have h := congrArg (fun z : ℕ => (z : ZMod q)) hgeom
    simpa [ht0] using h.symm
  have hx1 : (x : ZMod q) = 1 := by
    simpa only [@ZMod.pow_card q ⟨hq⟩] using hcast
  have hsub : ((x - 1 : ℕ) : ZMod q) = 0 := by
    have h : x - 1 + 1 = x := Nat.sub_add_cancel hx.le
    have h' := congrArg (fun z : ℕ => (z : ZMod q)) h
    simp only [Nat.cast_add, Nat.cast_one, hx1] at h'
    simpa only [add_eq_right] using h'
  exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
private theorem prime_sq_not_dvd_geom_sum_of_dvd_sub_one (q x : ℕ) (hq : q.Prime)
    (hqodd : Odd q) (hx : 1 ≤ x) (hqx : q ∣ x - 1) :
    ¬ q ^ 2 ∣ ∑ i ∈ range q, x ^ i := by
  have hqxZ : (q : ℤ) ∣ (x : ℤ) - 1 := by
    have hsub : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [← hsub]
    exact_mod_cast hqx
  have hnxZ : ¬ (q : ℤ) ∣ (x : ℤ) := by
    intro hd
    have h1 : (q : ℤ) ∣ (1 : ℤ) := by
      have h := dvd_sub hd hqxZ
      simpa using h
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hem := emultiplicity_geom_sum₂_eq_one (p := q) (x := (x : ℤ)) (y := 1)
    (Nat.prime_iff_prime_int.mp hq) hqodd hqxZ hnxZ
  have hm : emultiplicity (q : ℤ) (∑ i ∈ range q, (x : ℤ) ^ i) = 1 := by
    simpa using hem
  have hnot := (emultiplicity_eq_coe.mp hm).2
  intro hq2
  apply hnot
  simpa using (show (q : ℤ) ^ 2 ∣ (∑ i ∈ range q, (x : ℤ) ^ i) by
    exact_mod_cast hq2)
private theorem prime_sq_not_dvd_geom_sum (q y : ℕ) (hq : q.Prime) (hy : 1 < y) :
    ¬ q ^ 2 ∣ ∑ i ∈ range q, (y ^ q) ^ i := by
  by_cases hq2 : q = 2
  · subst q
    simpa [Finset.sum_range_succ, add_comm] using four_not_dvd_one_add_sq y
  · have hx : 1 < y ^ q := one_lt_pow₀ hy hq.ne_zero
    by_cases hqt : q ∣ ∑ i ∈ range q, (y ^ q) ^ i
    · exact prime_sq_not_dvd_geom_sum_of_dvd_sub_one q (y ^ q) hq
        (hq.odd_of_ne_two hq2) hx.le
        (prime_dvd_geom_sum_imp_dvd_sub_one q (y ^ q) hq hx hqt)
    · intro hq2t
      exact hqt ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2t)
private theorem prime_lt_geom_sum (q x : ℕ) (hq : q.Prime) (hx : 1 < x) :
    q < ∑ i ∈ range q, x ^ i := by
  have hsum := Finset.sum_lt_sum (s := range q)
    (f := fun _ : ℕ => (1 : ℕ)) (g := fun i => x ^ i)
    (by intro i hi; exact one_le_pow₀ (by omega : 1 ≤ x))
    ⟨1, mem_range.mpr hq.one_lt, by simpa using hx⟩
  simpa using hsum
private theorem prime_factor_ne_of_sq_not_dvd (q t : ℕ) (hq : q.Prime) (hgt : q < t)
    (hnot : ¬ q ^ 2 ∣ t) :
    ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ p ∣ t := by
  have ht0 : t ≠ 0 := by omega
  obtain ⟨e, b, hqb, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 q hq.ne_one
  have he : e ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ e := by omega
    apply hnot
    rw [heq]
    exact (pow_dvd_pow q h2).trans (dvd_mul_right _ _)
  have hb : b ≠ 1 := by
    intro hb1
    rcases e with _ | e
    · have ht : t = 1 := by simpa [hb1] using heq
      have := hq.one_lt
      omega
    rcases e with _ | e
    · have ht : t = q := by simpa [hb1] using heq
      omega
    · omega
  obtain ⟨p, hp, hpb⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hb
  refine ⟨p, hp, ?_, ?_⟩
  · intro h
    subst p
    exact hqb hpb
  · rw [heq]
    exact dvd_mul_of_dvd_right hpb _
private theorem prime_factor_geom_sum_not_dvd_sub_one (q x p : ℕ) (hq : q.Prime)
    (hp : p.Prime) (hx : 1 ≤ x) (hpq : p ≠ q)
    (hpt : p ∣ ∑ i ∈ range q, x ^ i) : ¬ p ∣ x - 1 := by
  intro hpx
  have hpxZ : (p : ℤ) ∣ (x : ℤ) - 1 := by
    have hsub : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
    rw [← hsub]
    exact_mod_cast hpx
  have hptZ : (p : ℤ) ∣ (∑ i ∈ range q, (x : ℤ) ^ i) := by
    exact_mod_cast hpt
  have hpd : (p : ℤ) ∣ (q : ℤ) := by
    have h := (dvd_geom_sum₂_iff_of_dvd_sub (n := q) (x := (x : ℤ)) (y := 1)
      (p := (p : ℤ)) hpxZ).mp (by simpa using hptZ)
    simpa using h
  have hpqd : p ∣ q := Int.natCast_dvd_natCast.mp hpd
  exact hpq ((hq.eq_one_or_self_of_dvd p hpqd).resolve_left hp.ne_one)
theorem exists_prime_orderOf_eq_pow {q r a : ℕ} (hq : q.Prime) (hr : 1 < r) (ha : 1 < a) :
    ∃ p : ℕ, p.Prime ∧ orderOf (a : ZMod p) = q ^ r := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 2 := ⟨r - 2, by omega⟩
  let y := a ^ (q ^ k)
  let x := a ^ (q ^ (k + 1))
  have hy : 1 < y := one_lt_pow₀ ha (pow_ne_zero k hq.ne_zero)
  have hxy : x = y ^ q := by simp [x, y, pow_succ, pow_mul]
  have hx : 1 < x := by rw [hxy]; exact one_lt_pow₀ hy hq.ne_zero
  let t := ∑ i ∈ range q, x ^ i
  have htgt : q < t := prime_lt_geom_sum q x hq hx
  have htno : ¬ q ^ 2 ∣ t := by
    simpa [t, hxy] using prime_sq_not_dvd_geom_sum q y hq hy
  obtain ⟨p, hp, hpq, hpt⟩ := prime_factor_ne_of_sq_not_dvd q t hq htgt htno
  have hpx : ¬ p ∣ x - 1 := prime_factor_geom_sum_not_dvd_sub_one q x p hq hp hx.le hpq hpt
  have hgeom : t * (x - 1) + 1 = x ^ q := geom_sum_mul_sub_one q x hx.le
  have hfinx : (x : ZMod p) ^ q = 1 := by
    have ht0 : (t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpt
    have h := congrArg (fun z : ℕ => (z : ZMod p)) hgeom
    simpa [ht0] using h.symm
  have hnotx : (x : ZMod p) ≠ 1 := by
    intro h
    have hcast : ((x - 1 : ℕ) : ZMod p) + 1 = (x : ZMod p) := by
      simpa using congrArg (fun z : ℕ => (z : ZMod p)) (Nat.sub_add_cancel hx.le)
    have hzero : ((x - 1 : ℕ) : ZMod p) = 0 := by
      simpa only [h, add_eq_right] using hcast
    exact hpx ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  have hxcast : (x : ZMod p) = (a : ZMod p) ^ q ^ (k + 1) := by simp [x]
  have hnot : (a : ZMod p) ^ q ^ (k + 1) ≠ 1 := by rwa [← hxcast]
  have hfin : (a : ZMod p) ^ q ^ (k + 1 + 1) = 1 := by
    simpa [hxcast, pow_succ, pow_mul] using hfinx
  exact ⟨p, hp, by simpa only [← Nat.add_assoc, one_add_one_eq_two] using
    (orderOf_eq_prime_pow (hp := ⟨hq⟩) hnot hfin)⟩
theorem exists_prime_pow_dvd_orderOf {q a : ℕ} (hq : q.Prime) (r : ℕ) (ha : 1 < a) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ a.Coprime p ∧ q ^ r ∣ orderOf (a : ZMod p) := by
  obtain ⟨p, hp, horder⟩ := exists_prime_orderOf_eq_pow hq
    (r := r + N + 2) (by omega) ha
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlarge : N < q ^ (r + N + 2) := by
    have h := Nat.lt_two_pow_self (n := N + 1)
    have hqpow := Nat.pow_le_pow_left hq.two_le (N + 1)
    have hexp : N + 1 ≤ r + N + 2 := by omega
    exact lt_of_lt_of_le (by omega : N < 2 ^ (N + 1))
      (hqpow.trans (Nat.pow_le_pow_right hq.pos hexp))
  have hcop : a.Coprime p :=
    (ZMod.isUnit_iff_coprime a p).mp
      ((orderOf_pos_iff.mp (by rw [horder]; exact pow_pos hq.pos _)).isUnit)
  refine ⟨p, hp, ?_, hcop, ?_⟩
  · have hbound : orderOf (a : ZMod p) ≤ p := by
      simpa [ZMod.card] using (orderOf_le_card_univ (x := (a : ZMod p)))
    exact lt_of_lt_of_le hlarge (horder ▸ hbound)
  · rw [horder]
    exact pow_dvd_pow q (by omega)
private theorem orderOf_natCast_dvd_of_dvd {d m a : ℕ} (h : d ∣ m) :
    orderOf (a : ZMod d) ∣ orderOf (a : ZMod m) := by
  simpa using orderOf_map_dvd (ZMod.castHom h (ZMod d)).toMonoidHom (a : ZMod m)
theorem exists_coprime_dvd_orderOf {n a N : ℕ} (hn : 0 < n) (ha : 1 < a) (hN : N ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d.Coprime N ∧ a.Coprime d ∧ n ∣ orderOf (a : ZMod d) := by
  suffices H : ∀ k : ℕ, 0 < k → ∀ M : ℕ, M ≠ 0 →
      ∃ d : ℕ, 0 < d ∧ d.Coprime M ∧ a.Coprime d ∧ k ∣ orderOf (a : ZMod d) from
    H n hn N hN
  intro k
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero =>
      intro hk
      omega
  | one =>
      intro hk M hM
      exact ⟨1, by omega, by simp, by simp, one_dvd _⟩
  | prime_pow p e hp he =>
      intro hk M hM
      obtain ⟨d, hd, hlarge, had, horder⟩ := exists_prime_pow_dvd_orderOf hp e ha M
      refine ⟨d, hd.pos, ?_, had, horder⟩
      exact (hd.coprime_iff_not_dvd).mpr (by
        intro h
        exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h)) hlarge)
  | coprime k l hk hl hkl ihk ihl =>
      intro hprod M hM
      obtain ⟨d, hd, hdM, had, hod⟩ := ihk (by omega) M hM
      obtain ⟨e, he, heMd, hae, hoe⟩ := ihl (by omega) (M * d)
        (mul_ne_zero hM (by omega))
      have heM : e.Coprime M := heMd.of_dvd_right (dvd_mul_right M d)
      have hed : e.Coprime d := heMd.of_dvd_right (dvd_mul_left d M)
      refine ⟨d * e, by positivity, hdM.mul_left heM, had.mul_right hae, ?_⟩
      apply hkl.mul_dvd_of_dvd_of_dvd
      · exact hod.trans (orderOf_natCast_dvd_of_dvd (d := d) (m := d * e)
          (dvd_mul_right d e))
      · exact hoe.trans (orderOf_natCast_dvd_of_dvd (d := e) (m := d * e)
          (dvd_mul_left e d))
def IsIndependentResidue {M : ℕ} (n a : ℕ) (t : (ZMod M)ˣ) : Prop :=
  ∀ u : (ZMod M)ˣ, (u : ZMod M) = a → ∀ i j : ℤ, u ^ i * t ^ j = 1 →
    (n : ℤ) ∣ i ∧ (n : ℤ) ∣ j
private def crtUnits {d e : ℕ} (h : d.Coprime e) :
    (ZMod d)ˣ × (ZMod e)ˣ ≃* (ZMod (d * e))ˣ :=
  ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits).symm
private theorem crtUnits_left {d e : ℕ} (h : d.Coprime e)
    (u : (ZMod d)ˣ) (v : (ZMod e)ˣ) :
    ZMod.unitsMap (dvd_mul_right d e) (crtUnits h (u, v)) = u := by
  apply Units.ext
  change (ZMod.castHom (dvd_mul_right d e) (ZMod d))
    ((crtUnits h (u, v) : (ZMod (d * e))ˣ) : ZMod (d * e)) = (u : ZMod d)
  have hh := (ZMod.chineseRemainder h).apply_symm_apply ((u : ZMod d), (v : ZMod e))
  change (((ZMod.chineseRemainder h).symm ((u : ZMod d), (v : ZMod e))).cast : ZMod d) = u
  simpa [ZMod.chineseRemainder] using congrArg Prod.fst hh
private theorem crtUnits_right {d e : ℕ} (h : d.Coprime e)
    (u : (ZMod d)ˣ) (v : (ZMod e)ˣ) :
    ZMod.unitsMap (dvd_mul_left e d) (crtUnits h (u, v)) = v := by
  apply Units.ext
  change (ZMod.castHom (dvd_mul_left e d) (ZMod e))
    ((crtUnits h (u, v) : (ZMod (d * e))ˣ) : ZMod (d * e)) = (v : ZMod e)
  have hh := (ZMod.chineseRemainder h).apply_symm_apply ((u : ZMod d), (v : ZMod e))
  change (((ZMod.chineseRemainder h).symm ((u : ZMod d), (v : ZMod e))).cast : ZMod e) = v
  simpa [ZMod.chineseRemainder] using congrArg Prod.snd hh
theorem exists_isIndependentResidue {n a N : ℕ} (hn : 0 < n) (ha : 1 < a) (hN : N ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime N ∧ ∃ t : (ZMod m)ˣ, IsIndependentResidue n a t := by
  obtain ⟨d, hd, hdN, had, hdo⟩ := exists_coprime_dvd_orderOf hn ha hN
  obtain ⟨e, he, heNd, hae, heo⟩ := exists_coprime_dvd_orderOf hn ha
    (mul_ne_zero hN (by omega : d ≠ 0)) (N := N * d)
  have hde : d.Coprime e := (heNd.of_dvd_right (dvd_mul_left d N)).symm
  let ue : (ZMod e)ˣ := ZMod.unitOfCoprime a hae
  let t : (ZMod (d * e))ˣ := crtUnits hde (1, ue)
  refine ⟨d * e, by positivity, hdN.mul_left
    (heNd.of_dvd_right (dvd_mul_right N d)), t, ?_⟩
  intro u hu i j hrel
  let ud : (ZMod d)ˣ := ZMod.unitOfCoprime a had
  have hud : ZMod.unitsMap (dvd_mul_right d e) u = ud := by
    apply Units.ext
    change (ZMod.castHom (dvd_mul_right d e) (ZMod d)) (u : ZMod (d * e)) =
      (ud : ZMod d)
    rw [hu]
    simp [ud]
  have hue : ZMod.unitsMap (dvd_mul_left e d) u = ue := by
    apply Units.ext
    change (ZMod.castHom (dvd_mul_left e d) (ZMod e)) (u : ZMod (d * e)) =
      (ue : ZMod e)
    rw [hu]
    simp [ue]
  have hdi : ud ^ i = 1 := by
    have h := congrArg (ZMod.unitsMap (dvd_mul_right d e)) hrel
    simpa [hud, t, crtUnits_left hde] using h
  have hei : ue ^ (i + j) = 1 := by
    have h := congrArg (ZMod.unitsMap (dvd_mul_left e d)) hrel
    simpa [hue, t, crtUnits_right hde, zpow_add] using h
  have hudo : n ∣ orderOf ud := by
    rw [← orderOf_units]
    simpa [ud] using hdo
  have hueo : n ∣ orderOf ue := by
    rw [← orderOf_units]
    simpa [ue] using heo
  have hudoZ : (n : ℤ) ∣ (orderOf ud : ℤ) := by exact_mod_cast hudo
  have hueoZ : (n : ℤ) ∣ (orderOf ue : ℤ) := by exact_mod_cast hueo
  have hni : (n : ℤ) ∣ i := hudoZ.trans ((orderOf_dvd_iff_zpow_eq_one).mpr hdi)
  have hnij : (n : ℤ) ∣ i + j := hueoZ.trans ((orderOf_dvd_iff_zpow_eq_one).mpr hei)
  exact ⟨hni, by simpa using dvd_sub hnij hni⟩
private theorem independent_of_unitsMap {d m n a : ℕ} (hd : d ∣ m)
    {t : (ZMod m)ˣ} (hind : IsIndependentResidue n a (ZMod.unitsMap hd t)) :
    IsIndependentResidue n a t := by
  intro u hu i j hrel
  apply hind (ZMod.unitsMap hd u)
  · change (ZMod.castHom hd (ZMod d)) (u : ZMod m) = (a : ZMod d)
    rw [hu]
    simp
  · simpa using congrArg (ZMod.unitsMap hd) hrel
theorem exists_isIndependentResidue_of_finset {ι : Type*} (T : Finset ι) {a : ι → ℕ}
    (ha : ∀ i ∈ T, 1 < a i) {n N : ℕ} (hn : 0 < n) (hN : N ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ M.Coprime N ∧ ∃ t : (ZMod M)ˣ, ∀ i ∈ T, IsIndependentResidue n (a i) t := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨1, by omega, by simp, 1, by simp⟩
  | @insert i S hi ih =>
      have haS : ∀ j ∈ S, 1 < a j := by
        intro j hj
        exact ha j (Finset.mem_insert_of_mem hj)
      obtain ⟨M, hM, hMN, t, ht⟩ := ih haS
      have hai : 1 < a i := ha i (Finset.mem_insert_self i S)
      obtain ⟨m, hm, hmNM, s, hs⟩ := exists_isIndependentResidue hn hai
        (mul_ne_zero hN (by omega : M ≠ 0)) (N := N * M)
      have hMm : M.Coprime m :=
        (hmNM.of_dvd_right (dvd_mul_left M N)).symm
      let t' : (ZMod (M * m))ˣ := crtUnits hMm (t, s)
      refine ⟨M * m, by positivity, hMN.mul_left
        (hmNM.of_dvd_right (dvd_mul_right N M)), t', ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hr : ZMod.unitsMap (dvd_mul_left m M) t' = s := crtUnits_right hMm t s
        exact independent_of_unitsMap (dvd_mul_left m M) (hr ▸ hs)
      · have hl : ZMod.unitsMap (dvd_mul_right M m) t' = t := crtUnits_left hMm t s
        exact independent_of_unitsMap (dvd_mul_right M m) (hl ▸ ht j hj)
end SIC
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
namespace FinitePlace
section Density
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
theorem funext_completion {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : v.adicCompletion K → F} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K (v.adicCompletion K) x) =
      g (algebraMap K (v.adicCompletion K) x)) : f = g := by
  apply (HeightOneSpectrum.denseRange_algebraMap K v).equalizer hf hg
  funext x
  exact h x
private theorem exists_global_integral_approx
    (v : HeightOneSpectrum (𝓞 K)) (x : K)
    (hx : ‖NumberField.FinitePlace.embedding v x‖ ≤ 1) :
    ∃ c : 𝓞 K,
      ‖NumberField.FinitePlace.embedding v (algebraMap (𝓞 K) K c - x)‖ <
        (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  have hv : v.valuation K x ≤ 1 := by
    rw [NumberField.FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def] at hx
    have hn : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
      (v.valuation K x)) ≤ 1 := by exact_mod_cast hx
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp hn
  let γ : (WithZero (Multiplicative ℤ))ˣ :=
    Units.mk0 (WithZero.exp (-(1 : ℤ))) WithZero.exp_ne_zero
  obtain ⟨c, hc⟩ := v.exists_valuation_sub_lt_of_integer hv γ
  refine ⟨c, ?_⟩
  rw [NumberField.FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)) hc
  have ht : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
    (WithZero.exp (-(1 : ℤ))) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v)
      WithZero.exp_ne_zero]
    change ((Ideal.absNorm v.asIdeal : NNReal) ^ (-(1 : ℤ)) : ℝ) = _
    simp
  rw [show (γ : WithZero (Multiplicative ℤ)) = WithZero.exp (-(1 : ℤ)) from rfl] at hmono
  exact ht ▸ (by exact_mod_cast hmono)
theorem exists_integral_approx
    (v : HeightOneSpectrum (𝓞 K)) {a : v.adicCompletion K} (ha : ‖a‖ ≤ 1) :
    ∃ c : 𝓞 K,
      ‖a - (algebraMap (𝓞 K) (v.adicCompletion K)) c‖ <
        (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  let t : ℝ := (Ideal.absNorm v.asIdeal : ℝ)⁻¹
  have ht0 : 0 < t := inv_pos.mpr (by
    exact_mod_cast (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)))
  have ht1 : t < 1 := by
    dsimp [t]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  obtain ⟨x : K, hx⟩ := (v.denseRange_algebraMap K).exists_dist_lt a ht0
  have hx' : ‖a - NumberField.FinitePlace.embedding v x‖ < t := by
    change ‖a - (algebraMap K (v.adicCompletion K)) x‖ < t
    simpa only [dist_eq_norm] using hx
  have hx1 : ‖NumberField.FinitePlace.embedding v x‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max a
      (-(a - NumberField.FinitePlace.embedding v x))
    have heq : a + -(a - NumberField.FinitePlace.embedding v x) =
        NumberField.FinitePlace.embedding v x := by abel
    rw [heq, norm_neg] at h
    exact h.trans (max_le ha (hx'.le.trans ht1.le))
  obtain ⟨c, hcx⟩ := exists_global_integral_approx v x hx1
  refine ⟨c, ?_⟩
  have hcmap : NumberField.FinitePlace.embedding v (algebraMap (𝓞 K) K c) =
      (algebraMap (𝓞 K) (v.adicCompletion K)) c :=
    (IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) c).symm
  have hxc : ‖NumberField.FinitePlace.embedding v x -
      algebraMap (𝓞 K) (v.adicCompletion K) c‖ < t := by
    rw [← hcmap]
    simpa only [map_sub, norm_sub_rev] using hcx
  simpa only [dist_eq_norm] using
    (IsUltrametricDist.dist_triangle_max a (NumberField.FinitePlace.embedding v x)
      (algebraMap (𝓞 K) (v.adicCompletion K) c)).trans_lt (max_lt hx' hxc)
end Density
end FinitePlace
namespace FinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
def completionMap : v.adicCompletion K →+* w.adicCompletion L := by
  exact
    ((HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
      (UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
        (v.uniformContinuous_algebraMap_liesOver K L w).continuous)).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom
theorem continuous_completionMap : Continuous (completionMap v w) := by
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v)
theorem completionMap_coe (x : WithVal (v.valuation K)) :
    completionMap v w (x : v.adicCompletion K) =
      ((algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)) x :
        WithVal (w.valuation L)) : w.adicCompletion L) := by
  apply HeightOneSpectrum.adicCompletion.ext
  exact UniformSpace.Completion.mapRingHom_coe _ x
theorem completionMap_algebraMap (x : K) :
    completionMap v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  change completionMap v w (x : v.adicCompletion K) =
    (algebraMap K L x : w.adicCompletion L)
  rw [show (x : v.adicCompletion K) = ((WithVal.toVal (v.valuation K) x :
    WithVal (v.valuation K)) : v.adicCompletion K) from rfl, completionMap_coe]
  rfl
theorem completionMap_norm (x : v.adicCompletion K) :
    ‖completionMap v w x‖ =
      ‖x‖ ^ (w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
        w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)) := by
  let e := w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
    w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)
  have heq :
      (fun y : v.adicCompletion K ↦ ‖completionMap v w y‖) =
      (fun y : v.adicCompletion K ↦ ‖y‖ ^ e) := by
    apply SIC.FinitePlace.funext_completion v
    · exact continuous_norm.comp (continuous_completionMap v w)
    · exact continuous_norm.pow e
    · intro a
      rw [completionMap_algebraMap]
      exact NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
        (K := K) (L := L) v w a
  exact congrFun heq x
theorem units_map_completionMap_mem_iff {x : (v.adicCompletion K)ˣ} :
    Units.map (completionMap v w : v.adicCompletion K →* w.adicCompletion L) x ∈
        (Submonoid.ofClass (w.adicCompletionIntegers L)).units ↔
      x ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  constructor
  · intro hx
    have hnorm : ‖((Units.map (completionMap v w :
        v.adicCompletion K →* w.adicCompletion L) x : (w.adicCompletion L)ˣ) :
        w.adicCompletion L)‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hx)
    have he : 0 < w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) :=
      mul_pos (w.asIdeal.ramificationIdx_pos _) (w.asIdeal.inertiaDeg_pos _)
    have hpow : ‖(x : v.adicCompletion K)‖ ^
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) = 1 := by
      rw [← completionMap_norm v w]
      exact hnorm
    apply HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
    exact Valued.toNormedField.norm_eq_one_iff.mp
      ((pow_eq_one_iff_of_nonneg (norm_nonneg (x : v.adicCompletion K)) he.ne').mp hpow)
  · intro hx
    have hnorm : ‖(x : v.adicCompletion K)‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hx)
    have hnorm' : ‖((Units.map (completionMap v w) x : (w.adicCompletion L)ˣ) :
        w.adicCompletion L)‖ = 1 := by
      change ‖completionMap v w (x : v.adicCompletion K)‖ = 1
      rw [completionMap_norm, hnorm, one_pow]
    exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
      (Valued.toNormedField.norm_eq_one_iff.mp hnorm')
noncomputable scoped instance instAlgebraAdicCompletion :
    Algebra (v.adicCompletion K) (w.adicCompletion L) := by
  exact (completionMap v w).toAlgebra
scoped instance instIsScalarTowerAdicCompletion :
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  symm
  exact completionMap_algebraMap v w x
scoped instance instContinuousSMulAdicCompletion :
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) := by
  constructor
  exact (continuous_completionMap v w).comp continuous_fst |>.mul continuous_snd
instance instCharZeroAdicCompletion
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
noncomputable instance instNontriviallyNormedFieldAdicCompletion
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    NontriviallyNormedField (v.adicCompletion K) := by
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨x, hx⟩ := Submodule.nonzero_mem_of_bot_lt
    (bot_lt_iff_ne_bot.mpr v.ne_bot)
  refine ⟨NumberField.FinitePlace.embedding v (algebraMap (RingOfIntegers K) K x), ?_, ?_⟩
  · intro hzero
    apply hx
    apply Subtype.ext
    apply IsFractionRing.injective (RingOfIntegers K) K
    apply (NumberField.FinitePlace.embedding v).injective
    simpa using hzero
  · exact ne_of_lt ((NumberField.FinitePlace.norm_lt_one_iff_mem K v x).2 x.property)
variable {M : Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M]
  (u : HeightOneSpectrum (𝓞 M)) [u.asIdeal.LiesOver w.asIdeal]
theorem completionMap_trans :
    letI : u.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
    (completionMap (K := L) (L := M) w u).comp
        (completionMap (K := K) (L := L) v w) =
      completionMap (K := K) (L := M) v u := by
  let _ : u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  apply RingHom.ext
  intro x
  have heq :
      (fun y ↦ completionMap (K := L) (L := M) w u
        (completionMap (K := K) (L := L) v w y)) =
      (fun y ↦ completionMap (K := K) (L := M) v u y) := by
    apply funext_completion v
    · exact (continuous_completionMap w u).comp (continuous_completionMap v w)
    · exact continuous_completionMap v u
    · intro a
      rw [completionMap_algebraMap, completionMap_algebraMap,
        completionMap_algebraMap, IsScalarTower.algebraMap_apply K L M]
  exact congrFun heq x
scoped instance instIsScalarTowerAdicCompletionTower :
    letI : u.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
    IsScalarTower (v.adicCompletion K) (w.adicCompletion L) (u.adicCompletion M) := by
  let _ : u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact congrFun (congrArg DFunLike.coe (completionMap_trans v w u)).symm x
end FinitePlace
namespace FinitePlace
variable (K : Type*) [Field K] [NumberField K]
instance instProperSpaceAdicCompletion (w : HeightOneSpectrum (𝓞 K)) :
    ProperSpace (w.adicCompletion K) := by
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  let _ : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under w.asIdeal
  let _ : LocallyCompactSpace (v.adicCompletion ℚ) := by
    let : Algebra ℚ (v.adicCompletion ℚ) :=
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph
      |>.locallyCompactSpace_iff.mpr inferInstance
  let _ : LocallyCompactSpace (w.adicCompletion K) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete
      (v.adicCompletion ℚ) (w.adicCompletion K)
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
end FinitePlace
namespace InfinitePlace
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped SIC.LiesOverCompat
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [w.LiesOver v]
omit [NumberField K] [NumberField L] in
instance instIsScalarTowerCompletion : IsScalarTower K L w.Completion :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
omit [NumberField K] in
theorem funext_completion {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : v.Completion → F} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K v.Completion x) = g (algebraMap K v.Completion x)) :
    f = g := by
  apply (AbsoluteValue.Completion.denseRange_coe v.1).equalizer hf hg
  funext x
  exact h x.ofAbs
omit [NumberField K] [NumberField L] in
theorem completionMap_isometry :
    Isometry (SIC.LiesOverCompat.completionMap (v := v) (w := w)) := by
  exact AbsoluteValue.Completion.isometry_map v.1 w.1
noncomputable instance instNontriviallyNormedFieldCompletion
    {K : Type*} [Field K] (v : NumberField.InfinitePlace K) :
    NontriviallyNormedField v.Completion := by
  apply NontriviallyNormedField.ofNormNeOne
  refine ⟨2, ?_, ?_⟩
  · intro hzero
    have hzero' := congrArg (extensionEmbedding v) hzero
    have hzero'' : (2 : ℂ) = 0 := by
      simpa only [map_ofNat, map_zero] using hzero'
    exact (by norm_num : (2 : ℂ) ≠ 0) hzero''
  · have h :=
      (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) (2 : v.Completion)
    have hvnorm : ‖(2 : v.Completion)‖ = 2 := by
      calc
        ‖(2 : v.Completion)‖ = ‖extensionEmbedding v (2 : v.Completion)‖ := h.symm
        _ = ‖(2 : ℂ)‖ := by rw [map_ofNat]
        _ = 2 := by norm_num
    rw [hvnorm]
    norm_num
noncomputable scoped instance instNormedAlgebraCompletion :
    NormedAlgebra v.Completion w.Completion := by
  refine
    { toAlgebra := inferInstance
      norm_smul_le := ?_ }
  intro r x
  change ‖SIC.LiesOverCompat.completionMap r * x‖ ≤ ‖r‖ * ‖x‖
  rw [norm_mul, (completionMap_isometry v w).norm_map_of_map_zero (map_zero _)]
noncomputable scoped instance instModuleFiniteCompletion :
    Module.Finite v.Completion w.Completion := by
  rcases w.isUnramified_or_isRamified K with hw | hw
  · exact Module.finite_of_finrank_eq_succ (by simpa using hw.finrank_eq_one v)
  · exact Module.finite_of_finrank_eq_succ (by simpa using hw.finrank_eq_two v)
variable {M : Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M] (u : NumberField.InfinitePlace M) [u.LiesOver w] [u.LiesOver v]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem completionMap_trans :
    (SIC.LiesOverCompat.completionMap (v := w) (w := u)).comp
        (SIC.LiesOverCompat.completionMap (v := v) (w := w)) =
      SIC.LiesOverCompat.completionMap (v := v) (w := u) := by
  apply RingHom.ext
  intro x
  have heq :
      (fun y : v.Completion ↦ SIC.LiesOverCompat.completionMap
          (SIC.LiesOverCompat.completionMap (v := v) (w := w) y)) =
        (fun y : v.Completion ↦ SIC.LiesOverCompat.completionMap (v := v) (w := u) y) := by
    apply funext_completion v
    · exact SIC.LiesOverCompat.continuous_completionMap.comp
        SIC.LiesOverCompat.continuous_completionMap
    · exact SIC.LiesOverCompat.continuous_completionMap
    · intro y
      have hglobal : (algebraMap L u.Completion) ((algebraMap K L) y) =
          (algebraMap K u.Completion) y := by
        rw [IsScalarTower.algebraMap_apply L M u.Completion,
          ← IsScalarTower.algebraMap_apply K L M,
          ← IsScalarTower.algebraMap_apply K M u.Completion]
      change (algebraMap w.Completion u.Completion)
          ((algebraMap v.Completion w.Completion) ((algebraMap K v.Completion) y)) =
        (algebraMap v.Completion u.Completion) ((algebraMap K v.Completion) y)
      rw [← IsScalarTower.algebraMap_apply K v.Completion w.Completion y,
        IsScalarTower.algebraMap_apply K L w.Completion y,
        ← IsScalarTower.algebraMap_apply L w.Completion u.Completion (algebraMap K L y),
        hglobal,
        ← IsScalarTower.algebraMap_apply K v.Completion u.Completion y]
  exact congrFun heq x
omit [NumberField K] [NumberField L] [NumberField M] in
scoped instance instIsScalarTowerCompletionTower :
    IsScalarTower v.Completion w.Completion u.Completion := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact congrFun (congrArg DFunLike.coe (completionMap_trans v w u)).symm x
end InfinitePlace
end SIC
end
end

section
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField WithZero
namespace SIC
universe u
namespace FinitePlace
variable {K : Type u} [Field K] [NumberField K]
private abbrev completionIntegers
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  v.adicCompletionIntegers K
abbrev unitGroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Subgroup (v.adicCompletion K)ˣ :=
  (Submonoid.ofClass (v.adicCompletionIntegers K)).units
theorem mem_unitGroup_iff_valued
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : (v.adicCompletion K)ˣ) :
    x ∈ unitGroup v ↔ Valued.v (x : v.adicCompletion K) = 1 := by
  exact IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
theorem mem_unitGroup_iff_norm_eq_one
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : (v.adicCompletion K)ˣ) :
    x ∈ unitGroup v ↔ ‖(x : v.adicCompletion K)‖ = 1 := by
  rw [mem_unitGroup_iff_valued]
  exact Valued.toNormedField.norm_eq_one_iff.symm
theorem units_map_mem_unitGroup_iff
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : Kˣ) :
    Units.map (algebraMap K (v.adicCompletion K)) x ∈ unitGroup v ↔
      v.valuation K (x : K) = 1 := by
  rw [mem_unitGroup_iff_valued]
  change Valued.v (((x : K) : v.adicCompletion K)) = 1 ↔ _
  rw [v.valuedAdicCompletion_eq_valuation']
theorem isOpen_unitGroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    IsOpen (unitGroup v : Set (v.adicCompletion K)ˣ) := by
  exact Submonoid.isOpen_units (U := Submonoid.ofClass (v.adicCompletionIntegers K))
    (Valued.isOpen_valuationSubring (v.adicCompletion K))
theorem isCompact_adicCompletionIntegers
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  convert isCompact_closedBall (0 : v.adicCompletion K) 1 using 1
  ext x
  simpa only [SetLike.mem_coe, Metric.mem_closedBall, dist_zero_right,
    IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using
    (Valued.toNormedField.norm_le_one_iff (x := x)).symm
theorem isCompact_unitGroup (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    IsCompact (unitGroup v : Set (v.adicCompletion K)ˣ) := by
  have hO := isCompact_adicCompletionIntegers v
  exact Submonoid.units_isCompact hO
theorem finiteIndex_subgroupOf_unitGroup (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {V : Subgroup (v.adicCompletion K)ˣ} (hV : IsOpen (V : Set (v.adicCompletion K)ˣ)) :
    (V.subgroupOf (unitGroup v)).FiniteIndex := by
  have hUcompact : CompactSpace (unitGroup v) :=
    isCompact_iff_compactSpace.mp (isCompact_unitGroup v)
  have hVopen : IsOpen (V.subgroupOf (unitGroup v) : Set (unitGroup v)) :=
    Subgroup.subgroupOf_isOpen (unitGroup v) V hV
  have hfinite : Finite (unitGroup v ⧸ V.subgroupOf (unitGroup v)) :=
    @Subgroup.quotient_finite_of_isOpen _ _ _ _ hUcompact _ hVopen
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr hfinite
private def completionIntegersMulEquiv
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (Submonoid.ofClass (completionIntegers v)) ≃* completionIntegers v where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
private def unitGroupEquivIntegersUnits
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    unitGroup v ≃* (completionIntegers v)ˣ :=
  (Submonoid.ofClass (completionIntegers v)).unitsEquivUnitsType.trans
    (Units.mapEquiv (completionIntegersMulEquiv v))
private def unitReduction
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ) :
    unitGroup v →*
      ((completionIntegers v) ⧸
        ((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n))ˣ :=
  (Units.map (Ideal.Quotient.mk
    ((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n)).toMonoidHom).comp
      (unitGroupEquivIntegersUnits v).toMonoidHom
def higherUnitGroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ) :
    Subgroup (v.adicCompletion K)ˣ :=
  (unitReduction v n).ker.map (unitGroup v).subtype
theorem higherUnitGroup_le_unitGroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ) :
    higherUnitGroup v n ≤ unitGroup v := by
  rintro x hx
  rcases hx with ⟨y, hy, rfl⟩
  exact y.property
private theorem mem_higherUnitGroup_iff
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ higherUnitGroup v n ↔
      ∃ hx : x ∈ unitGroup v,
        (((unitGroupEquivIntegersUnits v) ⟨x, hx⟩ :
          (completionIntegers v)ˣ) : completionIntegers v) - 1 ∈
          (IsLocalRing.maximalIdeal (completionIntegers v)) ^ n := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    subst x
    refine ⟨y.property, ?_⟩
    change unitReduction v n y = 1 at hy
    have hy' := congrArg Units.val hy
    change Ideal.Quotient.mk
      ((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n)
        ((unitGroupEquivIntegersUnits v) y :
          completionIntegers v) = 1 at hy'
    have hmod := Ideal.Quotient.mk_eq_one_iff_sub_mem _ |>.mp hy'
    exact hmod
  · rintro ⟨hx, hmod⟩
    let y : unitGroup v := ⟨x, hx⟩
    refine ⟨y, ?_, rfl⟩
    change unitReduction v n y = 1
    apply Units.ext
    change Ideal.Quotient.mk
      ((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n)
        ((unitGroupEquivIntegersUnits v) y :
          completionIntegers v) = 1
    apply Ideal.Quotient.mk_eq_one_iff_sub_mem _ |>.mpr
    simpa only [y] using hmod
theorem mem_higherUnitGroup_iff_valued_le
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {ϖ : completionIntegers v} (hϖ : Irreducible ϖ) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ higherUnitGroup v n ↔ x ∈ unitGroup v ∧
      Valued.v ((x : v.adicCompletion K) - 1) ≤
        Valued.v (ϖ : v.adicCompletion K) ^ n := by
  rw [mem_higherUnitGroup_iff]
  constructor
  · rintro ⟨hx, hmod⟩
    refine ⟨hx, ?_⟩
    change (((unitGroupEquivIntegersUnits v) ⟨x, hx⟩ :
        (completionIntegers v)ˣ) : completionIntegers v) - 1 ∈
      (((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n :
        Ideal (completionIntegers v)) : Set (completionIntegers v)) at hmod
    rw [Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers K v) hϖ n] at hmod
    exact hmod
  · rintro ⟨hx, hval⟩
    refine ⟨hx, ?_⟩
    change (((unitGroupEquivIntegersUnits v) ⟨x, hx⟩ :
        (completionIntegers v)ˣ) : completionIntegers v) - 1 ∈
      (((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n :
        Ideal (completionIntegers v)) : Set (completionIntegers v))
    rw [Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers K v) hϖ n]
    exact hval
theorem exists_completion_uniformizer
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ∃ ϖ : completionIntegers v,
      Irreducible ϖ ∧ Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let ϖ : completionIntegers v := algebraMap (NumberField.RingOfIntegers K) _ π
  have hval : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (π : v.adicCompletion K) = _
    rw [v.valuedAdicCompletion_eq_valuation' (π : K), v.valuation_of_algebraMap]
    exact hπ
  have hrange : WithZero.exp (-1 : ℤ) ∈ Set.range
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) := ⟨(ϖ : v.adicCompletion K), hval⟩
  have hgen := Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range hrange
  have hunif : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer
      (ϖ : v.adicCompletion K) := by
    rw [Valuation.IsUniformizer.iff, hgen]
    exact hval
  have hmax : IsLocalRing.maximalIdeal (completionIntegers v) = Ideal.span {ϖ} := by
    exact Valuation.IsUniformizer.is_generator hunif
  exact ⟨ϖ, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hmax, hval⟩
theorem exists_valued_eq_exp_neg_one (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ∃ ϖ : (v.adicCompletion K)ˣ,
      Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨ϖ, -, hϖ⟩ := exists_completion_uniformizer v
  refine ⟨Units.mk0 (ϖ : v.adicCompletion K) fun h ↦ ?_, hϖ⟩
  rw [h, map_zero] at hϖ
  exact WithZero.exp_ne_zero hϖ.symm
def integralUniformizer (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    NumberField.RingOfIntegers K :=
  (v.intValuation_exists_uniformizer).choose
theorem valued_integralUniformizer
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    v.intValuation (integralUniformizer v) = WithZero.exp (-1 : ℤ) :=
  (v.intValuation_exists_uniformizer).choose_spec
def uniformizer (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (v.adicCompletion K)ˣ := by
  have hπ : (integralUniformizer v : K) ≠ 0 := by
    intro hz
    have hz' : integralUniformizer v = 0 :=
      RingOfIntegers.coe_injective (by simpa using hz)
    have hv := valued_integralUniformizer v
    rw [hz', map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  exact Units.mk0 (algebraMap K (v.adicCompletion K) (integralUniformizer v : K))
    ((algebraMap K (v.adicCompletion K)).injective.ne hπ)
@[simp]
theorem valued_uniformizer (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Valued.v (uniformizer v : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  change Valued.v ((integralUniformizer v : K) : v.adicCompletion K) = _
  rw [v.valuedAdicCompletion_eq_valuation', v.valuation_of_algebraMap]
  exact valued_integralUniformizer v
theorem mul_zpow_uniformizer_mem_unitGroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x y : (v.adicCompletion K)ˣ)
    (hy : Valued.v (y : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    x * y ^ WithZero.log (Valued.v (x : v.adicCompletion K)) ∈ unitGroup v := by
  let k : ℤ := WithZero.log (Valued.v (x : v.adicCompletion K))
  have hx0 : Valued.v (x : v.adicCompletion K) ≠ 0 := by
    simp [Units.ne_zero x]
  have hxval : Valued.v (x : v.adicCompletion K) = WithZero.exp k :=
    (WithZero.exp_log hx0).symm
  apply (mem_unitGroup_iff_valued v _).mpr
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hxval, hy,
    ← WithZero.exp_zsmul, ← WithZero.exp_add]
  simp [k]
section Valuation
variable {L : Type*} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
def unitsValuation : (w.adicCompletion L)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰).toMonoidWithZeroHom.toMonoidHom)
@[simp]
theorem coe_unitsValuation (x : (w.adicCompletion L)ˣ) :
    ((unitsValuation w x : Multiplicative ℤ) : ℤᵐ⁰) = Valued.v (x : w.adicCompletion L) := by
  exact WithZero.coe_unitsWithZeroEquiv_eq_units_val _
theorem unitsValuation_surjective : Function.Surjective (unitsValuation w) := by
  intro n
  obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective L w
    (n : ℤᵐ⁰)
  have hx0 : x ≠ 0 := by
    intro h
    have hn : (n : ℤᵐ⁰) = 0 := by simpa [h] using hx.symm
    exact WithZero.coe_ne_zero hn
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply WithZero.coe_injective
  simpa only [coe_unitsValuation, Units.val_mk0] using hx
theorem unitsValuation_eq_one_iff {x : (w.adicCompletion L)ˣ} :
    unitsValuation w x = 1 ↔ x ∈ unitGroup w := by
  rw [mem_unitGroup_iff_valued, ← coe_unitsValuation]
  exact WithZero.coe_injective.eq_iff.symm
theorem unitsValuation_uniformizer
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    unitsValuation v (uniformizer v) = Multiplicative.ofAdd (-1 : ℤ) := by
  apply WithZero.coe_injective
  rw [coe_unitsValuation, valued_uniformizer]
  rfl
def unitsEquivUnitGroupProd (v : HeightOneSpectrum (𝓞 L)) :
    (v.adicCompletion L)ˣ ≃* unitGroup v × Multiplicative ℤ := by
  let π := (uniformizer v)⁻¹
  have hπ : unitsValuation v π = Multiplicative.ofAdd (1 : ℤ) := by
    dsimp [π]
    rw [map_inv, unitsValuation_uniformizer]
    rfl
  let f := (unitGroup v).subtype.coprod (zpowersHom _ π)
  have hf (x : unitGroup v × Multiplicative ℤ) :
      unitsValuation v (f x) = x.2 := by
    change unitsValuation v (x.1 * π ^ x.2.toAdd) = x.2
    rw [map_mul, map_zpow, (unitsValuation_eq_one_iff v).mpr x.1.property, hπ, one_mul]
    change Multiplicative.ofAdd (x.2.toAdd * 1) = x.2
    rw [mul_one]
    rfl
  exact (MulEquiv.ofBijective f ⟨by
    intro x y hxy
    have hval : x.2 = y.2 := by rw [← hf x, ← hf y, hxy]
    apply Prod.ext _ hval
    apply Subtype.ext
    apply mul_right_cancel (b := π ^ x.2.toAdd)
    change (x.1 : (v.adicCompletion L)ˣ) * π ^ x.2.toAdd =
      y.1 * π ^ y.2.toAdd at hxy
    simpa only [hval] using hxy, by
    intro x
    let m := unitsValuation v x
    have hmem : x / π ^ m.toAdd ∈ unitGroup v := by
      convert mul_zpow_uniformizer_mem_unitGroup v x (uniformizer v) (valued_uniformizer v) using 1
      have hm : WithZero.log (Valued.v (x : v.adicCompletion L)) = m.toAdd := by
        rw [← coe_unitsValuation]
        exact WithZero.log_exp _
      simp [π, div_eq_mul_inv, hm]
    refine ⟨(⟨x / π ^ m.toAdd, hmem⟩, m), ?_⟩
    change x / π ^ m.toAdd * π ^ m.toAdd = x
    exact div_mul_cancel x _⟩).symm
end Valuation
theorem eq_top_of_unitGroup_le (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {H : Subgroup (v.adicCompletion K)ˣ} (hU : unitGroup v ≤ H) {y : (v.adicCompletion K)ˣ}
    (hy : Valued.v (y : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) (hyH : y ∈ H) : H = ⊤ := by
  apply (Subgroup.eq_top_iff' H).mpr
  intro x
  let k : ℤ := WithZero.log (Valued.v (x : v.adicCompletion K))
  have hunit : x * y ^ k ∈ unitGroup v :=
    mul_zpow_uniformizer_mem_unitGroup v x y hy
  have hmem : x * y ^ k ∈ H := hU hunit
  exact (H.mul_mem_cancel_right (H.zpow_mem hyH k)).mp hmem
theorem mem_higherUnitGroup_iff_valued
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ higherUnitGroup v n ↔
      Valued.v (x : v.adicCompletion K) = 1 ∧
        Valued.v ((x : v.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨ϖ, hϖ, hval⟩ := exists_completion_uniformizer v
  have hpow : Valued.v (ϖ : v.adicCompletion K) ^ n =
      WithZero.exp (-(n : ℤ)) := by
    rw [hval, ← WithZero.exp_nsmul]
    simp
  rw [mem_higherUnitGroup_iff_valued_le v hϖ n]
  rw [mem_unitGroup_iff_valued, hpow]
theorem units_map_mem_higherUnitGroup_iff
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ) (c : Kˣ) :
    Units.map (algebraMap K (v.adicCompletion K)) c ∈ higherUnitGroup v n ↔
      v.valuation K (c : K) = 1 ∧
        v.valuation K ((c : K) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [mem_higherUnitGroup_iff_valued]
  change Valued.v ((c : K) : v.adicCompletion K) = 1 ∧
    Valued.v (((c : K) : v.adicCompletion K) - 1) ≤ _ ↔ _
  rw [v.valuedAdicCompletion_eq_valuation' (c : K)]
  have hsub : Valued.v (((c : K) : v.adicCompletion K) - 1) =
      v.valuation K ((c : K) - 1) := by
    have hmap : (((c : K) - 1 : K) : v.adicCompletion K) =
        ((c : K) : v.adicCompletion K) - 1 := by
      change algebraMap K (v.adicCompletion K) ((c : K) - 1) =
        algebraMap K (v.adicCompletion K) (c : K) - 1
      simp
    rw [← hmap]
    exact v.valuedAdicCompletion_eq_valuation' _
  rw [hsub]
private theorem mem_higherUnitGroup_iff_restrict_le
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {ϖ : completionIntegers v} (hϖ : Irreducible ϖ) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ higherUnitGroup v n ↔ x ∈ unitGroup v ∧
      Valued.v.restrict ((x : v.adicCompletion K) - 1) ≤
        Valued.v.restrict (ϖ : v.adicCompletion K) ^ n := by
  rw [mem_higherUnitGroup_iff_valued_le v hϖ n]
  simp only [← map_pow, Valuation.restrict_le_iff]
theorem isOpen_higherUnitGroup
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : ℕ) :
    IsOpen (higherUnitGroup v n : Set (v.adicCompletion K)ˣ) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (completionIntegers v)
  let r := Valued.v.restrict ((ϖ : v.adicCompletion K) ^ n)
  have hϖ0 : (ϖ : v.adicCompletion K) ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    exact Subtype.ext h
  have hvϖ : Valued.v (ϖ : v.adicCompletion K) ≠ 0 := by
    simpa using hϖ0
  have hvpow : Valued.v ((ϖ : v.adicCompletion K) ^ n) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero n hvϖ
  have hr : r ≠ 0 := by
    simpa only [r, ne_eq, Valuation.restrict_eq_zero_iff] using hvpow
  have hball0 := Valued.isOpen_closedBall (v.adicCompletion K) hr
  have hcontinuous : Continuous
      (fun x : (v.adicCompletion K)ˣ ↦ (x : v.adicCompletion K) - 1) :=
    Units.continuous_val.sub continuous_const
  have hball : IsOpen {x : (v.adicCompletion K)ˣ |
      Valued.v.restrict ((x : v.adicCompletion K) - 1) ≤
        Valued.v.restrict (ϖ : v.adicCompletion K) ^ n} := by
    simpa only [Set.preimage_ofPred_eq, r, map_pow] using hball0.preimage hcontinuous
  have hset : (higherUnitGroup v n : Set (v.adicCompletion K)ˣ) =
      (unitGroup v : Set (v.adicCompletion K)ˣ) ∩
        {x | Valued.v.restrict ((x : v.adicCompletion K) - 1) ≤
          Valued.v.restrict (ϖ : v.adicCompletion K) ^ n} := by
    ext x
    change (x ∈ higherUnitGroup v n ↔ x ∈ unitGroup v ∧
      Valued.v.restrict ((x : v.adicCompletion K) - 1) ≤
        Valued.v.restrict (ϖ : v.adicCompletion K) ^ n)
    exact mem_higherUnitGroup_iff_restrict_le v hϖ n x
  rw [hset]
  exact (isOpen_unitGroup v).inter hball
@[simp]
theorem higherUnitGroup_zero
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    higherUnitGroup v 0 = unitGroup v := by
  apply le_antisymm (higherUnitGroup_le_unitGroup v 0)
  intro x hx
  rw [mem_higherUnitGroup_iff]
  exact ⟨hx, by simp⟩
theorem higherUnitGroup_anti
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Antitone (higherUnitGroup v) := by
  intro a b hab x hx
  rw [mem_higherUnitGroup_iff] at hx ⊢
  obtain ⟨hxunit, hxmod⟩ := hx
  refine ⟨hxunit, ?_⟩
  exact (Ideal.pow_le_pow_right hab) hxmod
theorem exists_higherUnitGroup_subset
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {U : Set (v.adicCompletion K)ˣ} (hU : U ∈ nhds 1) :
    ∃ n, (higherUnitGroup v n : Set (v.adicCompletion K)ˣ) ⊆ U := by
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hV
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
    (x := MonoidWithZeroHom.ValueGroup₀.embedding γ.1) (by simp)
  refine ⟨n, fun x hx ↦ hVU ?_⟩
  apply hγ
  change Valued.v.restrict ((x : v.adicCompletion K) - 1) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact ((mem_higherUnitGroup_iff_valued v n x).mp hx).2.trans_lt hn
end FinitePlace
end SIC
end
end

section
noncomputable section
open scoped NumberField NumberField.AdeleRing RestrictedProduct
open IsDedekindDomain NumberField
namespace SIC
abbrev InfiniteLocalIdele (K : Type*) [Field K] :=
  (v : InfinitePlace K) → v.Completionˣ
abbrev FiniteLocalIdele (K : Type*) [Field K] [NumberField K] :=
  Πʳ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
    [(v.adicCompletion K)ˣ,
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units]
instance IdeleClassGroup.instIsMulCommutative (K : Type*) [Field K] [NumberField K] :
    IsMulCommutative (NumberField.IdeleClassGroup (𝓞 K) K) :=
  ⟨⟨fun a b ↦ mul_comm a b⟩⟩
namespace IdeleGroup
variable (K : Type*) [Field K] [NumberField K]
def componentsEquiv :
    NumberField.IdeleGroup (𝓞 K) K ≃*
      InfiniteLocalIdele K × FiniteLocalIdele K :=
  MulEquiv.prodUnits.trans <|
    MulEquiv.prodCongr MulEquiv.piUnits
      (RestrictedProduct.unitsEquiv
        (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K))
def infiniteComponent (v : InfinitePlace K) :
    NumberField.IdeleGroup (𝓞 K) K →* v.Completionˣ :=
  (Pi.evalMonoidHom (fun v : InfinitePlace K ↦ v.Completionˣ) v).comp <|
    (MonoidHom.fst _ _).comp (componentsEquiv K).toMonoidHom
def finiteComponent (v : HeightOneSpectrum (𝓞 K)) :
    NumberField.IdeleGroup (𝓞 K) K →* (v.adicCompletion K)ˣ :=
  (RestrictedProduct.evalMonoidHom
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ) v).comp <|
      (MonoidHom.snd _ _).comp (componentsEquiv K).toMonoidHom
@[simp]
theorem infiniteComponent_apply
    (v : InfinitePlace K) (x : NumberField.IdeleGroup (𝓞 K) K) :
    infiniteComponent K v x = (componentsEquiv K x).1 v := rfl
@[simp]
theorem finiteComponent_apply
    (v : HeightOneSpectrum (𝓞 K)) (x : NumberField.IdeleGroup (𝓞 K) K) :
    finiteComponent K v x = (componentsEquiv K x).2 v := rfl
theorem ext {x y : NumberField.IdeleGroup (𝓞 K) K}
    (hinf : ∀ v, infiniteComponent K v x = infiniteComponent K v y)
    (hfin : ∀ v, finiteComponent K v x = finiteComponent K v y) : x = y := by
  apply (componentsEquiv K).injective
  apply Prod.ext
  · funext v
    exact hinf v
  · apply RestrictedProduct.ext
    intro v
    exact hfin v
@[simp]
theorem infiniteComponent_unitEmbedding (v : InfinitePlace K) (x : Kˣ) :
    infiniteComponent K v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x) =
      Units.map (algebraMap K v.Completion) x := rfl
@[simp]
theorem finiteComponent_unitEmbedding (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    finiteComponent K v (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x) =
      Units.map (algebraMap K (v.adicCompletion K)) x := rfl
theorem unitEmbedding_injective :
    Function.Injective (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K) :=
  Units.map_injective (NumberField.AdeleRing.algebraMap_injective (𝓞 K) K)
end IdeleGroup
namespace IdeleClassGroup
variable {K : Type*} [Field K] [NumberField K]
@[simp]
theorem coe_unitEmbedding (x : Kˣ) :
    ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K x :
        NumberField.IdeleGroup (𝓞 K) K) :
      NumberField.IdeleClassGroup (𝓞 K) K) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨x, rfl⟩
@[simp]
theorem mk_unitEmbedding_mul (a : Kˣ) (y : NumberField.IdeleGroup (𝓞 K) K) :
    ((NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a * y : NumberField.IdeleGroup (𝓞 K) K) :
      NumberField.IdeleClassGroup (𝓞 K) K) = y := by
  rw [QuotientGroup.mk_mul, coe_unitEmbedding]
  change (1 : NumberField.IdeleClassGroup (𝓞 K) K) * (y : NumberField.IdeleClassGroup (𝓞 K) K) = y
  exact one_mul (y : NumberField.IdeleClassGroup (𝓞 K) K)
end IdeleClassGroup
namespace IdeleGroup
variable (K : Type*) [Field K] [NumberField K]
@[simp]
theorem infiniteComponent_ofAdicCompletion
    (w : InfinitePlace K) (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    infiniteComponent K w
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x) = 1 := by
  rfl
@[simp]
theorem finiteComponent_ofAdicCompletion_self
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    finiteComponent K v
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x) = x := by
  classical
  apply Units.ext
  change RestrictedProduct.mulSingle
    (fun q : HeightOneSpectrum (𝓞 K) ↦ q.adicCompletionIntegers K) v
      (x : v.adicCompletion K) v = (x : v.adicCompletion K)
  exact RestrictedProduct.mulSingle_eq_same
    (fun q : HeightOneSpectrum (𝓞 K) ↦ q.adicCompletionIntegers K) v
      (x : v.adicCompletion K)
@[simp]
theorem finiteComponent_ofAdicCompletion_of_ne
    (v w : HeightOneSpectrum (𝓞 K)) (h : w ≠ v) (x : (v.adicCompletion K)ˣ) :
    finiteComponent K w
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x) = 1 := by
  classical
  apply Units.ext
  change RestrictedProduct.mulSingle
    (fun q : HeightOneSpectrum (𝓞 K) ↦ q.adicCompletionIntegers K) v
      (x : v.adicCompletion K) w = 1
  exact RestrictedProduct.mulSingle_eq_of_ne
    (fun q : HeightOneSpectrum (𝓞 K) ↦ q.adicCompletionIntegers K)
      (x : v.adicCompletion K) h
@[simp]
theorem finiteComponent_ofCompletion
    (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) (x : w.Completionˣ) :
    finiteComponent K v (NumberField.IdeleGroup.ofCompletion (𝓞 K) K w x) = 1 := by
  rfl
@[simp]
theorem infiniteComponent_ofCompletion_self (w : InfinitePlace K) (x : w.Completionˣ) :
    infiniteComponent K w (NumberField.IdeleGroup.ofCompletion (𝓞 K) K w x) = x := by
  apply Units.ext
  change (InfiniteAdeleRing.ofCompletion w (x : w.Completion)) w = _
  classical
  exact Pi.mulSingle_eq_same w (x : w.Completion)
@[simp]
theorem infiniteComponent_ofCompletion_of_ne
    (v w : InfinitePlace K) (h : v ≠ w) (x : w.Completionˣ) :
    infiniteComponent K v (NumberField.IdeleGroup.ofCompletion (𝓞 K) K w x) = 1 := by
  apply Units.ext
  change (InfiniteAdeleRing.ofCompletion w (x : w.Completion)) v = 1
  classical
  exact Pi.mulSingle_eq_of_ne h (x : w.Completion)
end IdeleGroup
namespace IdeleGroup
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M]
def mapComponents (f : InfiniteLocalIdele K →* InfiniteLocalIdele L)
    (g : FiniteLocalIdele K →* FiniteLocalIdele L) :
    NumberField.IdeleGroup (𝓞 K) K →* NumberField.IdeleGroup (𝓞 L) L :=
  (componentsEquiv L).symm.toMonoidHom.comp <|
    (f.prodMap g).comp (componentsEquiv K).toMonoidHom
@[simp]
theorem componentsEquiv_mapComponents (f : InfiniteLocalIdele K →* InfiniteLocalIdele L)
    (g : FiniteLocalIdele K →* FiniteLocalIdele L) (x : NumberField.IdeleGroup (𝓞 K) K) :
    componentsEquiv L (mapComponents f g x) =
      (f (componentsEquiv K x).1, g (componentsEquiv K x).2) := by
  exact (componentsEquiv L).apply_symm_apply _
@[simp]
theorem infiniteComponent_mapComponents (f : InfiniteLocalIdele K →* InfiniteLocalIdele L)
    (g : FiniteLocalIdele K →* FiniteLocalIdele L) (w : InfinitePlace L)
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    infiniteComponent L w (mapComponents f g x) = f (componentsEquiv K x).1 w := by
  rw [infiniteComponent_apply, componentsEquiv_mapComponents]
@[simp]
theorem finiteComponent_mapComponents (f : InfiniteLocalIdele K →* InfiniteLocalIdele L)
    (g : FiniteLocalIdele K →* FiniteLocalIdele L) (w : HeightOneSpectrum (𝓞 L))
    (x : NumberField.IdeleGroup (𝓞 K) K) :
    finiteComponent L w (mapComponents f g x) = g (componentsEquiv K x).2 w := by
  rw [finiteComponent_apply, componentsEquiv_mapComponents]
theorem mapComponents_mapComponents (f₁ : InfiniteLocalIdele K →* InfiniteLocalIdele L)
    (g₁ : FiniteLocalIdele K →* FiniteLocalIdele L)
    (f₂ : InfiniteLocalIdele L →* InfiniteLocalIdele M)
    (g₂ : FiniteLocalIdele L →* FiniteLocalIdele M) (x : NumberField.IdeleGroup (𝓞 K) K) :
    mapComponents f₂ g₂ (mapComponents f₁ g₁ x) = mapComponents (f₂.comp f₁) (g₂.comp g₁) x := by
  apply (componentsEquiv M).injective
  simp only [componentsEquiv_mapComponents, MonoidHom.comp_apply]
end IdeleGroup
end SIC
end
end

section
noncomputable section
open Filter Set Topology
open scoped RestrictedProduct
namespace SIC
namespace RestrictedProduct
variable {ι : Type*} (R : ι → Type*) [∀ i, Monoid (R i)]
  (B : ∀ i, Submonoid (R i)) [∀ i, TopologicalSpace (R i)]
private abbrev Base (𝓕 : Filter ι) := Πʳ i, [R i, B i]_[𝓕]
private abbrev LocalUnits (𝓕 : Filter ι) :=
  Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units]_[𝓕]
private def inclusionHom {𝓕 𝓖 : Filter ι} (h : 𝓕 ≤ 𝓖) :
    Base R B 𝓖 →* Base R B 𝓕 where
  toFun := RestrictedProduct.inclusion R (fun i ↦ (B i : Set (R i))) h
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem unitsEquiv_continuous_principal (T : Set ι) :
    Continuous
      (RestrictedProduct.unitsEquiv R :
        (Base R B (𝓟 T))ˣ → LocalUnits R B (𝓟 T)) := by
  rw [RestrictedProduct.continuous_rng_of_principal_iff_forall]
  intro i
  apply Units.continuous_iff.mpr
  constructor
  · simpa [Function.comp_def] using
      (RestrictedProduct.continuous_eval i).comp
        (Units.continuous_val : Continuous (Units.val :
          (Base R B (𝓟 T))ˣ → Base R B (𝓟 T)))
  · change Continuous (fun x : (Base R B (𝓟 T))ˣ ↦ (x.inv : Base R B (𝓟 T)) i)
    simpa [Function.comp_def] using
      (RestrictedProduct.continuous_eval i).comp
        (Units.continuous_coe_inv :
          Continuous (fun u : (Base R B (𝓟 T))ˣ ↦ (↑u⁻¹ : Base R B (𝓟 T))))
private theorem unitsEquiv_symm_continuous_principal (T : Set ι) :
    Continuous
      ((RestrictedProduct.unitsEquiv R :
        (Base R B (𝓟 T))ˣ ≃* LocalUnits R B (𝓟 T)).symm) := by
  apply Units.continuous_iff.mpr
  constructor
  · rw [RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro i
    change Continuous (fun x : LocalUnits R B (𝓟 T) ↦ (x i).val)
    simpa [Function.comp_def] using
      (Units.continuous_val : Continuous (Units.val : (R i)ˣ → R i)).comp
        (RestrictedProduct.continuous_eval i :
          Continuous (fun x : LocalUnits R B (𝓟 T) ↦ x i))
  · rw [RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro i
    change Continuous (fun x : LocalUnits R B (𝓟 T) ↦ (x i).inv)
    simpa [Function.comp_def] using
      (Units.continuous_coe_inv : Continuous (fun u : (R i)ˣ ↦ (↑u⁻¹ : R i))).comp
        (RestrictedProduct.continuous_eval i :
          Continuous (fun x : LocalUnits R B (𝓟 T) ↦ x i))
private def unitInclusionHom (T : Set ι) (hT : cofinite ≤ 𝓟 T) :
    (Base R B (𝓟 T))ˣ →* (Base R B cofinite)ˣ :=
  Units.map (inclusionHom R B hT)
omit [∀ i, TopologicalSpace (R i)] in
private theorem exists_unitInclusion_eq (x : (Base R B cofinite)ˣ) :
    ∃ (T : Set ι) (hT : cofinite ≤ 𝓟 T) (y : (Base R B (𝓟 T))ˣ),
      unitInclusionHom R B T hT y = x := by
  let T : Set ι := {i | x.val i ∈ B i ∧ x.inv i ∈ B i}
  have hT_mem : T ∈ cofinite := x.val.2.and x.inv.2
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr hT_mem
  let yval : Base R B (𝓟 T) :=
    ⟨x.val.1, (show ∀ i ∈ T, x.val i ∈ B i from fun _ hi ↦ hi.1)⟩
  let yinv : Base R B (𝓟 T) :=
    ⟨x.inv.1, (show ∀ i ∈ T, x.inv i ∈ B i from fun _ hi ↦ hi.2)⟩
  let y : (Base R B (𝓟 T))ˣ :=
    ⟨yval, yinv,
      by
        ext i
        change x.val.1 i * x.inv.1 i = (1 : Base R B cofinite).1 i
        exact congrArg (fun z : Base R B cofinite ↦ z.1 i) x.val_inv,
      by
        ext i
        change x.inv.1 i * x.val.1 i = (1 : Base R B cofinite).1 i
        exact congrArg (fun z : Base R B cofinite ↦ z.1 i) x.inv_val⟩
  exact ⟨T, hT, y, by ext i; rfl⟩
private theorem unitInclusion_isOpenEmbedding
    [hBopen : Fact (∀ i, IsOpen (B i : Set (R i)))]
    (T : Set ι) (hT : cofinite ≤ 𝓟 T) :
    IsOpenEmbedding (unitInclusionHom R B T hT) := by
  have hbase : IsOpenEmbedding (inclusionHom R B hT) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal hBopen.out hT
  exact .of_isEmbedding_isOpenMap hbase.isEmbedding.units_map
    (Units.isOpenMap_map hbase.injective hbase.isOpenMap)
private theorem continuous_units_of_continuous_principal
    [Fact (∀ i, IsOpen (B i : Set (R i)))]
    {X : Type*} [TopologicalSpace X] {f : (Base R B cofinite)ˣ → X}
    (hf : ∀ (T : Set ι) (hT : cofinite ≤ 𝓟 T),
      Continuous (f ∘ unitInclusionHom R B T hT)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨T, hT, y, hy⟩ := exists_unitInclusion_eq R B x
  have hchart := unitInclusion_isOpenEmbedding R B T hT
  rw [← hy]
  exact hchart.continuousAt_iff.mp (hf T hT).continuousAt
private theorem unitsEquiv_continuous_cofinite
    [Fact (∀ i, IsOpen (B i : Set (R i)))] :
    Continuous
      (RestrictedProduct.unitsEquiv R :
        (Base R B cofinite)ˣ → LocalUnits R B cofinite) := by
  apply continuous_units_of_continuous_principal R B
  intro T hT
  have hlocal : Continuous
      (RestrictedProduct.inclusion (fun i ↦ (R i)ˣ)
        (fun i ↦ ((Submonoid.ofClass (B i)).units : Set (R i)ˣ)) hT ∘
          (RestrictedProduct.unitsEquiv R :
            (Base R B (𝓟 T))ˣ → LocalUnits R B (𝓟 T))) :=
    (RestrictedProduct.continuous_inclusion hT).comp
      (unitsEquiv_continuous_principal R B T)
  convert hlocal using 1
  funext x
  apply RestrictedProduct.ext
  intro i
  rfl
private theorem unitsEquiv_symm_continuous_cofinite
    [Fact (∀ i, IsOpen (B i : Set (R i)))] :
    Continuous
      ((RestrictedProduct.unitsEquiv R :
        (Base R B cofinite)ˣ ≃* LocalUnits R B cofinite).symm) := by
  rw [RestrictedProduct.continuous_dom]
  intro T hT
  have hlocal : Continuous
      (unitInclusionHom R B T hT ∘
        (RestrictedProduct.unitsEquiv R :
          (Base R B (𝓟 T))ˣ ≃* LocalUnits R B (𝓟 T)).symm) :=
    (unitInclusion_isOpenEmbedding R B T hT).continuous.comp
      (unitsEquiv_symm_continuous_principal R B T)
  convert hlocal using 1
  funext x
  apply Units.ext
  apply RestrictedProduct.ext
  intro i
  rfl
def unitsContinuousMulEquiv [Fact (∀ i, IsOpen (B i : Set (R i)))] :
    (Πʳ i, [R i, B i])ˣ ≃ₜ*
      Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units] := by
  exact
    { __ := RestrictedProduct.unitsEquiv R
      continuous_toFun := unitsEquiv_continuous_cofinite R B
      continuous_invFun := unitsEquiv_symm_continuous_cofinite R B }
variable {S : ι → Type*} {G : ι → Type*} [∀ i, SetLike (S i) (G i)]
  (A : ∀ i, S i) [∀ i, One (G i)] [∀ i, OneMemClass (S i) (G i)]
  [∀ i, TopologicalSpace (G i)] [DecidableEq ι]
private theorem globalContinuousMulSingle {G : ι → Type*} [∀ i, One (G i)]
    [∀ i, TopologicalSpace (G i)] (i : ι) :
    Continuous (fun x : G i => Pi.mulSingle i x) := continuous_mulSingle i
theorem continuous_mulSingle (i : ι) :
    Continuous (RestrictedProduct.mulSingle A i) := by
  have hi : cofinite ≤ 𝓟 ({i}ᶜ : Set ι) := le_principal_iff.mpr (by simp)
  let f : G i → Πʳ j, [G j, A j]_[𝓟 ({i}ᶜ : Set ι)] := fun x ↦
    ⟨Pi.mulSingle i x, by
      intro j hj
      change Pi.mulSingle i x j ∈ A j
      rw [Pi.mulSingle_eq_of_ne]
      · exact one_mem (A j)
      · simpa using hj⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    exact globalContinuousMulSingle i
  have hincl := (RestrictedProduct.continuous_inclusion hi).comp hf
  have heq : RestrictedProduct.mulSingle A i =
      RestrictedProduct.inclusion G (fun j ↦ (A j : Set (G j))) hi ∘ f := by
    funext x
    rfl
  rw [heq]
  exact hincl
end RestrictedProduct
end SIC
end
end

section
noncomputable section
open Filter Set Topology
open scoped RestrictedProduct
namespace SIC
namespace FiniteAdeleRing
open NumberField IsDedekindDomain
section FiniteAdeleTopology
variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
def unitsContinuousEquiv :
    (IsDedekindDomain.FiniteAdeleRing R K)ˣ ≃ₜ*
      Πʳ v : HeightOneSpectrum R,
        [(v.adicCompletion K)ˣ,
          (Submonoid.ofClass (v.adicCompletionIntegers K)).units] := by
  letI : Fact (∀ v : HeightOneSpectrum R,
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  letI : Fact (∀ v : HeightOneSpectrum R,
      IsOpen (Submonoid.ofClass (v.adicCompletionIntegers K) :
        Set (v.adicCompletion K))) :=
    ⟨fun v ↦ (inferInstance : Fact (∀ w : HeightOneSpectrum R,
      IsOpen (w.adicCompletionIntegers K : Set (w.adicCompletion K)))).out v⟩
  change
    (Πʳ v : HeightOneSpectrum R,
      [v.adicCompletion K, v.adicCompletionIntegers K])ˣ ≃ₜ*
        Πʳ v : HeightOneSpectrum R,
          [(v.adicCompletion K)ˣ,
            (Submonoid.ofClass (v.adicCompletionIntegers K)).units]
  exact SIC.RestrictedProduct.unitsContinuousMulEquiv
    (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v : HeightOneSpectrum R ↦ Submonoid.ofClass (v.adicCompletionIntegers K))
end FiniteAdeleTopology
end FiniteAdeleRing
namespace IdeleGroup
open NumberField IsDedekindDomain
instance instIsTopologicalGroupFiniteLocalIdele
    (K : Type*) [Field K] [NumberField K] : IsTopologicalGroup (FiniteLocalIdele K) := by
  let : Fact (∀ v : HeightOneSpectrum (𝓞 K),
      IsOpen ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ)) :=
    ⟨fun v => Submonoid.isOpen_units (Valued.isOpen_valuationSubring (v.adicCompletion K))⟩
  infer_instance
def componentsContinuousEquiv
    (K : Type*) [Field K] [NumberField K] :
    NumberField.IdeleGroup (𝓞 K) K ≃ₜ*
      InfiniteLocalIdele K × FiniteLocalIdele K := by
  refine
    { __ := componentsEquiv K
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact
      ((ContinuousMulEquiv.piUnits (M := fun v : NumberField.InfinitePlace K ↦
          v.Completion)).continuous.prodMap
        (FiniteAdeleRing.unitsContinuousEquiv (𝓞 K) K).continuous).comp
        (Homeomorph.prodUnits (α := NumberField.InfiniteAdeleRing K)
          (β := IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).continuous
  · exact
      (Homeomorph.prodUnits (α := NumberField.InfiniteAdeleRing K)
        (β := IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).symm.continuous.comp
        ((ContinuousMulEquiv.piUnits (M := fun v : NumberField.InfinitePlace K ↦
          v.Completion)).symm.continuous.prodMap
          (FiniteAdeleRing.unitsContinuousEquiv (𝓞 K) K).symm.continuous)
end IdeleGroup
namespace IdeleGroup
open NumberField IsDedekindDomain
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M]
theorem continuous_mapComponents {f : InfiniteLocalIdele K →* InfiniteLocalIdele L}
    {g : FiniteLocalIdele K →* FiniteLocalIdele L} (hf : Continuous f) (hg : Continuous g) :
    Continuous (mapComponents f g) := by
  exact (componentsContinuousEquiv L).symm.continuous.comp <|
    (hf.prodMap hg).comp (componentsContinuousEquiv K).continuous
end IdeleGroup
end SIC
end
end
