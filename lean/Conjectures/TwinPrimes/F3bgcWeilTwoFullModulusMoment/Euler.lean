import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.CharP.Algebra

namespace FullMoment
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

lemma mods_iff {Q : Poly} {L : ℕ} :
    Q ∈ mods L ↔ Q.Monic ∧ Q.natDegree = L ∧ Squarefree Q := by
  refine ⟨mods_mem, ?_⟩
  rintro ⟨hm, hd, hs⟩
  have h : Q - X ^ L ∈ vec L := by
    rw [vec_mem]
    have hd' : Q.degree = (X ^ L : Poly).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd, degree_X_pow]
    have hlt := degree_sub_lt_right hd' (monic_X_pow L).ne_zero
      (hm.trans (monic_X_pow L).symm)
    rwa [degree_X_pow] at hlt
  simp only [vec, mem_image] at h
  obtain ⟨a, ha, he⟩ := h
  simp only [mods, mem_filter, mem_image]
  exact ⟨⟨a, ha, by rw [he, add_sub_cancel]⟩, hs⟩

noncomputable def primesUp (L : ℕ) : Finset Poly :=
  (range (L + 1)).biUnion (fun d => (mods d).filter Irreducible)

lemma primesUp_mem {p : Poly} {L : ℕ} :
    p ∈ primesUp L ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ L := by
  simp only [primesUp, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_filter, mods_iff]
  constructor
  · rintro ⟨d, hd, ⟨hm, rfl, _⟩, hi⟩
    exact ⟨hm, hi, hd⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨p.natDegree, hd, ⟨hm, rfl, hi.squarefree⟩, hi⟩

lemma primesUp_card (L j : ℕ) :
    ((primesUp L).filter fun p => p.natDegree = j).card ≤ 3 ^ j := by
  have h : ((primesUp L).filter fun p => p.natDegree = j) ⊆ mods j := by
    intro p hp
    obtain ⟨hmem, hd⟩ := mem_filter.mp hp
    obtain ⟨hm, hi, _⟩ := primesUp_mem.mp hmem
    exact mods_iff.mpr ⟨hm, hd, hi.squarefree⟩
  refine (card_le_card h).trans ?_
  unfold mods
  refine (card_filter_le _ _).trans
    ((@Finset.card_image_le (Fin j → ZMod 3) Poly univ _ (Classical.decEq _)).trans ?_)
  simp [ZMod.card]

lemma primesUp_sum_one (L j : ℕ) :
    (∑ _p ∈ (primesUp L).filter (fun p => p.natDegree = j), (1 : ℝ)) ≤ 3 ^ j := by
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast primesUp_card L j

lemma factors_of_primes {s : Finset Poly} {L : ℕ} (hs : s ⊆ primesUp L) :
    normalizedFactors s.val.prod = s.val := by
  rw [normalizedFactors_prod_eq _ (fun p hp => (primesUp_mem.mp (hs hp)).2.1)]
  refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
  exact fun p hp => (primesUp_mem.mp (hs hp)).1.normalize_eq_self

lemma primes_prod_val (s : Finset Poly) : (∏ p ∈ s, p) = s.val.prod := by
  rw [prod_eq_multiset_prod]
  exact congrArg Multiset.prod (Multiset.map_id _)

lemma symSum_one {ι : Type} [Fintype ι] (b : ι → Poly) : symSum b 1 = 1 := by
  have hj (x : Poly) : jacobi3 x 1 = 1 := by simp [jacobi3]
  simp [symSum, hj, vec_card]

lemma symSum_primes {ι : Type} [Fintype ι] (b : ι → Poly) {L : ℕ}
    {s : Finset Poly} (hs : s ⊆ primesUp L) :
    symSum b (∏ p ∈ s, p) = ∏ p ∈ s, symSum b p := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using symSum_one b
  | @insert p s hp ih =>
    obtain ⟨hpM, hpI, _⟩ := primesUp_mem.mp (hs (mem_insert_self _ _))
    have hs' : s ⊆ primesUp L := (subset_insert _ _).trans hs
    have hm := monic_prod_of_monic s (fun q => q)
      (fun q hq => (primesUp_mem.mp (hs' hq)).1)
    have hc : IsCoprime p (∏ q ∈ s, q) := by
      apply IsCoprime.prod_right
      intro q hq
      obtain ⟨hqM, hqI, _⟩ := primesUp_mem.mp (hs' hq)
      rw [hpI.coprime_iff_not_dvd, hpI.dvd_irreducible_iff_associated hqI]
      intro ha
      exact hp ((eq_of_monic_of_associated hpM hqM ha).symm ▸ hq)
    rw [prod_insert hp, prod_insert hp, symSum_mul b _ _ hpM hm hc, ih hs']

lemma prime_subset_term {ι : Type} [Fintype ι] (b : ι → Poly) {L : ℕ}
    {s : Finset Poly} (hs : s ⊆ primesUp L) :
    (∏ p ∈ s, (C (symSum b p : ℂ) * X ^ p.natDegree)) =
      C (symSum b s.val.prod : ℂ) * X ^ s.val.prod.natDegree := by
  rw [← primes_prod_val, natDegree_prod_of_monic _ _
    (fun p hp => (primesUp_mem.mp (hs hp)).1), symSum_primes b hs,
    Complex.ofReal_prod, map_prod, prod_mul_distrib, prod_pow_eq_pow_sum]

lemma euler_coeff {ι : Type} [Fintype ι] (b : ι → Poly) (L : ℕ) :
    (∏ p ∈ primesUp L, (1 + Polynomial.C (symSum b p : ℂ) * Polynomial.X ^ p.natDegree)).coeff L =
    ((∑ Q ∈ mods L, symSum b Q : ℝ) : ℂ) := by
  rw [prod_one_add, finsetSum_coeff, Complex.ofReal_sum]
  let s := (primesUp L).powerset.filter (fun t => L = t.val.prod.natDegree)
  trans ∑ t ∈ s, (symSum b t.val.prod : ℂ)
  · unfold s
    rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    rw [prime_subset_term b (mem_powerset.mp ht), coeff_C_mul_X_pow]
  refine sum_bij (fun t _ => t.val.prod) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨ht, hd⟩ := mem_filter.mp ht
    have hs := mem_powerset.mp ht
    have hm : t.val.prod.Monic := by
      rw [← primes_prod_val]
      exact monic_prod_of_monic t (fun p => p) (fun p hp => (primesUp_mem.mp (hs hp)).1)
    refine mods_iff.mpr ⟨hm, hd.symm, (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mpr ?_⟩
    rw [factors_of_primes hs]
    exact t.nodup
  · intro t ht u hu he
    apply Finset.val_inj.mp
    rw [← factors_of_primes (mem_powerset.mp (mem_filter.mp ht).1), he,
      factors_of_primes (mem_powerset.mp (mem_filter.mp hu).1)]
  · intro Q hQ
    obtain ⟨hm, hd, hs⟩ := mods_mem hQ
    have hprod : (normalizedFactors Q).toFinset.val.prod = Q := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
        ((squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs),
        prod_normalizedFactors_eq hm.ne_zero, hm.normalize_eq_self]
    refine ⟨(normalizedFactors Q).toFinset, mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, hprod⟩
    · intro p hp
      obtain ⟨hi, hpm, hpq⟩ :=
        (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
      exact primesUp_mem.mpr ⟨hpm, hi, (natDegree_le_of_dvd hpq hm.ne_zero).trans hd.le⟩
    · rw [hprod, hd]

end FullMoment

namespace FullMoment

open Finset

noncomputable def eulerTrace {ι : Type} (s : Finset ι) (d : ι → ℕ) (a : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ s, if d i ∣ j then -((d i : ℂ) * (-a i)^(j / d i)) else 0

noncomputable def traceSeries (t : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => if j = 0 then 0 else t j

noncomputable def degreeSeries (P : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => (k : ℂ) * PowerSeries.coeff k P

def SeriesRec (P : PowerSeries ℂ) (t : ℕ → ℂ) : Prop :=
  degreeSeries P = traceSeries t * P

lemma SeriesRec.coeff {P : PowerSeries ℂ} {t : ℕ → ℂ} (h : SeriesRec P t) (k : ℕ) :
    (k : ℂ) * PowerSeries.coeff k P =
      ∑ j ∈ Icc 1 k, t j * PowerSeries.coeff (k-j) P := by
  have he := congrArg (PowerSeries.coeff k) h
  rw [degreeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  rw [he]
  have hr : range k.succ = insert 0 (Icc 1 k) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hr, sum_insert (by simp)]
  simp only [traceSeries, PowerSeries.coeff_mk, ite_true, zero_mul, zero_add]
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hj).1)]

lemma degreeSeries_mul (P Q : PowerSeries ℂ) :
    degreeSeries (P * Q) = degreeSeries P * Q + P * degreeSeries Q := by
  apply PowerSeries.ext
  intro k
  simp only [degreeSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  rw [← mem_antidiagonal.mp hij, Nat.cast_add]
  ring

lemma traceSeries_add (t u : ℕ → ℂ) :
    traceSeries (fun j => t j + u j) = traceSeries t + traceSeries u := by
  apply PowerSeries.ext
  intro j
  by_cases hj : j = 0 <;> simp [traceSeries, hj]

lemma traceSeries_sub (t u : ℕ → ℂ) :
    traceSeries (fun j => t j - u j) = traceSeries t - traceSeries u := by
  apply PowerSeries.ext
  intro j
  by_cases hj : j = 0 <;> simp [traceSeries, hj]

lemma SeriesRec.mul {P Q : PowerSeries ℂ} {t u : ℕ → ℂ}
    (hp : SeriesRec P t) (hq : SeriesRec Q u) :
    SeriesRec (P * Q) (fun j => t j + u j) := by
  unfold SeriesRec at *
  rw [degreeSeries_mul, hp, hq, traceSeries_add]
  ring

lemma SeriesRec.remove {P Q : PowerSeries ℂ} {t u : ℕ → ℂ}
    (hp : SeriesRec (P * Q) t) (hq : SeriesRec Q u) (hn : Q ≠ 0) :
    SeriesRec P (fun j => t j - u j) := by
  unfold SeriesRec at *
  apply mul_right_cancel₀ hn
  rw [degreeSeries_mul, hq] at hp
  rw [traceSeries_sub, eq_sub_of_add_eq hp]
  ring

lemma SeriesRec.congr {P : PowerSeries ℂ} {t u : ℕ → ℂ}
    (hp : SeriesRec P t) (htu : ∀ j, 0 < j → t j = u j) :
    SeriesRec P u := by
  have h : traceSeries t = traceSeries u := by
    apply PowerSeries.ext
    intro j
    by_cases hj : j = 0
    · simp [traceSeries, hj]
    simp [traceSeries, hj, htu j (Nat.pos_of_ne_zero hj)]
  unfold SeriesRec at *
  rwa [← h]

lemma SeriesRec.quotient {P Q : PowerSeries ℂ} {t u : ℕ → ℂ}
    (hp : SeriesRec P t) (hq : SeriesRec Q u) (hn : PowerSeries.constantCoeff Q ≠ 0) :
    SeriesRec (P * Q⁻¹) (fun j => t j - u j) := by
  refine SeriesRec.remove (Q := Q) ?_ hq (fun h => hn (by rw [h, map_zero]))
  rwa [mul_assoc, PowerSeries.inv_mul_cancel _ hn, mul_one]

lemma SeriesRec.one : SeriesRec 1 (fun _ => 0) := by
  unfold SeriesRec
  rw [mul_one]
  apply PowerSeries.ext
  intro k
  by_cases hk : k = 0 <;> simp [degreeSeries, traceSeries, hk]

lemma SeriesRec.sparse (d : ℕ) (a : ℂ) (hd : 0 < d) :
    SeriesRec (1 + PowerSeries.C a * PowerSeries.X ^ d)
      (fun j => if d ∣ j then -((d : ℂ) * (-a)^(j / d)) else 0) := by
  unfold SeriesRec
  apply PowerSeries.ext
  intro k
  rw [degreeSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  conv_rhs => rw [mul_add, mul_one, ← mul_assoc, map_add, PowerSeries.coeff_mul_X_pow']
  rcases lt_trichotomy k d with h | h | h
  · rw [ite_eq_right (not_le.mpr h), add_zero]
    by_cases hk : k = 0
    · simp [hk, Ne.symm hd.ne', traceSeries]
    have hnd : ¬ d ∣ k := fun hdk => (not_le.mpr h) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdk)
    simp [traceSeries, hk, h.ne, hnd]
  · subst k
    simp [traceSeries, hd.ne', Nat.div_self hd]
  · have he : k = (k - d) + d := (Nat.sub_add_cancel h.le).symm
    rw [ite_eq_left h.le, PowerSeries.coeff_mul_C]
    generalize hu : k - d = u
    have hu' : u ≠ 0 := by omega
    have hk : k ≠ 0 := by omega
    have hdu : k / d = u / d + 1 := by rw [he, ← hu, Nat.add_div_right _ hd]
    have hdv : d ∣ k ↔ d ∣ u := by rw [he, ← hu, Nat.dvd_add_self_right]
    simp only [traceSeries, PowerSeries.coeff_mk, ite_eq_right hk, ite_eq_right hu',
      ite_eq_right h.ne', hdv, hdu]
    split_ifs <;> ring

open Polynomial

theorem euler_series_rec {ι : Type} (s : Finset ι) (d : ι → ℕ) (a : ι → ℂ)
    (hd : ∀ i ∈ s, 0 < d i) :
    SeriesRec ((∏ i ∈ s, (1 + C (a i) * X ^ d i) : Polynomial ℂ) : PowerSeries ℂ)
      (eulerTrace s d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, Polynomial.coe_one]
    exact SeriesRec.one.congr fun j _ => by simp [eulerTrace]
  | @insert i s hi ih =>
    rw [prod_insert hi, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    refine ((SeriesRec.sparse (d i) (a i) (hd i (mem_insert_self _ _))).mul
      (ih fun j hj => hd j (mem_insert_of_mem hj))).congr ?_
    intro j _
    simp only [eulerTrace, sum_insert hi]

theorem euler_rec {ι : Type} (s : Finset ι) (d : ι → ℕ) (a : ι → ℂ)
    (hd : ∀ i ∈ s, 0 < d i) (k : ℕ) :
    let P : Polynomial ℂ := ∏ i ∈ s, (1 + C (a i) * X ^ d i)
    (k : ℂ) * P.coeff k = ∑ j ∈ Finset.Icc 1 k, eulerTrace s d a j * P.coeff (k-j) := by
  simpa only [Polynomial.coeff_coe] using (euler_series_rec s d a hd).coeff k

theorem euler_coeff_zero {ι : Type} (s : Finset ι) (d : ι → ℕ) (a : ι → ℂ)
    (hd : ∀ i ∈ s, 0 < d i) :
    (∏ i ∈ s, (1 + C (a i) * X ^ d i) : Polynomial ℂ).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  exact prod_eq_one fun i hi => by simp [(hd i hi).ne']

theorem SeriesRec.remove_linear {m : ℕ} {P : PowerSeries ℂ} {t : ℕ → ℂ}
    (hp : SeriesRec P t) (h0 : PowerSeries.coeff 0 P = 1) (z : Fin m → ℂ) :
    let V : Polynomial ℂ := ∏ i, (1 + Polynomial.C (-z i) * Polynomial.X ^ 1)
    ∃ A : PowerSeries ℂ, P = (V : PowerSeries ℂ) * A ∧ PowerSeries.coeff 0 A = 1 ∧
      SeriesRec A (fun j => t j + ∑ i, (z i)^j) := by
  intro V
  let W : PowerSeries ℂ := V
  have hd : ∀ _i ∈ (univ : Finset (Fin m)), 0 < (1 : ℕ) := fun _ _ => Nat.zero_lt_one
  have hw : PowerSeries.constantCoeff W = 1 := by
    rw [show W = (V : PowerSeries ℂ) from rfl, Polynomial.constantCoeff_coe]
    exact euler_coeff_zero univ (fun _ => 1) (fun i => -z i) hd
  have hn : PowerSeries.constantCoeff W ≠ 0 := by rw [hw]; exact one_ne_zero
  have he : P = W * (P * W⁻¹) := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hn, mul_one]
  refine ⟨P * W⁻¹, he, ?_, ?_⟩
  · rw [he, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hw, one_mul] at h0
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · refine (hp.quotient (euler_series_rec univ (fun _ => 1) (fun i => -z i) hd) hn).congr ?_
    intro j _
    simp [eulerTrace, sum_neg_distrib]

end FullMoment

namespace FullMoment
open Finset

def LogRec (a t : ℕ → ℂ) : Prop :=
  a 0 = 1 ∧ ∀ k : ℕ, (k : ℂ) * a k = ∑ j ∈ Icc 1 k, t j * a (k-j)

lemma rec_step {a t : ℕ → ℂ} (h : LogRec a t) {k : ℕ} (hk : 0 < k)
    (W R : ℝ) (hW : 0 ≤ W) (hR : 0 < R)
    (ih : ∀ i < k, ‖a i‖ ≤ W * R^i)
    (ht : ∑ j ∈ Icc 1 k, ‖t j‖ / R^j ≤ (k : ℝ)) :
    ‖a k‖ ≤ W * R^k := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
  rw [← Complex.norm_natCast, ← norm_mul, h.2 k, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ W * R^k))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (ih (k-j) (by omega)) (norm_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_of_eq (by
    calc
      _ = ‖t j‖ * (W * (R^(k-j) * R^j)) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj₂])

lemma rec_basic {a t : ℕ → ℂ} (h : LogRec a t) {D : ℝ} (hD : 0 < D)
    (ht : ∀ j : ℕ, 1 ≤ j → ‖t j‖ ≤ D^j) (k : ℕ) :
    ‖a k‖ ≤ D^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · simp [hk, h.1]
    rw [← one_mul (D^k)]
    refine rec_step h (Nat.pos_of_ne_zero hk) 1 D zero_le_one hD
      (fun i hi => by simpa using ih i hi) ?_
    refine le_trans (b := ∑ _j ∈ Icc 1 k, (1 : ℝ)) (sum_le_sum fun j hj => ?_) ?_
    · exact (div_le_one (by positivity)).mpr (ht j (mem_Icc.mp hj).1)
    · simp [Nat.card_Icc]

lemma trace_cut (D B R δ : ℝ) (hD : 0 < D) (hR : 3 < R) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n L : ℕ) (t : ℕ → ℂ),
      (∀ j : ℕ, 1 ≤ j → ‖t j‖ ≤ D^j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ L → ‖t j‖ ≤ (n+1 : ℝ) * (B * ((j:ℝ)^2 * 3^j))) →
      ∀ k : ℕ, k ≤ L → ∑ j ∈ Icc 1 k, ‖t j‖ / R^j ≤ A + δ * n := by
  have hR₀ : 0 < R := by linarith
  let w := fun j : ℕ => B * ((j:ℝ)^2 * (3/R)^j)
  have hw : Summable w := by
    apply Summable.mul_left
    exact summable_pow_mul_geometric_of_norm_lt_one 2 (by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_lt_one hR₀).mpr hR)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hw δ hδ
  refine ⟨(∑ j ∈ s, D^j / R^j) + δ, by positivity, fun n L t ht hbig k hk => ?_⟩
  rw [← sum_inter_add_sum_sdiff (Icc 1 k) s]
  refine le_trans (b := (∑ j ∈ s, D^j / R^j) + (n+1:ℝ) * δ) ?_ (by linarith)
  apply add_le_add
  · refine le_trans (b := ∑ j ∈ Icc 1 k ∩ s, D^j / R^j) (sum_le_sum fun j hj => ?_) ?_
    · exact div_le_div_of_nonneg_right (ht j (mem_Icc.mp (mem_inter.mp hj).1).1) (by positivity)
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  · have hv : ∑ j ∈ Icc 1 k \ s, w j ≤ δ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hs _ sdiff_disjoint).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ n+1))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp (mem_sdiff.mp hj).1
    refine (div_le_div_of_nonneg_right (hbig j hj₁ (hj₂.trans hk))
      (by positivity : 0 ≤ R^j)).trans ?_
    unfold w
    rw [div_pow]
    exact le_of_eq (by ring)

lemma rec_scaled (D B R η : ℝ) (hD : 0 < D) (hR : 3 < R) (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (n L : ℕ) (a t : ℕ → ℂ), LogRec a t →
      (∀ j : ℕ, 1 ≤ j → ‖t j‖ ≤ D^j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ L → ‖t j‖ ≤ (n+1 : ℝ) * (B * ((j:ℝ)^2 * 3^j))) →
      ∀ k : ℕ, k ≤ L → ‖a k‖ ≤ M * (3:ℝ)^(η * n) * R^k := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 3)
  let δ := η / ((d:ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA, hw⟩ := trace_cut D B R δ hD hR hδ
  have hR' : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hm : 1 ≤ (3:ℝ)^((d:ℝ) * A) := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨_, hm, fun n L a t ha ht hb k => ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkL
    by_cases hk : (k:ℝ) ≤ A + δ * n
    · refine (rec_basic ha hD ht k).trans ?_
      refine le_trans (pow_le_pow_left₀ hD.le hd.le k) ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR'))
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3), ← Real.rpow_natCast (3:ℝ) d,
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hdη : (d:ℝ) * δ ≤ η := by
        unfold δ
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
        (by linarith [mul_le_mul_of_nonneg_right hdη (Nat.cast_nonneg n)])
    · have hk' := lt_of_not_ge hk
      have hz : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) hk'
      exact rec_step ha (by exact_mod_cast hz) _ R (by positivity) hR₀
        (fun i hi => ih i hi (hi.le.trans hkL)) ((hw n L t ht hb k hkL).trans hk'.le)

end FullMoment

namespace FullMoment
open Polynomial Finset

set_option maxHeartbeats 850000 in
lemma linear_cost {m L : ℕ} {z : Fin m → ℂ} {Z W R : ℝ}
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ Z)
    (A : PowerSeries ℂ) (ha : ∀ k : ℕ, k ≤ L → ‖PowerSeries.coeff k A‖ ≤ W * R^k)
    (s : Finset (Fin m)) (k : ℕ) (hk : k ≤ L) :
    ‖PowerSeries.coeff k (((∏ i ∈ s, (1 + C (-z i) * X ^ 1) : Polynomial ℂ) : PowerSeries ℂ) * A)‖
      ≤ (1 + Z)^s.card * (W * R^k) := by
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using ha k hk
  | @insert i s hi ih =>
    let U := (((∏ j ∈ s, (1 + C (-z j) * X ^ 1) : Polynomial ℂ) : PowerSeries ℂ) * A)
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ' (1+Z), Polynomial.coe_mul,
      mul_assoc _ _ A]
    change ‖PowerSeries.coeff k (((1 + C (-z i) * X ^ 1 : Polynomial ℂ) : PowerSeries ℂ) * U)‖ ≤ _
    rw [Polynomial.coe_add, Polynomial.coe_one, pow_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
      mul_assoc (1+Z), add_mul (1:ℝ), one_mul]
    refine (norm_add_le _ _).trans (add_le_add (ih k hk) ?_)
    rw [norm_mul, norm_neg]
    refine mul_le_mul (hz i) ?_ (norm_nonneg _) hZ
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, norm_zero]
      positivity
    | succ t =>
      rw [PowerSeries.coeff_succ_X_mul]
      exact (ih t (by omega)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hR (by omega : t ≤ t+1)) hW) (by positivity))

theorem corrected_coeff_bound (D B Z C₀ ε : ℝ) (m₀ : ℕ)
    (hD : 0 < D) (hZ : 0 ≤ Z) (hC : 0 < C₀) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L m : ℕ) (P : PowerSeries ℂ) (t : ℕ → ℂ) (z : Fin m → ℂ),
      (L:ℝ) ≤ C₀ * n → m ≤ m₀ → (∀ i, ‖z i‖ ≤ Z) →
      SeriesRec P t → PowerSeries.coeff 0 P = 1 →
      (∀ j : ℕ, 1 ≤ j → ‖t j + ∑ i, (z i)^j‖ ≤ D^j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ L →
        ‖t j + ∑ i, (z i)^j‖ ≤ (n+1 : ℝ) * (B * ((j:ℝ)^2 * 3^j))) →
      ‖PowerSeries.coeff L P‖ ≤ M * (3:ℝ)^((L:ℝ) + ε * n) := by
  let η := ε / 2
  let R := (3:ℝ)^(1 + η/C₀)
  have hη : 0 < η := by unfold η; positivity
  have hR : 3 < R := by
    unfold R
    nth_rw 1 [← Real.rpow_one 3]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [show 0 < η/C₀ by positivity])
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨M,hM,hm⟩ := rec_scaled D B R η hD hR hη
  refine ⟨(1+Z)^m₀ * M, by positivity, fun n L m P t z hL hmo hz hp h0 hs hb => ?_⟩
  obtain ⟨A,hpA,h0A,hA⟩ := hp.remove_linear h0 z
  have hlog : LogRec (fun k => PowerSeries.coeff k A) (fun j => t j + ∑ i, z i ^ j) :=
    ⟨h0A, hA.coeff⟩
  rw [hpA]
  refine (linear_cost hZ (by positivity) hR₁ hz A (hm n L _ _ hlog hs hb) univ L le_rfl).trans ?_
  rw [card_univ, Fintype.card_fin, mul_assoc ((1+Z)^m₀), mul_assoc M]
  refine mul_le_mul (pow_le_pow_right₀ (by linarith) hmo)
    (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ M)) (by positivity) (by positivity)
  unfold R
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hmL : η / C₀ * L ≤ η * n := by
    refine (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ η / C₀)).trans ?_
    exact le_of_eq (by field_simp)
  unfold η at hmL ⊢
  linarith

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

lemma bad_degree_sum (L : ℕ) {Δ : Poly} (hΔ : Δ ≠ 0) :
    (∑ p ∈ (primesUp L).filter (fun p => p ∣ Δ), (p.natDegree : ℝ)) ≤ Δ.natDegree := by
  have h : (primesUp L).filter (fun p => p ∣ Δ) ⊆
      (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset := by
    intro p hp
    obtain ⟨ha, hd⟩ := mem_filter.mp hp
    obtain ⟨hm, hi, _⟩ := primesUp_mem.mp ha
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hΔ).mpr ⟨hi, hm, hd⟩)
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (sum_le_sum_of_subset_of_nonneg h ?_) (distinct_degrees hΔ)
  exact fun _ _ _ => Nat.zero_le _

lemma prime_trace_weights (L j : ℕ) :
    (∑ p ∈ primesUp L, if p.natDegree ≤ j then (3 : ℝ)^(j-p.natDegree) else 0) ≤
      (j : ℝ) * 3^j := by
  let s := (primesUp L).filter (fun p => p.natDegree ≤ j)
  have ht (p : Poly) (hp : p ∈ s) : p.natDegree ∈ Icc 1 j := by
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(primesUp_mem.mp hp).2.1.natDegree_pos, hd⟩
  rw [← sum_filter, ← sum_fiberwise_of_maps_to' ht (fun d => (3 : ℝ)^(j-d))]
  refine le_trans (b := ∑ _d ∈ Icc 1 j, (3 : ℝ)^j) (sum_le_sum ?_) ?_
  · intro d hd
    have hc : (s.filter fun p => p.natDegree = d).card ≤ 3 ^ d := by
      refine (card_le_card ?_).trans (primesUp_card L d)
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, he⟩
    rw [sum_const, nsmul_eq_mul]
    refine le_trans (b := (3 : ℝ) ^ d * (3 : ℝ) ^ (j-d))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) ?_
    rw [← pow_add, Nat.add_sub_of_le (mem_Icc.mp hd).2]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

lemma higher_trace_power {x K : ℝ} {d j : ℕ} (hx : 0 ≤ x)
    (htr : x ≤ 3^d) (hpr : x ≤ K * (3 : ℝ) ^ ((d : ℝ)/2))
    (hdj : d ∣ j) (hlt : d < j) :
    x ^ (j / d) ≤ K^2 * 3^(j-d) := by
  have he := Nat.mul_div_cancel' hdj
  have hk : 2 ≤ j / d := by
    by_contra ha
    have : d * (j / d) ≤ d * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have he' : d + d * (j / d - 2) = j - d := by
    have h : d * (2 + (j / d - 2)) = j := by rw [Nat.add_sub_of_le hk, he]
    rw [mul_add, mul_two] at h
    omega
  have hs : x^2 ≤ K^2 * 3^d := by
    refine (pow_le_pow_left₀ hx hpr 2).trans ?_
    rw [mul_pow, sq ((3 : ℝ)^((d : ℝ)/2)),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_halves, Real.rpow_natCast]
  calc
    _ = x^2 * x^(j/d-2) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ ≤ K^2 * 3^d * (3^d)^(j/d-2) := mul_le_mul hs (pow_le_pow_left₀ hx htr _) (by positivity)
      (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_mul, ← pow_add, he']

lemma euler_trace_remainder {ι : Type} [Fintype ι] (b : ι → Poly) (Δ : Poly)
    (hΔ : Δ ≠ 0) (K : ℝ) (hpr : ∀ p : Poly, p.Monic → Irreducible p → ¬ p ∣ Δ →
      |symSum b p| ≤ K * (3 : ℝ)^((p.natDegree : ℝ)/2))
    (L j : ℕ) (hj : 1 ≤ j) :
    ‖eulerTrace (primesUp L) Polynomial.natDegree (fun p => (symSum b p : ℂ)) j -
      (j : ℂ) * ∑ p ∈ (primesUp L).filter (fun p => p.natDegree = j ∧ ¬ p ∣ Δ),
        (symSum b p : ℂ)‖ ≤
    ((Δ.natDegree : ℝ) + K^2) * ((j : ℝ)^2 * 3^j) := by
  rw [eulerTrace, sum_filter, mul_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ p ∈ primesUp L,
      ((if p ∣ Δ then (p.natDegree : ℝ) * 3^j else 0) + (j : ℝ) * K^2 *
         (if p.natDegree ≤ j then (3 : ℝ)^(j-p.natDegree) else 0))) (sum_le_sum ?_) ?_
  · intro p hp
    obtain ⟨hm, hi, _⟩ := primesUp_mem.mp hp
    by_cases hbad : p ∣ Δ
    · simp only [hbad, not_true_eq_false, and_false, ite_false, ite_true, mul_zero, sub_zero]
      apply le_add_of_le_of_nonneg _ (by split <;> positivity)
      by_cases hd : p.natDegree ∣ j
      · rw [ite_eq_left hd, norm_neg, norm_mul, norm_pow, norm_neg, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (pow_le_pow_left₀ (abs_nonneg _) (symSum_triv b p) _).trans ?_
        rw [← pow_mul, Nat.mul_div_cancel' hd]
      · rw [ite_eq_right hd, norm_zero]
        positivity
    simp only [hbad, not_false_eq_true, and_true, ite_false, zero_add]
    by_cases he : p.natDegree = j
    · rw [he, ite_eq_left (dvd_refl _), ite_eq_left rfl, Nat.div_self hj, pow_one,
        mul_neg, neg_neg, sub_self, norm_zero, ite_eq_left le_rfl]
      positivity
    rw [ite_eq_right he, mul_zero, sub_zero]
    by_cases hd : p.natDegree ∣ j
    · have hle := Nat.le_of_dvd hj hd
      rw [ite_eq_left hd, ite_eq_left hle, norm_neg, norm_mul, norm_pow, norm_neg,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (by exact_mod_cast hle)
        (higher_trace_power (abs_nonneg _) (symSum_triv b p) (hpr p hm hi hbad) hd
          (lt_of_le_of_ne hle he)) (by positivity) (by positivity)
    · rw [ite_eq_right hd, norm_zero]
      split <;> positivity
  · rw [sum_add_distrib, ← sum_filter, ← sum_mul, ← mul_sum, add_mul]
    refine add_le_add ?_ ?_
    · exact mul_le_mul (bad_degree_sum L hΔ)
        (le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (by exact_mod_cast hj : (1 : ℝ) ≤ j))) (by positivity) (by positivity)
    · refine (mul_le_mul_of_nonneg_left (prime_trace_weights L j) (by positivity :
        0 ≤ (j : ℝ) * K^2)).trans ?_
      exact le_of_eq (by ring)

lemma euler_trace_crude {ι : Type} [Fintype ι] (b : ι → Poly)
    (L j : ℕ) (hj : 1 ≤ j) :
    ‖eulerTrace (primesUp L) Polynomial.natDegree (fun p => (symSum b p : ℂ)) j‖ ≤
      (36 : ℝ)^j := by
  unfold eulerTrace
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ p ∈ primesUp L, ((j : ℝ) * 3^j) *
    (if p.natDegree ≤ j then (3 : ℝ)^(j-p.natDegree) else 0)) (sum_le_sum ?_) ?_
  · intro p _
    by_cases hd : p.natDegree ∣ j
    · have hle := Nat.le_of_dvd hj hd
      rw [ite_eq_left hd, ite_eq_left hle, norm_neg, norm_mul, norm_pow, norm_neg,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)))
      refine mul_le_mul (by exact_mod_cast hle) ?_ (by positivity) (by positivity)
      refine (pow_le_pow_left₀ (abs_nonneg _) (symSum_triv b p) _).trans ?_
      rw [← pow_mul, Nat.mul_div_cancel' hd]
    · rw [ite_eq_right hd, norm_zero]
      split <;> positivity
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (prime_trace_weights L j) (by positivity :
      0 ≤ (j : ℝ) * 3^j)).trans ?_
    have h : (j : ℝ) * 3^j ≤ 6^j := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    refine (mul_le_mul h h (by positivity) (by positivity)).trans ?_
    rw [← mul_pow, show (6 : ℝ) * 6 = 36 by norm_num]

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

noncomputable def primeTerm {ι : Type} [Fintype ι] (b : ι → Poly) (Δ : Poly) (L j : ℕ) : ℂ :=
  (j : ℂ) * ∑ p ∈ (primesUp L).filter (fun p => p.natDegree = j ∧ ¬ p ∣ Δ),
    (symSum b p : ℂ)

lemma corrected_crude {m m₀ : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) {z : Fin m → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ Z) (hm : m ≤ m₀) (t : ℂ) (j : ℕ) (hj : 1 ≤ j)
    (ht : ‖t‖ ≤ (36:ℝ)^j) :
    ‖t + ∑ i, (z i)^j‖ ≤ (((m₀:ℝ)+1) * (36+Z))^j := by
  refine (norm_add_le _ _).trans ?_
  have hlarge : 0 ≤ 36+Z := by linarith
  have hb : ‖∑ i, (z i)^j‖ ≤ (m:ℝ) * (36+Z)^j := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _i : Fin m, (36+Z)^j) (sum_le_sum fun i _ => ?_) ?_
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hz i).trans (by linarith)) j
    · simp
  rw [mul_pow]
  have hp : 1 + (m:ℝ) ≤ ((m₀:ℝ)+1)^j := by
    refine le_trans (b := ((m₀:ℝ)+1)^1) ?_ (pow_le_pow_right₀ (by simp) hj)
    rw [pow_one, add_comm]
    exact add_le_add (by exact_mod_cast hm) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (pow_nonneg hlarge _))
  rw [add_mul, one_mul]
  exact add_le_add (ht.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)) hb

theorem prime_to_coeff (C₀ ε D K A Z : ℝ) (m₀ : ℕ)
    (hC : 0 < C₀) (hε : 0 < ε) (hZ : 0 ≤ Z) :
    ∃ M : ℝ, 0 < M ∧ ∀ {ι : Type} [Fintype ι] (b : ι → Poly)
      (n L m : ℕ) (Δ : Poly) (z : Fin m → ℂ),
      (L : ℝ) ≤ C₀ * n → Δ ≠ 0 → (Δ.natDegree : ℝ) ≤ D * n →
      m ≤ m₀ → (∀ i, ‖z i‖ ≤ Z) →
      (∀ p : Poly, p.Monic → Irreducible p → ¬ p ∣ Δ →
        |symSum b p| ≤ K * (3 : ℝ)^((p.natDegree : ℝ)/2)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ L → ‖primeTerm b Δ L j + ∑ i, (z i)^j‖ ≤
        (n+1 : ℝ) * (A * ((j:ℝ)^2 * 3^j))) →
      |∑ Q ∈ mods L, symSum b Q| ≤ M * (3:ℝ)^((L:ℝ) + ε * n) := by
  obtain ⟨M,hM,hb⟩ := corrected_coeff_bound (((m₀:ℝ)+1) * (36+Z))
    (|D|+K^2+A) Z C₀ ε m₀ (by positivity) hZ hC hε
  refine ⟨M,hM,?_⟩
  intro ι _ b n L m Δ z hL hΔ hd hm hz hpr ht
  let a := fun p => (symSum b p : ℂ)
  have hpos : ∀ p ∈ primesUp L, 0 < p.natDegree :=
    fun _ hp => (primesUp_mem.mp hp).2.1.natDegree_pos
  have he := euler_series_rec _ natDegree a hpos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← euler_coeff,
    ← Polynomial.coeff_coe]
  refine hb n L m _ _ z hL hm hz he ?_ ?_ ?_
  · rw [Polynomial.coeff_coe]
    exact euler_coeff_zero _ _ _ hpos
  · exact fun j hj => corrected_crude hZ hz hm _ j hj (euler_trace_crude b L j hj)
  · intro j hj hjL
    let t := eulerTrace (primesUp L) natDegree a j
    let u := primeTerm b Δ L j
    let v := ∑ i, z i ^ j
    change ‖t + v‖ ≤ _
    rw [show t+v = t-u+(u+v) by ring]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (euler_trace_remainder b Δ hΔ K hpr L j hj) (ht j hj hjL)).trans ?_
    rw [← mul_assoc ((n:ℝ)+1) A, ← add_mul, ← mul_assoc ((n:ℝ)+1) (|D|+K^2+A)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hg := hd.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg n))
    nlinarith [abs_nonneg D, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg K)]

end FullMoment

namespace FullMoment

open Finset Polynomial
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]

noncomputable def adjoinAtRoot {p : Poly} [Fact (Irreducible p)]
    (hp : p.Monic) (hcard : Fintype.card F = 3 ^ p.natDegree)
    (t : F) (ht : aeval t p = 0) : AdjoinRoot p ≃ₐ[ZMod 3] F := by
  let φ : AdjoinRoot p →ₐ[ZMod 3] F :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId (ZMod 3) F) t ht
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ (vecAdjoin p hp)
  refine AlgEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, ?_⟩)
  rw [← Fintype.card_congr (vecAdjoin p hp), Fintype.card_coe, vec_card, hcard]

lemma adjoinAtRoot_mk {p : Poly} [Fact (Irreducible p)]
    (hp : p.Monic) (hcard : Fintype.card F = 3 ^ p.natDegree)
    (t : F) (ht : aeval t p = 0) (A : Poly) :
    adjoinAtRoot hp hcard t ht (AdjoinRoot.mk p A) = aeval t A := rfl

lemma char_alg_equiv {E : Type} [Field E] [Fintype E] [Algebra (ZMod 3) E]
    [DecidableEq E] [DecidableEq F] (e : E ≃ₐ[ZMod 3] F) (x : E) :
    quadraticChar F (e x) = quadraticChar E x := by
  have hsq : IsSquare (e x) ↔ IsSquare x := by
    refine ⟨fun h => ?_, IsSquare.map e⟩
    simpa only [e.symm_apply_apply] using h.map e.symm
  have hz : e x = 0 ↔ x = 0 := map_eq_zero_iff e e.injective
  simp only [quadraticChar_apply, quadraticCharFun, hz, hsq]

noncomputable def rootSum {ι : Type} [Fintype ι] [DecidableEq F]
    (b : ι → Poly) (t : F) : ℝ :=
  ∑ x : F, (quadraticChar F (∏ i, (x + aeval t (b i))) : ℝ)

lemma symSum_eq_rootSum {ι : Type} [Fintype ι] [DecidableEq F] (b : ι → Poly)
    (p : Poly) (hp : p.Monic) (hi : Irreducible p)
    (hcard : Fintype.card F = 3 ^ p.natDegree) (t : F) (ht : aeval t p = 0) :
    symSum b p = rootSum b t := by
  have : Fact (Irreducible p) := ⟨hi⟩
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ (vecAdjoin p hp)
  let : DecidableEq (AdjoinRoot p) := Classical.decEq _
  let e := adjoinAtRoot hp hcard t ht
  unfold symSum rootSum
  rw [← sum_attach, ← Equiv.sum_comp ((vecAdjoin p hp).trans e.toEquiv)]
  refine sum_congr rfl fun x _ => ?_
  rw [map_prod, Int.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [jacobi_prime _ p hp, ← char_alg_equiv e, map_add, map_add]
  rfl

lemma minpoly_fiber_card {p : Poly} (hp : p.Monic) (hi : Irreducible p)
    (hcard : Fintype.card F = 3 ^ p.natDegree) :
    (univ.filter fun t : F => minpoly (ZMod 3) t = p).card = p.natDegree := by
  let φ := algebraMap (ZMod 3) F
  have he : (univ.filter fun t : F => minpoly (ZMod 3) t = p) =
      (p.map φ).roots.toFinset := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Multiset.mem_toFinset,
      mem_roots (hp.map φ).ne_zero, IsRoot.def, φ, eval_map_algebraMap]
    exact ⟨fun h => by rw [← h, minpoly.aeval], fun h =>
      (minpoly.eq_of_irreducible_of_monic hi h hp).symm⟩
  have hd : p ∣ X ^ Fintype.card F - X := by
    have h := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl p.natDegree)
    rwa [Nat.card_eq_fintype_card, ZMod.card, ← hcard] at h
  have hs : (p.map φ).Splits :=
    (FiniteField.splits_X_pow_card_sub_X 3).of_dvd
      (Polynomial.map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (Polynomial.map_dvd φ hd)
  have hsep : (p.map φ).Separable := (PerfectField.separable_of_irreducible hi).map
  rw [he, Multiset.toFinset_card_of_nodup (nodup_roots hsep), splits_iff_card_roots.mp hs,
    natDegree_map]

theorem good_prime_sum {ι : Type} [Fintype ι] [DecidableEq F] (b : ι → Poly) (Δ : Poly)
    {L j : ℕ} (hj : j ≤ L) (hcard : Fintype.card F = 3 ^ j) :
    (j : ℝ) * ∑ p ∈ (primesUp L).filter (fun p => p.natDegree = j ∧ ¬ p ∣ Δ), symSum b p =
      ∑ t ∈ (univ : Finset F).filter (fun t =>
        (minpoly (ZMod 3) t).natDegree = j ∧ aeval t Δ ≠ 0), rootSum b t := by
  let S := (primesUp L).filter (fun p => p.natDegree = j ∧ ¬ p ∣ Δ)
  have he : ((univ : Finset F).filter fun t =>
      (minpoly (ZMod 3) t).natDegree = j ∧ aeval t Δ ≠ 0) =
      univ.filter fun t : F => minpoly (ZMod 3) t ∈ S := by
    ext t
    have ht : IsIntegral (ZMod 3) t := Algebra.IsIntegral.isIntegral t
    simp only [S, mem_filter, mem_univ, true_and, primesUp_mem, minpoly.monic ht,
      minpoly.irreducible ht, minpoly.dvd_iff, ne_eq]
    exact ⟨fun h => ⟨h.1.le.trans hj, h⟩, And.right⟩
  rw [he, ← sum_fiberwise_eq_sum_filter, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hmem, hd, _⟩ := mem_filter.mp hp
  obtain ⟨hm, hi, _⟩ := primesUp_mem.mp hmem
  have hc : Fintype.card F = 3 ^ p.natDegree := by rwa [hd]
  rw [← hd, ← minpoly_fiber_card hm hi hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  exact symSum_eq_rootSum b p hm hi hc t (by rw [← (mem_filter.mp ht).2, minpoly.aeval])

theorem good_prime_sum_complex {ι : Type} [Fintype ι] [DecidableEq F] (b : ι → Poly) (Δ : Poly)
    {L j : ℕ} (hj : j ≤ L) (hcard : Fintype.card F = 3 ^ j) :
    (j : ℂ) * ∑ p ∈ (primesUp L).filter (fun p => p.natDegree = j ∧ ¬ p ∣ Δ),
        (symSum b p : ℂ) =
      ∑ t ∈ (univ : Finset F).filter (fun t =>
        (minpoly (ZMod 3) t).natDegree = j ∧ aeval t Δ ≠ 0), (rootSum b t : ℂ) := by
  exact_mod_cast congrArg Complex.ofReal (good_prime_sum b Δ hj hcard)

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F] [DecidableEq F]
variable {r : ℕ}

omit [Fintype F] [DecidableEq F] in
lemma eval_separated (b : Fin (2*r) → Poly) (Δ : Poly)
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (t : F) (ht : aeval t Δ ≠ 0) (i k : Fin (2*r)) :
    aeval t (b i) = aeval t (b k) ↔ b i = b k := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply hsep (minpoly (ZMod 3) t) (fun hd => ht (minpoly.dvd_iff.mp hd))
  rw [minpoly.dvd_iff, map_sub, h, sub_self]

omit [Fintype F] in
lemma eval_fiber (b : Fin (2*r) → Poly) (Δ : Poly)
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (t : F) (ht : aeval t Δ ≠ 0) (k : Fin (2*r)) :
    (univ.filter fun i => aeval t (b i) = aeval t (b k)) =
      (univ.filter fun i => b i = b k) :=
  filter_congr fun i _ => eval_separated b Δ hsep t ht i k

omit [Fintype F] in
lemma odd_after_aeval (b : Fin (2*r) → Poly) (Δ : Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (t : F) (ht : aeval t Δ ≠ 0) :
    ¬ ∀ y : F, Even ((univ.filter fun i => aeval t (b i) = y).card) := by
  intro hall
  apply hodd
  intro y
  by_cases hy : ∃ k, b k = y
  · obtain ⟨k, rfl⟩ := hy
    rw [← eval_fiber b Δ hsep t ht k]
    exact hall _
  · have hy' : ∀ i, b i ≠ y := not_exists.mp hy
    simp [hy']

lemma rootSum_good {j : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (hc : Fintype.card F = 3 ^ j) (t : F) (ht : aeval t Δ ≠ 0) :
    |rootSum b t| ≤ 33 * (r : ℝ) * (3:ℝ)^((j:ℝ)/2) := by
  have hchar : ringChar F = 3 := by
    have : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
    exact ringChar.eq F 3
  refine (Chowla02.moment_local hchar (fun i => aeval t (b i))
    (odd_after_aeval b Δ hodd hsep t ht)).trans ?_
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), mul_one_div]

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]

lemma minpoly_degree_dvd {j : ℕ} (hc : Fintype.card F = 3 ^ j) (x : F) :
    (minpoly (ZMod 3) x).natDegree ∣ j := by
  have h := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod 3) x)
  rw [h.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card,
    ZMod.card, ← hc, minpoly.dvd_iff]
  simp [FiniteField.pow_card]

lemma minpoly_degree_le {j : ℕ} (hc : Fintype.card F = 3 ^ j) (x : F) :
    (minpoly (ZMod 3) x).natDegree ≤ j := by
  have hj : 0 < j := by
    by_contra! hz
    have h := Fintype.one_lt_card (α := F)
    rw [hc, Nat.eq_zero_of_le_zero hz, pow_zero] at h
    exact (lt_irrefl _ h)
  exact Nat.le_of_dvd hj (minpoly_degree_dvd hc x)

lemma minpoly_degree_roots (t : F) :
    t ^ (3 ^ (minpoly (ZMod 3) t).natDegree : ℕ) = t := by
  have h := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod 3) t)
  have hd := h.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
    (dvd_refl (minpoly (ZMod 3) t).natDegree)
  rw [Nat.card_eq_fintype_card, ZMod.card, minpoly.dvd_iff] at hd
  simpa [sub_eq_zero] using hd

lemma proper_points_card {j : ℕ} (hc : Fintype.card F = 3 ^ j) :
    ((univ : Finset F).filter (fun t => (minpoly (ZMod 3) t).natDegree < j)).card ≤
      j * 3 ^ (j/2) := by
  let s := (univ : Finset F).filter (fun t => (minpoly (ZMod 3) t).natDegree < j)
  let d := fun t : F => (minpoly (ZMod 3) t).natDegree
  have h (x : F) (hx : x ∈ s) : d x ∈ Icc 1 (j/2) := by
    apply mem_Icc.mpr
    refine ⟨(minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod 3) x)).natDegree_pos, ?_⟩
    have hlt : d x < j := (mem_filter.mp hx).2
    have hd : d x ∣ j := minpoly_degree_dvd hc x
    have h2 : 2 ≤ j / d x := by
      by_contra hn
      have h' : d x * (j / d x) ≤ d x * 1 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_div_cancel' hd, mul_one] at h'
      omega
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
      ((Nat.mul_le_mul_left _ h2).trans (Nat.mul_div_cancel' hd).le)
  rw [card_eq_sum_card_fiberwise h]
  refine le_trans (b := ∑ _m ∈ Icc 1 (j/2), 3 ^ (j/2)) (sum_le_sum ?_) ?_
  · intro m hm
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
    have hpow : 1 < (3 : ℕ)^m := Nat.one_lt_pow (by omega) (by decide)
    refine le_trans (b := (3 : ℕ)^m) ?_ (Nat.pow_le_pow_right (by decide) hle)
    rw [← natDegree_X_pow_sub_X (R := F) hpow]
    apply card_le_degree_of_subset_roots
    intro t ht
    have he : (minpoly (ZMod 3) t).natDegree = m := (mem_filter.mp ht).2
    rw [mem_roots (X_pow_sub_X_ne_zero hpow), IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero, ← he]
    exact minpoly_degree_roots t
  · rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)

lemma proper_points_error {ι : Type} [Fintype ι] [DecidableEq F] {j : ℕ}
    (b : ι → Poly) (Δ : Poly) (K : ℝ) (hK : 0 ≤ K)
    (hc : Fintype.card F = 3 ^ j)
    (hgood : ∀ t : F, aeval t Δ ≠ 0 → |rootSum b t| ≤ K * (3 : ℝ)^((j : ℝ)/2)) :
    ‖(∑ t ∈ (univ : Finset F).filter (fun t =>
      (minpoly (ZMod 3) t).natDegree = j ∧ aeval t Δ ≠ 0), (rootSum b t : ℂ)) -
      ∑ t ∈ (univ : Finset F).filter (fun t => aeval t Δ ≠ 0), (rootSum b t : ℂ)‖ ≤
    (j : ℝ) * K * 3^j := by
  let s := (univ : Finset F).filter (fun t => aeval t Δ ≠ 0)
  let e := fun t : F => (minpoly (ZMod 3) t).natDegree = j
  let f := fun t : F => (rootSum b t : ℂ)
  let u := s.filter (fun t => ¬ e t)
  have he : (univ : Finset F).filter (fun t =>
      (minpoly (ZMod 3) t).natDegree = j ∧ aeval t Δ ≠ 0) = s.filter e := by
    ext t
    simp [s, e, and_comm]
  change ‖_ - ∑ t ∈ s, f t‖ ≤ _
  rw [he, ← sum_filter_add_sum_filter_not s e f, sub_add_cancel_left, norm_neg]
  have hu : u.card ≤ j * 3 ^ (j/2) := by
    apply le_trans _ (proper_points_card hc)
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (minpoly_degree_le hc x)
      (mem_filter.mp hx).2⟩
  have hu' : (u.card : ℝ) ≤ j * (3 : ℝ)^((j : ℝ)/2) := by
    refine le_trans (b := (j : ℝ) * 3^(j/2 : ℕ)) (by exact_mod_cast hu) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self j 2
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _t ∈ u, K * (3 : ℝ)^((j : ℝ)/2)) (sum_le_sum ?_) ?_
  · intro t ht
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hgood t (mem_filter.mp (mem_filter.mp ht).1).2
  · rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hu' (by positivity :
      0 ≤ K * (3 : ℝ)^((j : ℝ)/2))).trans ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_halves,
      Real.rpow_natCast]

lemma bad_points_card (Δ : Poly) (hΔ : Δ ≠ 0) :
    ((univ : Finset F).filter (fun t => ¬ aeval t Δ ≠ 0)).card ≤ Δ.natDegree := by
  refine le_trans (b := (Δ.map (algebraMap (ZMod 3) F)).natDegree)
    (card_le_degree_of_subset_roots ?_) natDegree_map_le
  intro t ht
  rw [mem_roots (Polynomial.map_ne_zero hΔ), IsRoot.def, eval_map_algebraMap]
  exact not_not.mp (mem_filter.mp ht).2

lemma bad_points_error {ι : Type} [Fintype ι] [DecidableEq F] {j : ℕ}
    (b : ι → Poly) (Δ : Poly) (hΔ : Δ ≠ 0) (hc : Fintype.card F = 3 ^ j) :
    ‖(∑ t ∈ (univ : Finset F).filter (fun t => aeval t Δ ≠ 0), (rootSum b t : ℂ)) -
      ∑ t : F, (rootSum b t : ℂ)‖ ≤ (Δ.natDegree : ℝ) * 3^j := by
  let f := fun t : F => (rootSum b t : ℂ)
  rw [← sum_filter_add_sum_filter_not (univ : Finset F) (fun t => aeval t Δ ≠ 0) f,
    sub_add_cancel_left, norm_neg]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _t ∈ (univ : Finset F).filter (fun t => ¬ aeval t Δ ≠ 0), (3 : ℝ)^j)
    (sum_le_sum ?_) ?_
  · intro t _
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, rootSum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans (b := ∑ _x : F, (1 : ℝ))
      (sum_le_sum fun _ _ => Chowla02.quad_abs_le_one _) ?_
    simp [hc]
  · rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast bad_points_card (F := F) Δ hΔ

lemma proper_points_error_full {ι : Type} [Fintype ι] [DecidableEq F] {j : ℕ}
    (b : ι → Poly) (Δ : Poly) (hΔ : Δ ≠ 0) (K : ℝ) (hK : 0 ≤ K)
    (hc : Fintype.card F = 3 ^ j)
    (hgood : ∀ t : F, aeval t Δ ≠ 0 → |rootSum b t| ≤ K * (3 : ℝ)^((j : ℝ)/2)) :
    ‖(∑ t ∈ (univ : Finset F).filter (fun t =>
      (minpoly (ZMod 3) t).natDegree = j ∧ aeval t Δ ≠ 0), (rootSum b t : ℂ)) -
      ∑ t : F, (rootSum b t : ℂ)‖ ≤
    ((j : ℝ) * K + Δ.natDegree) * 3^j := by
  rw [add_mul]
  rw [← sub_add_sub_cancel _ (∑ t ∈ (univ : Finset F).filter (fun t => aeval t Δ ≠ 0),
      (rootSum b t : ℂ)) _]
  exact (norm_add_le _ _).trans (add_le_add (proper_points_error b Δ K hK hc hgood)
    (bad_points_error b Δ hΔ hc))

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

noncomputable def surface {ι : Type} [Fintype ι] (b : ι → Poly) (Δ : Poly) (j : ℕ) : ℂ := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  exact ∑ t ∈ (univ : Finset (GaloisField 3 j)).filter (fun t => aeval t Δ ≠ 0), (rootSum b t : ℂ)

lemma prime_surface_error {r L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L)
    (b : Fin (2*r) → Poly) (Δ : Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k) :
    ‖primeTerm b Δ L j - surface b Δ j‖ ≤ (j:ℝ) * (33 * (r:ℝ)) * 3^j := by
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 3 j) = 3 ^ j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 j (by omega)
  rw [primeTerm, good_prime_sum_complex b Δ hjL hc]
  exact proper_points_error b Δ _ (by positivity : 0 ≤ 33 * (r:ℝ)) hc
    (rootSum_good b Δ hodd hsep hc)

lemma prime_of_surface {r n L j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L)
    (b : Fin (2*r) → Poly) (Δ : Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    {A : ℝ} (hA : 0 ≤ A) {z : ℂ}
    (hs : ‖surface b Δ j + z‖ ≤ (n+1:ℝ) * (A * 3^j)) :
    ‖primeTerm b Δ L j + z‖ ≤
      (n+1:ℝ) * ((A + 33 * (r:ℝ)) * ((j:ℝ)^2 * 3^j)) := by
  have h := prime_surface_error hj hjL b Δ hodd hsep
  rw [show primeTerm b Δ L j + z = primeTerm b Δ L j - surface b Δ j +
      (surface b Δ j + z) by ring]
  refine (norm_add_le _ _).trans ((add_le_add h hs).trans ?_)
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj₂ := one_le_pow₀ (n := 2) hj'
  have hj₃ : (j:ℝ) ≤ (n+1:ℝ)*j^2 := by
    refine le_trans (b := (j:ℝ)^2) ?_ (le_mul_of_one_le_left (by positivity) (by simp))
    nlinarith
  calc
    _ ≤ ((n+1:ℝ)*j^2) * (33 * (r:ℝ)) * 3^j + (n+1:ℝ) * (A * 3^j) * (j:ℝ)^2 := by
      exact add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hj₂)
    _ = _ := by ring

theorem surface_to_corr (r : ℕ) (C₀ ε A Z : ℝ) (m₀ : ℕ)
    (hC : 0 < C₀) (hε : 0 < ε) (hA : 0 ≤ A) (hZ : 0 ≤ Z) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (f : Fin (2*r) → ↥(vec H)),
      (L : ℝ) ≤ C₀ * n → (H : ℝ) ≤ C₀ * n → ¬evenTuple (vec H) r f →
      ∀ (Δ : Poly), Δ ≠ 0 → Δ.natDegree ≤ (2*r)^2 * H →
      (∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ (f i).val - (f k).val → (f i).val = (f k).val) →
      ∀ (m : ℕ) (z : Fin m → ℂ), m ≤ m₀ → (∀ i, ‖z i‖ ≤ Z) →
      (∀ j : ℕ, 1 ≤ j → j ≤ L →
        ‖surface (fun i => (f i).val) Δ j + ∑ i, (z i)^j‖ ≤ (n+1:ℝ) * (A * 3^j)) →
      |corr (vec H) (rows L) r rowChar f| ≤ M * (3:ℝ)^((L:ℝ) + ε * n) := by
  obtain ⟨M,hM,hm⟩ := prime_to_coeff C₀ ε ((2*(r:ℝ))^2*C₀)
    (33 * (r:ℝ)) (A+33*(r:ℝ)) Z m₀ hC hε hZ
  refine ⟨M,hM,fun n L H f hL hH ho Δ hΔ hd hsep m z hmo hz hs => ?_⟩
  have hd' : (Δ.natDegree : ℝ) ≤ (2*(r:ℝ))^2*C₀*n := by
    rw [mul_assoc]
    exact le_trans (by exact_mod_cast hd) (mul_le_mul_of_nonneg_left hH (by positivity))
  rw [corr_eq_sum]
  refine hm _ n L m Δ z hL hΔ hd' hmo hz ?_ ?_
  · exact fun p hp hi hdv => jacobi_prime_moment p hp hi _ (odd_coe f ho) (hsep p hdv)
  · exact fun j hj hjL => prime_of_surface hj hjL _ Δ (odd_coe f ho) hsep hA (hs j hj hjL)

end FullMoment

namespace FullMoment
open Finset Polynomial Chowla02
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F] [DecidableEq F]
variable {r : ℕ}

section Support
variable {X : Type*} [DecidableEq X]

noncomputable def oddSupport (b : Fin (2*r) → X) : Finset X :=
  (univ.image b).filter fun y => ¬ Even ((univ.filter fun i => b i = y).card)

lemma oddSupport_mem {b : Fin (2*r) → X} {y : X} :
    y ∈ oddSupport b ↔ ¬ Even ((univ.filter fun i => b i = y).card) := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  by_contra he
  have hy : ∀ i, b i ≠ y := fun i hi => he (mem_image.mpr ⟨i, mem_univ _, hi⟩)
  simp [hy] at h

lemma oddSupport_nonempty (b : Fin (2*r) → X)
    (hodd : ¬ ∀ y : X, Even ((univ.filter fun i => b i = y).card)) :
    (oddSupport b).Nonempty := by
  obtain ⟨y, hy⟩ := not_forall.mp hodd
  exact ⟨y, oddSupport_mem.mpr hy⟩

end Support

lemma oddSupport_card_at_eval (b : Fin (2*r) → Poly) (Δ : Poly)
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (t : F) (ht : aeval t Δ ≠ 0) :
    (momentOddRoots (fun i => aeval t (b i))).card = (oddSupport b).card := by
  let f := fun y : Poly => -aeval t y
  have he : momentOddRoots (fun i => aeval t (b i)) = (oddSupport b).image f := by
    ext x
    simp only [momentOddRoots, momentMultiplicity, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      have hx : ∃ k, -aeval t (b k) = x := by
        by_contra hx
        simp [not_exists.mp hx] at h
      obtain ⟨k, rfl⟩ := hx
      refine ⟨b k, oddSupport_mem.mpr ?_, rfl⟩
      simpa only [neg_inj, eval_fiber b Δ hsep t ht k] using h
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      simpa only [f, neg_inj, eval_fiber b Δ hsep t ht k] using oddSupport_mem.mp hy
  rw [he]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
  obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  exact (eval_separated b Δ hsep t ht i k).mp (neg_injective hxy)

omit [Algebra (ZMod 3) F] in
lemma moment_local_two (hc : ringChar F ≠ 2) (a : Fin (2*r) → F)
    (h2 : (momentOddRoots a).card = 2) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤ 1 + (r : ℝ) := by
  obtain ⟨u, v, huv, hset⟩ := card_eq_two.mp h2
  have hsum : (∑ x : F, (quadraticChar F (∏ y ∈ momentOddRoots a, (x - y)) : ℝ)) = -1 := by
    apply Complex.ofReal_injective
    rw [hset]
    simp only [prod_insert (show u ∉ ({v} : Finset F) by simp [huv]), prod_singleton, map_mul,
      Complex.ofReal_sum, Int.cast_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_neg, Complex.ofReal_one, quadratic_gram hc u v, ite_eq_right huv, zero_sub]
  simp_rw [moment_char_factor a]
  let g (x : F) := ∏ y ∈ momentEvenRoots a, (x - y)
  have hg (x : F) (hx : g x = 0) : x ∈ momentEvenRoots a := by
    obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hx
    exact (sub_eq_zero.mp he).symm ▸ hy
  refine (quad_remove_square (fun x => ∏ y ∈ momentOddRoots a, (x - y))
    g (momentEvenRoots a) hg).trans ?_
  rw [hsum, abs_neg, abs_one]
  exact add_le_add le_rfl (by exact_mod_cast (moment_root_cards a).2)

lemma rootSum_two (b : Fin (2*r) → Poly) (Δ : Poly)
    (h2 : (oddSupport b).card = 2)
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (t : F) (ht : aeval t Δ ≠ 0) :
    |rootSum b t| ≤ 1 + (r : ℝ) := by
  have : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  exact moment_local_two (by rw [ringChar.eq F 3]; decide)
    (fun i => aeval t (b i)) ((oddSupport_card_at_eval b Δ hsep t ht).trans h2)

lemma rootSum_two_total {j : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly)
    (h2 : (oddSupport b).card = 2)
    (hsep : ∀ p : Poly, ¬ p ∣ Δ → ∀ i k, p ∣ b i - b k → b i = b k)
    (hc : Fintype.card F = 3 ^ j) :
    ‖∑ t ∈ (univ : Finset F).filter (fun t => aeval t Δ ≠ 0), (rootSum b t : ℂ)‖ ≤
      (1 + (r : ℝ)) * 3^j := by
  let s := (univ : Finset F).filter (fun t => aeval t Δ ≠ 0)
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 1 + (r : ℝ)) ?_).trans ?_)
  · intro t ht
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact rootSum_two b Δ h2 hsep t (mem_filter.mp ht).2
  · rw [sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast (card_le_univ s).trans hc.le

end FullMoment

namespace FullMoment
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {r : ℕ}

lemma oddSupport_card_map {Y : Type*} [DecidableEq Y] (a : Fin (2*r) → X)
    {f : X → Y} (hf : Function.Injective f) :
    (oddSupport (fun i => f (a i))).card = (oddSupport a).card := by
  have he : oddSupport (fun i => f (a i)) = (oddSupport a).image f := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      exact mem_image.mpr ⟨a k, oddSupport_mem.mpr (by
        simpa only [hf.eq_iff] using oddSupport_mem.mp hy), rfl⟩
    · intro hy
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
      apply oddSupport_mem.mpr
      simpa only [hf.eq_iff] using oddSupport_mem.mp hk
  rw [he, card_image_of_injective _ hf]

lemma oddSupport_card_sum (a : Fin (2*r) → X) :
    (oddSupport a).card = ∑ y ∈ univ.image a,
      if ¬ Even ((univ.filter fun i => a i = y).card) then 1 else 0 := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rfl

lemma oddSupport_card_even (a : Fin (2*r) → X) : Even (oddSupport a).card := by
  have h : (oddSupport a).card +
      2 * (∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card / 2) = 2*r := by
    rw [oddSupport_card_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card := by
        refine sum_congr rfl fun y _ => ?_
        simp only [Nat.even_iff]
        split <;> omega
      _ = 2*r := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  rw [Nat.even_iff]
  omega

lemma oddSupport_two_or_large (a : Fin (2*r) → X)
    (hodd : ¬ ∀ y : X, Even ((univ.filter fun i => a i = y).card)) :
    (oddSupport a).card = 2 ∨ 4 ≤ (oddSupport a).card := by
  have h := Nat.even_iff.mp (oddSupport_card_even a)
  have hn := card_pos.mpr (oddSupport_nonempty a hodd)
  omega

lemma oddSupport_image_bound (a : Fin (2*r) → X) :
    (univ.image a).card * 2 ≤ 2*r + (oddSupport a).card := by
  have h : 2*r = ∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card := by
    rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  conv_rhs => lhs; rw [h]
  rw [oddSupport_card_sum, ← sum_add_distrib]
  change (univ.image a).card • (2 : ℕ) ≤ _
  rw [← sum_const]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨i, hi, he⟩ := mem_image.mp hy
  have hp : 0 < (univ.filter fun k => a k = y).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
  simp only [Nat.even_iff]
  split <;> omega

lemma oddSupport_two_image (a : Fin (2*r) → X) (ha : (oddSupport a).card = 2) :
    (univ.image a).card ≤ r + 1 := by
  have h := oddSupport_image_bound a
  omega

lemma oddSupport_two_count (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2*r) → X => (oddSupport a).card = 2)).card ≤
      (r+1)^(2*r) * (Fintype.card X)^(r+1) := by
  by_cases hr : r = 0
  · subst r
    simp [oddSupport]
  exact Chowla02.tuple_card_of_small_support (by omega) _
    (fun a ha => oddSupport_two_image a (mem_filter.mp ha).2)

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

theorem corr_pair (r : ℕ) (C₀ ε : ℝ) (hC : 0 < C₀) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (f : Fin (2*r) → ↥(vec H)),
      (L : ℝ) ≤ C₀*n → (H : ℝ) ≤ C₀*n → ¬evenTuple (vec H) r f →
      (oddSupport (fun i => (f i).val)).card = 2 →
      |corr (vec H) (rows L) r rowChar f| ≤ M * (3:ℝ)^((L:ℝ) + ε * n) := by
  obtain ⟨M,hM,hm⟩ := surface_to_corr r C₀ ε (1+(r:ℝ)) 0 0 hC hε
    (by positivity) le_rfl
  refine ⟨M,hM,fun n L H f hL hH ho h₂ => ?_⟩
  obtain ⟨Δ,hΔ,hd,hsep⟩ := delta_exists f
  refine hm n L H f hL hH ho Δ hΔ hd hsep 0 (fun _ => 0) le_rfl (by simp) ?_
  intro j hj _
  let : Fintype (GaloisField 3 j) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 3 j) = 3 ^ j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 j (by omega)
  simp only [univ_eq_empty, sum_empty, add_zero]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by simp : (1:ℝ) ≤ n+1))
  exact rootSum_two_total _ Δ h₂ hsep hc

end FullMoment

namespace FullMoment
open Finset
open scoped Classical

noncomputable def manyOdd (r L H : ℕ) (α : Poly → ℂ) : ℂ :=
  (∑ f ∈ univ.filter (fun f : Fin (2*r) → ↥(vec H) => 4 ≤ (oddSupport f).card),
    phase (vec H) r α f * (corr (vec H) (rows L) r rowChar f : ℂ)) /
      (((3 : ℝ)^H)^(2*r) : ℝ)

lemma odd_of_support {X : Type*} [DecidableEq X] {r : ℕ} (a : Fin (2*r) → X)
    (h : 0 < (oddSupport a).card) :
    ¬ ∀ y : X, Even ((univ.filter fun i => a i = y).card) := by
  obtain ⟨y,hy⟩ := card_pos.mp h
  exact fun he => oddSupport_mem.mp hy (he y)

lemma odd_subtype_iff {r H : ℕ} (a : Fin (2*r) → ↥(vec H)) :
    evenTuple (vec H) r a ↔ ∀ y : ↥(vec H), Even ((univ.filter fun i => a i = y).card) := by
  unfold evenTuple
  apply forall_congr'
  intro y
  refine iff_of_eq (congrArg Even (congrArg Finset.card ?_))
  ext i
  simp only [mem_filter]

lemma oddSum_split (r L H : ℕ) (α : Poly → ℂ) :
    oddSum r L H α - manyOdd r L H α =
    (∑ f ∈ univ.filter (fun f : Fin (2*r) → ↥(vec H) => (oddSupport f).card = 2),
      phase (vec H) r α f * (corr (vec H) (rows L) r rowChar f : ℂ)) /
      (((3 : ℝ)^H)^(2*r) : ℝ) := by
  let s := univ.filter (fun f : Fin (2*r) → ↥(vec H) => ¬evenTuple (vec H) r f)
  let g := fun f => phase (vec H) r α f * (corr (vec H) (rows L) r rowChar f : ℂ)
  let p := fun f : Fin (2*r) → ↥(vec H) => (oddSupport f).card = 2
  have he : s.filter p = univ.filter p := by
    ext f
    simp only [s, mem_filter, mem_univ, true_and, and_iff_right_iff_imp, p]
    rw [odd_subtype_iff]
    exact fun h => odd_of_support f (by omega)
  have hn : s.filter (fun f => ¬p f) =
      univ.filter (fun f : Fin (2*r) → ↥(vec H) => 4 ≤ (oddSupport f).card) := by
    ext f
    simp only [s, mem_filter, mem_univ, true_and, p]
    rw [odd_subtype_iff]
    exact ⟨fun h => (oddSupport_two_or_large f h.1).resolve_left h.2,
      fun h => ⟨odd_of_support f (by omega), by omega⟩⟩
  have hh := sum_filter_add_sum_filter_not s p g
  rw [he, hn] at hh
  unfold oddSum manyOdd
  rw [← sub_div]
  exact congrArg (fun t : ℂ => t / (((3 : ℝ)^H)^(2*r) : ℝ)) (sub_eq_of_eq_add hh.symm)

theorem pair_contribution (r : ℕ) (C₀ ε : ℝ) (hr : 1 ≤ r) (hC : 0 < C₀) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (α : Poly → ℂ),
      (L : ℝ) ≤ C₀*n → (H : ℝ) ≤ C₀*n → (∀ b ∈ vec H, ‖α b‖ ≤ 1) →
      ‖oddSum r L H α - manyOdd r L H α‖ ≤
        M * (3:ℝ)^((L:ℝ) + ε * n) / ((3:ℝ)^H)^(r-1) := by
  obtain ⟨B,hB,hb⟩ := corr_pair r C₀ ε hC hε
  refine ⟨((r:ℝ)+1)^(2*r)*B, by positivity, fun n L H α hL hH hα => ?_⟩
  let s := univ.filter (fun f : Fin (2*r) → ↥(vec H) => (oddSupport f).card = 2)
  have hs : (s.card:ℝ) ≤ ((r:ℝ)+1)^(2*r) * ((3:ℝ)^H)^(r+1) := by
    have hm := oddSupport_two_count ↥(vec H) r
    rw [Fintype.card_coe, vec_card] at hm
    exact_mod_cast hm
  rw [oddSum_split, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((3:ℝ)^H)^(2*r))]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  refine le_trans (b := (∑ _f ∈ s, B * (3:ℝ)^((L:ℝ)+ε*n)) / ((3:ℝ)^H)^(2*r))
    (div_le_div_of_nonneg_right (sum_le_sum fun f hf => ?_) (by positivity)) ?_
  · have hh := (mem_filter.mp hf).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (phase_bound _ _ _ hα f)).trans ?_
    apply hb n L H f hL hH (by
      rw [odd_subtype_iff]
      exact odd_of_support f (by omega))
    exact (oddSupport_card_map f Subtype.val_injective).trans hh
  · rw [sum_const, nsmul_eq_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
      (by positivity)).trans ?_
    have hp : ((3:ℝ)^H)^(2*r) = ((3:ℝ)^H)^(r+1) * ((3:ℝ)^H)^(r-1) := by
      rw [← pow_add, show r+1+(r-1) = 2*r by omega]
    rw [hp]
    exact le_of_eq (by field_simp)

theorem large_support_remainder (r : ℕ) (C₀ ε : ℝ) (hr : 1 ≤ r) (hC : 0 < C₀) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (α : Poly → ℂ),
      (L : ℝ) ≤ C₀*n → (H : ℝ) ≤ C₀*n → (∀ b ∈ vec H, ‖α b‖ ≤ 1) →
      ‖(mainSum r L H α : ℂ) - manyOdd r L H α‖ ≤
        (r : ℝ)^(2*r) * (3 : ℝ)^(2*(L : ℤ) - (r : ℤ)*H) +
        M * (3:ℝ)^((L:ℝ) + ε * n) / ((3:ℝ)^H)^(r-1) := by
  obtain ⟨M,hM,h⟩ := pair_contribution r C₀ ε hr hC hε
  refine ⟨M,hM,fun n L H α hL hH hα => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (oddSum r L H α) _).trans
    (add_le_add (full_modulus_diagonal _ _ _ _ hα) (h n L H α hL hH hα))

end FullMoment
