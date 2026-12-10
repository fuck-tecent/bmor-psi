import Conjectures.Goldbach.KcOmegaTargetLowerJ8.TypeIIChain
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIDegenerate
import Conjectures.Goldbach.VaughanCutoffIdentity

/-!
Type I comparison, degenerate-pair bound, Vaughan decomposition, and final assembly
for `L-goldbach-kc-omega-target-lower-j8`.
-/

namespace KcOmegaLowerJ8

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

def loCenter (N a : ℕ) : ℕ := (N - 1) / (4 * a)
def hiCenter (N a : ℕ) : ℕ := 3 * N / (4 * a)

def sample (X lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun q => q.Prime ∧ lo < q ∧ q ≤ hi)

def domain (N Z W : ℕ) : Finset ℕ :=
  (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ 1 ≤ d ∧ ∀ p ∈ d.primeFactors, Z < p)

def pairSet (N Z U V : ℕ) : Finset (ℕ × ℕ) :=
  (domain N Z U ×ˢ domain N Z V).filter (fun t => t.1.Coprime t.2)

def hit (v h : ℕ) : ℝ := if h ∣ v then 1 else 0

def rowValue (N Z U V v : ℕ) : ℝ :=
  (∑ d ∈ domain N Z U, (μ d : ℝ) * (Real.log (v : ℝ) - Real.log (d : ℝ)) * hit v d) -
  (∑ t ∈ pairSet N Z U V, ((μ t.1 : ℝ) * vonMangoldt t.2) * hit v (t.1 * t.2))

def degSet (Z U V v : ℕ) : Finset (ℕ × ℕ) :=
  (GoldbachPreparation.TypeIDegenerate.pairs Z v).filter (fun t => t.1 ≤ U ∧ t.2 ≤ V)

def degSum (Z U V v : ℕ) : ℝ :=
  ∑ t ∈ degSet Z U V v, (μ t.1 : ℝ) * vonMangoldt t.2

def finiteMain (N : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ a ∈ fam, S0 (N * a) *
    (Chebyshev.theta (3 * ((N : ℝ) / (4 * (a : ℝ)))) - Chebyshev.theta ((N : ℝ) / (4 * (a : ℝ))))

def massWeight (N : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ a ∈ fam, S0 (N * a) / (a : ℝ)

/-- External Type I row interface (supplied in the entry glue file from `TypeICombined.central_typeI`). -/
def TypeIRowStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    let L := Real.log (N : ℝ)
    let Z := ⌊Real.exp (L ^ (99 / 100 : ℝ))⌋₊
    ∀ fam : Finset ℕ, Even N →
      (∀ a ∈ fam, 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) ∧ a.Coprime N ∧
        (∀ p ∈ a.primeFactors, p ≤ Z) ∧
        (∀ q : ℕ, N ≤ 4 * (a * q) → Z < q)) →
      |(∑ v ∈ Finset.Icc 1 N,
          primeCenterF N fam v * (roughInd Z v * rowValue N Z (Ucut N) (Vcut N) v)) -
       (∑ a ∈ fam, S0 (N * a) *
          ∑ q ∈ sample (N / a) (loCenter N a) (hiCenter N a), Real.log (q : ℝ))| ≤
        C * (N : ℝ) * L ^ (-(1 : ℝ)) * (∑ a ∈ fam, (1 : ℝ) / (a : ℝ))

/-! ### 1. Pointwise Vaughan identity and small-mask removal -/

private def cutAF (k : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun j => if j ≤ k then f j else 0, by simp⟩

private def cutMu (U : ℕ) := cutAF U (moebius : ArithmeticFunction ℝ)
private def cutLam (V : ℕ) := cutAF V vonMangoldt
private def divisorRange (v k : ℕ) := (Finset.Icc 1 k).filter (· ∣ v)
private def allPairs (U V : ℕ) := Finset.Icc 1 U ×ˢ Finset.Icc 1 V
private def pairWeight (t : ℕ × ℕ) : ℝ := (μ t.1 : ℝ) * vonMangoldt t.2
private def pairTerm (v : ℕ) (t : ℕ × ℕ) : ℝ := pairWeight t * hit v (t.1 * t.2)
private def basicOne (U v : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 U, (μ d : ℝ) * (Real.log (v : ℝ) - Real.log (d : ℝ)) * hit v d
private def basicTwo (U V v : ℕ) : ℝ := ∑ t ∈ allPairs U V, pairTerm v t
private def bigTail (U V v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors.filter (U < ·), (μ d : ℝ) * tail V (v / d)

private lemma divisors_cut {v : ℕ} (hv : 0 < v) (k : ℕ) :
    v.divisors.filter (· ≤ k) = divisorRange v k := by
  ext d
  simp only [divisorRange, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hv, h.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2, hv.ne'⟩, h.1.2⟩⟩

private lemma log_divisor {v d : ℕ} (hv : 0 < v) (hd : d ∣ v) :
    Real.log ((v / d : ℕ) : ℝ) = Real.log (v : ℝ) - Real.log (d : ℝ) := by
  have dp := Nat.pos_of_dvd_of_pos hd hv
  rw [Nat.cast_div hd (by exact_mod_cast dp.ne'),
    Real.log_div (by exact_mod_cast hv.ne') (by exact_mod_cast dp.ne')]

private lemma conv_one {v : ℕ} (hv : 0 < v) (U : ℕ) :
    (cutMu U * ArithmeticFunction.log) v = basicOne U v := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => cutMu U x * ArithmeticFunction.log y)]
  unfold basicOne
  have h : ∀ d : ℕ, cutMu U d * ArithmeticFunction.log (v / d) =
      if d ≤ U then (μ d : ℝ) * Real.log ((v / d : ℕ) : ℝ) else 0 := by
    intro d; unfold cutMu cutAF; by_cases hd : d ≤ U <;> simp [hd, ArithmeticFunction.log_apply]
  simp_rw [h]
  rw [← Finset.sum_filter, divisors_cut hv, divisorRange, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases dv : d ∣ v
  · rw [ite_eq_left dv, log_divisor hv dv]; simp [hit, dv]
  · simp [hit, dv]

private lemma lam_zeta {n : ℕ} (hn : 0 < n) (V : ℕ) :
    (cutLam V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ m ∈ divisorRange n V, vonMangoldt m := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => cutLam V x * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) y),
    ← divisors_cut hn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm)) (Nat.pos_of_mem_divisors hm)
  simp [cutLam, cutAF, ArithmeticFunction.zeta_apply, pos.ne']

private lemma lam_zeta_tail {n : ℕ} (hn : 0 < n) (V : ℕ) :
    ((vonMangoldt - cutLam V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = tail V n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y =>
      (vonMangoldt - cutLam V) x * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) y),
    tail, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have pos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hm)) (Nat.pos_of_mem_divisors hm)
  rw [sub_apply]
  by_cases h : m ≤ V <;> simp [cutLam, cutAF, ArithmeticFunction.zeta_apply, pos.ne', h, lt_iff_not_ge]

private lemma conv_two {v : ℕ} (hv : 0 < v) (U V : ℕ) :
    (cutMu U * cutLam V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) v = basicTwo U V v := by
  rw [mul_assoc, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y =>
      cutMu U x * (cutLam V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) y)]
  have e : ∀ d ∈ v.divisors,
      cutMu U d * (cutLam V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (v / d) =
        if d ≤ U then (μ d : ℝ) * ∑ m ∈ divisorRange (v / d) V, vonMangoldt m else 0 := by
    intro d hd
    have dp := Nat.div_pos (Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [lam_zeta dp]; by_cases h : d ≤ U <;> simp [cutMu, cutAF, h]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter, divisors_cut hv, divisorRange, Finset.sum_filter,
    basicTwo, allPairs, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases dv : d ∣ v
  · rw [ite_eq_left dv, divisorRange, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    have iff : m ∣ v / d ↔ d * m ∣ v := by rw [Nat.dvd_div_iff_mul_dvd dv, mul_comm]
    by_cases h : d * m ∣ v <;> simp [pairTerm, pairWeight, hit, iff, h]
  · rw [ite_eq_right dv]
    symm; refine Finset.sum_eq_zero fun m _ => ?_
    have nd : ¬ d * m ∣ v := fun h => dv ((dvd_mul_right d m).trans h)
    simp [pairTerm, hit, nd]

private lemma conv_tail {v : ℕ} (hv : 0 < v) (U V : ℕ) :
    (((moebius : ArithmeticFunction ℝ) - cutMu U) *
      ((vonMangoldt - cutLam V) * ArithmeticFunction.zeta)) v = bigTail U V v := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y =>
      ((moebius : ArithmeticFunction ℝ) - cutMu U) x *
        ((vonMangoldt - cutLam V) * ArithmeticFunction.zeta) y),
    bigTail, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have divpos := Nat.div_pos (Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  rw [lam_zeta_tail divpos, sub_apply]
  by_cases e : d ≤ U <;> simp [cutMu, cutAF, e, lt_iff_not_ge]

private lemma vaughan_pointwise {v U V : ℕ} (hv : V < v) :
    vonMangoldt v = basicOne U v - basicTwo U V v + bigTail U V v := by
  have h := DFunLike.congr_fun (Conjectures.Goldbach.VaughanCutoffIdentity U V) v
  change vonMangoldt v = (cutLam V + cutMu U * ArithmeticFunction.log -
    cutMu U * cutLam V * ArithmeticFunction.zeta +
    ((moebius : ArithmeticFunction ℝ) - cutMu U) *
      ((vonMangoldt - cutLam V) * ArithmeticFunction.zeta)) v at h
  simp only [add_apply, sub_apply, conv_one (Nat.zero_lt_of_lt hv), conv_two (Nat.zero_lt_of_lt hv),
    conv_tail (Nat.zero_lt_of_lt hv)] at h
  simpa [cutLam, cutAF, Nat.not_le.mpr hv] using h

private lemma domain_of_small_divisor {v N Z h U : ℕ} (hv : 0 < v) (hc : h.Coprime N)
    (hr : Rough Z v) (hd : h ∣ v) (hU : h ≤ U) : h ∈ domain N Z U := by
  have pos := Nat.pos_of_dvd_of_pos hd hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos, hU⟩, hc, pos, ?_⟩
  intro p hp
  exact lt_of_not_ge fun small => hr p (Nat.prime_of_mem_primeFactors hp) small
    ((Nat.dvd_of_mem_primeFactors hp).trans hd)

private lemma remove_small_masks_local {v N Z : ℕ} (hv : 0 < v) (hr : Rough Z v)
    (U V : ℕ) (hUV : U ≤ V) (hc : ∀ t : ℕ, t ∣ v → t ≤ V → 0 < t → t.Coprime N) :
    basicOne U v - basicTwo U V v = rowValue N Z U V v - degSum Z U V v := by
  have member : ∀ {t B : ℕ}, B ≤ V → t ∣ v → t ≤ B → t ∈ domain N Z B := fun hB ht hsmall =>
    domain_of_small_divisor hv (hc _ ht (hsmall.trans hB) (Nat.pos_of_dvd_of_pos ht hv)) hr ht hsmall
  have fst : ∀ h ∈ Finset.Icc 1 U, h ∉ domain N Z U →
      (μ h : ℝ) * (Real.log (v : ℝ) - Real.log (h : ℝ)) * hit v h = 0 := by
    intro h hd hn
    have nd : ¬ h ∣ v := fun dvd => hn (member hUV dvd (Finset.mem_Icc.mp hd).2)
    simp [hit, nd]
  have stepOne := Finset.sum_subset (Finset.filter_subset (s := Finset.Icc 1 U) _) fst
  let T := (allPairs U V).filter (fun t => t.1.Coprime t.2)
  let bad := (allPairs U V).filter (fun t => ¬ t.1.Coprime t.2)
  have ss : pairSet N Z U V ⊆ T := by
    intro t ht
    obtain ⟨hp, com⟩ := Finset.mem_filter.mp ht
    obtain ⟨hd, hm⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hm).1⟩, com⟩
  have adj : (∑ t ∈ pairSet N Z U V, pairTerm v t) = ∑ t ∈ T, pairTerm v t := by
    refine Finset.sum_subset ss fun t ht hn => ?_
    obtain ⟨hh, com⟩ := Finset.mem_filter.mp ht
    obtain ⟨hd, hm⟩ := Finset.mem_product.mp hh
    have nd : ¬ t.1 * t.2 ∣ v := by
      intro dv
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨member hUV ((dvd_mul_right ..).trans dv) (Finset.mem_Icc.mp hd).2,
          member le_rfl ((dvd_mul_left ..).trans dv) (Finset.mem_Icc.mp hm).2⟩, com⟩)
    simp [pairTerm, hit, nd]
  have deq : bad.filter (fun t => t.1 * t.2 ∣ v) = degSet Z U V v := by
    ext t
    simp only [bad, allPairs, GoldbachPreparation.TypeIDegenerate.pairs, degSet,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hd, hm⟩, hn⟩, dvd⟩
      have dv := (dvd_mul_right t.1 t.2).trans dvd
      have mv := (dvd_mul_left t.2 t.1).trans dvd
      exact ⟨⟨⟨⟨dv, hv.ne'⟩, mv, hv.ne'⟩, dvd,
        (Finset.mem_filter.mp (member hUV dv hd.2)).2.2.2, hn⟩, hd.2, hm.2⟩
    · rintro ⟨⟨⟨⟨dv, _⟩, mv, _⟩, dvd, _, hn⟩, hd, hm⟩
      exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos dv hv, hd⟩, Nat.pos_of_dvd_of_pos mv hv, hm⟩, hn⟩, dvd⟩
  have badEq : (∑ t ∈ bad, pairTerm v t) = degSum Z U V v := by
    rw [degSum, ← deq, Finset.sum_filter (s := bad) (p := fun t => t.1 * t.2 ∣ v)]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hd : t.1 * t.2 ∣ v <;> simp [pairTerm, pairWeight, hit, hd]
  have split := Finset.sum_filter_add_sum_filter_not (s := allPairs U V)
    (p := fun t => t.1.Coprime t.2) (f := pairTerm v)
  change (∑ t ∈ T, pairTerm v t) + (∑ t ∈ bad, pairTerm v t) = basicTwo U V v at split
  rw [← adj, badEq] at split
  unfold rowValue
  rw [← split]
  change (∑ d ∈ Finset.Icc 1 U, _) - (_ + _) = (∑ d ∈ domain N Z U, _) - _ - _
  rw [← stepOne]
  unfold domain pairTerm pairWeight
  ring

private lemma tail_zero {V n : ℕ} (hle : n ≤ V) : tail V n = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hm
  exact (not_lt_of_ge ((Nat.divisor_le hd).trans hle) hv).elim

private lemma tail_box {N v : ℕ} (hvn : v ≤ N) (hvp : 0 < v) (U V : ℕ) :
    bigTail U V v = ∑ t ∈ (Finset.Ioc U N ×ˢ Finset.Ioc V N),
      if t.1 * t.2 = v then (μ t.1 : ℝ) * tail V t.2 else 0 := by
  let f (d r : ℕ) : ℝ := if U < d then (μ d : ℝ) * tail V r else 0
  have h : bigTail U V v = ∑ t ∈ v.divisorsAntidiagonal, f t.1 t.2 := by
    rw [Nat.sum_divisorsAntidiagonal f, bigTail, Finset.sum_filter]
  rw [h, Nat.divisorsAntidiagonal_eq_prod_filter_of_le hvp.ne' hvn, Finset.sum_filter]
  let all := Finset.Ioc 0 N ×ˢ Finset.Ioc 0 N
  let box := Finset.Ioc U N ×ˢ Finset.Ioc V N
  have sub : box ⊆ all := by
    intro t ht
    obtain ⟨a, b⟩ := Finset.mem_product.mp ht
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(Nat.zero_le U).trans_lt (Finset.mem_Ioc.mp a).1, (Finset.mem_Ioc.mp a).2⟩,
       Finset.mem_Ioc.mpr ⟨(Nat.zero_le V).trans_lt (Finset.mem_Ioc.mp b).1, (Finset.mem_Ioc.mp b).2⟩⟩
  let F (t : ℕ × ℕ) := if t.1 * t.2 = v then f t.1 t.2 else 0
  change ∑ t ∈ all, F t = _
  rw [← Finset.sum_subset sub (f := F) (by
    intro t ht hnot
    obtain ⟨a, b⟩ := Finset.mem_product.mp ht
    by_cases d : U < t.1
    · have r : t.2 ≤ V := by
        by_contra! rr
        exact hnot (Finset.mem_product.mpr
          ⟨Finset.mem_Ioc.mpr ⟨d, (Finset.mem_Ioc.mp a).2⟩,
           Finset.mem_Ioc.mpr ⟨rr, (Finset.mem_Ioc.mp b).2⟩⟩)
      simp [F, f, tail_zero r]
    · simp [F, f, d])]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [F, f, (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).1).1, ite_true]

private lemma F_support_local {N v : ℕ} {fam : Finset ℕ} (hn : primeCenterF N fam v ≠ 0) :
    (N ≤ 4 * v ∧ 4 * v ≤ 3 * N) ∧ ∃ a ∈ fam, a ∣ N - v ∧ ((N - v) / a).Prime := by
  by_cases hc : N ≤ 4 * v ∧ 4 * v ≤ 3 * N
  · refine ⟨hc, ?_⟩
    unfold primeCenterF at hn
    rw [ite_eq_left hc] at hn
    obtain ⟨a, ha, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_contra! bad
    exact h (ite_eq_right fun he => bad a ha he.1 he.2)
  · exact (hn (by simp [primeCenterF, hc])).elim

private lemma tail_as_bilinear_local (N Z U V : ℕ) (fam : Finset ℕ) :
    (∑ v ∈ Finset.Icc 1 N, primeCenterF N fam v * (roughInd Z v * bigTail U V v)) =
      ∑ d ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc V N, tailTerm N Z U V fam d r := by
  let box := Finset.Ioc U N ×ˢ Finset.Ioc V N
  let g (t : ℕ × ℕ) := (μ t.1 : ℝ) * tail V t.2
  let w v := primeCenterF N fam v * roughInd Z v
  have row : ∀ v ∈ Finset.Icc 1 N, primeCenterF N fam v * (roughInd Z v * bigTail U V v) =
      ∑ t ∈ box, if t.1 * t.2 = v then w v * g t else 0 := by
    intro v hv
    rw [← mul_assoc, tail_box (Finset.mem_Icc.mp hv).2 (Finset.mem_Icc.mp hv).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases e : t.1 * t.2 = v <;> simp [g, w, e]
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  trans ∑ t ∈ box, tailTerm N Z U V fam t.1 t.2
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_ite_eq (Finset.Icc 1 N) (t.1 * t.2) (fun v => w v * g t)]
    by_cases hv : t.1 * t.2 ∈ Finset.Icc 1 N
    · rw [ite_eq_left hv]; unfold w g tailTerm; ring
    · have dp := (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).1).1
      have rp := (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).2).1
      have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt dp) ((Nat.zero_le _).trans_lt rp)
      have nz : primeCenterF N fam (t.1 * t.2) = 0 := by
        by_contra hn
        have c := (F_support_local hn).1.2
        exact hv (Finset.mem_Icc.mpr ⟨pos, by omega⟩)
      simp [hv, tailTerm, nz]
  · rw [Finset.sum_product]

private lemma signed_small_decomp_local (N Z U V : ℕ) (fam : Finset ℕ) (hUV : U ≤ V)
    (hs : ∀ v, primeCenterF N fam v ≠ 0 →
      (∀ t : ℕ, t ∣ v → t ≤ V → 0 < t → t.Coprime N) ∧ V < v) :
    (∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeCenterF N fam v) =
      (∑ v ∈ Finset.Icc 1 N, primeCenterF N fam v * (roughInd Z v * rowValue N Z U V v)) -
      (∑ v ∈ Finset.Icc 1 N, primeCenterF N fam v * (roughInd Z v * degSum Z U V v)) +
      (∑ d ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc V N, tailTerm N Z U V fam d r) := by
  rw [← tail_as_bilinear_local, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases fz : primeCenterF N fam v = 0
  · simp [fz]
  by_cases rough : Rough Z v
  · rw [vaughan_pointwise (hs v fz).2,
      remove_small_masks_local (Finset.mem_Icc.mp hv).1 rough U V hUV (hs v fz).1]
    ring
  · simp [roughInd, rough]

/-! ### 2. Degenerate-pair bound for `EJ m N s` via `TypeIDegenerate.abs_mass_le` -/

private def singleF (N a v : ℕ) : ℝ :=
  if (N ≤ 4 * v ∧ 4 * v ≤ 3 * N) ∧ a ∣ N - v ∧ ((N - v) / a).Prime
  then Real.log (((N - v) / a : ℕ) : ℝ) else 0

private lemma F_eq_sum_local (N : ℕ) (fam : Finset ℕ) (v : ℕ) :
    primeCenterF N fam v = ∑ a ∈ fam, singleF N a v := by
  by_cases h : N ≤ 4 * v ∧ 4 * v ≤ 3 * N <;> simp [primeCenterF, singleF, h]

private lemma singleF_bounds {N : ℕ} (hN : 0 < N) (a v : ℕ) :
    0 ≤ singleF N a v ∧ singleF N a v ≤ Real.log (N : ℝ) := by
  unfold singleF
  split_ifs with h
  · exact ⟨Real.log_nonneg (by exact_mod_cast h.2.2.one_le),
      Real.log_le_log (by exact_mod_cast h.2.2.pos)
        (by exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sub_le N v))⟩
  · exact ⟨le_rfl, Real.log_nonneg (by exact_mod_cast hN)⟩

theorem discarded_rows_chain (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N : ℝ)
      let Z := ⌊Real.exp (L ^ (99 / 100 : ℝ))⌋₊
      ∀ s ∈ Chains7 N,
        |∑ v ∈ Finset.Icc 1 N,
            primeCenterF N (EJ m N s) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)| ≤
          (N : ℝ) * L ^ (-(1 : ℝ)) * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hdom1 := hlog.eventually (eventually_rpow_le_rpow (c := 4 * (14 + (m : ℝ)))
    (a := 1 / 1000) (b := 99 / 100) (by norm_num))
  have hdom2 := hlog.eventually (eventually_log_le_mul_rpow (c := 100) (b := 99 / 100)
    (by norm_num) (by norm_num))
  have hdom3 := hlog.eventually (eventually_rpow_le_rpow (c := 1) (a := 99 / 100) (b := 1)
    (by norm_num))
  filter_upwards [hlog.eventually_ge_atTop 16, hdom1, hdom2, hdom3,
    eventually_ge_atTop (4 : ℕ)] with N hL h1 h2 h3 hN
  dsimp only
  let L := Real.log (N : ℝ)
  let Z := ⌊Real.exp (L ^ (99 / 100 : ℝ))⌋₊
  change 16 ≤ L at hL
  have hL1 : 1 < L := by linarith
  have hLp : 0 < L := by linarith
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hZ_ge : (1 / 2 : ℝ) * Real.exp (L ^ (99 / 100 : ℝ)) ≤ (Z : ℝ) := by
    have hfl := Nat.lt_floor_add_one (Real.exp (L ^ (99 / 100 : ℝ)))
    have hexp2 : (2 : ℝ) ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
      have h1e : (1 : ℝ) ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
    change Real.exp (L ^ (99 / 100 : ℝ)) < (Z : ℝ) + 1 at hfl
    linarith
  have hZpos : 0 < Z := by
    have : (1 : ℝ) ≤ (Z : ℝ) := by
      have h1e : (1 : ℝ) ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hexp2 : (2 : ℝ) ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
        linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
      linarith
    exact_mod_cast this
  have hZN : Z ≤ N := by
    apply Nat.floor_le_of_le
    rw [← Real.exp_log hNp]
    apply Real.exp_le_exp.mpr
    change 1 * L ^ (99 / 100 : ℝ) ≤ L ^ (1 : ℝ) at h3
    rw [one_mul, Real.rpow_one] at h3
    exact h3
  have hsqrtZ : L ^ 2 * (1 + L) ^ 9 * Real.exp ((14 + (m : ℝ)) * L ^ (1 / 1000 : ℝ)) ≤
      Real.sqrt (Z : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have h1L : 1 + L ≤ 2 * L := by linarith
    have hpoly : (L ^ 2 * (1 + L) ^ 9) ^ 2 ≤ (2 : ℝ) ^ 18 * L ^ 22 := by
      have hsub : L ^ 2 * (1 + L) ^ 9 ≤ 2 ^ 9 * L ^ 11 := by
        calc L ^ 2 * (1 + L) ^ 9 ≤ L ^ 2 * (2 * L) ^ 9 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1L 9) (sq_nonneg L)
          _ = 2 ^ 9 * L ^ 11 := by ring
      calc (L ^ 2 * (1 + L) ^ 9) ^ 2 ≤ (2 ^ 9 * L ^ 11) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsub 2
        _ = 2 ^ 18 * L ^ 22 := by ring
    have h2_le_L : (2 : ℝ) ≤ L := by linarith
    have h219 : (2 : ℝ) ^ 19 * L ^ 22 ≤ L ^ 41 := by
      have h2p : (2 : ℝ) ^ 19 ≤ L ^ 19 := pow_le_pow_left₀ (by norm_num) h2_le_L 19
      calc (2 : ℝ) ^ 19 * L ^ 22 ≤ L ^ 19 * L ^ 22 :=
            mul_le_mul_of_nonneg_right h2p (by positivity)
        _ = L ^ 41 := by ring
    have hL41 : L ^ 41 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) := by
      rw [← Real.exp_log (show 0 < L ^ 41 by positivity), Real.log_pow]
      apply Real.exp_le_exp.mpr
      change 100 * Real.log L ≤ L ^ (99 / 100 : ℝ) at h2
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      push_cast; linarith
    have hexp_sq : (Real.exp ((14 + (m : ℝ)) * L ^ (1 / 1000 : ℝ))) ^ 2 ≤
        Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) := by
      rw [sq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change 4 * (14 + (m : ℝ)) * L ^ (1 / 1000 : ℝ) ≤ L ^ (99 / 100 : ℝ) at h1
      linarith
    have hprod_le : (L ^ 2 * (1 + L) ^ 9 * Real.exp ((14 + (m : ℝ)) * L ^ (1 / 1000 : ℝ))) ^ 2 ≤
        (1 / 2 : ℝ) * Real.exp (L ^ (99 / 100 : ℝ)) := by
      rw [mul_pow]
      calc (L ^ 2 * (1 + L) ^ 9) ^ 2 * (Real.exp ((14 + (m : ℝ)) * L ^ (1 / 1000 : ℝ))) ^ 2
          ≤ (2 ^ 18 * L ^ 22) * Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) :=
            mul_le_mul hpoly hexp_sq (sq_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * ((2 ^ 19 * L ^ 22) * Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) *
              Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ))) := by
            gcongr; exact h219.trans hL41
        _ = (1 / 2 : ℝ) * Real.exp (L ^ (99 / 100 : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    exact hprod_le.trans hZ_ge
  intro s hs
  let mask (e v : ℕ) (t : ℕ × ℕ) : ℝ :=
    if t.1 ≤ Ucut N ∧ t.2 ≤ Vcut N then (singleF N e v / L) * roughInd Z v else 0
  have hmask : ∀ e v t, |mask e v t| ≤ 1 := by
    intro e v t
    dsimp [mask]
    split_ifs
    · have bs := singleF_bounds (by omega : 0 < N) e v
      have rs : 0 ≤ roughInd Z v ∧ roughInd Z v ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
      rw [abs_of_nonneg (mul_nonneg (div_nonneg bs.1 hLp.le) rs.1)]
      simpa using mul_le_mul ((div_le_one hLp).mpr bs.2) rs.2 rs.1 zero_le_one
    · norm_num
  have hid : (∑ v ∈ Finset.Icc 1 N,
        primeCenterF N (EJ m N s) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)) =
      L * ∑ e ∈ EJ m N s, GoldbachPreparation.TypeIDegenerate.mass N Z (mask e) := by
    simp_rw [F_eq_sum_local, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold GoldbachPreparation.TypeIDegenerate.mass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degSum, degSet, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hc : t.1 ≤ Ucut N ∧ t.2 ≤ Vcut N
    · simp only [hc.1, hc.2, and_self, ite_true, mask]
      field_simp [hLp.ne']
    · simp [mask, hc]
  rw [hid, abs_mul, abs_of_pos hLp]
  have hper : ∀ e ∈ EJ m N s,
      L * |GoldbachPreparation.TypeIDegenerate.mass N Z (mask e)| ≤
        (N : ℝ) * L ^ (-(1 : ℝ)) * ((1 : ℝ) / (e : ℝ)) := by
    intro e he
    have heP := EJ_props hL1 hs he
    have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
    have hm_le := GoldbachPreparation.TypeIDegenerate.abs_mass_le hZpos hZN (mask e)
      (fun v _ t _ => hmask e v t)
    have hdiv_le : L * ((N : ℝ) * (1 + L) ^ 9 / Real.sqrt (Z : ℝ)) ≤
        (N : ℝ) * L ^ (-(1 : ℝ)) * ((1 : ℝ) / (e : ℝ)) := by
      rw [Real.rpow_neg_one]
      have hdenom : L ^ 2 * (1 + L) ^ 9 * (e : ℝ) ≤ Real.sqrt (Z : ℝ) :=
        (mul_le_mul_of_nonneg_left heP.2.2.2.2.2 (by positivity)).trans hsqrtZ
      have hsqrt_pos : 0 < Real.sqrt (Z : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hZpos)
      rw [← mul_div_assoc, ← div_eq_mul_inv, div_mul_div_comm, mul_one,
        div_le_div_iff₀ hsqrt_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hdenom hNp.le
      calc L * ((N : ℝ) * (1 + L) ^ 9) * (L * (e : ℝ))
          = (N : ℝ) * (L ^ 2 * (1 + L) ^ 9 * (e : ℝ)) := by ring
        _ ≤ (N : ℝ) * Real.sqrt (Z : ℝ) := hmul
    exact (mul_le_mul_of_nonneg_left hm_le hLp.le).trans hdiv_le
  calc L * |∑ e ∈ EJ m N s, GoldbachPreparation.TypeIDegenerate.mass N Z (mask e)|
      ≤ L * ∑ e ∈ EJ m N s, |GoldbachPreparation.TypeIDegenerate.mass N Z (mask e)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hLp.le
    _ = ∑ e ∈ EJ m N s, L * |GoldbachPreparation.TypeIDegenerate.mass N Z (mask e)| :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ e ∈ EJ m N s, (N : ℝ) * L ^ (-(1 : ℝ)) * ((1 : ℝ) / (e : ℝ)) :=
        Finset.sum_le_sum hper
    _ = (N : ℝ) * L ^ (-(1 : ℝ)) * ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) :=
        (Finset.mul_sum _ _ _).symm

/-! ### 3. Main-term comparison (`theta_sample` and `finiteMain_lower`) -/

private lemma central_sample_local {N a q : ℕ} (ha : 0 < a) (hN : 0 < N) :
    q ∈ sample (N / a) (loCenter N a) (hiCenter N a) ↔
      q.Prime ∧ N ≤ 4 * (a * q) ∧ 4 * (a * q) ≤ 3 * N := by
  have ap : 0 < 4 * a := by positivity
  simp only [sample, Finset.mem_filter, Finset.mem_Icc, loCenter, hiCenter,
    Nat.div_lt_iff_lt_mul ap, Nat.le_div_iff_mul_le ap, Nat.le_div_iff_mul_le ha]
  have e : q * (4 * a) = 4 * (a * q) := by ring
  rw [e]
  constructor
  · rintro ⟨_, hp, hl, hr⟩; exact ⟨hp, by omega, hr⟩
  · rintro ⟨hp, hl, hr⟩
    refine ⟨⟨hp.one_le, ?_⟩, hp, by omega, hr⟩
    rw [mul_comm]; omega

private lemma theta_sample_local {N a : ℕ} (ha : 0 < a) (hN : 0 < N) :
    Chebyshev.theta (3 * ((N : ℝ) / (4 * (a : ℝ)))) - Chebyshev.theta ((N : ℝ) / (4 * (a : ℝ))) ≤
      ∑ q ∈ sample (N / a) (loCenter N a) (hiCenter N a), Real.log (q : ℝ) := by
  let x := (N : ℝ) / (4 * (a : ℝ))
  let P (t : ℝ) := (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime
  have xp : 0 < x := by dsimp [x]; positivity
  have ap : (0 : ℝ) < 4 * (a : ℝ) := by positivity
  have sub : P x ⊆ P (3 * x) := by
    intro p hp; obtain ⟨h, pr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.mem_Icc.mp h).2.trans (Nat.floor_mono (by linarith))⟩, pr⟩
  have inc : P (3 * x) \ P x ⊆ sample (N / a) (loCenter N a) (hiCenter N a) := by
    intro q hq
    obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hm, pr⟩ := Finset.mem_filter.mp hq
    have ql : x < (q : ℝ) := by
      by_contra! f
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor f⟩, pr⟩)
    have qr := (Nat.le_floor_iff (by positivity : 0 ≤ 3 * x)).mp (Finset.mem_Icc.mp hm).2
    have h1 := (div_lt_iff₀ ap).mp ql
    have h2 : (q : ℝ) * (4 * (a : ℝ)) ≤ 3 * (N : ℝ) := by
      apply (le_div_iff₀ ap).mp
      calc (q : ℝ) ≤ 3 * x := qr
        _ = 3 * (N : ℝ) / (4 * (a : ℝ)) := by dsimp [x]; ring
    apply (central_sample_local ha hN).mpr
    exact ⟨pr, by exact_mod_cast (show (N : ℝ) ≤ 4 * ((a : ℝ) * (q : ℝ)) by linarith),
      by exact_mod_cast (show 4 * ((a : ℝ) * (q : ℝ)) ≤ 3 * (N : ℝ) by linarith)⟩
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  change (∑ q ∈ P (3 * x), Real.log (q : ℝ)) - (∑ q ∈ P x, Real.log (q : ℝ)) ≤ _
  rw [← Finset.sum_sdiff_eq_sub sub]
  exact Finset.sum_le_sum_of_subset_of_nonneg inc fun q hq _ =>
    Real.log_nonneg (by exact_mod_cast ((central_sample_local ha hN).mp hq).1.one_le)

private lemma main_le_sample_local {N : ℕ} (hN : 0 < N) (fam : Finset ℕ) (ha : ∀ a ∈ fam, 0 < a) :
    finiteMain N fam ≤
      ∑ a ∈ fam, S0 (N * a) * ∑ q ∈ sample (N / a) (loCenter N a) (hiCenter N a), Real.log (q : ℝ) :=
  Finset.sum_le_sum fun a hm => mul_le_mul_of_nonneg_left (theta_sample_local (ha a hm) hN)
    (S0_pos _).le

private lemma finiteMain_lower_chain (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Chains7 N,
      (3 / 8 : ℝ) * (N : ℝ) * massWeight N (EJ m N s) ≤ finiteMain N (EJ m N s) := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h1 := ht.eventually (lt_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))
  have h2 := ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h1.and h2)
  have hgrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4 * max 1 Y)
  filter_upwards [EJ_eventually_bounds m, hgrow, eventually_ge_atTop (1 : ℕ)] with N hEJ hgr hN
  change 4 * max 1 Y ≤ (N : ℝ) ^ (99 / 100 : ℝ) at hgr
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  intro s hs
  unfold finiteMain massWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have he1 := (hEJ.2 s hs e he).1
  have he100 := (hEJ.2 s hs e he).2.1
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  let x := (N : ℝ) / (4 * (e : ℝ))
  have hx : max 1 Y ≤ x := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (e : ℝ))).mpr
    have hmx : (0 : ℝ) ≤ max 1 Y := le_trans zero_le_one (le_max_left _ _)
    have hprod : (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNp]; norm_num
    calc max 1 Y * (4 * (e : ℝ)) = (4 * max 1 Y) * (e : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul hgr he100 hepos.le (by positivity)
      _ = (N : ℝ) := hprod
  have hx' : Y ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have h3 := (lt_div_iff₀ (show 0 < 3 * x by positivity)).mp (hY (3 * x) (by linarith)).1
  have h4 := (div_lt_iff₀ hxpos).mp (hY x hx').2
  have hdiff : (3 / 2 : ℝ) * x ≤ Chebyshev.theta (3 * x) - Chebyshev.theta x := by linarith
  calc (3 / 8 : ℝ) * (N : ℝ) * (S0 (N * e) / (e : ℝ)) = S0 (N * e) * ((3 / 2 : ℝ) * x) := by
        dsimp [x]; ring
    _ ≤ S0 (N * e) * (Chebyshev.theta (3 * x) - Chebyshev.theta x) :=
        mul_le_mul_of_nonneg_left hdiff (S0_pos _).le

/-! ### 4. Final assembly for `L-goldbach-kc-omega-target-lower-j8` -/

theorem main_lower_j8_of_inputs
    (hMert : mertensWindowStmt)
    (hSB : SevenBlocksStmt) (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    (hBH : BoxHeight2Stmt) (hSC : SpectralCoverStmt) (hTI : TypeIRowStmt) :
    ∀ j : ℕ, 8 ≤ j →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        c * (S0 N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
            (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)) ≤
          ((((Finset.range N).filter (fun p =>
            Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card : ℕ) : ℝ) := by
  intro j hj
  set m := j - 8
  have hjm : j = m + 8 := by omega
  have hj1 : j - 1 = m + 7 := by omega
  obtain ⟨C1, hC1, hrow⟩ := hTI
  obtain ⟨C2rem, hC2rem, hrem⟩ := remaining_chain_bound hSB hST hPT hBH hSC m
  obtain ⟨c_tot, hc_tot, hmass_tot⟩ := total_EJ_mass_lower hMert m
  obtain ⟨_, _, hDm⟩ := sum_inv_Dm_bounds hMert m
  obtain ⟨_, _, hCh⟩ := Chains7_card_bounds
  let c : ℝ := (1 / 4 : ℝ) * c_tot * ((Nat.factorial (j - 1)) : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  apply eventually_atTop.mp
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL2 := Real.tendsto_log_atTop.comp hlog
  have h4N_UV : ∀ᶠ N : ℕ in atTop,
      4 * Vcut N < N ∧ 4 * (N : ℝ) ^ (1 / 100 : ℝ) * (Vcut N : ℝ) < (N : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 4
    have h2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 59 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 4
    filter_upwards [h1, h2, eventually_ge_atTop (2 : ℕ)] with N hg1 hg2 hN
    change (4 : ℝ) < (N : ℝ) ^ (3 / 5 : ℝ) at hg1
    change (4 : ℝ) < (N : ℝ) ^ (59 / 100 : ℝ) at hg2
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hV : (Vcut N : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    constructor
    · have hsc : (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNp]; norm_num
      have hlt : 4 * (Vcut N : ℝ) < (N : ℝ) :=
        (mul_le_mul_of_nonneg_left hV (by norm_num)).trans_lt
          ((mul_lt_mul_of_pos_right hg1 (Real.rpow_pos_of_pos hNp _)).trans_eq hsc)
      exact_mod_cast hlt
    · have hsc : (N : ℝ) ^ (59 / 100 : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) = (N : ℝ) := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]; norm_num
      calc 4 * (N : ℝ) ^ (1 / 100 : ℝ) * (Vcut N : ℝ)
          ≤ 4 * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
        _ < (N : ℝ) ^ (59 / 100 : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) :=
            mul_lt_mul_of_pos_right hg2 (by positivity)
        _ = (N : ℝ) := hsc
  have hrem_small : ∀ᶠ N : ℕ in atTop,
      C2rem * ((Real.log (Real.log (N : ℝ))) ^ 7 *
        ((Real.log (Real.log (N : ℝ))) ^ m + 1)) * (Real.log (N : ℝ)) ^ (-(9 / 100 : ℝ)) ≤
      (1 / 32 : ℝ) * (2 * C2) * c_tot := by
    let D := (32 * C2rem) / ((2 * C2) * c_tot) + 1
    have hD : 0 < D := by dsimp [D]; positivity [C2_pos]
    let kexp : ℕ := m + 8
    have hlog_pow : ∀ᶠ L : ℝ in atTop,
        D * (2 * (Real.log L) ^ kexp) ≤ L ^ (9 / 100 : ℝ) := by
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (9 / 100 : ℝ) / (kexp : ℝ) by positivity)).bound
        (show 0 < 1 / (2 * D) ^ (1 / (kexp : ℝ)) by positivity)
      filter_upwards [h1, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
        with L hL hlog1 h1L
      have hLp : 0 < L := by linarith
      have hkpos : (0 : ℝ) < (kexp : ℝ) := by positivity
      simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.log L by linarith),
        abs_of_nonneg (Real.rpow_nonneg hLp.le _)] at hL
      have hpow := pow_le_pow_left₀ (show 0 ≤ Real.log L by linarith) hL kexp
      rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hLp.le,
        div_mul_cancel₀ _ hkpos.ne'] at hpow
      have hconst : (1 / (2 * D) ^ (1 / (kexp : ℝ))) ^ kexp = 1 / (2 * D) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * D),
          one_div_mul_cancel hkpos.ne', Real.rpow_one, one_div]
      rw [hconst] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * D by positivity)
      calc D * (2 * Real.log L ^ kexp) = (2 * D) * Real.log L ^ kexp := by ring
        _ ≤ (2 * D) * (1 / (2 * D) * L ^ (9 / 100 : ℝ)) := hmul
        _ = L ^ (9 / 100 : ℝ) := by field_simp
    filter_upwards [hlog.eventually hlog_pow, hL2.eventually_ge_atTop 1, hlog.eventually_gt_atTop 1]
      with N hlp hL2g hL
    let L := Real.log (N : ℝ)
    let L2 := Real.log L
    change 1 ≤ L2 at hL2g
    change 1 < L at hL
    have hLp : 0 < L := by linarith
    have hL2pow : L2 ^ 7 * (L2 ^ m + 1) ≤ 2 * L2 ^ kexp := by
      have h1 : L2 ^ m + 1 ≤ 2 * L2 ^ m := by
        have : (1 : ℝ) ≤ L2 ^ m := one_le_pow₀ hL2g
        linarith
      have h2 : L2 ^ 7 * (2 * L2 ^ m) = 2 * L2 ^ (m + 7) := by rw [pow_add]; ring
      have h3 : L2 ^ (m + 7) ≤ L2 ^ kexp := pow_le_pow_right₀ hL2g (by omega)
      calc L2 ^ 7 * (L2 ^ m + 1) ≤ L2 ^ 7 * (2 * L2 ^ m) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * L2 ^ (m + 7) := h2
        _ ≤ 2 * L2 ^ kexp := by linarith
    have hbound : D * (L2 ^ 7 * (L2 ^ m + 1)) ≤ L ^ (9 / 100 : ℝ) :=
      (mul_le_mul_of_nonneg_left hL2pow hD.le).trans hlp
    rw [Real.rpow_neg hLp.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hLp _)]
    have hDC : (32 * C2rem) / ((2 * C2) * c_tot) ≤ D := by dsimp [D]; linarith
    have hmul := mul_le_mul_of_nonneg_right hDC (show 0 ≤ L2 ^ 7 * (L2 ^ m + 1) by positivity)
    have hfin := hmul.trans hbound
    have hden : 0 < (2 * C2) * c_tot := by positivity [C2_pos]
    have hfin' := (div_le_iff₀ hden).mp (by
      calc C2rem * (L2 ^ 7 * (L2 ^ m + 1)) / ((2 * C2) * c_tot)
          = (1 / 32 : ℝ) * (((32 * C2rem) / ((2 * C2) * c_tot)) * (L2 ^ 7 * (L2 ^ m + 1))) := by ring
        _ ≤ (1 / 32 : ℝ) * L ^ (9 / 100 : ℝ) := mul_le_mul_of_nonneg_left hfin (by norm_num))
    linarith
  have hnonprime_small : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        (1 / 32 : ℝ) * (2 * C2) * c_tot * (N : ℝ) := by
    have hbd := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < (1 / 64 : ℝ) * (2 * C2) * c_tot by positivity [C2_pos])
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbd,
      hlog.eventually_gt_atTop 1, eventually_ge_atTop (1 : ℕ)] with N h hL hN
    change 1 < Real.log (N : ℝ) at hL
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    simp only [Real.norm_eq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.sqrt (N : ℝ) by positivity)
    calc 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ 2 * Real.sqrt (N : ℝ) * ((1 / 64 : ℝ) * (2 * C2) * c_tot * Real.sqrt (N : ℝ)) := hmul
      _ = (1 / 32 : ℝ) * (2 * C2) * c_tot * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = (1 / 32 : ℝ) * (2 * C2) * c_tot * (N : ℝ) := by rw [Real.mul_self_sqrt hN0]
  filter_upwards [hrow, discarded_rows_chain m, hrem, EJ_eventually_bounds m,
    finiteMain_lower_chain m, hmass_tot, hDm, hCh, h4N_UV, hrem_small, hnonprime_small,
    hlog.eventually_ge_atTop (max 2 (16 * (C1 + 1) / (2 * C2))),
    hL2.eventually_ge_atTop 1, eventually_ge_atTop (4 : ℕ)]
    with N hT1 hDeg hRem hEJ hFMain hMT hDmB hChB h4UV hRemSm hNpSm hLbig hL2g hN
  intro hEven
  let L := Real.log (N : ℝ)
  let L2 := Real.log L
  let Z := ⌊Real.exp (L ^ (99 / 100 : ℝ))⌋₊
  change max 2 (16 * (C1 + 1) / (2 * C2)) ≤ L at hLbig
  change 1 ≤ L2 at hL2g
  have hL2_ge1 : 1 ≤ L2 := hL2g
  have hL_ge2 : 2 ≤ L := (le_max_left ..).trans hLbig
  have hL1 : 1 < L := by linarith
  have hLp : 0 < L := by linarith
  have hL_C1 : 16 * (C1 + 1) / (2 * C2) ≤ L := (le_max_right ..).trans hLbig
  have hUV : Ucut N ≤ Vcut N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
  have hcut : ∀ s ∈ Chains7 N, ∀ e ∈ EJ m N s, ∀ q : ℕ, N ≤ 4 * (e * q) → bandCut N < (q : ℝ) :=
    fun s hs e he q hq => ((hEJ.2 s hs e he).2.2.2.2 q hq).2
  -- Per-chain lower bound on ∑ v, Λ(v) * roughInd Z v * primeCenterF N (EJ m N s) v
  have hper_chain : ∀ s ∈ Chains7 N,
      (5 / 16 : ℝ) * (N : ℝ) * massWeight N (EJ m N s) - |remaining N Z (EJ m N s)| ≤
        ∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeCenterF N (EJ m N s) v := by
    intro s hs
    have hfam_cond : ∀ a ∈ EJ m N s, 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) ∧ a.Coprime N ∧
        (∀ p ∈ a.primeFactors, p ≤ Z) ∧ (∀ q : ℕ, N ≤ 4 * (a * q) → Z < q) := by
      intro a ha
      have h := hEJ.2 s hs a ha
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun q hq => (h.2.2.2.2 q hq).1⟩
    have hVmask : ∀ v, primeCenterF N (EJ m N s) v ≠ 0 →
        (∀ t : ℕ, t ∣ v → t ≤ Vcut N → 0 < t → t.Coprime N) ∧ Vcut N < v := by
      intro v hv
      obtain ⟨⟨hvlo, hvhi⟩, e, he, hdvd, hqp⟩ := F_support_local hv
      have heF := hfam_cond e he
      set q := (N - v) / e
      have heq : e * q = N - v := Nat.mul_div_cancel' hdvd
      have h4eq : N ≤ 4 * (e * q) := by omega
      have hVq : Vcut N < q := by
        by_contra! hle
        have h1 : 4 * (e : ℝ) * (Vcut N : ℝ) < (N : ℝ) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heF.2.1 (by norm_num))
            (Nat.cast_nonneg _)).trans_lt h4UV.2
        have h2 : (N : ℝ) ≤ 4 * ((e : ℝ) * (q : ℝ)) := by exact_mod_cast h4eq
        have h3 : (q : ℝ) ≤ (Vcut N : ℝ) := by exact_mod_cast hle
        nlinarith [Nat.cast_nonneg (α := ℝ) e]
      refine ⟨fun t ht hts ht0 => coprime_below_cofactor_local heF.2.2.1 hqp heq ht ht0 (hts.trans_lt hVq), ?_⟩
      have := h4UV.1; omega
    have hdec := signed_small_decomp_local N Z (Ucut N) (Vcut N) (EJ m N s) hUV hVmask
    have hT1s := (abs_le.mp (hT1 (EJ m N s) hEven hfam_cond)).1
    have hDegs := (abs_le.mp (hDeg s hs)).2
    have hSamp := main_le_sample_local (by omega : 0 < N) (EJ m N s) (fun e he => (hfam_cond e he).1)
    have hFM := hFMain s hs
    have hRem_lb : -|remaining N Z (EJ m N s)| ≤ remaining N Z (EJ m N s) := neg_abs_le _
    have hcoef : (C1 + 1) * (N : ℝ) * L ^ (-(1 : ℝ)) * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ)) ≤
        (1 / 16 : ℝ) * (N : ℝ) * massWeight N (EJ m N s) := by
      have hmass_ge : (2 * C2) * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ)) ≤ massWeight N (EJ m N s) := by
        unfold massWeight
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (S0_ge_two_C2 _) (Nat.cast_nonneg _)
      have hdiv : (C1 + 1) / L ≤ (1 / 16 : ℝ) * (2 * C2) := by
        rw [div_le_iff₀ hLp]
        have := (div_le_iff₀ (by positivity [C2_pos] : 0 < 2 * C2)).mp hL_C1
        linarith
      rw [Real.rpow_neg_one]
      have hVnn : 0 ≤ ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      calc (C1 + 1) * (N : ℝ) * L⁻¹ * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ))
          = (N : ℝ) * ((C1 + 1) / L) * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ)) := by ring
        _ ≤ (N : ℝ) * ((1 / 16 : ℝ) * (2 * C2)) * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)) hVnn
        _ = ((1 / 16 : ℝ) * (N : ℝ)) * ((2 * C2) * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ))) := by ring
        _ ≤ ((1 / 16 : ℝ) * (N : ℝ)) * massWeight N (EJ m N s) :=
            mul_le_mul_of_nonneg_left hmass_ge (by positivity)
        _ = (1 / 16 : ℝ) * (N : ℝ) * massWeight N (EJ m N s) := by ring
    change (∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeCenterF N (EJ m N s) v) =
      (∑ v ∈ Finset.Icc 1 N, primeCenterF N (EJ m N s) v * (roughInd Z v * rowValue N Z (Ucut N) (Vcut N) v)) -
      (∑ v ∈ Finset.Icc 1 N, primeCenterF N (EJ m N s) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)) +
      remaining N Z (EJ m N s) at hdec
    change (5 / 16 : ℝ) * (N : ℝ) * massWeight N (EJ m N s) - |remaining N Z (EJ m N s)| ≤ _
    dsimp only [L, Z] at hT1s hDegs hcoef
    linarith only [hdec, hT1s, hDegs, hSamp, hFM, hRem_lb, hcoef]
  -- Sum per-chain lower bounds over s ∈ Chains7 N
  have hsum_lb := Finset.sum_le_sum hper_chain
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_lb
  -- Lower bound on ∑ s, massWeight N (EJ m N s)
  have hmass_sum : S0 N * (c_tot * L2 ^ (m + 7)) ≤ ∑ s ∈ Chains7 N, massWeight N (EJ m N s) := by
    have hge : ∀ s ∈ Chains7 N, S0 N * (∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ)) ≤ massWeight N (EJ m N s) := by
      intro s hs
      unfold massWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have heF := hEJ.2 s hs e he
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (S0_mul_coprime_ge (by omega) heF.1 heF.2.2.1) (Nat.cast_nonneg _)
    calc S0 N * (c_tot * L2 ^ (m + 7))
        ≤ S0 N * ∑ s ∈ Chains7 N, ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) :=
          mul_le_mul_of_nonneg_left hMT (S0_pos N).le
      _ = ∑ s ∈ Chains7 N, S0 N * ∑ e ∈ EJ m N s, (1 : ℝ) / (e : ℝ) := Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ Chains7 N, massWeight N (EJ m N s) := Finset.sum_le_sum hge
  -- Upper bound on ∑ s, |remaining N Z (EJ m N s)|
  have hrem_sum : ∑ s ∈ Chains7 N, |remaining N Z (EJ m N s)| ≤
      (1 / 32 : ℝ) * S0 N * (N : ℝ) * (c_tot * L2 ^ (m + 7)) := by
    have hMd_sqrt : Real.sqrt (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) ≤ L2 ^ m := by
      have h1 : ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ) ≤ L2 ^ m := hDmB.2
      have h2 : 1 ≤ L2 ^ m := one_le_pow₀ hL2_ge1
      have hsq : ∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ) ≤ (L2 ^ m) ^ 2 := by nlinarith
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩)
    have hper_r : ∀ s ∈ Chains7 N,
        |remaining N Z (EJ m N s)| ≤ C2rem * (L2 ^ m + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ)) := by
      intro s hs
      have hr := hRem s hs
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hMd_sqrt (le_refl (1 : ℝ))) hC2rem.le)
        (show 0 ≤ (N : ℝ) * L ^ (-(9 / 100 : ℝ)) by positivity)
      calc |remaining N Z (EJ m N s)|
          ≤ C2rem * (Real.sqrt (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ)) := hr
        _ = C2rem * (Real.sqrt (∑ d ∈ Dm m N, (1 : ℝ) / (d : ℝ)) + 1) * ((N : ℝ) * L ^ (-(9 / 100 : ℝ))) := by ring
        _ ≤ C2rem * (L2 ^ m + 1) * ((N : ℝ) * L ^ (-(9 / 100 : ℝ))) := hmul
        _ = C2rem * (L2 ^ m + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ)) := by ring
    have h1 : ∑ s ∈ Chains7 N, |remaining N Z (EJ m N s)| ≤
        L2 ^ 7 * (C2rem * (L2 ^ m + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ))) := by
      calc ∑ s ∈ Chains7 N, |remaining N Z (EJ m N s)|
          ≤ ∑ _s ∈ Chains7 N, C2rem * (L2 ^ m + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ)) :=
            Finset.sum_le_sum hper_r
        _ = ((Chains7 N).card : ℝ) * (C2rem * (L2 ^ m + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ L2 ^ 7 * (C2rem * (L2 ^ m + 1) * (N : ℝ) * L ^ (-(9 / 100 : ℝ))) :=
            mul_le_mul_of_nonneg_right hChB.2 (by positivity)
    have hL2m7 : (1 : ℝ) ≤ L2 ^ (m + 7) := one_le_pow₀ hL2_ge1
    calc ∑ s ∈ Chains7 N, |remaining N Z (EJ m N s)|
        ≤ (C2rem * (L2 ^ 7 * (L2 ^ m + 1)) * L ^ (-(9 / 100 : ℝ))) * (N : ℝ) := by linarith
      _ ≤ ((1 / 32 : ℝ) * (2 * C2) * c_tot) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hRemSm (Nat.cast_nonneg _)
      _ ≤ ((1 / 32 : ℝ) * S0 N * c_tot) * (N : ℝ) := by
          gcongr; exact S0_ge_two_C2 N
      _ ≤ ((1 / 32 : ℝ) * S0 N * c_tot) * (N : ℝ) * L2 ^ (m + 7) :=
          le_mul_of_one_le_right (by positivity [S0_pos N]) hL2m7
      _ = (1 / 32 : ℝ) * S0 N * (N : ℝ) * (c_tot * L2 ^ (m + 7)) := by ring
  -- Upper bound on non-prime loss
  have hnp_le : 2 * Real.sqrt (N : ℝ) * L ^ 2 ≤
      (1 / 32 : ℝ) * S0 N * (N : ℝ) * (c_tot * L2 ^ (m + 7)) := by
    have hL2m7 : (1 : ℝ) ≤ L2 ^ (m + 7) := one_le_pow₀ hL2_ge1
    calc 2 * Real.sqrt (N : ℝ) * L ^ 2
        ≤ (1 / 32 : ℝ) * (2 * C2) * c_tot * (N : ℝ) := hNpSm
      _ ≤ (1 / 32 : ℝ) * S0 N * c_tot * (N : ℝ) := by
          gcongr; exact S0_ge_two_C2 N
      _ ≤ (1 / 32 : ℝ) * S0 N * c_tot * (N : ℝ) * L2 ^ (m + 7) :=
          le_mul_of_one_le_right (by positivity [S0_pos N]) hL2m7
      _ = (1 / 32 : ℝ) * S0 N * (N : ℝ) * (c_tot * L2 ^ (m + 7)) := by ring
  -- Connect LHS to piJb via global uniqueness
  have hpi := sum_chains_piJb_bound (m := m) (N := N) (Z := Z) hL1 (by omega) hcut
  change (∑ s ∈ Chains7 N, ∑ v ∈ Finset.Icc 1 N,
      vonMangoldt v * roughInd Z v * primeCenterF N (EJ m N s) v) ≤
    L ^ 2 * ((((Finset.range N).filter (fun p =>
      Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = m + 8)).card : ℕ) : ℝ) +
    2 * Real.sqrt (N : ℝ) * L ^ 2 at hpi
  have hmain_ge : (1 / 4 : ℝ) * c_tot * S0 N * (N : ℝ) * L2 ^ (m + 7) ≤
      L ^ 2 * ((((Finset.range N).filter (fun p =>
        Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = m + 8)).card : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmass_sum (show 0 ≤ (5 / 16 : ℝ) * (N : ℝ) by positivity)
    linarith only [hsum_lb, h1, hrem_sum, hnp_le, hpi]
  rw [hj1, hjm]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 7) : ℝ) := by positivity
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hdiv : c * (S0 N * (N : ℝ) * L2 ^ (m + 7) / ((Nat.factorial (m + 7) : ℝ) * L ^ 2)) =
      ((1 / 4 : ℝ) * c_tot * S0 N * (N : ℝ) * L2 ^ (m + 7)) / L ^ 2 := by
    dsimp [c]; rw [hj1]; field_simp [hfac_pos.ne', hL2_pos.ne']
  rw [hdiv, div_le_iff₀ hL2_pos]
  linarith [mul_comm (L ^ 2) ((((Finset.range N).filter (fun p =>
    Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = m + 8)).card : ℕ) : ℝ)]

/-- Exact frozen target statement deduced from the seven upstream inputs. -/
theorem frozen_target_of_inputs
    (hMert : mertensWindowStmt)
    (hSB : SevenBlocksStmt) (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    (hBH : BoxHeight2Stmt) (hSC : SpectralCoverStmt) (hTI : TypeIRowStmt) :
    (by
      classical
      exact
        let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
        let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
        let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
        let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
        (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
        ∀ j : ℕ, 8 ≤ j → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → c * H j N ≤ (piJb j N : ℝ)) := by
  dsimp only
  intro _ j hj
  obtain ⟨c, hc, N₀, hN₀⟩ := main_lower_j8_of_inputs hMert hSB hST hPT hBH hSC hTI j hj
  refine ⟨c, hc, N₀, fun N hN hEven => ?_⟩
  have h := hN₀ N hN hEven
  unfold S0 C2 at h
  convert h using 2

end
end KcOmegaLowerJ8
