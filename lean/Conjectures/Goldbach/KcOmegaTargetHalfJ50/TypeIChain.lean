import Conjectures.Goldbach.KcOmegaTargetHalfJ50.NestedMass
import Conjectures.Goldbach.KcOmegaTargetHalfJ50.TypeIIChain
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIDegenerate
import Conjectures.Goldbach.VaughanCutoffIdentity

/-!
Type I comparison, degenerate-pair bound, Vaughan decomposition, and final assembly
for `L-goldbach-kc-omega-target-half-j50` (general window `[η N, (1 - η) N]`).
-/

namespace KcOmegaHalfJ50

open Finset Filter ArithmeticFunction KcOmegaHalfJ50.Beta25 KcOmegaHalfJ50.WindowBoxes
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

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

def finiteMainW (N : ℕ) (η : ℝ) (fam : Finset ℕ) : ℝ :=
  ∑ a ∈ fam, S0 (N * a) *
    (Chebyshev.theta (((N - loWin N η : ℕ) : ℝ) / (a : ℝ)) -
     Chebyshev.theta (((N - hiWin N η : ℕ) : ℝ) / (a : ℝ)))

def massWeight (N : ℕ) (fam : Finset ℕ) : ℝ :=
  ∑ a ∈ fam, S0 (N * a) / (a : ℝ)

/-- External Type I row interface for general `ζ ∈ (0, 1)` and window `η ∈ (0, 1/4]`
(supplied in the entry glue file from `TypeICombined.central_typeI`). -/
def TypeIWindowStmt : Prop :=
  ∀ {ζ η : ℝ}, 0 < ζ → ζ < 1 → 0 < η → η ≤ 1 / 4 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N : ℝ)
      let Z := ⌊Real.exp (L ^ ζ)⌋₊
      ∀ fam : Finset ℕ, Even N →
        (∀ a ∈ fam, 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) ∧ a.Coprime N ∧
          (∀ p ∈ a.primeFactors, p ≤ Z) ∧
          (∀ q : ℕ, loSample N η a < q → q ≤ hiSample N η a → Z < q)) →
        |(∑ v ∈ Finset.Icc 1 N,
            primeWindowF N η fam v * (roughInd Z v * rowValue N Z (Ucut N) (Vcut N) v)) -
         (∑ a ∈ fam, S0 (N * a) *
            ∑ q ∈ sample (N / a) (loSample N η a) (hiSample N η a), Real.log (q : ℝ))| ≤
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

private lemma FW_support_local {N v : ℕ} {η : ℝ} {fam : Finset ℕ}
    (hn : primeWindowF N η fam v ≠ 0) :
    (loWin N η ≤ v ∧ v ≤ hiWin N η) ∧ ∃ a ∈ fam, a ∣ N - v ∧ ((N - v) / a).Prime := by
  by_cases hc : loWin N η ≤ v ∧ v ≤ hiWin N η
  · refine ⟨hc, ?_⟩
    unfold primeWindowF at hn
    rw [ite_eq_left hc] at hn
    obtain ⟨a, ha, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_contra! bad
    exact h (ite_eq_right fun he => bad a ha he.1 he.2)
  · exact (hn (by simp [primeWindowF, hc])).elim

private lemma tail_as_bilinear_window (N Z U V : ℕ) (η : ℝ) (hhi : hiWin N η ≤ N) (fam : Finset ℕ) :
    (∑ v ∈ Finset.Icc 1 N, primeWindowF N η fam v * (roughInd Z v * bigTail U V v)) =
      ∑ d ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc V N, tailTermW N Z U V η fam d r := by
  let box := Finset.Ioc U N ×ˢ Finset.Ioc V N
  let g (t : ℕ × ℕ) := (μ t.1 : ℝ) * tail V t.2
  let w v := primeWindowF N η fam v * roughInd Z v
  have row : ∀ v ∈ Finset.Icc 1 N, primeWindowF N η fam v * (roughInd Z v * bigTail U V v) =
      ∑ t ∈ box, if t.1 * t.2 = v then w v * g t else 0 := by
    intro v hv
    rw [← mul_assoc, tail_box (Finset.mem_Icc.mp hv).2 (Finset.mem_Icc.mp hv).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases e : t.1 * t.2 = v <;> simp [g, w, e]
  rw [Finset.sum_congr rfl row, Finset.sum_comm]
  trans ∑ t ∈ box, tailTermW N Z U V η fam t.1 t.2
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_ite_eq (Finset.Icc 1 N) (t.1 * t.2) (fun v => w v * g t)]
    by_cases hv : t.1 * t.2 ∈ Finset.Icc 1 N
    · rw [ite_eq_left hv]; unfold w g tailTermW; ring
    · have dp := (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).1).1
      have rp := (Finset.mem_Ioc.mp (Finset.mem_product.mp ht).2).1
      have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt dp) ((Nat.zero_le _).trans_lt rp)
      have nz : primeWindowF N η fam (t.1 * t.2) = 0 := by
        by_contra hn
        have c := (FW_support_local hn).1.2
        exact hv (Finset.mem_Icc.mpr ⟨pos, c.trans hhi⟩)
      simp [hv, tailTermW, nz]
  · rw [Finset.sum_product]

private lemma signed_small_decomp_window (N Z U V : ℕ) (η : ℝ) (hhi : hiWin N η ≤ N)
    (fam : Finset ℕ) (hUV : U ≤ V)
    (hs : ∀ v, primeWindowF N η fam v ≠ 0 →
      (∀ t : ℕ, t ∣ v → t ≤ V → 0 < t → t.Coprime N) ∧ V < v) :
    (∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeWindowF N η fam v) =
      (∑ v ∈ Finset.Icc 1 N, primeWindowF N η fam v * (roughInd Z v * rowValue N Z U V v)) -
      (∑ v ∈ Finset.Icc 1 N, primeWindowF N η fam v * (roughInd Z v * degSum Z U V v)) +
      (∑ d ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc V N, tailTermW N Z U V η fam d r) := by
  rw [← tail_as_bilinear_window N Z U V η hhi fam, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  by_cases fz : primeWindowF N η fam v = 0
  · simp [fz]
  by_cases rough : Rough Z v
  · rw [vaughan_pointwise (hs v fz).2,
      remove_small_masks_local (Finset.mem_Icc.mp hv).1 rough U V hUV (hs v fz).1]
    ring
  · simp [roughInd, rough]

/-! ### 2. Total degenerate-pair bound via `TypeIDegenerate.abs_mass_le` -/

lemma primeWindowF_nonneg (N : ℕ) (η : ℝ) (fam : Finset ℕ) (v : ℕ) :
    0 ≤ primeWindowF N η fam v := by
  unfold primeWindowF
  split_ifs
  · exact Finset.sum_nonneg fun e _ => by split_ifs; exact Real.log_natCast_nonneg _; exact le_rfl
  · exact le_rfl

lemma primeWindowF_EJtr_le_log {j N k : ℕ} {B0 η : ℝ} (hj : 1 ≤ j) (hS : NestedScales j N B0 η)
    (hη0 : 0 < η) (hk : k ∈ Finset.Icc 7 25) {J : Finset ℕ} (hJ : J ∈ Chains N k) (v : ℕ) :
    primeWindowF N η (EJtr j N k J) v ≤ Real.log (N : ℝ) := by
  by_cases hwin : loWin N η ≤ v ∧ v ≤ hiWin N η
  · rw [primeWindowF_eq_marks hS hη0 hk hJ hwin.1 hwin.2]
    have hw1 : 1 ≤ N - v := by have := hS.hWin_ord.2.2; omega
    exact (Complex.re_le_norm _).trans (divisorMarks_cJlog_norm_le hj hS hk hJ hw1 (Nat.sub_le N v))
  · unfold primeWindowF; rw [ite_eq_right hwin]; linarith [hS.hL2]

theorem discarded_rows_total {j : ℕ} (hj : 1 ≤ j) {η δ : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        |∑ v ∈ Finset.Icc 1 N,
          primeWindowF N η (EJtr j N k J) v * (roughInd (Zcut j N) v * degSum (Zcut j N) (Ucut N) (Vcut N) v)| ≤
        δ * (N : ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hζ := zetaVal_bounds hj
  have hdom : ∀ᶠ L : ℝ in atTop,
      ((19 * (2 : ℝ) ^ 35 / δ + 1) * L ^ 35) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) := by
    let K := 19 * (2 : ℝ) ^ 35 / δ + 1
    have hK : 0 < K := by dsimp [K]; positivity
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).bound
      (show 0 < 1 / 200 by norm_num)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).eventually_ge_atTop (4 * Real.log K + 4)
    filter_upwards [h1, h2, eventually_ge_atTop (4 : ℝ)] with L hl hbig hL4
    have hLp : 0 < L := by linarith
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    change ‖Real.log L‖ ≤ (1 / 200 : ℝ) * ‖L ^ (99 / 100 : ℝ)‖ at hl
    rw [Real.norm_of_nonneg hlogL, Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _)] at hl
    have harg : Real.log K + 35 * Real.log L ≤ (1 / 2 : ℝ) * L ^ (99 / 100 : ℝ) := by linarith
    calc K * L ^ 35 = Real.exp (Real.log K + 35 * Real.log L) := by
           rw [Real.exp_add, Real.exp_log hK, show 35 * Real.log L = ((35 : ℕ) : ℝ) * Real.log L by norm_num,
             ← Real.log_pow, Real.exp_log (pow_pos hLp 35)]
      _ ≤ Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) := Real.exp_le_exp.mpr harg
  filter_upwards [eventually_nested_scales hj (B0Max j) hη0 hη4, hlog.eventually hdom,
    hlog.eventually_ge_atTop (4 : ℝ)] with N hS hdomN hL4
  let L := Real.log (N : ℝ)
  let L2 := Real.log L
  let Z := Zcut j N
  change 4 ≤ L at hL4
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hNp : (0 : ℝ) < (N : ℝ) := by have := hS.hN2; positivity
  have hZ_ge : (1 / 2 : ℝ) * Real.exp (L ^ (99 / 100 : ℝ)) ≤ (Z : ℝ) := by
    have hfl : Real.exp (L ^ (zetaVal j)) < (Z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge1 : Real.exp (L ^ (99 / 100 : ℝ)) ≤ Real.exp (L ^ (zetaVal j)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 hζ.1.le)
    have hge2 : (2 : ℝ) ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
      have h1e : (1 : ℝ) ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
    linarith
  have hZpos : 0 < Z := by
    have hge2 : (2 : ℝ) ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
      have h1e : (1 : ℝ) ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ))]
    exact_mod_cast (show (1 : ℝ) ≤ (Z : ℝ) by linarith)
  have hZN : Z ≤ N := by
    have h1 : (Z : ℝ) ≤ (N : ℝ) := by
      calc (Z : ℝ) ≤ Real.exp (L ^ (zetaVal j)) := Nat.floor_le (Real.exp_pos _).le
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hζ.2.le)
        _ = (N : ℝ) := Real.exp_log hNp
    exact_mod_cast h1
  have hper_chain : ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
      |∑ v ∈ Finset.Icc 1 N,
        primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)| ≤
      L * ((N : ℝ) * (1 + L) ^ 9 / Real.sqrt (Z : ℝ)) := by
    intro k hk J hJ
    let mask (v : ℕ) (t : ℕ × ℕ) : ℝ :=
      if t.1 ≤ Ucut N ∧ t.2 ≤ Vcut N then (primeWindowF N η (EJtr j N k J) v / L) * roughInd Z v else 0
    have hmask : ∀ v t, |mask v t| ≤ 1 := by
      intro v t
      dsimp [mask]
      split_ifs
      · have bs1 := primeWindowF_nonneg N η (EJtr j N k J) v
        have bs2 := primeWindowF_EJtr_le_log hj hS hη0 hk hJ v
        have rs : 0 ≤ roughInd Z v ∧ roughInd Z v ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
        rw [abs_of_nonneg (mul_nonneg (div_nonneg bs1 hLp.le) rs.1)]
        simpa using mul_le_mul ((div_le_one hLp).mpr bs2) rs.2 rs.1 zero_le_one
      · norm_num
    have hid : (∑ v ∈ Finset.Icc 1 N,
          primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)) =
        L * GoldbachPreparation.TypeIDegenerate.mass N Z mask := by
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
    exact mul_le_mul_of_nonneg_left
      (GoldbachPreparation.TypeIDegenerate.abs_mass_le hZpos hZN mask fun v _ t _ => hmask v t) hLp.le
  have h2L2 : 1 ≤ 2 * L2 := by dsimp [L2, L]; linarith [hS.hL2_pos]
  have hL2_le_L : L2 ≤ L := (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have h1L : 1 + L ≤ 2 * L := by linarith
  have hsqrtZ_pos : 0 < Real.sqrt (Z : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hZpos)
  have hfrac : 19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9) ≤ δ * Real.sqrt (Z : ℝ) := by
    have hsq : ((19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9)) / δ) ^ 2 ≤ (Z : ℝ) := by
      have hlin : 19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9) ≤ 19 * (2 : ℝ) ^ 34 * L ^ 35 := by
        calc 19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9)
            ≤ 19 * (2 * L) ^ 25 * (L * (2 * L) ^ 9) := by gcongr
          _ = 19 * (2 : ℝ) ^ 34 * L ^ 35 := by ring
      have hsq1 : ((19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9)) / δ) ^ 2 ≤
          ((19 * (2 : ℝ) ^ 35 / δ + 1) * L ^ 35) ^ 2 / 2 := by
        have hstep1 : 2 * ((19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9)) / δ) ≤
            (19 * (2 : ℝ) ^ 35 / δ + 1) * L ^ 35 := by
          have h1 : (19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9)) / δ ≤ 19 * (2 : ℝ) ^ 34 * L ^ 35 / δ :=
            div_le_div_of_nonneg_right hlin hδ.le
          have h2 : 2 * (19 * (2 : ℝ) ^ 34 * L ^ 35 / δ) = (19 * (2 : ℝ) ^ 35 / δ) * L ^ 35 := by ring
          nlinarith [pow_nonneg hLp.le 35]
        have hsq' := pow_le_pow_left₀ (by positivity) hstep1 2
        nlinarith [sq_nonneg ((19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9)) / δ)]
      exact hsq1.trans (by
        change (19 * (2 : ℝ) ^ 35 / δ + 1) * L ^ 35 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) at hdomN
        have hsq2 := pow_le_pow_left₀ (by positivity) hdomN 2
        rw [← Real.exp_nat_mul] at hsq2
        have hmul : (2 : ℕ) * ((1 / 2 : ℝ) * L ^ (99 / 100 : ℝ)) = L ^ (99 / 100 : ℝ) := by push_cast; ring
        rw [hmul] at hsq2
        linarith)
    have hle := (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
    exact (div_le_iff₀ hδ).mp hle |>.trans (by linarith)
  calc ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        |∑ v ∈ Finset.Icc 1 N,
          primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)|
      ≤ ∑ k ∈ Finset.Icc 7 25, ∑ _J ∈ Chains N k, (L * ((N : ℝ) * (1 + L) ^ 9 / Real.sqrt (Z : ℝ))) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun J hJ => hper_chain k hk J hJ
    _ ≤ ∑ _k ∈ Finset.Icc 7 25, (2 * L2) ^ 25 * (L * ((N : ℝ) * (1 + L) ^ 9 / Real.sqrt (Z : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Chains_card_le hS hk).trans
          (pow_le_pow_right₀ h2L2 (Finset.mem_Icc.mp hk).2)) (by positivity)
    _ = (19 * (2 * L2) ^ 25 * (L * (1 + L) ^ 9) / Real.sqrt (Z : ℝ)) * (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; norm_num; ring
    _ ≤ δ * (N : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
        exact (div_le_iff₀ hsqrtZ_pos).mpr (by linarith)

/-! ### 3. Main-term comparison (`window_sample_iff`, `theta_sample_window`, `finiteMainW_lower`) -/

lemma window_sample_iff {N a q : ℕ} {η : ℝ} (ha : 0 < a)
    (hord : 1 ≤ loWin N η ∧ loWin N η ≤ hiWin N η ∧ hiWin N η + 1 ≤ N) :
    q ∈ sample (N / a) (loSample N η a) (hiSample N η a) ↔
      q.Prime ∧ loWin N η ≤ N - a * q ∧ N - a * q ≤ hiWin N η ∧ a * q < N := by
  simp only [sample, Finset.mem_filter, Finset.mem_Icc, loSample, hiSample,
    Nat.div_lt_iff_lt_mul ha, Nat.le_div_iff_mul_le ha]
  rw [Nat.mul_comm q a]
  constructor
  · rintro ⟨_, hpr, hlo, hhi⟩
    refine ⟨hpr, by omega, by omega, by omega⟩
  · rintro ⟨hpr, hlo, hhi, hlt⟩
    refine ⟨⟨hpr.one_le, by omega⟩, hpr, by omega, by omega⟩

private lemma theta_sample_window {N a : ℕ} {η : ℝ} (ha : 0 < a)
    (hord : 1 ≤ loWin N η ∧ loWin N η ≤ hiWin N η ∧ hiWin N η + 1 ≤ N) :
    Chebyshev.theta (((N - loWin N η : ℕ) : ℝ) / (a : ℝ)) -
      Chebyshev.theta (((N - hiWin N η : ℕ) : ℝ) / (a : ℝ)) ≤
      ∑ q ∈ sample (N / a) (loSample N η a) (hiSample N η a), Real.log (q : ℝ) := by
  let xhi := ((N - loWin N η : ℕ) : ℝ) / (a : ℝ)
  let xlo := ((N - hiWin N η : ℕ) : ℝ) / (a : ℝ)
  let P (t : ℝ) := (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxle : xlo ≤ xhi := by
    apply div_le_div_of_nonneg_right _ ha_pos.le
    exact_mod_cast (show N - hiWin N η ≤ N - loWin N η by omega)
  have sub : P xlo ⊆ P xhi := by
    intro p hp; obtain ⟨h, pr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.mem_Icc.mp h).2.trans (Nat.floor_mono hxle)⟩, pr⟩
  have inc : P xhi \ P xlo ⊆ sample (N / a) (loSample N η a) (hiSample N η a) := by
    intro q hq
    obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hm, pr⟩ := Finset.mem_filter.mp hq
    have ql : xlo < (q : ℝ) := by
      by_contra! f
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor f⟩, pr⟩)
    have qr : (q : ℝ) ≤ xhi := (Nat.le_floor_iff (by dsimp [xhi]; positivity)).mp (Finset.mem_Icc.mp hm).2
    have h1 : ((N - hiWin N η : ℕ) : ℝ) < (q : ℝ) * (a : ℝ) := (div_lt_iff₀ ha_pos).mp ql
    have h2 : (q : ℝ) * (a : ℝ) ≤ ((N - loWin N η : ℕ) : ℝ) := (le_div_iff₀ ha_pos).mp qr
    have h1N : N - hiWin N η < a * q := by
      exact_mod_cast (by rw [Nat.cast_mul]; linarith : ((N - hiWin N η : ℕ) : ℝ) < ((a * q : ℕ) : ℝ))
    have h2N : a * q ≤ N - loWin N η := by
      exact_mod_cast (by rw [Nat.cast_mul]; linarith : ((a * q : ℕ) : ℝ) ≤ ((N - loWin N η : ℕ) : ℝ))
    exact (window_sample_iff ha hord).mpr ⟨pr, by omega, by omega, by omega⟩
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  change (∑ q ∈ P xhi, Real.log (q : ℝ)) - (∑ q ∈ P xlo, Real.log (q : ℝ)) ≤ _
  rw [← Finset.sum_sdiff_eq_sub sub]
  exact Finset.sum_le_sum_of_subset_of_nonneg inc fun q hq _ =>
    Real.log_nonneg (by exact_mod_cast ((window_sample_iff ha hord).mp hq).1.one_le)

private lemma main_le_sample_window {N : ℕ} {η : ℝ}
    (hord : 1 ≤ loWin N η ∧ loWin N η ≤ hiWin N η ∧ hiWin N η + 1 ≤ N)
    (fam : Finset ℕ) (ha : ∀ a ∈ fam, 0 < a) :
    finiteMainW N η fam ≤
      ∑ a ∈ fam, S0 (N * a) *
        ∑ q ∈ sample (N / a) (loSample N η a) (hiSample N η a), Real.log (q : ℝ) :=
  Finset.sum_le_sum fun a hm => mul_le_mul_of_nonneg_left (theta_sample_window (ha a hm) hord)
    (S0_pos _).le

private lemma finiteMainW_lower_chains {j : ℕ} (hj : 1 ≤ j) {η γ : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hγ0 : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
      (1 - 2 * η - 3 * γ) * (N : ℝ) * massWeight N (EJtr j N k J) ≤
        finiteMainW N η (EJtr j N k J) := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have h1 := ht.eventually (lt_mem_nhds (by linarith : 1 - γ < 1))
  have h2 := ht.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + γ))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (h1.and h2)
  have hgrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max (2 * max 1 Y / η) (2 / γ))
  filter_upwards [eventually_nested_scales hj (B0Max j) hη0 hη4, hgrow,
    eventually_ge_atTop (⌈2 / γ⌉₊ + 4)] with N hS hgr hN
  change max (2 * max 1 Y / η) (2 / γ) ≤ (N : ℝ) ^ (99 / 100 : ℝ) at hgr
  have hNp : (0 : ℝ) < (N : ℝ) := by have := hS.hN2; positivity
  have hN_ge_2γ : 2 ≤ γ * (N : ℝ) := by
    have h1' : 2 / γ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / γ⌉₊ ≤ N))
    have := (div_le_iff₀ hγ0).mp h1'; linarith
  have hlo_ub : (loWin N η : ℝ) ≤ η * (N : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hhi_lb : (1 - η) * (N : ℝ) - 1 ≤ (hiWin N η : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - η) * (N : ℝ)); unfold hiWin; linarith
  have hhi_ub : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by nlinarith)
  have hN_sub_lo : (1 - η - γ) * (N : ℝ) ≤ ((N - loWin N η : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := hS.hWin_ord; omega)]; linarith
  have hN_sub_hi_ub : ((N - hiWin N η : ℕ) : ℝ) ≤ (η + γ) * (N : ℝ) := by
    rw [Nat.cast_sub (by have := hS.hWin_ord; omega)]; linarith
  have hN_sub_hi_lb : η * (N : ℝ) ≤ ((N - hiWin N η : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := hS.hWin_ord; omega)]; linarith
  intro k hk J hJ
  unfold finiteMainW massWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have heP := EJtr_props hS hk hJ he
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast heP.1
  let xhi := ((N - loWin N η : ℕ) : ℝ) / (e : ℝ)
  let xlo := ((N - hiWin N η : ℕ) : ℝ) / (e : ℝ)
  have hxlo_ge : max 1 Y ≤ xlo := by
    apply (le_div_iff₀ hepos).mpr
    have hprod : (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNp]; norm_num
    have hgr1 : 2 * max 1 Y / η ≤ (N : ℝ) ^ (99 / 100 : ℝ) := (le_max_left _ _).trans hgr
    have hgr2 : 2 * max 1 Y ≤ η * (N : ℝ) ^ (99 / 100 : ℝ) := by
      have := (div_le_iff₀ hη0).mp hgr1; linarith
    have hmx0 : 0 ≤ max 1 Y := le_trans zero_le_one (le_max_left _ _)
    calc max 1 Y * (e : ℝ) ≤ (2 * max 1 Y) * (e : ℝ) := by nlinarith
      _ ≤ (η * (N : ℝ) ^ (99 / 100 : ℝ)) * (N : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul hgr2 heP.2.1 hepos.le (by positivity)
      _ = η * ((N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) := by ring
      _ = η * (N : ℝ) := by rw [hprod]
      _ ≤ ((N - hiWin N η : ℕ) : ℝ) := hN_sub_hi_lb
  have hxle : xlo ≤ xhi := div_le_div_of_nonneg_right
    (by exact_mod_cast (show N - hiWin N η ≤ N - loWin N η by have := hS.hWin_ord; omega)) hepos.le
  have hxlo_pos : 0 < xlo := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hxlo_ge)
  have hxhi_pos : 0 < xhi := lt_of_lt_of_le hxlo_pos hxle
  have hxlo_Y : Y ≤ xlo := (le_max_right _ _).trans hxlo_ge
  have hxhi_Y : Y ≤ xhi := hxlo_Y.trans hxle
  have hth_hi := (lt_div_iff₀ hxhi_pos).mp (hY xhi hxhi_Y).1
  have hth_lo := (div_lt_iff₀ hxlo_pos).mp (hY xlo hxlo_Y).2
  have hxhi_lb : (1 - η - γ) * ((N : ℝ) / (e : ℝ)) ≤ xhi := by
    dsimp [xhi]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hN_sub_lo hepos.le
  have hxlo_ub : xlo ≤ (η + γ) * ((N : ℝ) / (e : ℝ)) := by
    dsimp [xlo]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hN_sub_hi_ub hepos.le
  have hdiff : (1 - 2 * η - 3 * γ) * ((N : ℝ) / (e : ℝ)) ≤
      Chebyshev.theta xhi - Chebyshev.theta xlo := by
    have hcoeff : 1 - 2 * η - 3 * γ ≤ (1 - γ) * (1 - η - γ) - (1 + γ) * (η + γ) := by
      nlinarith
    have hNe : 0 ≤ (N : ℝ) / (e : ℝ) := by positivity
    calc (1 - 2 * η - 3 * γ) * ((N : ℝ) / (e : ℝ))
        ≤ ((1 - γ) * (1 - η - γ) - (1 + γ) * (η + γ)) * ((N : ℝ) / (e : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff hNe
      _ = (1 - γ) * ((1 - η - γ) * ((N : ℝ) / (e : ℝ))) - (1 + γ) * ((η + γ) * ((N : ℝ) / (e : ℝ))) := by ring
      _ ≤ (1 - γ) * xhi - (1 + γ) * xlo := by
          have h1' : (1 - γ) * ((1 - η - γ) * ((N : ℝ) / (e : ℝ))) ≤ (1 - γ) * xhi :=
            mul_le_mul_of_nonneg_left hxhi_lb (by linarith)
          have h2' : (1 + γ) * xlo ≤ (1 + γ) * ((η + γ) * ((N : ℝ) / (e : ℝ))) :=
            mul_le_mul_of_nonneg_left hxlo_ub (by linarith)
          linarith
      _ ≤ Chebyshev.theta xhi - Chebyshev.theta xlo := by linarith
  calc (1 - 2 * η - 3 * γ) * (N : ℝ) * (S0 (N * e) / (e : ℝ))
      = S0 (N * e) * ((1 - 2 * η - 3 * γ) * ((N : ℝ) / (e : ℝ))) := by ring
    _ ≤ S0 (N * e) * (Chebyshev.theta xhi - Chebyshev.theta xlo) :=
        mul_le_mul_of_nonneg_left hdiff (S0_pos _).le

/-! ### 4. Linking the summed Vaughan LHS to `piJb j N` -/

lemma sum_chains_vaughan_le_piJb {j N Z : ℕ} {B0 η : ℝ} (hj : 1 ≤ j)
    (hS : NestedScales j N B0 η) (hη0 : 0 < η) :
    ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
      ∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v ≤
    (Real.log (N : ℝ)) ^ 2 * (piJb j N : ℝ) +
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  let L := Real.log (N : ℝ)
  have hLnn : 0 ≤ L := by dsimp [L]; linarith [hS.hL2]
  have hsplit : ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
      (∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) =
      (∑ v ∈ (Finset.Icc 1 N).filter Nat.Prime,
        vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) +
      (∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
        vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) := fun k _ J _ =>
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime _).symm
  have hrew : (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        ∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) =
      (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        ∑ v ∈ (Finset.Icc 1 N).filter Nat.Prime,
          vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) +
      (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
        ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
          vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) := by
    rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun J hJ => hsplit k hk J hJ]
    simp_rw [Finset.sum_add_distrib]
  rw [hrew]
  apply add_le_add
  · have hpr : (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
          ∑ v ∈ (Finset.Icc 1 N).filter Nat.Prime,
            vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) ≤
        ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            Real.log (p : ℝ) * primeWindowF N η (EJtr j N k J) p := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun p hp => ?_
      rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      have hrf : roughInd Z p ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
      have hfw := primeWindowF_nonneg N η (EJtr j N k J) p
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      calc Real.log (p : ℝ) * roughInd Z p * primeWindowF N η (EJtr j N k J) p
          ≤ Real.log (p : ℝ) * 1 * primeWindowF N η (EJtr j N k J) p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrf hlp) hfw
        _ = Real.log (p : ℝ) * primeWindowF N η (EJtr j N k J) p := by ring
    exact hpr.trans (sum_primeWindowF_le_piJb hj hS hη0)
  · have hswap : (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k,
          ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
            vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) =
        ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
          vonMangoldt v * roughInd Z v *
            (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v) := by
      have h1 : ∀ k ∈ Finset.Icc 7 25,
          (∑ J ∈ Chains N k, ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
            vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) =
          ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
            ∑ J ∈ Chains N k, vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hpt : ∀ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
        vonMangoldt v * roughInd Z v *
          (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v) ≤
        L * vonMangoldt v := by
      intro v _
      have hvm : 0 ≤ vonMangoldt v := vonMangoldt_nonneg
      have hrf1 : roughInd Z v ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
      have hrf0 : 0 ≤ roughInd Z v := by unfold roughInd; split_ifs <;> norm_num
      have hsum_le : (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v) ≤ L := by
        by_cases hwin : loWin N η ≤ v ∧ v ≤ hiWin N η
        · have hvN : v < N := by have := hS.hWin_ord.2.2; omega
          have hNp1 : 1 ≤ N - v := by omega
          have hNp3 : ((N - v : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
            have : ((N - v : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N v
            linarith
          have hW := (Wtr_le_one hj hS hNp1 hNp3).1
          have hinner : (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v) ≤
              L * Wtr j N (N - v) := by
            unfold Wtr
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun J hJ => ?_
            rw [primeWindowF_eq_marks hS hη0 hk hJ hwin.1 hwin.2,
              divisorMarks_eq_AJ_filter hS hk hJ, Finset.mul_sum, Complex.re_sum]
            refine Finset.sum_le_sum fun a _ =>
              (Complex.re_le_norm _).trans (cJlog_norm_le_cJtr J ((Nat.div_le_self (N - v) a).trans (Nat.sub_le N v)))
          exact hinner.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW hLnn)
        · have hz : ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v = 0 := by
            intro k _ J _; unfold primeWindowF; rw [ite_eq_right hwin]
          rw [Finset.sum_eq_zero (fun k hk => Finset.sum_eq_zero (hz k hk))]; exact hLnn
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => primeWindowF_nonneg ..
      calc vonMangoldt v * roughInd Z v *
            (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v)
          ≤ vonMangoldt v * 1 * L :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrf1 hvm) hsum_le hsum_nn (by positivity)
        _ = L * vonMangoldt v := by ring
    have hpsi : ∑ v ∈ (Finset.Ioc 0 N).filter (fun v => ¬ Nat.Prime v), vonMangoldt v ≤
        2 * Real.sqrt (N : ℝ) * L := by
      have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
      rw [Nat.floor_natCast] at h1
      have h2 := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega))
      linarith
    have hIcc_eq : Finset.Icc 1 N = Finset.Ioc 0 N := by ext x; simp; omega
    calc ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v),
          vonMangoldt v * roughInd Z v *
            (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, primeWindowF N η (EJtr j N k J) v)
        ≤ ∑ v ∈ (Finset.Icc 1 N).filter (fun v => ¬ Nat.Prime v), L * vonMangoldt v :=
          Finset.sum_le_sum hpt
      _ = L * ∑ v ∈ (Finset.Ioc 0 N).filter (fun v => ¬ Nat.Prime v), vonMangoldt v := by
          rw [← Finset.mul_sum, hIcc_eq]
      _ ≤ L * (2 * Real.sqrt (N : ℝ) * L) := mul_le_mul_of_nonneg_left hpsi hLnn
      _ = 2 * Real.sqrt (N : ℝ) * L ^ 2 := by ring

/-! ### 5. General window assembly and exact frozen target theorem -/

theorem main_window_lower_of_inputs
    (hMert : mertensWindowStmt) (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    (hTI : TypeIWindowStmt) {j : ℕ} (hj : 50 ≤ j)
    {η γ : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hγ0 : 0 < γ) (hγ8 : γ ≤ 1 / 8) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((1 - 2 * η - 4 * γ) * ((1 - 3 / 10000) * beta25 (j - 1) - γ) - γ) *
        (S0 N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
          (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)) ≤
        (piJb j N : ℝ) := by
  have hj1 : 1 ≤ j := by omega
  have hζ := zetaVal_bounds hj1
  obtain ⟨C1, hC1, hrow⟩ := hTI (by linarith [hζ.1]) hζ.2 hη0 hη4
  let δerr : ℝ := (γ / 3) * (2 * C2) / (Nat.factorial (j - 1) : ℝ)
  have hδerr : 0 < δerr := by dsimp [δerr]; positivity [C2_pos, Nat.factorial_pos (j - 1)]
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL2 := Real.tendsto_log_atTop.comp hlog
  have hV_cond : ∀ᶠ N : ℕ in atTop,
      (Vcut N : ℝ) < η * (N : ℝ) ∧
      (N : ℝ) ^ (1 / 100 : ℝ) * (Vcut N : ℝ) < η * (N : ℝ) ∧
      (Zcut j N : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 59 / 100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (1 / η)
    have h2 := hlog.eventually (eventually_rpow_le_rpow (c := 4) (a := zetaVal j) (b := 1) hζ.2)
    filter_upwards [h1, h2, eventually_ge_atTop (4 : ℕ)] with N hg1 hg2 hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hV : (Vcut N : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hmul : 1 < η * (N : ℝ) ^ (59 / 100 : ℝ) := by
      have := (div_lt_iff₀ hη0).mp hg1
      dsimp only [Function.comp_apply] at this
      linarith
    have hsc : (N : ℝ) ^ (59 / 100 : ℝ) * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]; norm_num
    have hpart2 : (N : ℝ) ^ (1 / 100 : ℝ) * (Vcut N : ℝ) < η * (N : ℝ) := by
      calc (N : ℝ) ^ (1 / 100 : ℝ) * (Vcut N : ℝ)
          ≤ (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ = 1 * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) := (one_mul _).symm
        _ < (η * (N : ℝ) ^ (59 / 100 : ℝ)) * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) :=
            mul_lt_mul_of_pos_right hmul (by positivity)
        _ = η * (N : ℝ) := by rw [mul_assoc, hsc]
    have hpart1 : (Vcut N : ℝ) < η * (N : ℝ) := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      calc (Vcut N : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) * (Vcut N : ℝ) :=
            le_mul_of_one_le_left (Nat.cast_nonneg _) h1N
        _ < η * (N : ℝ) := hpart2
    have hpart3 : (Zcut j N : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hZ : (Zcut j N : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) :=
        Nat.floor_le (Real.exp_pos _).le
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      change 4 * (Real.log (N : ℝ)) ^ (zetaVal j) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) at hg2
      rw [Real.rpow_one] at hg2
      have hlt : (Real.log (N : ℝ)) ^ (zetaVal j) < (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
      calc (Zcut j N : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) := hZ
        _ < Real.exp ((1 / 2 : ℝ) * Real.log (N : ℝ)) := Real.exp_lt_exp.mpr hlt
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hNp, mul_comm]
    exact ⟨hpart1, hpart2, hpart3⟩
  have hnonprime_small : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ δerr * (N : ℝ) := by
    have hbd := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < δerr / 2 by positivity)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbd,
      hlog.eventually_gt_atTop 1, eventually_ge_atTop (1 : ℕ)] with N h _ _
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    simp only [Real.norm_eq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.sqrt (N : ℝ) by positivity)
    calc 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ 2 * Real.sqrt (N : ℝ) * ((δerr / 2) * Real.sqrt (N : ℝ)) := hmul
      _ = δerr * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = δerr * (N : ℝ) := by rw [Real.mul_self_sqrt hN0]
  filter_upwards [hrow, discarded_rows_total hj1 hη0 hη4 hδerr,
    remaining_total_bound hMert hST hPT hj1 hη0 hη4 hδerr,
    finiteMainW_lower_chains hj1 hη0 hη4 hγ0 hγ8,
    nested_mass_lower hMert hj (B0Max j) hη0 hη4 hγ0,
    eventually_nested_scales hj1 (B0Max j) hη0 hη4,
    hV_cond, hnonprime_small,
    hlog.eventually_ge_atTop (max 2 (C1 / (γ * (2 * C2))))]
    with N hT1 hDegTot hRemTot hFMain hMass hS hVc hNpSm hLbig
  intro hEven
  let L := Real.log (N : ℝ)
  let L2 := Real.log L
  let Z := Zcut j N
  change max 2 (C1 / (γ * (2 * C2))) ≤ L at hLbig
  have hLp : 0 < L := by linarith [(le_max_left _ _).trans hLbig]
  have hL_C1 : C1 / (γ * (2 * C2)) ≤ L := (le_max_right _ _).trans hLbig
  have hL2_ge1 : 1 ≤ L2 := by dsimp [L2, L]; linarith [hS.hL2_pos]
  have hUV : Ucut N ≤ Vcut N :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega)) (by norm_num))
  have hhi_ub : (hiWin N η : ℝ) ≤ (1 - η) * (N : ℝ) := Nat.floor_le (by
    have := hS.hN2; nlinarith)
  have hhi_leN : hiWin N η ≤ N := by have := hS.hWin_ord.2.2; omega
  -- Per-chain Type I + Vaughan decomposition
  have hper_chain : ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
      (1 - 2 * η - 4 * γ) * (N : ℝ) * massWeight N (EJtr j N k J) -
        |∑ v ∈ Finset.Icc 1 N,
          primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)| -
        |remainingW N Z η (EJtr j N k J)| ≤
        ∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v := by
    intro k hk J hJ
    have hfam_cond : ∀ a ∈ EJtr j N k J, 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) ∧ a.Coprime N ∧
        (∀ p ∈ a.primeFactors, p ≤ Z) ∧
        (∀ q : ℕ, loSample N η a < q → q ≤ hiSample N η a → Z < q) := by
      intro a ha
      have h := EJtr_props hS hk hJ ha
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun q hlo hhi => ?_⟩
      have hlo' : N - hiWin N η ≤ a * q := by
        have h1 := (Nat.div_lt_iff_lt_mul h.1).mp hlo
        have h2 := hS.hWin_ord.2.2
        rw [Nat.mul_comm] at h1; omega
      have hNv : η * (N : ℝ) ≤ ((N - hiWin N η : ℕ) : ℝ) := by
        rw [Nat.cast_sub hhi_leN]; linarith
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h.1
      have hq_gt : (Z : ℝ) < (q : ℝ) := by
        calc (Z : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := hVc.2.2
          _ < (η * (N : ℝ) - 2) / (N : ℝ) ^ (1 / 100 : ℝ) := hS.hWin_q
          _ ≤ (η * (N : ℝ)) / (a : ℝ) := by
              apply div_le_div₀ (by positivity) (by linarith) ha_pos h.2.1
          _ ≤ ((a * q : ℕ) : ℝ) / (a : ℝ) := by
              apply div_le_div_of_nonneg_right _ ha_pos.le
              exact hNv.trans (by exact_mod_cast hlo')
          _ = (q : ℝ) := by rw [Nat.cast_mul, mul_div_cancel_left₀ _ ha_pos.ne']
      exact_mod_cast hq_gt
    have hVmask : ∀ v, primeWindowF N η (EJtr j N k J) v ≠ 0 →
        (∀ t : ℕ, t ∣ v → t ≤ Vcut N → 0 < t → t.Coprime N) ∧ Vcut N < v := by
      intro v hv
      obtain ⟨⟨hvlo, hvhi⟩, e, he, hdvd, hqp⟩ := FW_support_local hv
      have heF := hfam_cond e he
      set q := (N - v) / e
      have heq : e * q = N - v := Nat.mul_div_cancel' hdvd
      have hvN : v ≤ N := hvhi.trans hhi_leN
      have hNv_ge : η * (N : ℝ) ≤ ((e * q : ℕ) : ℝ) := by
        rw [heq, Nat.cast_sub hvN]
        have : (v : ℝ) ≤ (hiWin N η : ℝ) := by exact_mod_cast hvhi
        linarith
      have hVq : Vcut N < q := by
        by_contra! hle
        have h1 : (e : ℝ) * (Vcut N : ℝ) < η * (N : ℝ) :=
          (mul_le_mul_of_nonneg_right heF.2.1 (Nat.cast_nonneg _)).trans_lt hVc.2.1
        have h2 : (q : ℝ) ≤ (Vcut N : ℝ) := by exact_mod_cast hle
        have h3 : (e : ℝ) * (q : ℝ) ≤ (e : ℝ) * (Vcut N : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        rw [Nat.cast_mul] at hNv_ge
        linarith
      have hVv : Vcut N < v := by
        have h1 : (Vcut N : ℝ) < η * (N : ℝ) := hVc.1
        have h2 : η * (N : ℝ) ≤ (loWin N η : ℝ) := Nat.le_ceil _
        have h3 : (loWin N η : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvlo
        exact_mod_cast (h1.trans_le (h2.trans h3))
      exact ⟨fun t ht hts ht0 => coprime_below_cofactor_local heF.2.2.1 hqp heq ht ht0 (hts.trans_lt hVq), hVv⟩
    have hdec := signed_small_decomp_window N Z (Ucut N) (Vcut N) η hhi_leN (EJtr j N k J) hUV hVmask
    have hT1s := (abs_le.mp (hT1 (EJtr j N k J) hEven hfam_cond)).1
    have hSamp := main_le_sample_window hS.hWin_ord (EJtr j N k J) (fun e he => (hfam_cond e he).1)
    have hFM := hFMain k hk J hJ
    have hDeg_lb : -(∑ v ∈ Finset.Icc 1 N,
        primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)) ≥
      -|∑ v ∈ Finset.Icc 1 N,
        primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)| := by
      linarith [le_abs_self (∑ v ∈ Finset.Icc 1 N,
        primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v))]
    have hRem_lb : -|remainingW N Z η (EJtr j N k J)| ≤ remainingW N Z η (EJtr j N k J) := neg_abs_le _
    have hcoef : C1 * (N : ℝ) * L ^ (-(1 : ℝ)) * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) ≤
        γ * (N : ℝ) * massWeight N (EJtr j N k J) := by
      have hmass_ge : (2 * C2) * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) ≤ massWeight N (EJtr j N k J) := by
        unfold massWeight
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (S0_ge_two_C2 _) (Nat.cast_nonneg _)
      have hdiv : C1 / L ≤ γ * (2 * C2) := by
        rw [div_le_iff₀ hLp]
        have := (div_le_iff₀ (show 0 < γ * (2 * C2) by positivity [C2_pos])).mp hL_C1
        linarith
      rw [Real.rpow_neg_one]
      have hVnn : 0 ≤ ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      calc C1 * (N : ℝ) * L⁻¹ * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ))
          = (N : ℝ) * (C1 / L) * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) := by ring
        _ ≤ (N : ℝ) * (γ * (2 * C2)) * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)) hVnn
        _ = (γ * (N : ℝ)) * ((2 * C2) * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ))) := by ring
        _ ≤ (γ * (N : ℝ)) * massWeight N (EJtr j N k J) :=
            mul_le_mul_of_nonneg_left hmass_ge (by positivity)
        _ = γ * (N : ℝ) * massWeight N (EJtr j N k J) := by ring
    change (∑ v ∈ Finset.Icc 1 N, vonMangoldt v * roughInd Z v * primeWindowF N η (EJtr j N k J) v) =
      (∑ v ∈ Finset.Icc 1 N, primeWindowF N η (EJtr j N k J) v * (roughInd Z v * rowValue N Z (Ucut N) (Vcut N) v)) -
      (∑ v ∈ Finset.Icc 1 N, primeWindowF N η (EJtr j N k J) v * (roughInd Z v * degSum Z (Ucut N) (Vcut N) v)) +
      remainingW N Z η (EJtr j N k J) at hdec
    change -(C1 * (N : ℝ) * L ^ (-(1 : ℝ)) * ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) ≤
      (∑ v ∈ Finset.Icc 1 N, primeWindowF N η (EJtr j N k J) v * (roughInd Z v * rowValue N Z (Ucut N) (Vcut N) v)) -
      (∑ a ∈ EJtr j N k J, S0 (N * a) * ∑ q ∈ sample (N / a) (loSample N η a) (hiSample N η a), Real.log (q : ℝ)) at hT1s
    linarith only [hdec, hT1s, hSamp, hFM, hDeg_lb, hRem_lb, hcoef]
  -- Sum over all k ∈ Icc 7 25 and J ∈ Chains N k
  have hsum_lb := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun J hJ => hper_chain k hk J hJ
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_lb
  -- Lower bound on total massWeight
  have hmass_sum : S0 N * (((1 - 3 / 10000) * beta25 (j - 1) - γ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) ≤
      ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, massWeight N (EJtr j N k J) := by
    have hge : ∀ k ∈ Finset.Icc 7 25, ∀ J ∈ Chains N k,
        S0 N * (∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) ≤ massWeight N (EJtr j N k J) := by
      intro k hk J hJ
      unfold massWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have heF := EJtr_props hS hk hJ he
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (S0_mul_coprime_ge hS.hN2 heF.1 heF.2.2.1) (Nat.cast_nonneg _)
    calc S0 N * (((1 - 3 / 10000) * beta25 (j - 1) - γ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ))
        ≤ S0 N * ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) :=
          mul_le_mul_of_nonneg_left hMass (S0_pos N).le
      _ = ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, S0 N * ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, massWeight N (EJtr j N k J) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun J hJ => hge k hk J hJ
  -- Bound the three total errors (degenerate, Type II, non-prime) by γ * S0 N * N * L2^(j-1) / (j-1)!
  have h3err : 3 * (δerr * (N : ℝ)) ≤
      γ * (S0 N * (N : ℝ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) := by
    have hL2pow : (1 : ℝ) ≤ L2 ^ (j - 1) := one_le_pow₀ hL2_ge1
    have hfac_pos : (0 : ℝ) < (Nat.factorial (j - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (j - 1)
    have hS0N : 0 ≤ S0 N * (N : ℝ) := mul_nonneg (S0_pos N).le (Nat.cast_nonneg N)
    calc 3 * (δerr * (N : ℝ))
        = γ * ((2 * C2) * (N : ℝ) * 1 / (Nat.factorial (j - 1) : ℝ)) := by dsimp [δerr]; ring
      _ ≤ γ * (S0 N * (N : ℝ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) := by
          gcongr
          exact S0_ge_two_C2 N
  have hpi := sum_chains_vaughan_le_piJb (Z := Z) hj1 hS hη0
  have hcoeff_nn : 0 ≤ (1 - 2 * η - 4 * γ) * (N : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg N)
  have hmain1 := mul_le_mul_of_nonneg_left hmass_sum hcoeff_nn
  have hcomb : ((1 - 2 * η - 4 * γ) * ((1 - 3 / 10000) * beta25 (j - 1) - γ) - γ) *
        (S0 N * (N : ℝ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) ≤
      L ^ 2 * (piJb j N : ℝ) := by
    have hlin : ((1 - 2 * η - 4 * γ) * (N : ℝ)) *
          (S0 N * (((1 - 3 / 10000) * beta25 (j - 1) - γ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ))) -
        γ * (S0 N * (N : ℝ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) =
        ((1 - 2 * η - 4 * γ) * ((1 - 3 / 10000) * beta25 (j - 1) - γ) - γ) *
          (S0 N * (N : ℝ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) := by ring
    linarith only [hsum_lb, hmain1, hDegTot, hRemTot, hNpSm, h3err, hpi, hlin]
  have hLsq_pos : 0 < L ^ 2 := pow_pos hLp 2
  have hdiv : ((1 - 2 * η - 4 * γ) * ((1 - 3 / 10000) * beta25 (j - 1) - γ) - γ) *
        (S0 N * (N : ℝ) * L2 ^ (j - 1) / (((Nat.factorial (j - 1)) : ℝ) * L ^ 2)) =
      (((1 - 2 * η - 4 * γ) * ((1 - 3 / 10000) * beta25 (j - 1) - γ) - γ) *
        (S0 N * (N : ℝ) * L2 ^ (j - 1) / (Nat.factorial (j - 1) : ℝ))) / L ^ 2 := by
    have hfac_ne : ((Nat.factorial (j - 1) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (j - 1)).ne'
    field_simp [hfac_ne, hLsq_pos.ne']
  rw [hdiv, div_le_iff₀ hLsq_pos]
  linarith [mul_comm (L ^ 2) (piJb j N : ℝ)]

/-- Exact frozen target statement of `L-goldbach-kc-omega-target-half-j50` deduced from
the four upstream inputs (`mertensWindowStmt`, `SmallTwistsStmt`, `PrimeTwistStmt`, `TypeIWindowStmt`). -/
theorem frozen_target_of_inputs
    (hMert : mertensWindowStmt) (hST : SmallTwistsStmt) (hPT : PrimeTwistStmt)
    (hTI : TypeIWindowStmt) :
    (by
      classical
      exact
        let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
        let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
        let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
        let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
        (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
        ∀ j : ℕ, 50 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (1/2 - ε) * H j N ≤ (piJb j N : ℝ)) := by
  dsimp only
  intro _ j hj ε hε
  have hmain := main_window_lower_of_inputs hMert hST hPT hTI hj
    (η := 1 / 5000) (γ := 1 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbeta := beta25_ge_of_ge_50 hj
  have hcoef : (1 / 2 : ℝ) - ε ≤
      (1 - 2 * (1 / 5000 : ℝ) - 4 * (1 / 10000 : ℝ)) *
        ((1 - 3 / 10000 : ℝ) * beta25 (j - 1) - (1 / 10000 : ℝ)) - (1 / 10000 : ℝ) := by
    nlinarith
  have hl2 := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_ge_atTop (1 : ℝ)
  have hev : ∀ᶠ N : ℕ in atTop, Even N →
      (1 / 2 - ε) * (S0 N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
        (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)) ≤ (piJb j N : ℝ) := by
    filter_upwards [hmain, hl2] with N hN hL2 hEven
    have hHnn : 0 ≤ S0 N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
        (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      have hL2' : 0 ≤ Real.log (Real.log (N : ℝ)) := by change 1 ≤ Real.log (Real.log (N : ℝ)) at hL2; linarith
      have hS := (S0_pos N).le
      positivity
    exact (mul_le_mul_of_nonneg_right hcoef hHnn).trans (hN hEven)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN hEven => ?_⟩
  have h := hN₀ N hN hEven
  unfold S0 C2 piJb at h
  convert h using 2

end
end KcOmegaHalfJ50
