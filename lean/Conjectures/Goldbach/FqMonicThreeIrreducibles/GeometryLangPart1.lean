import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesGermEvaluation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

section

namespace GoldbachDesk.Hayes
open Polynomial

variable {k : Type*} [Field k]

theorem prefixAndResidue (g r F : k[X]) (hg : g.Monic) (hF : F.Monic)
    {l : ℕ} (hlen : g.natDegree + l ≤ F.natDegree) :
    ∃ P : k[X], P.Monic ∧ P.natDegree = F.natDegree ∧ g ∣ P - r ∧
      ∀ i, F.natDegree - l ≤ i → P.coeff i = F.coeff i := by
  let w : k[X] := (r - F) %ₘ g
  have hw : w.degree < (↑(F.natDegree - l) : WithBot ℕ) := by
    refine (degree_modByMonic_lt _ hg).trans_le ?_
    rw [degree_eq_natDegree hg.ne_zero]
    have hp : g.natDegree ≤ F.natDegree - l := by omega
    exact_mod_cast hp
  have hwF : w.degree < F.degree := by
    rw [degree_eq_natDegree hF.ne_zero]
    exact hw.trans_le (WithBot.coe_le_coe.mpr (Nat.sub_le _ _))
  refine ⟨F + w, hF.add_of_left hwF, natDegree_add_eq_left_of_degree_lt hwF, ?_, ?_⟩
  · have hcon : g ∣ w - (r - F) := dvd_modByMonic_sub _ _
    convert hcon using 1; abel
  · intro i hi
    rw [coeff_add, coeff_eq_zero_of_degree_lt (hw.trans_le (WithBot.coe_le_coe.mpr hi)), add_zero]

theorem prefixAndCoprimeResidues (g B r₁ r₂ F : k[X]) (hg : g.Monic)
    (hB : B.Monic) (hF : F.Monic) (hcop : IsCoprime g B)
    {l : ℕ} (hlen : g.natDegree + B.natDegree + l ≤ F.natDegree) :
    ∃ P : k[X], P.Monic ∧ P.natDegree = F.natDegree ∧ g ∣ P - r₁ ∧ B ∣ P - r₂ ∧
      ∀ i, F.natDegree - l ≤ i → P.coeff i = F.coeff i := by
  obtain ⟨a, b, h⟩ := hcop
  let r := r₁ * b * B + r₂ * a * g
  have hr₁ : g ∣ r - r₁ := by
    refine ⟨a * (r₂ - r₁), ?_⟩
    dsimp [r]
    linear_combination r₁ * h
  have hr₂ : B ∣ r - r₂ := by
    refine ⟨b * (r₁ - r₂), ?_⟩
    dsimp [r]
    linear_combination r₂ * h
  have hdeg : (g * B).natDegree + l ≤ F.natDegree := by
    simpa only [natDegree_mul hg.ne_zero hB.ne_zero] using hlen
  obtain ⟨P, hm, hn, hmod, hprefix⟩ := prefixAndResidue (g * B) r F (hg.mul hB) hF hdeg
  have h₁ := dvd_add ((dvd_mul_right g B).trans hmod) hr₁
  have h₂ := dvd_add ((dvd_mul_left B g).trans hmod) hr₂
  rw [sub_add_sub_cancel] at h₁ h₂
  exact ⟨P, hm, hn, h₁, h₂, hprefix⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial IntermediateField

theorem polynomialCoefficientRangeFinite {L : Type*} [Field L] (P : L[X]) :
    (Set.range P.coeff).Finite := by
  classical
  apply ((P.support.finite_toSet.image P.coeff).insert 0).subset
  rintro _ ⟨j,rfl⟩
  by_cases hz : P.coeff j = 0
  · exact Or.inl hz
  · exact Or.inr ⟨j, mem_support_iff.mpr hz, rfl⟩

noncomputable def sourceField (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (U V : L[X]) : IntermediateField K L :=
  adjoin K (Set.range U.coeff ∪ Set.range V.coeff)

theorem sourceFieldFiniteSepPrimitive {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (U V : L[X])
    (hs : ∀ i, IsSeparable K (U.coeff i) ∧ IsSeparable K (V.coeff i)) :
    FiniteDimensional K (sourceField K U V) ∧ Algebra.IsSeparable K (sourceField K U V) ∧
      ∃ y : sourceField K U V, adjoin K ({y} : Set (sourceField K U V)) = ⊤ := by
  let S := Set.range U.coeff ∪ Set.range V.coeff
  let : Finite S := Set.finite_coe_iff.mpr
    ((polynomialCoefficientRangeFinite U).union (polynomialCoefficientRangeFinite V))
  let hfd : FiniteDimensional K (sourceField K U V) := IntermediateField.finiteDimensional_adjoin
    (S := S) (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  let hsep : Algebra.IsSeparable K (sourceField K U V) := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable K L).mpr
    rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (hs i).1
    · exact (hs i).2
  exact ⟨hfd,hsep,Field.exists_primitive_element K (sourceField K U V)⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Function

variable {G ι : Type*} [CommGroup G]

def langOrbitRun (F : G →* G) (b : ℕ → G) (w : G) : ℕ → G
  | 0 => w
  | n+1 => F (langOrbitRun F b w n) / b n

theorem langOrbitLinear (F : G →* G) (b : ℕ → G) (w : G) (n : ℕ) :
    langOrbitRun F b w n = F^[n] w * langOrbitRun F b 1 n := by
  induction n with
  | zero => simp [langOrbitRun]
  | succ n ih =>
    rw [langOrbitRun, ih, map_mul, langOrbitRun, iterate_succ_apply']
    rw [mul_div_assoc]

theorem langOnCycle (F : G →* G) (b : ℕ → G) (h : ℕ)
    (hs : ∀ B : G, ∃ w : G, F^[h] w = w * B) :
    ∃ v : ℕ → G, v h = v 0 ∧ ∀ n, F (v n) = v (n+1) * b n := by
  obtain ⟨w, hw⟩ := hs (langOrbitRun F b 1 h)⁻¹
  refine ⟨langOrbitRun F b w, ?_, ?_⟩
  · rw [langOrbitLinear F b w h, hw, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  · intro n
    exact (div_mul_cancel _ _).symm

theorem langOnPermutation [Finite ι] (e : Equiv.Perm ι) (F : G →* G)
    (hs : ∀ h : ℕ, 0 < h → ∀ B : G, ∃ w : G, F^[h] w = w * B) (b : ι → G) :
    ∃ z : ι → G, ∀ i, F (z i) = z (e i) * b i := by
  classical
  let S := Equiv.Perm.SameCycle.setoid e
  let orbit : ι → Quotient S := Quotient.mk S
  let rep : Quotient S → ι := Quotient.out
  have ho (i : ι) : orbit (e i) = orbit i := by
    apply Quotient.sound
    exact (Equiv.Perm.SameCycle.refl e i).apply_left
  have hre (i : ι) : e.SameCycle (rep (orbit i)) i :=
    Quotient.exact (Quotient.out_eq (orbit i))
  let h (o : Quotient S) := minimalPeriod e (rep o)
  have hp (o) : 0 < h o := minimalPeriod_pos_of_mem_periodicPts (e.injective.mem_periodicPts (rep o))
  have hi (i : ι) : ∃ k < h (orbit i), e^[k] (rep (orbit i)) = i := by
    obtain ⟨j, hj⟩ := (hre i).exists_nat_pow_eq
    refine ⟨j % h (orbit i), Nat.mod_lt _ (hp _), ?_⟩
    rw [iterate_mod_minimalPeriod_eq]
    exact (congrFun (e.coe_pow j).symm _).trans hj
  choose k hk hki using hi
  have huo (o : Quotient S) : ∃ u : ℕ → G, u (h o) = u 0 ∧
      ∀ j, F (u j) = u (j+1) * b (e^[j] (rep o)) :=
    langOnCycle F (fun j => b (e^[j] (rep o))) (h o) (hs _ (hp o))
  choose u hu0 hu using huo
  refine ⟨fun i => u (orbit i) (k i), ?_⟩
  intro i
  change F (u (orbit i) (k i)) = u (orbit (e i)) (k (e i)) * b i
  rw [hu, hki, ho]
  congr 1
  have hnext : e^[k i + 1] (rep (orbit i)) = e i := by
    rw [iterate_succ_apply', hki]
  have hek := hki (e i)
  have hke := hk (e i)
  rw [ho] at hek hke
  by_cases hcase : k i + 1 < h (orbit i)
  · have hkey : k i + 1 = k (e i) :=
      (iterate_eq_iterate_iff_of_lt_minimalPeriod hcase hke).mp (hnext.trans hek.symm)
    rw [hkey]
  · have hlast : k i + 1 = h (orbit i) := by have := hk i; omega
    have hc : e^[k (e i)] (rep (orbit i)) = e^[0] (rep (orbit i)) := by
      rw [hek, ← hnext, hlast]
      exact isPeriodicPt_minimalPeriod _ _
    have hzero : k (e i) = 0 :=
      (iterate_eq_iterate_iff_of_lt_minimalPeriod hke (hp _)).mp hc
    rw [hlast, hzero, hu0]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial

variable {L : Type*} [Field L]

noncomputable def localTaylor (a : L) : L[X] →+* PowerSeries L :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom a).toRingHom

theorem localTaylorCoeff (a : L) (P : L[X]) (i : ℕ) :
    PowerSeries.coeff i (localTaylor a P) = (taylor a P).coeff i := Polynomial.coeff_coe _ _

theorem localTaylorMap (F : L →+* L) (a : L) (P : L[X]) :
    (localTaylor a P).map F = localTaylor (F a) (P.map F) := by
  ext i
  simp only [PowerSeries.coeff_map, localTaylorCoeff, ← Polynomial.map_taylor, Polynomial.coeff_map]

theorem localTaylorCongruence (a : L) (k : ℕ) (P R : L[X]) :
    (X - C a)^k ∣ P-R ↔ (localTaylor a P).trunc k = (localTaylor a R).trunc k := by
  have hdiv : (X - C a)^k ∣ P-R ↔ X^k ∣ taylor a (P-R) := by
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨taylor a v, ?_⟩
      rw [hv, taylor_mul, taylor_pow, taylor_X_sub_C]
    · rintro ⟨v, hv⟩
      refine ⟨taylor (-a) v, taylor_injective a ?_⟩
      rw [hv, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel, taylor_zero]
  rw [hdiv, X_pow_dvd_iff]
  constructor
  · intro h
    ext j
    simp only [PowerSeries.coeff_trunc, localTaylorCoeff]
    split_ifs with hj
    · exact sub_eq_zero.mp (by simpa only [map_sub, coeff_sub] using h j hj)
    · rfl
  · intro h j hj
    have hh := congrArg (fun A : L[X] => A.coeff j) h
    simpa only [PowerSeries.coeff_trunc, ite_eq_left hj, localTaylorCoeff, map_sub, coeff_sub,
      sub_eq_zero] using hh

theorem interpolateLocalTaylor {ι : Type*} [Fintype ι] (x : ι → L)
    (hx : Function.Injective x) (w : ι → PowerSeries L) (k : ℕ) :
    ∃ P : L[X], ∀ i, (localTaylor (x i) P).trunc k = (w i).trunc k := by
  classical
  let base (i : ι) : L[X] := (X - C (x i))^k
  let I (i : ι) := Ideal.span ({base i} : Set L[X])
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx.ne hij)).isUnit).pow
  let r (i : ι) := taylor (-x i) ((w i).trunc k)
  obtain ⟨P, hP⟩ := Ideal.exists_forall_sub_mem_ideal hp r
  refine ⟨P, fun i => ?_⟩
  have hd : base i ∣ P - r i := Ideal.mem_span_singleton.mp (hP i)
  rw [(localTaylorCongruence (x i) k P (r i)).mp hd]
  change (↑(taylor (x i) (taylor (-x i) ((w i).trunc k))) : PowerSeries L).trunc k = _
  rw [taylor_taylor, add_neg_cancel, taylor_zero, PowerSeries.trunc_trunc]

theorem productJetCongruence {k : ℕ} {u v w : PowerSeries L} (h : u.trunc k = v.trunc k) :
    (u*w).trunc k = (v*w).trunc k := by
  rw [← PowerSeries.trunc_trunc_mul u w, ← PowerSeries.trunc_trunc_mul v w, h]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open scoped BigOperators
open IntermediateField

theorem separableFrobeniusCoordinates {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Fintype ι] (p e : ℕ) [ExpChar K p] (he : 0 < e)
    (x : ι → L) (M : ι → ι → K)
    (eqn : ∀ i, x i = ∑ j, algebraMap K L (M i j) * (x j)^(p^e)) :
    ∀ i, IsSeparable K (x i) := by
  classical
  let S := separableClosure K L
  let : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  let : ExpChar L p := expChar_of_injective_algebraMap (algebraMap K L).injective p
  have powers (i : ι) : ∃ n : ℕ, (x i)^(p^n) ∈ S := by
    obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem S p (x i)
    exact ⟨n, hz ▸ z.property⟩
  choose m hm using powers
  let T := ∑ i, m i
  have hle (i : ι) : m i ≤ T := Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
  have large (n : ℕ) (hn : T ≤ n) (i : ι) : (x i) ^ (p^n) ∈ S := by
    have hh : m i ≤ n := (hle i).trans hn
    have hw := S.toSubalgebra.pow_mem (hm i) (p^(n-m i) : ℕ)
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hh] at hw
    exact hw
  have down (r : ℕ) (h : ∀ j, x j ^ (p^(r+e)) ∈ S) (i : ι) : x i ^ (p^r) ∈ S := by
    have hmapped := congrArg (iterateFrobenius L p r) (eqn i)
    simp only [map_sum, map_mul, map_pow, iterateFrobenius_def] at hmapped
    rw [hmapped]
    apply S.sum_mem
    intro j hj
    apply S.mul_mem
    · exact S.toSubalgebra.pow_mem (S.algebraMap_mem (M i j)) (p^r)
    · rw [← pow_mul, ← pow_add]
      exact h j
  have iterateDown (m : ℕ) :
      (∀ i, (x i)^(p^(e*m)) ∈ S) → ∀ i, x i ∈ S := by
    induction m with
    | zero => simp
    | succ n ih =>
      intro hs
      apply ih
      exact down (e*n) (by simpa only [Nat.mul_succ] using hs)
  have enough : T ≤ e*T := by
    calc T = 1 * T := (one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right T he
  exact fun i => mem_separableClosure_iff.mp (iterateDown T (large _ enough) i)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial
open scoped BigOperators

variable {L : Type*} [Field L] [IsAlgClosed L]

theorem langScalar {s : ℕ} (hs : 1 < s) (c r : L) :
    ∃ w : L, w ^ s = c * w + r := by
  let p : L[X] := X ^ s - (C c * X + C r)
  have hl : (C c * X + C r).degree < (X ^ s : L[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_linear_le (WithBot.coe_lt_coe.mpr hs)
  have hd : p.degree ≠ 0 := by
    dsimp [p]
    rw [degree_sub_eq_left_of_degree_lt hl, degree_X_pow]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hs))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p hd
  refine ⟨w, sub_eq_zero.mp ?_⟩
  simpa only [p, IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C] using hw

theorem langPrefix {s : ℕ} (hs : 1 < s) (b : ℕ → L)
    (w₀ : L) (hw₀ : w₀ ^ s = w₀ * b 0) (N : ℕ) :
    ∃ u : ℕ → L, u 0 = w₀ ∧ ∀ i ≤ N,
      u i ^ s = ∑ j ∈ Finset.range (i + 1), u j * b (i - j) := by
  classical
  induction N with
  | zero =>
    refine ⟨fun _ => w₀, rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa using hw₀
  | succ n ih =>
    obtain ⟨u, hu0, hu⟩ := ih
    let R := ∑ j ∈ Finset.range (n + 1), u j * b (n + 1 - j)
    obtain ⟨w, hw⟩ := langScalar hs (b 0) R
    let v : ℕ → L := fun i => if i = n + 1 then w else u i
    have hold (i : ℕ) (hi : i ≤ n) : v i = u i := by
      exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
    have hnew : v (n + 1) = w := ite_eq_left rfl
    refine ⟨v, (hold 0 (Nat.zero_le _)).trans hu0, ?_⟩
    intro i hi
    by_cases hi' : i ≤ n
    · rw [hold i hi', hu i hi']
      apply Finset.sum_congr rfl
      intro j hj
      rw [hold j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi')]
    · have he : i = n + 1 := by omega
      subst i
      rw [hnew, Finset.sum_range_succ, hnew, Nat.sub_self]
      have hsum : (∑ j ∈ Finset.range (n + 1), v j * b (n + 1 - j)) = R := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hold j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
      rw [hsum, hw]
      ac_rfl

theorem langJetsWithConstant {p e : ℕ} [ExpChar L p] (hs : 1 < p ^ e)
    (b : PowerSeries L) (w₀ : L) (hw₀ : w₀ ^ (p ^ e) = w₀ * PowerSeries.coeff 0 b) (l : ℕ) :
    ∃ u : PowerSeries L, PowerSeries.coeff 0 u = w₀ ∧
      PowerSeries.trunc (l + 1) (PowerSeries.map (iterateFrobenius L p e) u) =
        PowerSeries.trunc (l + 1) (u * b) := by
  classical
  obtain ⟨z, hz0, hz⟩ := langPrefix hs (fun j => PowerSeries.coeff j b) w₀ hw₀ l
  refine ⟨PowerSeries.mk z, (PowerSeries.coeff_mk 0 z).trans hz0, ?_⟩
  ext i
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  by_cases hi : i < l + 1
  · simp only [ite_eq_left hi, PowerSeries.coeff_map, iterateFrobenius_def, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => z j * PowerSeries.coeff k b) i]
    simpa only [PowerSeries.coeff_mk] using hz i (Nat.le_of_lt_succ hi)
  · simp only [ite_eq_right hi]

theorem langPrincipalJets {p e : ℕ} [ExpChar L p] (hs : 1 < p ^ e)
    (b : PowerSeries L) (hb : PowerSeries.coeff 0 b = 1) (l : ℕ) :
    ∃ u : PowerSeries L, PowerSeries.coeff 0 u = 1 ∧
      PowerSeries.trunc (l + 1) (PowerSeries.map (iterateFrobenius L p e) u) =
        PowerSeries.trunc (l + 1) (u * b) :=
  langJetsWithConstant hs b 1 (by simp [hb]) l

theorem langUnitJets {p e : ℕ} [ExpChar L p] (hs : 1 < p ^ e)
    (b : PowerSeries L) (hb : PowerSeries.coeff 0 b ≠ 0) (l : ℕ) :
    ∃ u : PowerSeries L, PowerSeries.coeff 0 u ≠ 0 ∧
      PowerSeries.trunc (l + 1) (PowerSeries.map (iterateFrobenius L p e) u) =
        PowerSeries.trunc (l + 1) (u * b) := by
  have hexp : 0 < p ^ e - 1 := by omega
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff 0 b) hexp
  have hnon : w ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt hexp)] at hw
    exact hb hw.symm
  have hp : w ^ (p ^ e) = w * PowerSeries.coeff 0 b := by
    calc
      w ^ (p ^ e) = w ^ ((p ^ e - 1) + 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hs)]
      _ = w * PowerSeries.coeff 0 b := by rw [pow_succ, hw, mul_comm]
  obtain ⟨u, hu, heq⟩ := langJetsWithConstant hs b w hp l
  exact ⟨u, hu.trans_ne hnon, heq⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter Polynomial
variable {α K E Ω : Type*} [Field K] [Field E] [Algebra K E] [Field Ω]

noncomputable def germValue (f : Filter α) (v : Germ f Ω) : α → Ω :=
  (germRepresent f v).choose

omit [Field Ω] in
theorem germValueSpec (f : Filter α) (v : Germ f Ω) :
    (Germ.ofFun (germValue f v) : Germ f Ω) = v := (germRepresent f v).choose_spec

def germNarrow (f F : Filter α) (h : F ≤ f) : Germ f Ω →+* Germ F Ω where
  toFun := Germ.map' (fun v => v) (fun _ _ H => H.filter_mono h)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
  map_mul' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)

theorem powerBasisRingHomExt {S : Type*} [CommRing S] (pb : PowerBasis K E) (U V : E →+* S)
    (h : U.comp (algebraMap K E) = V.comp (algebraMap K E)) (he : U pb.gen = V pb.gen) : U = V := by
  ext x
  obtain ⟨P,hP⟩ := pb.exists_eq_aeval' x
  rw [hP, aeval_def, hom_eval₂, hom_eval₂, h,he]

theorem germGeneratorControls (f : Filter α) (pb : PowerBasis K E) (J K' : E →+* Germ f Ω)
    (h : J.comp (algebraMap K E) = K'.comp (algebraMap K E)) (z : E) :
    ∀ᶠ x in f, germValue f (J pb.gen) x = germValue f (K' pb.gen) x →
      germValue f (J z) x = germValue f (K' z) x := by
  let T : Set α := {x | germValue f (J pb.gen) x = germValue f (K' pb.gen) x}
  let F := f ⊓ Filter.principal T
  let r := germNarrow (Ω := Ω) f F inf_le_left
  have rv (v : Germ f Ω) : (Germ.ofFun (germValue f v) : Germ F Ω) = r v := by
    change r (Germ.ofFun (germValue f v)) = r v
    rw [germValueSpec]
  have he : r (J pb.gen) = r (K' pb.gen) := by
    rw [← rv, ← rv]
    apply Germ.coe_eq.mpr
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall (fun _ hx => hx)
  have hb : (r.comp J).comp (algebraMap K E) = (r.comp K').comp (algebraMap K E) := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, h]
  have hall := powerBasisRingHomExt pb (r.comp J) (r.comp K') hb he
  have hz : r (J z) = r (K' z) := DFunLike.congr_fun hall z
  rw [← rv, ← rv] at hz
  exact eventually_inf_principal.mp (Germ.coe_eq.mp hz)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter Polynomial
variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

theorem germPolynomialRoot {α : Type*} (f : Filter α) (P : (Germ f Ω)[X])
    {n : ℕ} (hn : 0 < n) (hc : P.coeff n = 1) : ∃ v : Germ f Ω, P.eval v = 0 := by
  classical
  let j := Germ.coeRingHom (R := Ω) f
  obtain ⟨H,hH⟩ := Polynomial.map_surjective j (fun y => germRepresent f y) P
  let E : α → (α → Ω) →+* Ω := fun x => Pi.evalRingHom _ x
  have hh : ∀ᶠ x in f, H.coeff n x = 1 := by
    apply Germ.coe_eq.mp
    change j (H.coeff n) = (1 : Germ f Ω)
    rw [← coeff_map, hH,hc]
  have hroot : ∀ᶠ x in f, ∃ b : Ω, (H.map (E x)).eval b = 0 := by
    filter_upwards [hh] with x hx
    apply IsAlgClosed.exists_root
    intro hd
    have hzero := coeff_eq_zero_of_degree_lt (p := H.map (E x)) (n := n)
      (by rw [hd]; exact_mod_cast hn)
    have he : (H.map (E x)).coeff n = 1 := by rw [coeff_map]; exact hx
    exact zero_ne_one (hzero.symm.trans he)
  let y : α → Ω := fun x =>
    if h : ∃ b : Ω, (H.map (E x)).eval b = 0 then h.choose else 0
  have hy : ∀ᶠ x in f, (H.eval y) x = 0 := by
    filter_upwards [hroot] with x hx
    change (E x) (H.eval y) = 0
    rw [← eval_map_apply]
    change (H.map (E x)).eval (y x) = 0
    rw [show y x = hx.choose from dite_eq_left hx]; exact hx.choose_spec
  refine ⟨j y, ?_⟩
  rw [← hH, eval_map_apply]
  exact Germ.coe_eq.mpr hy

theorem finiteCurveSpecialization (E : Type*) [Field E] [Algebra (RatFunc Ω) E]
    [FiniteDimensional (RatFunc Ω) E] [Algebra.IsSeparable (RatFunc Ω) E] :
    ∃ J : E →+* curveGerm Ω, ∀ r : RatFunc Ω, J (algebraMap (RatFunc Ω) E r) = ratCurveGerm Ω r := by
  let K := RatFunc Ω
  let j := ratCurveGerm Ω
  let : Algebra K (curveGerm Ω) := j.toAlgebra
  let basis := Field.powerBasisOfFiniteOfSeparable K E
  let P := minpoly K basis.gen
  have hm : P.Monic := minpoly.monic basis.isIntegral_gen
  have hd : 0 < P.natDegree := minpoly.natDegree_pos basis.isIntegral_gen
  have hco : (P.map j).coeff P.natDegree = 1 := by
    rw [coeff_map, coeff_natDegree, hm.leadingCoeff, map_one]
  obtain ⟨v,hv⟩ := germPolynomialRoot cofinite (P.map j) hd hco
  have hr : aeval v P = 0 := by
    change P.eval₂ j v = 0
    rw [eval₂_eq_eval_map]; exact hv
  let h := basis.lift v hr
  exact ⟨h.toRingHom, h.commutes⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem separableModReduction {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (p e : ℕ) [ExpChar K p] [ExpChar L p] (he : 0 < e)
    (g V : K[X]) (hg : g.Monic) (U : L[X])
    (hU : U = (U.map (iterateFrobenius L p e) * V.map (algebraMap K L)) %ₘ
        (g.map (algebraMap K L))) :
    ∀ i, IsSeparable K (U.coeff i) := by
  classical
  let n := U.natDegree+1
  let A := algebraMap K L
  let fr := iterateFrobenius L p e
  let x (i : Fin n) := U.coeff i
  let col (j : Fin n) : K[X] := ((X^(j : ℕ) : K[X]) * V) %ₘ g
  let M (i j : Fin n) := (col j).coeff i
  have expU : U = ∑ j : Fin n, C (x j) * X^(j : ℕ) := by
    change U = ∑ j : Fin n, (fun a : ℕ => C (U.coeff a) * X^a) j
    exact U.as_sum_range_C_mul_X_pow.trans (Fin.sum_univ_eq_sum_range (fun a => C (U.coeff a) * X^a) n).symm
  have heq : U.map fr * V.map A = ∑ j : Fin n, (fr (x j)) •
      ((X^(j : ℕ) : L[X]) * V.map A) := by
    conv_lhs => rw [expU, Polynomial.map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      smul_eq_C_mul, mul_assoc]
  have hcol (j : Fin n) :
      ((X^(j : ℕ) : L[X]) * V.map A) %ₘ (g.map A) = (col j).map A := by
    simp only [col, Polynomial.map_modByMonic A hg, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X]
  have hfull : U = ∑ j : Fin n, (fr (x j)) • (col j).map A := by
    calc
      U = Polynomial.modByMonicHom (g.map A) (U.map fr * V.map A) := hU
      _ = _ := by
        rw [heq, map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul]
        exact congrArg (fun w : L[X] => fr (x j) • w) (hcol j)
  have heqn (i : Fin n) : x i = ∑ j, A (M i j) * (x j)^(p^e) := by
    have h := congrArg (Polynomial.lcoeff L (i : ℕ)) hfull
    simpa only [x, map_sum, map_smul, lcoeff_apply, smul_eq_mul, coeff_map, iterateFrobenius_def, fr,
      M, mul_comm] using h
  have hsep := separableFrobeniusCoordinates p e he x M heqn
  intro i
  by_cases hi : i < n
  · exact hsep ⟨i, hi⟩
  · have hz : U.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [n] at hi; omega)
    rw [hz]
    exact mem_separableClosure_iff.mp (separableClosure K L).zero_mem

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open scoped BigOperators

variable {L : Type*} [Field L] [IsAlgClosed L]

noncomputable def seriesChoice {s : ℕ} (hs : 1 < s) (b : ℕ → L) (w₀ : L) (m : ℕ) : L :=
  Nat.strongRecOn m (fun n prev => match n with
    | 0 => w₀
    | n + 1 => Classical.choose (langScalar hs (b 0)
        (∑ i : Fin (n + 1), prev i i.isLt * b (n + 1 - i))))

theorem seriesChoiceZero {s : ℕ} (hs : 1 < s) (b : ℕ → L) (w₀ : L) :
    seriesChoice hs b w₀ 0 = w₀ := by
  rw [seriesChoice, Nat.strongRecOn_eq]

theorem seriesChoiceSucc {s : ℕ} (hs : 1 < s) (b : ℕ → L) (w₀ : L) (n : ℕ) :
    seriesChoice hs b w₀ (n+1) ^ s =
      b 0 * seriesChoice hs b w₀ (n+1) +
      ∑ i : Fin (n+1), seriesChoice hs b w₀ i * b (n+1-i) := by
  let R := ∑ i : Fin (n+1), seriesChoice hs b w₀ i * b (n+1-i)
  have hdef : seriesChoice hs b w₀ (n+1) = Classical.choose (langScalar hs (b 0) R) := by
    rw [seriesChoice, Nat.strongRecOn_eq]
    rfl
  rw [hdef]
  exact Classical.choose_spec (langScalar hs (b 0) R)

noncomputable def coefficientFrobUnit (p e : ℕ) [ExpChar L p] :
    (PowerSeries L)ˣ →* (PowerSeries L)ˣ :=
  Units.map (PowerSeries.map (iterateFrobenius L p e)).toMonoidHom

theorem langAllSeries {p e : ℕ} [ExpChar L p] (hs : 1 < p^e) (b : (PowerSeries L)ˣ) :
    ∃ u : (PowerSeries L)ˣ, coefficientFrobUnit p e u = u*b := by
  classical
  let c : ℕ → L := fun i => PowerSeries.coeff i (b : PowerSeries L)
  have hc : c 0 ≠ 0 := by
    simpa only [c, PowerSeries.coeff_zero_eq_constantCoeff_apply] using (b.isUnit.map PowerSeries.constantCoeff).ne_zero
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c 0) (show 0 < p^e-1 by omega)
  have hn : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : p^e-1 ≠ 0)] at hw
    exact hc hw.symm
  have hw' : w ^ (p ^ e) = w * c 0 := by
    calc
      _ = w ^ ((p ^ e - 1) + 1) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hs)]
      _ = _ := by rw [pow_succ, hw, mul_comm]
  let z := PowerSeries.mk (seriesChoice hs c w)
  have hz0 : PowerSeries.coeff 0 z = w := (PowerSeries.coeff_mk 0 _).trans (seriesChoiceZero hs c w)
  have hz : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using (hz0.trans_ne hn).isUnit)
  refine ⟨hz.unit, Units.ext ?_⟩
  change PowerSeries.map (iterateFrobenius L p e) (hz.unit : PowerSeries L) =
    (hz.unit : PowerSeries L) * (b : PowerSeries L)
  rw [IsUnit.unit_spec]
  ext i
  rw [PowerSeries.coeff_map, iterateFrobenius_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => PowerSeries.coeff j z * PowerSeries.coeff k (b : PowerSeries L)) i]
  simp only [z, PowerSeries.coeff_mk]
  change seriesChoice hs c w i ^ (p^e) =
    ∑ j ∈ Finset.range (i+1), seriesChoice hs c w j * c (i-j)
  cases i with
  | zero => simpa [seriesChoiceZero] using hw'
  | succ n =>
    rw [Finset.sum_range_succ, Nat.sub_self, seriesChoiceSucc]
    rw [← Fin.sum_univ_eq_sum_range]
    ac_rfl

omit [IsAlgClosed L] in
theorem coefficientFrobIterate (p e k : ℕ) [ExpChar L p] (u : (PowerSeries L)ˣ) :
    (coefficientFrobUnit p e)^[k] u = coefficientFrobUnit p (e*k) u := by
  induction k with
  | zero =>
    apply Units.ext
    ext i
    simp [coefficientFrobUnit]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Units.ext
    ext i
    simp [coefficientFrobUnit, iterateFrobenius_def, Nat.mul_succ, pow_add, pow_mul]

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter Polynomial
variable {α K E Ω : Type*} [Field K] [Field E] [Algebra K E] [Field Ω]

theorem eventualGermOrbit [Normal K E] (f : Filter α) (J W : E →+* Germ f Ω)
    (hb : J.comp (algebraMap K E) = W.comp (algebraMap K E)) (y : E) :
    ∀ᶠ x in f, ∃ s : E ≃ₐ[K] E, germValue f (W y) x = germValue f (J (s y)) x := by
  classical
  let B := algebraMap K E
  let P := minpoly K y
  let Q := P.map B
  let t := Q.roots
  have hint := (inferInstance : Normal K E).isIntegral y
  have hm : Q.Monic := (minpoly.monic hint).map B
  have split : Q.Splits := (inferInstance : Normal K E).splits y
  have ev : Q.eval₂ J (W y) = 0 := by
    change (P.map B).eval₂ J (W y) = 0
    have hh := congrArg W (minpoly.aeval K y)
    change W (P.eval₂ B y) = W 0 at hh
    rw [hom_eval₂, map_zero] at hh
    rw [eval₂_map, show J.comp B = W.comp B from hb]
    exact hh
  have prod : (t.map (fun z => W y-J z)).prod = 0 := by
    rw [split.eq_prod_roots_of_monic hm] at ev
    simpa only [eval₂_multiset_prod, Multiset.map_map, Function.comp_def, eval₂_sub,
      eval₂_X, eval₂_C, t] using ev
  let r : E → (α → Ω) := fun z => germValue f (W y) - germValue f (J z)
  let q := Germ.coeRingHom (R := Ω) f
  have heq : (fun w => q (r w)) = fun w => W y - J w := by
    funext w
    change q (germValue f (W y) - germValue f (J w)) = _
    rw [map_sub]; exact congrArg₂ (fun a b : Germ f Ω => a-b) (germValueSpec f _) (germValueSpec f _)
  have he : q ((t.map r).prod) = 0 := by
    rw [map_multiset_prod, Multiset.map_map, Function.comp_def, heq,prod]
  have hall : ∀ᶠ x in f, (t.map r).prod x = 0 := Germ.coe_eq.mp he
  filter_upwards [hall] with x hx
  rw [Pi.multiset_prod_apply, Multiset.map_map, Multiset.prod_eq_zero_iff] at hx
  obtain ⟨z,hz,hh⟩ := Multiset.mem_map.mp hx
  have hroot : aeval z P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact (mem_roots hm.ne_zero).mp hz
  obtain ⟨s,hs⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic hroot
  refine ⟨s,?_⟩
  rw [hs]; exact sub_eq_zero.mp hh

theorem eventualSimultaneousConjugacy [FiniteDimensional K E] [IsGalois K E]
    (f : Filter α) (J W : E →+* Germ f Ω)
    (hb : J.comp (algebraMap K E) = W.comp (algebraMap K E)) (S : Finset E) :
    ∀ᶠ x in f, ∃ s : E ≃ₐ[K] E, ∀ z ∈ S, germValue f (W z) x = germValue f (J (s z)) x := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable K E
  have good (s : E ≃ₐ[K] E) (z : E) : ∀ᶠ x in f,
      germValue f (W pb.gen) x = germValue f (J (s pb.gen)) x →
      germValue f (W z) x = germValue f (J (s z)) x := by
    apply germGeneratorControls f pb W (J.comp s.toRingHom)
    ext c
    change W (algebraMap K E c) = J (s (algebraMap K E c))
    rw [s.commutes]; exact (DFunLike.congr_fun hb c).symm
  have allgood : ∀ᶠ x in f, ∀ s : E ≃ₐ[K] E, ∀ z ∈ S,
      germValue f (W pb.gen) x = germValue f (J (s pb.gen)) x →
      germValue f (W z) x = germValue f (J (s z)) x :=
    eventually_all.mpr (fun s => (eventually_all_finset S).mpr (fun z _ => good s z))
  filter_upwards [eventualGermOrbit f J W hb pb.gen, allgood] with x hx hall
  obtain ⟨s,hs⟩ := hx
  exact ⟨s, fun z hz => hall s z hz hs⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter MvPolynomial
variable {k Ω B α : Type*} [Field k] [Field Ω] [CommRing B] [Algebra k B]

theorem finiteAlgebraGermSpreads [Algebra.FiniteType k B] (f : Filter α) (A : k →+* Ω)
    (J : B →+* Germ f Ω) (hc : ∀ a, J (algebraMap k B a) = Germ.ofFun (fun _ : α => A a))
    (S : Finset B) : ∀ᶠ x in f, ∃ v : B →+* Ω, (∀ a, v (algebraMap k B a) = A a) ∧
      ∀ z ∈ S, v z = germValue f (J z) x := by
  classical
  let : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n,π,onto,R,hR⟩ := Algebra.FinitePresentation.out (R := k) (A := B)
  let V := MvPolynomial (Fin n) k
  let base := (Pi.constRingHom α Ω).comp A
  let e : V →+* (α → Ω) := eval₂Hom base (fun i => germValue f (J (π (X i))))
  let q := Germ.coeRingHom (R := Ω) f
  have same : q.comp e = J.comp π.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (eval₂Hom base _ (C a)) = J (π (C a))
      rw [eval₂Hom_C, show π (C a) = algebraMap k B a from π.commutes a, hc]
      rfl
    · intro i
      change q (eval₂Hom base _ (X i)) = _
      rw [eval₂Hom_X']; exact germValueSpec f _
  have H (t : V) : q (e t) = J (π t) := DFunLike.congr_fun same t
  have rel : ∀ᶠ x in f, ∀ t ∈ R, e t x = 0 := by
    apply (eventually_all_finset R).mpr
    intro t ht
    have hm : t ∈ RingHom.ker π.toRingHom := hR ▸ Ideal.subset_span ht
    have hz : π t = 0 := hm
    apply Germ.coe_eq.mp
    change q (e t) = 0
    rw [H, hz, map_zero]
  have hs := onto
  choose pre hpre using hs
  have vals : ∀ᶠ x in f, ∀ z ∈ S, e (pre z) x = germValue f (J z) x := by
    apply (eventually_all_finset S).mpr
    intro z _
    apply Germ.coe_eq.mp
    change q (e (pre z)) = Germ.ofFun (germValue f (J z))
    rw [H,hpre,germValueSpec]
  filter_upwards [rel, vals] with x hx hval
  let w := (Pi.evalRingHom (fun _ : α => Ω) x).comp e
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker w := by
    rw [← hR]
    exact Ideal.span_le.mpr (fun t ht => hx t ht)
  let v := π.toRingHom.liftOfSurjective onto ⟨w,hker⟩
  have hv (t : V) : v (π t) = e t x := π.toRingHom.liftOfSurjective_comp_apply onto ⟨w,hker⟩ t
  refine ⟨v,fun a => ?_,fun z hz => ?_⟩
  · rw [← show π (C a) = algebraMap k B a from π.commutes a, hv]
    exact congrFun (eval₂Hom_C base _ a) x
  · exact (congrArg v (hpre z)).symm.trans ((hv (pre z)).trans (hval z hz))

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter Polynomial
universe u
variable {k Ω : Type u} [Field k] [Field Ω]

theorem ratOrdinaryDenom (A : k →+* Ω) (r : RatFunc k) :
    ∀ᶠ x in (cofinite : Filter Ω), r.denom.eval₂ A x ≠ 0 := by
  simp_rw [eval₂_eq_eval_map]
  exact eventually_eval_ne_zero_cofinite (Polynomial.map_ne_zero (RatFunc.denom_ne_zero r))

noncomputable def ratBaseGerm (A : k →+* Ω) : RatFunc k →+* curveGerm Ω where
  toFun r := Germ.ofFun (fun x => RatFunc.eval A x r)
  map_one' := by
    apply congrArg (Germ.ofFun (l := (cofinite : Filter Ω)))
    funext x
    exact RatFunc.eval_one A x
  map_zero' := by
    apply congrArg (Germ.ofFun (l := (cofinite : Filter Ω)))
    funext x
    exact RatFunc.eval_zero A x
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [ratOrdinaryDenom A r, ratOrdinaryDenom A s] with x hr hs
    exact RatFunc.eval_mul A x hr hs
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [ratOrdinaryDenom A r, ratOrdinaryDenom A s] with x hr hs
    exact RatFunc.eval_add A x hr hs

noncomputable def germConjugation (s : Ω ≃+* Ω) : curveGerm Ω →+* curveGerm Ω where
  toFun := Germ.map' (fun f x => s (f (s.symm x))) (fun _ _ h =>
    (s.symm.injective.tendsto_cofinite.eventually h).mono fun _ hx => congrArg s hx)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => s.map_one))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall (fun _ => s.map_zero))
  map_mul' v w := Germ.inductionOn₂ v w (fun h b => Germ.coe_eq.mpr
    (Eventually.of_forall (fun x => s.map_mul (h (s.symm x)) (b (s.symm x)) )))
  map_add' v w := Germ.inductionOn₂ v w (fun h b => Germ.coe_eq.mpr
    (Eventually.of_forall (fun x => s.map_add (h (s.symm x)) (b (s.symm x)) )))

theorem germConjugationRat (A : k →+* Ω) (s : Ω ≃+* Ω) (h : s.toRingHom.comp A = A)
    (r : RatFunc k) : germConjugation s (ratBaseGerm A r) = ratBaseGerm A r := by
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro x
  change s.toRingHom (RatFunc.eval A (s.symm x) r) = RatFunc.eval A x r
  rw [RatFunc.eval, RatFunc.eval, map_div₀, hom_eval₂, hom_eval₂, h]
  rw [show s.toRingHom (s.symm x) = x from s.apply_symm_apply x]

theorem constantFrobeniusFix [Fintype k] (A : k →+* Ω) (p e : ℕ) [ExpChar Ω p] [PerfectRing Ω p]
    (hc : Fintype.card k = p^e) : (iterateFrobeniusEquiv Ω p e).toRingHom.comp A = A := by
  apply RingHom.ext
  intro x
  change (A x)^(p^e) = A x
  rw [← hc, ← map_pow, FiniteField.pow_card]

theorem separableExtensionGerm {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed Ω]
    (j : K →+* curveGerm Ω) : ∃ J : E →+* curveGerm Ω, J.comp (algebraMap K E) = j := by
  let : Algebra K (curveGerm Ω) := j.toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable K E
  let P := minpoly K pb.gen
  have hm : P.Monic := minpoly.monic pb.isIntegral_gen
  have hd : 0 < P.natDegree := minpoly.natDegree_pos pb.isIntegral_gen
  have hco : (P.map j).coeff P.natDegree = 1 := by
    rw [coeff_map, coeff_natDegree, hm.leadingCoeff, map_one]
  obtain ⟨v,hv⟩ := germPolynomialRoot cofinite (P.map j) hd hco
  have hr : aeval v P = 0 := by
    change P.eval₂ j v = 0
    rw [eval₂_eq_eval_map]; exact hv
  let f := pb.lift v hr
  exact ⟨f.toRingHom, RingHom.ext f.commutes⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial

variable {L ι : Type*} [Field L] [IsAlgClosed L]

theorem langPrescribeJets [Fintype ι] (p e k : ℕ) [ExpChar L p]
    (hs : 1 < p^e) (hk : 0 < k) (E : Equiv.Perm ι) (x : ι → L)
    (hx : Function.Injective x) (hE : ∀ i, x (E i) = iterateFrobenius L p e (x i))
    (B : L[X]) (hB : ∀ i, B.eval (x i) ≠ 0) :
    ∃ P : L[X], ∀ i, P.eval (x i) ≠ 0 ∧
      (X - C (x i))^k ∣ P.map (iterateFrobenius L p e) - P*B := by
  classical
  let fr := iterateFrobenius L p e
  have hunit (i : ι) : IsUnit (localTaylor (x i) B) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, localTaylorCoeff, taylor_coeff_zero]
    exact (hB i).isUnit
  let b (i : ι) := (hunit i).unit
  have surj (h : ℕ) (hh : 0 < h) (V : (PowerSeries L)ˣ) :
      ∃ w : (PowerSeries L)ˣ, (coefficientFrobUnit p e)^[h] w = w*V := by
    have hh' : 1 < p ^ (e*h) := by
      rw [pow_mul]
      exact one_lt_pow₀ hs hh.ne'
    obtain ⟨w, hw⟩ := langAllSeries hh' V
    exact ⟨w, (coefficientFrobIterate p e h w).trans hw⟩
  obtain ⟨z, hz⟩ := langOnPermutation E (coefficientFrobUnit p e) surj (fun i => b (E i))
  obtain ⟨P, hP⟩ := interpolateLocalTaylor x hx (fun i => (z i : PowerSeries L)) k
  refine ⟨P, fun i => ⟨?_, ?_⟩⟩
  · have ha := congrArg (fun t : L[X] => t.coeff 0) (hP i)
    simp only [PowerSeries.coeff_trunc, ite_eq_left hk, localTaylorCoeff, taylor_coeff_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at ha
    exact ha.trans_ne (((z i).isUnit.map PowerSeries.constantCoeff).ne_zero)
  · obtain ⟨j, rfl⟩ := E.surjective i
    apply (localTaylorCongruence _ _ _ _).mpr
    have hze : PowerSeries.map fr (z j : PowerSeries L) =
        (z (E j) : PowerSeries L) * localTaylor (x (E j)) B := by
      exact (congrArg (fun v : (PowerSeries L)ˣ => (v : PowerSeries L)) (hz j)).trans
        (congrArg (fun v => (z (E j) : PowerSeries L) * v) (IsUnit.unit_spec _))
    calc
      _ = ((localTaylor (x j) P).map fr).trunc k := by rw [localTaylorMap, hE]
      _ = ((z j : PowerSeries L).map fr).trunc k := by
        rw [PowerSeries.trunc_map, PowerSeries.trunc_map, hP]
      _ = ((z (E j) : PowerSeries L) * localTaylor (x (E j)) B).trunc k := by rw [hze]
      _ = _ := by rw [(localTaylor (x (E j))).map_mul]; exact (productJetCongruence (hP _) ).symm

theorem langPolynomialMod {p e : ℕ} [ExpChar L p] (hs : 1 < p^e)
    (g B : L[X]) (hg : g.Monic) (hf : g.map (iterateFrobenius L p e) = g)
    (hb : IsCoprime g B) :
    ∃ P : L[X], IsCoprime g P ∧ g ∣ P.map (iterateFrobenius L p e) - P*B := by
  classical
  let fr := iterateFrobenius L p e
  let S := g.roots.toFinset
  have hS (a : L) : a ∈ S ↔ g.IsRoot a := Multiset.mem_toFinset.trans (mem_roots hg.ne_zero)
  let step (a : S) : S := ⟨fr a, (hS _).mpr (by
    have h := ((hS _).mp a.property).map fr
    rwa [hf] at h)⟩
  have hinj : Function.Injective step := fun a b h =>
    Subtype.ext <| fr.injective (congrArg Subtype.val h)
  let E : Equiv.Perm S := Equiv.ofBijective step hinj.bijective_of_finite
  have hgood (a : S) : B.eval (a : L) ≠ 0 := by
    have h := ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L g B).mp hb a)
    simp only [coe_aeval_eq_eval] at h
    exact h.resolve_left (not_not.mpr ((hS _).mp a.property))
  obtain ⟨P, hP⟩ := langPrescribeJets p e (g.natDegree+1) hs (Nat.zero_lt_succ _) E
    (fun a => (a : L)) Subtype.val_injective (fun _ => rfl) B hgood
  refine ⟨P, ?_, ?_⟩
  · apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L g P).mpr
    intro a
    simp only [coe_aeval_eq_eval]
    by_cases ha : g.IsRoot a
    · exact Or.inr (hP ⟨a, (hS _).mpr ha⟩).1
    · exact Or.inl ha
  · let t := P.map fr - P*B
    change g ∣ t
    by_cases ht : t = 0
    · rw [ht]; exact dvd_zero _
    apply (IsAlgClosed.splits g).dvd_of_roots_le_roots hg.ne_zero
    apply Multiset.le_iff_count.mpr
    intro a
    by_cases ha : a ∈ S
    · have hd : (X-C a)^(g.natDegree+1) ∣ t := (hP ⟨a, ha⟩).2
      rw [count_roots t]
      exact ((g.roots.count_le_card a).trans g.card_roots').trans
        ((Nat.le_succ _).trans ((le_rootMultiplicity_iff ht).mpr hd))
    · have hna : a ∉ g.roots := fun h => ha (Multiset.mem_toFinset.mpr h)
      rw [Multiset.count_eq_zero.mpr hna]
      exact Nat.zero_le _

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter
variable {k K E : Type*} [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra K E] [Algebra k E] [IsScalarTower k K E]

theorem existsStableFiniteModel [FiniteDimensional K E] (S : Finset E) :
    ∃ B : Subalgebra k E, Algebra.FiniteType k B ∧ (∀ x ∈ S, x ∈ B) ∧
      ∀ (s : E ≃ₐ[K] E) (x : E), x ∈ B → s x ∈ B := by
  classical
  let U : Finset E := Finset.univ.biUnion (fun s : E ≃ₐ[K] E => S.image s)
  let B := Algebra.adjoin k (U : Set E)
  have base (s : E ≃ₐ[K] E) {x : E} (hx : x ∈ S) : s x ∈ U :=
    Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  refine ⟨B,Algebra.FiniteType.adjoin_of_finite U.finite_toSet, ?_,?_⟩
  · exact fun x hx => Algebra.subset_adjoin (base 1 hx)
  · intro s x hx
    apply Algebra.adjoin_induction (p := fun y _ => s y ∈ B) _ _ _ _ hx
    · intro y hy
      obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp (show y ∈ U from hy)
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
      exact Algebra.subset_adjoin (base (s*t) hz)
    · intro r
      rw [IsScalarTower.algebraMap_apply k K E, s.commutes, ← IsScalarTower.algebraMap_apply k K E]
      exact B.algebraMap_mem r
    · intro a b _ _ ha hb; rw [map_add]; exact B.add_mem ha hb
    · intro a b _ _ ha hb; rw [map_mul]; exact B.mul_mem ha hb

theorem spreadChosenModel {Ω α B : Type*} [Field Ω] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] {f : Filter α} [NeBot f] (A : k →+* Ω)
    (J : B →+* Germ f Ω) (hc : ∀ a, J (algebraMap k B a) = Germ.ofFun (fun _ : α => A a))
    (T : Finset B) :
    ∃ v : α → B →+* Ω, (∀ x a, v x (algebraMap k B a) = A a) ∧
      ∀ᶠ x in f, ∀ z ∈ T, v x z = germValue f (J z) x := by
  classical
  have h := finiteAlgebraGermSpreads f A J hc T
  let P := fun (x : α) (v : B →+* Ω) => (∀ a, v (algebraMap k B a) = A a) ∧
    ∀ z ∈ T, v z = germValue f (J z) x
  have hv (x : α) : ∃ v : B →+* Ω, (∀ a, v (algebraMap k B a) = A a) ∧
      ((∃ w, P x w) → P x v) := by
    by_cases ex : ∃ w, P x w
    · exact ⟨ex.choose,ex.choose_spec.1,fun _ => ex.choose_spec⟩
    · obtain ⟨_,u,hu,_⟩ := h.exists
      exact ⟨u,hu,fun h' => (ex h').elim⟩
  choose v hf he using hv
  exact ⟨v,hf, h.mono (fun x hx => (he x hx).2)⟩

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter Polynomial
universe u
variable {k Ω : Type u} [Field k] [Field Ω]

theorem germConjugationValues (s : Ω ≃+* Ω) (v : curveGerm Ω) :
    ∀ᶠ x in (cofinite : Filter Ω),
      germValue cofinite (germConjugation s v) (s x) = s (germValue cofinite v x) := by
  let a := germValue cofinite v
  have h : (Germ.ofFun (fun t => s (a (s.symm t))) : curveGerm Ω) = germConjugation s v := by
    change germConjugation s (Germ.ofFun (germValue cofinite v)) = _
    rw [germValueSpec]
  have he : ∀ᶠ t in (cofinite : Filter Ω),
      germValue cofinite (germConjugation s v) t = s (a (s.symm t)) :=
    Germ.coe_eq.mp ((germValueSpec _ _).trans h.symm)
  exact (s.injective.tendsto_cofinite.eventually he).mono (fun x hx => by
    simpa only [RingEquiv.symm_apply_apply] using hx)

theorem specializeFieldFrobenius [Fintype k] [IsAlgClosed Ω]
    (A : k →+* Ω) (p e : ℕ) [ExpChar Ω p] [PerfectRing Ω p] (hc : Fintype.card k = p^e)
    (E : Type*) [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [IsGalois (RatFunc k) E] :
    ∃ J : E →+* curveGerm Ω, J.comp (algebraMap (RatFunc k) E) = ratBaseGerm A ∧
      ∀ S : Finset E, ∀ᶠ x in (cofinite : Filter Ω), ∃ σ : E ≃ₐ[RatFunc k] E,
        ∀ z ∈ S, (germValue cofinite (J z) x)^(Fintype.card k) =
          germValue cofinite (J (σ z)) (x^(Fintype.card k)) := by
  classical
  let K := RatFunc k
  let F := iterateFrobeniusEquiv Ω p e
  let t := germConjugation F
  obtain ⟨J,hJ⟩ := separableExtensionGerm (E := E) (ratBaseGerm A)
  refine ⟨J,hJ,fun S => ?_⟩
  have hfix (r : K) : t (ratBaseGerm A r) = ratBaseGerm A r :=
    germConjugationRat A F (constantFrobeniusFix A p e hc) r
  have hb : J.comp (algebraMap K E) = (t.comp J).comp (algebraMap K E) := by
    rw [RingHom.comp_assoc,hJ]
    exact RingHom.ext (fun r => (hfix r).symm)
  have horb := eventualSimultaneousConjugacy cofinite J (t.comp J) hb S
  have hcj : ∀ᶠ x in (cofinite : Filter Ω), ∀ z ∈ S,
      germValue cofinite (t (J z)) (F x) = F (germValue cofinite (J z) x) :=
    (eventually_all_finset S).mpr (fun z _ => germConjugationValues F (J z))
  filter_upwards [F.injective.tendsto_cofinite.eventually horb, hcj] with x hx hcx
  obtain ⟨s,hs⟩ := hx
  refine ⟨s,fun z hz => ?_⟩
  rw [hc]
  change F (germValue cofinite (J z) x) = germValue cofinite (J (s z)) (F x)
  exact (hcx z hz).symm.trans (hs z hz)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes

open Polynomial

variable {L : Type*} [Field L]

theorem coprimeIffResidueUnit (g B : L[X]) :
    IsCoprime g B ↔ IsUnit (AdjoinRoot.mk g B) := by
  constructor
  · rintro ⟨a, b, hab⟩
    have h := congrArg (AdjoinRoot.mk g) hab
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
    exact isUnit_iff_exists_inv'.mpr ⟨_, h⟩
  · intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨V, rfl⟩ := AdjoinRoot.mk_surjective v
    have hv' : AdjoinRoot.mk g (B*V) = AdjoinRoot.mk g 1 := by
      rw [map_mul, map_one, hv]
    obtain ⟨W, hW⟩ := AdjoinRoot.mk_eq_mk.mp hv'
    refine ⟨-W, V, ?_⟩
    linear_combination hW

theorem quotientCoeffMapMk (g : L[X]) (F : L →+* L) (hf : g ∣ g.map F) (P : L[X]) :
    AdjoinRoot.map F g g hf (AdjoinRoot.mk g P) = AdjoinRoot.mk g (P.map F) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | monomial n a ha => simp [pow_add, ← mul_assoc]

theorem langResidueUnits [IsAlgClosed L] {p e : ℕ} [ExpChar L p] (hs : 1 < p^e)
    (g : L[X]) (hg : g.Monic) (hf : g.map (iterateFrobenius L p e) = g)
    (b : (AdjoinRoot g)ˣ) :
    ∃ u : (AdjoinRoot g)ˣ,
      Units.map (AdjoinRoot.map (iterateFrobenius L p e) g g (dvd_of_eq hf.symm)).toMonoidHom u
        = u*b := by
  obtain ⟨B, hB⟩ := AdjoinRoot.mk_surjective (b : AdjoinRoot g)
  have hcop := (coprimeIffResidueUnit g B).mpr (by rw [hB]; exact b.isUnit)
  obtain ⟨P, hp, hcon⟩ := langPolynomialMod hs g B hg hf hcop
  let hU := (coprimeIffResidueUnit g P).mp hp
  refine ⟨hU.unit, Units.ext ?_⟩
  change AdjoinRoot.map _ _ _ _ (hU.unit : AdjoinRoot g) =
    (hU.unit : AdjoinRoot g) * (b : AdjoinRoot g)
  rw [IsUnit.unit_spec, quotientCoeffMapMk, ← hB, ← map_mul]
  exact AdjoinRoot.mk_eq_mk.mpr hcon

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter
universe u
variable {k Ω : Type u} [Field k] [Field Ω] [Fintype k] [IsAlgClosed Ω]
variable {E : Type*} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [IsGalois (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]

theorem stableModelFrobenius (A : k →+* Ω) (p e : ℕ) [ExpChar Ω p] [PerfectRing Ω p]
    (hc : Fintype.card k = p^e) (B : Subalgebra k E) [Algebra.FiniteType k B]
    (st : ∀ (s : E ≃ₐ[RatFunc k] E) (z : E), z ∈ B → s z ∈ B)
    (bX : B) (hX : bX.val = algebraMap (RatFunc k) E RatFunc.X) (T : Finset B) :
    ∃ v : Ω → B →+* Ω, (∀ x a, v x (algebraMap k B a) = A a) ∧
      ∀ᶠ x in (cofinite : Filter Ω), v x bX = x ∧ ∃ σ : E ≃ₐ[RatFunc k] E,
        ∀ z ∈ T, (v x z)^(Fintype.card k) =
          v (x^(Fintype.card k)) ⟨σ z.val, st σ _ z.property⟩ := by
  classical
  let F := iterateFrobeniusEquiv Ω p e
  let K := RatFunc k
  let Jinc := algebraMap K E
  obtain ⟨J,hJ,horb⟩ := specializeFieldFrobenius A p e hc E
  let j := J.comp B.val.toRingHom
  have const (a : k) : j (algebraMap k B a) = Germ.ofFun (fun _ : Ω => A a) := by
    change J (algebraMap k E a) = _
    rw [IsScalarTower.algebraMap_apply k K E]
    have h0 := DFunLike.congr_fun hJ (algebraMap k K a)
    change J (algebraMap K E (algebraMap k K a)) = ratBaseGerm A (algebraMap k K a) at h0
    rw [h0, RatFunc.algebraMap_eq_C]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => RatFunc.eval_C A x
  let t (s : E ≃ₐ[K] E) (z : B) : B := ⟨s z.val,st s _ z.property⟩
  let All : Finset B := insert bX (T ∪ Finset.univ.biUnion (fun s : E ≃ₐ[K] E => T.image (t s)))
  obtain ⟨v,hv,hgood⟩ := spreadChosenModel (f := (cofinite : Filter Ω)) A j const All
  have xgood : ∀ᶠ x in (cofinite : Filter Ω), germValue cofinite (j bX) x = x := by
    have hj : j bX = Germ.ofFun (fun x : Ω => x) := by
      change J bX.val = _
      rw [hX]
      have h0 := DFunLike.congr_fun hJ (RatFunc.X : K)
      change J (algebraMap K E RatFunc.X) = ratBaseGerm A RatFunc.X at h0
      rw [h0]
      exact Germ.coe_eq.mpr (Eventually.of_forall (fun x : Ω => RatFunc.eval_X A x))
    exact Germ.coe_eq.mp ((germValueSpec _ _).trans hj)
  have hp : ∀ x : Ω, F x = x^(Fintype.card k) := by
    intro x; rw [hc]; rfl
  have hnext := F.injective.tendsto_cofinite.eventually hgood
  refine ⟨v,hv,?_⟩
  filter_upwards [hgood,hnext,xgood,horb (T.image Subtype.val)] with x here there hxx hx
  refine ⟨(here bX (Finset.mem_insert_self _ _)).trans hxx,?_⟩
  obtain ⟨s,hs⟩ := hx
  refine ⟨s,fun z hz => ?_⟩
  have zl : z ∈ All := Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
  have zr : t s z ∈ All := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨s,Finset.mem_univ s,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩))
  have h1 := hs z.val (Finset.mem_image.mpr ⟨z,hz,rfl⟩)
  rw [here _ zl]
  exact h1.trans ((hp x) ▸ (there _ zr).symm)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem residueBaseMapMk (A : K →+* L) (g : K[X]) (P : K[X]) :
    AdjoinRoot.map A g (g.map A) (dvd_refl _) (AdjoinRoot.mk g P) =
      AdjoinRoot.mk (g.map A) (P.map A) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | monomial n a _ => simp [pow_add, ← mul_assoc]

theorem residueBaseMapInjective (A : K →+* L) (g : K[X]) (hg : g.Monic) :
    Function.Injective (AdjoinRoot.map A g (g.map A) (dvd_refl _)) := by
  intro x y h
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨R, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [residueBaseMapMk, residueBaseMapMk, AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub] at h
  exact AdjoinRoot.mk_eq_mk.mpr ((Polynomial.map_dvd_map A A.injective hg).mp h)

theorem finiteFieldFixedScalar [Fintype K] (A : K →+* L) (x : L) (hx : x^(Fintype.card K) = x) :
    x ∈ A.range := by
  classical
  let P : K[X] := X^(Fintype.card K)-X
  have hp : P.Splits := by
    apply splits_iff_card_roots.mpr
    simp only [P, FiniteField.roots_X_pow_card_sub_X, Finset.card_val, Finset.card_univ,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
  have hpr : (P.map A).IsRoot x := by simp only [P, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, IsRoot.def, eval_sub, eval_pow, eval_X, hx, sub_self]
  exact hp.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hpr

theorem residueFixedBase [Fintype K] (p e : ℕ) [ExpChar L p] (hc : Fintype.card K = p^e)
    (A : K →+* L) (g : K[X]) (hg : g.Monic) (x : AdjoinRoot (g.map A))
    (hf : (g.map A).map (iterateFrobenius L p e) = g.map A)
    (hx : AdjoinRoot.map (iterateFrobenius L p e) (g.map A) (g.map A) (dvd_of_eq hf.symm) x = x) :
    ∃ b : AdjoinRoot g, AdjoinRoot.map A g (g.map A) (dvd_refl _) b = x := by
  classical
  let G := g.map A
  let fr := iterateFrobenius L p e
  have hG := hg.map A
  obtain ⟨P, hP⟩ := AdjoinRoot.mk_surjective x
  rw [← hP, quotientCoeffMapMk, AdjoinRoot.mk_eq_mk] at hx
  let U := P %ₘ G
  have hh : U.map fr = U := by
    change (P %ₘ G).map fr = P %ₘ G
    rw [Polynomial.map_modByMonic fr hG, hf]
    exact Polynomial.modByMonic_eq_of_dvd_sub hG hx
  have hl : U ∈ Polynomial.lifts A := by
    apply (Polynomial.lifts_iff_coeff_lifts U).mpr
    intro i
    have h := congrArg (fun R : L[X] => R.coeff i) hh
    exact finiteFieldFixedScalar A (U.coeff i) (by
      simpa only [hc, coeff_map, fr, iterateFrobenius_def] using h)
  obtain ⟨b, hb⟩ := hl
  refine ⟨AdjoinRoot.mk g b, ?_⟩
  rw [residueBaseMapMk]
  change b.map A = U at hb
  rw [hb, ← hP]
  exact AdjoinRoot.mk_eq_mk.mpr (Polynomial.dvd_modByMonic_sub P G)

theorem residueConstantsFixed [Fintype K] (p e : ℕ) [ExpChar L p] (hc : Fintype.card K = p^e)
    (A : K →+* L) (g : K[X]) :
    (g.map A).map (iterateFrobenius L p e) = g.map A := by
  ext i
  simp only [coeff_map, iterateFrobenius_def, ← hc, ← map_pow, FiniteField.pow_card]

theorem fixedResidueUnitLift [Fintype K] (p e : ℕ) [ExpChar L p] (hc : Fintype.card K = p^e)
    (A : K →+* L) (g : K[X]) (hg : g.Monic) (u : (AdjoinRoot (g.map A))ˣ)
    (hx : Units.map (AdjoinRoot.map (iterateFrobenius L p e) (g.map A) (g.map A)
        (dvd_of_eq (residueConstantsFixed p e hc A g).symm)).toMonoidHom u = u) :
    ∃ b : (AdjoinRoot g)ˣ, Units.map (AdjoinRoot.map A g (g.map A) (dvd_refl _)).toMonoidHom b = u := by
  let F := AdjoinRoot.map (iterateFrobenius L p e) (g.map A) (g.map A)
    (dvd_of_eq (residueConstantsFixed p e hc A g).symm)
  let f := AdjoinRoot.map A g (g.map A) (dvd_refl _)
  have huc : F (u : AdjoinRoot (g.map A)) = u :=
    congrArg (fun b : (AdjoinRoot (g.map A))ˣ => (b : AdjoinRoot (g.map A))) hx
  have hinv : F ((u⁻¹ : (AdjoinRoot (g.map A))ˣ) : AdjoinRoot (g.map A)) = ↑(u⁻¹) := by
    have h : Units.map F.toMonoidHom u⁻¹ = u⁻¹ := by rw [map_inv, hx]
    exact congrArg (fun b : (AdjoinRoot (g.map A))ˣ => (b : AdjoinRoot (g.map A))) h
  obtain ⟨b, hb⟩ := residueFixedBase p e hc A g hg _ (residueConstantsFixed p e hc A g) huc
  obtain ⟨v, hv⟩ := residueFixedBase p e hc A g hg _ (residueConstantsFixed p e hc A g) hinv
  have hbu : IsUnit b := by
    refine isUnit_iff_exists_inv.mpr ⟨v, residueBaseMapInjective A g hg ?_⟩
    rw [map_mul, map_one, hb, hv, Units.mul_inv]
  refine ⟨hbu.unit, Units.ext ?_⟩
  change f (hbu.unit : AdjoinRoot g) = ↑u
  rw [IsUnit.unit_spec]; exact hb

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Polynomial

theorem langSeparablePolynomial {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] (p e : ℕ) [ExpChar K p] [ExpChar L p]
    (hs : 1 < p^e) (g B : K[X]) (hg : g.Monic) (hb : IsCoprime g B)
    (hf : (g.map (algebraMap K L)).map (iterateFrobenius L p e) = g.map (algebraMap K L)) :
    ∃ U : L[X], U.degree < (g.map (algebraMap K L)).degree ∧
      IsCoprime (g.map (algebraMap K L)) U ∧
      g.map (algebraMap K L) ∣ U.map (iterateFrobenius L p e) - U * B.map (algebraMap K L) ∧
      ∀ i, IsSeparable K (U.coeff i) := by
  classical
  let A := algebraMap K L
  let G := g.map A
  let T := B.map A
  let fr := iterateFrobenius L p e
  let m := AdjoinRoot.mk G
  have hG : G.Monic := hg.map A
  have hcop : IsCoprime G T := hb.map (Polynomial.mapRingHom A)
  let bu := ((coprimeIffResidueUnit G T).mp hcop).unit
  have hbu : (bu : AdjoinRoot G) = m T := IsUnit.unit_spec _
  obtain ⟨u, hu⟩ := langResidueUnits hs G hG hf bu
  let U := AdjoinRoot.modByMonicHom hG (u : AdjoinRoot G)
  have hm : m U = (u : AdjoinRoot G) := AdjoinRoot.mk_leftInverse hG _
  have hmap : m (U.map fr) = m U * m T := by
    have h := congrArg (fun w : (AdjoinRoot G)ˣ => (w : AdjoinRoot G)) hu
    change AdjoinRoot.map fr G G _ (u : AdjoinRoot G) = (u : AdjoinRoot G) * bu at h
    rw [← hm, quotientCoeffMapMk, hbu] at h
    exact h
  obtain ⟨W, V, hWV⟩ := hb
  have hmod : m T * m (V.map A) = 1 := by
    have h := congrArg (fun P : K[X] => m (P.map A)) hWV
    change m ((W*g+V*B).map A) = m (map A 1) at h
    simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul,
      Polynomial.map_one, map_one] at h
    change m (W.map A) * m G + m (V.map A) * m T = 1 at h
    rw [AdjoinRoot.mk_self, mul_zero, zero_add, mul_comm] at h
    exact h
  have hu' : m U = m (U.map fr * V.map A) := by rw [map_mul, hmap, mul_assoc, hmod, mul_one]
  have hred : U = (U.map fr * V.map A) %ₘ G := by
    rw [hm] at hu'
    exact congrArg (AdjoinRoot.modByMonicHom hG) hu'
  have hdeg : U.degree < G.degree := by
    obtain ⟨P, hp⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot G)
    change (AdjoinRoot.modByMonicHom hG (u : AdjoinRoot G)).degree < G.degree
    rw [← hp, AdjoinRoot.modByMonicHom_mk]
    exact degree_modByMonic_lt _ hG
  have he : 0 < e := by
    by_contra! hn
    have hz : e = 0 := Nat.eq_zero_of_le_zero hn
    simp [hz] at hs
  refine ⟨U, hdeg, (coprimeIffResidueUnit G U).mpr (by rw [hm]; exact u.isUnit), ?_,
    separableModReduction p e he g V hg U hred⟩
  exact AdjoinRoot.mk_eq_mk.mp (hmap.trans (map_mul m U T).symm)

end GoldbachDesk.Hayes

end

section

namespace GoldbachDesk.Hayes
open Filter
variable {k K E : Type*} [Field k] [Field K] [Field E] [Algebra K E] [Algebra k E]
variable {B : Subalgebra k E}
variable (st : ∀ (s : E ≃ₐ[K] E) (z : E), z ∈ B → s z ∈ B)

def atModel (s : E ≃ₐ[K] E) (b : B) : B := ⟨s b.val,st s _ b.property⟩

theorem atModelMul (s t : E ≃ₐ[K] E) (b : B) :
    atModel st (s*t) b = atModel st s (atModel st t b) := rfl

theorem accumulateOrbit {Ω : Type*} [Field Ω] (q : ℕ) (x : Ω) (v : Ω → B →+* Ω)
    (T : Finset B) (n : ℕ)
    (step : ∀ i < n, ∃ s : E ≃ₐ[K] E, ∀ t : E ≃ₐ[K] E, ∀ b ∈ T,
      (v (x^q^i) (atModel st t b))^q =
        v (x^q^(i+1)) (atModel st s (atModel st t b))) :
    ∃ s : E ≃ₐ[K] E, ∀ b ∈ T,
      (v x b)^(q^n) = v (x^q^n) (atModel st s b) := by
  induction n with
  | zero => refine ⟨1,fun b _ => ?_⟩; simp only [pow_zero,pow_one]; rfl
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (fun i ha => step i (Nat.lt_succ_of_lt ha))
    obtain ⟨s,hs⟩ := step n (Nat.lt_succ_self _)
    refine ⟨s*t,fun b hb => ?_⟩
    calc
      (v x b)^q^(n+1) = ((v x b)^q^n)^q := by rw [pow_succ,pow_mul]
      _ = (v (x^q^n) (atModel st t b))^q := congrArg (fun y : Ω => y^q) (ht _ hb)
      _ = _ := hs t b hb

universe u

theorem goodModelClosedOrbits {k Ω : Type u} [Field k] [Field Ω] [Fintype k]
    [IsAlgClosed Ω] {E : Type*} [Field E] [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
    [IsGalois (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E]
    (A : k →+* Ω) (p e : ℕ) [ExpChar Ω p] [PerfectRing Ω p] (hc : Fintype.card k = p^e)
    (B : Subalgebra k E) [Algebra.FiniteType k B]
    (st : ∀ (s : E ≃ₐ[RatFunc k] E) (z : E), z ∈ B → s z ∈ B)
    (bX : B) (hX : bX.val = algebraMap (RatFunc k) E RatFunc.X) (T : Finset B) :
    ∃ (v : Ω → B →+* Ω) (bad : Finset Ω),
      (∀ x a, v x (algebraMap k B a) = A a) ∧ ∀ (x : Ω) (d : ℕ), 0 < d →
        (∀ i < d, x^(Fintype.card k)^i ∉ bad) → x^(Fintype.card k)^d = x →
        v x bX = x ∧ ∃ s : E ≃ₐ[RatFunc k] E, ∀ b ∈ T,
          (v x b)^(Fintype.card k)^d = v x (atModel st s b) := by
  classical
  let TT : Finset B := Finset.univ.biUnion (fun s : E ≃ₐ[RatFunc k] E => T.image (atModel st s))
  obtain ⟨v,cv,good⟩ := stableModelFrobenius A p e hc B st bX hX TT
  have exc := eventually_cofinite.mp good
  refine ⟨v,exc.toFinset,cv,fun x d hd orbit hx => ?_⟩
  have allg (i : ℕ) (hi : i<d) := (not_not.mp (by
    simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using orbit i hi) :
    v (x ^ (Fintype.card k)^i) bX = x ^ (Fintype.card k)^i ∧ _)
  obtain ⟨s,hs⟩ := accumulateOrbit st (Fintype.card k) x v T d (fun i hi => by
    obtain ⟨s,hs⟩ := (allg i hi).2
    refine ⟨s,fun t b hb => ?_⟩
    have hb' : atModel st t b ∈ TT := Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
    have h := hs _ hb'
    rw [pow_succ,pow_mul]
    exact h)
  rw [hx] at hs
  exact ⟨by simpa only [pow_zero,pow_one] using (allg 0 hd).1,s,hs⟩

end GoldbachDesk.Hayes

end
