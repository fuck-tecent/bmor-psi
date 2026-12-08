import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit32
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
noncomputable def padWeight (x : ℝ) (d : Data K) {J : ℕ} (z : Fin K × Fin J → ℕ) : ℝ :=
  ∏ c, 1 / ((z c : ℝ) * harmonicMass (band x (d.a c.1)))
def Unshared (p p' : Fin K → ℕ): Prop := ∀ i i', p i ≠ p' i'
def GoodPads {J: ℕ} (p p' : Fin K → ℕ) (z: Fin K × Fin J → ℕ): Prop :=
  Function.Injective z ∧ ∀ c, z c ≠ p c.1 ∧ z c ≠ p' c.1
abbrev LiftIndex (K J: ℕ) :=
  ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K × Fin J → ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
open scoped Classical in
noncomputable def liftIndex (x : ℝ) (d : Data K) : Finset (LiftIndex K (padCount x)) :=
  ((d.labels x ×ˢ d.labels x) ×ˢ (padSet x d (padCount x) ×ˢ
      ((d.mRange ×ˢ d.nRange) ×ˢ (d.mRange ×ˢ d.nRange)))).filter
    fun a => Unshared a.1.1 a.1.2 ∧ GoodPads a.1.1 a.1.2 a.2.1
def liftDet (p p' : Fin K → ℕ) (m n r s: ℕ): ℤ :=
  (∏ i, p' i : ℕ) * m * n - (∏ i, p i : ℕ) * r * s
open scoped Classical in
noncomputable def liftTerm (A₀ x : ℝ) (d : Data K) (Y : ℝ) {J : ℕ} (a : LiftIndex K J) : ℂ :=
  (((d.bandMass x)⁻¹ ^ 2 * padWeight x d a.2.1 * dyadicBump ((∏ i, a.1.1 i : ℕ) / Y) *
      dyadicBump ((∏ i, a.1.2 i : ℕ) / Y) *
      plateau (liftDet a.1.1 a.1.2 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2 / Y) : ℝ) : ℂ) *
    (d.α a.2.2.1.1 * star (d.α a.2.2.2.1) * d.β a.2.2.1.2 * star (d.β a.2.2.2.2) *
      ((if liftDet a.1.1 a.1.2 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2 =
          (∏ i, a.1.2 i : ℕ) - (∏ i, a.1.1 i : ℕ) then 1 else 0) -
        arcIntegral A₀ x Y (liftDet a.1.1 a.1.2 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2 -
          (∏ i, a.1.2 i : ℕ) + (∏ i, a.1.1 i : ℕ))))
def liftStates {J: ℕ} (a: LiftIndex K J): ((ℕ × ℕ) × Lists K J) × ((ℕ × ℕ) × Lists K J) :=
  (((listProd (padList a.2.1 a.1.2) * a.2.2.1.1, a.2.2.2.2), padList a.2.1 a.1.2),
    ((listProd (padList a.2.1 a.1.1) * a.2.2.2.1, a.2.2.1.2), padList a.2.1 a.1.1))
noncomputable def stateTerm (q A₀ x : ℝ) (d : Data K) (Y : ℝ) (k : ℕ)
    (w : ((ℕ × ℕ) × Lists K (padCount x)) × ((ℕ × ℕ) × Lists K (padCount x))) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ * (stateMass x d : ℂ) *
    (star (star (d.α (w.1.1.1 / listProd w.1.2)) * d.β w.1.1.2) *
      (rowEntry q A₀ x d Y (2 ^ k) w.1 w.2 *
        (star (d.α (w.2.1.1 / listProd w.2.2)) * d.β w.2.1.2)))
theorem inv_mul_rowPairing_eq (q A₀ x: ℝ) (d: Data K) (Y: ℝ) (k: ℕ) :
    ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k) =
      ∑ w ∈ states x d Y (2 ^ k) ×ˢ states x d Y (2 ^ k), stateTerm q A₀ x d Y k w := by
  rw [rowPairing_eq, ← mul_assoc, sum_product, mul_sum]
  simp only [mul_sum]
  rfl
theorem mem_band_of_mem_labels {x: ℝ} {d: Data K} {p: Fin K → ℕ} (hp: p ∈ d.labels x)
    (i : Fin K) : p i ∈ band x (d.a i) :=
  Fintype.mem_piFinset.1 hp i
theorem mem_band_of_mem_padSet {x: ℝ} {d: Data K} {J: ℕ} {z: Fin K × Fin J → ℕ}
    (hz : z ∈ padSet x d J) (c : Fin K × Fin J) : z c ∈ band x (d.a c.1) :=
  Fintype.mem_piFinset.1 hz c
theorem mem_band_padList {x: ℝ} {d: Data K} {J: ℕ} {z: Fin K × Fin J → ℕ}
    (hz : z ∈ padSet x d J) {p : Fin K → ℕ} (hp : p ∈ d.labels x) (i : Fin K)
    (h : Fin (J + 1)) : padList z p i h ∈ band x (d.a i) := by
  induction h using Fin.lastCases with
  | last => rw [padList_last]; exact mem_band_of_mem_labels hp i
  | cast h => rw [padList_castSucc]; exact mem_band_of_mem_padSet hz (i, h)
theorem padList_mem_lists {x: ℝ} {d: Data K} {J: ℕ} {z: Fin K × Fin J → ℕ}
    (hz : z ∈ padSet x d J) (hzinj : Function.Injective z) {p : Fin K → ℕ}
    (hp : p ∈ d.labels x) (hzp : ∀ c, z c ≠ p c.1) : padList z p ∈ lists x d J := by
  unfold lists
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun h =>
    mem_band_padList hz hp i h, fun i => ?_⟩
  refine Fin.snoc_injective_iff.2 ⟨fun h h' hh => ?_, ?_⟩
  · have := hzinj hh
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  · rintro ⟨h, hh⟩
    exact hzp (i, h) hh
theorem liftDet_ne_zero {x: ℝ} {d: Data K}
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    {p p' : Fin K → ℕ} (hp : p ∈ d.labels x) (hp' : p' ∈ d.labels x) (hU : Unshared p p')
    (ha : 1 < ∏ i, p i) {m n : ℕ} (hm : m ≠ 0) (hmr : IsRough x m) (hn : n ≠ 0)
    (hnr : IsRough x n) (r s : ℕ) : liftDet p p' m n r s ≠ 0 := by
  have hprime : ∀ i, (p i).Prime := fun i => (mem_filter.1 (mem_band_of_mem_labels hp i)).2
  have hprime' : ∀ i, (p' i).Prime := fun i => (mem_filter.1 (mem_band_of_mem_labels hp' i)).2
  have hab : Nat.Coprime (∏ i, p i) (∏ i, p' i) :=
    Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun i' _ =>
      (Nat.coprime_primes (hprime i) (hprime' i')).2 (hU i i')
  have hcop : ∀ k : ℕ, k ≠ 0 → IsRough x k → Nat.Coprime (∏ i, p i) k := fun k hk hkr =>
    Nat.Coprime.prod_left fun i _ =>
      (Nat.Prime.coprime_iff_not_dvd (hprime i)).2
        (hrough i _ (mem_band_of_mem_labels hp i) k hk hkr)
  intro h
  unfold liftDet at h
  have heq : (∏ i, p' i) * m * n = (∏ i, p i) * (r * s) := by
    rw [sub_eq_zero] at h
    rw [← mul_assoc]
    exact_mod_cast h
  have hdvd : (∏ i, p i) ∣ (∏ i, p' i) * m * n := ⟨r * s, heq⟩
  have := Nat.Coprime.eq_one_of_dvd ((hab.mul_right (hcop m hm hmr)).mul_right (hcop n hn hnr)) hdvd
  omega
theorem mem_states_of {C CX alo ahi g x: ℝ} {d: Data K} (hd: Admissible C CX alo ahi g x d)
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 0 < d.Hm) (hHn : 0 < d.Hn) {Y : ℝ} (hY : 0 < Y) {k : ℕ}
    {z : Fin K × Fin (padCount x) → ℕ}
    (hz : z ∈ padSet x d (padCount x)) (hzinj : Function.Injective z)
    (hD : 2 ^ k ≤ ∏ c, z c ∧ ∏ c, z c < 2 ^ (k + 1)) {p : Fin K → ℕ} (hp : p ∈ d.labels x)
    (hzp : ∀ c, z c ≠ p c.1) (hpY : Y < (∏ i, p i : ℕ) ∧ ((∏ i, p i : ℕ) : ℝ) < 4 * Y)
    {m s : ℕ} (hm : d.α m ≠ 0) (hs : d.β s ≠ 0) (hsR : s ∈ d.nRange) {t : ℤ} (ht : t ≠ 0)
    (htW : |(t : ℝ)| < roughLevel x) (hms : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ s → (r : ℤ) ∣ t) :
    ((listProd (padList z p) * m, s), padList z p) ∈ states x d Y (2 ^ k) := by
  set l := padList z p
  have hlb : ∀ i h, l i h ∈ band x (d.a i) := mem_band_padList hz hp
  have hlprime : ∀ i h, (l i h).Prime := fun i h => (mem_filter.1 (hlb i h)).2
  have hl : l ∈ lists x d (padCount x) := padList_mem_lists hz hzinj hp hzp
  obtain ⟨hmH, hm2, hmr, -⟩ := hd.α_supp m hm
  obtain ⟨hsH, -, hsr, -⟩ := hd.β_supp s hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hsH
    linarith
  have hP : ((listProd l * m : ℕ) : ℝ) = (∏ c, z c : ℕ) * (∏ i, p i : ℕ) * m := by
    rw [listProd_padList]
    push_cast
    ring
  have hD₁ : (2 : ℝ) ^ k ≤ (∏ c, z c : ℕ) := by exact_mod_cast hD.1
  have hD₂ : ((∏ c, z c : ℕ) : ℝ) ≤ 2 * 2 ^ k := by
    have : ((∏ c, z c : ℕ) : ℝ) < 2 ^ (k + 1) := by exact_mod_cast hD.2
    rw [pow_succ] at this
    linarith
  have hm2' : (m : ℝ) ≤ 2 * d.Hm := hm2
  unfold states positions
  refine mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩,
    hl⟩, ?_⟩
  · rw [Nat.ceil_le, hP]
    gcongr
    exact hpY.1.le
  · refine Nat.le_floor ?_
    rw [hP]
    calc ((∏ c, z c : ℕ) : ℝ) * (∏ i, p i : ℕ) * m ≤ (2 * 2 ^ k) * (4 * Y) * (2 * d.Hm) := by
          gcongr
          exact hpY.2.le
      _ = 16 * (2 ^ k * Y * d.Hm) := by ring
  · exact hsR
  · refine coprime_mul_of_isRough (fun r hr hdvd => ?_) hs0 hsr ht htW hms
    obtain ⟨i, h, rfl⟩ := exists_eq_of_prime_dvd_listProd hlprime hr hdvd
    exact hrough i _ (hlb i h) s hs0 hsr
  · intro i h
    exact Dvd.dvd.mul_right ((dvd_prod_of_mem (l i) (mem_univ h)).trans
      (dvd_prod_of_mem (fun i => ∏ h, l i h) (mem_univ i))) _
theorem padWeight_eq (x: ℝ) (d: Data K) {J: ℕ} (z: Fin K × Fin J → ℕ) :
    padWeight x d z = ((∏ c, z c : ℕ) : ℝ)⁻¹ * (d.bandMass x)⁻¹ ^ J := by
  simp [padWeight, Data.bandMass, Fintype.prod_prod_type, prod_mul_distrib, prod_inv_distrib,
    prod_pow]
  ring
open scoped Classical in
theorem liftTerm_eq_stateTerm (q A₀: ℝ) {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 0 < d.Hm) (hV : 0 < d.bandMass x) (Y : ℝ) {k : ℕ} {a : LiftIndex K (padCount x)}
    (ha : a ∈ liftIndex x d) (hk : Nat.log 2 (∏ c, a.2.1 c) = k) (hm : d.α a.2.2.1.1 ≠ 0)
    (hr : d.α a.2.2.2.1 ≠ 0) :
    liftTerm A₀ x d Y a = stateTerm q A₀ x d Y k (liftStates a) := by
  obtain ⟨⟨p, p'⟩, z, ⟨m, n⟩, r, s⟩ := a
  simp only [liftIndex, mem_filter, mem_product] at ha
  obtain ⟨⟨⟨hp, hp'⟩, hz, -, -⟩, hU, hzinj, hzp⟩ := ha
  simp only at hk hm hr
  have hD0 : 0 < ∏ c, z c := prod_pos fun c _ => (mem_filter.1 (mem_band_of_mem_padSet hz c)).2.pos
  have hD₁ : (2 : ℝ) ^ k ≤ (∏ c, z c : ℕ) := by
    rw [← hk]
    exact_mod_cast Nat.pow_log_le_self 2 hD0.ne'
  have hD₂ : ((∏ c, z c : ℕ) : ℝ) < 2 * 2 ^ k := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (∏ c, z c)
    rw [hk, pow_succ] at this
    rw [mul_comm]
    exact_mod_cast this
  have hl := padList_mem_lists hz hzinj hp' fun c => (hzp c).2
  have hl' := padList_mem_lists hz hzinj hp fun c => (hzp c).1
  have hlpos := listProd_pos fun i h => (mem_filter.1 (mem_band_padList hz hp' i h)).2
  have hlpos' := listProd_pos fun i h => (mem_filter.1 (mem_band_padList hz hp i h)).2
  obtain ⟨hmH, -, hmr, -⟩ := hd.α_supp m hm
  obtain ⟨hrH, -, hrr, -⟩ := hd.α_supp r hr
  have hm0 : m ≠ 0 := by rintro rfl; rw [Nat.cast_zero] at hmH; linarith
  have hr0 : r ≠ 0 := by rintro rfl; rw [Nat.cast_zero] at hrH; linarith
  have hdet : det (listProd (padList z p') * m, s) (listProd (padList z p) * r, n) =
      ((∏ c, z c : ℕ) : ℤ) * liftDet p p' m n r s := by
    simp only [det, listProd_padList, liftDet]
    push_cast
    ring
  have hdiv : det (listProd (padList z p') * m, s) (listProd (padList z p) * r, n) /
      ((∏ c, z c : ℕ) : ℤ) =
      liftDet p p' m n r s := by
    rw [hdet, Int.mul_ediv_cancel_left _ (by exact_mod_cast hD0.ne')]
  have hcond : (∀ i (h : Fin (padCount x)), padList z p i h.castSucc = padList z p' i h.castSucc) ∧
      (∀ i i' h', padList z p i (Fin.last _) ≠ padList z p' i' h') ∧
      (2 : ℝ) ^ k ≤ (padProd (padList z p') : ℝ) ∧
      (padProd (padList z p') : ℝ) < 2 * 2 ^ k ∧
      (padProd (padList z p') : ℤ) ∣
        det (listProd (padList z p') * m, s) (listProd (padList z p) * r, n) := by
    refine ⟨fun i h => by simp, fun i i' h' => ?_, by rwa [padProd_padList],
      by rwa [padProd_padList], by rw [padProd_padList, hdet]; exact dvd_mul_right _ _⟩
    rw [padList_last]
    induction h' using Fin.lastCases with
    | last => rw [padList_last]; exact hU i i'
    | cast h =>
      rw [padList_castSucc]
      by_cases hii : i = i'
      · subst hii
        exact fun h' => (hzp (i, h)).1 h'.symm
      · intro h'
        exact disjoint_left.1 (hdisj i i' hii) (mem_band_of_mem_labels hp i)
          (h' ▸ mem_band_of_mem_padSet hz (i', h))
  have hq : (((bandCount x d (listProd (padList z p') * m) : ℝ) - K * (padCount x + 1)) / 2 +
      ((bandCount x d (listProd (padList z p) * r) : ℝ) - K * (padCount x + 1)) / 2) = 0 := by
    rw [bandCount_listProd_mul hdisj hrough hl hm0 hmr,
      bandCount_listProd_mul hdisj hrough hl' hr0 hrr]
    push_cast
    ring
  unfold stateTerm rowEntry liftTerm liftStates
  simp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hq, Real.rpow_zero,
    Nat.mul_div_cancel_left _ hlpos, Nat.mul_div_cancel_left _ hlpos']
  simp only [padProd_padList, lastProd_padList, hdiv, padWeight_eq, stateMass]
  have hV0 : (d.bandMass x : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hD0' : ((∏ c, z c : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  simp only [star_mul', star_star]
  push_cast
  have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [inv_pow]
  field_simp
  ring
theorem pow_le_and_lt_of_log_eq {D k: ℕ} (hD: 0 < D) (hk: Nat.log 2 D = k) :
    2 ^ k ≤ D ∧ D < 2 ^ (k + 1) := by
  subst hk
  exact ⟨Nat.pow_log_le_self 2 hD.ne', Nat.lt_pow_succ_log_self (by norm_num) D⟩
theorem mem_mRange_of_α_ne_zero {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) {m : ℕ} (hm : d.α m ≠ 0) : m ∈ d.mRange := by
  obtain ⟨h₁, h₂, -, -⟩ := hd.α_supp m hm
  exact mem_Icc.2 ⟨Nat.ceil_le.2 h₁, Nat.le_floor h₂⟩
open scoped Classical in
theorem liftStates_mem {C CX alo ahi g x: ℝ} {d: Data K} (A₀: ℝ)
    (hd : Admissible C CX alo ahi g x d)
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 0 < d.Hm) (hHn : 0 < d.Hn) {Y : ℝ} (hY : 1 ≤ Y)
    (hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x) {k : ℕ}
    {a : LiftIndex K (padCount x)} (ha : a ∈ liftIndex x d)
    (hk : Nat.log 2 (∏ c, a.2.1 c) = k) (hne : liftTerm A₀ x d Y a ≠ 0) :
    liftStates a ∈ states x d Y (2 ^ k) ×ˢ states x d Y (2 ^ k) := by
  obtain ⟨⟨p, p'⟩, z, ⟨m, n⟩, r, s⟩ := a
  simp only [liftIndex, mem_filter, mem_product] at ha
  obtain ⟨⟨⟨hp, hp'⟩, hz, ⟨-, hnR⟩, -, hsR⟩, hU, hzinj, hzp⟩ := ha
  simp only at hk
  have hηa : dyadicBump ((∏ i, p i : ℕ) / Y) ≠ 0 := fun h0 =>
    hne (by simp only [liftTerm]; rw [h0]; simp)
  have hηb : dyadicBump ((∏ i, p' i : ℕ) / Y) ≠ 0 := fun h0 =>
    hne (by simp only [liftTerm]; rw [h0]; simp)
  have hψ : plateau (liftDet p p' m n r s / Y) ≠ 0 := fun h0 =>
    hne (by simp only [liftTerm]; rw [h0]; simp)
  have hm : d.α m ≠ 0 := fun h0 => hne (by simp only [liftTerm]; rw [h0]; simp)
  have hr : d.α r ≠ 0 := fun h0 => hne (by simp only [liftTerm]; rw [h0]; simp)
  have hn : d.β n ≠ 0 := fun h0 => hne (by simp only [liftTerm]; rw [h0]; simp)
  have hs : d.β s ≠ 0 := fun h0 => hne (by simp only [liftTerm]; rw [h0]; simp)
  have hY0 : 0 < Y := by linarith
  have hab : ∀ {b : ℕ}, dyadicBump (b / Y) ≠ 0 → Y < b ∧ (b : ℝ) < 4 * Y := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hb
    rw [one_lt_div hY0] at h₁
    rw [div_lt_iff₀ hY0] at h₂
    exact ⟨h₁, h₂⟩
  have hpY := hab hηa
  have hp'Y := hab hηb
  obtain ⟨hmH, -, hmr, -⟩ := hd.α_supp m hm
  obtain ⟨hnH, -, hnr, -⟩ := hd.β_supp n hn
  have hm0 : m ≠ 0 := by rintro rfl; rw [Nat.cast_zero] at hmH; linarith
  have hn0 : n ≠ 0 := by rintro rfl; rw [Nat.cast_zero] at hnH; linarith
  have ht : liftDet p p' m n r s ≠ 0 :=
    liftDet_ne_zero hrough hp hp' hU (by exact_mod_cast hY.trans_lt hpY.1) hm0 hmr hn0 hnr r s
  have htW : |(liftDet p p' m n r s : ℝ)| < roughLevel x := by
    have := abs_lt_of_plateau_ne_zero hψ
    rw [abs_div, abs_of_pos hY0, div_lt_iff₀ hY0] at this
    linarith [hYW p hp hpY.1]
  have hD := pow_le_and_lt_of_log_eq
    (prod_pos fun c _ => (mem_filter.1 (mem_band_of_mem_padSet hz c)).2.pos) hk
  refine mem_product.2 ⟨mem_states_of hd hrough hHm hHn hY0 hz hzinj hD hp'
    (fun c => (hzp c).2) hp'Y hm hs hsR ht htW fun l _ hlm hls => ?_,
    mem_states_of hd hrough hHm hHn hY0 hz hzinj hD hp (fun c => (hzp c).1) hpY hr hn hnR ht
      htW fun l _ hlr hln => ?_⟩
  · unfold liftDet
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hlm) _) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hls) _)
  · unfold liftDet
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hln) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hlr) _) _)
theorem liftStates_injOn {x: ℝ} {d: Data K} {a₁ a₂: LiftIndex K (padCount x)}
    (ha₁ : a₁ ∈ liftIndex x d) (ha₂ : a₂ ∈ liftIndex x d) (h : liftStates a₁ = liftStates a₂) :
    a₁ = a₂ := by
  obtain ⟨⟨p₁, p'₁⟩, z₁, ⟨m₁, n₁⟩, r₁, s₁⟩ := a₁
  obtain ⟨⟨p₂, p'₂⟩, z₂, ⟨m₂, n₂⟩, r₂, s₂⟩ := a₂
  simp only [liftIndex, mem_filter, mem_product] at ha₁
  obtain ⟨⟨⟨hp, hp'⟩, hz, -⟩, -⟩ := ha₁
  simp only [liftStates, Prod.mk.injEq] at h
  obtain ⟨⟨⟨hm, rfl⟩, hl⟩, ⟨hr, rfl⟩, hl'⟩ := h
  obtain ⟨hz₁, hp'₁⟩ := padList_eq_iff.1 hl
  obtain ⟨-, hp₁⟩ := padList_eq_iff.1 hl'
  have hzz : z₁ = z₂ := funext fun c => by rw [hz₁, padList_castSucc]
  have hpp : p₁ = p₂ := funext fun i => by rw [hp₁, padList_last]
  have hpp' : p'₁ = p'₂ := funext fun i => by rw [hp'₁, padList_last]
  subst hzz hpp hpp'
  have hpos := listProd_pos fun i h => (mem_filter.1 (mem_band_padList hz hp' i h)).2
  have hpos' := listProd_pos fun i h => (mem_filter.1 (mem_band_padList hz hp i h)).2
  rw [Nat.eq_of_mul_eq_mul_left hpos hm, Nat.eq_of_mul_eq_mul_left hpos' hr]
open scoped Classical in
theorem exists_liftStates_eq {C CX alo ahi g x: ℝ} {d: Data K} (q A₀: ℝ)
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) (Y : ℝ) {k : ℕ}
    {w : ((ℕ × ℕ) × Lists K (padCount x)) × ((ℕ × ℕ) × Lists K (padCount x))}
    (hw : w ∈ states x d Y (2 ^ k) ×ˢ states x d Y (2 ^ k))
    (hne : stateTerm q A₀ x d Y k w ≠ 0) :
    ∃ a ∈ (liftIndex x d).filter (fun a => Nat.log 2 (∏ c, a.2.1 c) = k),
      d.α a.2.2.1.1 ≠ 0 ∧ d.α a.2.2.2.1 ≠ 0 ∧ liftStates a = w := by
  obtain ⟨⟨⟨P₁, P₂⟩, l⟩, ⟨⟨Q₁, Q₂⟩, l'⟩⟩ := w
  simp only [states, positions, mem_product, mem_filter] at hw
  obtain ⟨⟨⟨⟨⟨-, hP₂⟩, -⟩, hl⟩, hlP⟩, ⟨⟨⟨⟨-, hQ₂⟩, -⟩, hl'⟩, hlQ⟩⟩ := hw
  have hm : d.α (P₁ / listProd l) ≠ 0 := fun h0 => hne (by simp [stateTerm, h0])
  have hr : d.α (Q₁ / listProd l') ≠ 0 := fun h0 => hne (by simp [stateTerm, h0])
  have hcond : (∀ i (h : Fin (padCount x)), l' i h.castSucc = l i h.castSucc) ∧
      (∀ i i' h', l' i (Fin.last _) ≠ l i' h') ∧
      (2 : ℝ) ^ k ≤ (padProd l : ℝ) ∧ (padProd l : ℝ) < 2 * 2 ^ k ∧
      (padProd l : ℤ) ∣ det (P₁, P₂) (Q₁, Q₂) := by
    by_contra hc
    exact hne (by simp only [stateTerm, rowEntry]; rw [ite_eq_right hc]; simp)
  obtain ⟨hcopy, hban, hD₁, hD₂, -⟩ := hcond
  have hpad : ∏ c : Fin K × Fin (padCount x), l c.1 c.2.castSucc = padProd l := by
    rw [Fintype.prod_prod_type]
    rfl
  refine ⟨((fun i => l' i (Fin.last _), fun i => l i (Fin.last _)),
    (fun c => l c.1 c.2.castSucc, ((P₁ / listProd l, Q₂), (Q₁ / listProd l', P₂)))),
    mem_filter.2 ⟨mem_filter.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩, hm, hr, ?_⟩
  · refine mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun i =>
      lists_slot_mem_band hl' i _, Fintype.mem_piFinset.2 fun i =>
      lists_slot_mem_band hl i _⟩, mem_product.2 ⟨Fintype.mem_piFinset.2 fun c =>
      lists_slot_mem_band hl c.1 _, mem_product.2 ⟨mem_product.2
        ⟨mem_mRange_of_α_ne_zero hd hm, hQ₂⟩, mem_product.2
          ⟨mem_mRange_of_α_ne_zero hd hr, hP₂⟩⟩⟩⟩
  · exact fun i i' => hban i i' _
  ·
    rintro ⟨i, h⟩ ⟨i', h'⟩ hh
    simp only at hh
    have hii : i = i' := by
      by_contra hne'
      exact disjoint_left.1 (hdisj i i' hne') (lists_slot_mem_band hl i _)
        (hh ▸ lists_slot_mem_band hl i' _)
    subst hii
    rw [Fin.castSucc_inj.1 (lists_group_injective hl i hh)]
  · exact fun c => ⟨fun h => hban c.1 c.1 _ h.symm,
      fun h => (Fin.castSucc_lt_last c.2).ne (lists_group_injective hl c.1 h)⟩
  · simp only
    rw [hpad]
    refine Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast hD₁) ?_
    rw [pow_succ, mul_comm]
    exact_mod_cast hD₂
  · have hpl : padList (fun c => l c.1 c.2.castSucc) (fun i => l i (Fin.last _)) = l :=
      padList_eq_iff.2 ⟨fun c => rfl, fun i => rfl⟩
    have hpl' : padList (fun c => l c.1 c.2.castSucc) (fun i => l' i (Fin.last _)) = l' :=
      padList_eq_iff.2 ⟨fun c => (hcopy c.1 c.2).symm, fun i => rfl⟩
    simp only [liftStates]
    rw [hpl, hpl', Nat.mul_div_cancel' (listProd_dvd_of_mem_lists hdisj hl hlP),
      Nat.mul_div_cancel' (listProd_dvd_of_mem_lists hdisj hl' hlQ)]
theorem sum_liftTerm_dyad_eq {C CX alo ahi g x: ℝ} {d: Data K} (q A₀: ℝ)
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 0 < d.Hm) (hHn : 0 < d.Hn) (hV : 0 < d.bandMass x) {Y : ℝ} (hY : 1 ≤ Y)
    (hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x) (k : ℕ) :
    ∑ a ∈ (liftIndex x d).filter (fun a => Nat.log 2 (∏ c, a.2.1 c) = k),
        liftTerm A₀ x d Y a = ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k) := by
  rw [inv_mul_rowPairing_eq]
  refine sum_bij_ne_zero (fun a _ _ => liftStates a) (fun a ha hne => ?_)
    (fun a₁ ha₁ _ a₂ ha₂ _ h => liftStates_injOn (mem_filter.1 ha₁).1 (mem_filter.1 ha₂).1 h)
    (fun w hw hne => ?_) (fun a ha hne => ?_)
  · exact liftStates_mem A₀ hd hrough hHm hHn hY hYW (mem_filter.1 ha).1 (mem_filter.1 ha).2 hne
  · obtain ⟨a, ha, hm, hr, rfl⟩ := exists_liftStates_eq q A₀ hd hdisj Y hw hne
    refine ⟨a, ha, ?_, rfl⟩
    rw [liftTerm_eq_stateTerm q A₀ hd hdisj hrough hHm hV Y (mem_filter.1 ha).1
      (mem_filter.1 ha).2 hm hr]
    exact hne
  · have hm : d.α a.2.2.1.1 ≠ 0 := fun h0 => hne (by simp only [liftTerm]; rw [h0]; simp)
    have hr : d.α a.2.2.2.1 ≠ 0 := fun h0 => hne (by simp only [liftTerm]; rw [h0]; simp)
    exact liftTerm_eq_stateTerm q A₀ hd hdisj hrough hHm hV Y (mem_filter.1 ha).1
      (mem_filter.1 ha).2 hm hr
theorem sum_liftTerm_eq {C CX alo ahi g x: ℝ} {d: Data K} (q A₀: ℝ)
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 0 < d.Hm) (hHn : 0 < d.Hn) (hV : 0 < d.bandMass x) {Y : ℝ} (hY : 1 ≤ Y)
    (hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x) {N : ℕ}
    (hN : ∀ z ∈ padSet x d (padCount x), ∏ c, z c < 2 ^ (N + 1)) :
    ∑ a ∈ liftIndex x d, liftTerm A₀ x d Y a =
      ∑ k ∈ range (N + 1), ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k) := by
  have hmaps : ∀ a ∈ liftIndex x d, Nat.log 2 (∏ c, a.2.1 c) ∈ range (N + 1) := by
    intro a ha
    simp only [liftIndex, mem_filter, mem_product] at ha
    have hz := ha.1.2.1
    have hD : ∏ c, a.2.1 c ≠ 0 :=
      (prod_pos fun c _ => (mem_filter.1 (mem_band_of_mem_padSet hz c)).2.pos).ne'
    exact mem_range.2 ((Nat.log_lt_iff_lt_pow (by norm_num) hD).2 (hN _ hz))
  rw [← sum_fiberwise_of_maps_to hmaps]
  exact sum_congr rfl fun k _ =>
    sum_liftTerm_dyad_eq q A₀ hd hdisj hrough hHm hHn hV hY hYW k
open scoped Classical in
noncomputable def liftError (A₀ x : ℝ) (d : Data K) (Y : ℝ) (p p' : Fin K → ℕ) : ℂ :=
  ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
    ((plateau (liftDet p p' m n r s / Y) : ℝ) : ℂ) *
      (d.α m * star (d.α r) * d.β n * star (d.β s) *
        ((if liftDet p p' m n r s = (∏ i, p' i : ℕ) - (∏ i, p i : ℕ) then 1 else 0) -
          arcIntegral A₀ x Y (liftDet p p' m n r s - (∏ i, p' i : ℕ) + (∏ i, p i : ℕ))))
open scoped Classical in
theorem sum_liftTerm_eq_sum_labels (A₀ x: ℝ) (d: Data K) (Y: ℝ) :
    ∑ a ∈ liftIndex x d, liftTerm A₀ x d Y a =
      ((d.bandMass x)⁻¹ ^ 2 : ℝ) * ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
        if Unshared p p' then
          (dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) *
            ∑ z ∈ padSet x d (padCount x),
              if GoodPads p p' z then (padWeight x d z : ℂ) * liftError A₀ x d Y p p' else 0
        else 0 := by
  rw [liftIndex, sum_filter]
  simp only [sum_product]
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p' _ => ?_
  by_cases hU : Unshared p p'
  · simp only [hU, true_and, ite_true, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hG : GoodPads p p' z
    · simp only [hG, ite_true, liftError, mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ =>
        sum_congr rfl fun s _ => ?_
      simp only [liftTerm]
      push_cast
      ring
    · simp [hG]
  · simp [hU]
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
variable {ι: Type*} [Fintype ι] [DecidableEq ι]
theorem prod_le_of_mem_of_le_one {f: ι → ℝ} (h0: ∀ e, 0 ≤ f e) (h1: ∀ e, f e ≤ 1) (c: ι) :
    ∏ e, f e ≤ f c := by
  rw [← mul_prod_erase univ f (mem_univ c)]
  exact mul_le_of_le_one_right (h0 c) (prod_le_one₀ (fun e _ => h0 e) fun e _ => h1 e)
theorem prod_le_mul_of_le_one {f: ι → ℝ} (h0: ∀ e, 0 ≤ f e) (h1: ∀ e, f e ≤ 1) {c c' : ι}
    (hcc : c ≠ c') : ∏ e, f e ≤ f c * f c' := by
  rw [← mul_prod_erase univ f (mem_univ c),
    ← mul_prod_erase _ f (mem_erase.2 ⟨hcc.symm, mem_univ c'⟩), ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (h0 c) (h0 c'))
    (prod_le_one₀ (fun e _ => h0 e) fun e _ => h1 e)
variable {S: ι → Finset ℕ} {w: ι → ℕ → ℝ}
theorem sum_piFinset_prod_eq_one (hw: ∀ e, ∑ y ∈ S e, w e y = 1) :
    ∑ z ∈ Fintype.piFinset S, ∏ e, w e (z e) = 1 := by
  rw [← prod_univ_sum, prod_eq_one fun e _ => hw e]
theorem sum_piFinset_prod_ite (T: ι → ℕ → Prop) [∀ e, DecidablePred (T e)] :
    ∑ z ∈ Fintype.piFinset S, ∏ e, (if T e (z e) then w e (z e) else 0) =
      ∏ e, ∑ y ∈ S e, if T e y then w e y else 0 :=
  (prod_univ_sum S fun e y => if T e y then w e y else 0).symm
omit [Fintype ι] [DecidableEq ι] in
theorem sum_ite_mem_Icc (hw0: ∀ e, ∀ y ∈ S e, 0 ≤ w e y) (hw: ∀ e, ∑ y ∈ S e, w e y = 1)
    (T : ι → ℕ → Prop) [∀ e, DecidablePred (T e)] (e : ι) :
    0 ≤ ∑ y ∈ S e, (if T e y then w e y else 0) ∧
      ∑ y ∈ S e, (if T e y then w e y else 0) ≤ 1 := by
  refine ⟨sum_nonneg fun y hy => ?_, (hw e).symm ▸ sum_le_sum fun y hy => ?_⟩
  · split_ifs
    · exact hw0 e y hy
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hw0 e y hy
theorem sum_piFinset_ite_eq_le (hw0: ∀ e, ∀ y ∈ S e, 0 ≤ w e y)
    (hw : ∀ e, ∑ y ∈ S e, w e y = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ e, ∀ y ∈ S e, w e y ≤ ε)
    (c : ι) (v : ℕ) :
    ∑ z ∈ Fintype.piFinset S, (if z c = v then ∏ e, w e (z e) else 0) ≤ ε := by
  have hterm : ∀ z : ι → ℕ, (if z c = v then ∏ e, w e (z e) else 0) =
      ∏ e, (if (e = c → z e = v) then w e (z e) else 0) := by
    intro z
    by_cases hz : z c = v
    · rw [ite_eq_left hz]
      refine prod_congr rfl fun e _ => (ite_eq_left ?_).symm
      rintro rfl
      exact hz
    · rw [ite_eq_right hz]
      exact (prod_eq_zero (mem_univ c) (ite_eq_right fun h => hz (h rfl))).symm
  simp_rw [hterm]
  refine (sum_piFinset_prod_ite (S := S) (w := w) (fun e y => e = c → y = v)).trans_le ?_
  have hI := sum_ite_mem_Icc hw0 hw (fun e y => e = c → y = v)
  refine (prod_le_of_mem_of_le_one (fun e => (hI e).1) (fun e => (hI e).2) c).trans ?_
  simp only [forall_const]
  rw [sum_ite_eq']
  split_ifs with hv
  · exact hε c v hv
  · exact hε0
theorem sum_piFinset_ite_eq_eq_le (hw0: ∀ e, ∀ y ∈ S e, 0 ≤ w e y)
    (hw : ∀ e, ∑ y ∈ S e, w e y = 1) {ε : ℝ} (hε : ∀ e, ∀ y ∈ S e, w e y ≤ ε)
    {c c' : ι} (hcc : c ≠ c') :
    ∑ z ∈ Fintype.piFinset S, (if z c = z c' then ∏ e, w e (z e) else 0) ≤ ε := by
  have hsplit : ∀ z ∈ Fintype.piFinset S, (if z c = z c' then ∏ e, w e (z e) else 0) =
      ∑ v ∈ S c, ∏ e, (if ((e = c ∨ e = c') → z e = v) then w e (z e) else 0) := by
    intro z hz
    have hzc : z c ∈ S c := Fintype.mem_piFinset.1 hz c
    have hterm : ∀ v, ∏ e, (if ((e = c ∨ e = c') → z e = v) then w e (z e) else 0) =
        if v = z c then (if z c = z c' then ∏ e, w e (z e) else 0) else 0 := by
      intro v
      by_cases hv : v = z c
      · subst hv
        by_cases hzz : z c = z c'
        · rw [ite_eq_left rfl, ite_eq_left hzz]
          refine prod_congr rfl fun e _ => ite_eq_left ?_
          rintro (rfl | rfl)
          · rfl
          · exact hzz.symm
        · rw [ite_eq_left rfl, ite_eq_right hzz]
          exact prod_eq_zero (mem_univ c')
            (ite_eq_right fun h => hzz (h (Or.inr rfl)).symm)
      · rw [ite_eq_right hv]
        exact prod_eq_zero (mem_univ c) (ite_eq_right fun h => hv (h (Or.inl rfl)).symm)
    simp_rw [hterm]
    rw [sum_ite_eq' (S c) (z c), ite_eq_left hzc]
  rw [sum_congr rfl hsplit, sum_comm]
  calc ∑ v ∈ S c, ∑ z ∈ Fintype.piFinset S,
        ∏ e, (if ((e = c ∨ e = c') → z e = v) then w e (z e) else 0)
      ≤ ∑ v ∈ S c, w c v * ε := by
        refine sum_le_sum fun v hv => ?_
        refine (sum_piFinset_prod_ite (S := S) (w := w)
          (fun e y => (e = c ∨ e = c') → y = v)).trans_le ?_
        have hI := sum_ite_mem_Icc hw0 hw (fun e y => (e = c ∨ e = c') → y = v)
        refine (prod_le_mul_of_le_one (fun e => (hI e).1) (fun e => (hI e).2) hcc).trans ?_
        simp only [true_or, or_true, forall_const]
        rw [sum_ite_eq' (S c), ite_eq_left hv]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 c v hv)
        rw [sum_ite_eq']
        split_ifs with hv'
        · exact hε c' v hv'
        · exact (hw0 c v hv).trans (hε c v hv)
    _ = ε := by rw [← sum_mul, hw c, one_mul]
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
noncomputable def labelWeight (x : ℝ) (d : Data K) (p : Fin K → ℕ) : ℝ :=
  ∏ i, 1 / ((p i : ℝ) * harmonicMass (band x (d.a i)))
theorem sum_one_div_mul_harmonicMass {S: Finset ℕ} (hS: 0 < harmonicMass S) :
    ∑ y ∈ S, 1 / ((y : ℝ) * harmonicMass S) = 1 := by
  calc ∑ y ∈ S, 1 / ((y : ℝ) * harmonicMass S) = ∑ y ∈ S, 1 / (y : ℝ) * (harmonicMass S)⁻¹ :=
        sum_congr rfl fun y _ => by ring
    _ = harmonicMass S * (harmonicMass S)⁻¹ := by rw [← sum_mul]; rfl
    _ = 1 := mul_inv_cancel₀ hS.ne'
theorem one_div_mul_harmonicMass_nonneg {S: Finset ℕ} (hS: 0 < harmonicMass S) (y: ℕ) :
    0 ≤ 1 / ((y : ℝ) * harmonicMass S) := by
  positivity
theorem sum_labelWeight {x: ℝ} {d: Data K} (hV: ∀ i, 0 < harmonicMass (band x (d.a i))) :
    ∑ p ∈ d.labels x, labelWeight x d p = 1 := by
  unfold labelWeight Data.labels
  exact sum_piFinset_prod_eq_one fun i => sum_one_div_mul_harmonicMass (hV i)
theorem sum_padWeight {x: ℝ} {d: Data K} (hV: ∀ i, 0 < harmonicMass (band x (d.a i)))
    (J : ℕ) : ∑ z ∈ padSet x d J, padWeight x d z = 1 := by
  have h := sum_piFinset_prod_eq_one (S := fun c : Fin K × Fin J => band x (d.a c.1))
    (w := fun c y => 1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))))
    fun c => sum_one_div_mul_harmonicMass (hV c.1)
  exact h
open scoped Classical in
theorem sum_labelWeight_shared_le {x: ℝ} {d: Data K}
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x (d.a i), 1 / ((y : ℝ) * harmonicMass (band x (d.a i))) ≤ ε) :
    ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
        (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p') ≤ K ^ 2 * ε := by
  have hw0 : ∀ p, 0 ≤ labelWeight x d p := fun p =>
    prod_nonneg fun i _ => one_div_mul_harmonicMass_nonneg (hV i) _
  have hind : ∀ p p' : Fin K → ℕ,
      (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p') ≤
        ∑ i, ∑ i', labelWeight x d p *
          (if p' i' = p i then labelWeight x d p' else 0) := by
    intro p p'
    split_ifs with hU
    · exact sum_nonneg fun i _ => sum_nonneg fun i' _ =>
        mul_nonneg (hw0 p) (by split_ifs <;> simp [hw0])
    · unfold Unshared at hU
      push Not at hU
      obtain ⟨i, i', hii⟩ := hU
      refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun i' _ =>
        mul_nonneg (hw0 p) (by split_ifs <;> simp [hw0])) (mem_univ i))
      refine le_trans ?_ (single_le_sum (f := fun i' => labelWeight x d p *
        (if p' i' = p i then labelWeight x d p' else 0)) (fun i' _ =>
          mul_nonneg (hw0 p) (by split_ifs <;> simp [hw0])) (mem_univ i'))
      rw [ite_eq_left hii.symm]
  calc ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
        (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p')
      ≤ ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x, ∑ i, ∑ i', labelWeight x d p *
          (if p' i' = p i then labelWeight x d p' else 0) :=
        sum_le_sum fun p _ => sum_le_sum fun p' _ => hind p p'
    _ = ∑ p ∈ d.labels x, labelWeight x d p * ∑ i, ∑ i',
          ∑ p' ∈ d.labels x, (if p' i' = p i then labelWeight x d p' else 0) := by
        refine sum_congr rfl fun p _ => ?_
        simp only [mul_sum]
        exact (sum_sum_sum_comm _ _ _ _).symm
    _ ≤ ∑ p ∈ d.labels x, labelWeight x d p * ∑ _i : Fin K, ∑ _i' : Fin K, ε := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          sum_le_sum fun i' _ => ?_) (hw0 p)
        exact sum_piFinset_ite_eq_le (fun i y _ => one_div_mul_harmonicMass_nonneg (hV i) y)
          (fun i => sum_one_div_mul_harmonicMass (hV i)) hε0 hε i' (p i)
    _ = K ^ 2 * ε := by
        rw [← sum_mul, sum_labelWeight hV, one_mul]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
open scoped Classical in
theorem sum_padWeight_bad_le {x: ℝ} {d: Data K}
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x (d.a i), 1 / ((y : ℝ) * harmonicMass (band x (d.a i))) ≤ ε)
    (J : ℕ) (p p' : Fin K → ℕ) :
    ∑ z ∈ padSet x d J, (if GoodPads p p' z then 0 else padWeight x d z) ≤
      ((K * J : ℕ) ^ 2 + 2 * (K * J : ℕ)) * ε := by
  set μ := padWeight x d (J := J)
  have hw0 : ∀ z, 0 ≤ μ z := fun z =>
    prod_nonneg fun c _ => one_div_mul_harmonicMass_nonneg (hV c.1) _
  have hite : ∀ (P : Prop) [Decidable P] (z : Fin K × Fin J → ℕ), 0 ≤ if P then μ z else 0 :=
    fun P _ z => by split_ifs <;> simp [hw0]
  have hind : ∀ z, (if GoodPads p p' z then 0 else μ z) ≤
      ∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) +
        ∑ c, (if z c = p c.1 then μ z else 0) + ∑ c, (if z c = p' c.1 then μ z else 0) := by
    intro z
    have h₁ : 0 ≤ ∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) :=
      sum_nonneg fun c _ => sum_nonneg fun c' _ => by split_ifs <;> simp [hw0]
    have h₂ : 0 ≤ ∑ c, (if z c = p c.1 then μ z else 0) := sum_nonneg fun c _ => hite _ z
    have h₃ : 0 ≤ ∑ c, (if z c = p' c.1 then μ z else 0) := sum_nonneg fun c _ => hite _ z
    split_ifs with hG
    · linarith
    · unfold GoodPads at hG
      rw [not_and_or] at hG
      rcases hG with hinj | hlab
      · obtain ⟨c, c', hzz, hcc⟩ : ∃ c c', z c = z c' ∧ c ≠ c' := by
          by_contra hno
          push Not at hno
          exact hinj fun c c' h => hno c c' h
        have : μ z ≤ ∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) := by
          refine le_trans ?_ (single_le_sum (fun c _ => sum_nonneg fun c' _ => by
            split_ifs <;> simp [hw0]) (mem_univ c))
          refine le_trans ?_ (single_le_sum (f := fun c' => if c ≠ c' then
            (if z c = z c' then μ z else 0) else 0) (fun c' _ => by
              split_ifs <;> simp [hw0]) (mem_univ c'))
          rw [ite_eq_left hcc, ite_eq_left hzz]
        linarith
      · push Not at hlab
        obtain ⟨c, hc⟩ := hlab
        by_cases hcp : z c = p c.1
        · have : μ z ≤ ∑ c, (if z c = p c.1 then μ z else 0) := by
            refine le_trans ?_ (single_le_sum (f := fun c => if z c = p c.1 then μ z else 0)
              (fun c _ => hite _ z) (mem_univ c))
            rw [ite_eq_left hcp]
          linarith
        · have : μ z ≤ ∑ c, (if z c = p' c.1 then μ z else 0) := by
            refine le_trans ?_ (single_le_sum (f := fun c => if z c = p' c.1 then μ z else 0)
              (fun c _ => hite _ z) (mem_univ c))
            rw [ite_eq_left (hc hcp)]
          linarith
  have hw0' : ∀ (c : Fin K × Fin J), ∀ y ∈ band x (d.a c.1),
      0 ≤ 1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))) :=
    fun c y _ => one_div_mul_harmonicMass_nonneg (hV c.1) y
  have hw1 : ∀ c : Fin K × Fin J, ∑ y ∈ band x (d.a c.1),
      1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))) = 1 :=
    fun c => sum_one_div_mul_harmonicMass (hV c.1)
  have hεc : ∀ (c : Fin K × Fin J), ∀ y ∈ band x (d.a c.1),
      1 / ((y : ℝ) * harmonicMass (band x (d.a c.1))) ≤ ε := fun c => hε c.1
  calc ∑ z ∈ padSet x d J, (if GoodPads p p' z then 0 else μ z)
      ≤ ∑ z ∈ padSet x d J,
          (∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) +
            ∑ c, (if z c = p c.1 then μ z else 0) + ∑ c, (if z c = p' c.1 then μ z else 0)) :=
        sum_le_sum fun z _ => hind z
    _ = ∑ c, ∑ c', (if c ≠ c' then ∑ z ∈ padSet x d J, (if z c = z c' then μ z else 0)
            else 0) +
          ∑ c, ∑ z ∈ padSet x d J, (if z c = p c.1 then μ z else 0) +
          ∑ c, ∑ z ∈ padSet x d J, (if z c = p' c.1 then μ z else 0) := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (s := padSet x d J),
          sum_comm (s := padSet x d J)]
        congr 2
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c' _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ _c : Fin K × Fin J, ∑ _c' : Fin K × Fin J, ε + ∑ _c : Fin K × Fin J, ε +
          ∑ _c : Fin K × Fin J, ε := by
        gcongr with c _ c' _ c _ c _
        · split_ifs with hcc
          · exact sum_piFinset_ite_eq_eq_le hw0' hw1 hεc hcc
          · exact hε0
        · exact sum_piFinset_ite_eq_le hw0' hw1 hε0 hεc c (p c.1)
        · exact sum_piFinset_ite_eq_le hw0' hw1 hε0 hεc c (p' c.1)
    _ = ((K * J : ℕ) ^ 2 + 2 * (K * J : ℕ)) * ε := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem coprime_prod_of_unshared {x: ℝ} {d: Data K} {p p' : Fin K → ℕ}
    (hp : p ∈ d.labels x) (hp' : p' ∈ d.labels x) (hU : Unshared p p') :
    Nat.Coprime (∏ i, p i) (∏ i, p' i) :=
  Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun i' _ =>
    (Nat.coprime_primes (mem_filter.1 (mem_band_of_mem_labels hp i)).2
      (mem_filter.1 (mem_band_of_mem_labels hp' i')).2).2 (hU i i')
open scoped Classical in
theorem ite_exists_eq {a b m n r s: ℕ} (hab: Nat.Coprime a b) (ha: 0 < a) {Y: ℝ}
    (hY : 0 < Y) (ha4 : (a : ℝ) < 4 * Y) (hb4 : (b : ℝ) < 4 * Y) (hmn : 2 ≤ m * n)
    (hrs : 2 ≤ r * s) :
    (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then (1 : ℂ) else 0) =
      ((plateau (((b * m * n - a * r * s : ℤ) : ℝ) / Y) : ℝ) : ℂ) *
        (if (b * m * n - a * r * s : ℤ) = (b : ℤ) - a then 1 else 0) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m * n by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r * s by omega)
  have ht : (b * m * n - a * r * s : ℤ) = b * u - a * v + b - a := by
    have hu' : ((m * n : ℕ) : ℤ) = 1 + u := by exact_mod_cast hu
    have hv' : ((r * s : ℕ) : ℤ) = 1 + v := by exact_mod_cast hv
    push_cast at hu' hv'
    linear_combination (b : ℤ) * hu' - (a : ℤ) * hv'
  have hiff : (∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h) ↔
      (b * m * n - a * r * s : ℤ) = (b : ℤ) - a := by
    rw [ht, hu, hv, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨h, -, rfl, rfl⟩
      push_cast
      ring
    · intro heq
      have hbu : b * u = a * v := by
        have : (b * u : ℤ) = a * v := by linarith
        exact_mod_cast this
      obtain ⟨h, rfl⟩ : a ∣ u := hab.dvd_of_dvd_mul_left ⟨v, hbu⟩
      refine ⟨h, ?_, rfl, ?_⟩
      · rcases Nat.eq_zero_or_pos h with rfl | h1
        · omega
        · exact h1
      · have : a * (b * h) = a * v := by rw [← hbu]; ring
        exact (Nat.eq_of_mul_eq_mul_left ha this).symm
  by_cases heq : (b * m * n - a * r * s : ℤ) = (b : ℤ) - a
  · rw [ite_eq_left (hiff.2 heq), ite_eq_left heq, mul_one, heq]
    have hψ : plateau ((((b : ℤ) - a : ℤ) : ℝ) / Y) = 1 := by
      unfold plateau
      refine smoothTransition.one_of_one_le ?_
      have : |(((b : ℤ) - a : ℤ) : ℝ) / Y| ≤ 4 := by
        rw [abs_div, abs_of_pos hY, div_le_iff₀ hY, abs_le]
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
      linarith
    rw [hψ, Complex.ofReal_one]
  · rw [ite_eq_right (fun h => heq (hiff.1 h)), ite_eq_right heq, mul_zero]
open scoped Classical in
theorem liftError_eq_pairError (A₀: ℝ) {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) (hHm : 2 ≤ d.Hm) (hHn : 1 ≤ d.Hn) {Y : ℝ}
    (hY : 0 < Y) {p p' : Fin K → ℕ} (hp : p ∈ d.labels x) (hp' : p' ∈ d.labels x)
    (hU : Unshared p p') (ha4 : ((∏ i, p i : ℕ) : ℝ) < 4 * Y)
    (hb4 : ((∏ i, p' i : ℕ) : ℝ) < 4 * Y) :
    liftError A₀ x d Y p p' = pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) := by
  have hab := coprime_prod_of_unshared hp hp' hU
  have ha : 0 < ∏ i, p i := prod_pos fun i _ => (mem_filter.1 (mem_band_of_mem_labels hp i)).2.pos
  have hmn : ∀ m n : ℕ, d.α m ≠ 0 → d.β n ≠ 0 → 2 ≤ m * n := by
    intro m n hm hn
    have h₁ : (2 : ℝ) ≤ m := hHm.trans (hd.α_supp m hm).1
    have h₂ : (1 : ℝ) ≤ n := hHn.trans (hd.β_supp n hn).1
    have : (2 : ℝ) ≤ m * n := by nlinarith
    exact_mod_cast this
  unfold liftError pairError
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => ?_
  by_cases hc : d.α m * star (d.α r) * d.β n * star (d.β s) = 0
  · rw [hc, zero_mul, zero_mul, mul_zero]
  have hm : d.α m ≠ 0 := fun h => hc (by rw [h]; ring)
  have hr : d.α r ≠ 0 := fun h => hc (by rw [h]; simp)
  have hn : d.β n ≠ 0 := fun h => hc (by rw [h]; ring)
  have hs : d.β s ≠ 0 := fun h => hc (by rw [h]; simp)
  rw [ite_exists_eq hab ha hY ha4 hb4 (hmn m n hm hn) (hmn r s hr hs), majorWeight]
  unfold liftDet
  push_cast
  ring
theorem labelWeight_eq (x: ℝ) (d: Data K) (p: Fin K → ℕ) :
    labelWeight x d p = ((∏ i, p i : ℕ) : ℝ)⁻¹ * (d.bandMass x)⁻¹ := by
  simp [labelWeight, Data.bandMass, prod_mul_distrib, prod_inv_distrib]
  ring
theorem dyadicBump_le_div {Y: ℝ} (hY: 0 < Y) (b: ℕ) :
    dyadicBump (b / Y) ≤ 4 * Y / b := by
  by_cases hη : dyadicBump (b / Y) = 0
  · rw [hη]
    positivity
  obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hη
  have hb : (0 : ℝ) < b := by
    by_contra hb
    rw [show (b : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) b], zero_div] at h₁
    linarith
  rw [div_lt_iff₀ hY] at h₂
  rw [le_div_iff₀ hb]
  linarith [dyadicBump_le_one (b / Y), mul_le_mul_of_nonneg_right (dyadicBump_le_one (b / Y))
    hb.le]
theorem mul_dyadicBump_le {x: ℝ} {d: Data K} (hV: 0 < d.bandMass x) {Y: ℝ} (hY: 0 < Y)
    (p p' : Fin K → ℕ) :
    (d.bandMass x)⁻¹ ^ 2 * (dyadicBump ((∏ i, p i : ℕ) / Y) *
        dyadicBump ((∏ i, p' i : ℕ) / Y)) ≤
      16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') := by
  rw [labelWeight_eq, labelWeight_eq]
  have h₁ := dyadicBump_le_div hY (∏ i, p i)
  have h₂ := dyadicBump_le_div hY (∏ i, p' i)
  calc (d.bandMass x)⁻¹ ^ 2 * (dyadicBump ((∏ i, p i : ℕ) / Y) *
        dyadicBump ((∏ i, p' i : ℕ) / Y))
      ≤ (d.bandMass x)⁻¹ ^ 2 * (4 * Y / (∏ i, p i : ℕ) * (4 * Y / (∏ i, p' i : ℕ))) := by
        gcongr
        exact dyadicBump_nonneg _
    _ = _ := by ring
open scoped Classical in
theorem norm_square_decomposition_le (q A₀: ℝ) {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 2 ≤ d.Hm) (hHn : 1 ≤ d.Hn) (hV : ∀ i, 0 < harmonicMass (band x (d.a i)))
    {Y : ℝ} (hY : 1 ≤ Y) (hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x)
    {N : ℕ} (hN : ∀ z ∈ padSet x d (padCount x), ∏ c, z c < 2 ^ (N + 1)) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x (d.a i), 1 / ((y : ℝ) * harmonicMass (band x (d.a i))) ≤ ε)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x, Y < (∏ i, p i : ℕ) → Y < (∏ i, p' i : ℕ) →
      ((∏ i, p i : ℕ) : ℝ) < 4 * Y → ((∏ i, p' i : ℕ) : ℝ) < 4 * Y →
      ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ ≤ B) :
    ‖cauchySquare x d Y - majorSquare A₀ x d Y -
        ∑ k ∈ range (N + 1), ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k)‖ ≤
      16 * Y ^ 2 * B * ((K : ℝ) ^ 2 + (((K * padCount x : ℕ) : ℝ) ^ 2 +
        2 * (K * padCount x : ℕ))) * ε := by
  have hV' : 0 < d.bandMass x := prod_pos fun i _ => hV i
  have hY0 : 0 < Y := by linarith
  set c : ℝ := ((K * padCount x : ℕ) : ℝ) ^ 2 + 2 * (K * padCount x : ℕ)
  set bad : (Fin K → ℕ) → (Fin K → ℕ) → ℝ := fun p p' =>
    ∑ z ∈ padSet x d (padCount x), if GoodPads p p' z then 0 else padWeight x d z
  have hw0 : ∀ p, 0 ≤ labelWeight x d p := fun p =>
    prod_nonneg fun i _ => one_div_mul_harmonicMass_nonneg (hV i) _
  have hμ0 : ∀ z : Fin K × Fin (padCount x) → ℕ, 0 ≤ padWeight x d z := fun z =>
    prod_nonneg fun c _ => one_div_mul_harmonicMass_nonneg (hV c.1) _
  have hbad0 : ∀ p p', 0 ≤ bad p p' := fun p p' =>
    sum_nonneg fun z _ => by split_ifs <;> simp [hμ0]
  have hgood : ∀ p p', ∑ z ∈ padSet x d (padCount x),
      (if GoodPads p p' z then padWeight x d z else 0) = 1 - bad p p' := by
    intro p p'
    rw [← sum_padWeight hV (padCount x), eq_sub_iff_add_eq, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  have key : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x,
      (d.bandMass x)⁻¹ ^ 2 * ‖((dyadicBump ((∏ i, p i : ℕ) / Y) *
          dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) *
          pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) -
        (if Unshared p p' then
          ((dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) *
            ∑ z ∈ padSet x d (padCount x),
              if GoodPads p p' z then (padWeight x d z : ℂ) * liftError A₀ x d Y p p' else 0
        else 0)‖ ≤
      16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') *
        (bad p p' + if Unshared p p' then 0 else 1) := by
    intro p hp p' hp'
    set η := dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y)
    have hη0 : 0 ≤ η := mul_nonneg (dyadicBump_nonneg _) (dyadicBump_nonneg _)
    have hR0 : 0 ≤ 16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') *
        (bad p p' + if Unshared p p' then 0 else 1) := by
      have := hbad0 p p'
      have : (0 : ℝ) ≤ if Unshared p p' then 0 else 1 := by split_ifs <;> norm_num
      have := hw0 p
      have := hw0 p'
      positivity
    by_cases hη : η = 0
    · simp only [hη, Complex.ofReal_zero, zero_mul, ite_self, sub_zero, norm_zero, mul_zero]
      exact hR0
    have hab : ∀ {b : ℕ}, dyadicBump (b / Y) ≠ 0 → Y < b ∧ (b : ℝ) < 4 * Y := by
      intro b hb
      obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hb
      rw [one_lt_div hY0] at h₁
      rw [div_lt_iff₀ hY0] at h₂
      exact ⟨h₁, h₂⟩
    have hpY := hab (left_ne_zero_of_mul hη)
    have hp'Y := hab (right_ne_zero_of_mul hη)
    have hE := hB p hp p' hp' hpY.1 hp'Y.1 hpY.2 hp'Y.2
    have hVη := mul_dyadicBump_le hV' hY0 p p'
    by_cases hU : Unshared p p'
    ·
      rw [show (if Unshared p p' then (0 : ℝ) else 1) = 0 from ite_eq_left hU, add_zero]
      rw [ite_eq_left hU, liftError_eq_pairError A₀ hd hHm hHn hY0 hp hp' hU hpY.2 hp'Y.2]
      have hsum : ∑ z ∈ padSet x d (padCount x), (if GoodPads p p' z then
          (padWeight x d z : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) else 0) =
          ((1 - bad p p' : ℝ) : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) := by
        rw [← hgood, Complex.ofReal_sum, sum_mul]
        exact sum_congr rfl fun z _ => by split_ifs <;> simp
      rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, ← sub_mul, ← Complex.ofReal_sub,
        show η - η * (1 - bad p p') = η * bad p p' by ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη0 (hbad0 p p'))]
      calc (d.bandMass x)⁻¹ ^ 2 * (η * bad p p' *
            ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖)
          = ((d.bandMass x)⁻¹ ^ 2 * η) * bad p p' *
              ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ := by ring
        _ ≤ (16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p')) * bad p p' * B := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hVη (hbad0 p p')) hE (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (hw0 p) (hw0 p')))
                (hbad0 p p'))
        _ = _ := by ring
    ·
      rw [show (if Unshared p p' then (0 : ℝ) else 1) = 1 from ite_eq_right hU]
      rw [ite_eq_right hU, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hη0]
      calc (d.bandMass x)⁻¹ ^ 2 * (η * ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖)
          = ((d.bandMass x)⁻¹ ^ 2 * η) * ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ := by
            ring
        _ ≤ (16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p')) * B := by
            gcongr
            exact mul_nonneg (by positivity) (mul_nonneg (hw0 p) (hw0 p'))
        _ ≤ 16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') * (bad p p' + 1) := by
            have := hbad0 p p'
            have := hw0 p
            have := hw0 p'
            nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * Y ^ 2)
              hB0) (mul_nonneg (hw0 p) (hw0 p'))) (hbad0 p p')]
  rw [cauchySquare_sub_majorSquare, ← sum_liftTerm_eq q A₀ hd hdisj hrough (by linarith)
    (by linarith) hV' hY hYW hN, sum_liftTerm_eq_sum_labels, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (d.bandMass x)⁻¹ ^ 2 * ‖∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
        (((dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) *
          pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) -
        (if Unshared p p' then
          ((dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) *
            ∑ z ∈ padSet x d (padCount x),
              if GoodPads p p' z then (padWeight x d z : ℂ) * liftError A₀ x d Y p p' else 0
        else 0))‖
      ≤ ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x, 16 * Y ^ 2 * B *
          (labelWeight x d p * labelWeight x d p') *
          (bad p p' + if Unshared p p' then 0 else 1) := by
        refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun p _ =>
          norm_sum_le _ _)) (by positivity)).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        rw [mul_sum]
        exact sum_le_sum fun p' hp' => key p hp p' hp'
    _ = 16 * Y ^ 2 * B * (∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          labelWeight x d p * labelWeight x d p' * bad p p' +
        ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p')) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p' _ => ?_
        split_ifs <;> ring
    _ ≤ 16 * Y ^ 2 * B * (∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          labelWeight x d p * labelWeight x d p' * (c * ε) + K ^ 2 * ε) := by
        gcongr with p _ p' _
        · exact mul_nonneg (hw0 p) (hw0 p')
        · exact sum_padWeight_bad_le hV hε0 hε _ p p'
        · exact sum_labelWeight_shared_le hV hε0 hε
    _ = 16 * Y ^ 2 * B * ((K : ℝ) ^ 2 + c) * ε := by
        simp_rw [← sum_mul, ← mul_sum, sum_labelWeight hV, mul_one]
        rw [sum_labelWeight hV]
        ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Filter Finset Real
theorem eventually_le_rpow_log {c: ℝ} (hc: 0 < c) (M: ℝ) :
    ∀ᶠ x : ℝ in atTop, M ≤ Real.log x ^ c :=
  ((tendsto_rpow_atTop hc).comp Real.tendsto_log_atTop).eventually_ge_atTop M
theorem eventually_two_le_rpow :
    ∀ᶠ x : ℝ in atTop, ∀ γ : ℝ, Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → 2 ≤ x ^ γ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hL hx γ hγ
  have h₁ : (Real.log x)⁻¹ ≤ Real.log x ^ (-(1 / 100 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : 1 ≤ Real.log x * Real.log x ^ (-(1 / 100 : ℝ)) := by
    calc (1 : ℝ) = Real.log x * (Real.log x)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
      _ ≤ _ := by gcongr
  calc (2 : ℝ) ≤ Real.log x * Real.log x ^ (-(1 / 100 : ℝ)) + 1 := by linarith
    _ ≤ Real.exp (Real.log x * Real.log x ^ (-(1 / 100 : ℝ))) := Real.add_one_le_exp _
    _ = x ^ Real.log x ^ (-(1 / 100 : ℝ)) := (Real.rpow_def_of_pos (by linarith) _).symm
    _ ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx hγ
theorem eventually_five_mul_exp_le_roughLevel (K: ℕ) :
    ∀ᶠ x : ℝ in atTop,
      5 * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ)) ≤ roughLevel x := by
  filter_upwards [eventually_le_rpow_log (by norm_num : (0 : ℝ) < 1 / 25) (2 * K + 2),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  have h5 := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hsplit : Real.log x ^ (0.24 : ℝ) =
      Real.log x ^ (1 / 5 : ℝ) * Real.log x ^ (1 / 25 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hlog5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h5e : 5 * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ)) =
      Real.exp (Real.log 5 + 2 * K * Real.log x ^ (1 / 5 : ℝ)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  unfold roughLevel
  rw [h5e, hsplit]
  refine Real.exp_le_exp.2 ?_
  nlinarith
theorem eventually_rpow_mul_exp_le {CX: ℝ} (hCX: 1 ≤ CX) (K: ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ X : ℝ, x / CX ≤ X →
      (17 * X) ^ (3 / 4 : ℝ) * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ)) ≤ X := by
  filter_upwards [eventually_le_rpow_log (by norm_num : (0 : ℝ) < 4 / 5) (16 * K + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (4 * Real.log 17 + Real.log CX) + 1),
    eventually_gt_atTop CX] with x hx hL hxC X hX
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_nonneg hCX
    have := Real.log_nonneg (show (1 : ℝ) ≤ 17 by norm_num)
    linarith
  have hC0 : 0 < CX := by linarith
  have hxC0 : 0 < x / CX := div_pos (by linarith) hC0
  have hX0 : 0 < X := hxC0.trans_le hX
  have h5 := Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hLsplit : Real.log x = Real.log x ^ (1 / 5 : ℝ) * Real.log x ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hKL : 16 * K * Real.log x ^ (1 / 5 : ℝ) ≤ Real.log x := by
    have h := mul_le_mul_of_nonneg_left hx (zero_le_one.trans h5)
    calc 16 * K * Real.log x ^ (1 / 5 : ℝ)
        ≤ Real.log x ^ (1 / 5 : ℝ) * Real.log x ^ (4 / 5 : ℝ) := by nlinarith
      _ = Real.log x := hLsplit.symm
  have hquarter : 17 * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ)) ≤ X ^ (1 / 4 : ℝ) := by
    calc 17 * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ))
        = Real.exp (Real.log 17 + 2 * K * Real.log x ^ (1 / 5 : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.log (x / CX) * (1 / 4)) := by
          refine Real.exp_le_exp.2 ?_
          rw [Real.log_div (by linarith) hC0.ne']
          nlinarith
      _ = (x / CX) ^ (1 / 4 : ℝ) := (Real.rpow_def_of_pos hxC0 _).symm
      _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hxC0.le hX (by norm_num)
  have h17 : (17 : ℝ) ^ (3 / 4 : ℝ) ≤ 17 := by
    calc (17 : ℝ) ^ (3 / 4 : ℝ) ≤ 17 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 17 := Real.rpow_one 17
  have hXsplit : X = X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hX0]
    norm_num
  rw [Real.mul_rpow (by norm_num) hX0.le]
  calc 17 ^ (3 / 4 : ℝ) * X ^ (3 / 4 : ℝ) * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ))
      = 17 ^ (3 / 4 : ℝ) * (X ^ (3 / 4 : ℝ) * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ))) := by
        ring
    _ ≤ 17 * (X ^ (3 / 4 : ℝ) * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_right h17 (by positivity)
    _ = X ^ (3 / 4 : ℝ) * (17 * Real.exp (2 * K * Real.log x ^ (1 / 5 : ℝ))) := by ring
    _ ≤ X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
        gcongr
    _ = X := hXsplit.symm
theorem eventually_exp_lt_two_pow (K: ℕ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (2 * K * padCount x * Real.log x ^ (1 / 5 : ℝ)) <
        2 ^ (⌊Real.log x⌋₊ + 1) := by
  filter_upwards [eventually_le_rpow_log (by norm_num : (0 : ℝ) < 79 / 100) (4 * K + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  set L := Real.log x
  have hJ : (padCount x : ℝ) ≤ L ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hsplit : L = L ^ (21 / 100 : ℝ) * L ^ (79 / 100 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h21 : L ^ (1 / 100 : ℝ) * L ^ (1 / 5 : ℝ) = L ^ (21 / 100 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h21' := Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 21 / 100)
  have h15 : 0 ≤ L ^ (1 / 5 : ℝ) := by positivity
  have hle : 2 * K * padCount x * L ^ (1 / 5 : ℝ) ≤ L / 2 := by
    calc 2 * K * padCount x * L ^ (1 / 5 : ℝ) ≤ 2 * K * L ^ (1 / 100 : ℝ) * L ^ (1 / 5 : ℝ) := by
          gcongr
      _ = 2 * K * L ^ (21 / 100 : ℝ) := by rw [mul_assoc, h21]
      _ ≤ L ^ (21 / 100 : ℝ) * L ^ (79 / 100 : ℝ) / 2 := by
          have h := mul_le_mul_of_nonneg_left hx (zero_le_one.trans h21')
          nlinarith
      _ = L / 2 := by rw [← hsplit]
  have hlog2 : 1 / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hfl : L < (⌊L⌋₊ + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one L
  calc Real.exp (2 * K * padCount x * L ^ (1 / 5 : ℝ))
      < Real.exp ((⌊L⌋₊ + 1 : ℕ) * Real.log 2) := by
        refine Real.exp_lt_exp.2 ?_
        have : L * Real.log 2 < (⌊L⌋₊ + 1 : ℕ) * Real.log 2 :=
          mul_lt_mul_of_pos_right hfl (by linarith)
        nlinarith
    _ = 2 ^ (⌊L⌋₊ + 1) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
theorem eventually_mul_rpow_mul_exp_le {a: ℝ} (ha: 0 < a) (c E D' : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      c * Real.log x ^ E * Real.exp (-Real.log x ^ a) ≤ Real.log x ^ (-D') := by
  set s := (E + D' + 1) / a
  have hexp := (tendsto_exp_div_rpow_atTop s).comp
    ((tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop)
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop c] with x hx hL hLc
  set L := Real.log x
  have hx' : 1 < Real.exp (L ^ a) / (L ^ a) ^ s := hx
  rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ ha.ne', one_lt_div (by positivity)] at hx'
  have hL0 : 0 < L := by linarith
  have key : c * L ^ E ≤ L ^ (-D') * Real.exp (L ^ a) := by
    calc c * L ^ E ≤ L * L ^ E := mul_le_mul_of_nonneg_right hLc (by positivity)
      _ = L ^ (-D') * L ^ (E + D' + 1) := by
          rw [← Real.rpow_add hL0, show -D' + (E + D' + 1) = E + 1 by ring,
            Real.rpow_add hL0, Real.rpow_one]
          ring
      _ ≤ L ^ (-D') * Real.exp (L ^ a) := by
          gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact key
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem eventually_square_decomposition {C CX alo ahi g: ℝ} (hCX: 1 ≤ CX)
    (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (q A₀ D' : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j : ℕ,
      ‖cauchySquare x d (2 ^ j) - majorSquare A₀ x d (2 ^ j) -
          ∑ k ∈ range (⌊Real.log x⌋₊ + 1),
            ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d (2 ^ j) (2 ^ k)‖ ≤
        C₀ * d.X * 2 ^ j * Real.log x ^ (-D') := by
  set E : ℝ := 4 * C + 3 * |A₀| + 5
  set c₁ : ℝ := 200704 * ((K : ℝ) + 1) ^ 2
  refine ⟨1, ?_⟩
  filter_upwards [eventually_band_disjoint hg, eventually_not_dvd_of_isRough hahi,
    eventually_harmonicMass_band halo.le, eventually_two_le_rpow,
    eventually_five_mul_exp_le_roughLevel K, eventually_rpow_mul_exp_le hCX K,
    eventually_exp_lt_two_pow K,
    eventually_mul_rpow_mul_exp_le (show 0 < alo by linarith) c₁ E D',
    Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log (17 * CX)),
    eventually_ge_atTop CX] with x hdisj hrough hmass h2 h5W h34 hpad hdecay hL hxC d hd j
  set L := Real.log x
  set J := padCount x
  set Y : ℝ := 2 ^ j
  have hCX0 : 0 < CX := by linarith
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 17 * CX by linarith)
    linarith
  have hL0 : 0 < L := by linarith
  have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hdisj' : ∀ i i', i ≠ i' → Disjoint (band x (d.a i)) (band x (d.a i')) := by
    intro i i' hii
    rcases lt_or_gt_of_ne hii with h | h
    · exact hdisj _ _ (hd.gap i i' h)
    · exact (hdisj _ _ (hd.gap i' i h)).symm
  have hrough' : ∀ i, ∀ r ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m :=
    fun i => hrough _ (hd.window i).2
  have hV : ∀ i, 0 < harmonicMass (band x (d.a i)) := fun i => by
    linarith [(hmass _ (hd.window i).1).1]
  have hle15 : ∀ i, L ^ d.a i ≤ L ^ (1 / 5 : ℝ) := fun i =>
    Real.rpow_le_rpow_of_exponent_le hL1 ((hd.window i).2.trans hahi.le)
  have hHm : 2 ≤ d.Hm := (h2 _ hd.γ_ge).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := by linarith [(h2 _ hd.γ_ge).trans hd.Hn_ge]
  have hXge : x / CX ≤ d.X := hd.X_ge
  have hX : 1 ≤ d.X := le_trans (by rw [le_div_iff₀ hCX0]; linarith) hXge
  have hlog : 1 + Real.log (17 * d.X) ≤ 2 * L := by
    have : Real.log (17 * d.X) ≤ Real.log (17 * CX) + L := by
      rw [← Real.log_mul (by positivity) hx0.ne', mul_assoc]
      exact Real.log_le_log (by positivity) (by unfold Data.X; linarith [hd.X_le])
    linarith
  have hlab : ∀ p ∈ d.labels x,
      ((∏ i, p i : ℕ) : ℝ) ≤ Real.exp (2 * K * L ^ (1 / 5 : ℝ)) := by
    intro p hp
    rw [Nat.cast_prod]
    refine (labelProduct_bounds (mem_band_of_mem_labels hp)).2.trans (Real.exp_le_exp.2 ?_)
    have : ∑ i, L ^ d.a i ≤ ∑ _i : Fin K, L ^ (1 / 5 : ℝ) := sum_le_sum fun i _ => hle15 i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x := fun p hp hpY =>
    by linarith [hlab p hp]
  have hN : ∀ z ∈ padSet x d J, ∏ c, z c < 2 ^ (⌊L⌋₊ + 1) := by
    intro z hz
    have hzle : ((∏ c, z c : ℕ) : ℝ) ≤ Real.exp (2 * K * J * L ^ (1 / 5 : ℝ)) := by
      calc ((∏ c, z c : ℕ) : ℝ) = ∏ c, (z c : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _c : Fin K × Fin J, Real.exp (2 * L ^ (1 / 5 : ℝ)) :=
            prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) fun c _ =>
              (le_exp_of_mem_band (mem_band_of_mem_padSet hz c)).trans
                (Real.exp_le_exp.2 (by linarith [hle15 c.1]))
        _ = Real.exp (2 * K * J * L ^ (1 / 5 : ℝ)) := by
            rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
              ← Real.exp_nat_mul]
            push_cast
            ring_nf
    exact_mod_cast hzle.trans_lt hpad
  set ε := 2 * Real.exp (-L ^ alo)
  have hε0 : 0 ≤ ε := by positivity
  have hε : ∀ i, ∀ y ∈ band x (d.a i), 1 / ((y : ℝ) * harmonicMass (band x (d.a i))) ≤ ε := by
    intro i y hy
    have hy₁ : Real.exp (L ^ alo) ≤ y := (Real.exp_le_exp.2
      (Real.rpow_le_rpow_of_exponent_le hL1 (hd.window i).1)).trans (exp_le_of_mem_band hy)
    have hVi := (hmass _ (hd.window i).1).1
    have hyV : Real.exp (L ^ alo) / 2 ≤ y * harmonicMass (band x (d.a i)) := by
      have := Real.exp_pos (L ^ alo)
      nlinarith
    rw [div_le_iff₀ (by linarith [Real.exp_pos (L ^ alo)])]
    calc (1 : ℝ) = ε * (Real.exp (L ^ alo) / 2) := by
          simp only [ε, Real.exp_neg]
          field_simp
      _ ≤ ε * (y * harmonicMass (band x (d.a i))) := by gcongr
  have hα : ∀ m, ‖d.α m‖ ≤ L ^ C := fun m => by
    by_cases h : d.α m = 0
    · rw [h, norm_zero]; positivity
    · exact (hd.α_supp m h).2.2.2
  have hβ : ∀ n, ‖d.β n‖ ≤ L ^ C := fun n => by
    by_cases h : d.β n = 0
    · rw [h, norm_zero]; positivity
    · exact (hd.β_supp n h).2.2.2
  set B := d.X / Y * L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x, Y < (∏ i, p i : ℕ) →
      Y < (∏ i, p' i : ℕ) → ((∏ i, p i : ℕ) : ℝ) < 4 * Y → ((∏ i, p' i : ℕ) : ℝ) < 4 * Y →
      ‖pairError A₀ x d Y (∏ i, p i) (∏ i, p' i)‖ ≤ B := by
    intro p hp p' _ hpY hp'Y hpY4 hp'Y4
    have h34' : (17 * d.X) ^ (3 / 4 : ℝ) ≤ d.X / Y := by
      rw [le_div_iff₀ hY0]
      have := h34 d.X hXge
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ 17 * d.X by linarith) (3 / 4 : ℝ)
      nlinarith [hlab p hp]
    exact norm_pairError_le_of A₀ hL1 hα hβ (by linarith) hHn hX hlog hY0 h34' hpY hp'Y hpY4
      hp'Y4
  refine (norm_square_decomposition_le q A₀ hd hdisj' hrough' hHm hHn hV hY hYW hN hε0 hε hB0
    hB).trans ?_
  have hJ : (J : ℝ) ≤ L := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc L ^ (1 / 100 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hA : 160 + 1408 * L ^ (3 * A₀) ≤ 1568 * L ^ (3 * |A₀|) := by
    have h₁ : L ^ (3 * A₀) ≤ L ^ (3 * |A₀|) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self A₀])
    have h₂ : 1 ≤ L ^ (3 * |A₀|) := Real.one_le_rpow hL1 (by positivity)
    linarith
  have hKJ : (K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ)) ≤
      4 * ((K : ℝ) + 1) ^ 2 * L ^ 2 := by
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hKL : (K : ℝ) * J ≤ (K + 1) * L := mul_le_mul (by linarith) hJ hJ0 (by linarith)
    have hKL' : (K : ℝ) ≤ (K + 1) * L := by nlinarith
    have hKJ0 : (0 : ℝ) ≤ K * J := mul_nonneg hK0 hJ0
    nlinarith [mul_le_mul hKL hKL hKJ0 (by positivity), mul_le_mul hKL' hKL' hK0 (by positivity),
      mul_le_mul hKL' (le_refl ((K + 1 : ℝ) * L)) (by positivity) (by positivity)]
  have hLE : L ^ E = L ^ (4 * C) * L ^ 3 * L ^ (3 * |A₀|) * L ^ 2 := by
    rw [show E = 4 * C + 3 + 3 * |A₀| + 2 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_add hL0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hbr : 16 * (L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))) *
      ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε ≤ L ^ (-D') := by
    refine le_trans ?_ hdecay
    rw [hLE]
    have hL4 : 0 ≤ L ^ (4 * C) * L ^ 3 := by positivity
    have hexp : 0 ≤ Real.exp (-L ^ alo) := (Real.exp_pos _).le
    calc 16 * (L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))) *
          ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε
        ≤ 16 * (L ^ (4 * C) * L ^ 3 * (1568 * L ^ (3 * |A₀|))) *
          (4 * ((K : ℝ) + 1) ^ 2 * L ^ 2) * ε := by
          gcongr
      _ = c₁ * (L ^ (4 * C) * L ^ 3 * L ^ (3 * |A₀|) * L ^ 2) * Real.exp (-L ^ alo) := by
          simp only [c₁, ε]
          ring
  calc 16 * Y ^ 2 * B * ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε
      = d.X * Y * (16 * (L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀))) *
          ((K : ℝ) ^ 2 + (((K * J : ℕ) : ℝ) ^ 2 + 2 * (K * J : ℕ))) * ε) := by
        simp only [B]
        field_simp
    _ ≤ d.X * Y * L ^ (-D') := by
        gcongr
    _ = 1 * d.X * 2 ^ j * L ^ (-D') := by ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Filter Finset Real MeasureTheory
variable {K: ℕ}
theorem sum_freshWeight {x: ℝ} {d: Data K} (I: Finset (Fin K))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) :
    ∑ T ∈ freshDraws x d I, freshWeight x d I T = 1 := by
  unfold freshDraws freshWeight
  simp_rw [prod_filter]
  have h := prod_univ_sum (fun i => if i ∈ I then {1} else band x (d.a i))
    fun i (q : ℕ) => if i ∉ I then 1 / ((q : ℝ) * harmonicMass (band x (d.a i))) else 1
  beta_reduce at h
  rw [← h]
  refine prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [hi]
  · simp only [hi, ite_false, not_false_eq_true, ite_true]
    rw [sum_congr rfl fun (q : ℕ) _ => (div_div (1 : ℝ) (q : ℝ) _).symm, ← sum_div]
    exact div_self (hV i).ne'
theorem freshWeight_nonneg {x: ℝ} {d: Data K} (I: Finset (Fin K))
    (hV : ∀ i, 0 < harmonicMass (band x (d.a i))) (T : Fin K → ℕ) :
    0 ≤ freshWeight x d I T :=
  prod_nonneg fun i _ => div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hV i).le)
theorem card_selections_le {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) (hL : 1 ≤ Real.log x) {I : Finset (Fin K)}
    (hI : I.Nonempty) :
    ((selections x d I (I.max' hI)).card : ℝ) ≤
      Real.exp (2 * Real.log x ^ (d.a (I.max' hI) - g)) ^ K := by
  unfold selections
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ j, ((if j ∈ I.erase (I.max' hI) then band x (d.a j) else {1}).card : ℝ)
      ≤ ∏ _j : Fin K, Real.exp (2 * Real.log x ^ (d.a (I.max' hI) - g)) := by
        refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
        split_ifs with hj
        ·
          have hlt : j < I.max' hI :=
            lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
          have hgap := hd.gap _ _ hlt
          exact (card_band_le _ _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) zero_le_two))
        · rw [card_singleton, Nat.cast_one]
          exact Real.one_le_exp (by positivity)
    _ = Real.exp (2 * Real.log x ^ (d.a (I.max' hI) - g)) ^ K := by
        rw [prod_const, card_univ, Fintype.card_fin]
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
noncomputable def kloosterman (m h k : ℕ) : ℂ :=
  ∑ y ∈ (Finset.range m).filter (Nat.Coprime · m),
    Complex.exp (2 * Real.pi * Complex.I *
      (((h * y + k * ((y : ZMod m)⁻¹).val : ℕ) : ℝ) / m))
theorem add_one_le_rpow_pow {ε: ℝ} (hε: 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p a : ℕ, 2 ≤ p →
      ((a : ℝ) + 1 ≤ B * ((p : ℝ) ^ ε) ^ a) ∧
      ((2 : ℝ) ^ (1 / ε) ≤ p → (a : ℝ) + 1 ≤ ((p : ℝ) ^ ε) ^ a) := by
  set c := Real.log 2 * ε
  have hc : 0 < c := mul_pos (Real.log_pos one_lt_two) hε
  refine ⟨max 1 c⁻¹, le_max_left _ _, fun p a hp => ⟨?_, fun hP => ?_⟩⟩
  ·
    have h2 : Real.exp c ≤ (p : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (Real.log_le_log (by norm_num) (by exact_mod_cast hp)) hε.le)
    have h3 : 1 + a * c ≤ ((p : ℝ) ^ ε) ^ a := by
      calc 1 + a * c ≤ Real.exp (a * c) := by linarith [Real.add_one_le_exp (a * c)]
        _ = Real.exp c ^ a := Real.exp_nat_mul c a
        _ ≤ _ := by gcongr
    calc (a : ℝ) + 1 ≤ max 1 c⁻¹ * (1 + a * c) := by
          have h4 : 1 ≤ max 1 c⁻¹ * c := by
            calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
              _ ≤ _ := by gcongr; exact le_max_right _ _
          nlinarith [le_max_left 1 c⁻¹, (a.cast_nonneg : (0 : ℝ) ≤ a)]
      _ ≤ _ := by gcongr
  ·
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ _ := by gcongr
    calc (a : ℝ) + 1 ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ _ := by gcongr
theorem card_divisors_le_rpow {ε: ℝ} (hε: 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨B, hB, hBp⟩ := add_one_le_rpow_pow hε
  set P := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨B ^ P, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  set c : ℕ → ℝ := fun p => if p < P then B else 1
  have hfac : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      c p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [← Real.rpow_pow_comm (by positivity)]
    push_cast
    by_cases hpP : p < P
    · simpa [c, hpP] using (hBp p (n.factorization p) hp2).1
    · simp only [c, hpP, ite_false, one_mul]
      refine (hBp p _ hp2).2 ?_
      exact (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 hpP)
  have hc : ∏ p ∈ n.primeFactors, c p ≤ B ^ P := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    refine pow_le_pow_right₀ hB ((card_le_card fun p hp => ?_).trans (card_range P).le)
    exact mem_range.2 (mem_filter.1 hp).2
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
        rw [Nat.card_divisors hn0]; push_cast; rfl
    _ ≤ ∏ p ∈ n.primeFactors, c p * ((p : ℝ) ^ n.factorization p) ^ ε :=
        prod_le_prod₀ (fun _ _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε := by
        rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
        congr 2
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
        rw [Nat.prod_factorization_eq_prod_primeFactors]
        push_cast; rfl
    _ ≤ B ^ P * (n : ℝ) ^ ε := by gcongr
theorem le_totient_mul_card_divisors (n: ℕ): n ≤ n.totient * n.divisors.card := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.zero_le _
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp : ∏ p ∈ n.primeFactors, p ≤ n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.card_divisors hn, ← prod_mul_distrib]
    refine prod_le_prod fun p hp => ?_
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have ha : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
      (by rwa [Nat.support_factorization]))
    calc p ≤ 2 * (p - 1) := by omega
      _ ≤ (n.factorization p + 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
  exact Nat.mul_le_mul_left _ hp
section Residues
variable {m: ℕ} [NeZero m]
theorem natCast_mul_eq_zero_iff (n: ℕ) (C: ZMod m) :
    (n : ZMod m) * C = 0 ↔ m ∣ n * C.val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem card_filter_dvd_val_le {d: ℕ} (hd: d ∣ m) :
    #{A : ZMod m | d ∣ A.val} ≤ m / d := by
  calc #{A : ZMod m | d ∣ A.val}
      ≤ #((range (m / d)).image fun j => ((d * j : ℕ) : ZMod m)) := by
        refine card_le_card fun A hA => ?_
        obtain ⟨j, hj⟩ := (mem_filter.1 hA).2
        refine mem_image.2 ⟨j, mem_range.2 ?_, by rw [← hj, ZMod.natCast_zmod_val]⟩
        rw [Nat.lt_div_iff_mul_lt' hd, ← hj]
        exact ZMod.val_lt A
    _ ≤ m / d := card_image_le.trans (card_range _).le
theorem card_filter_natCast_mul_eq_zero_le (n: ℕ) :
    #{C : ZMod m | (n : ZMod m) * C = 0} ≤ Nat.gcd n m := by
  have hm := NeZero.ne m
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm)
  have hgm : m / Nat.gcd n m ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n m)
  calc #{C : ZMod m | (n : ZMod m) * C = 0}
      ≤ #{C : ZMod m | m / Nat.gcd n m ∣ C.val} := by
        refine card_le_card fun C hC => mem_filter.2 ⟨mem_univ _, ?_⟩
        have h := (natCast_mul_eq_zero_iff n C).1 (mem_filter.1 hC).2
        refine (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left ?_
        obtain ⟨t, ht⟩ := h
        refine ⟨t, Nat.eq_of_mul_eq_mul_left hg ?_⟩
        rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left n m), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right n m), ht]
    _ ≤ m / (m / Nat.gcd n m) := card_filter_dvd_val_le hgm
    _ = Nat.gcd n m := Nat.div_div_self (Nat.gcd_dvd_right n m) hm
theorem sum_gcd_val_le: ∑ A: ZMod m, Nat.gcd A.val m ≤ m * m.divisors.card := by
  calc ∑ A : ZMod m, Nat.gcd A.val m
      ≤ ∑ A : ZMod m, ∑ d ∈ m.divisors, if d ∣ A.val then d else 0 := by
        refine sum_le_sum fun A _ => ?_
        have hmem : Nat.gcd A.val m ∈ m.divisors :=
          Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, NeZero.ne m⟩
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
        rw [ite_eq_left_iff.2 fun h => absurd (Nat.gcd_dvd_left _ _) h]
    _ = ∑ d ∈ m.divisors, d * #{A : ZMod m | d ∣ A.val} := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ m.divisors, d * (m / d) :=
        sum_le_sum fun d hd =>
          Nat.mul_le_mul_left _ (card_filter_dvd_val_le (Nat.dvd_of_mem_divisors hd))
    _ = m * m.divisors.card := by
        rw [sum_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), sum_const,
          smul_eq_mul, mul_comm]
theorem card_filter_mul_mul_eq_zero_le :
    #{v : ZMod m × ZMod m × ZMod m | v.1 * v.2.1 * v.2.2 = 0} ≤ (m * m.divisors.card) ^ 2 := by
  calc #{v : ZMod m × ZMod m × ZMod m | v.1 * v.2.1 * v.2.2 = 0}
      = ∑ A : ZMod m, ∑ B : ZMod m, #{C : ZMod m | A * B * C = 0} := by
        simp only [card_filter, Fintype.sum_prod_type]
    _ ≤ ∑ A : ZMod m, ∑ B : ZMod m, Nat.gcd A.val m * Nat.gcd B.val m := by
        refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
        have h := card_filter_natCast_mul_eq_zero_le (m := m) (A.val * B.val)
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
        have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
        exact h.trans (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hm)
          (Nat.gcd_pos_of_pos_right _ hm)) (Nat.gcd_mul_left_dvd_mul_gcd m _ _))
    _ = (∑ A : ZMod m, Nat.gcd A.val m) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ (m * m.divisors.card) ^ 2 := Nat.pow_le_pow_left sum_gcd_val_le 2
theorem card_filter_two_mul_eq_zero_le: #{t: ZMod m | 2 * t = 0} ≤ 2 := by
  have h := card_filter_natCast_mul_eq_zero_le (m := m) 2
  rw [Nat.cast_ofNat] at h
  exact h.trans (Nat.gcd_le_left _ two_pos)
theorem card_filter_cubic_le :
    #{x : ZMod m × ZMod m × ZMod m | (x.1 + x.2.1) * (x.2.2 - x.1) * (x.2.2 - x.2.1) = 0} ≤
      2 * (m * m.divisors.card) ^ 2 := by
  set L : ZMod m × ZMod m × ZMod m → ZMod m × ZMod m × ZMod m :=
    fun x => (x.1 + x.2.1, x.2.2 - x.1, x.2.2 - x.2.1)
  refine (card_le_mul_card_image_of_maps_to (f := L)
    (t := {v : ZMod m × ZMod m × ZMod m | v.1 * v.2.1 * v.2.2 = 0}) (fun x hx => ?_) 2
    (fun v _ => ?_)).trans (Nat.mul_le_mul_left _ card_filter_mul_mul_eq_zero_le)
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  by_cases hv : ∃ x₀, L x₀ = v
  · obtain ⟨x₀, rfl⟩ := hv
    refine (card_le_card_of_injOn (fun x => x.1 - x₀.1) (fun x hx => ?_) ?_).trans
      card_filter_two_mul_eq_zero_le
    · have h := Prod.ext_iff.1 (mem_filter.1 hx).2
      have h' := Prod.ext_iff.1 h.2
      simp only [L] at h h'
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      linear_combination h.1 + h'.2 - h'.1
    · intro x hx x' hx' hxx'
      have h := Prod.ext_iff.1 ((mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm)
      have h' := Prod.ext_iff.1 h.2
      simp only [L] at h h' hxx'
      have h1 : x.1 = x'.1 := by simpa using hxx'
      ext
      · exact h1
      · linear_combination h.1 - h1
      · linear_combination h'.1 + h1
  · simp only [not_exists] at hv
    rw [filter_false_of_mem fun x _ => hv x, card_empty]
    exact Nat.zero_le _
theorem card_filter_mul_eq_zero_and_le (h k: ℕ) :
    #{C : ZMod m | (h : ZMod m) * C = 0 ∧ (k : ZMod m) * C = 0} ≤ Nat.gcd (Nat.gcd h k) m := by
  refine le_trans (card_le_card fun C hC => mem_filter.2 ⟨mem_univ _, ?_⟩)
    (card_filter_natCast_mul_eq_zero_le (Nat.gcd h k))
  obtain ⟨hh, hk⟩ := (mem_filter.1 hC).2
  rw [natCast_mul_eq_zero_iff] at hh hk ⊢
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd hh hk
variable (m) in
noncomputable def quadCount : ℕ :=
  #{q : ((ZMod m)ˣ × (ZMod m)ˣ) × ((ZMod m)ˣ × (ZMod m)ˣ) |
    (q.1.1 : ZMod m) + q.1.2 = q.2.1 + q.2.2 ∧
      ((q.1.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ↑q.1.2⁻¹ = ↑q.2.1⁻¹ + ↑q.2.2⁻¹}
theorem quadCount_le: quadCount m ≤ 2 * (m * m.divisors.card) ^ 2 := by
  refine le_trans (card_le_card_of_injOn
    (fun q => ((q.1.1 : ZMod m), (q.1.2 : ZMod m), (q.2.1 : ZMod m))) (fun q hq => ?_)
    fun q hq q' hq' hqq' => ?_) card_filter_cubic_le
  · obtain ⟨⟨y₁, y₂⟩, z₁, z₂⟩ := q
    obtain ⟨h₁, h₂⟩ := (mem_filter.1 hq).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hy₁ := y₁.mul_inv
    have hy₂ := y₂.mul_inv
    have hz₁ := z₁.mul_inv
    have hz₂ := z₂.mul_inv
    dsimp only at h₁ h₂
    linear_combination (↑y₁ * ↑y₂ - (↑y₁ + ↑y₂) * ↑z₁ : ZMod m) * h₁ -
      (↑y₁ * ↑y₂ * ↑z₁ * ↑z₂ : ZMod m) * h₂ + (↑y₂ * ↑z₁ * ↑z₂ : ZMod m) * hy₁ +
      (↑y₁ * ↑z₁ * ↑z₂ : ZMod m) * hy₂ - (↑y₁ * ↑y₂ * ↑z₂ : ZMod m) * hz₁ -
      (↑y₁ * ↑y₂ * ↑z₁ : ZMod m) * hz₂
  · obtain ⟨⟨y₁, y₂⟩, z₁, z₂⟩ := q
    obtain ⟨⟨y₁', y₂'⟩, z₁', z₂'⟩ := q'
    simp only [Prod.mk.injEq] at hqq'
    obtain ⟨h₁, h₂, h₃⟩ := hqq'
    have h := (mem_filter.1 hq).2.1
    have h' := (mem_filter.1 hq').2.1
    simp only [Prod.mk.injEq, Units.ext_iff]
    refine ⟨⟨h₁, h₂⟩, h₃, ?_⟩
    linear_combination h' - h + h₁ + h₂ - h₃
variable (m) in
noncomputable def kloostermanZMod (a b : ZMod m) : ℂ :=
  ∑ u : (ZMod m)ˣ, ZMod.stdAddChar (a * (u : ZMod m) + b * ((u⁻¹ : (ZMod m)ˣ) : ZMod m))
theorem kloosterman_eq_kloostermanZMod (h k: ℕ) :
    kloosterman m h k = kloostermanZMod m h k := by
  rw [kloosterman, kloostermanZMod]
  symm
  refine sum_bij' (fun u _ => (u : ZMod m).val)
    (fun y hy => ZMod.unitOfCoprime y (mem_filter.1 hy).2) (fun u _ => ?_) (fun y hy => ?_)
    (fun u _ => ?_) (fun y hy => ?_) (fun u _ => ?_)
  · exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · exact mem_univ _
  · ext
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 hy).1)]
  · have hu : (h : ZMod m) * (u : ZMod m) + k * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) =
        ((h * (u : ZMod m).val + k * (((u : ZMod m).val : ZMod m)⁻¹).val : ℕ) : ZMod m) := by
      push_cast
      simp only [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
    rw [hu, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    ring_nf
theorem sum_norm_kloostermanZMod_pow_four :
    ∑ a : ZMod m, ∑ b : ZMod m, ‖kloostermanZMod m a b‖ ^ 4 = (m : ℝ) ^ 2 * quadCount m := by
  set Q := ((ZMod m)ˣ × (ZMod m)ˣ) × ((ZMod m)ˣ × (ZMod m)ˣ)
  set X : Q → ZMod m := fun q => q.1.1 + q.1.2 - q.2.1 - q.2.2
  set Y : Q → ZMod m := fun q =>
    ((q.1.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ↑q.1.2⁻¹ - ↑q.2.1⁻¹ - ↑q.2.2⁻¹
  have hsq : ∀ f : (ZMod m)ˣ → ℂ, (∑ u, f u) * (∑ u, f u) = ∑ p : (ZMod m)ˣ × (ZMod m)ˣ,
      f p.1 * f p.2 := fun f => by
    rw [Fintype.sum_mul_sum]; exact (Fintype.sum_prod_type' _).symm
  have hexp : ∀ a b : ZMod m, ((‖kloostermanZMod m a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ q : Q, ZMod.stdAddChar (a * X q) * ZMod.stdAddChar (b * Y q) := by
    intro a b
    have hconj : (starRingEnd ℂ) (kloostermanZMod m a b) = ∑ u : (ZMod m)ˣ,
        ZMod.stdAddChar (-(a * (u : ZMod m) + b * ((u⁻¹ : (ZMod m)ˣ) : ZMod m))) := by
      rw [kloostermanZMod, map_sum]
      exact sum_congr rfl fun u _ => (AddChar.map_neg_eq_conj _ _).symm
    rw [show ‖kloostermanZMod m a b‖ ^ 4 = (‖kloostermanZMod m a b‖ ^ 2) ^ 2 by ring,
      Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', hconj, mul_pow, sq, sq,
      kloostermanZMod, hsq, hsq, Fintype.sum_mul_sum]
    refine (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun q _ => ?_)
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    simp only [X, Y]
    ring
  apply Complex.ofReal_injective
  calc ((∑ a : ZMod m, ∑ b : ZMod m, ‖kloostermanZMod m a b‖ ^ 4 : ℝ) : ℂ)
      = ∑ q : Q, (∑ a : ZMod m, ZMod.stdAddChar (a * X q)) *
          ∑ b : ZMod m, ZMod.stdAddChar (b * Y q) := by
        simp only [Complex.ofReal_sum, hexp, Fintype.sum_mul_sum]
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    _ = ∑ q : Q, (if X q = 0 then (m : ℂ) else 0) * (if Y q = 0 then (m : ℂ) else 0) := by
        simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card, Nat.cast_ite,
          Nat.cast_zero]
    _ = (((m : ℝ) ^ 2 * quadCount m : ℝ) : ℂ) := by
        simp only [ite_zero_mul_ite_zero, ← sum_filter, sum_const, nsmul_eq_mul, quadCount,
          X, Y, sub_sub, sub_eq_zero]
        push_cast
        ring
theorem kloostermanZMod_mul_units (a b: ZMod m) (s: (ZMod m)ˣ) :
    kloostermanZMod m (a * s) (b * ↑s⁻¹) = kloostermanZMod m a b := by
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun u => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
  congr 1
  ring
theorem totient_mul_norm_pow_four_le (h k: ℕ) :
    (m.totient : ℝ) * ‖kloostermanZMod m h k‖ ^ 4 ≤
      (Nat.gcd (Nat.gcd h k) m : ℝ) *
        ∑ a : ZMod m, ∑ b : ZMod m, ‖kloostermanZMod m a b‖ ^ 4 := by
  set F : ZMod m × ZMod m → ℝ := fun p => ‖kloostermanZMod m p.1 p.2‖ ^ 4
  set f : (ZMod m)ˣ → ZMod m × ZMod m :=
    fun s => ((h : ZMod m) * s, (k : ZMod m) * ((s⁻¹ : (ZMod m)ˣ) : ZMod m))
  have hfib : ∀ p, #{s | f s = p} ≤ Nat.gcd (Nat.gcd h k) m := by
    intro p
    by_cases hp : ∃ s₀, f s₀ = p
    · obtain ⟨s₀, rfl⟩ := hp
      refine le_trans (card_le_card_of_injOn (fun s => (s : ZMod m) - s₀) (fun s hs => ?_)
        fun s _ s' _ hss' => Units.ext (sub_left_inj.1 hss')) (card_filter_mul_eq_zero_and_le h k)
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (mem_filter.1 hs).2
      have hs := s.mul_inv
      have hs₀ := s₀.mul_inv
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · linear_combination e₁
      · linear_combination (-((s : ZMod m) * s₀)) * e₂ + (k * s₀ : ZMod m) * hs -
          (k * s : ZMod m) * hs₀
    · simp only [not_exists] at hp
      rw [filter_false_of_mem fun s _ => hp s, card_empty]
      exact Nat.zero_le _
  have hF : ∀ p, 0 ≤ F p := fun p => by positivity
  calc (m.totient : ℝ) * ‖kloostermanZMod m h k‖ ^ 4 = ∑ s, F (f s) := by
        simp only [F, f, kloostermanZMod_mul_units, sum_const, card_univ,
          ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ = ∑ p ∈ univ.image f, #{s | f s = p} • F p := sum_comp _ _
    _ ≤ ∑ p ∈ univ.image f, Nat.gcd (Nat.gcd h k) m • F p :=
        sum_le_sum fun p _ => nsmul_le_nsmul_left (hF p) (hfib p)
    _ ≤ ∑ p, Nat.gcd (Nat.gcd h k) m • F p :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => nsmul_nonneg (hF p) _
    _ = _ := by
        rw [← smul_sum, nsmul_eq_mul, Fintype.sum_prod_type]
theorem norm_kloostermanZMod_pow_four_le (h k: ℕ) :
    ‖kloostermanZMod m h k‖ ^ 4 ≤
      2 * (Nat.gcd (Nat.gcd h k) m : ℝ) * (m : ℝ) ^ 3 * (m.divisors.card : ℝ) ^ 3 := by
  set K := ‖kloostermanZMod m h k‖
  set g := (Nat.gcd (Nat.gcd h k) m : ℝ)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h₁ := totient_mul_norm_pow_four_le (m := m) h k
  rw [sum_norm_kloostermanZMod_pow_four] at h₁
  have h₂ : (quadCount m : ℝ) ≤ 2 * (m * (m.divisors.card : ℝ)) ^ 2 := by
    exact_mod_cast quadCount_le
  have h₃ : (m : ℝ) ≤ m.totient * (m.divisors.card : ℝ) := by
    exact_mod_cast le_totient_mul_card_divisors m
  refine le_of_mul_le_mul_left ?_ hm
  calc (m : ℝ) * K ^ 4 ≤ m.totient * (m.divisors.card : ℝ) * K ^ 4 := by gcongr
    _ = (m.divisors.card : ℝ) * (m.totient * K ^ 4) := by ring
    _ ≤ (m.divisors.card : ℝ) * (g * ((m : ℝ) ^ 2 * quadCount m)) := by gcongr
    _ ≤ (m.divisors.card : ℝ) *
          (g * ((m : ℝ) ^ 2 * (2 * (m * (m.divisors.card : ℝ)) ^ 2))) := by gcongr
    _ = m * (2 * g * (m : ℝ) ^ 3 * (m.divisors.card : ℝ) ^ 3) := by ring
end Residues
theorem norm_kloosterman_le {ε: ℝ} (hε: 0 < ε) :
    ∃ C : ℝ, ∀ m h k : ℕ, 1 ≤ m →
      ‖kloosterman m h k‖ ≤
        C * (m : ℝ) ^ (3 / 4 + ε) * ((Nat.gcd (Nat.gcd h k) m : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨D, hD⟩ := card_divisors_le_rpow (ε := 4 * ε / 3) (by positivity)
  have hD0 : 0 ≤ D := by linarith [show (1 : ℝ) ≤ D by simpa using hD 1 le_rfl]
  refine ⟨(2 * D ^ 3) ^ (1 / 4 : ℝ), fun m h k hm => ?_⟩
  have : NeZero m := ⟨by omega⟩
  rw [kloosterman_eq_kloostermanZMod]
  set g := ((Nat.gcd (Nat.gcd h k) m : ℕ) : ℝ)
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hX : ((2 * D ^ 3) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 + ε) * g ^ (1 / 4 : ℝ)) ^ 4 =
      2 * D ^ 3 * (m : ℝ) ^ (3 + 4 * ε) * g := by
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_mul_natCast hm0, ← Real.rpow_mul_natCast hg0,
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, show (3 / 4 + ε) * (4 : ℕ) = 3 + 4 * ε by
        push_cast; ring, Real.rpow_one, Real.rpow_one]
  have hτ : ((m.divisors.card : ℝ)) ^ 3 ≤ D ^ 3 * (m : ℝ) ^ (4 * ε) := by
    calc ((m.divisors.card : ℝ)) ^ 3 ≤ (D * (m : ℝ) ^ (4 * ε / 3)) ^ 3 := by
          gcongr; exact hD m hm
      _ = D ^ 3 * (m : ℝ) ^ (4 * ε) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hm0]; norm_num
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) four_ne_zero).1 ?_
  rw [hX]
  calc ‖kloostermanZMod m h k‖ ^ 4
      ≤ 2 * g * (m : ℝ) ^ 3 * (m.divisors.card : ℝ) ^ 3 :=
        norm_kloostermanZMod_pow_four_le h k
    _ ≤ 2 * g * (m : ℝ) ^ 3 * (D ^ 3 * (m : ℝ) ^ (4 * ε)) := by gcongr
    _ = 2 * D ^ 3 * (m : ℝ) ^ (3 + 4 * ε) * g := by
        rw [Real.rpow_add (by exact_mod_cast hm), Real.rpow_ofNat]
        ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided.RootResidue
open Finset
variable {m: ℕ} [NeZero m]
noncomputable def pairSum (G : Finset (ZMod m × ZMod m)) (h k : ZMod m) : ℂ :=
  ∑ p ∈ G, ZMod.stdAddChar (h * p.1 + k * p.2)
noncomputable def transform {α : Type*} (f : α → ZMod m) (A : Finset α) (h : ZMod m) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (-(h * f a))
theorem norm_stdAddChar (x: ZMod m): ‖(ZMod.stdAddChar x: ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]
theorem sum_stdAddChar_mul (z: ZMod m) :
    ∑ h : ZMod m, ZMod.stdAddChar (h * z) = if z = 0 then (m : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  split_ifs <;> simp
theorem indicator_eq_sum_pairSum (G: Finset (ZMod m × ZMod m)) (x y: ZMod m) :
    (if (x, y) ∈ G then (1 : ℂ) else 0) = ((m : ℂ) ^ 2)⁻¹ * ∑ h : ZMod m, ∑ k : ZMod m,
      pairSum G h k * ZMod.stdAddChar (-(h * x)) * ZMod.stdAddChar (-(k * y)) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h₁ : ∑ h : ZMod m, ∑ k : ZMod m,
      pairSum G h k * ZMod.stdAddChar (-(h * x)) * ZMod.stdAddChar (-(k * y)) =
      ∑ p ∈ G, (∑ h : ZMod m, ZMod.stdAddChar (h * (p.1 - x))) *
        ∑ k : ZMod m, ZMod.stdAddChar (k * (p.2 - y)) := by
    simp only [pairSum, sum_mul, mul_sum]
    rw [sum_congr rfl fun h _ => sum_comm, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun h _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h₁]
  simp only [sum_stdAddChar_mul, sub_eq_zero, ite_zero_mul_ite_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h₂ : ({p ∈ G | p.1 = x ∧ p.2 = y} : Finset _) = if (x, y) ∈ G then {(x, y)} else ∅ := by
    ext p
    split_ifs with hxy
    · simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, h₁, h₂⟩
        exact Prod.ext h₁ h₂
      · rintro rfl
        exact ⟨hxy, rfl, rfl⟩
    · simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hp h₁ h₂
      exact hxy (by rw [← h₁, ← h₂]; exact hp)
  rw [h₂]
  split_ifs <;> field_simp <;> simp
theorem card_filter_mem_eq_sum {α β: Type*} (G: Finset (ZMod m × ZMod m)) (f: α → ZMod m)
    (g : β → ZMod m) (A : Finset α) (B : Finset β) :
    ((#{p ∈ A ×ˢ B | (f p.1, g p.2) ∈ G} : ℕ) : ℂ) =
      ((m : ℂ) ^ 2)⁻¹ * ∑ h : ZMod m, ∑ k : ZMod m,
        pairSum G h k * transform f A h * transform g B k := by
  rw [card_filter, Nat.cast_sum, sum_product]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, indicator_eq_sum_pairSum, ← mul_sum]
  congr 1
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [transform, mul_sum, sum_mul]
  exact sum_comm
theorem transform_zero {α: Type*} (f: α → ZMod m) (A: Finset α) :
    transform f A 0 = #A := by
  simp [transform]
theorem transform_id_univ (k: ZMod m) :
    transform id (univ : Finset (ZMod m)) k = if k = 0 then (m : ℂ) else 0 := by
  rw [transform]
  convert sum_stdAddChar_mul (-k) using 1
  · exact sum_congr rfl fun y _ => by rw [id, mul_neg, mul_comm]
  · simp only [neg_eq_zero]
theorem card_filter_mem_sub_eq_sum {α β: Type*} (G: Finset (ZMod m × ZMod m))
    (f : α → ZMod m) (g : β → ZMod m) (A : Finset α) (B : Finset β) :
    ((#{p ∈ A ×ˢ B | (f p.1, g p.2) ∈ G} : ℕ) : ℂ) -
        (#B : ℂ) / m * (#{p ∈ A ×ˢ (univ : Finset (ZMod m)) | (f p.1, p.2) ∈ G} : ℕ) =
      ((m : ℂ) ^ 2)⁻¹ * ∑ h : ZMod m, ∑ k ∈ univ.erase 0,
        pairSum G h k * transform f A h * transform g B k := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hMc := card_filter_mem_eq_sum G f id A (univ : Finset (ZMod m))
  simp only [id] at hMc
  have hsplit : ∀ Φ : ZMod m → ZMod m → ℂ, ∑ h : ZMod m, ∑ k : ZMod m, Φ h k =
      ∑ h : ZMod m, Φ h 0 + ∑ h : ZMod m, ∑ k ∈ univ.erase 0, Φ h k := fun Φ => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun h _ => (add_sum_erase _ _ (mem_univ 0)).symm
  rw [card_filter_mem_eq_sum, hMc, hsplit, hsplit]
  have hz : ∑ h : ZMod m, ∑ k ∈ univ.erase 0,
      pairSum G h k * transform f A h * transform id univ k = 0 := by
    refine sum_eq_zero fun h _ => sum_eq_zero fun k hk => ?_
    rw [transform_id_univ, ite_eq_right_iff.2 fun h0 => absurd h0 (ne_of_mem_erase hk), mul_zero]
  rw [hz, add_zero]
  simp only [transform_zero, card_univ, ZMod.card]
  rw [← sum_mul, ← sum_mul]
  field_simp
  ring
theorem abs_card_filter_mem_sub_le {α β: Type*} (G: Finset (ZMod m × ZMod m))
    (f : α → ZMod m) (g : β → ZMod m) (A : Finset α) (B : Finset β) {X : ℝ}
    (hX : ∀ h k, k ≠ 0 → ‖pairSum G h k‖ ≤ X * Nat.gcd k.val m) :
    |(#{p ∈ A ×ˢ B | (f p.1, g p.2) ∈ G} : ℝ) -
        (#B : ℝ) / m * #{p ∈ A ×ˢ (univ : Finset (ZMod m)) | (f p.1, p.2) ∈ G}| ≤
      ((m : ℝ) ^ 2)⁻¹ * (∑ h : ZMod m, ‖transform f A h‖) *
        ∑ k ∈ univ.erase 0, ‖transform g B k‖ * (X * Nat.gcd k.val m) := by
  have hC := card_filter_mem_sub_eq_sum G f g A B
  calc |(#{p ∈ A ×ˢ B | (f p.1, g p.2) ∈ G} : ℝ) -
        (#B : ℝ) / m * #{p ∈ A ×ˢ (univ : Finset (ZMod m)) | (f p.1, p.2) ∈ G}|
      = ‖((m : ℂ) ^ 2)⁻¹ * ∑ h : ZMod m, ∑ k ∈ univ.erase 0,
          pairSum G h k * transform f A h * transform g B k‖ := by
        rw [← hC, ← Real.norm_eq_abs, ← Complex.norm_real]
        push_cast
        rfl
    _ ≤ ((m : ℝ) ^ 2)⁻¹ * ∑ h : ZMod m, ∑ k ∈ univ.erase 0,
          ‖transform f A h‖ * (‖transform g B k‖ * (X * Nat.gcd k.val m)) := by
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul, norm_mul]
        calc ‖pairSum G h k‖ * ‖transform f A h‖ * ‖transform g B k‖
            ≤ (X * Nat.gcd k.val m) * ‖transform f A h‖ * ‖transform g B k‖ := by
              gcongr
              exact hX h k (ne_of_mem_erase hk)
          _ = _ := by ring
    _ = _ := by rw [mul_assoc, sum_mul_sum]
theorem two_mul_le_sin_pi_mul {s: ℝ} (h0: 0 ≤ s) (h1: s ≤ 1 / 2) :
    2 * s ≤ Real.sin (Real.pi * s) := by
  have h := Real.mul_le_sin (x := Real.pi * s) (by positivity) (by nlinarith [Real.pi_pos])
  rwa [show 2 / Real.pi * (Real.pi * s) = 2 * s by field_simp] at h
theorem le_norm_stdAddChar_sub_one (w: ZMod m) :
    4 * ((min w.val (m - w.val) : ℕ) : ℝ) / m ≤ ‖(ZMod.stdAddChar w : ℂ) - 1‖ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hw : w.val < m := ZMod.val_lt w
  set t : ℝ := w.val / m
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hm).2 (by exact_mod_cast hw.le)
  have hnorm : ‖(ZMod.stdAddChar w : ℂ) - 1‖ = 2 * Real.sin (Real.pi * t) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have : 2 * ↑Real.pi * Complex.I * (w.val : ℂ) / m =
        Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
      simp only [t]
      push_cast
      ring
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_of_nonneg]
    exact mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_pos]))
  rw [hnorm]
  have hsub : ((m - w.val : ℕ) : ℝ) = m - w.val := Nat.cast_sub hw.le
  have htm : (w.val : ℝ) = t * m := by simp only [t]; field_simp
  rcases le_total w.val (m - w.val) with hle | hle
  ·
    rw [min_eq_left hle]
    have hle' : (w.val : ℝ) ≤ m - w.val := by rw [← hsub]; exact_mod_cast hle
    have := two_mul_le_sin_pi_mul ht0 (by nlinarith)
    rw [htm, mul_div_assoc, mul_div_cancel_right₀ _ hm.ne']
    linarith
  ·
    rw [min_eq_right hle, hsub]
    have hle' : (m : ℝ) - w.val ≤ w.val := by rw [← hsub]; exact_mod_cast hle
    have := two_mul_le_sin_pi_mul (s := 1 - t) (by linarith) (by nlinarith)
    rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub] at this
    rw [htm, show (m : ℝ) - t * m = (1 - t) * m by ring, mul_div_assoc,
      mul_div_cancel_right₀ _ hm.ne']
    linarith
theorem one_le_min_val {w: ZMod m} (hw: w ≠ 0): 1 ≤ min w.val (m - w.val) := by
  have h₁ := ZMod.val_pos.2 hw
  have h₂ := ZMod.val_lt w
  omega
noncomputable def freqWeight (w : ZMod m) : ℝ := m / (2 * ((min w.val (m - w.val) : ℕ) : ℝ))
theorem norm_transform_image_le (q r α β: ℕ) {h: ZMod m} (hq: h * (q: ZMod m) ≠ 0) :
    ‖transform (fun a : ℕ => (a : ZMod m)) ((Ico α β).image fun j => r + q * j) h‖ ≤
      freqWeight (-(h * (q : ZMod m))) := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  set z : ℂ := ZMod.stdAddChar (-(h * (q : ZMod m)))
  have hz1 : z ≠ 1 := by
    intro hz
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m))] at hz
    exact hq (neg_eq_zero.1 (ZMod.injective_stdAddChar hz))
  have hz : ‖z‖ = 1 := norm_stdAddChar _
  have hzs : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
  have hsum : transform (fun a : ℕ => (a : ZMod m)) ((Ico α β).image fun j => r + q * j) h =
      ZMod.stdAddChar (-(h * (r : ZMod m))) * (z ^ α * ((z ^ (β - α) - 1) / (z - 1))) := by
    rw [transform, sum_image fun i _ j _ hij => by simpa [hq0] using hij,
      sum_Ico_eq_sum_range, ← geom_sum_eq hz1, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_add, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hnum : ‖z ^ (β - α) - 1‖ ≤ 2 := by
    calc ‖z ^ (β - α) - 1‖ ≤ ‖z ^ (β - α)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have hden := le_norm_stdAddChar_sub_one (-(h * (q : ZMod m)))
  rw [hsum, norm_mul, norm_stdAddChar, one_mul, norm_mul, norm_pow, hz, one_pow, one_mul,
    norm_div, freqWeight]
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  calc ‖z ^ (β - α) - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ := by gcongr
    _ ≤ 2 / (4 * ((min (-(h * (q : ZMod m))).val (m - (-(h * (q : ZMod m))).val) : ℕ) : ℝ) /
          m) := by
        refine div_le_div_of_nonneg_left two_pos.le ?_ hden
        have := one_le_min_val (neg_ne_zero.2 hq)
        positivity
    _ = _ := by field_simp; ring
theorem sum_ite_val_le_sum_Icc (G: ℕ → ℝ) (hG: ∀ j, 0 ≤ G j) :
    ∑ w : ZMod m, (if w = 0 then 0 else G w.val) ≤ ∑ j ∈ Icc 1 m, G j := by
  rw [sum_ite, sum_const_zero, zero_add,
    ← sum_image fun a _ b _ hab => ZMod.val_injective m hab]
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hG j
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hj
  have h₁ := ZMod.val_pos.2 (mem_filter.1 hw).2
  exact mem_Icc.2 ⟨h₁, (ZMod.val_lt w).le⟩
theorem sum_freqWeight_mul_le (g: ℕ → ℝ) (hg: ∀ j, 0 ≤ g j)
    (hsym : ∀ j, j < m → g (m - j) = g j) :
    ∑ w : ZMod m, freqWeight w * g w.val ≤ m * ∑ j ∈ Icc 1 m, g j / j := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  set F₁ : ZMod m → ℝ := fun w => if w = 0 then 0 else g w.val / w.val
  set F₂ : ZMod m → ℝ := fun w => if w = 0 then 0 else g w.val / ((m - w.val : ℕ) : ℝ)
  have hpt : ∀ w : ZMod m, freqWeight w * g w.val ≤ m / 2 * (F₁ w + F₂ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw, freqWeight, F₁, F₂]
    have h₁ := ZMod.val_pos.2 hw
    have h₂ := ZMod.val_lt w
    have ha : (0 : ℝ) < w.val := by exact_mod_cast h₁
    have hb : (0 : ℝ) < ((m - w.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h₂
    simp only [freqWeight, F₁, F₂, hw, ite_false]
    rcases le_total w.val (m - w.val) with hle | hle
    · rw [min_eq_left hle]
      have : (0 : ℝ) ≤ g w.val / ((m - w.val : ℕ) : ℝ) := div_nonneg (hg _) hb.le
      have hgw := hg w.val
      calc (m : ℝ) / (2 * (w.val : ℝ)) * g w.val = m / 2 * (g w.val / w.val) := by
            field_simp
        _ ≤ _ := by gcongr; linarith
    · rw [min_eq_right hle]
      have : (0 : ℝ) ≤ g w.val / w.val := div_nonneg (hg _) ha.le
      calc (m : ℝ) / (2 * ((m - w.val : ℕ) : ℝ)) * g w.val =
            m / 2 * (g w.val / ((m - w.val : ℕ) : ℝ)) := by field_simp
        _ ≤ _ := by gcongr; linarith
  have hrefl : ∑ w : ZMod m, F₂ w = ∑ w : ZMod m, F₁ w := by
    rw [← Fintype.sum_equiv (Equiv.neg (ZMod m)) (fun w => F₂ (-w)) F₂ fun _ => rfl]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w = 0
    · simp [hw, F₁, F₂]
    have : NeZero w := ⟨hw⟩
    have h₂ := ZMod.val_lt w
    simp only [F₁, F₂, neg_eq_zero, hw, ite_false, ZMod.val_neg_of_ne_zero,
      Nat.sub_sub_self h₂.le]
    rw [hsym _ h₂]
  have hF₁ : ∑ w : ZMod m, F₁ w ≤ ∑ j ∈ Icc 1 m, g j / j :=
    sum_ite_val_le_sum_Icc (fun j => g j / j) fun j => div_nonneg (hg j) j.cast_nonneg
  calc ∑ w : ZMod m, freqWeight w * g w.val ≤ ∑ w : ZMod m, m / 2 * (F₁ w + F₂ w) :=
        sum_le_sum fun w _ => hpt w
    _ = m * ∑ w : ZMod m, F₁ w := by
        rw [← mul_sum, sum_add_distrib, hrefl]
        ring
    _ ≤ _ := by gcongr
theorem sum_gcd_div_le :
    ∑ j ∈ Icc 1 m, (Nat.gcd j m : ℝ) / j ≤ m.divisors.card * (1 + Real.log m) := by
  have hm := NeZero.ne m
  calc ∑ j ∈ Icc 1 m, (Nat.gcd j m : ℝ) / j
      ≤ ∑ j ∈ Icc 1 m, ∑ d ∈ m.divisors, if d ∣ j then (d : ℝ) / j else 0 := by
        refine sum_le_sum fun j _ => ?_
        have hmem : Nat.gcd j m ∈ m.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hm⟩
        refine le_trans ?_ (single_le_sum (f := fun d => if d ∣ j then (d : ℝ) / j else 0)
          (fun d _ => by positivity) hmem)
        rw [ite_eq_left_iff.2 fun h => absurd (Nat.gcd_dvd_left _ _) h]
    _ = ∑ d ∈ m.divisors, ∑ j ∈ Icc 1 m with d ∣ j, (d : ℝ) / j := by
        rw [sum_comm]
        exact sum_congr rfl fun d _ => (sum_filter _ _).symm
    _ ≤ ∑ d ∈ m.divisors, (1 + Real.log m) := by
        refine sum_le_sum fun d hd => ?_
        have hdm := Nat.dvd_of_mem_divisors hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        have himg : ({j ∈ Icc 1 m | d ∣ j} : Finset ℕ) = (Icc 1 (m / d)).image (d * ·) := by
          ext j
          simp only [mem_filter, mem_Icc, mem_image]
          constructor
          · rintro ⟨⟨h₁, h₂⟩, i, rfl⟩
            refine ⟨i, ⟨?_, (Nat.le_div_iff_mul_le hd0).2 (by linarith [mul_comm d i])⟩, rfl⟩
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · simp at h₁
            · exact hi
          · rintro ⟨i, ⟨h₁, h₂⟩, rfl⟩
            refine ⟨⟨Nat.mul_pos hd0 h₁ |>.le |> fun h => by nlinarith, ?_⟩, dvd_mul_right _ _⟩
            calc d * i ≤ d * (m / d) := Nat.mul_le_mul_left _ h₂
              _ ≤ m := Nat.mul_div_le m d
        rw [himg, sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd0 hab]
        calc ∑ i ∈ Icc 1 (m / d), (d : ℝ) / ((d * i : ℕ) : ℝ)
            = ∑ i ∈ Icc 1 (m / d), (i : ℝ)⁻¹ := by
              refine sum_congr rfl fun i _ => ?_
              have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
              push_cast
              field_simp
          _ ≤ 1 + Real.log (m / d : ℕ) := sum_Icc_inv_le _
          _ ≤ 1 + Real.log m := by
              have h₁ : (0 : ℝ) < (m / d : ℕ) := by
                exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdm) hd0
              gcongr
              exact_mod_cast Nat.div_le_self m d
    _ = _ := by rw [sum_const, nsmul_eq_mul]
omit [NeZero m] in
theorem gcd_val_mul_of_isUnit (k: ZMod m) {w: ZMod m} (hw: IsUnit w) :
    Nat.gcd (k * w).val m = Nat.gcd k.val m := by
  have hcop : w.val.Coprime m := by
    have := ZMod.val_coe_unit_coprime hw.unit
    rwa [IsUnit.unit_spec] at this
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel _ hcop]
theorem sum_norm_transform_image_le {q: ℕ} (hq: IsUnit (q: ZMod m)) (r α β: ℕ)
    (hA : β - α ≤ m) :
    ∑ h : ZMod m, ‖transform (fun a : ℕ => (a : ZMod m)) ((Ico α β).image fun j => r + q * j) h‖
      ≤ m * (2 + Real.log m) := by
  set A := (Ico α β).image fun j => r + q * j
  have hcard : (#A : ℝ) ≤ m := by
    have : #A ≤ m := card_image_le.trans (by rw [Nat.card_Ico]; exact hA)
    exact_mod_cast this
  have hw0 : ∀ w : ZMod m, 0 ≤ freqWeight w := fun w => by unfold freqWeight; positivity
  have hpt : ∀ h : ZMod m, ‖transform (fun a : ℕ => (a : ZMod m)) A h‖ ≤
      (if h = 0 then (#A : ℝ) else 0) + freqWeight (-(h * (q : ZMod m))) := by
    intro h
    by_cases h0 : h = 0
    · rw [h0, transform_zero, Complex.norm_natCast, zero_mul, neg_zero]
      simp only [ite_true]
      linarith [hw0 0]
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h0, zero_add]
      exact norm_transform_image_le q r α β ((hq.mul_left_eq_zero).not.2 h0)
  have hperm : ∑ h : ZMod m, freqWeight (-(h * (q : ZMod m))) = ∑ w : ZMod m, freqWeight w :=
    Fintype.sum_equiv ((Units.mulRight hq.unit).trans (Equiv.neg _)) _ _ fun h => by
      simp [Units.mulRight]
  have hw : ∑ w : ZMod m, freqWeight w ≤ m * (1 + Real.log m) := by
    have := sum_freqWeight_mul_le (m := m) (fun _ => 1) (fun _ => zero_le_one) fun _ _ => rfl
    simp only [mul_one, one_div] at this
    exact this.trans (by gcongr; exact sum_Icc_inv_le m)
  calc ∑ h : ZMod m, ‖transform (fun a : ℕ => (a : ZMod m)) A h‖
      ≤ ∑ h : ZMod m, ((if h = 0 then (#A : ℝ) else 0) + freqWeight (-(h * (q : ZMod m)))) :=
        sum_le_sum fun h _ => hpt h
    _ = #A + ∑ w : ZMod m, freqWeight w := by
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left_iff.2 fun h => absurd (mem_univ _) h, hperm]
    _ ≤ m + m * (1 + Real.log m) := add_le_add hcard hw
    _ = m * (2 + Real.log m) := by ring
theorem sum_norm_transform_image_mul_gcd_le {q: ℕ} (hq: IsUnit (q: ZMod m)) (r α β: ℕ) :
    ∑ k ∈ univ.erase 0,
        ‖transform (fun a : ℕ => (a : ZMod m)) ((Ico α β).image fun j => r + q * j) k‖ *
          Nat.gcd k.val m ≤
      m * m.divisors.card * (1 + Real.log m) := by
  have hw0 : ∀ w : ZMod m, 0 ≤ freqWeight w := fun w => by unfold freqWeight; positivity
  have hnq : IsUnit (-(q : ZMod m)) := hq.neg
  calc ∑ k ∈ univ.erase 0,
        ‖transform (fun a : ℕ => (a : ZMod m)) ((Ico α β).image fun j => r + q * j) k‖ *
          Nat.gcd k.val m
      ≤ ∑ k ∈ univ.erase 0, freqWeight (-(k * (q : ZMod m))) *
          Nat.gcd (-(k * (q : ZMod m))).val m := by
        refine sum_le_sum fun k hk => ?_
        rw [← mul_neg, gcd_val_mul_of_isUnit k hnq]
        gcongr
        rw [mul_neg]
        exact norm_transform_image_le q r α β ((hq.mul_left_eq_zero).not.2 (ne_of_mem_erase hk))
    _ ≤ ∑ k : ZMod m, freqWeight (-(k * (q : ZMod m))) *
          Nat.gcd (-(k * (q : ZMod m))).val m :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => by
          have := hw0 (-(k * (q : ZMod m)))
          positivity
    _ = ∑ w : ZMod m, freqWeight w * Nat.gcd w.val m :=
        Fintype.sum_equiv ((Units.mulRight hq.unit).trans (Equiv.neg _)) _
          (fun w => freqWeight w * Nat.gcd w.val m) fun h => by simp [Units.mulRight]
    _ ≤ m * ∑ j ∈ Icc 1 m, (Nat.gcd j m : ℝ) / j :=
        sum_freqWeight_mul_le (fun j => (Nat.gcd j m : ℝ)) (fun _ => Nat.cast_nonneg _)
          fun j hj => by rw [Nat.gcd_self_sub_left hj.le]
    _ ≤ m * (m.divisors.card * (1 + Real.log m)) := by gcongr; exact sum_gcd_div_le
    _ = _ := by ring
theorem abs_card_filter_mem_prog_sub_le (G: Finset (ZMod m × ZMod m)) {q q' : ℕ}
    (hq : IsUnit (q : ZMod m)) (hq' : IsUnit (q' : ZMod m)) (r r' α β γ δ : ℕ)
    (hA : β - α ≤ m) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ h k, k ≠ 0 → ‖pairSum G h k‖ ≤ X * Nat.gcd k.val m) :
    |(#{p ∈ ((Ico α β).image fun j => r + q * j) ×ˢ ((Ico γ δ).image fun j => r' + q' * j) |
          ((p.1 : ZMod m), (p.2 : ZMod m)) ∈ G} : ℝ) -
        (#((Ico γ δ).image fun j => r' + q' * j) : ℝ) / m *
          #{p ∈ ((Ico α β).image fun j => r + q * j) ×ˢ (univ : Finset (ZMod m)) |
            ((p.1 : ZMod m), p.2) ∈ G}| ≤
      X * m.divisors.card * (2 + Real.log m) ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  refine (abs_card_filter_mem_sub_le G (fun a : ℕ => (a : ZMod m)) (fun a : ℕ => (a : ZMod m))
    _ _ hX).trans ?_
  have h₁ := sum_norm_transform_image_le hq r α β hA
  have h₂ := sum_norm_transform_image_mul_gcd_le hq' r' γ δ
  have h₃ : ∑ k ∈ univ.erase 0, ‖transform (fun a : ℕ => (a : ZMod m))
        ((Ico γ δ).image fun j => r' + q' * j) k‖ * (X * Nat.gcd k.val m) ≤
      X * (m * m.divisors.card * (1 + Real.log m)) := by
    calc _ = X * ∑ k ∈ univ.erase 0, ‖transform (fun a : ℕ => (a : ZMod m))
          ((Ico γ δ).image fun j => r' + q' * j) k‖ * Nat.gcd k.val m := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hX0
  calc ((m : ℝ) ^ 2)⁻¹ * (∑ h : ZMod m, ‖transform (fun a : ℕ => (a : ZMod m))
          ((Ico α β).image fun j => r + q * j) h‖) *
        ∑ k ∈ univ.erase 0, ‖transform (fun a : ℕ => (a : ZMod m))
          ((Ico γ δ).image fun j => r' + q' * j) k‖ * (X * Nat.gcd k.val m)
      ≤ ((m : ℝ) ^ 2)⁻¹ * (m * (2 + Real.log m)) *
          (X * (m * m.divisors.card * (1 + Real.log m))) := by
        gcongr
    _ = X * m.divisors.card * ((2 + Real.log m) * (1 + Real.log m)) := by
        field_simp
    _ ≤ X * m.divisors.card * (2 + Real.log m) ^ 2 := by
        gcongr
        nlinarith
end Erdos408.OneSided.RootResidue
end

section
namespace Erdos408.OneSided.RootResidue
open Finset
variable {n: ℕ} [NeZero n]
variable (n) in
noncomputable def hyperbola (a t c₀ : ZMod n) : Finset (ZMod n × ZMod n) :=
  {p | p.1 * p.2 = a ∧ t * p.1 = t * c₀}
theorem pairSum_hyperbola_eq {a: ZMod n} (ha: IsUnit a) (t c₀ h k: ZMod n) :
    pairSum (hyperbola n a t c₀) h k = ∑ x : (ZMod n)ˣ,
      if t * (x : ZMod n) = t * c₀ then
        ZMod.stdAddChar (h * (x : ZMod n) + k * a * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))
      else 0 := by
  rw [← sum_filter, pairSum]
  refine sum_nbij' (fun p => if hp : IsUnit p.1 then hp.unit else 1)
    (fun x => ((x : ZMod n), a * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) (fun p hp => ?_)
    (fun x hx => ?_) (fun p hp => ?_) (fun x _ => ?_) (fun p hp => ?_)
  · obtain ⟨h₁, h₂⟩ := (mem_filter.1 hp).2
    have hu : IsUnit p.1 := isUnit_of_mul_isUnit_left (h₁ ▸ ha)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    simp only [hu, ↓reduceDIte, IsUnit.unit_spec]
    exact h₂
  · refine mem_filter.2 ⟨mem_univ _, ?_, (mem_filter.1 hx).2⟩
    rw [mul_left_comm, Units.mul_inv, mul_one]
  · obtain ⟨h₁, -⟩ := (mem_filter.1 hp).2
    have hu : IsUnit p.1 := isUnit_of_mul_isUnit_left (h₁ ▸ ha)
    simp only [hu, ↓reduceDIte, IsUnit.unit_spec]
    refine Prod.ext rfl ?_
    rw [← h₁, mul_comm p.1, mul_assoc, hu.mul_val_inv, mul_one]
  · simp
  · obtain ⟨h₁, -⟩ := (mem_filter.1 hp).2
    have hu : IsUnit p.1 := isUnit_of_mul_isUnit_left (h₁ ▸ ha)
    simp only [hu, ↓reduceDIte]
    congr 1
    rw [IsUnit.unit_spec, ← h₁, mul_comm p.1, mul_assoc, mul_assoc, hu.mul_val_inv,
      mul_one]
theorem natCast_mul_pairSum_hyperbola_eq {a: ZMod n} (ha: IsUnit a) (t c₀ h k: ZMod n) :
    (n : ℂ) * pairSum (hyperbola n a t c₀) h k = ∑ j : ZMod n,
      ZMod.stdAddChar (-(j * t * c₀)) * kloostermanZMod n (h + j * t) (k * a) := by
  rw [pairSum_hyperbola_eq ha, mul_sum]
  have hdet : ∀ x : (ZMod n)ˣ, (n : ℂ) * (if t * (x : ZMod n) = t * c₀ then
      ZMod.stdAddChar (h * (x : ZMod n) + k * a * ((x⁻¹ : (ZMod n)ˣ) : ZMod n)) else 0) =
      ∑ j : ZMod n, ZMod.stdAddChar (j * (t * (x : ZMod n) - t * c₀)) *
        ZMod.stdAddChar (h * (x : ZMod n) + k * a * ((x⁻¹ : (ZMod n)ˣ) : ZMod n)) := by
    intro x
    rw [← sum_mul, sum_stdAddChar_mul]
    by_cases hx : t * (x : ZMod n) = t * c₀
    · simp only [hx, sub_self, ite_true]
    · simp only [hx, sub_eq_zero, ite_false, mul_zero, zero_mul]
  simp only [hdet, kloostermanZMod, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring
theorem norm_kloostermanZMod_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (x y : ZMod n),
      ‖kloostermanZMod n x y‖ ≤ C * (n : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * Nat.gcd y.val n := by
  obtain ⟨C, hC⟩ := norm_kloosterman_le (ε := 1 / 100) (by norm_num)
  have hC0 : 0 ≤ C := by
    have h := hC 1 0 0 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one, Nat.gcd_zero_left] at h
    exact (norm_nonneg _).trans h
  refine ⟨C, hC0, fun n _ x y => ?_⟩
  have hn : 1 ≤ n := NeZero.one_le
  have h := hC n x.val y.val hn
  rw [kloosterman_eq_kloostermanZMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  refine h.trans ?_
  have hg : 1 ≤ Nat.gcd (Nat.gcd x.val y.val) n := Nat.gcd_pos_of_pos_right _ hn
  have hgy : Nat.gcd (Nat.gcd x.val y.val) n ≤ Nat.gcd y.val n :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hn)
      (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_right _ _))
  have hg' : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd x.val y.val) n : ℕ) := by exact_mod_cast hg
  gcongr
  calc ((Nat.gcd (Nat.gcd x.val y.val) n : ℕ) : ℝ) ^ (1 / 4 : ℝ)
      ≤ ((Nat.gcd (Nat.gcd x.val y.val) n : ℕ) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hg' (by norm_num)
    _ ≤ Nat.gcd y.val n := by rw [Real.rpow_one]; exact_mod_cast hgy
theorem norm_pairSum_hyperbola_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a t c₀ : ZMod n), IsUnit a → ∀ h k : ZMod n,
      ‖pairSum (hyperbola n a t c₀) h k‖ ≤
        C * (n : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * Nat.gcd k.val n := by
  obtain ⟨C, hC0, hC⟩ := norm_kloostermanZMod_le
  refine ⟨C, hC0, fun n _ a t c₀ ha h k => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set B := C * (n : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * Nat.gcd k.val n
  refine le_of_mul_le_mul_left ?_ hn
  calc (n : ℝ) * ‖pairSum (hyperbola n a t c₀) h k‖
      = ‖(n : ℂ) * pairSum (hyperbola n a t c₀) h k‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ j : ZMod n, ‖kloostermanZMod n (h + j * t) (k * a)‖ := by
        rw [natCast_mul_pairSum_hyperbola_eq ha]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_stdAddChar, one_mul]
    _ ≤ ∑ _j : ZMod n, B := by
        refine sum_le_sum fun j _ => (hC n _ _).trans ?_
        rw [gcd_val_mul_of_isUnit k ha]
    _ = n * B := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
end Erdos408.OneSided.RootResidue
end

section
noncomputable section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.P3Rare
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem omissionSmallFiber_symmetry_normalization (P: PrimeGroups) (J ell: ℕ)
    (O : OmissionChoices P (J + ell) ell) :
    (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
      Erdos821.S2Core.edgeSymmetryFactor P (J + ell) *
      (Fintype.card (P.Permutations (J + ell)) : ℝ) *
      (Fintype.card (OmissionSmallFiber P J ell O) : ℝ) =
      (Fintype.card (P.BigPermutations (J + ell)) : ℝ)⁻¹ := by
  classical
  let O₀ := omissionOfPerm P J ell (fun _ => Equiv.refl _)
  have hfiber : Fintype.card (OmissionAssignmentFiber P J ell O) =
      Fintype.card (P.BigPermutations (J + ell)) *
        Fintype.card (OmissionSmallFiber P J ell O) := by
    have h := Fintype.card_congr (omissionAssignmentFiberSplitEquiv P J ell O)
    simpa [Fintype.card_prod] using h
  have hfiber_eq : Fintype.card (OmissionAssignmentFiber P J ell O) =
      Fintype.card (OmissionAssignmentFiber P J ell O₀) :=
    Fintype.card_congr (omissionAssignmentFiberEquiv P J ell O O₀)
  have htotal0 := omissionAssignmentFiber_card_total P J ell
  have htotal : Fintype.card (P.Permutations (J + ell)) =
      Fintype.card (OmissionChoices P (J + ell) ell) *
        Fintype.card (OmissionAssignmentFiber P J ell O) := by
    calc
      _ = Fintype.card (OmissionChoices P (J + ell) ell) *
          Fintype.card (OmissionAssignmentFiber P J ell O₀) := by
            simpa [O₀] using htotal0
      _ = _ := by rw [← hfiber_eq]
  have hNat : Fintype.card (P.Permutations (J + ell)) =
      Fintype.card (OmissionChoices P (J + ell) ell) *
        (Fintype.card (P.BigPermutations (J + ell)) *
          Fintype.card (OmissionSmallFiber P J ell O)) := by
    rw [hfiber] at htotal
    exact htotal
  have hreal : (Fintype.card (P.Permutations (J + ell)) : ℝ) =
      (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        ((Fintype.card (P.BigPermutations (J + ell)) : ℝ) *
          (Fintype.card (OmissionSmallFiber P J ell O) : ℝ)) := by
    exact_mod_cast hNat
  have hchoices_pos : 0 < (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) := by
    have hne : Nonempty (OmissionChoices P (J + ell) ell) :=
      ⟨fun _ => ⟨omissionTail J ell, omissionTail_card J ell⟩⟩
    let := hne
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hbig_pos : 0 < (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
    have hne : Nonempty (P.BigPermutations (J + ell)) :=
      ⟨fun _ => Equiv.refl _⟩
    let := hne
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsmall_pos : 0 < (Fintype.card (OmissionSmallFiber P J ell O) : ℝ) := by
    let O₁ := omissionOfSmallPerm P J ell (fun _ => Equiv.refl _)
    have hne₁ : Nonempty (OmissionSmallFiber P J ell O₁) :=
      ⟨⟨fun _ => Equiv.refl _, rfl⟩⟩
    have hne : Nonempty (OmissionSmallFiber P J ell O) :=
      ⟨omissionSmallFiberEquiv P J ell O₁ O (Classical.choice hne₁)⟩
    let := hne
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hperms_pos : 0 < (Fintype.card (P.Permutations (J + ell)) : ℝ) := by
    have hne : Nonempty (P.Permutations (J + ell)) :=
      ⟨fun _ => Equiv.refl _⟩
    let := hne
    exact Nat.cast_pos.mpr Fintype.card_pos
  unfold Erdos821.S2Core.edgeSymmetryFactor
  rw [hreal]
  field_simp [ne_of_gt hchoices_pos, ne_of_gt hbig_pos,
    ne_of_gt hsmall_pos, ne_of_gt hperms_pos]
theorem omissionSmallFiberAverage_le (P: PrimeGroups) (J ell: ℕ)
    (O : OmissionChoices P (J + ell) ell)
    (πB : P.BigPermutations (J + ell))
    (f : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ)
    (C : ℝ)
    (hterm : ∀ πS : OmissionSmallFiber P J ell O,
      ∀ τ : P.Permutations (J + ell),
        f (combinePermutations P πB πS.1) τ ≤ C) :
    (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + ell) *
        ∑ πS : OmissionSmallFiber P J ell O,
          ∑ τ : P.Permutations (J + ell),
            f (combinePermutations P πB πS.1) τ ≤
      C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
  classical
  let K : ℝ := Fintype.card (P.Permutations (J + ell))
  let Fsmall : ℝ := Fintype.card (OmissionSmallFiber P J ell O)
  have hinner (πS : OmissionSmallFiber P J ell O) :
      (∑ τ : P.Permutations (J + ell),
          f (combinePermutations P πB πS.1) τ) ≤ K * C := by
    calc
      _ ≤ ∑ _τ : P.Permutations (J + ell), C :=
        Finset.sum_le_sum (fun τ _ => hterm πS τ)
      _ = K * C := by
        simp [K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have houter :
      (∑ πS : OmissionSmallFiber P J ell O,
          ∑ τ : P.Permutations (J + ell),
            f (combinePermutations P πB πS.1) τ) ≤ Fsmall * (K * C) := by
    calc
      _ ≤ ∑ _πS : OmissionSmallFiber P J ell O, K * C :=
        Finset.sum_le_sum (fun πS _ => hinner πS)
      _ = Fsmall * (K * C) := by
        simp [Fsmall, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfactor_nonneg :
      0 ≤ (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + ell) :=
    mul_nonneg (Nat.cast_nonneg _) (edgeSymmetryFactor_nonneg P _)
  have hcancel := omissionSmallFiber_symmetry_normalization P J ell O
  calc
    _ ≤ (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + ell) * (Fsmall * (K * C)) :=
      mul_le_mul_of_nonneg_left houter hfactor_nonneg
    _ = ((Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
          Erdos821.S2Core.edgeSymmetryFactor P (J + ell) * K * Fsmall) * C := by ring
    _ = (Fintype.card (P.BigPermutations (J + ell)) : ℝ)⁻¹ * C := by
      dsimp [K, Fsmall]
      rw [hcancel]
    _ = C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
      rw [div_eq_mul_inv]
      ring
theorem omissionSmallFiberTargetAverage_le (P: PrimeGroups) (J ell: ℕ)
    (O : OmissionChoices P (J + ell) ell)
    (πB : P.BigPermutations (J + ell))
    (f : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ)
    (C : ℝ)
    (hterm : ∀ πS : OmissionSmallFiber P J ell O,
      ∀ π : P.Permutations (J + ell),
        f π (combinePermutations P πB πS.1) ≤ C) :
    (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + ell) *
        ∑ π : P.Permutations (J + ell),
          ∑ τS : OmissionSmallFiber P J ell O,
            f π (combinePermutations P πB τS.1) ≤
      C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
  classical
  let g : P.Permutations (J + ell) → P.Permutations (J + ell) → ℝ :=
    fun τ π => f π τ
  have h := omissionSmallFiberAverage_le P J ell O πB g C (by
    intro πS τ
    exact hterm πS τ)
  calc
    _ = (Fintype.card (OmissionChoices P (J + ell) ell) : ℝ) *
        Erdos821.S2Core.edgeSymmetryFactor P (J + ell) *
        ∑ τS : OmissionSmallFiber P J ell O,
          ∑ π : P.Permutations (J + ell),
            f π (combinePermutations P πB τS.1) := by
      rw [Finset.sum_comm]
    _ ≤ C / (Fintype.card (P.BigPermutations (J + ell)) : ℝ) := by
      simpa [g] using h
end Erdos821.P3Rare
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
