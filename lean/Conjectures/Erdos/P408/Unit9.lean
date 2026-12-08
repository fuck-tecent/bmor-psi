import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit7
import Conjectures.Erdos.P408.Unit8
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.SimpleRing.Principal

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
def bandSet (𝔅: Finset ℕ) (u: ℕ): Finset ℕ :=
  𝔅.filter (· ∣ u)
lemma exists_subset_prod_mem {m Y: ℝ} (hY: 1 ≤ Y) :
    ∀ S : Finset ℕ, (∀ p ∈ S, (p : ℝ) ≤ m) → Y < ∏ p ∈ S, (p : ℝ) →
      ∃ S' ⊆ S, Y < ∏ p ∈ S', (p : ℝ) ∧ ∏ p ∈ S', (p : ℝ) ≤ Y * m := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ h; simp at h; linarith
  | insert a S ha ih =>
    intro hS h
    by_cases hS₀ : Y < ∏ p ∈ S, (p : ℝ)
    · obtain ⟨S', hS', h1, h2⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp)) hS₀
      exact ⟨S', hS'.trans (subset_insert a S), h1, h2⟩
    · refine ⟨insert a S, le_rfl, h, ?_⟩
      rw [prod_insert ha, mul_comm]
      have ha' : (a : ℝ) ≤ m := hS a (mem_insert_self a S)
      exact mul_le_mul (not_lt.1 hS₀) ha' (Nat.cast_nonneg _) (by linarith)
lemma card_filter_dvd_le {r d: ℕ} (hr: 0 < r) (hd: 0 < d) (N: ℕ) :
    (#((Icc 1 N).filter fun u => r ∣ u + 1 ∧ d ∣ u) : ℝ) ≤ N / ((r * d : ℕ) : ℝ) + 1 := by
  by_cases hrd : Nat.Coprime r d
  · obtain ⟨v, hv⟩ := exists_modEq_iff hr hrd
    rw [filter_congr fun u _ => hv u]
    have h := abs_card_modEq_sub_le (Nat.mul_pos hr hd) v (le_refl 1) (by omega : 1 ≤ N + 1)
    rw [Nat.add_sub_cancel] at h
    linarith [(abs_le.1 h).2]
  · have : (Icc 1 N).filter (fun u => r ∣ u + 1 ∧ d ∣ u) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro u - ⟨h1, h2⟩
      apply hrd
      rw [Nat.Coprime, ← Nat.dvd_one, show 1 = (u + 1) - u by omega]
      exact Nat.dvd_sub ((Nat.gcd_dvd_left r d).trans h1) ((Nat.gcd_dvd_right r d).trans h2)
    rw [this, card_empty, Nat.cast_zero]
    positivity
lemma not_dvd_of_dvd_succ {p r u: ℕ} (hp: p.Prime) (hr: r ∣ u + 1) (hpu: p ∣ u): ¬ p ∣ r :=
  fun h => hp.one_lt.ne' (Nat.dvd_one.1 (by
    have := (Nat.dvd_sub (h.trans hr) hpu)
    rwa [show u + 1 - u = 1 by omega] at this))
lemma card_large_bandSet_le {𝔅: Finset ℕ} {m: ℝ} (h𝔅: ∀ p ∈ 𝔅, p.Prime ∧ (p: ℝ) ≤ m)
    (hm : 1 ≤ m) {N r ℓ : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ) (hℓ𝔅 : ∀ p ∈ 𝔅, ¬ p ∣ ℓ) {Y₀ : ℝ}
    (hY₀ : 1 ≤ Y₀) :
    (#((Icc 1 N).filter fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧
        Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) : ℝ) ≤
      N / ((r * ℓ : ℕ) : ℝ) *
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ) +
        Y₀ * m := by
  set T := 𝔅.powerset.filter fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ) ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀ * m
  have h𝔅p : ∀ p ∈ 𝔅, p.Prime := fun p hp => (h𝔅 p hp).1
  have hsub : (Icc 1 N).filter (fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧
      Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) ⊆
      T.biUnion fun S : Finset ℕ => (Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ * ∏ p ∈ S, p ∣ u := by
    intro u hu
    obtain ⟨hu1, ⟨hru, hℓu⟩, hY⟩ := mem_filter.1 hu
    obtain ⟨S', hS', h1, h2⟩ := exists_subset_prod_mem hY₀ (bandSet 𝔅 u)
      (fun p hp => (h𝔅 p (mem_filter.1 hp).1).2) hY
    have hS'𝔅 : S' ⊆ 𝔅 := hS'.trans (filter_subset _ _)
    have hdvd : ∏ p ∈ S', p ∣ u := prod_primes_dvd u
      (fun p hp => (h𝔅p p (hS'𝔅 hp)).prime) fun p hp => (mem_filter.1 (hS' hp)).2
    have hcop : Nat.Coprime ℓ (∏ p ∈ S', p) := Nat.Coprime.prod_right fun p hp =>
      ((h𝔅p p (hS'𝔅 hp)).coprime_iff_not_dvd.2 (hℓ𝔅 p (hS'𝔅 hp))).symm
    exact mem_biUnion.2 ⟨S', mem_filter.2 ⟨mem_powerset.2 hS'𝔅, h1, h2⟩,
      mem_filter.2 ⟨hu1, hru, hcop.mul_dvd_of_dvd_of_dvd hℓu hdvd⟩⟩
  have hprod : ∀ S ∈ T, ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := fun S _ => by push_cast; rfl
  have hpos : ∀ S ∈ T, 0 < ∏ p ∈ S, p := fun S hS => prod_pos fun p hp =>
    (h𝔅p p (mem_powerset.1 (mem_filter.1 hS).1 hp)).pos
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ S ∈ T, (#((Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ * ∏ p ∈ S, p ∣ u) : ℝ) ≤
      N / ((r * ℓ : ℕ) : ℝ) * (1 / ∏ p ∈ S, (p : ℝ)) + 1 := by
    intro S hS
    refine (card_filter_dvd_le hr (Nat.mul_pos hℓ (hpos S hS)) N).trans (le_of_eq ?_)
    rw [← hprod S hS]
    push_cast
    field_simp
  have hT : (#T : ℝ) ≤ Y₀ * m := by
    refine le_trans ?_ (card_powerset_prod_le h𝔅p (by positivity : (0 : ℝ) ≤ Y₀ * m))
    refine Nat.cast_le.2 (card_le_card fun S hS => ?_)
    obtain ⟨hS𝔅, -, h⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨hS𝔅, ?_⟩
    push_cast
    exact h
  have hτ : ∑ S ∈ T, 1 / ∏ p ∈ S, (p : ℝ) ≤
      ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
        1 / ∏ p ∈ S, (p : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => ?_
    · obtain ⟨hS𝔅, h, -⟩ := mem_filter.1 hS
      exact mem_filter.2 ⟨hS𝔅, h⟩
    · exact div_nonneg zero_le_one (prod_nonneg fun p _ => Nat.cast_nonneg p)
  have hN : 0 ≤ N / ((r * ℓ : ℕ) : ℝ) := by positivity
  calc (#((Icc 1 N).filter fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧
        Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) : ℝ)
      ≤ ∑ S ∈ T, (#((Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ * ∏ p ∈ S, p ∣ u) : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ S ∈ T, (N / ((r * ℓ : ℕ) : ℝ) * (1 / ∏ p ∈ S, (p : ℝ)) + 1) := sum_le_sum h2
    _ = N / ((r * ℓ : ℕ) : ℝ) * ∑ S ∈ T, 1 / ∏ p ∈ S, (p : ℝ) + #T := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_one]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hτ hN) hT
def progSet (N r ℓ: ℕ): Finset ℕ :=
  (Icc 1 N).filter fun u => r ∣ u + 1 ∧ ℓ ∣ u
def fiberSum (𝔅: Finset ℕ) (N r ℓ: ℕ) (f: ℕ → ℝ) (S: Finset ℕ): ℝ :=
  ∑ u ∈ (progSet N r ℓ).filter (fun u => bandSet 𝔅 u = S), f u
def progMain (N r ℓ: ℕ) (f: ℕ → ℝ): ℝ :=
  1 / ((r * ℓ : ℕ) : ℝ) * ∑ u ∈ Icc 1 N, f u
def bandCoprime (𝔅: Finset ℕ) (r: ℕ): Finset ℕ :=
  𝔅 \ 𝔅.filter (· ∣ r)
lemma sum_progSet_eq_sum_fiberSum (𝔅: Finset ℕ) (N r ℓ: ℕ) (f: ℕ → ℝ)
    (Ĥ : Finset ℕ → ℝ) :
    ∑ u ∈ progSet N r ℓ, f u * Ĥ (bandSet 𝔅 u) =
      ∑ S ∈ 𝔅.powerset, fiberSum 𝔅 N r ℓ f S * Ĥ S := by
  rw [← sum_fiberwise_of_maps_to (g := bandSet 𝔅) (t := 𝔅.powerset)
    (fun u _ => mem_powerset.2 (filter_subset _ _))]
  refine sum_congr rfl fun S _ => ?_
  rw [fiberSum, sum_mul]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
lemma fiberSum_eq_zero {𝔅: Finset ℕ} (h𝔅: ∀ p ∈ 𝔅, p.Prime) {N r ℓ: ℕ} (f: ℕ → ℝ)
    {S : Finset ℕ} (hS : ¬ S ⊆ bandCoprime 𝔅 r) (hS𝔅 : S ⊆ 𝔅) : fiberSum 𝔅 N r ℓ f S = 0 := by
  refine sum_eq_zero fun u hu => ?_
  exfalso
  obtain ⟨hu, hband⟩ := mem_filter.1 hu
  obtain ⟨-, hru, -⟩ := mem_filter.1 hu
  obtain ⟨p, hpS, hp⟩ := not_subset.1 hS
  have hp𝔅 := hS𝔅 hpS
  have hpr : p ∣ r := by
    by_contra h
    exact hp (mem_sdiff.2 ⟨hp𝔅, fun h' => h (mem_filter.1 h').2⟩)
  have hpu : p ∣ u := by
    rw [← hband] at hpS
    exact (mem_filter.1 hpS).2
  exact not_dvd_of_dvd_succ (h𝔅 p hp𝔅) hru hpu hpr
lemma sum_modelWeight_not_subset_le {𝔅: Finset ℕ} (h𝔅: ∀ p ∈ 𝔅, 0 < p) (r: ℕ) :
    ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ bandCoprime 𝔅 r), modelWeight 𝔅 S ≤
      ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p := by
  set R := 𝔅.filter (· ∣ r)
  have h1 : ∀ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ bandCoprime 𝔅 r),
      modelWeight 𝔅 S ≤ ∑ p ∈ R, if p ∈ S then modelWeight 𝔅 S else 0 := by
    intro S hS
    obtain ⟨hS𝔅, hS'⟩ := mem_filter.1 hS
    obtain ⟨p, hpS, hp⟩ := not_subset.1 hS'
    have hpR : p ∈ R := by
      by_contra h
      exact hp (mem_sdiff.2 ⟨mem_powerset.1 hS𝔅 hpS, h⟩)
    rw [← sum_filter]
    exact single_le_sum (f := fun _ => modelWeight 𝔅 S) (fun _ _ => modelWeight_nonneg h𝔅 S)
      (mem_filter.2 ⟨hpR, hpS⟩)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_modelWeight_mem (mem_filter.1 hp).1, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun S hS => by
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨(mem_filter.1 hS1).1, hS2⟩) fun S _ _ => modelWeight_nonneg h𝔅 S
def DvdSieve (h₀: ℕ) (KB: ℝ): Prop :=
  ∀ (objs : Finset ℕ) (wt : ℕ → ℝ) (P : Finset ℕ) (z X : ℝ), (∀ u ∈ objs, 0 ≤ wt u) → 1 ≤ z →
    (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → 0 ≤ X → ∀ h : ℕ, Even h → h₀ ≤ h →
    |∑ u ∈ objs.filter (fun u => ∀ p ∈ P, ¬ p ∣ u), wt u - X * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤
      KB * exp (-(h : ℝ)) * (X * ∏ p ∈ P, (1 - 1 / (p : ℝ))) +
        KB * ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2)),
          |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), wt u - X * ∏ p ∈ D, 1 / (p : ℝ)|
lemma exists_dvdSieve (h₃: BlockSieve): ∃ (h₀: ℕ) (KB: ℝ), DvdSieve h₀ KB := by
  obtain ⟨C₀, hC₀⟩ := sum_inv_primes_block_le
  obtain ⟨h₀, KB, hBS⟩ := h₃ (1 / 2) C₀ (by norm_num)
  refine ⟨h₀, KB, fun objs wt P z X hwt hz hP hX h heven hh => ?_⟩
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have h' := hBS objs wt P z X (fun p u => p ∣ u) (fun p => 1 / (p : ℝ)) hwt hz hP hX
    (fun p hp => by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]
        linarith)
    (hC₀ P hPp)
  simp only at h'
  exact h'.1 h heven hh
lemma coprime_prod_of_not_dvd {S: Finset ℕ} (hS: ∀ p ∈ S, p.Prime) {n: ℕ}
    (hn : ∀ p ∈ S, ¬ p ∣ n) : Nat.Coprime n (∏ p ∈ S, p) :=
  Nat.Coprime.prod_right fun p hp => ((hS p hp).coprime_iff_not_dvd.2 (hn p hp)).symm
lemma coprime_prod_prod {S D: Finset ℕ} (hS: ∀ p ∈ S, p.Prime) (hD: ∀ p ∈ D, p.Prime)
    (hSD : Disjoint S D) : Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ D, p) :=
  Nat.Coprime.prod_left fun p hp => coprime_prod_of_not_dvd hD fun q hq hqp =>
    disjoint_left.1 hSD hp (by rwa [(Nat.prime_dvd_prime_iff_eq (hD q hq) (hS p hp)).1 hqp] at hq)
lemma abs_fiberSum_sub_le {h₀: ℕ} {KB: ℝ} (hBS: DvdSieve h₀ KB) {𝔅: Finset ℕ} {m: ℝ}
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m) (hm : 1 ≤ m) {N r ℓ : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hrℓ : Nat.Coprime r ℓ) (hℓ𝔅 : ∀ p ∈ 𝔅, ¬ p ∣ ℓ) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ u, 0 ≤ f u) {V : ℝ} (hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ V) {h : ℕ}
    (heven : Even h) (hh : h₀ ≤ h) {S : Finset ℕ} (hS : S ⊆ bandCoprime 𝔅 r) :
    |fiberSum 𝔅 N r ℓ f S - progMain N r ℓ f * modelWeight (bandCoprime 𝔅 r) S| ≤
      |KB| * exp (-(h : ℝ)) * (progMain N r ℓ f * modelWeight (bandCoprime 𝔅 r) S) +
        |KB| * (m ^ (4 * h + 2) * V) := by
  set 𝔅' := bandCoprime 𝔅 r
  have h𝔅' : ∀ p ∈ 𝔅', p ∈ 𝔅 ∧ ¬ p ∣ r := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    exact ⟨h1, fun h => h2 (mem_filter.2 ⟨h1, h⟩)⟩
  have h𝔅p : ∀ p ∈ 𝔅, p.Prime := fun p hp => (h𝔅 p hp).1
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => h𝔅p p (h𝔅' p (hS hp)).1
  set P := 𝔅' \ S
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => h𝔅p p (h𝔅' p (mem_sdiff.1 hp).1).1
  set d := ℓ * ∏ p ∈ S, p
  have hd : 0 < d := Nat.mul_pos hℓ (prod_pos fun p hp => (hSp p hp).pos)
  have hℓS : Nat.Coprime ℓ (∏ p ∈ S, p) :=
    coprime_prod_of_not_dvd hSp fun p hp => hℓ𝔅 p (h𝔅' p (hS hp)).1
  set objs := (Icc 1 N).filter fun u => r ∣ u + 1 ∧ d ∣ u
  set X' := progMain N r ℓ f * ∏ p ∈ S, (1 : ℝ) / p
  have hX0 : 0 ≤ progMain N r ℓ f := by
    rw [progMain]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
  have hX'0 : 0 ≤ X' := mul_nonneg hX0 (prod_nonneg fun p _ => by positivity)
  have hset : objs.filter (fun u => ∀ p ∈ P, ¬ p ∣ u) =
      (progSet N r ℓ).filter (fun u => bandSet 𝔅 u = S) := by
    ext u
    simp only [objs, progSet, mem_filter]
    constructor
    · rintro ⟨⟨hu, hru, hdu⟩, hP⟩
      refine ⟨⟨hu, hru, (Dvd.intro _ rfl).trans hdu⟩, ?_⟩
      ext p
      simp only [bandSet, mem_filter]
      constructor
      · rintro ⟨hp𝔅, hpu⟩
        by_contra hpS
        by_cases hpr : p ∣ r
        · exact not_dvd_of_dvd_succ (h𝔅p p hp𝔅) hru hpu hpr
        · exact hP p (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hp𝔅, fun h => hpr (mem_filter.1 h).2⟩, hpS⟩) hpu
      · intro hpS
        exact ⟨(h𝔅' p (hS hpS)).1, (dvd_prod_of_mem _ hpS).trans ((Dvd.intro_left _ rfl).trans hdu)⟩
    · rintro ⟨⟨hu, hru, hℓu⟩, hband⟩
      have hSu : ∏ p ∈ S, p ∣ u := prod_primes_dvd u (fun p hp => (hSp p hp).prime)
        fun p hp => by rw [← hband] at hp; exact (mem_filter.1 hp).2
      refine ⟨⟨hu, hru, hℓS.mul_dvd_of_dvd_of_dvd hℓu hSu⟩, fun p hp hpu => ?_⟩
      obtain ⟨hp𝔅', hpS⟩ := mem_sdiff.1 hp
      exact hpS (by rw [← hband]; exact mem_filter.2 ⟨(h𝔅' p hp𝔅').1, hpu⟩)
  have hmain : X' * ∏ p ∈ P, (1 - 1 / (p : ℝ)) = progMain N r ℓ f * modelWeight 𝔅' S := by
    rw [modelWeight]
    ring
  have hrem : ∀ D ∈ P.powerset,
      |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), f u - X' * ∏ p ∈ D, 1 / (p : ℝ)| ≤ V := by
    intro D hD
    have hDP := mem_powerset.1 hD
    have hDp : ∀ p ∈ D, p.Prime := fun p hp => hPp p (hDP hp)
    have hdD : Nat.Coprime d (∏ p ∈ D, p) := by
      refine Nat.coprime_mul_iff_left.2 ⟨coprime_prod_of_not_dvd hDp fun p hp =>
        hℓ𝔅 p (h𝔅' p (mem_sdiff.1 (hDP hp)).1).1, coprime_prod_prod hSp hDp ?_⟩
      exact disjoint_left.2 fun p hpS hpD => (mem_sdiff.1 (hDP hpD)).2 hpS
    have hrd : Nat.Coprime r (d * ∏ p ∈ D, p) := by
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right hrℓ ?_) ?_
      · exact coprime_prod_of_not_dvd hSp fun p hp => (h𝔅' p (hS hp)).2
      · exact coprime_prod_of_not_dvd hDp fun p hp => (h𝔅' p (mem_sdiff.1 (hDP hp)).1).2
    have hfilt : objs.filter (fun u => ∀ p ∈ D, p ∣ u) =
        (Icc 1 N).filter (fun u => r ∣ u + 1 ∧ d * ∏ p ∈ D, p ∣ u) := by
      ext u
      simp only [objs, mem_filter]
      constructor
      · rintro ⟨⟨hu, hru, hdu⟩, hD'⟩
        exact ⟨hu, hru, hdD.mul_dvd_of_dvd_of_dvd hdu
          (prod_primes_dvd u (fun p hp => (hDp p hp).prime) hD')⟩
      · rintro ⟨hu, hru, h⟩
        exact ⟨⟨hu, hru, (Dvd.intro _ rfl).trans h⟩, fun p hp =>
          (dvd_prod_of_mem _ hp).trans ((Dvd.intro_left _ rfl).trans h)⟩
    have hX : X' * ∏ p ∈ D, 1 / (p : ℝ) = 1 / ((r * (d * ∏ p ∈ D, p) : ℕ) : ℝ) *
        ∑ u ∈ Icc 1 N, f u := by
      simp only [X', progMain, d]
      push_cast
      rw [prod_div_distrib, prod_div_distrib, prod_const_one, prod_const_one]
      field_simp
    rw [hfilt, hX]
    exact (abs_sum_dvd_sub_le hr (Nat.mul_pos hd (prod_pos fun p hp => (hDp p hp).pos)) hrd N
      hf0).trans hV
  have hsum : ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ m ^ (4 * h + 2)),
      |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), f u - X' * ∏ p ∈ D, 1 / (p : ℝ)| ≤
      m ^ (4 * h + 2) * V := by
    have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => abs_nonneg _).trans hV
    calc _ ≤ ∑ _D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ m ^ (4 * h + 2)), V :=
          sum_le_sum fun D hD => hrem D (mem_filter.1 hD).1
      _ = #(P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ m ^ (4 * h + 2))) * V := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ m ^ (4 * h + 2) * V :=
          mul_le_mul_of_nonneg_right (card_powerset_prod_le hPp (by positivity)) hV0
  have hsieve := hBS objs f P m X' (fun u _ => hf u) hm (fun p hp =>
    ⟨hPp p hp, (h𝔅 p (h𝔅' p (mem_sdiff.1 hp).1).1).2⟩) hX'0 h heven hh
  rw [hset, hmain] at hsieve
  have hw0 : 0 ≤ progMain N r ℓ f * modelWeight 𝔅' S :=
    mul_nonneg hX0 (modelWeight_nonneg (fun p hp => (h𝔅p p (h𝔅' p hp).1).pos) S)
  have hrem0 : 0 ≤ ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ m ^ (4 * h + 2)),
      |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u), f u - X' * ∏ p ∈ D, 1 / (p : ℝ)| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have h1 : KB * exp (-(h : ℝ)) * (progMain N r ℓ f * modelWeight 𝔅' S) ≤
      |KB| * exp (-(h : ℝ)) * (progMain N r ℓ f * modelWeight 𝔅' S) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) hw0
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self KB) hrem0
  have h3 := mul_le_mul_of_nonneg_left hsum (abs_nonneg KB)
  calc _ ≤ _ := hsieve
    _ ≤ _ := by linarith
lemma modelWeight_le_inv_prod {A: Finset ℕ} (hA: ∀ p ∈ A, 0 < p) (S: Finset ℕ) :
    modelWeight A S ≤ 1 / ∏ p ∈ S, (p : ℝ) := by
  rw [modelWeight, one_div, ← prod_inv_distrib]
  have h1 : ∏ p ∈ A \ S, (1 - (1 : ℝ) / p) ≤ 1 := prod_le_one₀ (fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hA p (mem_sdiff.1 hp).1
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this) fun p _ => by
      have : 0 ≤ (1 : ℝ) / p := by positivity
      linarith
  have h0 : 0 ≤ ∏ p ∈ S, (1 : ℝ) / p := prod_nonneg fun p _ => by positivity
  calc (∏ p ∈ S, (1 : ℝ) / p) * ∏ p ∈ A \ S, (1 - (1 : ℝ) / p) ≤ (∏ p ∈ S, (1 : ℝ) / p) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = ∏ p ∈ S, (p : ℝ)⁻¹ := by simp
lemma sum_small_fibers_le {h₀: ℕ} {KB: ℝ} (hBS: DvdSieve h₀ KB) {𝔅: Finset ℕ} {m: ℝ}
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m) (hm : 1 ≤ m) {N r ℓ : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hrℓ : Nat.Coprime r ℓ) (hℓ𝔅 : ∀ p ∈ 𝔅, ¬ p ∣ ℓ) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ u, 0 ≤ f u) {V : ℝ} (hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ V) {h : ℕ}
    (heven : Even h) (hh : h₀ ≤ h) {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) :
    ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ bandCoprime 𝔅 r ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀),
        |fiberSum 𝔅 N r ℓ f S - progMain N r ℓ f * modelWeight 𝔅 S| ≤
      progMain N r ℓ f * (|KB| * exp (-(h : ℝ)) + ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p) +
        Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) := by
  set 𝔅' := bandCoprime 𝔅 r
  set Q := 𝔅.powerset.filter (fun S => S ⊆ 𝔅' ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀)
  set X := progMain N r ℓ f
  set σ := ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p
  have h𝔅p : ∀ p ∈ 𝔅, p.Prime := fun p hp => (h𝔅 p hp).1
  have h𝔅'0 : ∀ p ∈ 𝔅', 0 < p := fun p hp => (h𝔅p p (mem_sdiff.1 hp).1).pos
  have hX0 : 0 ≤ X := by
    simp only [X, progMain]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
  have hR : 𝔅.filter (· ∣ r) ⊆ 𝔅 := filter_subset _ _
  have hw : ∀ S ∈ Q, |X * modelWeight 𝔅' S - X * modelWeight 𝔅 S| ≤
      X * modelWeight 𝔅' S * σ := by
    intro S hS
    have hS' := (mem_filter.1 hS).2.1
    have hsd : modelWeight 𝔅 S = modelWeight 𝔅' S * ∏ p ∈ 𝔅.filter (· ∣ r), (1 - (1 : ℝ) / p) :=
      modelWeight_sdiff hR hS'
    rw [hsd]
    have h0 : 0 ≤ modelWeight 𝔅' S := modelWeight_nonneg h𝔅'0 S
    have hprod := prod_mem_unit (𝔅.filter (· ∣ r)) (fun p => 1 - (1 : ℝ) / p) fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (h𝔅p p (mem_filter.1 hp).1).one_lt.le
      constructor
      · rw [sub_nonneg, div_le_one (by linarith)]
        exact this
      · have : 0 ≤ (1 : ℝ) / p := by positivity
        linarith
    have h1 := one_sub_prod_one_sub_le (𝔅.filter (· ∣ r)) (fun p => (1 : ℝ) / p) fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (h𝔅p p (mem_filter.1 hp).1).one_lt.le
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
    rw [show X * modelWeight 𝔅' S - X * (modelWeight 𝔅' S * ∏ p ∈ 𝔅.filter (· ∣ r),
        (1 - (1 : ℝ) / p)) = X * modelWeight 𝔅' S * (1 - ∏ p ∈ 𝔅.filter (· ∣ r),
        (1 - (1 : ℝ) / p)) by ring, abs_mul, abs_of_nonneg (mul_nonneg hX0 h0),
      abs_of_nonneg (by linarith [hprod.2])]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hX0 h0)
  have hterm : ∀ S ∈ Q, |fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S| ≤
      (|KB| * exp (-(h : ℝ)) + σ) * (X * modelWeight 𝔅' S) + |KB| * (m ^ (4 * h + 2) * V) := by
    intro S hS
    have h1 := abs_fiberSum_sub_le hBS h𝔅 hm hr hℓ hrℓ hℓ𝔅 hf0 hf hV heven hh
      (mem_filter.1 hS).2.1
    have h2 := hw S hS
    have h3 := abs_sub_le (fiberSum 𝔅 N r ℓ f S) (X * modelWeight 𝔅' S) (X * modelWeight 𝔅 S)
    nlinarith
  have hsumw : ∑ S ∈ Q, X * modelWeight 𝔅' S ≤ X := by
    rw [← mul_sum]
    refine mul_le_of_le_one_right hX0 ?_
    rw [← sum_modelWeight 𝔅']
    exact sum_le_sum_of_subset_of_nonneg (fun S hS => mem_powerset.2 (mem_filter.1 hS).2.1)
      fun S _ _ => modelWeight_nonneg h𝔅'0 S
  have hQ : (#Q : ℝ) ≤ Y₀ := by
    refine le_trans ?_ (card_powerset_prod_le h𝔅p (by linarith))
    refine Nat.cast_le.2 (card_le_card fun S hS => ?_)
    obtain ⟨hS𝔅, -, hSY⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨hS𝔅, ?_⟩
    push_cast
    exact hSY
  have hc0 : 0 ≤ |KB| * exp (-(h : ℝ)) + σ := add_nonneg (by positivity)
    (sum_nonneg fun p _ => by positivity)
  have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => abs_nonneg _).trans hV
  calc _ ≤ ∑ S ∈ Q, ((|KB| * exp (-(h : ℝ)) + σ) * (X * modelWeight 𝔅' S) +
        |KB| * (m ^ (4 * h + 2) * V)) := sum_le_sum hterm
    _ = (|KB| * exp (-(h : ℝ)) + σ) * ∑ S ∈ Q, X * modelWeight 𝔅' S +
        #Q * (|KB| * (m ^ (4 * h + 2) * V)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (|KB| * exp (-(h : ℝ)) + σ) * X + Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) := add_le_add (mul_le_mul_of_nonneg_left hsumw hc0)
          (mul_le_mul_of_nonneg_right hQ (by positivity))
    _ = _ := by ring
lemma sum_large_fibers_le {𝔅: Finset ℕ} {m: ℝ} (h𝔅: ∀ p ∈ 𝔅, p.Prime ∧ (p: ℝ) ≤ m)
    (hm : 1 ≤ m) {N r ℓ : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ) (hℓ𝔅 : ∀ p ∈ 𝔅, ¬ p ∣ ℓ) {f : ℕ → ℝ}
    (hf : ∀ u, 0 ≤ f u) {M₀ : ℝ} (hfM : ∀ u, f u ≤ M₀) {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) :
    ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ bandCoprime 𝔅 r ∧ Y₀ < ∏ p ∈ S, (p : ℝ)),
        |fiberSum 𝔅 N r ℓ f S - progMain N r ℓ f * modelWeight 𝔅 S| ≤
      M₀ * (N / ((r * ℓ : ℕ) : ℝ) *
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ) + Y₀ * m) +
        progMain N r ℓ f *
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ) := by
  set Q := 𝔅.powerset.filter (fun S => S ⊆ bandCoprime 𝔅 r ∧ Y₀ < ∏ p ∈ S, (p : ℝ))
  set X := progMain N r ℓ f
  have h𝔅0 : ∀ p ∈ 𝔅, 0 < p := fun p hp => (h𝔅 p hp).1.pos
  have hX0 : 0 ≤ X := by
    simp only [X, progMain]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
  have hM0 : 0 ≤ M₀ := (hf 0).trans (hfM 0)
  have hN0 : ∀ S, 0 ≤ fiberSum 𝔅 N r ℓ f S := fun S => sum_nonneg fun u _ => hf u
  have hterm : ∀ S ∈ Q, |fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S| ≤
      fiberSum 𝔅 N r ℓ f S + X * (1 / ∏ p ∈ S, (p : ℝ)) := by
    intro S _
    have h1 := mul_le_mul_of_nonneg_left (modelWeight_le_inv_prod h𝔅0 S) hX0
    have h2 := mul_nonneg hX0 (modelWeight_nonneg h𝔅0 S)
    rw [abs_le]
    constructor <;> linarith [hN0 S]
  have hfib : ∑ S ∈ Q, fiberSum 𝔅 N r ℓ f S ≤
      ∑ u ∈ (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)), f u := by
    have h1 : ∑ S ∈ Q, fiberSum 𝔅 N r ℓ f S =
        ∑ u ∈ (progSet N r ℓ).filter (fun u => bandSet 𝔅 u ∈ Q), f u := by
      rw [← sum_fiberwise_of_maps_to (g := bandSet 𝔅) (t := Q) fun u hu => (mem_filter.1 hu).2]
      refine sum_congr rfl fun S hS => ?_
      rw [fiberSum, filter_filter]
      congr 1
      ext u
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 ▸ hS, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
    rw [h1]
    exact sum_le_sum_of_subset_of_nonneg (fun u hu => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨h1, (mem_filter.1 h2).2.2⟩) fun u _ _ => hf u
  have hcount := card_large_bandSet_le h𝔅 hm (N := N) hr hℓ hℓ𝔅 hY₀
  have hu : ∑ u ∈ (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)), f u ≤
      M₀ * #((progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ))) := by
    calc _ ≤ ∑ _u ∈ (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)), M₀ :=
          sum_le_sum fun u _ => hfM u
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hset : (progSet N r ℓ).filter (fun u => Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ)) =
      (Icc 1 N).filter fun u => (r ∣ u + 1 ∧ ℓ ∣ u) ∧ Y₀ < ∏ p ∈ bandSet 𝔅 u, (p : ℝ) := by
    rw [progSet, filter_filter]
  rw [← hset] at hcount
  have hτ : ∑ S ∈ Q, X * (1 / ∏ p ∈ S, (p : ℝ)) ≤
      X * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
        1 / ∏ p ∈ S, (p : ℝ) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_)
      fun S _ _ => by positivity) hX0
    obtain ⟨h1, -, h2⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨h1, h2⟩
  calc _ ≤ ∑ S ∈ Q, (fiberSum 𝔅 N r ℓ f S + X * (1 / ∏ p ∈ S, (p : ℝ))) := sum_le_sum hterm
    _ = ∑ S ∈ Q, fiberSum 𝔅 N r ℓ f S + ∑ S ∈ Q, X * (1 / ∏ p ∈ S, (p : ℝ)) := sum_add_distrib
    _ ≤ _ := add_le_add (hfib.trans (hu.trans (mul_le_mul_of_nonneg_left hcount hM0))) hτ
lemma abs_sum_bandSet_sub_le {h₀: ℕ} {KB: ℝ} (hBS: DvdSieve h₀ KB) {𝔅: Finset ℕ} {m: ℝ}
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m) (hm : 1 ≤ m) {N r ℓ : ℕ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hrℓ : Nat.Coprime r ℓ) (hℓ𝔅 : ∀ p ∈ 𝔅, ¬ p ∣ ℓ) {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ u, 0 ≤ f u) {M₀ : ℝ} (hfM : ∀ u, f u ≤ M₀) {V : ℝ}
    (hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ V) {h : ℕ} (heven : Even h) (hh : h₀ ≤ h)
    {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) (Ĥ : Finset ℕ → ℝ) (hĤ : ∀ S, |Ĥ S| ≤ 1) :
    |∑ u ∈ progSet N r ℓ, f u * Ĥ (bandSet 𝔅 u) - progMain N r ℓ f * modelMean 𝔅 Ĥ| ≤
      progMain N r ℓ f * (|KB| * exp (-(h : ℝ)) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p +
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ)) +
        Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) +
        M₀ * (N / ((r * ℓ : ℕ) : ℝ) *
          ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
            1 / ∏ p ∈ S, (p : ℝ) + Y₀ * m) := by
  set X := progMain N r ℓ f
  set 𝔅' := bandCoprime 𝔅 r
  set g : Finset ℕ → ℝ := fun S => |fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S|
  have h𝔅p : ∀ p ∈ 𝔅, p.Prime := fun p hp => (h𝔅 p hp).1
  have h𝔅0 : ∀ p ∈ 𝔅, 0 < p := fun p hp => (h𝔅p p hp).pos
  have hX0 : 0 ≤ X := by
    simp only [X, progMain]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
  have h1 : |∑ u ∈ progSet N r ℓ, f u * Ĥ (bandSet 𝔅 u) - X * modelMean 𝔅 Ĥ| ≤
      ∑ S ∈ 𝔅.powerset, g S := by
    rw [sum_progSet_eq_sum_fiberSum, modelMean, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    rw [show fiberSum 𝔅 N r ℓ f S * Ĥ S - X * (modelWeight 𝔅 S * Ĥ S) =
      (fiberSum 𝔅 N r ℓ f S - X * modelWeight 𝔅 S) * Ĥ S by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hĤ S)
  have hsplit : ∑ S ∈ 𝔅.powerset, g S =
      ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), g S +
        ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ 𝔅' ∧ ∏ p ∈ S, (p : ℝ) ≤ Y₀), g S +
        ∑ S ∈ 𝔅.powerset.filter (fun S => S ⊆ 𝔅' ∧ Y₀ < ∏ p ∈ S, (p : ℝ)), g S := by
    rw [← sum_filter_add_sum_filter_not 𝔅.powerset (fun S => S ⊆ 𝔅'),
      ← sum_filter_add_sum_filter_not (𝔅.powerset.filter (fun S => S ⊆ 𝔅'))
        (fun S => ∏ p ∈ S, (p : ℝ) ≤ Y₀), filter_filter, filter_filter]
    simp only [not_le]
    ring
  have hQ₁ : ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), g S ≤
      X * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p := by
    calc ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), g S
        = ∑ S ∈ 𝔅.powerset.filter (fun S => ¬ S ⊆ 𝔅'), X * modelWeight 𝔅 S := by
          refine sum_congr rfl fun S hS => ?_
          obtain ⟨hS𝔅, hS'⟩ := mem_filter.1 hS
          simp only [g]
          rw [fiberSum_eq_zero h𝔅p f hS' (mem_powerset.1 hS𝔅), zero_sub, abs_neg,
            abs_of_nonneg (mul_nonneg hX0 (modelWeight_nonneg h𝔅0 S))]
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_modelWeight_not_subset_le h𝔅0 r) hX0
  have hQ₂ := sum_small_fibers_le hBS h𝔅 hm hr hℓ hrℓ hℓ𝔅 hf0 hf hV heven hh hY₀
  have hQ₃ := sum_large_fibers_le h𝔅 hm (N := N) hr hℓ hℓ𝔅 hf hfM hY₀
  rw [hsplit] at h1
  refine h1.trans ?_
  simp only [g]
  linarith
lemma sum_inv_prod_gt_le {𝔅: Finset ℕ} {m Y₀: ℝ} (h𝔅: ∀ p ∈ 𝔅, p.Prime ∧ (p: ℝ) ≤ m)
    (hm : 1 < m) (hY₀ : 0 < Y₀) :
    ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)), 1 / ∏ p ∈ S, (p : ℝ) ≤
      exp (-(Real.log Y₀ / Real.log m) + exp 1 * ∑ p ∈ 𝔅, (1 : ℝ) / p) := by
  have hlm : 0 < Real.log m := Real.log_pos hm
  set σ := 1 / Real.log m
  have hσ : 0 < σ := by positivity
  have hp0 : ∀ p ∈ 𝔅, (0 : ℝ) < p := fun p hp => by exact_mod_cast (h𝔅 p hp).1.pos
  have hterm : ∀ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
      1 / ∏ p ∈ S, (p : ℝ) ≤ Y₀ ^ (-σ) * ∏ p ∈ S, ((p : ℝ) ^ σ / p) := by
    intro S hS
    obtain ⟨hS𝔅, hSY⟩ := mem_filter.1 hS
    have hpos : 0 < ∏ p ∈ S, (p : ℝ) := prod_pos fun p hp => hp0 p (mem_powerset.1 hS𝔅 hp)
    rw [prod_div_distrib, Real.finsetProd_rpow _ _ (fun p hp =>
      (hp0 p (mem_powerset.1 hS𝔅 hp)).le)]
    have h1 : Y₀ ^ σ ≤ (∏ p ∈ S, (p : ℝ)) ^ σ := Real.rpow_le_rpow hY₀.le hSY.le hσ.le
    rw [rpow_neg hY₀.le, ← mul_div_assoc, inv_mul_eq_div, div_div, le_div_iff₀ (by positivity),
      one_div_mul_eq_div, div_le_iff₀ hpos]
    nlinarith [rpow_pos_of_pos hY₀ σ]
  have hsum : ∑ S ∈ 𝔅.powerset, ∏ p ∈ S, ((p : ℝ) ^ σ / p) = ∏ p ∈ 𝔅, ((p : ℝ) ^ σ / p + 1) := by
    rw [prod_add]
    simp
  have hfac : ∀ p ∈ 𝔅, (p : ℝ) ^ σ / p + 1 ≤ exp (exp 1 * (1 / p)) := by
    intro p hp
    have hpm : (p : ℝ) ^ σ ≤ exp 1 := by
      rw [rpow_def_of_pos (hp0 p hp)]
      refine exp_le_exp.2 ?_
      rw [show σ = 1 / Real.log m from rfl, mul_one_div, div_le_one hlm]
      exact Real.log_le_log (hp0 p hp) (h𝔅 p hp).2
    have := add_one_le_exp (exp 1 * (1 / (p : ℝ)))
    have : (p : ℝ) ^ σ / p ≤ exp 1 * (1 / p) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hpm (by have := hp0 p hp; positivity)
    linarith
  calc _ ≤ ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
        Y₀ ^ (-σ) * ∏ p ∈ S, ((p : ℝ) ^ σ / p) := sum_le_sum hterm
    _ ≤ ∑ S ∈ 𝔅.powerset, Y₀ ^ (-σ) * ∏ p ∈ S, ((p : ℝ) ^ σ / p) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ => mul_nonneg
          (by positivity) (prod_nonneg fun p hp => by
            have := hp0 p (mem_powerset.1 hS hp)
            positivity)
    _ = Y₀ ^ (-σ) * ∏ p ∈ 𝔅, ((p : ℝ) ^ σ / p + 1) := by rw [← mul_sum, hsum]
    _ ≤ Y₀ ^ (-σ) * ∏ p ∈ 𝔅, exp (exp 1 * (1 / p)) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p hp => by
          have := hp0 p hp
          positivity) hfac) (by positivity)
    _ = _ := by
        rw [← exp_sum, ← mul_sum, rpow_def_of_pos hY₀, ← exp_add]
        congr 1
        simp only [σ]
        ring
lemma sum_filter_mul_sum_eq {ι: Type*} (S: Finset ι) (ℓ: ι → ℕ) (b: ι → ℝ) (N r: ℕ)
    (f H : ℕ → ℝ) :
    ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u =
      ∑ i ∈ S, b i * ∑ u ∈ progSet N r (ℓ i), f u * H u := by
  calc ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u
      = ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), ∑ i ∈ S,
          (if ℓ i ∣ u then b i * (f u * H u) else 0) := by
        refine sum_congr rfl fun u _ => ?_
        rw [sum_filter, mul_sum, sum_mul]
        exact sum_congr rfl fun i _ => by split_ifs <;> ring
    _ = ∑ i ∈ S, ∑ u ∈ (Icc 1 N).filter (r ∣ · + 1),
          (if ℓ i ∣ u then b i * (f u * H u) else 0) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, filter_filter, ← mul_sum]
        rfl
lemma sum_progression_le {h₀: ℕ} {KB: ℝ} (hBS: DvdSieve h₀ KB) {𝔅: Finset ℕ} {m: ℝ}
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m) (hm : 1 ≤ m) {N R : ℕ} {ι : Type*} (S : Finset ι)
    (ℓ : ι → ℕ) (b : ι → ℝ) (hℓ : ∀ i ∈ S, 0 < ℓ i)
    (hrℓ : ∀ r ∈ Icc 1 R, ∀ i ∈ S, Nat.Coprime r (ℓ i)) (hℓ𝔅 : ∀ i ∈ S, ∀ p ∈ 𝔅, ¬ p ∣ ℓ i)
    (hb : ∀ i ∈ S, |b i| ≤ 1) {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : ∀ u, 0 ≤ f u) {M₀ : ℝ}
    (hfM : ∀ u, f u ≤ M₀) {V : ℝ} (hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ V) {h : ℕ}
    (heven : Even h) (hh : h₀ ≤ h) {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) (H : ℕ → ℝ)
    (hH : ∀ n, |H n| ≤ 1) (hHb : ∀ n, H n = H (∏ p ∈ bandSet 𝔅 n, p)) {δ HR Λ : ℝ}
    (hδ : ∀ r ∈ Icc 1 R, |KB| * exp (-(h : ℝ)) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p +
      2 * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
        1 / ∏ p ∈ S, (p : ℝ) ≤ δ)
    (hδ0 : 0 ≤ δ) (hHR : ∑ r ∈ Icc 1 R, (1 : ℝ) / r ≤ HR) (hΛ : ∑ i ∈ S, (1 : ℝ) / ℓ i ≤ Λ) :
    ∑ r ∈ Icc 1 R, |∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u -
        ∑ i ∈ S, b i * (progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p))| ≤
      N * M₀ * HR * Λ * δ + R * #S * (Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) + M₀ * (Y₀ * m)) := by
  have hM0 : 0 ≤ M₀ := (hf 0).trans (hfM 0)
  set τ := ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
    1 / ∏ p ∈ S, (p : ℝ)
  set E₀ := Y₀ * (|KB| * (m ^ (4 * h + 2) * V)) + M₀ * (Y₀ * m)
  have hτ0 : 0 ≤ τ := sum_nonneg fun S _ => div_nonneg zero_le_one
    (prod_nonneg fun p _ => Nat.cast_nonneg p)
  have hpair : ∀ r ∈ Icc 1 R, ∀ i ∈ S,
      |∑ u ∈ progSet N r (ℓ i), f u * H u -
        progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p)| ≤
      N * M₀ * (1 / r) * (1 / ℓ i) * δ + E₀ := by
    intro r hr i hi
    have hr0 : 0 < r := (mem_Icc.1 hr).1
    have h1 := abs_sum_bandSet_sub_le hBS h𝔅 hm (N := N) hr0 (hℓ i hi) (hrℓ r hr i hi)
      (hℓ𝔅 i hi) hf0 hf hfM hV heven hh hY₀ (fun T => H (∏ p ∈ T, p)) fun T => hH _
    have hsum : ∑ u ∈ progSet N r (ℓ i), f u * H u =
        ∑ u ∈ progSet N r (ℓ i), f u * H (∏ p ∈ bandSet 𝔅 u, p) :=
      sum_congr rfl fun u _ => by rw [← hHb u]
    rw [hsum]
    have hX : progMain N r (ℓ i) f ≤ N * M₀ * (1 / r) * (1 / ℓ i) := by
      rw [progMain]
      calc 1 / ((r * ℓ i : ℕ) : ℝ) * ∑ u ∈ Icc 1 N, f u ≤
          1 / ((r * ℓ i : ℕ) : ℝ) * ∑ _u ∈ Icc 1 N, M₀ :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => hfM u) (by positivity)
        _ = _ := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          field_simp
    have hX0 : 0 ≤ progMain N r (ℓ i) f := by
      rw [progMain]
      exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hf u)
    have hNr : (N : ℝ) / ((r * ℓ i : ℕ) : ℝ) = N * (1 / r) * (1 / ℓ i) := by
      push_cast
      field_simp
    have hd := hδ r hr
    have hd0 : 0 ≤ |KB| * exp (-(h : ℝ)) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ := by
      have : 0 ≤ ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p := sum_nonneg fun p _ => by positivity
      positivity
    have e1 : progMain N r (ℓ i) f * (|KB| * exp (-(h : ℝ)) +
        2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) ≤
        N * M₀ * (1 / r) * (1 / ℓ i) * (|KB| * exp (-(h : ℝ)) +
        2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) := mul_le_mul_of_nonneg_right hX hd0
    have e2 : M₀ * (N / ((r * ℓ i : ℕ) : ℝ) * τ) = N * M₀ * (1 / r) * (1 / ℓ i) * τ := by
      rw [hNr]
      ring
    have e3 : N * M₀ * (1 / r) * (1 / ℓ i) * (|KB| * exp (-(h : ℝ)) +
        2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) + N * M₀ * (1 / r) * (1 / ℓ i) * τ ≤
        N * M₀ * (1 / r) * (1 / ℓ i) * δ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ _ := h1
      _ = progMain N r (ℓ i) f * (|KB| * exp (-(h : ℝ)) +
          2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p + τ) + M₀ * (N / ((r * ℓ i : ℕ) : ℝ) * τ) +
          E₀ := by ring
      _ ≤ _ := by linarith
  have hr_term : ∀ r ∈ Icc 1 R,
      |∑ u ∈ (Icc 1 N).filter (r ∣ · + 1), f u * (∑ i ∈ S with ℓ i ∣ u, b i) * H u -
        ∑ i ∈ S, b i * (progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p))| ≤
      N * M₀ * (1 / r) * Λ * δ + #S * E₀ := by
    intro r hr
    rw [sum_filter_mul_sum_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ S, |b i * ∑ u ∈ progSet N r (ℓ i), f u * H u -
          b i * (progMain N r (ℓ i) f * modelMean 𝔅 fun T => H (∏ p ∈ T, p))|
        ≤ ∑ i ∈ S, (N * M₀ * (1 / r) * (1 / ℓ i) * δ + E₀) := by
          refine sum_le_sum fun i hi => ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hb i hi) |>.trans (hpair r hr i hi)
      _ = N * M₀ * (1 / r) * δ * ∑ i ∈ S, (1 : ℝ) / ℓ i + #S * E₀ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
          congr 1
          exact sum_congr rfl fun i _ => by ring
      _ ≤ N * M₀ * (1 / r) * δ * Λ + #S * E₀ := by
          gcongr
      _ = _ := by ring
  have hE₀ : 0 ≤ E₀ := by
    have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => abs_nonneg _).trans hV
    positivity
  have hΛ0 : 0 ≤ Λ := (sum_nonneg fun i _ => by positivity).trans hΛ
  calc _ ≤ ∑ r ∈ Icc 1 R, (N * M₀ * (1 / r) * Λ * δ + #S * E₀) := sum_le_sum hr_term
    _ = N * M₀ * Λ * δ * ∑ r ∈ Icc 1 R, (1 : ℝ) / r + R * #S * E₀ := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_sum]
        congr 1
        · exact sum_congr rfl fun r _ => by ring
        · ring
    _ ≤ N * M₀ * Λ * δ * HR + R * #S * E₀ := by
        gcongr
    _ = _ := by ring
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
def cutoffMass (κ x: ℝ) (Φ: ℝ → ℝ): ℝ :=
  (∑ n ∈ Icc 1 ⌊κ * x⌋₊, Φ (n / x)) / x
lemma abs_le_of_isCutoff {κ CΦ: ℝ} {M: ℕ → ℝ} {x: ℝ} {Φ: ℝ → ℝ}
    (hΦ : IsCutoff κ CΦ M x Φ) (y : ℝ) : |Φ y| ≤ M 0 := by
  have := hΦ.2.2.2 0 y
  rwa [iteratedDeriv_zero, Nat.cast_zero, mul_zero, rpow_zero, mul_one] at this
lemma cutoffMass_nonneg {κ CΦ: ℝ} {M: ℕ → ℝ} {x: ℝ} {Φ: ℝ → ℝ} (hx: 0 < x)
    (hΦ : IsCutoff κ CΦ M x Φ) : 0 ≤ cutoffMass κ x Φ :=
  div_nonneg (sum_nonneg fun _ _ => hΦ.2.1 _) hx.le
lemma cutoffMass_le {κ CΦ: ℝ} {M: ℕ → ℝ} {x: ℝ} {Φ: ℝ → ℝ} (hκ: 1 < κ) (hx: 0 < x)
    (hΦ : IsCutoff κ CΦ M x Φ) : cutoffMass κ x Φ ≤ κ * M 0 := by
  have hM : 0 ≤ M 0 := (abs_nonneg _).trans (abs_le_of_isCutoff hΦ 0)
  rw [cutoffMass, div_le_iff₀ hx]
  calc ∑ n ∈ Icc 1 ⌊κ * x⌋₊, Φ (n / x) ≤ ∑ _n ∈ Icc 1 ⌊κ * x⌋₊, M 0 :=
        sum_le_sum fun n _ => (le_abs_self _).trans (abs_le_of_isCutoff hΦ _)
    _ = ⌊κ * x⌋₊ * M 0 := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ κ * x * M 0 := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hM
    _ = κ * M 0 * x := by ring
lemma sum_Icc_inv_le (R: ℕ): ∑ r ∈ Icc 1 R, (1: ℝ) / r ≤ 1 + Real.log R := by
  have h := harmonic_le_one_add_log R
  have he : ∀ n : ℕ, ((harmonic n : ℚ) : ℝ) = ∑ r ∈ Icc 1 n, (1 : ℝ) / r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [harmonic_succ, sum_Icc_succ_top (by omega), ← ih]
      push_cast
      ring
  rw [← he R]
  exact h
lemma sum_inv_dvd_le {𝔅: Finset ℕ} {x: ℝ} (hx: 1 < x) (hL1: 1 ≤ Real.log x)
    (h𝔅 : ∀ p ∈ 𝔅, p.Prime ∧ exp (Real.log x ^ (11 / 100 : ℝ)) ≤ p) {r : ℕ} (hr : 0 < r)
    (hrx : (r : ℝ) ≤ x) :
    ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p ≤
      Real.log x * exp (-Real.log x ^ (11 / 100 : ℝ)) := by
  set F := 𝔅.filter (· ∣ r)
  set q := exp (Real.log x ^ (11 / 100 : ℝ))
  have hL : 0 < Real.log x := Real.log_pos hx
  have hq : 0 < q := exp_pos _
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (h𝔅 p (mem_filter.1 hp).1).1
  have hdvd : ∏ p ∈ F, p ∣ r := prod_primes_dvd r (fun p hp => (hFp p hp).prime)
    fun p hp => (mem_filter.1 hp).2
  have hle : (∏ p ∈ F, (p : ℝ)) ≤ x := by
    have : ((∏ p ∈ F, p : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr hdvd
    push_cast at this
    linarith
  have hlo : q ^ #F ≤ ∏ p ∈ F, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hq.le) fun p hp => (h𝔅 p (mem_filter.1 hp).1).2
  have hcard : (#F : ℝ) ≤ Real.log x := by
    have h1 : (#F : ℝ) * Real.log x ^ (11 / 100 : ℝ) ≤ Real.log x := by
      have := Real.log_le_log (by positivity) (hlo.trans hle)
      rwa [Real.log_pow, Real.log_exp] at this
    have h2 : 1 ≤ Real.log x ^ (11 / 100 : ℝ) := one_le_rpow hL1 (by norm_num)
    nlinarith [(Nat.cast_nonneg #F : (0 : ℝ) ≤ #F)]
  calc ∑ p ∈ F, (1 : ℝ) / p ≤ ∑ _p ∈ F, 1 / q := sum_le_sum fun p hp => by
        have := (h𝔅 p (mem_filter.1 hp).1).2
        exact one_div_le_one_div_of_le hq this
    _ = #F * (1 / q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.log x * (1 / q) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [exp_neg, one_div]
lemma sum_biUnion_le_sum {ι: Type*} [DecidableEq ι] (s: Finset ι) (t: ι → Finset ℕ)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) : ∑ p ∈ s.biUnion t, g p ≤ ∑ i ∈ s, ∑ p ∈ t i, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := g)
    have h0 : 0 ≤ ∑ p ∈ t i ∩ s.biUnion t, g p := sum_nonneg fun p _ => hg p
    linarith
lemma eventually_inertBands_bounds {K: ℕ} (hK: 1 ≤ K) (CN: ℝ): ∀ᶠ x: ℝ in atTop,
    (∀ p ∈ inertBands K CN x, p.Prime ∧ exp (Real.log x ^ (11 / 100 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ exp (2 * Real.log x ^ (1 / 5 : ℝ))) ∧
    ∑ p ∈ inertBands K CN x, (1 : ℝ) / p ≤ logLog x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [eventually_inertExponent_mem hK CN, eventually_harmonicMass_inert hK CN,
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_mul_logLogLog_le (|CN| + K),
    tendsto_logLog.eventually_ge_atTop 1]
    with x ha hV hL hT hT1
  have hs0 : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact log_nonneg hT1
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨ci, hci, hpb⟩ := mem_biUnion.1 hp
    obtain ⟨hc, hi⟩ := mem_product.1 hci
    obtain ⟨ha1, ha2⟩ := ha ci.1 (mem_range.1 hc) ci.2 (mem_range.1 hi)
    obtain ⟨hlo, hhi⟩ := le_of_mem_band hpb
    refine ⟨prime_of_mem_band hpb, le_trans (exp_le_exp.2 ?_) hlo, hhi.trans (exp_le_exp.2 ?_)⟩
    · exact rpow_le_rpow_of_exponent_le hL ha1
    · have := rpow_le_rpow_of_exponent_le hL ha2
      linarith
  · refine (sum_biUnion_le_sum _ _ _ fun p => by positivity).trans ?_
    calc ∑ ci ∈ range K ×ˢ range (inertPerCluster K CN x),
          ∑ p ∈ band x (inertExponent K x ci.1 ci.2), (1 : ℝ) / p
        ≤ ∑ _ci ∈ range K ×ˢ range (inertPerCluster K CN x), (1 : ℝ) := sum_le_sum fun ci hci => by
          obtain ⟨hc, hi⟩ := mem_product.1 hci
          exact (hV ci.1 (mem_range.1 hc) ci.2 (mem_range.1 hi)).2
      _ = K * inertPerCluster K CN x := by
          rw [sum_const, card_product, card_range, card_range, nsmul_one]
          push_cast
          ring
      _ ≤ K * (|CN| / K * logLogLog x + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0.le
          have := Nat.ceil_lt_add_one (show 0 ≤ |CN| * logLogLog x / K by positivity)
          have h1 : (inertPerCluster K CN x : ℝ) ≤ ⌈|CN| * logLogLog x / K⌉₊ := by
            exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self CN) hs0) hK0.le)
          have h2 : |CN| * logLogLog x / K = |CN| / K * logLogLog x := by ring
          linarith
      _ = |CN| * logLogLog x + K := by field_simp
      _ ≤ (|CN| + K) * (logLogLog x + 1) := by
          have := mul_nonneg (abs_nonneg CN) hs0
          have := mul_nonneg hK0.le hs0
          nlinarith [abs_nonneg CN]
      _ ≤ logLog x := hT
lemma eventually_progression_savings {c: ℝ} (hc: 0 < c) (h₀: ℕ) {A: ℝ} (hA: 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop,
      exp (2 * Real.log x ^ (1 / 5 : ℝ)) < x ^ (c / logLog x ^ 20) ∧
      A * exp (-((2 * (⌈Real.log x ^ (1 / 10 : ℝ)⌉₊ + h₀) : ℕ) : ℝ)) +
          2 * (Real.log x * exp (-Real.log x ^ (11 / 100 : ℝ))) +
          2 * exp (-(Real.log (x ^ (c / logLog x ^ 20 / 4)) /
            Real.log (exp (2 * Real.log x ^ (1 / 5 : ℝ)))) + exp 1 * logLog x) ≤
        (Real.log x ^ 5)⁻¹ ∧
      x ^ (c / logLog x ^ 20 / 4) * x ^ (1 - c / logLog x ^ 20) *
          (x ^ (c / logLog x ^ 20 / 4) *
            (A * (exp (2 * Real.log x ^ (1 / 5 : ℝ)) ^
              (4 * (2 * (⌈Real.log x ^ (1 / 10 : ℝ)⌉₊ + h₀)) + 2) * Real.log x ^ (1 / 10 : ℝ)) +
              A * exp (2 * Real.log x ^ (1 / 5 : ℝ)))) ≤
        x / Real.log x ^ 2 := by
  have hpow : ∀ (y : ℝ) (n : ℕ), y ^ (n : ℝ) = y ^ n := fun y n => rpow_natCast y n
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop (A + 4),
    tendsto_log_atTop.eventually_ge_atTop 1, tendsto_logLog.eventually_ge_atTop (max c 1),
    eventually_mul_rpow_le_log_rpow (4 / c) 20 (show (0 : ℝ) < 4 / 5 by norm_num),
    eventually_mul_rpow_le_log_rpow 3 1 (show (0 : ℝ) < 1 / 10 by norm_num),
    eventually_mul_rpow_le_log_rpow 7 1 (show (0 : ℝ) < 11 / 100 by norm_num),
    eventually_mul_rpow_le_log_rpow (72 / c) 21 (show (0 : ℝ) < 4 / 5 by norm_num),
    eventually_mul_rpow_le_log_rpow 3 1 (show (0 : ℝ) < 3 / 10 by norm_num),
    eventually_mul_rpow_le_log_rpow (2 * (16 * h₀ + 38) / c) 20 (show (0 : ℝ) < 7 / 10 by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 10 by norm_num)).comp tendsto_log_atTop
      |>.eventually_ge_atTop (Real.log (2 * A + 1))]
    with x hx hLA hL1 hT hS1 hS2a hS2b hS2c hS3a hS3b hS3c
  set L := Real.log x
  set T := logLog x
  have hL0 : 0 < L := by linarith
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  have hTc : c ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  rw [rpow_one] at hS2a hS2b hS3a
  have hT20 : 0 < T ^ (20 : ℝ) := by positivity
  set ε := c / T ^ 20
  have hεT : ε = c / T ^ (20 : ℝ) := by rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, hpow]
  have hε0 : 0 < ε := by positivity
  have hexpT : ∀ k : ℝ, exp (-(k * T)) = (L ^ k)⁻¹ := fun k => by
    rw [exp_neg, log_rpow_eq hL0]
  have hL15 : L ^ (1 / 5 : ℝ) * L ^ (4 / 5 : ℝ) = L := by
    rw [← rpow_add hL0]
    norm_num
  have hxε : x ^ ε = exp (ε * L) := by rw [rpow_def_of_pos hx0, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hxε]
    refine exp_lt_exp.2 ?_
    rw [hεT, div_mul_eq_mul_div, lt_div_iff₀ hT20]
    have h1 : 4 * T ^ (20 : ℝ) ≤ c * L ^ (4 / 5 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hS1
      linarith
    have h2 : 0 < L ^ (1 / 5 : ℝ) := by positivity
    nlinarith
  ·
    have hh : 2 * L ^ (1 / 10 : ℝ) ≤ ((2 * (⌈L ^ (1 / 10 : ℝ)⌉₊ + h₀) : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (L ^ (1 / 10 : ℝ))
      have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
      linarith
    have e1 : exp (-((2 * (⌈L ^ (1 / 10 : ℝ)⌉₊ + h₀) : ℕ) : ℝ)) ≤ (L ^ (6 : ℝ))⁻¹ := by
      rw [← hexpT]
      exact exp_le_exp.2 (by linarith)
    have e2 : L * exp (-L ^ (11 / 100 : ℝ)) ≤ (L ^ (6 : ℝ))⁻¹ := by
      have : exp (-L ^ (11 / 100 : ℝ)) ≤ (L ^ (7 : ℝ))⁻¹ := by
        rw [← hexpT]
        exact exp_le_exp.2 (by linarith)
      calc L * exp (-L ^ (11 / 100 : ℝ)) ≤ L * (L ^ (7 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left this hL0.le
        _ = (L ^ (6 : ℝ))⁻¹ := by
            rw [show (7 : ℝ) = 6 + 1 by norm_num, rpow_add hL0, rpow_one]
            field_simp
    have e3 : exp (-(Real.log (x ^ (ε / 4)) / Real.log (exp (2 * L ^ (1 / 5 : ℝ)))) +
        exp 1 * T) ≤ (L ^ (6 : ℝ))⁻¹ := by
      rw [← hexpT, Real.log_rpow hx0, Real.log_exp]
      refine exp_le_exp.2 ?_
      have he : exp 1 < 3 := exp_one_lt_three
      have h2 : 0 < L ^ (1 / 5 : ℝ) := by positivity
      have key : c * L ^ (4 / 5 : ℝ) / (8 * T ^ (20 : ℝ)) * (2 * L ^ (1 / 5 : ℝ)) = ε / 4 * L := by
        rw [hεT]
        conv_rhs => rw [← hL15]
        field_simp
        ring
      have h1 : ε / 4 * L / (2 * L ^ (1 / 5 : ℝ)) = c * L ^ (4 / 5 : ℝ) / (8 * T ^ (20 : ℝ)) := by
        rw [← key]
        field_simp
      rw [h1]
      have h2 : 9 * T * (8 * T ^ (20 : ℝ)) ≤ c * L ^ (4 / 5 : ℝ) := by
        have h3 : T * T ^ (20 : ℝ) = T ^ (21 : ℝ) := by
          rw [show (21 : ℝ) = 1 + 20 by norm_num, rpow_add hT0, rpow_one]
        rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hS2c
        have : 9 * T * (8 * T ^ (20 : ℝ)) = 72 * T ^ (21 : ℝ) := by rw [← h3]; ring
        rw [this, mul_comm c]
        exact hS2c
      have h4 : 9 * T ≤ c * L ^ (4 / 5 : ℝ) / (8 * T ^ (20 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact h2
      nlinarith [exp_pos 1]
    have hL6 : (A + 4) * (L ^ (6 : ℝ))⁻¹ ≤ (L ^ 5)⁻¹ := by
      rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, rpow_add hL0, hpow, rpow_one, mul_inv,
        ← mul_assoc, mul_comm (A + 4), mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [mul_inv_le_iff₀ hL0, one_mul]
      exact hLA
    have hA' : A * exp (-((2 * (⌈L ^ (1 / 10 : ℝ)⌉₊ + h₀) : ℕ) : ℝ)) ≤ A * (L ^ (6 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left e1 hA
    nlinarith
  ·
    set h := 2 * (⌈L ^ (1 / 10 : ℝ)⌉₊ + h₀)
    set m := exp (2 * L ^ (1 / 5 : ℝ))
    have hL10 : 1 ≤ L ^ (1 / 10 : ℝ) := one_le_rpow hL1 (by norm_num)
    have hm1 : 1 ≤ m := one_le_exp (by positivity)
    have hW : A * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) + A * m ≤
        (2 * A + 1) * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) := by
      have h1 : m ≤ m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ) := by
        calc m = m ^ 1 * 1 := by ring
          _ ≤ m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ) :=
            mul_le_mul (pow_le_pow_right₀ hm1 (by omega)) hL10 zero_le_one (by positivity)
      have h2 : 0 ≤ m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ) := by positivity
      nlinarith
    have hh : (h : ℝ) ≤ 2 * (L ^ (1 / 10 : ℝ) + 1 + h₀) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L ^ (1 / 10 : ℝ) by positivity)
      simp only [h]
      push_cast
      linarith
    have hL3 : L ^ (1 / 10 : ℝ) * L ^ (1 / 5 : ℝ) = L ^ (3 / 10 : ℝ) := by
      rw [← rpow_add hL0]
      norm_num
    have hL23 : L ^ (1 / 5 : ℝ) ≤ L ^ (3 / 10 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hmexp : m ^ (4 * h + 2) = exp (((4 * h + 2 : ℕ) : ℝ) * (2 * L ^ (1 / 5 : ℝ))) := by
      rw [← exp_nat_mul]
    have hexp1 : ((4 * h + 2 : ℕ) : ℝ) * (2 * L ^ (1 / 5 : ℝ)) ≤
        (16 * h₀ + 36) * L ^ (3 / 10 : ℝ) := by
      push_cast
      have h0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
      have h5 : 0 ≤ L ^ (1 / 5 : ℝ) := by positivity
      nlinarith
    have hA1 : 2 * A + 1 ≤ exp (L ^ (3 / 10 : ℝ)) := by
      have : Real.log (2 * A + 1) ≤ L ^ (3 / 10 : ℝ) := hS3c
      calc 2 * A + 1 = exp (Real.log (2 * A + 1)) := (exp_log (by linarith)).symm
        _ ≤ _ := exp_le_exp.2 this
    have hL21 : L ^ (1 / 10 : ℝ) * L ^ 2 ≤ exp (L ^ (3 / 10 : ℝ)) := by
      have e : L ^ (1 / 10 : ℝ) * L ^ 2 = exp ((21 / 10) * T) := by
        rw [← log_rpow_eq hL0, ← rpow_natCast, ← rpow_add hL0]
        norm_num
        rfl
      rw [e]
      exact exp_le_exp.2 (by linarith)
    have hfin : (16 * h₀ + 38) * L ^ (3 / 10 : ℝ) ≤ ε * L / 2 := by
      have h1 : L ^ (3 / 10 : ℝ) * L ^ (7 / 10 : ℝ) = L := by
        rw [← rpow_add hL0]
        norm_num
      rw [hεT]
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hS3b
      rw [div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity)]
      have h0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
      have h3 : 0 ≤ L ^ (3 / 10 : ℝ) := by positivity
      calc (16 * h₀ + 38) * L ^ (3 / 10 : ℝ) * (T ^ (20 : ℝ) * 2) =
            L ^ (3 / 10 : ℝ) * (2 * (16 * h₀ + 38) * T ^ (20 : ℝ)) := by ring
        _ ≤ L ^ (3 / 10 : ℝ) * (L ^ (7 / 10 : ℝ) * c) := mul_le_mul_of_nonneg_left hS3b h3
        _ = c * L := by rw [← mul_assoc, h1]; ring
    have hx' : x ^ (ε / 4) * x ^ (1 - ε) * x ^ (ε / 4) * exp (ε * L / 2) = x := by
      rw [← rpow_add hx0, ← rpow_add hx0, rpow_def_of_pos hx0, ← exp_add]
      rw [show L * (ε / 4 + (1 - ε) + ε / 4) + ε * L / 2 = L by ring, exp_log hx0]
    have hbig : (2 * A + 1) * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) * L ^ 2 ≤ exp (ε * L / 2) := by
      calc (2 * A + 1) * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) * L ^ 2 =
            (2 * A + 1) * m ^ (4 * h + 2) * (L ^ (1 / 10 : ℝ) * L ^ 2) := by ring
        _ ≤ exp (L ^ (3 / 10 : ℝ)) * exp ((16 * h₀ + 36) * L ^ (3 / 10 : ℝ)) *
            exp (L ^ (3 / 10 : ℝ)) := by
          rw [hmexp]
          refine mul_le_mul (mul_le_mul hA1 (exp_le_exp.2 hexp1) (exp_pos _).le (exp_pos _).le)
            hL21 (by positivity) (by positivity)
        _ = exp ((16 * h₀ + 38) * L ^ (3 / 10 : ℝ)) := by
          rw [← exp_add, ← exp_add]
          ring_nf
        _ ≤ exp (ε * L / 2) := exp_le_exp.2 hfin
    have hxe : 0 < exp (ε * L / 2) := exp_pos _
    have hY : 0 ≤ x ^ (ε / 4) * x ^ (1 - ε) * x ^ (ε / 4) := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc x ^ (ε / 4) * x ^ (1 - ε) * (x ^ (ε / 4) * (A * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) +
          A * m)) * L ^ 2
        ≤ x ^ (ε / 4) * x ^ (1 - ε) * x ^ (ε / 4) *
          ((2 * A + 1) * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) * L ^ 2) := by
          rw [show x ^ (ε / 4) * x ^ (1 - ε) * (x ^ (ε / 4) * (A * (m ^ (4 * h + 2) *
            L ^ (1 / 10 : ℝ)) + A * m)) * L ^ 2 = x ^ (ε / 4) * x ^ (1 - ε) * x ^ (ε / 4) *
            ((A * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) + A * m) * L ^ 2) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (by positivity)) hY
      _ ≤ x ^ (ε / 4) * x ^ (1 - ε) * x ^ (ε / 4) * exp (ε * L / 2) :=
          mul_le_mul_of_nonneg_left hbig hY
      _ = x := hx'
theorem eventually_progression (h₃: BlockSieve) {K: ℕ} (hK: 1 ≤ K) (CN c κ CΦ: ℝ)
    (M : ℕ → ℝ) (hc : 0 < c) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (ι : Type) (S : Finset ι) (ℓ : ι → ℕ) (b : ι → ℝ)
      (Φ : ℝ → ℝ) (H : ℕ → ℝ),
      IsCutoff κ CΦ M x Φ →
      (∀ i ∈ S, 0 < ℓ i ∧ ∀ p ∈ (ℓ i).primeFactors, x ^ (c / logLog x ^ 20) < p) →
      (#S : ℝ) ≤ x ^ (1 - c / logLog x ^ 20) →
      ∑ i ∈ S, (1 : ℝ) / ℓ i ≤ Real.log x →
      (∀ i ∈ S, |b i| ≤ 1) →
      (∀ n, |H n| ≤ 1) →
      (∀ n, H n = H (bandPart (inertBands K CN x) n)) →
      ∑ r ∈ Icc 1 ⌊x ^ (c / logLog x ^ 20 / 4)⌋₊,
        |∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (r ∣ · + 1),
            Φ (u / x) * (∑ i ∈ S with ℓ i ∣ u, b i) * H u -
          x / r * cutoffMass κ x Φ * (∑ i ∈ S, b i / ℓ i) * divisorModel (inertBands K CN x) H| ≤
        C * x / Real.log x ^ 2 := by
  obtain ⟨h₀, KB, hBS⟩ := exists_dvdSieve h₃
  refine ⟨2 * κ * |M 0| + 1, ?_⟩
  filter_upwards [eventually_inertBands_bounds hK CN,
    eventually_progression_savings hc h₀ (A := |KB| + |M 0|) (by positivity),
    eventually_mul_rpow_le_log_rpow (κ * |M 1|) |CΦ| (show (0 : ℝ) < 1 / 10 by norm_num),
    eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_logLog.eventually_ge_atTop (max c 1)]
    with x ⟨h𝔅, hV𝔅⟩ ⟨hmx, hδ, hrem⟩ hVL hx2 hL hT ι S ℓ b Φ H hΦ hℓ hS hΛ hb hH hHb
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hT1 : 1 ≤ logLog x := (le_max_right _ _).trans hT
  set L := Real.log x
  set T := logLog x
  set ε := c / T ^ 20
  set m := exp (2 * L ^ (1 / 5 : ℝ))
  set h := 2 * (⌈L ^ (1 / 10 : ℝ)⌉₊ + h₀)
  set Y₀ := x ^ (ε / 4)
  set R := ⌊Y₀⌋₊
  set N := ⌊κ * x⌋₊
  set 𝔅 := inertBands K CN x
  set f : ℕ → ℝ := fun u => Φ (u / x)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (le_max_left _ _).trans (hT.trans (le_self_pow₀ hT1 (by norm_num)))
  have hY₀ : 1 ≤ Y₀ := one_le_rpow hx1.le (by positivity)
  have hY₀ε : Y₀ ≤ x ^ ε := rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hm1 : 1 < m := by
    have : 0 < L ^ (1 / 5 : ℝ) := by positivity
    have := add_one_le_exp (2 * L ^ (1 / 5 : ℝ))
    simp only [m]
    linarith
  have h𝔅m : ∀ p ∈ 𝔅, p.Prime ∧ (p : ℝ) ≤ m := fun p hp => ⟨(h𝔅 p hp).1, (h𝔅 p hp).2.2⟩
  have hℓ𝔅 : ∀ i ∈ S, ∀ p ∈ 𝔅, ¬ p ∣ ℓ i := by
    intro i hi p hp hpℓ
    have h1 := (hℓ i hi).2 p (Nat.mem_primeFactors.2 ⟨(h𝔅 p hp).1, hpℓ, (hℓ i hi).1.ne'⟩)
    linarith [(h𝔅 p hp).2.2]
  have hrℓ : ∀ r ∈ Icc 1 R, ∀ i ∈ S, Nat.Coprime r (ℓ i) := by
    intro r hr i hi
    refine Nat.coprime_of_dvd fun p hp hpr hpℓ => ?_
    have h1 := (hℓ i hi).2 p (Nat.mem_primeFactors.2 ⟨hp, hpℓ, (hℓ i hi).1.ne'⟩)
    have h2 : (p : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd (mem_Icc.1 hr).1 hpr
    have h3 : (r : ℝ) ≤ Y₀ := (Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 hr).2
    linarith
  have hf0 : f 0 = 0 := by
    by_contra h0
    have := (hΦ.2.2.1 _ h0).1
    simp only [Nat.cast_zero, zero_div] at this
    linarith [inv_pos.2 (show (0 : ℝ) < κ by linarith)]
  have hf : ∀ u, 0 ≤ f u := fun u => hΦ.2.1 _
  have hfM : ∀ u, f u ≤ |M 0| := fun u =>
    (le_abs_self _).trans ((abs_le_of_isCutoff hΦ _).trans (le_abs_self _))
  have hV : ∑ k ∈ Icc 1 N, |f k - f (k - 1)| ≤ L ^ (1 / 10 : ℝ) := by
    refine (sum_abs_sub_cutoff_le hx0 hΦ N).trans ?_
    have hN : (N : ℝ) ≤ κ * x := Nat.floor_le (by positivity)
    have hTC : T ^ CΦ ≤ T ^ |CΦ| := rpow_le_rpow_of_exponent_le hT1 (le_abs_self _)
    have h1 : M 1 * T ^ CΦ ≤ |M 1| * T ^ |CΦ| :=
      mul_le_mul (le_abs_self _) hTC (by positivity) (abs_nonneg _)
    calc (N : ℝ) * (M 1 * T ^ CΦ / x) ≤ κ * x * (|M 1| * T ^ |CΦ| / x) := by
          rcases le_or_gt 0 (M 1 * T ^ CΦ) with h0 | h0
          · exact mul_le_mul hN (div_le_div_of_nonneg_right h1 hx0.le) (by positivity)
              (by positivity)
          · have : (N : ℝ) * (M 1 * T ^ CΦ / x) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (div_nonpos_of_nonpos_of_nonneg
                h0.le hx0.le)
            exact this.trans (by positivity)
      _ = κ * |M 1| * T ^ |CΦ| := by field_simp
      _ ≤ L ^ (1 / 10 : ℝ) := hVL
  have hδr : ∀ r ∈ Icc 1 R, |KB| * exp (-(h : ℝ)) + 2 * ∑ p ∈ 𝔅.filter (· ∣ r), (1 : ℝ) / p +
      2 * ∑ S ∈ 𝔅.powerset.filter (fun S : Finset ℕ => Y₀ < ∏ p ∈ S, (p : ℝ)),
        1 / ∏ p ∈ S, (p : ℝ) ≤ (L ^ 5)⁻¹ := by
    intro r hr
    have hr0 : 0 < r := (mem_Icc.1 hr).1
    have hrx : (r : ℝ) ≤ x := by
      have h3 : (r : ℝ) ≤ Y₀ := (Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 hr).2
      have : Y₀ ≤ x := by
        calc Y₀ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          _ = x := rpow_one x
      linarith
    have h1 := sum_inv_dvd_le hx1 hL (fun p hp => ⟨(h𝔅 p hp).1, (h𝔅 p hp).2.1⟩) hr0 hrx
    have h2 := sum_inv_prod_gt_le h𝔅m hm1 (show 0 < Y₀ by positivity)
    have h3 : exp (-(Real.log Y₀ / Real.log m) + exp 1 * ∑ p ∈ 𝔅, (1 : ℝ) / p) ≤
        exp (-(Real.log Y₀ / Real.log m) + exp 1 * T) :=
      exp_le_exp.2 (by nlinarith [exp_pos 1])
    have h4 : |KB| * exp (-(h : ℝ)) ≤ (|KB| + |M 0|) * exp (-(h : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (M 0)]) (exp_pos _).le
    linarith
  have hHR : ∑ r ∈ Icc 1 R, (1 : ℝ) / r ≤ 2 * L := by
    refine (sum_Icc_inv_le R).trans ?_
    have : Real.log R ≤ L := by
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        linarith
      · have h1 : (R : ℝ) ≤ x := by
          have := Nat.floor_le (show 0 ≤ Y₀ by positivity)
          have : Y₀ ≤ x := by
            calc Y₀ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1.le (by linarith)
              _ = x := rpow_one x
          linarith
        exact Real.log_le_log (by exact_mod_cast h0) h1
    linarith
  have hmain := sum_progression_le hBS h𝔅m hm1.le (N := N) (R := R) S ℓ b
    (fun i hi => (hℓ i hi).1) hrℓ hℓ𝔅 hb hf0 hf hfM hV (even_two_mul _) (by omega) hY₀ H hH
    (fun n => hHb n) hδr (by positivity) hHR hΛ
  have heq : ∀ r ∈ Icc 1 R, x / r * cutoffMass κ x Φ * (∑ i ∈ S, b i / ℓ i) *
      divisorModel 𝔅 H = ∑ i ∈ S, b i * (progMain N r (ℓ i) f *
        modelMean 𝔅 fun T => H (∏ p ∈ T, p)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.1 hr).1
    rw [mul_sum, sum_mul, divisorModel]
    refine sum_congr rfl fun i hi => ?_
    have hℓ0 : (0 : ℝ) < ℓ i := by exact_mod_cast (hℓ i hi).1
    have key : ∀ X B Mm : ℝ, x / r * (X / x) * (B / ℓ i) * Mm =
        B * (1 / ((r : ℝ) * ℓ i) * X * Mm) := fun X B Mm => by
      field_simp
    simp only [progMain, cutoffMass, f]
    push_cast
    exact key _ _ _
  rw [sum_congr rfl fun r hr => by rw [heq r hr]]
  refine hmain.trans ?_
  have hN : (N : ℝ) ≤ κ * x := Nat.floor_le (by positivity)
  have hL0 : 0 < L := by linarith
  have h1 : (N : ℝ) * |M 0| * (2 * L) * L * (L ^ 5)⁻¹ ≤ 2 * κ * |M 0| * x / L ^ 2 := by
    have e : (N : ℝ) * |M 0| * (2 * L) * L * (L ^ 5)⁻¹ = 2 * N * |M 0| / L ^ 2 * (1 / L) := by
      field_simp
    rw [e]
    have h1L : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
    calc 2 * N * |M 0| / L ^ 2 * (1 / L) ≤ 2 * N * |M 0| / L ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1L (by positivity)
      _ ≤ 2 * (κ * x) * |M 0| / L ^ 2 := by
          rw [mul_one]
          gcongr
      _ = _ := by ring
  have hR : (R : ℝ) ≤ Y₀ := Nat.floor_le (by positivity)
  have hE : Y₀ * (|KB| * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ))) + |M 0| * (Y₀ * m) ≤
      Y₀ * ((|KB| + |M 0|) * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) + (|KB| + |M 0|) * m) := by
    have h0 : 0 ≤ m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ) := by positivity
    have : 0 ≤ Y₀ := by positivity
    nlinarith [abs_nonneg KB, abs_nonneg (M 0), mul_nonneg this h0, mul_nonneg this
      (show 0 ≤ m by positivity)]
  have h2 : (R : ℝ) * #S * (Y₀ * (|KB| * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ))) +
      |M 0| * (Y₀ * m)) ≤ x / L ^ 2 := by
    refine le_trans ?_ hrem
    have hE0 : 0 ≤ Y₀ * (|KB| * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ))) + |M 0| * (Y₀ * m) := by
      positivity
    calc (R : ℝ) * #S * (Y₀ * (|KB| * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ))) + |M 0| * (Y₀ * m))
        ≤ Y₀ * x ^ (1 - ε) * (Y₀ * ((|KB| + |M 0|) * (m ^ (4 * h + 2) * L ^ (1 / 10 : ℝ)) +
          (|KB| + |M 0|) * m)) :=
          mul_le_mul (mul_le_mul hR hS (Nat.cast_nonneg _) (by positivity)) hE hE0
            (by positivity)
      _ = _ := rfl
  calc _ ≤ 2 * κ * |M 0| * x / L ^ 2 + x / L ^ 2 := add_le_add h1 h2
    _ = (2 * κ * |M 0| + 1) * x / L ^ 2 := by ring
theorem eventually_progression_one (h₃: BlockSieve) {K: ℕ} (hK: 1 ≤ K) (CN c κ CΦ: ℝ)
    (M : ℕ → ℝ)
    (hc : 0 < c) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (Φ : ℝ → ℝ) (H : ℕ → ℝ), IsCutoff κ CΦ M x Φ →
      (∀ n, |H n| ≤ 1) → (∀ n, H n = H (bandPart (inertBands K CN x) n)) →
      ∑ r ∈ Icc 1 ⌊x ^ (c / logLog x ^ 20 / 4)⌋₊,
        |∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (r ∣ · + 1), Φ (u / x) * H u -
          x / r * cutoffMass κ x Φ * divisorModel (inertBands K CN x) H| ≤
        C * x / Real.log x ^ 2 := by
  obtain ⟨C, hC⟩ := eventually_progression h₃ hK CN c κ CΦ M hc hκ
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_logLog.eventually_ge_atTop (max c 1)] with x hx hx1 hL hT Φ H hΦ hH hHb
  have hT1 : 1 ≤ logLog x := le_trans (le_max_right _ _) hT
  have hε : c / logLog x ^ 20 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (le_max_left _ _).trans (hT.trans (le_self_pow₀ hT1 (by norm_num)))
  have h := hx Unit univ (fun _ => 1) (fun _ => 1) Φ H hΦ (by simp)
    (by simpa using one_le_rpow hx1 (by linarith)) (by simpa using hL) (by simp) hH hHb
  simpa using h
lemma lt_of_mem_primeFactors_slot {x ε: ℝ} (hx: 1 ≤ x) {k: ℕ} {u v: Fin k → ℝ}
    (hu : ∀ i, ε ≤ u i) {Q : Fin k → ℕ} (hQ : Q ∈ slotTuples x u v) {p : ℕ}
    (hp : p ∈ (∏ i, Q i).primeFactors) : x ^ ε < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨i, -, hpi⟩ := (hpp.prime.dvd_finsetProd_iff _).1 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨-, hQi, hlt⟩ := (mem_slotTuples.1 hQ).1 i
  rw [(Nat.prime_dvd_prime_iff_eq hpp hQi).1 hpi]
  exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hx (hu i)) hlt
theorem eventually_progression_slot (h₃: BlockSieve) {K: ℕ} (hK: 1 ≤ K) (CN c κ CΦ: ℝ)
    (M : ℕ → ℝ)
    (hc : 0 < c) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ)
      (Φ : ℝ → ℝ) (H : ℕ → ℝ), AdmissibleSlots c x u v → (∀ Q, |B Q| ≤ 1) →
      IsCutoff κ CΦ M x Φ → (∀ n, |H n| ≤ 1) →
      (∀ n, H n = H (bandPart (inertBands K CN x) n)) →
      ∑ r ∈ Icc 1 ⌊x ^ (c / logLog x ^ 20 / 4)⌋₊,
        |∑ m ∈ (Icc 1 ⌊κ * x⌋₊).filter (r ∣ · + 1), Φ (m / x) * slotCount x u v B m * H m -
          x / r * cutoffMass κ x Φ * slotMean x u v B * divisorModel (inertBands K CN x) H| ≤
        C * x / Real.log x ^ 2 := by
  obtain ⟨C, hC⟩ := eventually_progression h₃ hK CN c κ CΦ M hc hκ
  obtain ⟨E, hE, hmert⟩ := abs_sum_inv_primes_sub_le
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2, tendsto_logLog.eventually_ge_atTop (max (max c 1) E),
    eventually_mul_rpow_le_log_rpow 8 3 (show (0 : ℝ) < 1 by norm_num)]
    with x hx hx2 hT hL k hk u v B Φ H hslot hB hΦ hH hHb
  rw [rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at hL
  have hT1 : 1 ≤ logLog x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTc : c ≤ logLog x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTE : E ≤ logLog x := le_trans (le_max_right _ _) hT
  have hx1 : 1 ≤ x := by linarith
  have hε0 : 0 ≤ c / logLog x ^ 20 := by positivity
  obtain ⟨hu, hv⟩ := hslot
  have hv1 : ∑ i, v i ≤ 1 := by linarith
  have hcard : (#(slotTuples x u v) : ℝ) ≤ x ^ (1 - c / logLog x ^ 20) :=
    (card_slotTuples_le (by linarith) u v).trans (rpow_le_rpow_of_exponent_le hx1 hv)
  have hsum : ∑ Q ∈ slotTuples x u v, (1 : ℝ) / ((∏ i, Q i : ℕ) : ℝ) ≤ Real.log x := by
    have h1 := sum_inv_slotTuples_le (x := x) (by linarith) hv1 (u := u)
    have h2 := sum_inv_primes_le_logLog hmert hx2 le_rfl
    have h0 : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
    have h3 : (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (2 * logLog x) ^ 3 := by
      calc (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (2 * logLog x) ^ (k + 1) :=
            pow_le_pow_left₀ h0 (by linarith) _
        _ ≤ (2 * logLog x) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : (2 * logLog x) ^ 3 = 8 * logLog x ^ 3 := by ring
    push_cast
    linarith
  have h := hx (Fin (k + 1) → ℕ) (slotTuples x u v) (fun Q => ∏ i, Q i) (fun Q => B (Fin.init Q))
    Φ H hΦ (fun Q hQ => ⟨prod_pos fun i _ => ((mem_slotTuples.1 hQ).1 i).2.1.pos,
      fun p hp => lt_of_mem_primeFactors_slot hx1 hu hQ hp⟩) hcard hsum (fun Q _ => hB _) hH hHb
  have hmean :
      slotMean x u v B = ∑ Q ∈ slotTuples x u v, B (Fin.init Q) / ((∏ i, Q i : ℕ) : ℝ) := by
    simp only [slotMean, Nat.cast_prod]
  rw [hmean]
  exact h
lemma sum_powerset_rem_le {P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime) (objs: Finset ℕ)
    (wt : ℕ → ℝ) (X : ℝ) {Y Y' : ℝ} (hYY : Y ≤ Y') :
    ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Y),
        |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u + 1), wt u - X * ∏ p ∈ D, 1 / (p : ℝ)| ≤
      ∑ r ∈ Icc 1 ⌊Y'⌋₊, |∑ u ∈ objs.filter (r ∣ · + 1), wt u - X / r| := by
  have hconv : ∀ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Y),
      |∑ u ∈ objs.filter (fun u => ∀ p ∈ D, p ∣ u + 1), wt u - X * ∏ p ∈ D, 1 / (p : ℝ)| =
      |∑ u ∈ objs.filter ((∏ p ∈ D, p) ∣ · + 1), wt u - X / ((∏ p ∈ D, p : ℕ) : ℝ)| := by
    intro D hD
    have hDp : ∀ p ∈ D, p.Prime := fun p hp => hP p (mem_powerset.1 (mem_filter.1 hD).1 hp)
    have hfilt : objs.filter (fun u => ∀ p ∈ D, p ∣ u + 1) =
        objs.filter ((∏ p ∈ D, p) ∣ · + 1) :=
      filter_congr fun u _ => ⟨fun h => prod_primes_dvd _ (fun p hp => (hDp p hp).prime) h,
        fun h p hp => (dvd_prod_of_mem _ hp).trans h⟩
    have hX : X * ∏ p ∈ D, 1 / (p : ℝ) = X / ((∏ p ∈ D, p : ℕ) : ℝ) := by
      push_cast
      rw [prod_div_distrib, prod_const_one, mul_one_div]
    rw [hfilt, hX]
  rw [sum_congr rfl hconv]
  refine (sum_powerset_prod_le hP Y
    (fun r => |∑ u ∈ objs.filter (r ∣ · + 1), wt u - X / r|) fun _ => abs_nonneg _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono hYY))
    fun _ _ _ => abs_nonneg _
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
def presieved (κ x z: ℝ) (w: ℕ → ℝ): ℝ :=
  ∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ primesIcc 2 z, ¬ p ∣ u + 1), w u
lemma eventually_slot_size {c: ℝ} (hc: 0 < c): ∀ᶠ x: ℝ in atTop, ∀ k ≤ 2,
    ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ), AdmissibleSlots c x u v →
      (∀ Q, |B Q| ≤ 1) →
      (∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ 2 → |slotCount x u v B n| ≤ logLog x ^ 61) ∧
        |slotMean x u v B| ≤ logLog x ^ 4 := by
  obtain ⟨E, hE, hmert⟩ := abs_sum_inv_primes_sub_le
  filter_upwards [eventually_ge_atTop 2,
    tendsto_logLog.eventually_ge_atTop (max (max c 1) (max E (8 / c ^ 3 + 8)))]
    with x hx2 hT k hk u v B hslot hB
  have hT1 : 1 ≤ logLog x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTc : c ≤ logLog x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTE : E ≤ logLog x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT8 : 8 / c ^ 3 + 8 ≤ logLog x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  set T := logLog x
  have hT0 : 0 < T := by linarith
  obtain ⟨hu, hv⟩ := hslot
  have hε : 0 < c / T ^ 20 := by positivity
  constructor
  · intro n hn hnx
    have h := abs_slotCount_le (v := v) (by linarith) hε hu hB hn hnx
    have h2 : 2 / (c / T ^ 20) = 2 * T ^ 20 / c := by field_simp
    rw [h2] at h
    have h1 : 1 ≤ 2 * T ^ 20 / c := by
      rw [le_div_iff₀ hc]
      have : T ≤ T ^ 20 := le_self_pow₀ hT1 (by norm_num)
      linarith
    calc |slotCount x u v B n| ≤ (2 * T ^ 20 / c) ^ (k + 1) := h
      _ ≤ (2 * T ^ 20 / c) ^ 3 := pow_le_pow_right₀ h1 (by omega)
      _ = 8 / c ^ 3 * T ^ 60 := by field_simp; ring
      _ ≤ T * T ^ 60 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = T ^ 61 := by ring
  · have hv1 : ∑ i, v i ≤ 1 := by linarith
    have h1 := sum_inv_slotTuples_le (x := x) (by linarith) hv1 (u := u)
    have h2 := sum_inv_primes_le_logLog hmert hx2 le_rfl
    have h0 : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
    have h3 : |slotMean x u v B| ≤ ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q _ => ?_)
      have h0 : (0 : ℝ) ≤ ∏ i, (Q i : ℝ) := prod_nonneg fun i _ => Nat.cast_nonneg _
      rw [abs_div, abs_of_nonneg h0]
      exact div_le_div_of_nonneg_right (hB _) h0
    calc |slotMean x u v B| ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) := h3.trans h1
      _ ≤ (2 * T) ^ (k + 1) := pow_le_pow_left₀ h0 (by linarith) _
      _ ≤ (2 * T) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
      _ = 8 * T ^ 3 := by ring
      _ ≤ T * T ^ 3 := by
          have h8 : 8 ≤ T := by
            have : 0 ≤ 8 / c ^ 3 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = T ^ 4 := by ring
lemma floor_add_one_eq {κ x: ℝ} (h: 0 ≤ κ * x): ⌊κ * x + 1⌋₊ = ⌊κ * x⌋₊ + 1 :=
  Nat.floor_add_one h
lemma sum_primes_le_presieved {κ x z: ℝ} (hκx: 0 ≤ κ * x) (f: ℕ → ℝ) (hf: ∀ u, 0 ≤ f u)
    (hfz : ∀ u : ℕ, f u ≠ 0 → z < u) :
    ∑ p ∈ primesIcc 2 (κ * x + 1), f (p - 1) ≤ presieved κ x z f := by
  set A := (primesIcc 2 (κ * x + 1)).filter fun p => f (p - 1) ≠ 0
  have hA : ∑ p ∈ primesIcc 2 (κ * x + 1), f (p - 1) = ∑ p ∈ A, f (p - 1) :=
    (sum_filter_ne_zero _).symm
  have hinj : Set.InjOn (fun p : ℕ => p - 1) A := by
    intro p hp q hq h
    have hp2 := (mem_primesIcc_two.1 (mem_filter.1 hp).1).1.two_le
    have hq2 := (mem_primesIcc_two.1 (mem_filter.1 hq).1).1.two_le
    simp only at h
    omega
  rw [hA, ← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => hf u
  obtain ⟨p, hpA, rfl⟩ := mem_image.1 hu
  obtain ⟨hpP, hfp⟩ := mem_filter.1 hpA
  obtain ⟨hp, hpκ⟩ := mem_primesIcc_two.1 hpP
  have hp2 := hp.two_le
  have hzp : z < ((p - 1 : ℕ) : ℝ) := hfz _ hfp
  refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩, fun q hq hqd => ?_⟩
  · have : p ≤ ⌊κ * x + 1⌋₊ := Nat.le_floor hpκ
    rw [floor_add_one_eq hκx] at this
    omega
  · obtain ⟨hqp, hqz⟩ := mem_primesIcc_two.1 hq
    rw [Nat.sub_add_cancel (by omega)] at hqd
    have := (Nat.prime_dvd_prime_iff_eq hqp hp).1 hqd
    subst this
    have : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
    linarith
lemma eventually_level {c Ch κ: ℝ} (hc: 0 < c) (hCh: 0 < Ch) (hκ: 1 < κ) :
    ∀ᶠ x : ℝ in atTop,
    presieveExponent c Ch x ≤ 1 / 40 ∧ κ * x ^ presieveExponent c Ch x < x ∧
      (x ^ presieveExponent c Ch x) ^ (4 * sieveDepth Ch x + 2) ≤
        x ^ (c / logLog x ^ 20 / 4) := by
  filter_upwards [eventually_presieveExponent hc hCh, eventually_sieveDepth hCh 0,
    tendsto_logLog.eventually_ge_atTop (max c 1), eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_gt_atTop κ]
    with x ⟨hγ0, _, _, hγlev⟩ ⟨_, hh2, _⟩ hT hx1 hxκ
  have hT1 : 1 ≤ logLog x := le_trans (le_max_right _ _) hT
  have hε : c / logLog x ^ 20 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (le_max_left _ _).trans (hT.trans (le_self_pow₀ hT1 (by norm_num)))
  have hh : (2 : ℝ) ≤ sieveDepth Ch x := by exact_mod_cast hh2
  have hγ : presieveExponent c Ch x ≤ 1 / 40 := by nlinarith
  have hx0 : 0 < x := by linarith
  refine ⟨hγ, ?_, ?_⟩
  · have h1 : x ^ presieveExponent c Ch x ≤ x ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← rpow_add hx0]
      norm_num
    have h3 : 0 < x ^ (1 / 2 : ℝ) := by positivity
    have h4 : κ * x ^ presieveExponent c Ch x ≤ κ * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  · rw [← rpow_natCast, ← rpow_mul hx0.le]
    refine rpow_le_rpow_of_exponent_le hx1 ?_
    push_cast
    linarith
lemma combine_bound {sift main rem KB A B₁ B₂: ℝ} (hup: sift ≤ KB * main + KB * rem)
    (hmain0 : 0 ≤ main) (hrem0 : 0 ≤ rem) (hmain : main ≤ A * B₁) (hrem : rem ≤ A * B₂) :
    sift ≤ |KB| * (A * (B₁ + B₂)) := by
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self KB) hmain0
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self KB) hrem0
  have h3 := mul_le_mul_of_nonneg_left hmain (abs_nonneg KB)
  have h4 := mul_le_mul_of_nonneg_left hrem (abs_nonneg KB)
  nlinarith
lemma add_mul_le_add_mul_add {a b u w: ℝ} (ha: 0 ≤ a) (hb: 0 ≤ b) (hu: 0 ≤ u) (hw: 0 ≤ w) :
    a * u + b * w ≤ (a + b) * (u + w) := by
  nlinarith [mul_nonneg ha hw, mul_nonneg hb hu]
theorem eventually_mark_removal (h₃: BlockSieve) {K: ℕ} (hK: 1 ≤ K) (CN: ℝ) {c Ch κ CΦ: ℝ}
    (M : ℕ → ℝ) (hc : 0 < c) (hCh : 0 < Ch) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ Φ : ℝ → ℝ, IsCutoff κ CΦ M x Φ →
      ∑ p ∈ primesIcc 2 (κ * x + 1),
          Φ (((p : ℝ) - 1) / x) * (1 - inertPoly (1 / 2) (1 / 12) K CN x (p - 1)) ≤
        C * (x / Real.log x) * (logLog x ^ 22 * exp (-(inertPerCluster K CN x / (12 * exp 1))) +
          1 / Real.log x) := by
  obtain ⟨C₀, hC₀⟩ := sum_inv_primes_block_le
  obtain ⟨h₀, KB, hBS⟩ := h₃ (1 / 2) C₀ (by norm_num)
  obtain ⟨CM, hCM, hprod⟩ := prod_one_sub_inv_primes_le
  obtain ⟨CE, hE1⟩ := eventually_progression_one h₃ hK CN c κ CΦ M hc hκ
  refine ⟨|KB| * (κ * |M 0| * CM * K + |CE|), ?_⟩
  filter_upwards [hE1, eventually_presieveExponent hc hCh, eventually_sieveDepth hCh h₀,
    eventually_inertPoly_mem hK CN, eventually_divisorModel_one_sub_inertPoly_le hK CN,
    eventually_level hc hCh hκ, eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 0, tendsto_logLog.eventually_gt_atTop 0,
    eventually_mul_rpow_le_log_rpow 1 22 one_pos]
    with x hE1x ⟨hγ0, _, hγinv, _⟩ ⟨_, hh2, _⟩ hP hM1P ⟨_, hκz, hlev⟩ hx1 hL hT hT22 Φ hΦ
  have hx0 : 0 < x := by linarith
  rw [one_mul, rpow_one, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, rpow_natCast] at hT22
  set γ := presieveExponent c Ch x
  set z := x ^ γ
  set h := sieveDepth Ch x
  set 𝔅 := inertBands K CN x
  set P := primesIcc 2 z
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_primesIcc_two.1 hp).1
  set f : ℕ → ℝ := fun u => Φ (u / x) * (1 - inertPoly (1 / 2) (1 / 12) K CN x u)
  have hf0 : ∀ u, 0 ≤ f u := fun u => mul_nonneg (hΦ.2.1 _) (by linarith [(hP u).2])
  have hκx : 0 ≤ κ * x := by positivity
  have hfz : ∀ u : ℕ, f u ≠ 0 → z < u := by
    intro u hu
    have hΦu : Φ (u / x) ≠ 0 := fun h0 => hu (by simp only [f, h0, zero_mul])
    have h1 := (hΦ.2.2.1 _ hΦu).1
    rw [inv_le_iff_one_le_mul₀ (by linarith)] at h1
    have h2 : x ≤ u * κ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx0, one_mul] at h1
      exact h1
    nlinarith
  have hstep1 : ∑ p ∈ primesIcc 2 (κ * x + 1),
      Φ (((p : ℝ) - 1) / x) * (1 - inertPoly (1 / 2) (1 / 12) K CN x (p - 1)) =
      ∑ p ∈ primesIcc 2 (κ * x + 1), f (p - 1) := by
    refine sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (mem_primesIcc_two.1 hp).1.one_lt.le
    simp only [f, Nat.cast_sub hp1, Nat.cast_one]
  rw [hstep1]
  refine (sum_primes_le_presieved hκx f hf0 hfz).trans ?_
  set I := cutoffMass κ x Φ
  set m := divisorModel 𝔅 fun n => 1 - inertPoly (1 / 2) (1 / 12) K CN x n
  have hI0 : 0 ≤ I := cutoffMass_nonneg hx0 hΦ
  have hI : I ≤ κ * M 0 := cutoffMass_le hκ hx0 hΦ
  have hm0 : 0 ≤ m := modelMean_nonneg (fun p hp => (prime_of_mem_inertBands hp).pos)
    fun S _ => by linarith [(hP (∏ p ∈ S, p)).2]
  have hBS' := hBS (Icc 1 ⌊κ * x⌋₊) f P z (x * I * m) (fun p u => p ∣ u + 1)
    (fun p => 1 / (p : ℝ)) (fun u _ => hf0 u) (one_le_rpow hx1 hγ0.le)
    (fun p hp => mem_primesIcc_two.1 hp)
    (by positivity) (fun p hp => by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]
        linarith)
    (hC₀ P hPp)
  simp only at hBS'
  have hup := hBS'.2
  have hγL : logLog x ^ 22 / Real.log x * (γ * Real.log x) ≥ 1 := by
    rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hL, one_mul]
    nlinarith
  have hγL1 : 1 ≤ γ * Real.log x := by
    have h1 : logLog x ^ 22 / Real.log x ≤ 1 := by rw [div_le_one hL]; exact hT22
    have h2 : 0 ≤ γ * Real.log x := by positivity
    nlinarith
  have hlz : Real.log z = γ * Real.log x := Real.log_rpow hx0 γ
  have hz2 : 2 ≤ z := by
    have h1 : z = exp (γ * Real.log x) := by rw [← hlz, exp_log (by positivity)]
    rw [h1]
    linarith [add_one_le_exp (γ * Real.log x)]
  have hprodP : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ CM * logLog x ^ 22 / Real.log x := by
    rw [show P = primesIoc 1 z from primesIcc_two_eq z]
    refine (hprod z hz2).trans ?_
    have hTγ : 1 ≤ logLog x ^ 22 * γ := by
      rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
      linarith
    rw [hlz, div_le_div_iff₀ (by positivity) hL]
    have := mul_le_mul_of_nonneg_left hTγ (mul_nonneg hCM.le hL.le)
    nlinarith
  have hP0 : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hmain : x * I * m * ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤
      x / Real.log x * (κ * |M 0| * CM * K * (logLog x ^ 22 *
        exp (-(inertPerCluster K CN x / (12 * exp 1))))) := by
    have hI' : I ≤ κ * |M 0| := hI.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))
    calc x * I * m * ∏ p ∈ P, (1 - 1 / (p : ℝ))
        ≤ x * (κ * |M 0|) * (K * exp (-(inertPerCluster K CN x / (12 * exp 1)))) *
            (CM * logLog x ^ 22 / Real.log x) := by
          have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
          have hM0 : 0 ≤ κ * |M 0| := mul_nonneg (by linarith) (abs_nonneg _)
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hI' hx0.le) (hM1P.trans
            (le_refl _)) hm0 (mul_nonneg hx0.le hM0)) hprodP hP0
            (mul_nonneg (mul_nonneg hx0.le hM0) (mul_nonneg hK0 (exp_pos _).le))
      _ = _ := by ring
  have hmain0 : 0 ≤ x * I * m * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    refine mul_nonneg (by positivity) (prod_nonneg fun p hp => ?_)
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hrem := sum_powerset_rem_le hPp (Icc 1 ⌊κ * x⌋₊) f (x * I * m)
    ((pow_le_pow_right₀ (one_le_rpow hx1 hγ0.le) (by omega : 10 ≤ 4 * h + 2)).trans hlev)
  have hE := hE1x Φ (fun n => 1 - inertPoly (1 / 2) (1 / 12) K CN x n) hΦ
    (fun n => by rw [abs_le]; constructor <;> linarith [hP n]) (fun n => by
      rw [← inertPoly_bandPart])
  have hrem' : ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ 10),
      |∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ D, p ∣ u + 1), f u -
        x * I * m * ∏ p ∈ D, 1 / (p : ℝ)| ≤ |CE| * x / Real.log x ^ 2 := by
    refine hrem.trans (le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) (hE.trans ?_))
    · congr 1
      congr 1
      ring
    · gcongr
      exact le_abs_self _
  have hrem0 : 0 ≤ ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ 10),
      |∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ D, p ∣ u + 1), f u -
        x * I * m * ∏ p ∈ D, 1 / (p : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have hx2 : |CE| * x / Real.log x ^ 2 = x / Real.log x * (|CE| * (1 / Real.log x)) := by
    field_simp
  rw [hx2] at hrem'
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hM0 : 0 ≤ κ * |M 0| * CM * K := by
    have : 0 ≤ κ := by linarith
    positivity
  have hTe : 0 ≤ logLog x ^ 22 * exp (-(inertPerCluster K CN x / (12 * exp 1))) :=
    mul_nonneg (by positivity) (exp_pos _).le
  have hiL : 0 ≤ 1 / Real.log x := by positivity
  calc _ ≤ _ := combine_bound hup hmain0 hrem0 hmain hrem'
    _ ≤ |KB| * (x / Real.log x * ((κ * |M 0| * CM * K + |CE|) *
        (logLog x ^ 22 * exp (-(inertPerCluster K CN x / (12 * exp 1))) + 1 / Real.log x))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_mul_le_add_mul_add hM0 (abs_nonneg _) hTe hiL) (by positivity)) (abs_nonneg _)
    _ = _ := by ring
lemma presieve_cancel {D₁ D₂ C main₂ e R₁ R₂ KB: ℝ}
    (h1 : |D₁| ≤ KB * e * (C * main₂) + KB * R₁) (h2 : |D₂| ≤ KB * e * main₂ + KB * R₂)
    (hC : 0 ≤ C) (hm : 0 ≤ main₂) (he : 0 ≤ e) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    |D₁ - C * D₂| ≤ |KB| * (2 * (C * (e * main₂)) + R₁ + C * R₂) := by
  have hK1 : KB * e * (C * main₂) ≤ |KB| * e * (C * main₂) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) he) (by positivity)
  have hK2 : KB * R₁ ≤ |KB| * R₁ := mul_le_mul_of_nonneg_right (le_abs_self _) hR₁
  have hK3 : KB * e * main₂ ≤ |KB| * e * main₂ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) he) hm
  have hK4 : KB * R₂ ≤ |KB| * R₂ := mul_le_mul_of_nonneg_right (le_abs_self _) hR₂
  have h3 : |C * D₂| ≤ C * (|KB| * e * main₂ + |KB| * R₂) := by
    rw [abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  calc |D₁ - C * D₂| ≤ |D₁| + |C * D₂| := abs_sub _ _
    _ ≤ _ := by nlinarith
lemma presieve_budget {KB C e m R₁ R₂ A T₄ T₂₂ B E₁ E₂ iL: ℝ} (hA: 0 ≤ A)
    (hCT : C ≤ T₄) (hT₄ : 1 ≤ T₄) (he : 0 ≤ e) (hm : 0 ≤ m) (hB : 0 ≤ B) (hT₂₂ : 0 ≤ T₂₂)
    (hiL : 0 ≤ iL) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hR₂0 : 0 ≤ R₂)
    (hmain : m ≤ A * (B * T₂₂)) (hR₁ : R₁ ≤ A * (E₁ * iL)) (hR₂ : R₂ ≤ A * (E₂ * iL)) :
    |KB| * (2 * (C * (e * m)) + R₁ + C * R₂) ≤
      |KB| * (2 * B + E₁ + E₂) * A * (T₄ * T₂₂ * e + T₄ * iL) := by
  have h1 : C * (e * m) ≤ T₄ * (e * (A * (B * T₂₂))) :=
    mul_le_mul hCT (mul_le_mul_of_nonneg_left hmain he) (by positivity) (by linarith)
  have hAE₁ : 0 ≤ A * (E₁ * iL) := by positivity
  have h2 : R₁ ≤ T₄ * (A * (E₁ * iL)) := by nlinarith
  have h3 : C * R₂ ≤ T₄ * (A * (E₂ * iL)) := mul_le_mul hCT hR₂ hR₂0 (by linarith)
  have h4 : 2 * (C * (e * m)) + R₁ + C * R₂ ≤ A * ((2 * B) * (T₄ * T₂₂ * e) +
      (E₁ + E₂) * (T₄ * iL)) := by nlinarith
  have h5 : (2 * B) * (T₄ * T₂₂ * e) + (E₁ + E₂) * (T₄ * iL) ≤
      (2 * B + (E₁ + E₂)) * (T₄ * T₂₂ * e + T₄ * iL) := add_mul_le_add_mul_add (by positivity) (by positivity) (by positivity) (by positivity)
  calc |KB| * (2 * (C * (e * m)) + R₁ + C * R₂)
      ≤ |KB| * (A * ((2 * B + (E₁ + E₂)) * (T₄ * T₂₂ * e + T₄ * iL))) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hA)) (abs_nonneg _)
    _ = _ := by ring
set_option maxHeartbeats 1200000 in
theorem eventually_presieve (h₃: BlockSieve) {K: ℕ} (hK: 1 ≤ K) (CN: ℝ) {c Ch κ CΦ: ℝ}
    (M : ℕ → ℝ) (hc : 0 < c) (hCh : 0 < Ch) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ)
      (Φ : ℝ → ℝ), AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) →
      IsCutoff κ CΦ M x Φ →
      |presieved κ x (x ^ presieveExponent c Ch x)
          (fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K CN x u v B m)| ≤
        C * (x / Real.log x) * (logLog x ^ 4 * logLog x ^ 22 * exp (-(sieveDepth Ch x : ℝ)) +
          logLog x ^ 4 * (1 / Real.log x)) := by
  obtain ⟨C₀, hC₀⟩ := sum_inv_primes_block_le
  obtain ⟨h₀, KB, hBS⟩ := h₃ (1 / 2) C₀ (by norm_num)
  obtain ⟨CM, hCM, hprod⟩ := prod_one_sub_inv_primes_le
  obtain ⟨CE₁, hE1s⟩ := eventually_progression_slot h₃ hK CN c κ CΦ M hc hκ
  obtain ⟨CE₂, hE1o⟩ := eventually_progression_one h₃ hK CN c κ CΦ M hc hκ
  refine ⟨|KB| * (2 * (κ * |M 0| * CM) + |CE₁| + |CE₂|), ?_⟩
  filter_upwards [hE1s, hE1o, eventually_presieveExponent hc hCh, eventually_sieveDepth hCh h₀,
    eventually_inertPoly_mem hK CN, eventually_level hc hCh hκ, eventually_slot_size hc,
    eventually_ge_atTop 1, tendsto_log_atTop.eventually_gt_atTop 0,
    tendsto_logLog.eventually_ge_atTop 1, eventually_mul_rpow_le_log_rpow 1 22 one_pos]
    with x hE1sx hE1ox ⟨hγ0, _, hγinv, _⟩ ⟨hh₀, _, _⟩ hP ⟨_, hκz, hlev⟩ hsize hx1 hL hT1 hT22
    k hk u v B Φ hslot hB hΦ
  have hx0 : 0 < x := by linarith
  rw [one_mul, rpow_one, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, rpow_natCast] at hT22
  have hB' : ∀ Q, |B Q| ≤ 1 := fun Q => by rw [abs_le]; constructor <;> linarith [hB Q]
  set γ := presieveExponent c Ch x
  set z := x ^ γ
  set h := sieveDepth Ch x
  set 𝔅 := inertBands K CN x
  set P := primesIcc 2 z
  set Pw := inertPoly (1 / 2) (1 / 12) K CN x
  set Cb := slotMean x u v B
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_primesIcc_two.1 hp).1
  set f₁ : ℕ → ℝ := fun m => Φ (m / x) * slotCount x u v B m * Pw m
  set f₂ : ℕ → ℝ := fun m => Φ (m / x) * Pw m
  have hf₁ : ∀ m, 0 ≤ f₁ m := fun m =>
    mul_nonneg (mul_nonneg (hΦ.2.1 _) (slotCount_nonneg u v (fun Q => (hB Q).1) m)) (hP m).1
  have hf₂ : ∀ m, 0 ≤ f₂ m := fun m => mul_nonneg (hΦ.2.1 _) (hP m).1
  set I := cutoffMass κ x Φ
  set mP := divisorModel 𝔅 Pw
  have hI0 : 0 ≤ I := cutoffMass_nonneg hx0 hΦ
  have hI : I ≤ κ * M 0 := cutoffMass_le hκ hx0 hΦ
  have hm0 : 0 ≤ mP := modelMean_nonneg (fun p hp => (prime_of_mem_inertBands hp).pos)
    fun S _ => (hP (∏ p ∈ S, p)).1
  have hm1 : mP ≤ 1 := modelMean_le_one (fun p hp => (prime_of_mem_inertBands hp).pos)
    fun S _ => (hP (∏ p ∈ S, p)).2
  have hCb0 : 0 ≤ Cb := slotMean_nonneg u v fun Q => (hB Q).1
  have hCbT : Cb ≤ logLog x ^ 4 := (le_abs_self _).trans ((hsize k hk u v B hslot hB').2)
  have hg : ∀ p ∈ P, 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 - 1 / 2 := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
    constructor
    · positivity
    · rw [div_le_iff₀ (by linarith)]
      linarith
  have hz1 : 1 ≤ z := one_le_rpow hx1 hγ0.le
  have hBS₁ := hBS (Icc 1 ⌊κ * x⌋₊) f₁ P z (x * I * Cb * mP) (fun p u => p ∣ u + 1)
    (fun p => 1 / (p : ℝ)) (fun u _ => hf₁ u) hz1 (fun p hp => mem_primesIcc_two.1 hp)
    (by positivity) hg (hC₀ P hPp)
  have hBS₂ := hBS (Icc 1 ⌊κ * x⌋₊) f₂ P z (x * I * mP) (fun p u => p ∣ u + 1)
    (fun p => 1 / (p : ℝ)) (fun u _ => hf₂ u) hz1 (fun p hp => mem_primesIcc_two.1 hp)
    (by positivity) hg (hC₀ P hPp)
  simp only at hBS₁ hBS₂
  have hs₁ := hBS₁.1 h (even_sieveDepth Ch x) hh₀
  have hs₂ := hBS₂.1 h (even_sieveDepth Ch x) hh₀
  have hγL1 : 1 ≤ logLog x ^ 22 * γ := by
    rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
    linarith
  have hlz : Real.log z = γ * Real.log x := Real.log_rpow hx0 γ
  have hz2 : 2 ≤ z := by
    have h1 : 1 ≤ γ * Real.log x := by
      have : logLog x ^ 22 * γ * Real.log x ≤ Real.log x * (γ * Real.log x) := by
        have := mul_le_mul_of_nonneg_right hT22 (show 0 ≤ γ * Real.log x by positivity)
        nlinarith
      nlinarith
    have h2 : z = exp (γ * Real.log x) := by rw [← hlz, exp_log (by positivity)]
    rw [h2]
    linarith [add_one_le_exp (γ * Real.log x)]
  have hprodP : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ CM * logLog x ^ 22 / Real.log x := by
    rw [show P = primesIoc 1 z from primesIcc_two_eq z]
    refine (hprod z hz2).trans ?_
    rw [hlz, div_le_div_iff₀ (by positivity) hL]
    have := mul_le_mul_of_nonneg_left hγL1 (mul_nonneg hCM.le hL.le)
    nlinarith
  have hP0 : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hmain : x * I * mP * ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤
      x / Real.log x * (κ * |M 0| * CM * logLog x ^ 22) := by
    have hI' : I ≤ κ * |M 0| := hI.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))
    have hM0 : 0 ≤ κ * |M 0| := mul_nonneg (by linarith) (abs_nonneg _)
    calc x * I * mP * ∏ p ∈ P, (1 - 1 / (p : ℝ))
        ≤ x * (κ * |M 0|) * 1 * (CM * logLog x ^ 22 / Real.log x) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hI' hx0.le) hm1 hm0
            (mul_nonneg hx0.le hM0)) hprodP hP0 (by positivity)
      _ = _ := by ring
  have hmain0 : 0 ≤ x * I * mP * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by positivity
  have hYY : z ^ (4 * h + 2) ≤ x ^ (c / logLog x ^ 20 / 4) := hlev
  have hrem₁ := sum_powerset_rem_le hPp (Icc 1 ⌊κ * x⌋₊) f₁ (x * I * Cb * mP) hYY
  have hrem₂ := sum_powerset_rem_le hPp (Icc 1 ⌊κ * x⌋₊) f₂ (x * I * mP) hYY
  have hPb : ∀ n, |Pw n| ≤ 1 := fun n => by rw [abs_le]; constructor <;> linarith [hP n]
  have hPband : ∀ n, Pw n = Pw (bandPart 𝔅 n) := fun n => inertPoly_bandPart _ _ _ _ _ n
  have hE₁ := hE1sx k hk u v B Φ Pw hslot hB' hΦ hPb hPband
  have hE₂ := hE1ox Φ Pw hΦ hPb hPband
  have hx2 : ∀ E : ℝ, E * x / Real.log x ^ 2 = x / Real.log x * (E * (1 / Real.log x)) :=
    fun E => by field_simp
  have hR₁ : ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2)),
      |∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ D, p ∣ u + 1), f₁ u -
        x * I * Cb * mP * ∏ p ∈ D, 1 / (p : ℝ)| ≤
      x / Real.log x * (|CE₁| * (1 / Real.log x)) := by
    rw [← hx2]
    refine hrem₁.trans (le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) (hE₁.trans ?_))
    · congr 2
      ring
    · gcongr
      exact le_abs_self _
  have hR₂ : ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2)),
      |∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ D, p ∣ u + 1), f₂ u -
        x * I * mP * ∏ p ∈ D, 1 / (p : ℝ)| ≤
      x / Real.log x * (|CE₂| * (1 / Real.log x)) := by
    rw [← hx2]
    refine hrem₂.trans (le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) (hE₂.trans ?_))
    · congr 2
      ring
    · gcongr
      exact le_abs_self _
  have hsplit : presieved κ x z (fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K CN x u v B m) =
      ∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ P, ¬ p ∣ u + 1), f₁ u -
        Cb * ∑ u ∈ (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ P, ¬ p ∣ u + 1), f₂ u := by
    rw [presieved, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [endpoint, f₁, f₂, Pw, Cb]
    ring
  have hmain₁ : x * I * Cb * mP * ∏ p ∈ P, (1 - 1 / (p : ℝ)) =
      Cb * (x * I * mP * ∏ p ∈ P, (1 - 1 / (p : ℝ))) := by ring
  rw [hmain₁] at hs₁
  rw [hsplit]
  refine le_trans (le_of_eq (congrArg abs (by ring))) ((presieve_cancel hs₁ hs₂ hCb0 hmain0
    (exp_pos _).le (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)).trans ?_)
  exact presieve_budget (by positivity) hCbT (one_le_pow₀ hT1) (exp_pos _).le hmain0
    (mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) hCM.le) (by positivity)
    (by positivity) (abs_nonneg _) (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
    (by simpa [mul_assoc] using hmain) hR₁ hR₂
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
lemma presieved_eq_sum_rough {κ x z: ℝ} (hκx: 0 ≤ κ * x) (g: ℕ → ℝ) (hg0: g 0 = 0) :
    presieved κ x z g = ∑ n ∈ (Icc 1 ⌊κ * x + 1⌋₊).filter (Rough z), g (n - 1) := by
  set A := (Icc 1 ⌊κ * x⌋₊).filter (fun u => ∀ p ∈ primesIcc 2 z, ¬ p ∣ u + 1)
  have hinj : Set.InjOn (fun u : ℕ => u + 1) A := fun a _ b _ h => by simpa using h
  have h1 : presieved κ x z g = ∑ n ∈ A.image (· + 1), g (n - 1) := by
    rw [sum_image hinj]
    rfl
  rw [h1, floor_add_one_eq hκx]
  refine sum_subset (fun n hn => ?_) fun n hn hnA => ?_
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hn
    obtain ⟨hu1, hur⟩ := mem_filter.1 hu
    have := mem_Icc.1 hu1
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hur⟩
  · obtain ⟨hn1, hnr⟩ := mem_filter.1 hn
    have hn1' := mem_Icc.1 hn1
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      rw [this, Nat.sub_self, hg0]
    · exfalso
      refine hnA (mem_image.2 ⟨n - 1, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩)
      rw [Nat.sub_add_cancel (by omega)]
      exact hnr
lemma sum_rough_prime_eq {z Y: ℝ} (G: ℕ → ℝ) (hG: ∀ p: ℕ, p.Prime → (p: ℝ) ≤ z → G p = 0) :
    ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ n.Prime), G n =
      ∑ p ∈ primesIcc 2 Y, G p := by
  have hP : primesIcc 2 Y = (Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
    ext p
    simp only [primesIcc, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, hp⟩
      exact ⟨⟨hp.one_lt.le, h⟩, hp⟩
    · rintro ⟨⟨-, h⟩, hp⟩
      refine ⟨⟨?_, h⟩, hp⟩
      rw [Nat.ceil_le]
      exact_mod_cast hp.two_le
  rw [hP]
  refine sum_subset (fun n hn => ?_) fun p hp hpr => ?_
  · obtain ⟨h1, -, h2⟩ := mem_filter.1 hn
    exact mem_filter.2 ⟨h1, h2⟩
  · obtain ⟨h1, hpp⟩ := mem_filter.1 hp
    refine hG p hpp ?_
    by_contra hlt
    refine hpr (mem_filter.2 ⟨h1, ?_, hpp⟩)
    rw [rough_iff]
    intro q hq hqp
    rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 hqp]
    exact lt_of_not_ge hlt
lemma sum_bad_le {z Y G₀: ℝ} (hz: 1 ≤ z) (J: ℕ) (G: ℕ → ℝ) (hG₀: 0 ≤ G₀)
    (hG : ∀ n ∈ Icc 1 ⌊Y⌋₊, |G n| ≤ G₀) :
    ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ ¬ (Squarefree n ∧ #n.primeFactors ≤ J)),
        |G n| ≤
      G₀ * (⌊Y⌋₊ / ⌊z⌋₊ + ((2 : ℝ) ^ J)⁻¹ *
        ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (Rough z), (2 : ℝ) ^ #n.primeFactors) := by
  set R := (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ ¬ (Squarefree n ∧ #n.primeFactors ≤ J))
  set R₁ := (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ ¬ Squarefree n)
  set R₂ := (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ J < #n.primeFactors)
  have hsub : R ⊆ R₁ ∪ R₂ := by
    intro n hn
    obtain ⟨h1, hr, hbad⟩ := mem_filter.1 hn
    by_cases hsq : Squarefree n
    · exact mem_union_right _ (mem_filter.2 ⟨h1, hr, by
        by_contra h
        exact hbad ⟨hsq, not_lt.1 h⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨h1, hr, hsq⟩)
  have hcard : (#R : ℝ) ≤ #R₁ + #R₂ := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h₁ := card_rough_not_squarefree_le hz ⌊Y⌋₊
  have h₂ : (#R₂ : ℝ) ≤ ((2 : ℝ) ^ J)⁻¹ *
      ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (Rough z), (2 : ℝ) ^ #n.primeFactors := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc (2 : ℝ) ^ J * #R₂ = ∑ _n ∈ R₂, (2 : ℝ) ^ J := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ R₂, (2 : ℝ) ^ #n.primeFactors := sum_le_sum fun n hn =>
          pow_le_pow_right₀ (by norm_num) (mem_filter.1 hn).2.2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn => by
          obtain ⟨h1, hr, -⟩ := mem_filter.1 hn
          exact mem_filter.2 ⟨h1, hr⟩) fun _ _ _ => by positivity
  calc ∑ n ∈ R, |G n| ≤ ∑ _n ∈ R, G₀ := sum_le_sum fun n hn => hG n (mem_filter.1 hn).1
    _ = G₀ * #R := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG₀
lemma tail_budget {x L T z Y γ D₀ E κ m N Z S Pr J: ℝ} (hx0: 0 < x) (hL: 0 < L)
    (hκ : 0 < κ) (hD₀ : 0 ≤ D₀) (hE : 0 ≤ E) (hz : 1 ≤ z) (hT : 1 ≤ T) (hγ : 0 < γ)
    (hγT : 1 ≤ T ^ 22 * γ) (hY : 0 < Y) (hY2 : Y ≤ 2 * κ * x) (hN : N ≤ Y) (hZ : z / 2 ≤ Z)
    (hPr0 : 0 ≤ Pr) (hPr : Pr ≤ 2 * exp E * T ^ 22) (hS : S ≤ D₀ / (γ * L) * Y * (1 + Pr))
    (hJ : 0 ≤ J) :
    |m| * T ^ 62 * (N / Z + J * S) ≤
      |m| * (4 * κ + 6 * κ * D₀ * exp E) * (x / L) * (T ^ 62 * (L / z) + T ^ 62 * T ^ 44 * J) := by
  have hz0 : 0 < z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hT22 : 1 ≤ T ^ 22 := one_le_pow₀ hT
  have h1 : N / Z ≤ x / L * (4 * κ * (L / z)) := by
    rw [div_le_iff₀ hZ0]
    have : x / L * (4 * κ * (L / z)) * (z / 2) = 2 * κ * x := by
      field_simp
      ring
    calc N ≤ 2 * κ * x := hN.trans hY2
      _ = x / L * (4 * κ * (L / z)) * (z / 2) := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  have hD : D₀ / (γ * L) ≤ D₀ * T ^ 22 / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    calc D₀ * L = D₀ * L * 1 := by ring
      _ ≤ D₀ * L * (T ^ 22 * γ) := mul_le_mul_of_nonneg_left hγT (mul_nonneg hD₀ hL.le)
      _ = D₀ * T ^ 22 * (γ * L) := by ring
  have hTE : 1 ≤ exp E * T ^ 22 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ exp E * T ^ 22 := mul_le_mul (one_le_exp hE) hT22 zero_le_one (exp_pos E).le
  have hPr1 : 0 ≤ 1 + Pr := by linarith
  have h2 : S ≤ x / L * (6 * κ * D₀ * exp E * T ^ 44) := by
    refine hS.trans ?_
    calc D₀ / (γ * L) * Y * (1 + Pr)
        ≤ D₀ * T ^ 22 / L * (2 * κ * x) * (3 * exp E * T ^ 22) :=
          mul_le_mul (mul_le_mul hD hY2 hY.le (by positivity)) (by linarith) hPr1
            (by positivity)
      _ = x / L * (6 * κ * D₀ * exp E * T ^ 44) := by
          field_simp
          ring
  have ha : 0 ≤ |m| * (4 * κ) := by positivity
  have hb : 0 ≤ |m| * (6 * κ * D₀ * exp E) := by
    have := exp_pos E
    positivity
  calc |m| * T ^ 62 * (N / Z + J * S)
      ≤ |m| * T ^ 62 * (x / L * (4 * κ * (L / z)) + J * (x / L * (6 * κ * D₀ * exp E * T ^ 44))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hJ))
          (by positivity)
    _ = x / L * ((|m| * (4 * κ)) * (T ^ 62 * (L / z)) +
        (|m| * (6 * κ * D₀ * exp E)) * (T ^ 62 * T ^ 44 * J)) := by ring
    _ ≤ x / L * ((|m| * (4 * κ) + |m| * (6 * κ * D₀ * exp E)) *
        (T ^ 62 * (L / z) + T ^ 62 * T ^ 44 * J)) :=
        mul_le_mul_of_nonneg_left (add_mul_le_add_mul_add ha hb (by positivity)
          (by positivity)) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 4096 in
theorem eventually_composite (h₃: BlockSieve) {K: ℕ} (hK: 1 ≤ K) (CN: ℝ) {c Ch κ CΦ: ℝ}
    (M : ℕ → ℝ) (Cj : ℝ) (hc : 0 < c) (hCh : 0 < Ch) (hκ : 1 < κ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ)
      (Φ : ℝ → ℝ), AdmissibleSlots c x u v → (∀ Q, |B Q| ≤ 1) → IsCutoff κ CΦ M x Φ →
      |presieved κ x (x ^ presieveExponent c Ch x)
          (fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K CN x u v B m) -
        ∑ p ∈ primesIcc 2 (κ * x + 1),
          Φ (((p : ℝ) - 1) / x) * endpoint (1 / 2) (1 / 12) K CN x u v B (p - 1) -
        ∑ j ∈ Icc 2 (compositeCutoff Cj x), ((j.factorial : ℝ))⁻¹ *
          compositeSum (1 / 2) (1 / 12) K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
        C * (x / Real.log x) * (logLog x ^ 62 * (Real.log x / x ^ presieveExponent c Ch x) +
          logLog x ^ 62 * logLog x ^ 44 * ((2 : ℝ) ^ compositeCutoff Cj x)⁻¹) := by
  obtain ⟨D₀, hD₀, hrough⟩ := card_rough_le h₃
  obtain ⟨E, hE, hmert⟩ := mertens_second
  refine ⟨|M 0| * (4 * κ + 6 * κ * D₀ * exp E), ?_⟩
  filter_upwards [eventually_presieveExponent hc hCh, eventually_inertPoly_mem hK CN,
    eventually_level hc hCh hκ, eventually_slot_size hc, eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 0, tendsto_logLog.eventually_ge_atTop 2,
    eventually_mul_rpow_le_log_rpow 20 22 one_pos, eventually_ge_atTop (κ + 1)]
    with x ⟨hγ0, _, hγinv, _⟩ hP ⟨_, hκz, _⟩ hsize hx1 hL hT2 hT22 hxκ k hk u v B Φ hslot hB hΦ
  rw [rpow_one, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, rpow_natCast] at hT22
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκx : 0 ≤ κ * x := by positivity
  set T := logLog x
  set γ := presieveExponent c Ch x
  set z := x ^ γ
  set Y := κ * x + 1
  set J := compositeCutoff Cj x
  set G : ℕ → ℝ := fun n => Φ (((n : ℝ) - 1) / x) * endpoint (1 / 2) (1 / 12) K CN x u v B (n - 1)
  have hlz : Real.log z = γ * Real.log x := Real.log_rpow hx0 γ
  have hγL : 20 ≤ γ * Real.log x := by
    rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
    have h1 : 20 * T ^ 22 * γ ≤ Real.log x * γ := mul_le_mul_of_nonneg_right hT22 hγ0.le
    nlinarith
  have hz0 : 0 < z := by positivity
  have hzexp : z = exp (γ * Real.log x) := by rw [← hlz, exp_log hz0]
  have hz20 : 2 ^ 20 ≤ z := by
    rw [hzexp]
    calc (2 : ℝ) ^ 20 ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num)
          (by linarith [add_one_le_exp (1 : ℝ)]) 20
      _ = exp 20 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (γ * Real.log x) := exp_le_exp.2 hγL
  have hz1 : 1 ≤ z := le_trans (by norm_num) hz20
  have hzx : z < x := by nlinarith
  have hzY : z ≤ Y := by nlinarith
  have hYx : Y ≤ x ^ 2 := by nlinarith
  have hY2 : Y ≤ 2 * κ * x := by nlinarith
  have hΦ0 : ∀ t : ℝ, (t < κ⁻¹ ∨ κ < t) → Φ t = 0 := fun t ht => by
    by_contra h
    obtain ⟨h1, h2⟩ := hΦ.2.2.1 t h
    rcases ht with ht | ht <;> linarith
  have hG1 : G 1 = 0 := by
    simp only [G, Nat.cast_one, sub_self, zero_div]
    rw [hΦ0 0 (Or.inl (inv_pos.2 hκ0)), zero_mul]
  have hGY : ∀ n, ⌊Y⌋₊ < n → G n = 0 := by
    intro n hn
    have h1 : Y < n := (Nat.floor_lt (by positivity)).1 hn
    simp only [G]
    rw [hΦ0 _ (Or.inr (by rw [lt_div_iff₀ hx0]; linarith)), zero_mul]
  have hGz : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → G p = 0 := by
    intro p _ hpz
    have h : ((p : ℝ) - 1) / x < κ⁻¹ := by
      rw [div_lt_iff₀ hx0, show κ⁻¹ * x = x / κ by ring, lt_div_iff₀ hκ0]
      nlinarith
    simp only [G]
    rw [hΦ0 _ (Or.inl h), zero_mul]
  have hG₀ : ∀ n ∈ Icc 1 ⌊Y⌋₊, |G n| ≤ |M 0| * T ^ 62 := by
    intro n hn
    obtain ⟨hn1, hnY⟩ := mem_Icc.1 hn
    rcases Nat.lt_or_ge n 2 with h | h
    · rw [show n = 1 by omega, hG1, abs_zero]
      positivity
    have hm : 0 < n - 1 := by omega
    have hmx : ((n - 1 : ℕ) : ℝ) ≤ x ^ 2 := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have : (n : ℝ) ≤ Y := (Nat.le_floor_iff (by positivity)).1 hnY
      linarith
    have hB' := hsize k hk u v B hslot hB
    have hf := hB'.1 (n - 1) hm hmx
    have hC := hB'.2
    have hP1 : |inertPoly (1 / 2) (1 / 12) K CN x (n - 1)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hP (n - 1)]
    have hfC : |slotCount x u v B (n - 1) - slotMean x u v B| ≤ T ^ 62 := by
      have h61 : T ^ 4 ≤ T ^ 61 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h62 : 2 * T ^ 61 ≤ T ^ 62 := by
        have h0 : 0 ≤ T ^ 61 := by positivity
        have : T ^ 62 = T ^ 61 * T := pow_succ T 61
        nlinarith
      calc _ ≤ |slotCount x u v B (n - 1)| + |slotMean x u v B| := abs_sub _ _
        _ ≤ T ^ 62 := by linarith
    simp only [G, endpoint, abs_mul]
    calc |Φ (((n : ℝ) - 1) / x)| * (|inertPoly (1 / 2) (1 / 12) K CN x (n - 1)| *
          |slotCount x u v B (n - 1) - slotMean x u v B|) ≤ |M 0| * (1 * T ^ 62) :=
          mul_le_mul ((abs_le_of_isCutoff hΦ _).trans (le_abs_self _))
            (mul_le_mul hP1 hfC (abs_nonneg _) zero_le_one) (by positivity) (abs_nonneg _)
      _ = |M 0| * T ^ 62 := by ring
  have hrough_eq : presieved κ x z
      (fun m => Φ (m / x) * endpoint (1 / 2) (1 / 12) K CN x u v B m) =
      ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (Rough z), G n := by
    rw [presieved_eq_sum_rough hκx _ (by
      simp only [Nat.cast_zero, zero_div]
      rw [hΦ0 0 (Or.inl (inv_pos.2 hκ0)), zero_mul])]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.1 (mem_filter.1 hn).1).1
    simp only [G, Nat.cast_sub hn1, Nat.cast_one]
  have hprime_eq := sum_rough_prime_eq (Y := Y) G hGz
  have hcomp_eq : ∀ j, compositeSum (1 / 2) (1 / 12) K CN x γ κ j Φ u v B =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin j => primesIcc z Y),
        (if ∀ i, z < (p i : ℝ) then G (∏ i, p i) else 0) := fun j => rfl
  have hdec := abs_sum_rough_sub_le (z := z) (Y := Y) J G hG1 hGY
  rw [hprime_eq] at hdec
  simp only [← hcomp_eq] at hdec
  rw [hrough_eq]
  refine hdec.trans ((sum_bad_le hz1 J G (by positivity) hG₀).trans ?_)
  have hY0 : 0 < Y := hz0.trans_le hzY
  clear_value G J Y z γ T
  have hγT : 1 ≤ T ^ 22 * γ := by
    rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
    linarith
  have hEz : E / Real.log z ≤ E := div_le_self hE (by rw [hlz]; linarith)
  have hlY : Real.log Y ≤ 2 * Real.log x := by
    have := Real.log_le_log hY0 hYx
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hratio : Real.log Y / Real.log z ≤ 2 * T ^ 22 := by
    rw [hlz, div_le_iff₀ (by positivity)]
    calc Real.log Y ≤ 2 * Real.log x * 1 := by rw [mul_one]; exact hlY
      _ ≤ 2 * Real.log x * (T ^ 22 * γ) := mul_le_mul_of_nonneg_left hγT (by positivity)
      _ = 2 * T ^ 22 * (γ * Real.log x) := by ring
  have hratio0 : 0 < Real.log Y / Real.log z := by
    have : 0 < Real.log Y := Real.log_pos (by linarith)
    rw [hlz]
    positivity
  have hprod : ∏ p ∈ primesIoc z Y, (1 + 1 / (p : ℝ)) ≤ 2 * exp E * T ^ 22 := by
    have h1 : ∏ p ∈ primesIoc z Y, (1 + 1 / (p : ℝ)) ≤
        exp (∑ p ∈ primesIoc z Y, (1 : ℝ) / p) := by
      rw [exp_sum]
      exact prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
        linarith [add_one_le_exp (1 / (p : ℝ))]
    have h2 := (abs_le.1 (hmert z Y (by linarith) hzY)).2
    refine h1.trans ((exp_le_exp.2 (show _ ≤ Real.log (Real.log Y / Real.log z) + E by
      linarith)).trans ?_)
    rw [exp_add, exp_log hratio0]
    calc Real.log Y / Real.log z * exp E ≤ 2 * T ^ 22 * exp E :=
          mul_le_mul_of_nonneg_right hratio (exp_pos E).le
      _ = 2 * exp E * T ^ 22 := by ring
  have hS := sum_two_pow_card_primeFactors_le (D := D₀ / Real.log z) hz0.le hzY
    fun Y' h1 h2 => by
      rw [div_mul_eq_mul_div]
      exact hrough z Y' hz20 h1
  rw [hlz] at hS
  exact tail_budget hx0 hL hκ0 hD₀ hE hz1 (by linarith) hγ0 hγT hY0 hY2
    (Nat.floor_le hY0.le) (by have := Nat.lt_floor_add_one z; linarith)
    (prod_nonneg fun p _ => by positivity) hprod hS (by positivity)
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
lemma le_inv_pow_of_le {T C A: ℝ} {a b: ℕ} (hT: 1 ≤ T) (hC: |C| ≤ T) (hA0: 0 ≤ A)
    (hA : A ≤ (T ^ b)⁻¹) (hab : a + 301 ≤ b) : C * T ^ a * A ≤ (T ^ 300)⁻¹ := by
  have hT0 : 0 < T := by linarith
  have h1 : C * T ^ a * A ≤ T * T ^ a * (T ^ b)⁻¹ := by
    have : C * T ^ a ≤ T * T ^ a :=
      mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by positivity)
    calc C * T ^ a * A ≤ T * T ^ a * A := mul_le_mul_of_nonneg_right this hA0
      _ ≤ T * T ^ a * (T ^ b)⁻¹ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine h1.trans ?_
  rw [← pow_succ', mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ hT (by omega)
lemma rpow_neg_le_inv_pow {T a: ℝ} {b: ℕ} (hT: 1 ≤ T) (hab: (b: ℝ) ≤ a) :
    T ^ (-a) ≤ (T ^ b)⁻¹ := by
  rw [rpow_neg (by linarith), ← rpow_natCast]
  exact inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le hT hab)
set_option maxRecDepth 4096 in
lemma eventually_savings {K: ℕ} (hK: 1 ≤ K) {c c' : ℝ} (hc: 0 < c) (hc' : 0 < c') :
    ∀ᶠ x : ℝ in atTop, 1 ≤ logLog x ∧
      exp (-(sieveDepth 200 x : ℝ)) ≤ (logLog x ^ 400)⁻¹ ∧
      ((2 : ℝ) ^ compositeCutoff 1001 x)⁻¹ ≤ (logLog x ^ 600)⁻¹ ∧
      exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) ≤ (logLog x ^ 600)⁻¹ ∧
      1 / Real.log x ≤ (logLog x ^ 400)⁻¹ ∧
      Real.log x / x ^ presieveExponent c 200 x ≤ (logLog x ^ 400)⁻¹ ∧
      Real.log x ^ (-c') ≤ (logLog x ^ 400)⁻¹ ∧
      (compositeCutoff 1001 x : ℝ) ≤ logLog x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [tendsto_logLog.eventually_ge_atTop 1,
    eventually_sieveDepth (Ch := 200) (by norm_num) 0,
    eventually_presieveExponent hc (by norm_num : (0 : ℝ) < 200),
    eventually_mul_rpow_le_log_rpow 1 400 one_pos, eventually_mul_rpow_le_log_rpow 1 400 hc',
    eventually_mul_rpow_le_log_rpow 2 23 one_pos, eventually_mul_logLogLog_le 1002,
    eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0]
    with x hT ⟨_, _, hh⟩ ⟨hγ0, _, hγinv, _⟩ hL400 hLc hL23 hJ hx0 hL
  set T := logLog x
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact log_nonneg hT
  have hpow : ∀ n : ℕ, T ^ (n : ℝ) = T ^ n := fun n => rpow_natCast T n
  rw [one_mul, rpow_one, show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, hpow] at hL400
  rw [one_mul, show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, hpow] at hLc
  rw [rpow_one, show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, hpow] at hL23
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hh.trans (rpow_neg_le_inv_pow hT (by norm_num))
  · refine (two_pow_neg_compositeCutoff_le hT0).trans (rpow_neg_le_inv_pow hT ?_)
    have := log_two_gt_d9
    push_cast
    linarith
  ·
    have hN : 30000 * logLogLog x ≤ inertPerCluster K (30000 * K) x := by
      have := Nat.le_ceil (30000 * K * logLogLog x / K)
      rw [inertPerCluster]
      have h' : 30000 * K * logLogLog x / K = 30000 * logLogLog x := by field_simp
      rw [h'] at this
      rw [h']
      exact this
    have he : exp 1 < 3 := exp_one_lt_three
    have h1 : 600 * logLogLog x ≤ inertPerCluster K (30000 * K) x / (12 * exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc exp (-(inertPerCluster K (30000 * K) x / (12 * exp 1))) ≤ exp (-(600 * logLogLog x)) :=
          exp_le_exp.2 (by linarith)
      _ = T ^ (-(600 : ℝ)) := by rw [logLog_rpow_eq hT0]; ring_nf
      _ ≤ (T ^ 600)⁻¹ := rpow_neg_le_inv_pow hT (by norm_num)
  · rw [one_div]
    exact inv_anti₀ (by positivity) hL400
  ·
    have hγL : 2 * T ≤ presieveExponent c 200 x * Real.log x := by
      rw [one_div, inv_le_iff_one_le_mul₀ hγ0] at hγinv
      have h1 : 2 * T ^ 23 * presieveExponent c 200 x ≤
          Real.log x * presieveExponent c 200 x := mul_le_mul_of_nonneg_right hL23 hγ0.le
      have h2 : T ^ 23 = T * T ^ 22 := by ring
      nlinarith
    have hz : Real.log x ^ 2 ≤ x ^ presieveExponent c 200 x := by
      rw [rpow_def_of_pos hx0, show Real.log x ^ 2 = exp (2 * T) by
        rw [show (2 : ℝ) * T = (2 : ℕ) * T by norm_num, exp_nat_mul, exp_logLog hL]]
      exact exp_le_exp.2 (by linarith)
    rw [div_le_iff₀ (by positivity)]
    calc Real.log x = (T ^ 400)⁻¹ * (T ^ 400 * Real.log x) := by field_simp
      _ ≤ (T ^ 400)⁻¹ * (Real.log x * Real.log x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL400 hL.le) (by positivity)
      _ ≤ (T ^ 400)⁻¹ * x ^ presieveExponent c 200 x :=
          mul_le_mul_of_nonneg_left (by rw [← sq]; exact hz) (by positivity)
  · rw [rpow_neg hL.le]
    exact inv_anti₀ (by positivity) hLc
  · have := Nat.ceil_lt_add_one (show 0 ≤ 1001 * logLogLog x by positivity)
    rw [compositeCutoff]
    linarith
lemma final_budget {T eh iL Lz j2 e1 Lc J C₂ C₃ C₁₂ C₁₀: ℝ} (hT: 1 ≤ T)
    (heh0 : 0 ≤ eh) (heh : eh ≤ (T ^ 400)⁻¹) (hiL0 : 0 ≤ iL) (hiL : iL ≤ (T ^ 400)⁻¹)
    (hLz0 : 0 ≤ Lz) (hLz : Lz ≤ (T ^ 400)⁻¹) (hj20 : 0 ≤ j2) (hj2 : j2 ≤ (T ^ 600)⁻¹)
    (he10 : 0 ≤ e1) (he1 : e1 ≤ (T ^ 600)⁻¹) (hLc0 : 0 ≤ Lc) (hLc : Lc ≤ (T ^ 400)⁻¹)
    (hJ : J ≤ T) (hC₂ : |C₂| ≤ T) (hC₃ : |C₃| ≤ T) (hC₁₂ : |C₁₂| ≤ T)
    (hC₁₂0 : 0 ≤ C₁₂) (hC₁₀ : |C₁₀| ≤ T) :
    C₂ * (T ^ 4 * T ^ 22 * eh + T ^ 4 * iL) + C₃ * (T ^ 62 * Lz + T ^ 62 * T ^ 44 * j2) +
        J * (C₁₂ * Lc) + T ^ 62 * (C₁₀ * (T ^ 22 * e1 + iL)) ≤ 7 * (T ^ 300)⁻¹ := by
  have h1 := le_inv_pow_of_le (a := 26) hT hC₂ heh0 heh (by norm_num)
  have h2 := le_inv_pow_of_le (a := 4) hT hC₂ hiL0 hiL (by norm_num)
  have h3 := le_inv_pow_of_le (a := 62) hT hC₃ hLz0 hLz (by norm_num)
  have h4 := le_inv_pow_of_le (a := 106) hT hC₃ hj20 hj2 (by norm_num)
  have h5 := le_inv_pow_of_le (a := 1) hT hC₁₂ hLc0 hLc (by norm_num)
  have h6 := le_inv_pow_of_le (a := 84) hT hC₁₀ he10 he1 (by norm_num)
  have h7 := le_inv_pow_of_le (a := 62) hT hC₁₀ hiL0 hiL (by norm_num)
  have h5' : J * (C₁₂ * Lc) ≤ C₁₂ * T ^ 1 * Lc := by
    rw [pow_one, mul_comm C₁₂ T, mul_assoc]
    exact mul_le_mul_of_nonneg_right hJ (mul_nonneg hC₁₂0 hLc0)
  have e1' : C₂ * (T ^ 4 * T ^ 22 * eh + T ^ 4 * iL) = C₂ * T ^ 26 * eh + C₂ * T ^ 4 * iL := by
    ring
  have e2' : C₃ * (T ^ 62 * Lz + T ^ 62 * T ^ 44 * j2) =
      C₃ * T ^ 62 * Lz + C₃ * T ^ 106 * j2 := by ring
  have e3' : T ^ 62 * (C₁₀ * (T ^ 22 * e1 + iL)) = C₁₀ * T ^ 84 * e1 + C₁₀ * T ^ 62 * iL := by
    ring
  rw [e1', e2', e3']
  linarith
end
end Sieve
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem distinct_birth_expansion_history (B: ℕ) (hH: H.Truncated B) :
    (if H.DistinctBirths then (1 : ℤ) else 0) =
      ∑ π ∈ Finset.univ.powerset.powerset.filter BirthCollection,
        if birthEvent (H.performedFin B) (H.valueFin B) π then birthMobius π else 0 := by
  have he := distinct_birth_expansion_proof _ (H.performedFin B) (H.valueFin B)
  by_cases hd : H.DistinctBirths
  · have hf := (H.distinctBirths_iff_fin B hH).mp hd
    simpa only [ite_eq_left hd, ite_eq_left hf] using he
  · have hf : ¬ Set.InjOn (H.valueFin B) (H.performedFin B) :=
      fun hf => hd ((H.distinctBirths_iff_fin B hH).mpr hf)
    simpa only [ite_eq_right hd, ite_eq_right hf] using he
end MemoryHistory
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups}
theorem memory_indices_partition {g: P.Group} (z: P.Memory g) (B: Finset (Fin z.card)) :
    deleteMemoryIndices z B + B.val.map (memoryEntry z) = z := by
  have hb : B.val ≤ (Finset.univ : Finset (Fin z.card)).val :=
    (Multiset.le_iff_subset B.nodup).mpr (fun i _ => Finset.mem_univ i)
  have he : (Finset.univ \ B).val + B.val = (Finset.univ : Finset (Fin z.card)).val :=
    Multiset.sub_add_cancel hb
  rw [deleteMemoryIndices_eq_map, ← Multiset.map_add, he, memoryEntry_enumeration]
def selectedPendingPrimes {g: P.Group} (z: P.Memory g) (B: Finset (Fin z.card)) :
    Multiset (P.Prime g) := B.val.map (fun i => (memoryEntry z i).1)
theorem pendingPrimes_add_ghost {g: P.Group} (z w: P.Memory g) :
    pendingPrimes (z + w) = pendingPrimes z + pendingPrimes w :=
  Multiset.map_add _ _ _
theorem pendingPrimes_birthBatch {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g) :
    pendingPrimes (zeroBirthBatch p) = ∑ i : Fin b, ({p i} : Multiset (P.Prime g)) := by
  calc
    _ = (List.ofFn p : Multiset (P.Prime g)) := by
      simp only [pendingPrimes, zeroBirthBatch, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    _ = (Finset.univ : Finset (Fin b)).val.map p := by
      rw [Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]
    _ = _ := (sum_singletons_eq_map Finset.univ p).symm
theorem ghost_live_conservation {M: ℕ} {s t: P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (g : P.BigGroup) :
    pendingPrimes (t.2.2 g) + selectedPendingPrimes (s.2.2 g) (c.1 g) =
      pendingPrimes (s.2.2 g) + ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
  have hs : pendingPrimes (deleteMemoryIndices (s.2.2 g) (c.1 g)) +
      selectedPendingPrimes (s.2.2 g) (c.1 g) = pendingPrimes (s.2.2 g) := by
    have he := congrArg pendingPrimes (memory_indices_partition (s.2.2 g) (c.1 g))
    simpa only [pendingPrimes, Multiset.map_add, Multiset.map_map, Function.comp_def,
      selectedPendingPrimes] using he
  have ht : pendingPrimes (t.2.2 g) = pendingPrimes (deleteMemoryIndices (s.2.2 g) (c.1 g)) +
      ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
    have he := congrArg pendingPrimes (hc g).2
    simpa only [pendingPrimes_add_ghost, pendingPrimes_birthBatch] using he.symm
  rw [ht, add_right_comm, hs]
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem multiset_map_sum {α β ι: Type*} (s: Finset ι) (f: ι → Multiset α) (g: α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Multiset.map_add]
theorem activePrimes_act {M: ℕ} (π: P.Permutations M) (a: P.Labels M) (g: P.Group) :
    activePrimes (P.act π a) g = activePrimes a g := by
  exact Equiv.sum_comp (π g) (fun i => ({a g i} : Multiset (P.Prime g)))
def groupLivePrimes {M: ℕ} (s: P.MemoryState M) (g: P.BigGroup): Multiset (P.Prime g.val) :=
  activePrimes s.2.1 g.val + pendingPrimes (s.2.2 g)
def liveValues {M: ℕ} (s: P.MemoryState M): Multiset ℕ :=
  ∑ g : P.BigGroup, (groupLivePrimes s g).map Subtype.val
def ghostNewValues {M: ℕ} {s t: P.MemoryState M} (c: GhostChoice s t): Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h : Fin (c.2.1 g).val, {(c.2.2 g h).val}
def edgeNewValues {J ell m: ℕ} (ν: Pattern P J ell m) (a: P.Labels (J + ell))
    (prom : P.BigGroup → Finset (Fin (J + ell))) : Multiset ℕ :=
  ∑ g : P.BigGroup, ∑ h ∈ unsharedDroppedSlots ν g.val (prom g), {(a g.val h).val}
theorem liveValues_permActive {M: ℕ} (π: P.Permutations M) (s: P.MemoryState M) :
    liveValues (permuteActive π s) = liveValues s := by
  simp only [liveValues, groupLivePrimes, permuteActive, activePrimes_act]
theorem ghost_liveValues_le {M: ℕ} {s t: P.MemoryState M}
    (c : GhostChoice s t) (hc : ghostChoiceValid c) (ha : s.2.1 = t.2.1) :
    liveValues t ≤ liveValues s + ghostNewValues c := by
  have hg (g : P.BigGroup) : groupLivePrimes t g ≤ groupLivePrimes s g +
      ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
    have hp : pendingPrimes (t.2.2 g) ≤ pendingPrimes (s.2.2 g) +
        ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val)) := by
      rw [← ghost_live_conservation c hc g]
      exact Multiset.le_add_right _ _
    dsimp only [groupLivePrimes]
    rw [← ha]
    calc
      _ ≤ activePrimes s.2.1 g.val + (pendingPrimes (s.2.2 g) +
          ∑ h : Fin (c.2.1 g).val, ({c.2.2 g h} : Multiset (P.Prime g.val))) := add_le_add (le_refl _) hp
      _ = _ := by ac_rfl
  simp only [liveValues, ghostNewValues, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have he := Multiset.map_le_map (f := Subtype.val) (hg g)
  simpa only [Multiset.map_add, multiset_map_sum, Multiset.map_singleton] using he
theorem edge_liveValues_le (hTask: EdgeLiveConservationTask) (A: Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : TransferChoice s) (hc : rawEdgeValid A ν forward u s t c) :
    liveValues t ≤ liveValues s + edgeNewValues ν t.2.1 c.2.1 := by
  simp only [liveValues, edgeNewValues, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g _
  have hp : groupLivePrimes t g ≤ groupLivePrimes s g +
      slotPrimes (t.2.1 g.val) (unsharedDroppedSlots ν g.val (c.2.1 g)) := by
    calc
      _ ≤ groupLivePrimes t g + slotPrimes (s.2.1 g.val)
          (unsharedDroppedSlots ν g.val (c.1 g)) := Multiset.le_add_right _ _
      _ = _ := hTask F P J m A ν forward u s t c hc g
  have he := Multiset.map_le_map (f := Subtype.val) hp
  simpa only [Multiset.map_add, slotPrimes, multiset_map_sum, Multiset.map_singleton] using he
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem ghost_liveValues_le (hH: H.Valid) (i: Fin (n + 1)) :
    liveValues (H.after i) ≤ liveValues (H.before i) + H.ghostBirthValues i :=
  Erdos821.S2Core.ghost_liveValues_le (H.ghost i) (hH.2.2.1 i).2.2 (hH.2.2.1 i).2.1
theorem edge_liveValues_le (hTask: EdgeLiveConservationTask) (hH: H.Valid) (i: Fin n) :
    liveValues (H.before i.succ) ≤ liveValues (H.after i.castSucc) + H.freshBirthValues i := by
  have he := Erdos821.S2Core.edge_liveValues_le hTask A (A.pattern (H.edge i).2.2.1)
    (edgeForward i) (H.edge i).2.2.2.1 (permuteActive (H.edge i).1 (H.after i.castSucc))
    (permuteActive (H.edge i).2.1 (H.before i.succ)) (H.edge i).2.2.2.2 (hH.2.2.2 i).1
  rw [liveValues_permActive, liveValues_permActive] at he
  exact he
end MemoryHistory
end Erdos821.S2Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
