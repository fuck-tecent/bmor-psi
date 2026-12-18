import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart2
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesSetsBridge

namespace FHayes
open Polynomial FqMonicThree.Jet
open scoped Classical

variable (K : Type*) [Field K]

theorem isCoprime_of_residue_isUnit (p m : K[X])
    (h : IsUnit (AdjoinRoot.mk m p)) : IsCoprime p m := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (g := m) (↑(u⁻¹) : AdjoinRoot m)
  have hz : AdjoinRoot.mk m (q * p - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hq, ← hu]
    simp
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_eq_zero.mp hz
  refine ⟨q, -b, ?_⟩
  linear_combination hb

theorem residueUnit_eq_iff (p a m : K[X]) (hp : IsCoprime p m)
    (ha : IsCoprime a m) :
    residueUnit K p m hp = residueUnit K a m ha ↔ m ∣ p - a := by
  rw [← AdjoinRoot.mk_eq_mk]
  constructor
  · intro h
    simpa only [residueUnit_val] using congrArg Units.val h
  · intro h
    apply Units.ext
    simpa only [residueUnit_val] using h

noncomputable def unitsEquivCoprimeReps (m : K[X]) (hm : m.Monic)
    (S : Finset K[X]) (hS : ∀ p, p ∈ S ↔ p.degree < m.degree) :
    (AdjoinRoot m)ˣ ≃ {p // p ∈ S.filter (fun p => IsCoprime p m)} where
  toFun u := ⟨AdjoinRoot.modByMonicHom hm ↑u, by
    rw [Finset.mem_filter, hS]
    constructor
    · obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (g := m) (↑u : AdjoinRoot m)
      rw [← hp, AdjoinRoot.modByMonicHom_mk]
      exact degree_modByMonic_lt p hm
    · apply isCoprime_of_residue_isUnit K
      rw [AdjoinRoot.mk_leftInverse hm]
      exact u.isUnit⟩
  invFun p := residueUnit K p.1 m (Finset.mem_filter.mp p.2).2
  left_inv u := by
    apply Units.ext
    rw [residueUnit_val, AdjoinRoot.mk_leftInverse hm]
  right_inv p := by
    apply Subtype.ext
    change AdjoinRoot.modByMonicHom hm
      (residueUnit K p.1 m (Finset.mem_filter.mp p.2).2 : AdjoinRoot m) = p.1
    rw [residueUnit_val, AdjoinRoot.modByMonicHom_mk]
    exact (modByMonic_eq_self_iff hm).mpr ((hS p.1).mp (Finset.mem_filter.mp p.2).1)

theorem card_mixedRay_one [Finite K] (m : K[X]) (hm : m.Monic)
    (S : Finset K[X]) (hS : ∀ p, p ∈ S ↔ p.degree < m.degree) :
    Nat.card ((AdjoinRoot m)ˣ × unitsAt K 1) =
      Nat.card K * (S.filter (fun p => IsCoprime p m)).card := by
  rw [Nat.card_prod, cardinalAt, pow_one,
    Nat.card_congr (unitsEquivCoprimeReps K m hm S hS)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.mul_comm _ _

theorem classAt_reverse_eq_one_iff (p : K[X]) (hp : p.Monic) :
    classAt K 1 p.reverse = 1 ↔ p.nextCoeff = 0 := by
  rw [← map_one (classAt K 1)]
  change AdjoinRoot.mk ((X : K[X]) ^ 2) p.reverse =
    AdjoinRoot.mk ((X : K[X]) ^ 2) 1 ↔ _
  rw [AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
  constructor
  · intro h
    simpa [coeff_one_reverse, Polynomial.coeff_one] using h 1 (by decide)
  · intro h i hi
    interval_cases i
    · simp [coeff_zero_reverse, hp]
    · simp [coeff_one_reverse, Polynomial.coeff_one, h]

theorem card_mixedRay_one_natDegree [Finite K] (m : K[X]) (hm : m.Monic)
    (S : Finset K[X]) (hS : ∀ p, p ∈ S ↔ p = 0 ∨ p.natDegree < m.natDegree) :
    Nat.card ((AdjoinRoot m)ˣ × unitsAt K 1) =
      Nat.card K * (S.filter (fun p => IsCoprime p m)).card := by
  apply card_mixedRay_one K m hm S
  intro p
  rw [hS, degree_eq_natDegree hm.ne_zero]
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, false_or]
    exact natDegree_lt_iff_degree_lt hp

theorem reciprocalAt_one_eq_iff [Fintype K] [DecidableEq K]
    (p : K[X]) (hp : p.Monic) :
    reciprocalAt K 1 p hp = 1 ↔ p.nextCoeff = 0 := by
  rw [← classAt_reverse_eq_one_iff K p hp]
  constructor
  · intro h
    have hv := congrArg (fun u : unitsAt K 1 => (u.1 : TruncAt K 1)) h
    simpa only [reciprocalAt_val, OneMemClass.coe_one, Units.val_one] using hv
  · intro h
    apply Subtype.ext
    apply Units.ext
    simpa only [reciprocalAt_val, OneMemClass.coe_one, Units.val_one] using h

theorem mixedRayAt_one_eq_iff [Fintype K] [DecidableEq K]
    (m a : K[X]) (ha : IsCoprime a m) (p : GoodPolynomial K m)
    (n : ℕ) (hn : 0 < n) (hp : p.1.natDegree = n) :
    mixedRayAt K 1 m p = (residueUnit K a m ha, 1) ↔
      m ∣ p.1 - a ∧ p.1.coeff (n - 1) = 0 := by
  change (residueUnit K p.1 m p.2.2, reciprocalAt K 1 p.1 p.2.1) = _ ↔ _
  rw [Prod.mk.injEq, residueUnit_eq_iff K, reciprocalAt_one_eq_iff K]
  simp only [nextCoeff, hp, ite_eq_right hn.ne']

theorem card_mixedRay_vecSet3 (m : Polynomial (ZMod 3)) (hm : m.Monic) :
    Nat.card ((AdjoinRoot m)ˣ × unitsAt (ZMod 3) 1) =
      3 * ((HayesSets.vecSet3 m.natDegree).filter (fun p => IsCoprime p m)).card := by
  have hS (p : Polynomial (ZMod 3)) :
      p ∈ HayesSets.vecSet3 m.natDegree ↔ p.degree < m.degree := by
    rw [HayesSets.mem_vecSet3_iff, degree_eq_natDegree hm.ne_zero]
  simpa using card_mixedRay_one (ZMod 3) m hm (HayesSets.vecSet3 m.natDegree) hS

theorem card_mixedRay_modulus_one [Finite K] :
    Nat.card ((AdjoinRoot (1 : K[X]))ˣ × unitsAt K 1) = Nat.card K := by
  have hS (p : K[X]) : p ∈ ({0} : Finset K[X]) ↔
      p = 0 ∨ p.natDegree < (1 : K[X]).natDegree := by simp
  simpa only [isCoprime_one_right, Finset.filter_true, Finset.card_singleton, mul_one]
    using card_mixedRay_one_natDegree K 1 monic_one {0} hS

end FHayes
