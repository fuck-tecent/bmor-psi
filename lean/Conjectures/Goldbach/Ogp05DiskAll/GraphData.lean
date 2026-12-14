import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.DiskWord
import Conjectures.Goldbach.Ogp05DiskAll.Joined
import Conjectures.Goldbach.Ogp05DiskAll.Data

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real
open scoped Classical
noncomputable section

/- A single bin, its column alphabets and the available padding products. -/
structure ShiftGraph (L : ℝ) where
  h : G
  hn : h ≠ 0
  hh : (gnorm h : ℝ) ≤ exp L
  J : ℕ
  hJ : 1 ≤ J
  hJL : (J : ℝ) ≤ log L
  data : ProhibitedPrimeFamily h J ⌊100 * log L⌋₊
  P : Fin J → Finset G
  Q : Finset G
  hP : ∀ j, P j ⊆ data.P
  hQ : Q ⊆ retainedPrimeDivisors data.Q
  hdis : ∀ j l, l ≠ j → Disjoint (P j) (P l)
  mass : ∀ j, 1 ≤ primeHarmonicMass (P j)
  top : ∀ j, primeHarmonicMass (P j) ≤ 2 * GaussDisk.W
  tot : primeHarmonicMass data.P ≤ L ^ 2
  pmass : primeHarmonicMass data.Q ≤ L ^ 2
  low : ∀ p ∈ data.P, exp (L ^ (199/200:ℝ)) ≤ (gnorm p : ℝ)
  up : ∀ p ∈ data.P ∪ data.Q, (gnorm p : ℝ) ≤ exp L
  cardP : ((data.P ∪ data.Q).card : ℝ) ≤ exp L
  cardPairs : (data.pairs.card : ℝ) ≤ exp (101*L)
  qlim : ∀ q ∈ Q, (gnorm q : ℝ) ≤ exp (100*L+1)
  qmem : ∀ dq ∈ data.pairs, dq.2 ∈ Q
  dlim : ∀ w : (j : Fin J) → P j, (gnorm (∏ j, (w j).val) : ℝ) ≤ exp (2*L)

def shortLength (L : ℝ) := ⌊L ^ (1/10 : ℝ)⌋₊
def traceBudget (L : ℝ) := 2 * ⌊L⌋₊ + ⌊L ^ (1/12 : ℝ)⌋₊ * shortLength L
def paddingCap (J : ℕ) := exp (4 * J)
def spectralBase (J : ℕ) := paddingCap J * (2 * exp 150 * √GaussDisk.W)^J
def liftedBase (J : ℕ) := paddingCap J * (exp 200 * √GaussDisk.W)^J

theorem cap_one (J : ℕ) : 1 ≤ paddingCap J := one_le_exp (by positivity)

namespace ShiftGraph
variable {L : ℝ} (u : ShiftGraph L)

abbrev Label := (j : Fin u.J) → u.P j
abbrev Letter := u.Label × (u.Q × Bool)
abbrev Words (k : ℕ) := (Fin k → u.Letter) × (Fin k → u.Letter)
abbrev Array (k : ℕ) := ColumnPrimeAssignment u.J (2*k) u.P × (Fin (2*k) → u.Q)
abbrev tuple (d : u.Label) : G := ∏ j, (d j).val
abbrev pair (d q : G) : Prop := (d,q) ∈ u.data.pairs
abbrev g (z : G) := actualPaddingVertex u.data.Q z
abbrev keep (z : G) := ¬ProhibitedSite u.h (shortLength L) u.pair z
abbrev degreeCut := actualPaddingDegreeCut u.data.Q L
abbrev center (d : G) := centeredTuple d.primeFactors
abbrev K := paddingCap u.J

def weight : SignedStep → G → ℝ :=
  maskedSignedIntegerWeight u.Q actualPaddingCoefficient u.pair u.g center
    L u.K (fun _ => u.degreeCut) u.h u.keep

theorem weight_flip (t : SignedStep) (n : G) :
    u.weight t.flip (n + t.displacement u.h) = u.weight t n :=
  maskedSignedIntegerWeight_flip _ _ _ _ _ _ _ _ _ _ _ _

theorem weight_supported (t : SignedStep) (n : G) (h : u.weight t n ≠ 0) :
    (t.tuple,t.padding) ∈ u.data.pairs := by
  unfold weight maskedSignedIntegerWeight at h
  exact (signedIntegerWeight_nonzero _ _ _ _ _ _ _ _ _ _ _
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2).2.1

theorem hprime (j : Fin u.J) (p : G) (hp : p ∈ u.P j) : IsPrimaryPrime p :=
  u.data.primeP _ (u.hP j hp)

theorem hinj : Function.Injective u.tuple := primeTuple_injective u.hprime u.hdis

theorem tuple_ne (x : u.Label) : u.tuple x ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => (u.hprime j _ (x j).property).ne_zero

theorem hB (p : G) (hp : p ∈ u.data.P ∪ u.data.Q) :
    gnorm p ≤ ⌊exp L⌋₊ := Nat.le_floor (u.up p hp)

theorem mass_eq (S : Finset G) :
    primeHarmonicMass S = ∑ p ∈ S, (gnorm p : ℝ)⁻¹ :=
  sum_coe_sort S (fun p => (gnorm p : ℝ)⁻¹)

theorem mass_le {S T : Finset G} (h : S ⊆ T) :
    primeHarmonicMass S ≤ primeHarmonicMass T := by
  rw [mass_eq, mass_eq]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem one_tot : 1 ≤ primeHarmonicMass u.data.P := by
  let j : Fin u.J := ⟨0, u.hJ⟩
  exact (u.mass j).trans (mass_le (u.hP j))

theorem pool_ne : (u.data.P ∪ u.data.Q).Nonempty := by
  by_contra hn
  have h : u.data.P = ∅ := eq_empty_of_forall_notMem fun _ hp => hn ⟨_, mem_union_left _ hp⟩
  have h1 := u.one_tot
  rw [h, mass_eq, sum_empty] at h1
  exact not_lt.mpr h1 zero_lt_one

theorem dsub (w : u.Label) (j : Fin u.J) :
    gnorm (∏ l ∈ univ.erase j, (w l).val) ≤ ⌊exp (2*L)⌋₊ := by
  apply Nat.le_floor
  refine le_trans ?_ (u.dlim w)
  rw [← GaussDisk.N_nat, ← GaussDisk.N_nat]
  exact GaussDisk.N_dvd (u.tuple_ne w) (prod_dvd_prod_of_subset _ _ (fun j => (w j).val) (erase_subset _ _))

def walks {V : Type} [Fintype V] (embed : V → u.Label × G) (k : ℕ)
    (x : u.Label × G) : Finset (u.Words k) :=
  actualClosedPairCatalog embed u.Q u.tuple u.h (fun _ _ _ => True) u.data.pairs k x

def slice {V : Type} [Fintype V] (embed : V → u.Label × G)
    (x : u.Label × G) {k : ℕ} (forward : Fin (2*k) → Bool) : Finset (u.Array k) :=
  closedTraceFiber u.Q (u.walks embed k x) forward

def word {k : ℕ} (forward : Fin (2*k) → Bool) (a : u.Array k) :=
  columnTupleWord a.1 forward (fun i => (a.2 i).val)

def modelMean {k : ℕ} (forward : Fin (2*k) → Bool) (a : u.Array k) :=
  |prohibitedCenteredAverage u.data u.hB (shortLength L) (traceBudget L)
    (u.word forward a) (actualColumnLabel u.data u.hP a.1)
    (actualColumnWeight u.data actualPaddingCoefficient u.pair u.g L u.K
      (fun _ => u.degreeCut) forward a)|

theorem slice_closed {V : Type} [Fintype V] {embed : V → u.Label × G}
    {x : u.Label × G} {k : ℕ} {forward : Fin (2*k) → Bool} {a : u.Array k}
    (ha : a ∈ u.slice embed x forward) :
    wordDisplacement u.h (u.word forward a) = 0 := by
  obtain ⟨p,hp,he⟩ := closedTraceFiber_word u.Q (u.walks embed k x) forward a ha
  rw [word, he]
  exact integer_closed_word_displacement _ _ _ _ _ _ (mem_filter.mp hp).2.1.1

end ShiftGraph
