import Conjectures.Oeis.A167604.StartupData00
import Conjectures.Oeis.A167604.StartupData01
import Conjectures.Oeis.A167604.StartupData02
import Conjectures.Oeis.A167604.StartupData03
import Conjectures.Oeis.A167604.StartupData04
import Conjectures.Oeis.A167604.StartupData05
import Conjectures.Oeis.A167604.StartupData06
import Conjectures.Oeis.A167604.StartupData07
import Conjectures.Oeis.A167604.StartupData08
import Conjectures.Oeis.A167604.StartupData09
import Conjectures.Oeis.A167604.StartupData10
import Conjectures.Oeis.A167604.StartupData11
import Conjectures.Oeis.A167604.StartupData12
import Conjectures.Oeis.A167604.StartupData13
import Conjectures.Oeis.A167604.StartupData14
import Conjectures.Oeis.A167604.StartupData15
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol


/- GPT-6 (OpenAI Codex) for seafire (@Ununi1).
  Private draft for L-oeis-a167604. This file proves the combinatorial
  implications and does not assume any extra logical axioms. -/
open Finset

namespace ChuaDynamics

/-- Through time n all known primes stay below Y and at least nine tenths
lie below X. Both thresholds are evaluated at the same time n. -/
def Growth (q X Y : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → q i ≤ Y n) ∧
  9 * n ≤ 10 * ((range n).filter fun j => q (j+1) ≤ X n).card

/-- One exception per block of ten, with a clean initial segment. -/
theorem sparse_failures {q X : ℕ → ℕ} {K n : ℕ} (hK : 10 ≤ K)
    (hX : Monotone X) (hKn : K ≤ n)
    (hbase : ∀ i, 1 ≤ i → i ≤ K → q i ≤ X K)
    (hgap : ∀ i j, K ≤ i → i < j → j < n →
      X i < q (i+1) → X j < q (j+1) → i+10 ≤ j) :
    9 * n ≤ 10 * ((range n).filter fun j => q (j+1) ≤ X n).card := by
  let B := (range n).filter fun j => ¬q (j+1) ≤ X n
  have mem (i : ℕ) (hi : i ∈ B) : K ≤ i ∧ i < n ∧ X i < q (i+1) := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    have h3 := mem_range.mp h1
    refine ⟨?_, h3, lt_of_le_of_lt (hX h3.le) (lt_of_not_ge h2)⟩
    by_contra h
    exact h2 (le_trans (hbase (i+1) (by omega) (by omega)) (hX hKn))
  have hB : B.card ≤ (range (n / 10)).card := by
    apply card_le_card_of_injOn (fun i => (i-10)/10)
    · intro i hi
      obtain ⟨h1,h2,_⟩ := mem i hi
      apply mem_range.mpr
      change (i-10)/10 < n/10
      omega
    · intro i hi j hj heq
      obtain ⟨h1,h2,h3⟩ := mem i hi
      obtain ⟨h4,h5,h6⟩ := mem j hj
      change (i-10)/10 = (j-10)/10 at heq
      rcases lt_trichotomy i j with hij | hij | hij
      · have := hgap i j h1 hij h5 h3 h6
        omega
      · exact hij
      · have := hgap j i h4 hij h2 h6 h3
        omega
  rw [card_range] at hB
  have h := card_filter_add_card_filter_not (s := range n) (fun j => q (j+1) ≤ X n)
  change _ + B.card = (range n).card at h
  rw [card_range] at h
  omega

/-- Strong induction extending the initial certificate. -/
theorem growth_of_gaps {q X Y : ℕ → ℕ} {K : ℕ} (hK : 10 ≤ K)
    (hX : Monotone X) (hY : Monotone Y) (hXY : X K ≤ Y K)
    (hbase : ∀ i, 1 ≤ i → i ≤ K → q i ≤ X K)
    (hupper : ∀ i, K ≤ i → Growth q X Y i → q (i+1) ≤ Y i)
    (hgap : ∀ i j, K ≤ i → i < j → j < i+10 →
      (∀ t, i ≤ t → t ≤ j → Growth q X Y t) →
      X i < q (i+1) → X j < q (j+1) → False)
    (n : ℕ) (hn : K ≤ n) : Growth q X Y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro i hi hin
      by_cases hh : i ≤ K
      · exact le_trans (hbase i hi hh) (le_trans hXY (hY hn))
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact le_trans (hupper j (by omega) (ih j (by omega) (by omega))) (hY (by omega))
    · apply sparse_failures hK hX hn hbase
      intro i j hi hij hj h1 h2
      by_contra h
      exact hgap i j hi hij (by omega) (fun t ht ht' => ih t (by omega) (by omega)) h1 h2

/-- The square and opposite-sign witnesses from the two character estimates
suffice to propagate the growth bounds. J n r is the quadratic character of
the negative product at time n modulo r. -/
theorem growth_of_signs {q X Y : ℕ → ℕ} {K : ℕ}
    (Full : ℕ → ℕ → Prop) (J : ℕ → ℕ → ℤ)
    (hK : 10 ≤ K) (hX : Monotone X) (hY : Monotone Y) (hXY : X K ≤ Y K)
    (hbase : ∀ i, 1 ≤ i → i ≤ K → q i ≤ X K)
    (hpick : ∀ i r, Full i r → J i r = 1 → q (i+1) ≤ r)
    (hplus : ∀ i, K ≤ i → Growth q X Y i →
      ∃ r ≤ Y i, Full i r ∧ J i r = 1)
    (hopp : ∀ i j, K ≤ i → i < j → j < i+10 →
      (∀ t, i ≤ t → t ≤ j → Growth q X Y t) →
      ∃ r ≤ X i, Full i r ∧ Full j r ∧ J i r * J j r = -1)
    (n : ℕ) (hn : K ≤ n) : Growth q X Y n := by
  refine growth_of_gaps hK hX hY hXY hbase ?_ ?_ n hn
  · intro i hi hG
    obtain ⟨r,hr,hF,hJ⟩ := hplus i hi hG
    exact le_trans (hpick i r hF hJ) hr
  · intro i j hi hij hj hG h1 h2
    obtain ⟨r,hr,hFi,hFj,hJ⟩ := hopp i j hi hij hj hG
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hJ with h | h
    · exact (not_le_of_gt h1) (le_trans (hpick i r hFi h.1) hr)
    · exact (not_le_of_gt h2) (le_trans (hpick j r hFj h.2) (le_trans hr (hX hij.le)))

/-- Within a finite group, a growing family of nonempty subsets, closed
from one time to the next under multiplication by the current term,
either fills the group or forces all late terms into a proper subgroup. -/
theorem stable_image {G : Type*} [Group G] [Finite G]
    (D : ℕ → Set G) (q : ℕ → G)
    (hne : ∀ n, (D n).Nonempty)
    (hinc : ∀ n, D n ⊆ D (n+1))
    (hmul : ∀ n a, a ∈ D n → q (n+1) * a ∈ D (n+1)) :
    (∃ n, D n = Set.univ) ∨
    ∃ H : Subgroup G, H ≠ ⊤ ∧ ∃ n₀, ∀ n, n₀ ≤ n → q n ∈ H := by
  classical
  by_cases h : ∃ n, D n = Set.univ
  · exact Or.inl h
  right
  have hD : Monotone D := monotone_nat_of_le_succ hinc
  let _ := Fintype.ofFinite G
  have hfinite : (Set.range D).Finite := Set.toFinite (Set.range D)
  obtain ⟨A, ⟨k,rfl⟩, hmax⟩ := Set.Finite.exists_maximalFor id (Set.range D) hfinite (Set.range_nonempty D)
  have hstay (i : ℕ) (hi : k ≤ i) : D i ⊆ D k :=
    hmax (show D i ∈ Set.range D from ⟨i,rfl⟩) (hD hi)
  let H : Subgroup G :=
    { carrier := {g | ∀ a, a ∈ D k → g * a ∈ D k}
      one_mem' := fun a ha => (one_mul a).symm ▸ ha
      mul_mem' := by
        intro g g' hg hg' a ha
        rw [mul_assoc]
        exact hg _ (hg' a ha)
      inv_mem' := by
        intro g hg a ha
        let F : ↥(D k) → ↥(D k) := fun x => ⟨g * x.val, hg _ x.property⟩
        have hF : Function.Injective F := by
          intro x y hxy
          exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy : g * x.val = g * y.val))
        obtain ⟨x, hx⟩ := Finite.surjective_of_injective hF ⟨a,ha⟩
        have heq : g * x.val = a := congrArg Subtype.val hx
        rw [← heq, inv_mul_cancel_left]
        exact x.property }
  refine ⟨H, ?_, k+1, ?_⟩
  · intro htop
    apply h
    refine ⟨k, Set.eq_univ_of_forall (fun x => ?_)⟩
    obtain ⟨a, ha⟩ := hne k
    have hi : x * a⁻¹ ∈ H := by rw [htop]; exact Subgroup.mem_top _
    have hy := hi a ha
    rw [inv_mul_cancel_right] at hy
    exact hy
  · intro n hn
    cases n with
    | zero => omega
    | succ i =>
      intro a ha
      exact hstay _ (by omega) (hmul i a (hD (by omega) ha))

/-- A subgroup containing the residue of every prime off a finite set
has to contain every unit. Prime factors may be repeated in the chosen
CRT representative. -/
theorem all_residues_of_almost_all_primes {r : ℕ} [Fact r.Prime]
    (H : Subgroup (ZMod r)ˣ) (E : Finset ℕ)
    (h : ∀ p, p.Prime → r ≠ p → p ∉ E →
      ∃ u : (ZMod r)ˣ, (u : ZMod r) = (p : ZMod r) ∧ u ∈ H) :
    H = ⊤ := by
  classical
  apply (Subgroup.eq_top_iff' H).mpr
  intro g
  let S := E.filter fun p => p.Prime ∧ r ≠ p
  have hco : Nat.Coprime r (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_, hprime, hne⟩ := mem_filter.mp hp
    exact (Nat.coprime_primes Fact.out hprime).mpr hne
  obtain ⟨m, hr, hS⟩ := Nat.chineseRemainder hco (g : ZMod r).val 1
  have hmg : (m : ZMod r) = (g : ZMod r) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hr, ZMod.natCast_zmod_val]
  have hnd : ¬ r ∣ m := by
    intro hd
    exact g.ne_zero (hmg.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  have hrep (a : ℕ) (ha : a ∣ m) :
      ∃ u : (ZMod r)ˣ, (u : ZMod r) = (a : ZMod r) ∧ u ∈ H := by
    induction a using Nat.recOnMul with
    | zero => exact (hnd (dvd_trans (dvd_zero _) ha)).elim
    | one => exact ⟨1, (Nat.cast_one).symm, H.one_mem⟩
    | prime p hp =>
      have hne : r ≠ p := fun heq => hnd (heq.symm ▸ ha)
      apply h p hp hne
      intro he
      have hm : p ∈ S := mem_filter.mpr ⟨he,hp,hne⟩
      have hdiv : p ∣ ∏ j ∈ S, j := dvd_prod_of_mem (fun j => j) hm
      exact hp.ne_one (Nat.eq_one_of_dvd_one ((hS.dvd_iff hdiv).mp ha))
    | mul a b ia ib =>
      obtain ⟨u, hu, hu'⟩ := ia (dvd_trans (dvd_mul_right _ _) ha)
      obtain ⟨v, hv, hv'⟩ := ib (dvd_trans (dvd_mul_left _ _) ha)
      refine ⟨u*v, ?_, H.mul_mem hu' hv'⟩
      rw [Units.val_mul, hu, hv, Nat.cast_mul]
  obtain ⟨u, hu, hu'⟩ := hrep m (dvd_refl m)
  have heq : u = g := Units.ext (hu.trans hmg)
  exact heq ▸ hu'

/-- A tail constrained to a proper subgroup omits infinitely many primes.
No assertion about the distribution of primes in progressions is needed. -/
theorem infinite_omissions {r : ℕ} [Fact r.Prime]
    (q : ℕ → ℕ) (H : Subgroup (ZMod r)ˣ) (hH : H ≠ ⊤)
    (hTail : ∃ N, ∀ n, N ≤ n →
      ∃ u : (ZMod r)ˣ, (u : ZMod r) = (q n : ZMod r) ∧ u ∈ H) :
    Set.Infinite {p : ℕ | p.Prime ∧ ∀ n, 1 ≤ n → q n ≠ p} := by
  classical
  obtain ⟨N, hN⟩ := hTail
  intro hf
  let E := hf.toFinset ∪ (range N).image q
  apply hH
  apply all_residues_of_almost_all_primes H E
  intro p hp _ hbad
  have hfirst : p ∉ hf.toFinset := fun hg => hbad (mem_union.mpr (Or.inl hg))
  have he : ∃ n, 1 ≤ n ∧ q n = p := by
    by_contra hn
    exact hfirst (hf.mem_toFinset.mpr ⟨hp, fun n h1 h2 => hn ⟨n,h1,h2⟩⟩)
  obtain ⟨n,_,rfl⟩ := he
  apply hN
  by_contra hlt
  exact hbad (mem_union.mpr (Or.inr (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)))

end ChuaDynamics

open Finset

/-
  Private A167604 component. Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
  No analytic statement or numerical certificate is assumed by the algebraic lemmas.
-/
namespace ChuaCore

def factors (n : ℕ) : ℕ := ∏ d ∈ n.divisors, (d + n / d)

def step (n : ℕ) : ℕ := (factors n).minFac

def P : ℕ → ℕ
  | 0 => 1
  | k + 1 => P k * step (P k)

def q : ℕ → ℕ
  | 0 => 1
  | k + 1 => step (P k)

theorem step_prime {n : ℕ} (hn : n ≠ 0) : (step n).Prime := by
  apply Nat.minFac_prime
  intro h
  have ha : 1 + n / 1 ∣ factors n :=
    dvd_prod_of_mem (fun d => d + n / d) (Nat.one_mem_divisors.mpr hn)
  rw [h, Nat.div_one] at ha
  have := Nat.le_of_dvd (by decide : 0 < 1) ha
  omega

theorem candidate_iff {r n : ℕ} (hr : r.Prime) (hn : n ≠ 0) :
    r ∣ factors n ↔ ∃ d, d ∣ n ∧ r ∣ d + n / d := by
  unfold factors
  rw [hr.prime.dvd_finsetProd_iff]
  simp only [Nat.mem_divisors, hn, ne_eq, not_false_eq_true, and_true]

theorem fresh {r n : ℕ} (hr : r.Prime) (hn : Squarefree n)
    (hf : r ∣ factors n) : ¬r ∣ n := by
  intro hn'
  obtain ⟨d, hd, he⟩ := (candidate_iff hr hn.ne_zero).mp hf
  have ha := Nat.mul_div_cancel' hd
  have hpair : r ∣ d ∧ r ∣ n / d := by
    have h := hn'
    rw [← ha] at h
    rcases hr.dvd_mul.mp h with h | h
    · exact ⟨h, (Nat.dvd_add_iff_right h).mpr he⟩
    · exact ⟨(Nat.dvd_add_iff_left h).mpr he, h⟩
  apply Nat.squarefree_iff_prime_squarefree.mp hn r hr
  exact ha ▸ Nat.mul_dvd_mul hpair.1 hpair.2

theorem step_fresh {n : ℕ} (hn : Squarefree n) : ¬ step n ∣ n :=
  fresh (step_prime hn.ne_zero) hn (Nat.minFac_dvd _)

theorem sf (k : ℕ) : Squarefree (P k) := by
  induction k with
  | zero => exact squarefree_one
  | succ k ih =>
    have hp := step_prime ih.ne_zero
    have hc := (hp.coprime_iff_not_dvd.mpr (step_fresh ih)).symm
    exact (Nat.squarefree_mul hc).mpr ⟨ih, hp.prime.squarefree⟩

theorem qprime (k : ℕ) : (q (k+1)).Prime := step_prime (sf k).ne_zero

theorem Pmon {i k : ℕ} (hi : i ≤ k) : P i ∣ P k := by
  induction k, hi using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih => exact dvd_mul_of_dvd_left ih _

theorem qmem {i k : ℕ} (hi : i < k) : q (i + 1) ∣ P k :=
  dvd_trans (dvd_mul_left _ (P i)) (Pmon hi)

theorem no_repeat {i k : ℕ} (hi : i < k) : q (i + 1) ≠ q (k + 1) := by
  intro h
  have hm := qmem hi
  rw [h] at hm
  exact step_fresh (sf k) hm

theorem qinj : Function.Injective (fun i => q (i+1)) := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact (no_repeat h he).elim
  · exact h
  · exact (no_repeat h he.symm).elim

theorem occurs_of_dvd {r : ℕ} (hr : r.Prime) (k : ℕ) (h : r ∣ P k) :
    ∃ i, i < k ∧ q (i + 1) = r := by
  induction k with
  | zero => exact (hr.not_dvd_one h).elim
  | succ k ih =>
    rcases hr.dvd_mul.mp (show r ∣ P k * q (k + 1) from h) with h'|h'
    · obtain ⟨i, hi, e⟩ := ih h'
      exact ⟨i, by omega, e⟩
    · exact ⟨k, by omega, ((Nat.prime_dvd_prime_iff_eq hr (qprime k)).mp h').symm⟩

theorem factor_square {r n : ℕ} (hr : r.Prime) (hn : n ≠ 0) (hrn : ¬r ∣ n) :
    r ∣ factors n ↔ ∃ d, d ∣ n ∧ r ∣ d^2 + n := by
  rw [candidate_iff hr hn]
  apply exists_congr
  intro d
  refine and_congr_right fun hd => ?_
  have h : d^2 + n = d * (d + n/d) := by
    rw [mul_add, pow_two, Nat.mul_div_cancel' hd]
  rw [h, hr.dvd_mul, or_iff_right (show ¬ r ∣ d from fun he => hrn (dvd_trans he hd))]

theorem chosen_bound {k r : ℕ} (hr : r.Prime) (hrk : ¬r ∣ P k)
    (hw : ∃ d, d ∣ P k ∧ r ∣ d^2 + P k) : q (k+1) ≤ r :=
  Nat.minFac_le_of_dvd hr.two_le ((factor_square hr (sf k).ne_zero hrk).mpr hw)

theorem eventually_above (u : ℕ) :
    ∃ k₀, ∀ k ≥ k₀, u < q (k + 1) := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic u).preimage (qinj.injOn)).bddAbove
  refine ⟨b+1, ?_⟩
  intro k hk
  by_contra! h
  have : k ≤ b := hb (show k ∈ (fun i => q (i + 1)) ⁻¹' Set.Iic u from h)
  omega

def missed (r : ℕ) : Prop := r.Prime ∧ ∀ i, q (i + 1) ≠ r

def D (r k : ℕ) : Set (ZMod r)ˣ :=
  {u | ∃ d, d ∣ P k ∧ (d : ZMod r) = ↑u}

theorem Done (r k : ℕ) : (1 : (ZMod r)ˣ) ∈ D r k :=
  ⟨1, one_dvd _, by simp⟩

theorem Dmono (r : ℕ) {k l : ℕ} (h : k ≤ l) : D r k ⊆ D r l := by
  rintro u ⟨d, hd, he⟩
  exact ⟨d, dvd_trans hd (Pmon h), he⟩

theorem miss_not_dvd {r : ℕ} (h : missed r) (i : ℕ) : ¬r ∣ P i := by
  intro hp
  obtain ⟨k, _, hk⟩ := occurs_of_dvd h.1 i hp
  exact h.2 k hk

theorem miss_coprime {r : ℕ} (h : missed r) (i : ℕ) : (q i).Coprime r := by
  apply Nat.Coprime.symm
  apply h.1.coprime_iff_not_dvd.mpr
  cases i with
  | zero => exact h.1.not_dvd_one
  | succ i =>
    intro hi
    exact miss_not_dvd h (i + 1) (dvd_trans hi (qmem (lt_add_one i)))

def U {r : ℕ} (h : missed r) (i : ℕ) : (ZMod r)ˣ :=
  ZMod.unitOfCoprime (q i) (miss_coprime h i)

theorem Umul {r : ℕ} (h : missed r) (k : ℕ) (u : (ZMod r)ˣ) (hu : u ∈ D r k) :
    U h (k+1) * u ∈ D r (k+1) := by
  obtain ⟨d, hd, he⟩ := hu
  refine ⟨q (k+1) * d, ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.mul_dvd_mul hd (dvd_refl _)
  · rw [Nat.cast_mul, Units.val_mul, he]
    rfl

variable {r : ℕ} [Fact r.Prime]

theorem full_impl_square {k : ℕ} (hrk : ¬r ∣ P k) (hD : D r k = Set.univ)
    (h : IsSquare ((-(P k : ℤ) : ℤ) : ZMod r)) : q (k+1) ≤ r := by
  have hp := Fact.out (p := r.Prime)
  rw [Int.cast_neg, Int.cast_natCast] at h
  obtain ⟨v, hv⟩ := h
  have hv0 : v ≠ 0 := by
    intro hv'
    rw [hv', zero_mul, neg_eq_zero] at hv
    exact hrk ((ZMod.natCast_eq_zero_iff _ _).mp hv)
  have hm : Units.mk0 v hv0 ∈ D r k := by rw [hD]; exact Set.mem_univ _
  obtain ⟨d, hd, he⟩ := hm
  change (d : ZMod r) = v at he
  apply chosen_bound hp hrk
  refine ⟨d, hd, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, pow_two, he,
    ← hv, neg_add_cancel]

theorem rejected {k : ℕ} (hrk : ¬r ∣ P k) (hD : D r k = Set.univ)
    (hq : r < q (k+1)) : legendreSym r (-(P k : ℤ)) = -1 := by
  apply (legendreSym.eq_neg_one_iff r).mpr
  exact fun h => (not_le_of_gt hq) (full_impl_square hrk hD h)

theorem pair_rejected {k m d : ℕ} (hprod : P m = P k * d)
    (hk : legendreSym r (-(P k : ℤ)) = -1)
    (hm : legendreSym r (-(P m : ℤ)) = -1) :
    legendreSym r (d : ℤ) = 1 := by
  rw [hprod, Nat.cast_mul, ← neg_mul, legendreSym.mul, hk, neg_one_mul] at hm
  omega

theorem eventual_square (h : missed r) (i : ℕ) (hi : D r i = Set.univ) :
    ∃ k₀, ∀ k ≥ k₀, legendreSym r (q (k+1) : ℤ) = 1 := by
  obtain ⟨b,hb⟩ := eventually_above r
  have hu : ∀ k ≥ max i b, legendreSym r (-(P k : ℤ)) = -1 := by
    intro k hk
    have hd : D r k = Set.univ :=
      Set.eq_univ_of_forall (fun u => Dmono r (le_trans (le_max_left i b) hk)
        (show u ∈ D r i by rw [hi]; exact Set.mem_univ _))
    exact rejected (miss_not_dvd h k) hd (hb k (by omega))
  exact ⟨max i b, fun k hk => pair_rejected (d := q (k+1)) (m := k+1) rfl
    (hu k hk) (hu (k+1) (by omega))⟩

theorem first : q 1 = 2 := by
  change Nat.minFac (∏ d ∈ (1 : ℕ).divisors, (d + 1 / d)) = 2
  simp

omit [Fact r.Prime] in
theorem miss_odd (h : missed r) : r ≠ 2 :=
  fun hr => h.2 0 (first.trans hr.symm)

def Qsub (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ :=
  (quadraticChar (ZMod p)).toUnitHom.ker

theorem Qmem (u : (ZMod r)ˣ) :
    u ∈ Qsub r ↔ quadraticChar (ZMod r) (u : ZMod r) = 1 := by
  change (quadraticChar (ZMod r)).toUnitHom u = 1 ↔ _
  apply Iff.intro
  · intro e
    exact congrArg Units.val e
  · intro e
    exact Units.ext e

theorem Qproper (hr : r ≠ 2) : Qsub r ≠ ⊤ := by
  have hc : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' hc
  intro h
  have hu' := (Qmem u).mp (by rw [h]; exact Subgroup.mem_top _)
  omega

theorem Qtail (h : missed r) (i : ℕ) (hi : D r i = Set.univ) :
    ∃ k₀, ∀ k ≥ k₀, U h k ∈ Qsub r := by
  obtain ⟨b,hb⟩ := eventual_square h i hi
  refine ⟨b+1, ?_⟩
  rintro (_|k) hk
  · omega
  · rw [Qmem, U, ZMod.coe_unitOfCoprime]
    have he := hb k (by omega)
    rw [legendreSym, Int.cast_natCast] at he
    exact he


/-- The set of values taken on the interval of indices F k ≤ i < k. -/
def block (F : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Ico (F k) k).image (fun i => q (i+1))

def lacks (p : ℕ) (S : Finset ℕ) : Prop :=
  ∃ u : (ZMod p)ˣ, ∀ T ⊆ S, (u : ZMod p) ≠ ∏ n ∈ T, (n : ZMod p)

def suspect (Y F : ℕ → ℕ) (k p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ P k ∧ p ≤ Y k ∧ (D p k ≠ Set.univ ∨ lacks p (block F k))

open Filter

def sparse (Y F : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ k in atTop, ∀ B : Finset ℕ,
    (∀ p ∈ B, suspect Y F k p) → B.card ≤ C

theorem complete_of_no_miss (h : ∀ p : ℕ, ¬missed p) :
    ∀ p : ℕ, p.Prime → ∃ n ≥ 1, q n = p := by
  intro p hp
  by_contra h'
  exact h p ⟨hp, fun k he => h' ⟨k+1, by omega, he⟩⟩

theorem frozen_of_no_miss (h : ∀ p : ℕ, ¬missed p) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  exact complete_of_no_miss h

end ChuaCore



namespace ChuaCore
open Filter

theorem tail_group {p : ℕ} (h : missed p) :
    ∃ H : Subgroup (ZMod p)ˣ, H ≠ ⊤ ∧ ∃ b, ∀ j ≥ b, U h j ∈ H := by
  have : Fact p.Prime := ⟨h.1⟩
  rcases ChuaDynamics.stable_image (D p) (U h)
    (fun k => ⟨1, Done p k⟩) (fun k => Dmono p (Nat.le_succ k))
    (Umul h) with ⟨i,hi⟩ | h'
  · exact ⟨Qsub p, Qproper (miss_odd h), Qtail h i hi⟩
  · exact h'

theorem missed_infinite {p : ℕ} (h : missed p) :
    Set.Infinite {n : ℕ | missed n} := by
  have : Fact p.Prime := ⟨h.1⟩
  obtain ⟨H,hH,b,hb⟩ := tail_group h
  apply (ChuaDynamics.infinite_omissions q H hH
    ⟨b, fun j hj => ⟨U h j, rfl, hb j hj⟩⟩).mono
  exact fun n hn => ⟨hn.1, fun k => hn.2 (k+1) (by omega)⟩

theorem group_lacks {p k : ℕ} {F : ℕ → ℕ} (h : missed p)
    (H : Subgroup (ZMod p)ˣ) (hH : H ≠ ⊤)
    (ht : ∀ j ≥ F k, U h j ∈ H) :
    lacks p (block F k) := by
  classical
  obtain ⟨u,hu⟩ : ∃ u, u ∉ H := by
    by_contra! hm
    exact hH (top_unique fun u _ => hm u)
  refine ⟨u, ?_⟩
  intro T hT he
  have hx : ∀ n ∈ T, ∃ a : (ZMod p)ˣ, a ∈ H ∧ (a : ZMod p) = n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hT hn)
    exact ⟨U h (i+1), ht _ (le_trans (mem_Ico.mp hi).1 (Nat.le_succ i)), rfl⟩
  have hp : ∃ a : (ZMod p)ˣ, a ∈ H ∧ (a : ZMod p) = ∏ n ∈ T, (n : ZMod p) := by
    clear hT he
    induction T using Finset.induction_on with
    | empty => exact ⟨1,H.one_mem,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨v,hv,hv'⟩ := hx a (mem_insert_self _ _)
      obtain ⟨w,hw,hw'⟩ := ih (fun n hn => hx n (mem_insert_of_mem hn))
      exact ⟨v*w,H.mul_mem hv hw, by rw [Units.val_mul, hv', hw', prod_insert ha]⟩
  obtain ⟨v,hv,hv'⟩ := hp
  exact hu ((Units.ext (he.trans hv'.symm) : u = v).symm ▸ hv)

theorem eventually_suspect {Y F : ℕ → ℕ}
    (hy : Tendsto Y atTop atTop) (hf : Tendsto F atTop atTop)
    {p : ℕ} (hp : missed p) : ∀ᶠ k in atTop, suspect Y F k p := by
  obtain ⟨H,hH,b,hb⟩ := tail_group hp
  exact ((hy.eventually (eventually_ge_atTop p)).and
    (hf.eventually (eventually_ge_atTop b))).mono fun k hk =>
      ⟨hp.1, miss_not_dvd hp k, hk.1,
        Or.inr (group_lacks hp H hH fun j hj => hb j (le_trans hk.2 hj))⟩

theorem finite_misses {Y F : ℕ → ℕ} (hy : Tendsto Y atTop atTop)
    (hf : Tendsto F atTop atTop) (hs : sparse Y F) :
    {p : ℕ | missed p}.Finite := by
  obtain ⟨C,hC⟩ := hs
  by_contra h
  obtain ⟨B,hB,hcard⟩ := Set.Infinite.exists_subset_card_eq h (C+1)
  have hall : ∀ᶠ k in atTop, ∀ p ∈ (B : Set ℕ), suspect Y F k p :=
    B.finite_toSet.eventually_all.mpr fun p hp => eventually_suspect hy hf (hB hp)
  obtain ⟨k,hk,hk'⟩ := (hall.and hC).exists
  have := hk' B hk
  omega

theorem no_miss_of_sparse {Y F : ℕ → ℕ}
    (hy : Tendsto Y atTop atTop) (hf : Tendsto F atTop atTop)
    (hs : sparse Y F) : ∀ p : ℕ, ¬ missed p :=
  fun _ h => missed_infinite h (finite_misses hy hf hs)

theorem frozen_of_sparse {Y F : ℕ → ℕ}
    (hy : Tendsto Y atTop atTop) (hf : Tendsto F atTop atTop) (hs : sparse Y F) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  exact complete_of_no_miss (no_miss_of_sparse hy hf hs)

end ChuaCore


/- Private interface module. Model GPT-6 (OpenAI Codex), model user
  seafire (@Ununi1). Append after ChuaCore and ChuaDynamics. -/
namespace ChuaBridge

open ChuaCore ChuaDynamics Finset Filter

def FewSuspects (K : ℕ) (X Y F : ℕ → ℕ) : Prop :=
  ∀ k, K ≤ k → Growth q X Y k →
    ∀ B : Finset ℕ, (∀ p ∈ B, suspect Y F k p) → B.card ≤ 500

/-- Small positive character witness off a prescribed set of primes.
The character is attached to the negative of n. -/
def PositiveWitness (K : ℕ) (_X Y : ℕ → ℕ) : Prop :=
  ∀ k, K ≤ k → ∀ n : ℕ, Squarefree n → n ≤ (Y k)^k →
    ∀ E : Finset ℕ, E.card ≤ k+500 →
      (∀ p, p.Prime → p ∣ 2*n → p ∈ E) →
      ∃ r : ℕ, ∃ hp : Fact r.Prime, r ≤ Y k ∧ r ∉ E ∧
        @legendreSym r hp (-(n : ℤ)) = 1

/-- The opposite-sign witness for a product of one to nine new primes. -/
def NegativeWitness (K : ℕ) (X Y : ℕ → ℕ) : Prop :=
  ∀ k l, K ≤ k → k < l → l < k+10 →
    ∀ n : ℕ, Squarefree n → 1 < n → n ≤ (Y l)^(l-k) →
    ∀ E : Finset ℕ, E.card ≤ k+509 →
      (∀ p, p.Prime → p ∣ 2*n → p ∈ E) →
      ∃ r : ℕ, ∃ hp : Fact r.Prime, r ≤ X k ∧ r ∉ E ∧
        @legendreSym r hp (n : ℤ) = -1

theorem bounded_factor {k l A : ℕ} (hkl : k ≤ l)
    (ha : ∀ i, 1 ≤ i → i ≤ l → q i ≤ A) :
    ∃ n : ℕ, P l = P k * n ∧ n ≤ A^(l-k) ∧
      Squarefree n ∧ (k < l → 1 < n) := by
  induction l, hkl using Nat.le_induction with
  | base =>
    refine ⟨1, (mul_one _).symm, ?_, squarefree_one, fun h => (lt_irrefl k h).elim⟩
    rw [Nat.sub_self, pow_zero]
  | succ l hl ih =>
    obtain ⟨n, hn, hb, hs, _⟩ := ih (fun i h1 h2 => ha i h1 (by omega))
    have heq : P (l+1) = P k * (n * q (l+1)) := by
      change P l * q (l+1) = _
      rw [hn, mul_assoc]
    refine ⟨n*q (l+1), heq, ?_, ?_, ?_⟩
    · rw [show l+1-k = (l-k)+1 by omega, pow_succ]
      exact Nat.mul_le_mul hb (ha _ (by omega) (by omega))
    · exact (sf (l+1)).squarefree_of_dvd ⟨P k, heq.trans (mul_comm _ _)⟩
    · intro _
      have hq := (qprime l).one_lt
      have hn1 := hs.ne_zero
      have h := Nat.mul_le_mul_right (q (l+1)) (show 1 ≤ n by omega)
      rw [one_mul] at h
      omega

private def used (k : ℕ) : Finset ℕ := (range k).image fun i => q (i+1)

private theorem used_card (k : ℕ) : (used k).card ≤ k :=
  le_trans card_image_le (le_of_eq (card_range k))

private theorem used_of_dvd {p k : ℕ} (hp : p.Prime) (hd : p ∣ P k) :
    p ∈ used k := by
  obtain ⟨i,hi,h⟩ := occurs_of_dvd hp k hd
  exact mem_image.mpr ⟨i,mem_range.mpr hi,h⟩

private theorem used_of_twice {p k n : ℕ} (hk : 1 ≤ k) (hn : n ∣ P k)
    (hp : p.Prime) (hd : p ∣ 2*n) : p ∈ used k := by
  apply used_of_dvd hp
  rcases hp.dvd_mul.mp hd with h | h
  · rw [← ChuaCore.first] at h
    exact dvd_trans h (qmem (i := 0) hk)
  · exact dvd_trans h hn

private theorem exceptional_set {K k : ℕ} {X Y F : ℕ → ℕ}
    (hs : FewSuspects K X Y F) (hk : K ≤ k) (hg : Growth q X Y k) :
    ∃ B : Finset ℕ, B.card ≤ 500 ∧
      ∀ p, p.Prime → p ≤ Y k → ¬ p ∣ P k → p ∉ B → D p k = Set.univ := by
  classical
  let B := (range (Y k+1)).filter (suspect Y F k)
  refine ⟨B, hs k hk hg B (fun _ hp => (mem_filter.mp hp).2), ?_⟩
  intro p hp hpy hnp hbad
  by_contra hD
  exact hbad (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hnp, hpy, Or.inl hD⟩)


theorem growth {K : ℕ} {X Y F : ℕ → ℕ} (hK : 10 ≤ K)
    (hX : Monotone X) (hY : Monotone Y) (hXY : ∀ k, K ≤ k → X k ≤ Y k)
    (hbase : ∀ i, 1 ≤ i → i ≤ K → q i ≤ X K)
    (hs : FewSuspects K X Y F) (hp : PositiveWitness K X Y)
    (hm : NegativeWitness K X Y)
    (n : ℕ) (hn : K ≤ n) : Growth q X Y n := by
  refine growth_of_gaps hK hX hY (hXY K le_rfl) hbase ?_ ?_ n hn
  · intro k hk hg
    obtain ⟨B,hB,hgood⟩ := exceptional_set hs hk hg
    obtain ⟨m,heq,hb,_,_⟩ := bounded_factor (k := 0) (Nat.zero_le k) hg.1
    rw [P, one_mul] at heq
    let E := used k ∪ B
    have hc : E.card ≤ k+500 := le_trans (card_union_le _ _) (Nat.add_le_add (used_card k) hB)
    have hbound : P k ≤ (Y k)^k := by rw [heq]; simpa only [Nat.sub_zero] using hb
    obtain ⟨r,hr,hrY,hrE,hpos⟩ := hp k hk (P k) (sf k) hbound E hc
      (fun _ hp' hd => mem_union.mpr (Or.inl (used_of_twice (by omega) (dvd_refl _) hp' hd)))
    let _ : Fact r.Prime := hr
    have hnP : ¬r ∣ P k := fun h => hrE (mem_union.mpr (Or.inl (used_of_dvd hr.out h)))
    have hD := hgood r hr.out hrY hnP (fun h => hrE (mem_union.mpr (Or.inr h)))
    by_contra hgt
    have hneg := rejected hnP hD (lt_of_le_of_lt hrY (lt_of_not_ge hgt))
    omega
  · intro k l hk hkl hl hG hfirst hsecond
    have hg := hG k le_rfl hkl.le
    obtain ⟨B,hB,hgood⟩ := exceptional_set hs hk hg
    obtain ⟨m,heq,hb,hsf,hm1⟩ := bounded_factor hkl.le (hG l hkl.le le_rfl).1
    let E := used l ∪ B
    have hc : E.card ≤ k+509 := by
      have h := le_trans (card_union_le _ _) (Nat.add_le_add (used_card l) hB)
      exact le_trans h (by omega)
    have hdvd : m ∣ P l := ⟨P k, heq.trans (mul_comm _ _)⟩
    obtain ⟨r,hr,hrX,hrE,hneg⟩ := hm k l hk hkl hl m hsf (hm1 hkl) hb E hc
      (fun _ hp' hd => mem_union.mpr (Or.inl (used_of_twice (by omega) hdvd hp' hd)))
    let _ : Fact r.Prime := hr
    have hnPl : ¬r ∣ P l := fun h => hrE (mem_union.mpr (Or.inl (used_of_dvd hr.out h)))
    have hnPk : ¬r ∣ P k := fun h => hnPl (dvd_trans h (Pmon hkl.le))
    have hD := hgood r hr.out (le_trans hrX (hXY k hk)) hnPk
      (fun h => hrE (mem_union.mpr (Or.inr h)))
    have hDl : D r l = Set.univ :=
      Set.eq_univ_of_forall fun u => Dmono r hkl.le (show u ∈ D r k by rw [hD]; exact Set.mem_univ _)
    have hpos := pair_rejected (r := r) heq
      (rejected hnPk hD (lt_of_le_of_lt hrX hfirst))
      (rejected hnPl hDl (lt_of_le_of_lt (le_trans hrX (hX hkl.le)) hsecond))
    omega

theorem sparse_of_estimates {K : ℕ} {X Y F : ℕ → ℕ} (hK : 10 ≤ K)
    (hX : Monotone X) (hY : Monotone Y) (hXY : ∀ k, K ≤ k → X k ≤ Y k)
    (hbase : ∀ i, 1 ≤ i → i ≤ K → q i ≤ X K)
    (hs : FewSuspects K X Y F) (hp : PositiveWitness K X Y)
    (hm : NegativeWitness K X Y) : ChuaCore.sparse Y F := by
  refine ⟨500, (eventually_ge_atTop K).mono ?_⟩
  intro k hk
  exact hs k hk (growth hK hX hY hXY hbase hs hp hm k hk)

end ChuaBridge


open Finset
open scoped ComplexConjugate

/-!
Local verification for the finite character argument in the private candidate.
Model GPT-6 (OpenAI Codex), user seafire (@Ununi1).

The analytic estimates are explicit hypotheses. No zero estimate, asymptotic
prime number theorem, or computation of the initial sequence is imported here.
-/
namespace ChuaCharacter

/-- Exact identity behind the weighted large-sieve argument. -/
theorem energy_expand {ι : Type*} (B : Finset ι) (u : ι → ℂ) :
    ∑ i ∈ B, ∑ j ∈ B, (u i * conj (u j)).re =
       Complex.normSq (∑ i ∈ B, u i) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    sum_add_distrib, ← mul_sum, ← sum_mul, Complex.normSq_apply, Complex.re_sum,
    Complex.im_sum]

/-- The total energy is large if each column is close to 1 on the selected rows. -/
theorem energy_lower {ι : Type*} (B : Finset ι) (A S : Finset ℕ)
    (w : ℕ → ℝ) (u : ι → ℕ → ℂ) (t : ℝ)
    (hs : S ⊆ A) (hw : ∀ n ∈ A, 0 ≤ w n)
    (hmass : (67 / 250 : ℝ) * t ≤ ∑ n ∈ S, w n)
    (hnear : ∀ i ∈ B, ∑ n ∈ S, w n * (1 - (u i n).re) ≤ t / 250) :
    (13 / 50 : ℝ) * B.card ^ 2 * t ≤
      ∑ n ∈ A, w n * Complex.normSq (∑ i ∈ B, u i n) := by
  let b : ℝ := B.card
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have haux : ∑ n ∈ S, w n * (b - (∑ i ∈ B, u i n).re) ≤ b * (t / 250) := by
    calc
      _ = ∑ n ∈ S, ∑ i ∈ B, w n * (1 - (u i n).re) := by
        apply sum_congr rfl
        intro n _
        rw [← mul_sum, sum_sub_distrib, Complex.re_sum]
        simp [b]
      _ = ∑ i ∈ B, ∑ n ∈ S, w n * (1 - (u i n).re) := sum_comm
      _ ≤ ∑ _i ∈ B, t / 250 := sum_le_sum hnear
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ b^2 * (∑ n ∈ S, w n) -
        2*b * ∑ n ∈ S, w n * (b - (∑ i ∈ B, u i n).re) := by
      change (13 / 50 : ℝ) * b ^ 2 * t ≤ _
      linarith only [mul_le_mul_of_nonneg_left hmass (sq_nonneg b),
        mul_le_mul_of_nonneg_left haux hb]
    _ ≤ ∑ n ∈ S, w n * Complex.normSq (∑ i ∈ B, u i n) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_le_sum
      intro n hn
      let z := ∑ i ∈ B, u i n
      have hq : 0 ≤ w n * ((b - z.re)^2 + z.im^2) :=
        mul_nonneg (hw n (hs hn)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      change b^2 * w n - 2 * b * (w n * (b - z.re)) ≤ w n * Complex.normSq z
      rw [Complex.normSq_apply]
      linarith only [hq]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs
      (fun n hn _ => mul_nonneg (hw n hn) (Complex.normSq_nonneg _))

/-- A bound on the number of exceptional moduli from diagonal and pairwise estimates. -/
theorem exceptional_card {ι : Type*} (B : Finset ι) (A S : Finset ℕ)
    (w : ℕ → ℝ) (u : ι → ℕ → ℂ) (t : ℝ)
    (ht : 0 < t) (hs : S ⊆ A) (hw : ∀ n ∈ A, 0 ≤ w n)
    (hmass : (67 / 250 : ℝ) * t ≤ ∑ n ∈ S, w n)
    (hnear : ∀ i ∈ B, ∑ n ∈ S, w n * (1 - (u i n).re) ≤ t / 250)
    (hdiag : ∀ i ∈ B,
      ∑ n ∈ A, w n * (u i n * conj (u i n)).re ≤ (36 / 5 : ℝ) * t)
    (hoff : ∀ i ∈ B, ∀ j ∈ B, j ≠ i →
      ∑ n ∈ A, w n * (u i n * conj (u j n)).re ≤ (6 / 25 : ℝ) * t) :
    B.card ≤ 360 := by
  classical
  let b : ℝ := B.card
  have h : (13 / 50 : ℝ) * b^2 * t ≤ b * (36 / 5 * t + b * (6 / 25 * t)) := by
    calc
      _ ≤ ∑ n ∈ A, w n * Complex.normSq (∑ i ∈ B, u i n) :=
        energy_lower B A S w u t hs hw hmass hnear
      _ = ∑ n ∈ A, ∑ i ∈ B, ∑ j ∈ B, w n * (u i n * conj (u j n)).re := by
        apply sum_congr rfl
        intro n _
        rw [← energy_expand B (fun i => u i n)]
        simp only [mul_sum]
      _ = ∑ i ∈ B, ∑ j ∈ B, ∑ n ∈ A, w n * (u i n * conj (u j n)).re := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ i ∈ B, ∑ j ∈ B,
          ((if j = i then 36 / 5 * t else 0) + 6 / 25 * t) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [ite_eq_left rfl]
          exact le_trans (hdiag i hi) (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hji, zero_add]
          exact hoff i hi j hj hji
      _ = _ := by
        calc
          _ = ∑ _i ∈ B, (36 / 5 * t + b * (6 / 25 * t)) := by
            apply sum_congr rfl
            intro i hi
            simp [sum_add_distrib, hi, b]
          _ = _ := by rw [sum_const, nsmul_eq_mul]
  by_contra hcard
  have hgt : 360 < b := by
    dsimp [b]
    exact_mod_cast lt_of_not_ge hcard
  have hb : 0 < b := by linarith
  have hp : 0 < (b - 360) * b * t := mul_pos (mul_pos (by linarith) hb) ht
  linarith only [hp, h]

local instance complex_roots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

/-- Damping at a single factor of a subset product. -/
theorem damping (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(1 + z) / 2‖ ≤ Real.exp (-(1 - z.re) / 4) := by
  have hz' : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [hz, norm_nonneg z]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_one, one_mul, Complex.conj_re, sq (Real.exp _), ← Real.exp_add]
  linarith only [hz', Real.add_one_le_exp (-(1 - z.re) / 4 + -(1 - z.re) / 4)]

noncomputable def detector {r : ℕ} (S : Finset ℕ) (a : ZMod r)
    (χ : DirichletCharacter ℂ r) : ℂ :=
  χ a⁻¹ * ∏ p ∈ S, (1 + χ (p : ZMod r)) / 2

theorem detector_bound {r : ℕ} (S : Finset ℕ) (a : ZMod r)
    (χ : DirichletCharacter ℂ r) :
    ‖detector S a χ‖ ≤ Real.exp (-(∑ p ∈ S, (1 - (χ (p : ZMod r)).re)) / 4) := by
  rw [detector, norm_mul, norm_prod]
  calc
    _ ≤ 1 * ∏ p ∈ S, Real.exp (-(1 - (χ (p : ZMod r)).re) / 4) := by
      refine mul_le_mul (χ.norm_le_one _) ?_ (prod_nonneg (fun _ _ => norm_nonneg _))
        zero_le_one
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun p _ => damping _ (χ.norm_le_one (p : ZMod r)))
    _ = _ := by simp only [one_mul, ← Real.exp_sum, div_eq_mul_inv, ← sum_mul, sum_neg_distrib]

/-- Orthogonality gives exact cancellation if a unit is missed. -/
theorem detector_vanish {r : ℕ} [NeZero r] (S : Finset ℕ) (a : ZMod r)
    (ha : IsUnit a)
    (hm : ∀ T ⊆ S, a ≠ ∏ p ∈ T, (p : ZMod r)) :
    ∑ χ : DirichletCharacter ℂ r, detector S a χ = 0 := by
  classical
  simp only [detector, prod_div_distrib, prod_const, prod_one_add,
    ← mul_div_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  suffices h : ∑ χ : DirichletCharacter ℂ r, χ a⁻¹ *
      (∑ T ∈ S.powerset, ∏ p ∈ T, χ (p : ZMod r)) = 0 by
    rw [h, zero_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro T hT
  simp only [← map_prod]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha, ite_eq_right (hm T (mem_powerset.mp hT))]

theorem detector_one {r : ℕ} (S : Finset ℕ) (a : ZMod r)
    (ha : IsUnit a) (hs : ∀ p ∈ S, IsUnit (p : ZMod r)) :
    detector S a 1 = 1 := by
  have hi : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha)
  rw [detector, MulChar.one_apply hi, one_mul]
  apply prod_eq_one
  intro p hp
  rw [MulChar.one_apply (hs p hp)]
  norm_num

/-- A missed unit produces a nonprincipal character nearly constant on S. -/
theorem missed_unit_character {r : ℕ} [NeZero r] (S : Finset ℕ) (a : ZMod r)
    (ha : IsUnit a) (hs : ∀ p ∈ S, IsUnit (p : ZMod r))
    (hm : ∀ T ⊆ S, a ≠ ∏ p ∈ T, (p : ZMod r)) :
    ∃ χ : DirichletCharacter ℂ r, χ ≠ 1 ∧
      ∑ p ∈ S, (1 - (χ (p : ZMod r)).re) ≤ 4 * Real.log r := by
  classical
  let C := (univ : Finset (DirichletCharacter ℂ r)).erase 1
  have hc : C.card < r := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
    rw [Nat.card_eq_fintype_card] at h
    have ht := Nat.totient_le r
    have hr := NeZero.pos r
    dsimp [C]
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    omega
  have hf : ∑ χ ∈ C, detector S a χ = -1 := by
    have hh := add_sum_erase univ (detector S a) (mem_univ 1)
    rw [detector_one S a ha hs, detector_vanish S a ha hm] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  by_contra h
  push Not at h
  have hD : ∀ χ ∈ C, ‖detector S a χ‖ ≤ (r : ℝ)⁻¹ := by
    intro χ hχ
    apply le_trans (detector_bound S a χ)
    conv_rhs => rw [← Real.exp_log hr, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith only [h χ (mem_erase.mp hχ).1]
  have hnorm : (1 : ℝ) ≤ C.card * (r : ℝ)⁻¹ := by
    have he := le_trans (norm_sum_le C (detector S a)) (sum_le_card_nsmul _ _ _ hD)
    rw [hf, norm_neg, norm_one, nsmul_eq_mul] at he
    exact he
  have hh : (C.card : ℝ) < r := by exact_mod_cast hc
  exact (not_lt_of_ge hnorm) (by rw [← div_eq_mul_inv]; exact (div_lt_one hr).mpr hh)

/-- One nonprincipal character per modulus, a correlation estimate for distinct
moduli, and two bounds on the total weight imply the explicit exception budget.
With the weights of the paper, L is log X and t is k log k. -/
theorem sparse_character_card (B A S : Finset ℕ) (w : ℕ → ℝ) (t L : ℝ)
    (ht : 0 < t) (hL : 0 ≤ L) (hsize : 6 * L^2 ≤ t / 250) (hs : S ⊆ A)
    (hw : ∀ n ∈ A, 0 ≤ w n)
    (hc : ∀ p ∈ S, w p ≤ 3/4 * L)
    (hmass : (67 / 250 : ℝ) * t ≤ ∑ p ∈ S, w p)
    (htotal : ∑ n ∈ A, w n ≤ (36 / 5 : ℝ) * t)
    (hwit : ∀ r ∈ B, ∃ χ : DirichletCharacter ℂ r, χ ≠ 1 ∧
      ∑ p ∈ S, (1 - (χ (p : ZMod r)).re) ≤ 8 * L)
    (hoff : ∀ r ∈ B, ∀ s ∈ B, s ≠ r →
      ∀ (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s), χ ≠ 1 → ψ ≠ 1 →
      ‖∑ n ∈ A, (w n : ℂ) * (χ (n : ZMod r) * conj (ψ (n : ZMod s)))‖ ≤
        (6 / 25 : ℝ) * t) :
    B.card ≤ 360 := by
  classical
  let χ (r : ℕ) : DirichletCharacter ℂ r :=
    if hr : r ∈ B then Classical.choose (hwit r hr) else 1
  have hu (r : ℕ) (hr : r ∈ B) :
      χ r ≠ 1 ∧ ∑ p ∈ S, (1 - (χ r (p : ZMod r)).re) ≤ 8 * L := by
    simpa only [χ, dite_eq_left hr] using Classical.choose_spec (hwit r hr)
  apply exceptional_card B A S w (fun r n => χ r (n : ZMod r)) t ht hs hw hmass
  · intro r hr
    calc
      _ ≤ ∑ p ∈ S, (3/4 * L) * (1 - (χ r (p : ZMod r)).re) := by
        apply sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_right (hc p hp)
          (sub_nonneg.mpr ((Complex.re_le_norm _).trans ((χ r).norm_le_one _)))
      _ = (3/4 * L) * ∑ p ∈ S, (1 - (χ r (p : ZMod r)).re) := (mul_sum ..).symm
      _ ≤ (3/4 * L) * (8 * L) :=
        mul_le_mul_of_nonneg_left (hu r hr).2 (by positivity)
      _ ≤ _ := by linarith only [hsize]
  · intro r _
    refine le_trans (sum_le_sum ?_) htotal
    intro n hn
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    apply mul_le_of_le_one_right (hw n hn)
    exact pow_le_one₀ (norm_nonneg _) ((χ r).norm_le_one _)
  · intro r hr s hs' hne
    have he := (Complex.re_le_norm _).trans
      (hoff r hr s hs' hne (χ r) (χ s) (hu r hr).1 (hu s hs').1)
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using he

/-- The finite coverage conclusion for a family of missing moduli. -/
theorem missed_card (B A S : Finset ℕ) (w : ℕ → ℝ) (t L : ℝ)
    (ht : 0 < t) (hL : 0 ≤ L) (hsize : 6 * L^2 ≤ t / 250) (hs : S ⊆ A)
    (hw : ∀ n ∈ A, 0 ≤ w n)
    (hc : ∀ p ∈ S, w p ≤ 3/4 * L)
    (hmass : (67 / 250 : ℝ) * t ≤ ∑ p ∈ S, w p)
    (htotal : ∑ n ∈ A, w n ≤ (36 / 5 : ℝ) * t)
    (hr : ∀ r ∈ B, 0 < r)
    (hrlog : ∀ r ∈ B, 4 * Real.log r ≤ 8 * L)
    (ha : ∀ r ∈ B, ∀ p ∈ S, IsUnit (p : ZMod r))
    (hm : ∀ r ∈ B, ∃ a : (ZMod r)ˣ, ∀ T ⊆ S, (a : ZMod r) ≠ ∏ p ∈ T, (p : ZMod r))
    (hoff : ∀ r ∈ B, ∀ s ∈ B, s ≠ r →
      ∀ (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s), χ ≠ 1 → ψ ≠ 1 →
      ‖∑ n ∈ A, (w n : ℂ) * (χ (n : ZMod r) * conj (ψ (n : ZMod s)))‖ ≤
        (6 / 25 : ℝ) * t) :
    B.card ≤ 360 := by
  refine sparse_character_card B A S w t L ht hL hsize hs hw hc hmass htotal ?_ hoff
  intro r hr'
  let _ : NeZero r := ⟨(hr r hr').ne'⟩
  obtain ⟨a, ham⟩ := hm r hr'
  obtain ⟨χ, hχ, hbound⟩ := missed_unit_character S a a.isUnit (ha r hr') ham
  exact ⟨χ, hχ, hbound.trans (hrlog r hr')⟩

end ChuaCharacter



namespace ChuaCore
open Filter
open scoped ComplexConjugate

theorem block_mem {F : ℕ → ℕ} {n k : ℕ} (hn : n ∈ block F k) :
    n.Prime ∧ n ∣ P k := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  exact ⟨qprime i, qmem (mem_Ico.mp hi).2⟩

theorem prod_block_dvd {F : ℕ → ℕ} {k : ℕ} {T : Finset ℕ}
    (hT : T ⊆ block F k) : (∏ n ∈ T, n) ∣ P k := by
  have ht : T ⊆ (P k).primeFactors := by
    intro n hn
    exact Nat.mem_primeFactors.mpr ⟨(block_mem (hT hn)).1,
      (block_mem (hT hn)).2, (sf k).ne_zero⟩
  exact dvd_trans (Finset.prod_dvd_prod_of_subset T _ (fun n => n) ht)
    (Nat.prod_primeFactors_dvd _)

theorem not_full_lacks {p k : ℕ} {F : ℕ → ℕ} (h : D p k ≠ Set.univ) :
    lacks p (block F k) := by
  obtain ⟨u,hu⟩ : ∃ u, u ∉ D p k := by
    by_contra! hm
    exact h (Set.eq_univ_of_forall hm)
  refine ⟨u, ?_⟩
  intro T hT he
  exact hu ⟨∏ n ∈ T, n, prod_block_dvd hT, by rw [Nat.cast_prod, he]⟩

theorem suspect_units {p k : ℕ} {Y F : ℕ → ℕ} (h : suspect Y F k p) :
    ∀ n ∈ block F k, IsUnit (n : ZMod p) := by
  intro n hn
  have : Nat.Coprime n p :=
    (h.1.coprime_iff_not_dvd.mpr
      (fun he => h.2.1 (dvd_trans he (block_mem hn).2))).symm
  exact ⟨ZMod.unitOfCoprime n this, rfl⟩

theorem suspect_lacks {p k : ℕ} {Y F : ℕ → ℕ} (h : suspect Y F k p)
    {S : Finset ℕ} (hs : S ⊆ block F k) : lacks p S := by
  have hfull : lacks p (block F k) := h.2.2.2.elim not_full_lacks id
  obtain ⟨u, hu⟩ := hfull
  exact ⟨u, fun T hT => hu T (hT.trans hs)⟩

/-- All information about the integer interval and its weights.  The last
    inequality is uniform in two distinct prime moduli and characters. -/
def Packing (K : ℕ) (X Y F : ℕ → ℕ) : Prop :=
  ∀ k, K ≤ k → ChuaDynamics.Growth q X Y k →
  ∃ (A S : Finset ℕ) (w : ℕ → ℝ) (t L : ℝ),
    S ⊆ block F k ∧ 0 < t ∧ 0 ≤ L ∧ 6 * L^2 ≤ t / 250 ∧ S ⊆ A ∧
    (∀ n ∈ A, 0 ≤ w n) ∧ (∀ p ∈ S, w p ≤ 3/4 * L) ∧
    (67 / 250 : ℝ) * t ≤ ∑ p ∈ S, w p ∧
    (∑ n ∈ A, w n) ≤ (36 / 5 : ℝ) * t ∧
    (∀ r : ℕ, r.Prime → r ≤ Y k → 4 * Real.log r ≤ 8 * L) ∧
    (∀ r : ℕ, r.Prime → r ≤ Y k → ∀ s : ℕ, s.Prime → s ≤ Y k → s ≠ r →
      ∀ (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s), χ ≠ 1 → ψ ≠ 1 →
        ‖∑ n ∈ A, (w n : ℂ) * (χ (n : ZMod r) * conj (ψ (n : ZMod s)))‖ ≤
          (6 / 25 : ℝ) * t)

theorem few_of_packing {K : ℕ} {X Y F : ℕ → ℕ} (hpack : Packing K X Y F) :
    ChuaBridge.FewSuspects K X Y F := by
  intro k hk hg B hB
  obtain ⟨A,S,w,t,L,hS,ht,hL,hsize,hs,hw,hc,hmass,htot,hrlog,hoff⟩ := hpack k hk hg
  have h := ChuaCharacter.missed_card B A S w t L ht hL hsize hs hw hc hmass htot
    (fun p hp => (hB p hp).1.pos)
    (fun p hp => hrlog p (hB p hp).1 (hB p hp).2.2.1)
    (fun p hp n hn => suspect_units (hB p hp) n (hS hn))
    (fun p hp => suspect_lacks (hB p hp) hS)
    (fun p hp s hs' => hoff p (hB p hp).1 (hB p hp).2.2.1 s (hB s hs').1 (hB s hs').2.2.1)
  omega

theorem frozen_of_estimates {K : ℕ} {X Y F : ℕ → ℕ} (hK : 10 ≤ K)
    (hX : Monotone X) (hY : Monotone Y) (hXY : ∀ k, K ≤ k → X k ≤ Y k)
    (hy : Tendsto Y atTop atTop) (hf : Tendsto F atTop atTop)
    (hbase : ∀ i, 1 ≤ i → i ≤ K → q i ≤ X K)
    (hpack : Packing K X Y F) (hp : ChuaBridge.PositiveWitness K X Y)
    (hm : ChuaBridge.NegativeWitness K X Y) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  have hs := ChuaBridge.sparse_of_estimates hK hX hY hXY hbase (few_of_packing hpack) hp hm
  exact complete_of_no_miss (no_miss_of_sparse hy hf hs)

end ChuaCore



/- Private component, GPT-6 (OpenAI Codex), user seafire (@Ununi1).
   A Chebyshev estimate uniform in the selected prime set. -/
open Finset Real
namespace ChuaMass

noncomputable def scale (k : ℕ) : ℝ := k * log k

theorem log_lower {k : ℕ} (hk : 32768 ≤ k) : 15 * log 2 ≤ log k := by
  have h : (2 : ℝ)^15 ≤ (k : ℝ) := by
    exact_mod_cast (show 2 ^ 15 ≤ k by omega)
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at he
  simpa using he

theorem log_large {k : ℕ} (hk : 32768 ≤ k) : 10 ≤ log k := by
  linarith [log_lower hk, Real.log_two_gt_d9]

theorem size_tiny {k : ℕ} (S : Finset ℕ) (hp : ∀ n ∈ S, n.Prime)
    (hb : ∀ n ∈ S, 16 * n < k) : S.card ≤ k/32+1 := by
  let g (p : ℕ) := if p = 2 then 0 else p/2
  have hdecode : ∀ n ∈ S, n = if g n = 0 then 2 else (2 * g n + 1) := by
    intro n hn
    by_cases he : n = 2
    · simp [g,he]
    · obtain ⟨a,ha⟩ := (hp n hn).odd_of_ne_two he
      have hl := (hp n hn).two_le
      simp only [g, ite_eq_right he]
      split <;> omega
  have hi : Set.InjOn g (S : Set ℕ) := by
    intro n hn m hm he
    exact (hdecode n hn).trans (by rw [he]; exact (hdecode m hm).symm)
  have hsub : S.image g ⊆ range (k/32+1) := by
    intro p hp'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp'
    have := hb n hn
    rw [mem_range]
    unfold g
    split <;> omega
  simpa only [card_image_of_injOn hi,card_range] using card_le_card hsub

theorem mid_log {k n : ℕ} (hk : 32768 ≤ k) (hn : k ≤ 16*n) :
    11/15 * log k ≤ log n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hh : (k:ℝ) ≤ (2:ℝ)^4*n := by
    exact_mod_cast (show k ≤ 2^4*n by omega)
  have he := Real.log_le_log hk' hh
  rw [Real.log_mul (by positivity) hn'.ne', Real.log_pow] at he
  norm_num at he
  linarith [log_lower hk]

theorem size_middle {k : ℕ} (hk : 32768 ≤ k) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime) (hb : ∀ p ∈ T, k ≤ 16*p)
    (hu : ∀ p ∈ T, (p:ℝ) < scale k / 9) :
    1000*T.card ≤ 211*k := by
  have hl := log_large hk
  have hpos : 0 < log k := by linarith
  have hx : 0 ≤ scale k := by unfold scale; positivity
  have hsub : T ⊆ (Ioc 0 ⌊scale k / 9⌋₊).filter Nat.Prime := by
    intro p hp'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hp p hp').pos, Nat.le_floor (hu p hp').le⟩,hp p hp'⟩
  have hsum : (T.card:ℝ) * (11/15 * log k) ≤ Real.log 4 * (scale k / 9) := by
    calc
      _ = ∑ _p ∈ T, 11/15 * log k := by simp
      _ ≤ ∑ p ∈ T, log p := sum_le_sum (fun p hh => mid_log hk (hb p hh))
      _ ≤ Chebyshev.theta (scale k / 9) := by
        unfold Chebyshev.theta
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp' _
        exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp').2.one_le)
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hu' : log 4 ≤ 1387 / 1000 := by
    have ha := Real.log_pow (2:ℝ) 2
    norm_num at ha
    linarith [Real.log_two_lt_d9]
  have he : (1000:ℝ)*T.card ≤ 211*k := by
    apply le_of_mul_le_mul_right _ hpos
    have hv := mul_le_mul_of_nonneg_right hu' hx
    unfold scale at hsum hv hx
    linarith
  exact_mod_cast he

theorem large_primes {k : ℕ} (hk : 32768 ≤ k) (V : Finset ℕ)
    (hp : ∀ p ∈ V, p.Prime) (hv : 899*k ≤ 1000*V.card) :
    656 * k ≤ 1000 * (V.filter fun p : ℕ => scale k / 9 ≤ (p:ℝ)).card := by
  let S := V.filter fun p : ℕ => scale k / 9 ≤ (p:ℝ)
  let B := V \ S
  let E := B.filter fun p => 16*p < k
  let T := B \ E
  have hb : B ⊆ V := sdiff_subset
  have he : E ⊆ B := filter_subset _ _
  have ht : T ⊆ B := sdiff_subset
  have hE := size_tiny (k := k) E (fun p h => hp p (hb (he h)))
    (fun _ h => (mem_filter.mp h).2)
  have hT := size_middle hk T (fun p h => hp p (hb (ht h)))
    (fun p h => le_of_not_gt (fun hh => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ht h,hh⟩)))
    (fun p h => lt_of_not_ge (fun hh => (mem_sdiff.mp (ht h)).2
      (mem_filter.mpr ⟨hb (ht h),hh⟩)))
  have hB : B.card + S.card = V.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hTE : T.card + E.card = B.card := card_sdiff_add_card_eq_card he
  change 656*k ≤ 1000*S.card
  omega

end ChuaMass

namespace ChuaMass

noncomputable def Z (k : ℕ) : ℝ := 8 * scale k
noncomputable def X (k : ℕ) : ℕ := ⌊Z k⌋₊
noncomputable def Y (k : ℕ) : ℕ := ⌊(Z k)^2⌋₊
def F (k : ℕ) : ℕ := k / 1000

theorem log_ten {k : ℕ} (hk : 32768 ≤ k) : 1039 / 100 ≤ log k := by
  linarith [log_lower hk, log_two_gt_d9]

theorem scale_big {k : ℕ} (hk : 32768 ≤ k) : 327680 ≤ scale k := by
  have hm : (32768:ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  have he := mul_le_mul_of_nonneg_left (log_large hk) (Nat.cast_nonneg k)
  linarith

theorem log_small {k : ℕ} (hk : 32768 ≤ k) : log k ≤ 318/1000000 * (k:ℝ) := by
  have hm : (32768:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : 0 < (k:ℝ) := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ) / (2:ℝ)^15 by positivity)
  rw [Real.log_div hk'.ne' (by positivity), Real.log_pow] at ht
  norm_num at ht
  linarith [log_two_lt_d9]

theorem log_twelve : 248/100 ≤ log 12 ∧ log 12 ≤ 249/100 := by
  have he := Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ)^2 ≠ 0)
  rw [Real.log_pow] at he
  norm_num at he
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_three_gt_d9,Real.log_three_lt_d9]

theorem log_Z {k : ℕ} (hk : 32768 ≤ k) : log (Z k) ≤ 143/100 * log k := by
  have hl := log_ten hk
  have hpos : 0 < log k := by linarith
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht := Real.log_le_sub_one_of_pos (show 0 < log k / 12 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num)] at ht
  have h8 := Real.log_pow (2:ℝ) 3
  norm_num at h8
  unfold Z scale
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul hk'.ne' hpos.ne']
  linarith [Real.log_two_lt_d9, log_twelve.2]

theorem log_sq {k : ℕ} (hk : 32768 ≤ k) :
    (log k)^2 ≤ (318/1000000) * scale k := by
  unfold scale
  have hl : 0 ≤ log k := by linarith [log_large hk]
  nlinarith only [mul_le_mul_of_nonneg_right (log_small hk) hl]

theorem size_est {k : ℕ} (hk : 32768 ≤ k) : 6 * (log (Z k))^2 ≤ scale k / 250 := by
  have hh : 0 ≤ log (Z k) := Real.log_nonneg (by unfold Z; linarith [scale_big hk])
  have hu := pow_le_pow_left₀ hh (log_Z hk) 2
  linarith [log_sq hk,scale_big hk]

theorem diag_est {k : ℕ} (hk : 32768 ≤ k) :
    4 * (2*Z k) / 9 + 4 * √(2*Z k) ≤ 36/5 * scale k := by
  have ht := scale_big hk
  have h0 : 0 ≤ scale k := by linarith
  have hr := Real.sq_sqrt (show 0 ≤ 2*Z k by unfold Z; positivity)
  unfold Z at hr ⊢
  have hu : √(2*(8 * scale k)) ≤ scale k / 50 := by
    nlinarith only [ht, hr, mul_le_mul_of_nonneg_right ht h0]
  linarith

theorem off_est {k : ℕ} (hk : 32768 ≤ k) :
    (51/100 * (4 * log (Z k)) + 4) * √(2*Z k) ≤ 6/25 * scale k := by
  have ht := scale_big hk
  have h0 : 0 ≤ scale k := by linarith
  have hs := Real.sq_sqrt h0
  have hsl : log k ≤ 18/1000 * √(scale k) := by
    nlinarith [Real.sqrt_nonneg (scale k), log_sq hk]
  have hx : √(2*Z k) = 4 * √(scale k) := by
    have hr := Real.sq_sqrt (show 0 ≤ 2*Z k by unfold Z; positivity)
    unfold Z at hr ⊢
    nlinarith [Real.sqrt_nonneg (2*(8*scale k)),Real.sqrt_nonneg (scale k)]
  have ha : 51/100 * (4 * log (Z k)) + 4 ≤ 6/100 * √(scale k) := by
    linarith [log_Z hk,log_large hk]
  rw [hx]
  apply le_trans (mul_le_mul_of_nonneg_right ha (by positivity))
  linarith
end ChuaMass



open Finset
open scoped ArithmeticFunction

/-!
A finite reduction from the smoothed explicit formula to a prime of
a specified quadratic sign outside a prescribed exceptional set.
Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).

Raw x is an analytic hypothesis and is not asserted by this file.
-/
namespace ChuaPrime

noncomputable def terms (x : ℝ) := Icc 1 ⌊x⌋₊

noncomputable def smooth (x : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / x) * Real.log (x / n)

noncomputable def weight (x : ℝ) (n : ℕ) : ℝ :=
  Λ n * smooth x n

noncomputable def twist {f : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ f) : ℂ :=
  ∑ n ∈ terms x, (weight x n : ℂ) * χ (n : ZMod f)

/-- The two bounds of the explicit formula used below. -/
def Raw (x : ℝ) : Prop :=
  |(∑ n ∈ terms x, weight x n) - 4 * x / 9| ≤ 4 * Real.sqrt x ∧
  ∀ f : ℕ, 0 < f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 →
    ‖twist x χ‖ ≤ (51/100 * Real.log f + 4) * Real.sqrt x

/-- An explicit set of hypotheses for one discriminant and one set of excluded primes. -/
def Input (x L : ℝ) (d : ℤ) (E : Finset ℕ) : Prop :=
  4 * x / 9 - 4 * Real.sqrt x ≤ ∑ n ∈ terms x, weight x n ∧
  ∃ f : ℕ, ∃ χ : DirichletCharacter ℂ f,
    ‖twist x χ‖ ≤ (51/100 * L + 4) * Real.sqrt x ∧
    ∀ p : ℕ, ∀ hp : Fact p.Prime, p ∉ E →
      (χ (p : ZMod f)).re = (@legendreSym p hp d : ℝ) ∧
        (@legendreSym p hp d = 1 ∨ @legendreSym p hp d = -1)

theorem input_of_raw (x L : ℝ) (d : ℤ) (E : Finset ℕ)
    (hlog : Real.log (4 * (d.natAbs : ℝ)) ≤ L)
    (he : ∀ p : ℕ, p.Prime → p ∣ 2*d.natAbs → p ∈ E)
    (hprim : ∃ f : ℕ, 0 < f ∧ f ≤ 4*d.natAbs ∧ ∃ χ : DirichletCharacter ℂ f,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ ∀ p : ℕ, ∀ hp : Fact p.Prime, ¬p ∣ 2*d.natAbs →
      (χ (p : ZMod f)).re = (@legendreSym p hp d : ℝ) ∧
        (@legendreSym p hp d = 1 ∨ @legendreSym p hp d = -1))
    (hraw : Raw x) : Input x L d E := by
  obtain ⟨f, hf, hf', χ, hχ, hχ', hq⟩ := hprim
  refine ⟨?_, f, χ, ?_, fun p hp h => hq p hp (fun h' => h (he p hp.out h'))⟩
  · linarith only [(abs_le.mp hraw.1).1]
  · apply le_trans (hraw.2 f hf χ hχ hχ')
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h : Real.log f ≤ L :=
      le_trans (Real.log_le_log (Nat.cast_pos.mpr hf) (by exact_mod_cast hf')) hlog
    linarith

theorem pos_and_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ terms x) :
    0 < (n : ℝ) ∧ (n : ℝ) ≤ x := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact ⟨Nat.cast_pos.mpr h1, (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp h2⟩

theorem smooth_bounds {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ terms x) :
    0 ≤ smooth x n ∧ smooth x n ≤ 736/1000 := by
  obtain ⟨hn0, hn1⟩ := pos_and_le hx hn
  have hx0 : 0 < x := by linarith
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg ((one_le_div hn0).mpr hn1))
  · let u := Real.sqrt ((n : ℝ) / x)
    have hu : 0 < u := Real.sqrt_pos_of_pos (div_pos hn0 hx0)
    have hs : smooth x n = -2 * u * Real.log u := by
      unfold smooth
      dsimp [u]
      rw [Real.log_sqrt (div_pos hn0 hx0).le, Real.log_div hx0.ne' hn0.ne',
        Real.log_div hn0.ne' hx0.ne']
      ring
    have haux := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hu)
    rw [Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp] at haux
    have hm := mul_le_mul_of_nonneg_right haux hu.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hu.ne'] at hm
    have he : Real.exp (-1) ≤ 368/1000 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith only [Real.exp_one_gt_d9]
    rw [hs]
    linarith only [hm, he]

theorem weight_bounds {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ terms x) :
    0 ≤ weight x n ∧ weight x n ≤ Λ n ∧ weight x n ≤ 736/1000 * Real.log x := by
  obtain ⟨h0,h1⟩ := smooth_bounds hx hn
  obtain ⟨hn0, hn1⟩ := pos_and_le hx hn
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hc := mul_le_mul_of_nonneg_left h1 hΛ
  unfold weight
  refine ⟨mul_nonneg hΛ h0, by linarith only [hΛ,hc], ?_⟩
  have hm := ArithmeticFunction.vonMangoldt_le_log (n := n)
  linarith only [hc, hm, Real.log_le_log hn0 hn1]

/-- For each fixed base, all prime powers under consideration divide
the largest one. The sum over its divisors is exactly its logarithm. -/
theorem same_base_sum {x : ℝ} (hx : 1 ≤ x) (T : Finset ℕ)
    (ht : T ⊆ terms x) (hp : ∀ n ∈ T, IsPrimePow n)
    (hs : ∀ n ∈ T, ∀ m ∈ T, Nat.minFac n = Nat.minFac m) :
    ∑ n ∈ T, Λ n ≤ Real.log x := by
  classical
  by_cases h : T.Nonempty
  · let m := T.max' h
    have hm : m ∈ T := T.max'_mem h
    have hd : T ⊆ m.divisors := by
      intro n hn
      apply Nat.mem_divisors.mpr
      refine ⟨?_, (hp m hm).ne_zero⟩
      have hn' := (hp n hn).minFac_pow_factorization_eq
      rw [hs n hn m hm] at hn'
      have hm' := (hp m hm).minFac_pow_factorization_eq
      have hle : n.factorization m.minFac ≤ m.factorization m.minFac := by
        apply (Nat.pow_le_pow_iff_right (Nat.minFac_prime (hp m hm).ne_one).one_lt).mp
        rw [hn', hm']
        exact T.le_max' n hn
      have hdvd := pow_dvd_pow m.minFac hle
      rwa [hn', hm'] at hdvd
    calc
      _ ≤ ∑ n ∈ m.divisors, Λ n :=
        sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log m := ArithmeticFunction.vonMangoldt_sum
      _ ≤ _ := Real.log_le_log (pos_and_le hx (ht hm)).1 (pos_and_le hx (ht hm)).2
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact Real.log_nonneg hx

/-- Discarding all nonprimes costs at most sqrt(x) log x, including the
integer endpoints. -/
theorem powers_sum {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ (terms x).filter (fun n => ¬ n.Prime), Λ n ≤ Real.sqrt x * Real.log x := by
  classical
  let T := (terms x).filter (fun n => ¬ n.Prime)
  let U := T.filter IsPrimePow
  let P := Icc 1 ⌊Real.sqrt x⌋₊
  have hsub : U ⊆ T := filter_subset _ _
  have hterms : T ⊆ terms x := filter_subset _ _
  have hmap : ∀ n ∈ U, Nat.minFac n ∈ P := by
    intro n hn
    have htn := hsub hn
    have hnp := (mem_filter.mp htn).2
    have hm := (mem_Icc.mp (hterms htn)).1
    refine mem_Icc.mpr ⟨Nat.minFac_pos n, Nat.le_floor (Real.le_sqrt_of_sq_le ?_)⟩
    apply le_trans _ (pos_and_le hx (hterms htn)).2
    exact_mod_cast Nat.minFac_sq_le_self hm hnp
  calc
    _ = ∑ n ∈ U, Λ n := by
      symm
      apply sum_subset hsub
      intro n hn hnu
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        (fun hn' => hnu (mem_filter.mpr ⟨hn,hn'⟩))
    _ = ∑ p ∈ P, ∑ n ∈ U with n.minFac = p, Λ n :=
      (sum_fiberwise_of_maps_to hmap (fun n => Λ n)).symm
    _ ≤ ∑ _p ∈ P, Real.log x := by
      apply sum_le_sum
      intro p _
      apply same_base_sum hx
      · exact Subset.trans (filter_subset _ _) (Subset.trans hsub hterms)
      · intro n hn
        exact (mem_filter.mp (mem_filter.mp hn).1).2
      · intro n hn m hm
        exact (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
      dsimp [P]
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (Real.sqrt_nonneg _)

theorem signed_twist {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (z : ℂ) :
    -‖z‖ ≤ (σ : ℝ) * z.re ∧ (σ : ℝ) * z.re ≤ ‖z‖ := by
  have h := Complex.re_le_norm z
  have h' := Complex.re_le_norm (-z)
  rw [Complex.neg_re, norm_neg] at h'
  rcases hσ with rfl | rfl <;> norm_num <;> constructor <;> linarith

/-- The smoothed formula produces a prime of either prescribed sign off E. -/
theorem witness (x L : ℝ) (Y : ℕ) (d σ : ℤ) (E : Finset ℕ)
    (hx : 1 ≤ x) (hy : ⌊x⌋₊ ≤ Y) (hσ : σ = 1 ∨ σ = -1)
    (hm : (255/1000 * L + 4 + Real.log x) * Real.sqrt x +
      736/1000 * E.card * Real.log x < 2/9 * x)
    (hin : Input x L d E) :
    ∃ r : ℕ, ∃ hp : Fact r.Prime, r ≤ Y ∧ r ∉ E ∧ @legendreSym r hp d = σ := by
  classical
  obtain ⟨hmain, f, χ, hχ, hpr⟩ := hin
  let g (n : ℕ) : ℝ :=
    (weight x n + (σ : ℝ) * ((weight x n : ℂ) * χ (n : ZMod f)).re) * (1/2)
  have hmass : Real.sqrt x * Real.log x + 736/1000 * E.card * Real.log x <
      ∑ n ∈ terms x, g n := by
    have he : ∑ n ∈ terms x, g n =
        ((∑ n ∈ terms x, weight x n) + (σ : ℝ) * (twist x χ).re) * (1/2) := by
      simp only [g, twist, Complex.re_sum, ← mul_sum, ← sum_mul, sum_add_distrib]
    rw [he]
    linarith only [hmain, hχ, (signed_twist hσ (twist x χ)).1, hm]
  have hg (n : ℕ) (hn : n ∈ terms x) : g n ≤ weight x n := by
    have hu := (signed_twist hσ (χ (n : ZMod f))).2.trans (χ.norm_le_one _)
    have hw := (weight_bounds hx hn).1
    have ht := mul_le_mul_of_nonneg_left hu hw
    dsimp [g]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith only [ht]
  have hpow : ∑ n ∈ (terms x).filter (fun n => ¬ n.Prime), g n ≤
      Real.sqrt x * Real.log x := by
    refine le_trans (sum_le_sum ?_) (powers_sum hx)
    intro n hn
    have ht := (mem_filter.mp hn).1
    exact (hg n ht).trans (weight_bounds hx ht).2.1
  by_contra hwit
  let P := (terms x).filter Nat.Prime
  have hz (p : ℕ) (hp : p ∈ P) (he : p ∉ E) : g p = 0 := by
    let hfact : Fact p.Prime := ⟨(mem_filter.mp hp).2⟩
    have hne : @legendreSym p hfact d ≠ σ :=
      fun h => hwit ⟨p, hfact, ((mem_Icc.mp (mem_filter.mp hp).1).2.trans hy), he, h⟩
    obtain ⟨hval,hpm⟩ := hpr p hfact he
    dsimp [g]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hval]
    rcases hσ with rfl | rfl <;> rcases hpm with h | h
    · exact (hne h).elim
    · simp [h]
    · simp [h]
    · exact (hne h).elim
  have hp : ∑ p ∈ P, g p ≤ 736/1000 * E.card * Real.log x := by
    calc
      _ = ∑ p ∈ P ∩ E, g p := by
        symm
        apply sum_subset inter_subset_left
        intro p hp he
        exact hz p hp (fun h => he (mem_inter.mpr ⟨hp,h⟩))
      _ ≤ ∑ _p ∈ P ∩ E, 736/1000 * Real.log x := by
        apply sum_le_sum
        intro p hp
        have ht := (mem_filter.mp (mem_inter.mp hp).1).1
        exact (hg p ht).trans (weight_bounds hx ht).2.2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hc : ((P ∩ E).card : ℝ) ≤ E.card := by
          exact_mod_cast card_le_card (inter_subset_right (s₁ := P) (s₂ := E))
        have hlog := Real.log_nonneg hx
        linarith only [mul_le_mul_of_nonneg_right hc hlog]
  rw [← sum_filter_add_sum_filter_not (terms x) Nat.Prime g] at hmass
  exact (not_le_of_gt hmass) (by rw [add_comm]; exact add_le_add hpow hp)

end ChuaPrime


/-!
Off-diagonal application of the smoothed explicit formula.
Append after the ChuaPrime definitions in PrimeWitness.lean.
Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
-/
namespace ChuaPrime

open Finset DirichletCharacter
open scoped ComplexConjugate

theorem conductor_prime_level {r : ℕ} (hr : r.Prime)
    (χ : DirichletCharacter ℂ r) (hc : χ ≠ 1) : χ.conductor = r := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  exact ((Nat.dvd_prime hr).mp χ.conductor_dvd_level).resolve_left
    (fun hh => hc (eq_one_iff_conductor_eq_one.mpr hh))

theorem conductor_left_dvd {n : ℕ} (α β : DirichletCharacter ℂ n)
    (h : α.conductor.Coprime β.conductor) :
    α.conductor ∣ (α * β).conductor := by
  have hd := conductor_mul_dvd_lcm_conductor (α * β) β⁻¹
  rw [mul_inv_cancel_right, conductor_inv] at hd
  exact h.dvd_of_dvd_mul_right (dvd_trans hd (Nat.lcm_dvd_mul _ _))

theorem prime_product_primitive {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hne : s ≠ r) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (hc : χ ≠ 1) (hd : ψ ≠ 1) :
    let ξ := changeLevel (dvd_mul_right r s) χ *
      (changeLevel (dvd_mul_left s r) ψ)⁻¹
    ξ.IsPrimitive ∧ ξ ≠ 1 := by
  let _ : NeZero (r*s) := ⟨mul_ne_zero hr.ne_zero hs.ne_zero⟩
  let α := changeLevel (dvd_mul_right r s) χ
  let β := (changeLevel (dvd_mul_left s r) ψ)⁻¹
  have hα : α.conductor = r := by
    dsimp [α]
    rw [conductor_changeLevel, conductor_prime_level hr χ hc]
  have hβ : β.conductor = s := by
    dsimp [β]
    rw [conductor_inv, conductor_changeLevel, conductor_prime_level hs ψ hd]
  have hco : α.conductor.Coprime β.conductor := by
    rw [hα, hβ]
    exact (Nat.coprime_primes hr hs).mpr (Ne.symm hne)
  have hc₁ := conductor_left_dvd α β hco
  have hc₂ := conductor_left_dvd β α hco.symm
  rw [mul_comm β α] at hc₂
  have hc₃ := hco.mul_dvd_of_dvd_of_dvd hc₁ hc₂
  rw [hα, hβ] at hc₃
  change (α * β).IsPrimitive ∧ α * β ≠ 1
  refine ⟨Nat.dvd_antisymm (α * β).conductor_dvd_level hc₃, ?_⟩
  intro he
  rw [he, conductor_one, hα] at hc₁
  exact hr.not_dvd_one hc₁

theorem change_nat {r m : ℕ} (χ : DirichletCharacter ℂ r)
    (h : r ∣ m) (n : ℕ) (hn : n.Coprime m) :
    changeLevel h χ (n : ZMod m) = χ (n : ZMod r) := by
  have hu := (ZMod.isUnit_iff_coprime n m).mpr hn
  have he := changeLevel_eq_cast_of_dvd χ h hu.unit
  rwa [hu.unit_spec, ZMod.cast_natCast h] at he

theorem inverse_unit {m : ℕ} (ψ : DirichletCharacter ℂ m)
    (a : ZMod m) (ha : IsUnit a) : ψ⁻¹ a = conj (ψ a) := by
  have h : ψ a * ψ⁻¹ a = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
  have hn : ‖ψ a‖ = 1 := ψ.unit_norm_eq_one ha.unit
  rw [← Complex.inv_eq_conj hn]
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem product_apply {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (n : ℕ) :
    (changeLevel (dvd_mul_right r s) χ * (changeLevel (dvd_mul_left s r) ψ)⁻¹)
        (n : ZMod (r*s)) = χ (n : ZMod r) * conj (ψ (n : ZMod s)) := by
  by_cases h : n.Coprime (r*s)
  · rw [MulChar.mul_apply, inverse_unit _ _ ((ZMod.isUnit_iff_coprime _ _).mpr h),
      change_nat χ _ n h, change_nat ψ _ n h]
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n (r*s)).mp h)]
    rw [Nat.coprime_mul_iff_right] at h
    by_cases hr : n.Coprime r
    · have hs : ¬n.Coprime s := fun hs => h ⟨hr,hs⟩
      rw [ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n s).mp hs), map_zero, mul_zero]
    · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n r).mp hr), zero_mul]

theorem offdiag {x : ℝ} (hraw : Raw x) {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hne : s ≠ r) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (hc : χ ≠ 1) (hd : ψ ≠ 1) :
    ‖∑ n ∈ terms x, (weight x n : ℂ) * (χ (n : ZMod r) * conj (ψ (n : ZMod s)))‖ ≤
      (51/100 * Real.log ((r : ℝ)*s) + 4) * Real.sqrt x := by
  have hp := prime_product_primitive hr hs hne χ ψ hc hd
  have hm := hraw.2 (r*s) (Nat.mul_pos hr.pos hs.pos) _ hp.1 hp.2
  simpa only [twist, product_apply, Nat.cast_mul] using hm

end ChuaPrime



namespace ChuaMass
open ChuaPrime

theorem log_seg {v : ℝ} (ha : 4/3 ≤ v) (hb : v ≤ 12) :
    41/200 * v ≤ log v := by
  have h4 := Real.log_pow (2:ℝ) 2
  norm_num at h4
  have h1 : 41/200 * (4/3) ≤ log (4/3) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9,log_three_lt_d9]
  have h2 : 41/200 * 12 ≤ log 12 := by linarith [log_twelve.1]
  let a := 3 * (12-v) / 32
  let b := (3*v-4) / 32
  have ha' : 0 ≤ a := by unfold a; linarith
  have hb' : 0 ≤ b := by unfold b; linarith
  have hab : a+b = 1 := by unfold a b; ring
  have he : a*(4/3) + b*12 = v := by unfold a b; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (4/3:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (12:ℝ) ∈ Set.Ioi 0 by norm_num) ha' hb' hab
  simp only [smul_eq_mul,he] at h
  have hmul := congrArg (fun u : ℝ => 41/200 * u) he
  linarith only [hmul,h,mul_le_mul_of_nonneg_left h1 ha',mul_le_mul_of_nonneg_left h2 hb']

theorem lower_smooth {k p : ℕ} (hk : 32768 ≤ k)
    (hl : scale k / 9 ≤ (p:ℝ)) (hh : (p:ℝ) ≤ Z k) :
    41/100 ≤ smooth (2 * Z k) p := by
  have ht := scale_big hk
  have hp : 0 < (p:ℝ) := by linarith
  let u := 2*Z k/(p:ℝ)
  have hu : 2 ≤ u := by unfold u; rw [le_div_iff₀ hp]; linarith
  have hv : u ≤ 144 := by unfold u Z; rw [div_le_iff₀ hp]; linarith
  have hu0 : 0 < u := by linarith
  have hs := Real.sq_sqrt hu0.le
  have ha : 4/3 ≤ √u := by nlinarith [Real.sqrt_nonneg u]
  have hb : √u ≤ 12 := by nlinarith [Real.sqrt_nonneg u]
  have h0 := log_seg ha hb
  rw [Real.log_sqrt hu0.le] at h0
  have hi : (p:ℝ)/(2 * Z k) = u⁻¹ := by unfold u; rw [inv_div]
  unfold smooth
  rw [hi, Real.sqrt_inv,inv_mul_eq_div]
  change 41/100 ≤ log u / √u
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos hu0)]
  linarith

theorem weight_gate {k p : ℕ} (hk : 32768 ≤ k) (hp : p.Prime)
    (hl : scale k / 9 ≤ (p:ℝ)) (hh : (p:ℝ) ≤ Z k) :
    41/100 * log k ≤ weight (2*Z k) p ∧ weight (2*Z k) p ≤ 3/4 * log (Z k) := by
  have ht : 1 ≤ 2 * Z k := by unfold Z; linarith [scale_big hk]
  have hpm : p ∈ terms (2*Z k) :=
    mem_Icc.mpr ⟨hp.one_le,Nat.le_floor (by linarith)⟩
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he : (k:ℝ) ≤ p := by
    unfold scale at hl
    linarith [mul_le_mul_of_nonneg_left (log_large hk) hk'.le]
  have hlog : 0 ≤ log k := by linarith [log_large hk]
  have hlp := Real.log_le_log hk' he
  have hmk := (smooth_bounds ht hpm).2
  have hn := (smooth_bounds ht hpm).1
  have hn' : 0 ≤ log p := hlog.trans hlp
  unfold weight
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, mul_comm (log p) (smooth (2*Z k) p)]
  exact ⟨mul_le_mul (lower_smooth hk hl hh) hlp hlog hn,
    mul_le_mul (by linarith : smooth (2*Z k) p ≤ 3/4)
      (Real.log_le_log hp' hh) hn' (by norm_num)⟩
end ChuaMass



namespace ChuaMass
open ChuaCore ChuaDynamics ChuaPrime
open scoped ComplexConjugate

noncomputable def V (k : ℕ) : Finset ℕ := (block F k).filter (· ≤ X k)

theorem Vcard {k : ℕ} (hg : Growth q X Y k) :
    899*k ≤ 1000*(V k).card := by
  let A := (range k).filter fun j => q (j+1) ≤ X k
  let B := A \ range (F k)
  have hb : A ⊆ B ∪ range (F k) := by
    intro a ha
    by_cases h : a ∈ range (F k)
    · exact mem_union.mpr (Or.inr h)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,h⟩))
  have hs : B.image (fun i => q (i+1)) ⊆ V k := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hi1,hi2⟩ := mem_sdiff.mp hi
    obtain ⟨hi3,hi4⟩ := mem_filter.mp hi1
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,
      mem_Ico.mpr ⟨le_of_not_gt (mt mem_range.mpr hi2),mem_range.mp hi3⟩,rfl⟩,hi4⟩
  have hm := (card_le_card hb).trans (card_union_le _ _)
  rw [card_range, F] at hm
  have hi := card_le_card hs
  rw [card_image_of_injOn qinj.injOn] at hi
  have hj : 9*k ≤ 10*A.card := hg.2
  omega

noncomputable def S (k : ℕ) : Finset ℕ :=
  (V k).filter (fun p : ℕ => scale k / 9 ≤ (p:ℝ))

theorem Sinfo {k p : ℕ} (hk : 32768 ≤ k) (hp : p ∈ S k) :
    p ∈ terms (2*Z k) ∧ 41/100 * log k ≤ weight (2*Z k) p ∧
      weight (2*Z k) p ≤ 3/4 * log (Z k) := by
  obtain ⟨h1,hl⟩ := mem_filter.mp hp
  obtain ⟨h2,h3⟩ := mem_filter.mp h1
  have hbig : 0 ≤ Z k := by unfold Z; linarith [scale_big hk]
  have hu := (Nat.le_floor_iff hbig).mp h3
  have hp' := (block_mem h2).1
  exact ⟨mem_Icc.mpr ⟨hp'.one_le,Nat.le_floor (by linarith)⟩,weight_gate hk hp' hl hu⟩

theorem lower_mass {k : ℕ} (hk : 32768 ≤ k) (hg : Growth q X Y k) :
    (67/250)*scale k ≤ ∑ p ∈ S k, weight (2*Z k) p := by
  have hc : 656*k ≤ 1000*(S k).card :=
    large_primes hk (V k) (fun _ h => (block_mem (mem_filter.mp h).1).1) (Vcard hg)
  have hc' : (656:ℝ)*k ≤ 1000*(S k).card := by exact_mod_cast hc
  have hl : 0 ≤ log k := by linarith [log_large hk]
  calc
    _ ≤ (S k).card * (41/100 * log k) := by
      have hv := mul_le_mul_of_nonneg_right hc' hl
      unfold scale
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hl]
    _ = ∑ _p ∈ S k, 41/100 * log k := by simp
    _ ≤ _ := sum_le_sum fun _ hp => (Sinfo hk hp).2.1

theorem log_mod {k r : ℕ} (_hk : 32768 ≤ k) (hr : r.Prime) (hb : r ≤ Y k) :
    log r ≤ 2 * log (Z k) := by
  have hl := Real.log_le_log (Nat.cast_pos.mpr hr.pos)
    ((Nat.le_floor_iff (sq_nonneg (Z k))).mp hb)
  rw [Real.log_pow] at hl
  simpa using hl

theorem packing
    (hraw : ∀ x : ℝ, 1000000 ≤ x → Raw x) : Packing 32768 X Y F := by
  intro k hk hg
  have ht := scale_big hk
  have hz : 1000000 ≤ Z k := by unfold Z; linarith
  have h1 : 1 ≤ 2 * Z k := by linarith
  have hr := hraw (2*Z k) (by linarith)
  refine ⟨terms (2*Z k),S k,weight (2*Z k),scale k,log (Z k),
    (filter_subset _ _).trans (filter_subset _ _),by linarith,
    Real.log_nonneg (by linarith),size_est hk,
    fun _ h => (Sinfo hk h).1,fun _ h => (weight_bounds h1 h).1,
    fun _ h => (Sinfo hk h).2.2,lower_mass hk hg,?_,?_,?_⟩
  · linarith only [(abs_le.mp hr.1).2,diag_est hk]
  · intro r hp hb
    linarith only [log_mod hk hp hb]
  · intro r hp hb s hq hd hne χ ψ hc he
    refine (offdiag hr hp hq hne χ ψ hc he).trans (le_trans ?_ (off_est hk))
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.log_mul (Nat.cast_pos.mpr hp.pos).ne' (Nat.cast_pos.mpr hq.pos).ne']
    linarith only [log_mod hk hp hb,log_mod hk hq hd]

end ChuaMass



/- Private A167604 proof component. GPT-6 (OpenAI Codex),
  model user seafire (@Ununi1). -/
namespace ChuaQuadratic
open scoped Classical

def level (d : ℤ) := 4 * d.natAbs

private theorem twice_four (d : ℤ) : 2 ∣ level d := by
  unfold level
  omega

private theorem odd_of_unit {d : ℤ} {b : ℕ}
    (h : IsUnit (b : ZMod (level d))) : Odd b := by
  have h1 := (ZMod.isUnit_iff_coprime _ _).mp h
  exact Nat.coprime_two_right.mp (h1.of_dvd_right (twice_four d))

noncomputable def value (d : ℤ) (x : ZMod (level d)) : ℂ :=
  if IsUnit x then (jacobiSym d x.val : ℂ) else 0

theorem value_nat {d : ℤ} (b : ℕ) (h : IsUnit (b : ZMod (level d))) :
    value d b = (jacobiSym d b : ℂ) := by
  rw [value, ite_eq_left h, ZMod.val_natCast, jacobiSym.mod_right d (odd_of_unit h)]
  rfl

noncomputable def quadratic (d : ℤ) (hd : d ≠ 0) :
    DirichletCharacter ℂ (level d) where
  toFun := value d
  map_nonunit' := by intro x hx; exact ite_eq_right hx
  map_one' := by
    have h := value_nat (d := d) 1 (by rw [Nat.cast_one]; exact isUnit_one)
    rw [Nat.cast_one, jacobiSym.one_right, Int.cast_one] at h
    exact h
  map_mul' := by
    have hn : 0 < level d := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)
    let _ : NeZero (level d) := ⟨hn.ne'⟩
    intro x y
    obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective y
    by_cases ha : IsUnit (a : ZMod (level d))
    · by_cases hb : IsUnit (b : ZMod (level d))
      · have hab : IsUnit ((a*b : ℕ) : ZMod (level d)) := by
          rw [Nat.cast_mul]
          exact ha.mul hb
        have hao := Nat.odd_iff.mp (odd_of_unit ha)
        have hbo := Nat.odd_iff.mp (odd_of_unit hb)
        rw [← Nat.cast_mul, value_nat _ hab, value_nat _ ha, value_nat _ hb,
          jacobiSym.mul_right' d (by omega) (by omega), Int.cast_mul]
      · simp only [value, IsUnit.mul_iff, hb, and_false, ite_false, mul_zero]
    · simp only [value, IsUnit.mul_iff, ha, false_and, ite_false, zero_mul]

private theorem unit_of_neg {d : ℤ} {b : ℕ} (hb : Odd b)
    (hj : jacobiSym d b = -1) : IsUnit (b : ZMod (level d)) := by
  have hc : d.gcd b = 1 := by
    by_contra hne
    have hbo := Nat.odd_iff.mp hb
    have := jacobiSym.eq_zero_iff.mpr ⟨(by omega : b ≠ 0), hne⟩
    omega
  have hco := Int.isCoprime_iff_nat_coprime.mp (Int.isCoprime_iff_gcd_eq_one.mpr hc)
  rw [Int.natAbs_natCast] at hco
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    (((Nat.coprime_two_right.mpr hb).pow_right 2).mul_right hco.symm)

private theorem nonprincipal {d : ℤ} (hd : d ≠ 0)
    (hex : ∃ b : ℕ, Odd b ∧ jacobiSym d b = -1) : quadratic d hd ≠ 1 := by
  obtain ⟨b,hb,hj⟩ := hex
  have hu := unit_of_neg hb hj
  have heq : quadratic d hd (b : ZMod (level d)) = ((-1 : ℤ) : ℂ) := by
    change value d b = _
    rw [value_nat _ hu, hj]
  intro h
  rw [h, MulChar.one_apply hu] at heq
  norm_num at heq

private theorem odd_prime_factor {n : ℕ} (hs : Squarefree n) (hn : 2 < n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  by_cases h : 2 ∣ n
  · obtain ⟨m,hm⟩ := h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨p,hp,?_,hd.trans (hm.symm ▸ (dvd_mul_left m 2))⟩
    intro heq
    subst p
    exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two (by
      rw [hm]; exact Nat.mul_dvd_mul (dvd_refl 2) hd)
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    exact ⟨p,hp,fun e => h (e ▸ hd),hd⟩

private theorem odd_sign_of_large {d : ℤ} (hs : Squarefree d.natAbs)
    (hd : 2 < d.natAbs) : ∃ b : ℕ, Odd b ∧ jacobiSym d b = -1 := by
  obtain ⟨p,hp,h2,hdp⟩ := odd_prime_factor hs hd
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,heq⟩ := Int.ofNat_dvd_left.mpr hdp
  have hdabs : d.natAbs = p * a.natAbs := by
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
  have hpa : p.Coprime a.natAbs := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by
      rw [hdabs]; exact Nat.mul_dvd_mul (dvd_refl _) h)
  have hpc : p.Coprime (4*a.natAbs) :=
    (((Nat.coprime_primes hp Nat.prime_two).mpr h2).pow_right 2).mul_right hpa
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h2
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' hc
  obtain ⟨b,hb1,hb2⟩ := Nat.chineseRemainder hpc (u : ZMod p).val 1
  have h4 : b % 4 = 1 := Nat.ModEq.of_dvd (dvd_mul_right _ _) hb2
  have hodd : Odd b := Nat.odd_iff.mpr (by omega)
  have ha : a.natAbs ≠ 0 := by
    intro h
    rw [hdabs,h,mul_zero] at hd
    omega
  have hb2' : b % (4*a.natAbs) = 1 := by
    exact Eq.trans hb2 (Nat.mod_eq_of_lt (by omega))
  have hpj : jacobiSym (b : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb1, ZMod.natCast_zmod_val]
    exact hu
  refine ⟨b,hodd,?_⟩
  rw [heq, jacobiSym.mul_left,
    jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two h2) h4,
    hpj, jacobiSym.mod_right a hodd, hb2', jacobiSym.one_right, mul_one]

private theorem odd_sign {d : ℤ} (hs : Squarefree d.natAbs) (hd : d ≠ 1) :
    ∃ b : ℕ, Odd b ∧ jacobiSym d b = -1 := by
  have hn := hs.ne_zero
  by_cases h : 2 < d.natAbs
  · exact odd_sign_of_large hs h
  have hc : d = -1 ∨ d = 2 ∨ d = -2 := by omega
  rcases hc with rfl | rfl | rfl
  · refine ⟨3, by decide, ?_⟩
    rw [jacobiSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four (by decide)]
  · refine ⟨3, by decide, ?_⟩
    rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; decide
  · refine ⟨5, by decide, ?_⟩
    rw [jacobiSym.at_neg_two (by decide), ZMod.χ₈'_nat_eq_if_mod_eight]; decide

/-- A primitive nonprincipal character of conductor at most 4|d| agrees
at all odd good primes with the required Legendre symbol. -/
theorem primitive (d : ℤ) (hs : Squarefree d.natAbs) (hd : d ≠ 1) :
    ∃ f : ℕ, 0 < f ∧ f ≤ 4*d.natAbs ∧ ∃ χ : DirichletCharacter ℂ f,
      χ.IsPrimitive ∧ χ ≠ 1 ∧ ∀ p : ℕ, ∀ hp : Fact p.Prime, ¬p ∣ 2*d.natAbs →
      (χ (p : ZMod f)).re = (@legendreSym p hp d : ℝ) ∧
        (@legendreSym p hp d = 1 ∨ @legendreSym p hp d = -1) := by
  have hd0 : d ≠ 0 := by
    have h := hs.ne_zero
    omega
  have hn : 0 < level d := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd0)
  let _ : NeZero (level d) := ⟨hn.ne'⟩
  let χ := quadratic d hd0
  have hne : χ ≠ 1 := nonprincipal hd0 (odd_sign hs hd)
  refine ⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero,
    Nat.le_of_dvd hn χ.conductor_dvd_level, χ.primitiveCharacter,
    χ.primitiveCharacter_isPrimitive, ?_, ?_⟩
  · intro heq
    have h := χ.changeLevel_primitiveCharacter
    rw [heq, map_one] at h
    exact hne h.symm
  · intro p hp hgood
    let _ : Fact p.Prime := hp
    obtain ⟨h2,hp'⟩ := Nat.coprime_mul_iff_right.mp (hp.out.coprime_iff_not_dvd.mpr hgood)
    have hco : p.Coprime (level d) := (h2.pow_right 2).mul_right hp'
    have hco' : IsCoprime (p : ℤ) (level d : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact hco
    have hh := χ.primitiveCharacter_apply_of_isCoprime hco'
    rw [Int.cast_natCast,Int.cast_natCast] at hh
    have hu := (ZMod.isUnit_iff_coprime _ _).mpr hco
    have heq : χ (p : ZMod (level d)) = (jacobiSym d p : ℂ) := value_nat p hu
    constructor
    · rw [hh, heq, jacobiSym.legendreSym.to_jacobiSym, Complex.intCast_re]
    · rw [jacobiSym.legendreSym.to_jacobiSym]
      apply jacobiSym.eq_one_or_neg_one
      rw [← Int.isCoprime_iff_gcd_eq_one, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hp'.symm

end ChuaQuadratic


/- Private A167604 bounds. Model GPT-6 (OpenAI Codex),
  model user seafire (@Ununi1). -/
namespace ChuaBounds
open Real Finset Filter
noncomputable section

def scale (k : ℕ) : ℝ := k * log k
def Z (k : ℕ) : ℝ := 8 * scale k
def X (k : ℕ) : ℕ := ⌊Z k⌋₊
def Y (k : ℕ) : ℕ := ⌊(Z k)^2⌋₊

theorem Z_nonneg (k : ℕ) : 0 ≤ Z k := by
  unfold Z scale
  positivity

theorem Z_mono : Monotone Z := by
  intro k l hkl
  by_cases hk : k = 0
  · subst k
    simpa only [Z, scale, Nat.cast_zero, zero_mul, mul_zero] using Z_nonneg l
  have h : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  unfold Z scale
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h (log_le_log (by linarith) h) (log_nonneg h1) (by positivity)) (by norm_num)

theorem X_mono : Monotone X := fun _ _ h => Nat.floor_mono (Z_mono h)

theorem Y_mono : Monotone Y :=
  fun _ _ h => Nat.floor_mono (pow_le_pow_left₀ (Z_nonneg _) (Z_mono h) 2)

theorem log_ge {k : ℕ} (hk : 32768 ≤ k) : 10 ≤ log k := by
  have h : (32768 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← exp_le_exp, exp_log (by linarith : (0 : ℝ) < k),
    show (10 : ℝ) = 10 * 1 by norm_num, show (10 : ℝ) = (↑(10:ℕ) : ℝ) by norm_num,
    exp_nat_mul]
  have hl : exp 1 ≤ (11/4:ℝ) := by linarith only [exp_one_lt_d9]
  exact (pow_le_pow_left₀ (exp_pos 1).le hl 10).trans (by norm_num; linarith)

theorem log_le {k : ℕ} (hk : 32768 ≤ k) : log k ≤ k / 2500 := by
  have h : (32768 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : (5/2:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  have he : log 32768 ≤ 12 := by
    rw [← exp_le_exp, exp_log (by norm_num : (0:ℝ) < 32768),
      show (12:ℝ) = (↑(12:ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 12)
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < k / 32768 by linarith)
  rw [log_div (by linarith : (k:ℝ) ≠ 0) (by norm_num)] at ht
  linarith

theorem Z_lower {k : ℕ} (hk : 32768 ≤ k) : (80:ℝ) * k ≤ Z k := by
  unfold Z scale
  linarith only [mul_le_mul_of_nonneg_left (log_ge hk) (Nat.cast_nonneg (α := ℝ) k)]

theorem Z_large {k : ℕ} (hk : 32768 ≤ k) : 2600000 ≤ Z k := by
  have h : (32768:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [h, Z_lower hk]

theorem XY {k : ℕ} (hk : 32768 ≤ k) : X k ≤ Y k := by
  apply Nat.floor_mono
  exact le_self_pow₀ (by linarith only [Z_large hk]) (by decide)

theorem Z_log {k : ℕ} (hk : 32768 ≤ k) : log (Z k) ≤ (3/2) * log k := by
  have h : (32768:ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_ge hk
  have he : log 80 ≤ 5 := by
    rw [← exp_le_exp, exp_log (by norm_num : (0:ℝ) < 80),
      show (5:ℝ) = (↑(5:ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (80:ℝ) ≤ (5/2)^5) (pow_le_pow_left₀ (by norm_num)
      (by linarith only [exp_one_gt_d9] : (5/2:ℝ) ≤ exp 1) 5)
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < (8 * log k) / 80 by linarith)
  rw [log_div (by linarith : 8 * log k ≠ 0) (by norm_num)] at ht
  rw [show Z k = (k:ℝ)*(8*log k) by unfold Z scale; ring,
    log_mul (by linarith : (k:ℝ) ≠ 0) (by linarith)]
  linarith

theorem X_ge {k : ℕ} (hk : 32768 ≤ k) : k ≤ X k :=
  Nat.le_floor (by linarith only [Z_lower hk, Nat.cast_nonneg (α := ℝ) k])

theorem X_top : Tendsto X atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 32768).mono fun _ hk => X_ge hk) tendsto_id

theorem Y_top : Tendsto Y atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 32768).mono fun _ hk => XY hk) X_top

theorem base_size : 386129 ≤ X 32768 := by
  apply Nat.le_floor
  have h := Z_large (k := 32768) le_rfl
  norm_num
  linarith

theorem nearby_log {k l : ℕ} (hk : 32768 ≤ k) (hkl : k < l) (hl : l < k+10) :
    log l ≤ 11/10 * log k := by
  have hk' : (32768:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (l:ℝ) ≤ 2*k := by exact_mod_cast (show l ≤ 2*k by omega)
  have hp : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h1 := log_le_log hp hl'
  rw [log_mul (by norm_num) (by linarith)] at h1
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), h1, log_ge hk]

theorem nearby_Z {k l : ℕ} (hk : 32768 ≤ k) (hkl : k < l) (hl : l < k+10) :
    Z l ≤ 2 * Z k := by
  have hl' : 10*(l:ℝ) ≤ 11*k := by exact_mod_cast (show 10*l ≤ 11*k by omega)
  have h1 := log_ge (k := l) (by omega)
  have h2 := mul_le_mul (show (l:ℝ) ≤ 11/10*k by linarith only [hl'])
    (nearby_log hk hkl hl) (by linarith only [h1]) (by positivity)
  have h3 := Z_nonneg k
  unfold Z scale at h3 ⊢
  linarith only [h2, h3]

theorem root_log {k : ℕ} (hk : 32768 ≤ k) : 140 * log k ≤ √(Z k) := by
  have hl : 0 ≤ log k := by linarith only [log_ge hk]
  rw [Real.le_sqrt (by positivity) (Z_nonneg _)]
  unfold Z scale
  linarith only [mul_le_mul_of_nonneg_right (log_le hk) hl, sq_nonneg (log k)]

private theorem bound_log {k n j : ℕ} (hk : 32768 ≤ k) (hn : 0 < n)
    (ha : n ≤ (Y k)^j) :
    log (4 * (n:ℝ)) ≤ 3 + (j:ℝ) * (3 * log k) := by
  have hb : (n : ℝ) ≤ ((Z k)^2)^j := by
    have h1 : (n:ℝ) ≤ (Y k : ℝ)^j := by exact_mod_cast ha
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (sq_nonneg (Z k))) j)
  have h1 := log_le_log (Nat.cast_pos.mpr hn) hb
  rw [log_pow, log_pow] at h1
  rw [log_mul (by norm_num) (Nat.cast_pos.mpr hn).ne']
  push_cast at h1
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4), h1,
    mul_le_mul_of_nonneg_left (Z_log hk) (Nat.cast_nonneg (α := ℝ) j)]

theorem positive_conductor {k n : ℕ} (hk : 32768 ≤ k) (hn : 0 < n)
    (ha : n ≤ (Y k)^k) :
    log (4 * (n:ℝ)) ≤ 38/100 * Z k := by
  have hb := bound_log hk hn ha
  have h := Z_large hk
  unfold Z scale at h ⊢
  linarith only [hb,h]

theorem negative_conductor {k l n : ℕ} (hk : 32768 ≤ k) (hkl : k < l)
    (hl : l < k+10) (hn : 0 < n) (ha : n ≤ (Y l)^(l-k)) :
    log (4 * (n:ℝ)) ≤ 30 * log k := by
  have hb := bound_log (k := l) (by omega) hn ha
  have h1 : ((l-k:ℕ):ℝ) ≤ 9 := by exact_mod_cast (show l-k ≤ 9 by omega)
  have h2 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ 3*log l by linarith only [log_ge (k := l) (by omega)])
  linarith only [hb,h2,nearby_log hk hkl hl, log_ge hk]

private theorem removed {k c : ℕ} (hk : 32768 ≤ k) (hc : c ≤ k+509) :
    736/1000 * (c:ℝ) * log (Z k) ≤ 141/1000 * Z k := by
  have h1 : 50*(c:ℝ) ≤ 51*k := by exact_mod_cast (show 50*c ≤ 51*k by omega)
  have h2 := mul_le_mul (show (c:ℝ) ≤ 51/50*k by linarith only [h1])
    (Z_log hk) (log_nonneg (by linarith only [Z_large hk])) (by positivity)
  have h3 := Z_nonneg k
  unfold Z scale at h2 h3 ⊢
  linarith only [h2,h3]

theorem positive_margin {k c : ℕ} (hk : 32768 ≤ k) (hc : c ≤ k+500) :
    (255/1000 * (38/100 * Z k) + 4 + log ((Z k)^2)) * √((Z k)^2) +
      736/1000 * (c:ℝ) * log ((Z k)^2) < 2/9 * (Z k)^2 := by
  have hl : log (Z k) ≤ Z k / 1000 := by
    linarith only [Z_log hk, log_le hk, Z_lower hk, Nat.cast_nonneg (α := ℝ) k]
  have h1 := mul_le_mul_of_nonneg_right hl (Z_nonneg k)
  have h2 := removed (c := c) hk (by omega)
  have h3 := mul_le_mul_of_nonneg_right (Z_large hk) (Z_nonneg k)
  rw [sqrt_sq (Z_nonneg _), log_pow]
  push_cast
  linarith only [h1,h2,h3,Z_large hk]

theorem negative_margin {k c : ℕ} (hk : 32768 ≤ k) (hc : c ≤ k+509) :
    (255/1000 * (30 * log k) + 4 + log (Z k)) * √(Z k) +
      736/1000 * (c:ℝ) * log (Z k) < 2/9 * Z k := by
  have h1 : 255/1000 * (30 * log k) + 4 + log (Z k) ≤ 7/100 * √(Z k) := by
    linarith only [root_log hk, log_ge hk, Z_log hk]
  have h2 := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg (Z k))
  linarith only [h2, sq_sqrt (Z_nonneg k), removed hk hc, Z_large hk]

end
end ChuaBounds

/- Private A167604 integration, GPT-6 (OpenAI Codex), seafire (@Ununi1).
   Combine after ChuaCore, ChuaDynamics, ChuaBridge, QuadraticConductor,
   PrimeWitness and NumericalBounds. -/
namespace ChuaBounds

open Real Filter

theorem positive_of_raw (hraw : ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x) :
    ChuaBridge.PositiveWitness 32768 X Y := by
  intro k hk n hn hb E hc he
  have hx : 1000000 ≤ (Z k)^2 := by
    nlinarith only [Z_large hk]
  refine ChuaPrime.witness ((Z k)^2) (38/100 * Z k) (Y k) (-(n:ℤ)) 1 E
    (by linarith only [hx]) le_rfl (Or.inl rfl) (positive_margin hk hc) ?_
  apply ChuaPrime.input_of_raw
  · rw [Int.natAbs_neg,Int.natAbs_natCast]
    exact positive_conductor hk (Nat.pos_of_ne_zero hn.ne_zero) hb
  · rw [Int.natAbs_neg,Int.natAbs_natCast]
    exact he
  · apply ChuaQuadratic.primitive
    · rw [Int.natAbs_neg,Int.natAbs_natCast]
      exact hn
    · omega
  · exact hraw _ hx

theorem negative_of_raw (hraw : ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x) :
    ChuaBridge.NegativeWitness 32768 X Y := by
  intro k l hk hkl hl n hn hn1 hb E hc he
  have hx : 1000000 ≤ Z k := by linarith only [Z_large hk]
  refine ChuaPrime.witness (Z k) (30 * log k) (X k) (n:ℤ) (-1) E
    (by linarith only [hx]) le_rfl (Or.inr rfl) (negative_margin hk hc) ?_
  apply ChuaPrime.input_of_raw
  · rw [Int.natAbs_natCast]
    exact negative_conductor hk hkl hl (Nat.pos_of_ne_zero hn.ne_zero) hb
  · rw [Int.natAbs_natCast]
    exact he
  · apply ChuaQuadratic.primitive
    · rw [Int.natAbs_natCast]
      exact hn
    · omega
  · exact hraw _ hx

theorem sparse_of_raw {F : ℕ → ℕ}
    (hraw : ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x)
    (hbase : ∀ i, 1 ≤ i → i ≤ 32768 → ChuaCore.q i ≤ 386129)
    (hs : ChuaBridge.FewSuspects 32768 X Y F) : ChuaCore.sparse Y F :=
  ChuaBridge.sparse_of_estimates (by decide) X_mono Y_mono (fun _ h => XY h)
    (fun i hi h => le_trans (hbase i hi h) base_size) hs
    (positive_of_raw hraw) (negative_of_raw hraw)

end ChuaBounds

/- Private finite witness checker for the Chua recurrence.
   GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   Parent component ChuaCore supplies the recurrence and square criterion.
-/
namespace ChuaBoot

def digit (a p b e : ℕ) : ℕ :=
  Nat.mod (b^64 * a^(Nat.mod e 64)) p

def power (a p e : ℕ) : ℕ :=
  digit a p (digit a p (Nat.mod (a^(e/64/64)) p) (e/64)) e

def reject (n p : ℕ) : Bool :=
  decide (3 ≤ p) && (power (p - Nat.mod n p) p (p/2) != 1)

structure Front where
  i : ℕ
  pending : List ℕ

def extend (u : Front) (w : ℕ) : Front :=
  let t := 2*u.i + 3
  let c := decide (1 < w) && decide (w < t) && (Nat.mod t w == 0)
  ⟨u.i+1, if c then u.pending else t :: u.pending⟩

def scan : ℕ → ℕ → Front → Front
  | 0, _, u => u
  | k+1, z, u => scan k (z/1024) (extend u (Nat.mod z 1024))

def front (u : Front) (v : ℕ) : Front :=
  scan (Nat.mod (v/1099511627776) 128) (v/140737488355328) u

def root (v : ℕ) : ℕ := Nat.mod (v/524288) 2097152
def pick (v : ℕ) : ℕ := Nat.mod v 524288

def cut (u : Front) (r : ℕ) : Front :=
  ⟨u.i,u.pending.filter fun p => p != r⟩

def guardStep (n r d : ℕ) (u : Front) : Bool :=
  (decide (2 ≤ r) && decide (r ≤ 386129)) &&
  decide (r < 2*u.i+3) &&
  (Nat.mod n d == 0) &&
  (Nat.mod (d+n/d) r == 0) &&
  u.pending.all (fun p => decide (r ≤ p) || reject n p)

def start : Front := ⟨0,[2]⟩

open ChuaCore

theorem rem_eq (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

theorem power_cast (a p e : ℕ) :
    (power a p e : ZMod p) = (a : ZMod p)^e := by
  unfold power digit
  simp only [rem_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
  rw [← pow_mul, ← pow_add, Nat.mul_comm (e/64/64) 64, Nat.div_add_mod,
    ← pow_mul, ← pow_add, Nat.mul_comm (e/64) 64, Nat.div_add_mod]

theorem reject_sound {p n d : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (hd : d ∣ n) (hs : p ∣ d^2+n) : reject n p = false := by
  unfold reject
  by_cases h2 : 3 ≤ p
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have h₁ : (d : ZMod p) ≠ 0 :=
      fun h => hn (dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp h) hd)
    have h₂ : ((p - Nat.mod n p : ℕ) : ZMod p) = (d : ZMod p)^2 := by
      rw [rem_eq, Nat.cast_sub (Nat.mod_lt n hp.pos).le, ZMod.natCast_self,
        ZMod.natCast_mod, zero_sub]
      apply Eq.symm
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact hs
    have h₃ : 2 * (p/2) = p - 1 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    have hz : (power (p - Nat.mod n p) p (p/2) : ZMod p) = 1 := by
      rw [power_cast, h₂, ← pow_mul, h₃, ZMod.pow_card_sub_one_eq_one h₁]
    have hl : power (p - Nat.mod n p) p (p/2) < p :=
      Nat.mod_lt _ hp.pos
    have he : power (p - Nat.mod n p) p (p/2) = 1 := by
      have hm := congrArg ZMod.val hz
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl, ZMod.val_one] at hm
      exact hm
    simp [he]
  · simp [h2]

def Cover (n : ℕ) (u : Front) : Prop :=
  ∀ p, Nat.Prime p → p < 2*u.i+3 → p ∣ n ∨ p ∈ u.pending

theorem start_cover : Cover 1 start := by
  intro p hp h
  change p < 2*0+3 at h
  have : p = 2 := by have := hp.two_le; omega
  right
  simp [start, this]

theorem cover_extend {n : ℕ} {u : Front} (hu : Cover n u) (w : ℕ) :
    Cover n (extend u w) := by
  intro p hp h
  change p < 2*(u.i+1)+3 at h
  by_cases h₁ : p < 2*u.i+3
  · rcases hu p hp h₁ with h | h
    · exact Or.inl h
    · right
      unfold extend
      dsimp only
      split
      · exact h
      · exact List.mem_cons.mpr (Or.inr h)
  · have he : p = 2*u.i+3 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    right
    unfold extend
    dsimp only
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      have hw : w ∣ p := by rw [he]; exact Nat.dvd_of_mod_eq_zero hb.2
      rcases hp.eq_one_or_self_of_dvd w hw with hw | hw <;> omega
    · exact List.mem_cons.mpr (Or.inl he)

theorem cover_scan {n : ℕ} {u : Front} (hu : Cover n u) (k z : ℕ) :
    Cover n (scan k z u) := by
  induction k generalizing u z with
  | zero => exact hu
  | succ k ih => exact ih (cover_extend hu (Nat.mod z 1024)) (z/1024)

theorem cover_cut {n : ℕ} {u : Front} (hu : Cover n u) (r : ℕ) :
    Cover (n*r) (cut u r) := by
  intro p hp h
  rcases hu p hp h with pd | pm
  · exact Or.inl (dvd_mul_of_dvd_left pd _)
  · by_cases he : p = r
    · subst p
      exact Or.inl (dvd_mul_left _ _)
    · exact Or.inr (List.mem_filter.mpr ⟨pm, by simp [he]⟩)

theorem checked {k r d : ℕ} {u : Front} (hu : Cover (P k) u)
    (hg : guardStep (P k) r d u = true) :
    q (k+1) = r ∧ r ≤ 386129 := by
  simp only [guardStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨⟨hr, hcap⟩, hb⟩, hd⟩, hw⟩, ht⟩
  refine ⟨le_antisymm ?_ ?_,hcap⟩
  · have hm : d ∈ (P k).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd, (sf k).ne_zero⟩
    exact Nat.minFac_le_of_dvd hr (dvd_trans (Nat.dvd_of_mod_eq_zero hw)
      (Finset.dvd_prod_of_mem (fun a => a+P k/a) hm))
  · by_contra! hlt
    have hp := qprime k
    have hn : ¬ q (k+1) ∣ P k := step_fresh (sf k)
    have pm := (hu _ hp (lt_trans hlt hb)).resolve_left hn
    have hrj := (ht _ pm).resolve_left (not_le_of_gt hlt)
    obtain ⟨x, hx, he⟩ := (factor_square hp (sf k).ne_zero hn).mp (Nat.minFac_dvd _)
    rw [reject_sound hp hn hx he] at hrj
    contradiction

/- Boundary-aware finite induction. Neither a boundary state nor its
   factor is assumed correct, the same Boolean checker proves both. -/

def Good (k n : ℕ) (u : Front) : Prop :=
  P k = n ∧ Cover n u ∧ ∀ j, j < k → q (j+1) ≤ 386129

theorem init_good : Good 0 1 start :=
  ⟨rfl, start_cover, fun j hj => (Nat.not_lt_zero j hj).elim⟩

theorem next_good {k n v : ℕ} {u : Front} (hs : Good k n u)
    (h : guardStep n (pick v) (root v) (front u v) = true) :
    Good (k+1) (n * pick v) (cut (front u v) (pick v)) := by
  obtain ⟨rfl, hu, hb⟩ := hs
  have hcov : Cover (P k) (front u v) := cover_scan hu _ _
  obtain ⟨he, hv⟩ := checked hcov h
  refine ⟨?_, cover_cut hcov _, ?_⟩
  · change P k * q (k+1) = _
    rw [he]
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
    · exact hb j hj
    · rw [hj, he]
      exact hv

def finish (n : ℕ) (u : Front) : List ℕ → ℕ → Front → Bool
  | [], m, t => (m == n) && (t.i == u.i) && (t.pending == u.pending)
  | v :: vs, m, t =>
    let s := front t v
    let r := pick v
    guardStep m r (root v) s && finish n u vs (m*r) (cut s r)

theorem finish_good {k n m : ℕ} {u t : Front} {vs : List ℕ} (hs : Good k m t)
    (h : finish n u vs m t = true) : Good (k+vs.length) n u := by
  induction vs generalizing k m t with
  | nil =>
    cases t
    cases u
    simp only [finish, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact hs
  | cons v vs ih =>
    rw [finish] at h
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, show k+(vs.length+1) = (k+1)+vs.length by omega]
    exact ih (next_good hs hg) ht

def verify (vs : List ℕ) (c m : ℕ) (t : Front) (n : ℕ) (u : Front) : Bool :=
  (vs.length == c) && finish n u vs m t

theorem combine {k c m n : ℕ} {t u : Front} {vs : List ℕ} (hs : Good k m t)
    (h : verify vs c m t n u = true) : Good (k+c) n u := by
  obtain ⟨he, ht⟩ := Bool.and_eq_true_iff.mp h
  rw [← beq_iff_eq.mp he]
  exact finish_good hs ht

def seed0 : ℕ := 1
def fs0 : Front := start
def seed1 : ℕ := seed0 * factor0
def fs1 : Front := ⟨8940,[17863]⟩
def seed2 : ℕ := seed1 * factor1
def fs2 : Front := ⟨19445,[38867]⟩
def seed3 : ℕ := seed2 * factor2
def fs3 : Front := ⟨30500,[60961, 60937]⟩
def seed4 : ℕ := seed3 * factor3
def fs4 : Front := ⟨42008,[]⟩
def seed5 : ℕ := seed4 * factor4
def fs5 : Front := ⟨53804,[107449]⟩
def seed6 : ℕ := seed5 * factor5
def fs6 : Front := ⟨65790,[131561, 131519, 131507]⟩
def seed7 : ℕ := seed6 * factor6
def fs7 : Front := ⟨77873,[155741, 155731, 155723, 155719, 155693]⟩
def seed8 : ℕ := seed7 * factor7
def fs8 : Front := ⟨90266,[180511, 180503]⟩
def seed9 : ℕ := seed8 * factor8
def fs9 : Front := ⟨102779,[205549]⟩
def seed10 : ℕ := seed9 * factor9
def fs10 : Front := ⟨115239,[230471, 230453]⟩
def seed11 : ℕ := seed10 * factor10
def fs11 : Front := ⟨128028,[256049, 256033, 256031]⟩
def seed12 : ℕ := seed11 * factor11
def fs12 : Front := ⟨140859,[281717]⟩
def seed13 : ℕ := seed12 * factor12
def fs13 : Front := ⟨153843,[307669, 307633, 307609]⟩
def seed14 : ℕ := seed13 * factor13
def fs14 : Front := ⟨166713,[333419]⟩
def seed15 : ℕ := seed14 * factor14
def fs15 : Front := ⟨179739,[359477, 359449, 359441, 359419, 359353]⟩
def seed16 : ℕ := seed15 * factor15
def fs16 : Front := ⟨193064,[386119, 386093, 386017]⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 65536 in
theorem startup32768 : ∀ j : ℕ, j < 32768 → q (j+1) ≤ 386129 := by
  have g0 := init_good
  have h1 : verify tape0 2048 seed0 fs0 seed1 fs1 = true := by decide +kernel
  have g1 := combine g0 h1
  have h2 : verify tape1 2048 seed1 fs1 seed2 fs2 = true := by decide +kernel
  have g2 := combine g1 h2
  have h3 : verify tape2 2048 seed2 fs2 seed3 fs3 = true := by decide +kernel
  have g3 := combine g2 h3
  have h4 : verify tape3 2048 seed3 fs3 seed4 fs4 = true := by decide +kernel
  have g4 := combine g3 h4
  have h5 : verify tape4 2048 seed4 fs4 seed5 fs5 = true := by decide +kernel
  have g5 := combine g4 h5
  have h6 : verify tape5 2048 seed5 fs5 seed6 fs6 = true := by decide +kernel
  have g6 := combine g5 h6
  have h7 : verify tape6 2048 seed6 fs6 seed7 fs7 = true := by decide +kernel
  have g7 := combine g6 h7
  have h8 : verify tape7 2048 seed7 fs7 seed8 fs8 = true := by decide +kernel
  have g8 := combine g7 h8
  have h9 : verify tape8 2048 seed8 fs8 seed9 fs9 = true := by decide +kernel
  have g9 := combine g8 h9
  have h10 : verify tape9 2048 seed9 fs9 seed10 fs10 = true := by decide +kernel
  have g10 := combine g9 h10
  have h11 : verify tape10 2048 seed10 fs10 seed11 fs11 = true := by decide +kernel
  have g11 := combine g10 h11
  have h12 : verify tape11 2048 seed11 fs11 seed12 fs12 = true := by decide +kernel
  have g12 := combine g11 h12
  have h13 : verify tape12 2048 seed12 fs12 seed13 fs13 = true := by decide +kernel
  have g13 := combine g12 h13
  have h14 : verify tape13 2048 seed13 fs13 seed14 fs14 = true := by decide +kernel
  have g14 := combine g13 h14
  have h15 : verify tape14 2048 seed14 fs14 seed15 fs15 = true := by decide +kernel
  have g15 := combine g14 h15
  have h16 : verify tape15 2048 seed15 fs15 seed16 fs16 = true := by decide +kernel
  have g16 := combine g15 h16
  exact g16.2.2
end ChuaBoot

namespace ChuaBoot

theorem startup_bound {X : ℕ → ℕ} (hX : 386129 ≤ X 32768) :
    ∀ i, 1 ≤ i → i ≤ 32768 → ChuaCore.q i ≤ X 32768 := by
  intro i hi hk
  cases i with
  | zero => omega
  | succ j => exact le_trans (startup32768 j (by omega)) hX

end ChuaBoot


namespace ChuaFinal
open Filter
theorem tail_tends : Tendsto ChuaMass.F atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop (1000*b)).mono fun n hn => by
    unfold ChuaMass.F
    omega

/-- Conditional reduction. The explicit estimate remains a hypothesis. -/
theorem original_of_raw
    (hraw : ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  have hbase : ∀ i, 1 ≤ i → i ≤ 32768 → ChuaCore.q i ≤ 386129 := by
    intro i hi hb
    cases i with
    | zero => omega
    | succ j => exact ChuaBoot.startup32768 j (by omega)
  have hf : ChuaBridge.FewSuspects 32768 ChuaBounds.X ChuaBounds.Y ChuaMass.F :=
    ChuaCore.few_of_packing (ChuaMass.packing hraw)
  have hs := ChuaBounds.sparse_of_raw hraw hbase hf
  exact ChuaCore.complete_of_no_miss
    (ChuaCore.no_miss_of_sparse ChuaBounds.Y_top tail_tends hs)
end ChuaFinal
