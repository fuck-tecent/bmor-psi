import Mathlib
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Basics
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Counts
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Intersection

/-!
# GN01. Prime lattice paths of bounded bend

Original proof developed for L-goldbach-gn01-prime-bounded-bend.
The two prime endpoints are sampled independently from ordered pools.
After removing exceptional labels, the candidate sets are sparse parts of
a common square-size universe. An elementary upper sieve bounds their
separated densities in fourth mean. A family of affine lines detects
correlations of a bounded test on many overlapping samples. This yields
finite partition approximation, then a comparison of factorial moments
with ordinary moments on a bounded window. Odd inclusion-exclusion gives
a strictly positive lower bound for an empty intersection. The exceptional
labels have vanishing probability. No prime tuple asymptotic is assumed.

The argument proves existence at all sufficiently large dyadic scales.
It does not require a numerical search for the first failing pair.
-/

/-! ## PrimeBridge -/
section
/-! From an empty regular intersection without exceptional labels to the exact
negation of GN01. The index delta is shifted by 4 for storage in Fin 9. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

def Frozen : Prop := by
  classical
  exact
    ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ p → p ≤ q → 4096 ≤ p + q →
      let B := (Nat.log 2 (p + q)) ^ 3
      let V := fun (t d : ℕ) => 2 ≤ d ∧ d ≤ B ∧ d ≤ q+t ∧ Nat.Prime (p+d) ∧ Nat.Prime (q+t-d)
      ∃ a b c : ℕ, V 2 a ∧ V 4 b ∧ V 6 c ∧ Nat.dist (a+c) (2*b) ≤ 4

theorem coded_moves {a b c H : ℕ} (ha : 2 ≤ a ∧ a ≤ H)
    (hb : 2 ≤ b ∧ b ≤ H) (hc : 2 ≤ c ∧ c ≤ H)
    (hd : Nat.dist (a+c) (2*b) ≤ 4) :
    ∃ x : Lab H, Legal x ∧ dx x 0 = a ∧ dx x 1 = b ∧ dx x 2 = c := by
  unfold Nat.dist at hd
  let x : Lab H := (⟨a-1, by omega⟩, ⟨b-1, by omega⟩, ⟨a+c+4-2*b, by omega⟩)
  have h0 : dx x 0 = a := by
    change ((a-1 : ℕ) : ℤ) + 1 = (a : ℤ)
    omega
  have h1 : dx x 1 = b := by
    change ((b-1 : ℕ) : ℤ) + 1 = (b : ℤ)
    omega
  have h2 : dx x 2 = c := by
    change 2 * (((b-1 : ℕ) : ℤ) + 1) - (((a-1 : ℕ) : ℤ) + 1) +
      ((a+c+4-2*b : ℕ) : ℤ) - 4 = (c : ℤ)
    omega
  exact ⟨x, by intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega,
    h0,h1,h2⟩

theorem coded_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h3 : 3 ≤ p)
    (hle : p ≤ q) (hs : 4096 ≤ p+q) (hp' : p < topX n) (hq' : q < topX n)
    (h : Frozen) : ∃ x : Universe n, Legal x ∧ hits false p x ∧ hits true q x := by
  have hc : (Nat.log 2 (p+q))^3 ≤ width n := by
    have ht : p + q < 2^(64*n+1) := by
      rw [pow_succ]
      unfold topX at hp' hq'
      omega
    exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) ht)) _
  obtain ⟨a,b,c,⟨ha,ha',_,hpa,hqa⟩,⟨hb,hb',_,hpb,hqb⟩,⟨hd,hd',_,hpc,hqc⟩,hdis⟩ :=
    h p q hp hq h3 hle hs
  obtain ⟨x,hx,h0,h1,h2⟩ := coded_moves ⟨ha,ha'.trans hc⟩ ⟨hb,hb'.trans hc⟩
    ⟨hd,hd'.trans hc⟩ hdis
  refine ⟨x,hx,?_,?_⟩
  · intro i
    change Nat.Prime ((p:ℤ) + dx x i).toNat
    fin_cases i
    · change Nat.Prime ((p:ℤ) + dx x 0).toNat
      rw [show ((p:ℤ) + dx x 0).toNat = p+a by omega]
      exact hpa
    · change Nat.Prime ((p:ℤ) + dx x 1).toNat
      rw [show ((p:ℤ) + dx x 1).toNat = p+b by omega]
      exact hpb
    · change Nat.Prime ((p:ℤ) + dx x 2).toNat
      rw [show ((p:ℤ) + dx x 2).toNat = p+c by omega]
      exact hpc
  · intro i
    change Nat.Prime ((q:ℤ) + (t i - dx x i)).toNat
    fin_cases i
    · change Nat.Prime ((q:ℤ) + (2 - dx x 0)).toNat
      rw [show ((q:ℤ) + (2 - dx x 0)).toNat = q+2-a by omega]
      exact hqa
    · change Nat.Prime ((q:ℤ) + (4 - dx x 1)).toNat
      rw [show ((q:ℤ) + (4 - dx x 1)).toNat = q+4-b by omega]
      exact hqb
    · change Nat.Prime ((q:ℤ) + (6 - dx x 2)).toNat
      rw [show ((q:ℤ) + (6 - dx x 2)).toNat = q+6-c by omega]
      exact hqc

theorem refute {n d : ℕ} {A B : Finset ℕ} (hn : 1 ≤ n)
    (hA : Pool n d A) (hB : Pool n d B) (hab : ∀ p ∈ A, ∀ q ∈ B, p < q)
    (p : ↥A) (q : ↥B) (hz : overlap n A B p q = 0)
    (hf : ¬fringe n p.val q.val) : ¬Frozen := by
  intro h
  have hlo : 4096 ≤ lowX n :=
    Nat.pow_le_pow_right (n:=2) (i:=12) (by decide) (by omega)
  have hp := hA.lo _ p.property
  obtain ⟨x,hx,hp',hq'⟩ := coded_primes (hA.prime _ p.property) (hB.prime _ q.property)
    (by omega) (hab _ p.property _ q.property).le (by omega)
    (hA.hi _ p.property) (hB.hi _ q.property) h
  have hr : Regular x := by
    by_contra hr
    exact hf ⟨x,hx,hr,hp',hq'⟩
  have hx' : x ∈ labels n false p.val ∩ labels n true q.val :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr,hp'⟩, mem_filter.mpr ⟨mem_univ _,hr,hq'⟩⟩
  exact (card_pos.mpr ⟨x,hx'⟩).ne' hz

end GN01BoundedBend
end
end

/-! ## Conclusion -/
section
/-! A positive proportion of the selected pairs have neither a common regular
label nor a common exceptional label. All input restrictions are retained. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

theorem prime_empty :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A B : Finset ℕ, Pool n 512 A ∧ Pool n 512 B ∧ (∀ p ∈ A, ∀ q ∈ B, p < q) ∧
      ε ≤ pairAvg (fun (p : ↥A) (q : ↥B) =>
        ind (overlap n A B p q = 0 ∧ ¬fringe n p.val q.val)) := by
  obtain ⟨C,hC,hj⟩ := prime_joint
  obtain ⟨N,hN⟩ := (disjoint C hC).exists
  have hε := half_pos (floorProb_pos C)
  refine ⟨floorProb C / 2,hε,?_⟩
  filter_upwards [eventually_ge_atTop 1, hj N, irregular_freq 512 hε] with n hn hjn hir
  obtain ⟨A,B,hA,hB,hab,h⟩ := hjn
  refine ⟨A,B,hA,hB,hab,?_⟩
  have hw := width_pos hn
  let _ : Nonempty (Universe n) := ⟨⟨0,hw⟩, ⟨0,hw⟩, 0⟩
  let _ : Nonempty ↥A := hA.nonempty.to_subtype
  let _ : Nonempty ↥B := hB.nonempty.to_subtype
  have hz := hN _ _ _ _ _ _ _ h
  have hf := count_fringe hA hB (hir A B hA hB)
  have hd : floorProb C / 2 ≤
      pairAvg (fun p q => ind (overlap n A B p q = 0)) -
        pairAvg (fun (p : ↥A) (q : ↥B) => ind (fringe n p.val q.val)) := by
    linarith only [hz,hf]
  rw [← pairAvg_sub] at hd
  refine hd.trans (pairAvg_mono fun p q => ?_)
  by_cases h0 : overlap n A B p q = 0 <;> by_cases hi : fringe n p.val q.val <;>
    simp [ind,h0,hi]

theorem prime_missing :
    ∀ᶠ n : ℕ in atTop, ∃ (A B : Finset ℕ), Pool n 512 A ∧ Pool n 512 B ∧
      (∀ p ∈ A, ∀ q ∈ B, p < q) ∧ ∃ (p : ↥A) (q : ↥B),
        overlap n A B p q = 0 ∧ ¬fringe n p.val q.val := by
  obtain ⟨ε,hε,h⟩ := prime_empty
  filter_upwards [h] with n hn
  obtain ⟨A,B,hA,hB,hab,hp⟩ := hn
  refine ⟨A,B,hA,hB,hab,?_⟩
  by_contra hno
  have h0 (p : ↥A) (q : ↥B) : ¬(overlap n A B p q = 0 ∧ ¬fringe n p.val q.val) :=
    fun hh => hno ⟨p,q,hh⟩
  have he (p : ↥A) (q : ↥B) :
      ind (overlap n A B p q = 0 ∧ ¬fringe n p.val q.val) = 0 := by
    exact ite_eq_right (h0 p q)
  simp only [pairAvg, he, expect_const_zero] at hp
  exact hε.not_ge hp

theorem negative : ¬ Frozen := by
  obtain ⟨n,hn,A,B,hA,hB,hab,p,q,hz,hf⟩ :=
    ((eventually_ge_atTop 1).and prime_missing).exists
  exact refute hn hA hB hab p q hz hf

end GN01BoundedBend
end
end

theorem Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7 : ¬ (by
  classical
  exact
    ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → 3 ≤ p → p ≤ q → 4096 ≤ p + q →
      let B := (Nat.log 2 (p + q)) ^ 3
      let V := fun (t d : ℕ) => 2 ≤ d ∧ d ≤ B ∧ d ≤ q+t ∧ Nat.Prime (p+d) ∧ Nat.Prime (q+t-d)
      ∃ a b c : ℕ, V 2 a ∧ V 4 b ∧ V 6 c ∧ Nat.dist (a+c) (2*b) ≤ 4) := by
  exact GN01BoundedBend.negative
