import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSieve033
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS2Bad
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchDispIntegral
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginRough004
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSpectral022

section PsLibPSieve034Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve034
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of BDAux, BDKernel, HighDefs, ZeroDefs, ZeroCard, ZeroRow, ZeroExpand, ZeroEnergy, ZeroBound.
section SourceBDAux

noncomputable section
namespace DistributionSieve.BD

open Finset Filter
open Goldbach.Dyadic2k.HighModulus

 
def auxModuli (E : ℕ) : Finset ℕ := if E = 1 then {1} else ablAuxiliaryPrimes E

theorem auxModuli_mem {E e : ℕ} (he : e ∈ auxModuli E) :
    E ≤ e ∧ e ≤ 2*E := by
  unfold auxModuli at he
  split at he
  · simp_all
  · have h := mem_Ioc.mp (mem_filter.mp he).1
    omega

theorem hbClassVar_nonneg (q : ℕ) (I : Finset ℕ) (a : ℕ → ℂ) : 0 ≤ hbClassVar q I a := by
  unfold hbClassVar
  split
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

private def modPairs (E : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((auxModuli E) ×ˢ S).filter (fun p => p.2.Coprime p.1)

private def product (p : ℕ × ℕ) := p.2 * p.1

private theorem sum_aux_window (E : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e), f (q*e)) =
      ∑ p ∈ modPairs E S, f (product p) := by
  simp [modPairs, product, sum_filter, sum_product]

private theorem product_fiber_card {P : Finset (ℕ × ℕ)} {m : ℕ} (hm : 0 < m) :
    ((P.filter (fun p => product p = m)).card : ℝ) ≤ m.divisors.card := by
  exact_mod_cast (show (P.filter (fun p => product p = m)).card ≤ m.divisors.card from by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2, by simpa only [product, Nat.mul_comm] using
        (mem_filter.mp hp).2.symm⟩, hm.ne'⟩
    · intro p hp p' hp' he
      have h₁ := (mem_filter.mp hp).2
      have h₂ := (mem_filter.mp hp').2
      have hp₀ : 0 < p.1 := by
        by_contra! hn
        have hz : p.1 = 0 := Nat.eq_zero_of_le_zero hn
        simp [product,hz,hm.ne'.symm] at h₁
      apply Prod.ext he
      apply Nat.eq_of_mul_eq_mul_right hp₀
      change product p = p'.2*p.1
      rw [h₁,he,← h₂]
      rfl)

private theorem product_variance_le {P : Finset (ℕ × ℕ)}
    (hP : ∀ p ∈ P, 0 < product p) (I : Finset ℕ) (a : ℕ → ℂ) :
    (∑ p ∈ P, hbClassVar (product p) I a) ≤
      ∑ m ∈ P.image product, (m.divisors.card : ℝ) * hbClassVar m I a := by
  rw [← sum_fiberwise_of_maps_to' (s := P) (t := P.image product)
    (fun p hp => mem_image_of_mem product hp) (fun m => hbClassVar m I a)]
  apply sum_le_sum
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (product_fiber_card (hP p hp)) (hbClassVar_nonneg _ _ _)

 
theorem sum_aux_variance {H N E Q A : ℕ} {η : ℝ} {a : ℕ → ℂ}
    (hE : 0 < E) (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q ≤ 2*q ∧ q ≤ 3*Q)
    (hgeom : (Q:ℝ)*E*(H:ℝ)^η ≤ N)
    (hBDH : R4BDHAt H N 12 1 A η a)
    {t : ℕ} (ht : 0 < t) (htH : t ≤ H) :
    (∑ e ∈ auxModuli E, ∑ q ∈ S.filter (fun q => q.Coprime e),
      hbClassVar (q*e) (Ioc N (2*N)) (hbMasked t a)) ≤ (N:ℝ)^2/Real.log H^A := by
  let Y := ((Q+1)/2)*E
  let P := modPairs E S
  have hY : 0 < Y := by unfold Y; exact Nat.mul_pos (by omega) hE
  have hYQ : Y ≤ Q*E := Nat.mul_le_mul_right E (by omega)
  have hYgeom : (Y:ℝ)*(H:ℝ)^η ≤ N := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ (H:ℝ)^η)).trans hgeom
    exact_mod_cast hYQ
  have hP (p : ℕ × ℕ) (hp : p ∈ P) : Y ≤ product p ∧ product p ≤ 12*Y := by
    obtain ⟨he, hq⟩ := mem_product.mp (mem_filter.mp hp).1
    have hq' := hS p.2 hq
    have ⟨he₁,he₂⟩ := auxModuli_mem he
    have h₁ : (Q+1)/2 ≤ p.2 := by have := hq'.1; omega
    have h₂ : p.2 ≤ 3*Q := hq'.2
    refine ⟨Nat.mul_le_mul h₁ he₁, ?_⟩
    calc
      _ ≤ (3*Q)*(2*E) := Nat.mul_le_mul h₂ he₂
      _ = 6*(Q*E) := by ring
      _ ≤ 6*((2*((Q+1)/2))*E) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right E (by omega))
      _ = _ := by unfold Y; ring
  rw [sum_aux_window E S (fun m => hbClassVar m (Ioc N (2*N)) (hbMasked t a))]
  refine (product_variance_le (fun p hp => hY.trans_le (hP p hp).1) _ _).trans ?_
  have hh := hBDH Y t hY hYgeom ht htH (P.image product) (by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact hP p hp)
  simpa only [pow_one] using hh

 
theorem aux_card_log {α : ℝ} (hα : 0 < α) :
    ∀ᶠ H : ℕ in atTop, ∀ E : ℕ, E = 1 ∨ (H:ℝ)^α ≤ E →
      E ≤ H → (E:ℝ)/4 ≤ ((auxModuli E).card:ℝ)*Real.log H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨E₀,h₀⟩ := eventually_atTop.mp abl_eventually_auxiliaryPrimes_card
  filter_upwards [ht.eventually ((tendsto_rpow_atTop hα).eventually_ge_atTop (max (2:ℕ) E₀ : ℕ)),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with H hH hlog E he hEH
  change 1 ≤ Real.log (H:ℝ) at hlog
  rcases he with rfl | he
  · simp [auxModuli]
    linarith
  have hE₂ : 2 ≤ E := (le_max_left _ _).trans (by exact_mod_cast hH.trans he)
  have hEE : E₀ ≤ E := (le_max_right _ _).trans (by exact_mod_cast hH.trans he)
  have hCard := h₀ E hEE
  have hlogE : 0 < Real.log E := Real.log_pos (by exact_mod_cast (show 1 < E by omega))
  have hLog : Real.log (E:ℝ) ≤ Real.log (H:ℝ) :=
    Real.log_le_log (by positivity : (0:ℝ) < E) (by exact_mod_cast hEH : (E:ℝ) ≤ H)
  have hCard' : (E:ℝ) ≤ ((ablAuxiliaryPrimes E).card:ℝ)*(4*Real.log E) :=
    (div_le_iff₀ (by positivity)).mp hCard
  have hmul := mul_le_mul_of_nonneg_left hLog (show 0 ≤ ((ablAuxiliaryPrimes E).card:ℝ) by positivity)
  unfold auxModuli
  rw [ite_eq_right (by omega : E ≠ 1)]
  linarith only [hCard',hmul]

end DistributionSieve.BD
end

end SourceBDAux

section SourceBDKernel

noncomputable section
open Finset Goldbach.Dyadic2k.HighModulus

namespace DistributionSieve.BD

private theorem pair_same_class (A : Finset ℕ) {e : ℕ} (he : 0 < e) (a : ℕ → ℂ) :
    (∑ v ∈ range e, (∑ x ∈ A.filter (fun x => x % e=v), a x) *
      star (∑ y ∈ A.filter (fun y => y % e=v), a y)) =
    ∑ x ∈ A, ∑ y ∈ A, if x % e=y % e then a x * star (a y) else 0 := by
  simp only [sum_filter, star_sum, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm (s := range e) (t := A)
    (f := fun v y => ∑ x ∈ A, (if x % e=v then a x else 0)*star (if y % e=v then a y else 0))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := range e) (t := A)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x % e)]
  · by_cases h : x % e=y % e
    · simp [h]
    · simp [h, Ne.symm h]
  · intro v hv hne
    have h : x % e ≠ v := Ne.symm hne
    simp [h]
  · intro h
    exact (h (mem_range.mpr (Nat.mod_lt x he))).elim

 
theorem zeroPair_sub {m e : ℕ} (hm : 0 < m) (he : 0 < e)
    (I : Finset ℕ) (a : ℕ → ℂ) :
    let A := I.filter (fun n => n.Coprime (m*e))
    let b (v : ℕ) := (∑ x ∈ A.filter (fun x => x % e=v), a x)/(m.totient:ℂ)
    r4ZeroPair m e I a =
      (∑ x ∈ A, ∑ y ∈ A, if x % e=y % e ∧ x % m=y % m then a x * star (a y) else 0) -
        ∑ v ∈ range e, (m.totient:ℂ)*(b v * star (b v)) := by
  classical
  let A := I.filter (fun n => n.Coprime (m*e))
  let s (v : ℕ) := ∑ x ∈ A.filter (fun x => x % e=v), a x
  let φ : ℂ := m.totient
  change r4ZeroPair m e I a = _ - ∑ v ∈ range e, φ*(s v/φ * star (s v/φ))
  have hφ : φ ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  have hstar : star φ = φ := by simp [φ]
  have hmass (z : ℂ) : φ*(z/φ * star (z/φ)) = (z*star z)/φ := by
    rw [star_div₀,hstar]
    field_simp
  simp_rw [hmass]
  rw [← sum_div,pair_same_class A he a]
  unfold r4ZeroPair
  change (∑ x ∈ A, ∑ y ∈ A, a x * star (a y)*r4ZeroKernel m e x y) =
    (∑ x ∈ A, ∑ y ∈ A, if x % e=y % e ∧ x % m=y % m then a x * star (a y) else 0) -
      (∑ x ∈ A, ∑ y ∈ A, if x % e=y % e then a x * star (a y) else 0)/φ
  simp only [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x % e=y % e <;> by_cases h' : x % m=y % m <;>
    simp [r4ZeroKernel,h,h',φ,div_eq_mul_inv,mul_sub]

end DistributionSieve.BD
end

end SourceBDKernel

section SourceHighDefs

noncomputable section
open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace DistributionSieve.High

def aux (E : ℕ) : Finset ℕ :=
  if E = 1 then {1} else (Ioc E (2*E)).filter Nat.Prime

def outer (Q e : ℕ) : Finset ℕ := (qWindow Q).filter (fun q => q.Coprime e)

def inner (T : Finset ℕ) (e : ℕ) : Finset ℕ := T.filter (fun t => t.Coprime e)

def row (N e v : ℕ) : Finset ℕ :=
  (Ioc N (2*N)).filter (fun n => n.Coprime e ∧ n % e = v)

def link (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e i : ℕ) : ℂ :=
  ∑ t ∈ inner T e, β t / (t:ℂ) * (if i.Coprime t then (F i:ℂ) else 0)

def count (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v m : ℕ) : ℂ :=
  ∑ i ∈ row N e v, ∑ t ∈ inner T e,
    if q*t ∣ m*i+2 then (F i:ℂ)*β t else 0

def expected (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v : ℕ) : ℂ :=
  (∑ i ∈ (row N e v).filter (fun i => i.Coprime q), link T β F e i) / (q.totient:ℂ)

def center (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q v m : ℕ) : ℂ :=
  if m.Coprime q then expected N T β F e q v else 0

def smooth (M Q e : ℕ) (f g : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ∑ v ∈ range e,
    ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) * (f q v m * conj (g q v m))

def mean (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ∑ v ∈ range e,
    ((M:ℂ) / q * bumpHat 0) * (q.totient:ℂ) *
      (expected N T β F e q v * conj (expected N T β F e q v))

def fullZero (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ((M:ℂ) / q * bumpHat 0) *
    ∑ i ∈ (Ioc N (2*N)).filter (fun n => n.Coprime (q*e)),
    ∑ j ∈ (Ioc N (2*N)).filter (fun n => n.Coprime (q*e)),
      if i % e = j % e ∧ i % q = j % q then
        link T β F e i * conj (link T β F e j) else 0

def pairCount (M q t u i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => q*t ∣ m*i+2 ∧ q*u ∣ m*j+2),
    bumpC ((m:ℝ)/M)

def weightedPairs (N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) *
    ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      if i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j then
        (F i:ℂ)*(F j:ℂ)*∑ t ∈ inner T e, ∑ u ∈ inner T e,
          if modCond i j t u then β t * conj (β u) * g q t u i j else 0
      else 0

end DistributionSieve.High
end

end SourceHighDefs

section SourceZeroDefs

noncomputable section
open Finset Real TwinSwitch.Disp

namespace DistributionSieve.High

def RoughAt (w : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p:ℝ)

structure ShortWeight (H N K : ℕ) (F : ℕ → ℝ) : Prop where
  size : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H * (i.divisors.card:ℝ))^4
  rough : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → RoughAt (log H ^ K) i

structure ColumnWeight (H R S B : ℕ) (u : ℝ) (β : ℕ → ℂ) : Prop where
  size : ∀ t ∈ bulkT R S, ‖β t‖ ≤ (t.divisors.card:ℝ)^B
  rough : ∀ t ∈ bulkT R S, β t ≠ 0 → RoughAt ((H:ℝ)^u) t

theorem divisor_moment (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Icc 1 n, (i.divisors.card:ℝ)^k ≤ (n:ℝ) * (1 + log n)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ExceptionalModuli.sum_divisors_pow_div_le k n hn) (Nat.cast_nonneg n))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mem_Icc.mp hi
  have hip : (0:ℝ) < i := Nat.cast_pos.mpr h.1
  rw [← mul_div_assoc,le_div_iff₀ hip,mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2) (by positivity)

end DistributionSieve.High
end

end SourceZeroDefs

section SourceZeroCard

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical
namespace DistributionSieve.High

theorem residue_row_card {J : Finset ℕ} {i d n : ℕ}
    (hs : ∀ j ∈ J, j ≤ n ∧ j ≡ i [MOD d]) :
    (J.card:ℝ) ≤ (n:ℝ)/d + 1 := by
  have h : J.card ≤ n/d+1 := by
    rw [← card_range (n/d+1)]
    refine card_le_card_of_injOn (fun j => j / d) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs j hj).1))
    · intro j hj k hk hdiv
      have hm : j % d = k % d := (hs j hj).2.trans (hs k hk).2.symm
      change j/d = k/d at hdiv
      simpa only [hdiv,hm,Nat.mod_add_div] using (Nat.mod_add_div j d).symm
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

theorem rough_row_card {J : Finset ℕ} {i d n a : ℕ} {w : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hw : 0 < w)
    (hs : ∀ j ∈ J, 1 ≤ j ∧ j ≤ n ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ w ≤ (p:ℝ) ∧ j ≡ i [MOD d*p]) :
    (J.card:ℝ) ≤ (a.divisors.card:ℝ) * ((n:ℝ)/(d*w)+1) := by
  let P := a.divisors.filter (fun p : ℕ => w ≤ (p:ℝ))
  let S (p : ℕ) := J.filter (fun j => j ≡ i [MOD d*p])
  have hsub : J ⊆ P.biUnion S := by
    intro j hj
    obtain ⟨p,_,hp,hw',h⟩ := (hs j hj).2.2
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp,ha.ne'⟩,hw'⟩,
      mem_filter.mpr ⟨hj,h⟩⟩
  have hp (p : ℕ) (h : p ∈ P) : ((S p).card:ℝ) ≤ (n:ℝ)/(d*w)+1 := by
    refine (residue_row_card (i := i) (d := d*p) (n := n) (J := S p)
      (fun j hj => ⟨(hs j (mem_filter.mp hj).1).2.1,(mem_filter.mp hj).2⟩)).trans ?_
    rw [Nat.cast_mul]
    exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (mem_filter.mp h).2 (by positivity))) _
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hp).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

end DistributionSieve.High
end

end SourceZeroCard

section SourceZeroRow

noncomputable section
open Finset Real
open scoped Classical
namespace DistributionSieve.High.Zero

def related (d : ℕ) (bad : Bool) (i j : ℕ) : Prop :=
  i.Coprime d ∧ j.Coprime d ∧ i ≡ j [MOD d] ∧ (bad = true → ¬i.Coprime j)

def rowMass (I : Finset ℕ) (f : ℕ → ℝ) (d : ℕ) (bad : Bool) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, if related d bad i j then f i * f j else 0

def energy (I : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, f i ^ 2 * (i.divisors.card:ℝ)

theorem related_symm {d i j : ℕ} {bad : Bool} (h : related d bad i j) : related d bad j i :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun hb hc => h.2.2.2 hb hc.symm⟩

theorem rowMass_nonneg {I : Finset ℕ} {f : ℕ → ℝ} (d : ℕ) (bad : Bool)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ rowMass I f d bad :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg (mul_nonneg (hf _) (hf _)) le_rfl

theorem mass_bound {I : Finset ℕ} {f : ℕ → ℝ} {d : ℕ} {bad : Bool} {C : ℝ}
    (h : ∀ i ∈ I, f i ≠ 0 →
      ((I.filter (related d bad i)).card:ℝ) ≤ (i.divisors.card:ℝ) * C) :
    rowMass I f d bad ≤ energy I f * C := by
  let cost (i j : ℕ) := if related d bad i j then f i ^ 2 else 0
  have hcost : (∑ i ∈ I, ∑ j ∈ I, cost i j) ≤ energy I f * C := by
    rw [energy,sum_mul]
    refine sum_le_sum fun i hi => ?_
    simp only [cost,← sum_filter,sum_const,nsmul_eq_mul]
    by_cases hfi : f i = 0
    · simp [hfi]
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i hi hfi) (sq_nonneg _)
  have hpoint (i j : ℕ) : 2 * (if related d bad i j then f i * f j else 0) ≤
      cost i j + cost j i := by
    by_cases ht : related d bad i j
    · simp only [cost,ite_eq_left ht,ite_eq_left (related_symm ht)]
      nlinarith only [sq_nonneg (f i - f j)]
    · simp [cost,ht,show ¬related d bad j i from fun h => ht (related_symm h)]
  have hsum := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) fun j _ => hpoint i j
  simp only [← mul_sum,sum_add_distrib] at hsum
  have hswap : (∑ i ∈ I, ∑ j ∈ I, cost j i) = ∑ i ∈ I, ∑ j ∈ I, cost i j := sum_comm
  rw [hswap] at hsum
  unfold rowMass
  linarith only [hsum,hcost]

theorem tau_ge_one {i : ℕ} (hi : 0 < i) : (1:ℝ) ≤ i.divisors.card := by
  exact_mod_cast (show 1 ≤ i.divisors.card from
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hi.ne'⟩⟩)

theorem mass_all {I : Finset ℕ} {f : ℕ → ℝ} {d n : ℕ}
    (hd : 0 < d) (hdn : d ≤ n) (hs : ∀ i ∈ I, 0 < i ∧ i ≤ n) :
    rowMass I f d false ≤ energy I f * (2*n/d) := by
  apply mass_bound
  intro i hi _
  have h := residue_row_card (i := i) (d := d) (n := n)
    (J := I.filter (related d false i)) fun j hj =>
      ⟨(hs j (mem_filter.mp hj).1).2,(mem_filter.mp hj).2.2.2.1.symm⟩
  refine h.trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) (tau_ge_one (hs i hi).1)))
  have h₁ := (one_le_div (Nat.cast_pos.mpr hd : 0 < (d:ℝ))).mpr (Nat.cast_le.mpr hdn)
  rw [mul_div_assoc]
  linarith only [h₁]

theorem rough_bad {d i j : ℕ} {w : ℝ} (hr : related d true i j) (hi : RoughAt w i) :
    ∃ p : ℕ, p.Prime ∧ p ∣ i ∧ w ≤ (p:ℝ) ∧ j ≡ i [MOD d*p] := by
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd (show i.gcd j ≠ 1 from hr.2.2.2 rfl)
  have hpi := hg.trans (Nat.gcd_dvd_left i j)
  have hpj := hg.trans (Nat.gcd_dvd_right i j)
  have hc := hr.1.symm.of_dvd_right hpi
  exact ⟨p,hp,hpi,hi p hp hpi,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨hr.2.2.1.symm,(Nat.modEq_zero_iff_dvd.mpr hpj).trans
      (Nat.modEq_zero_iff_dvd.mpr hpi).symm⟩⟩

theorem mass_bad {I : Finset ℕ} {f : ℕ → ℝ} {d n : ℕ} {w : ℝ}
    (hd : 0 < d) (hw : 0 < w) (hdn : (d:ℝ)*w ≤ n ∨ d = 1)
    (hs : ∀ i ∈ I, 0 < i ∧ i ≤ n)
    (hf : ∀ i ∈ I, f i ≠ 0 → RoughAt w i) :
    rowMass I f d true ≤ energy I f * (2*n/(d*w)) := by
  apply mass_bound
  intro i hi hfi
  let J := I.filter (related d true i)
  have h' (j : ℕ) (hj : j ∈ J) :=
    rough_bad (mem_filter.mp hj).2 (hf i hi hfi)
  by_cases hJ : J.Nonempty
  · have hw' : (d:ℝ)*w ≤ n := by
      rcases hdn with h|rfl
      · exact h
      obtain ⟨j,hj⟩ := hJ
      obtain ⟨p,_,hp,hpw,_⟩ := h' j hj
      rw [Nat.cast_one,one_mul]
      exact hpw.trans (Nat.cast_le.mpr ((Nat.le_of_dvd (hs i hi).1 hp).trans (hs i hi).2))
    have h := rough_row_card (i := i) (d := d) (n := n) (J := J) (hs i hi).1 hd hw
      (fun j hj => ⟨(hs j (mem_filter.mp hj).1).1,(hs j (mem_filter.mp hj).1).2,h' j hj⟩)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h₁ := (one_le_div (by positivity : 0 < (d:ℝ)*w)).mpr hw'
    rw [mul_div_assoc]
    linarith only [h₁]
  · change (J.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hJ,card_empty,Nat.cast_zero]
    positivity

end DistributionSieve.High.Zero
end

end SourceZeroRow

section SourceZeroExpand

noncomputable section
open Finset Real TwinSwitch.Disp TwinSwitch.ETwo SwitchSqrt
open scoped Classical ComplexConjugate
namespace DistributionSieve.High.Zero

def coeff (M q : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (i j t u : ℕ) : ℂ :=
  (F i:ℂ) * (F j:ℂ) * (β t * conj (β u) * jointZero M q t u)

def atom (trim : Bool) (M q e : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (i j t u : ℕ) : ℂ :=
  if related (q*e) false i j ∧ i.Coprime t ∧ j.Coprime u ∧
      (trim = true → i.Coprime j ∧ t.Coprime u) then coeff M q β F i j t u else 0

def block (trim : Bool) (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (e q : ℕ) : ℂ :=
  bumpC ((q:ℝ)/Q) * ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
    ∑ t ∈ inner T e, ∑ u ∈ inner T e, atom trim M q e β F i j t u

theorem if_sum (P : Prop) [Decidable P] (I : Finset ℕ) (f : ℕ → ℂ) :
    (if P then ∑ i ∈ I, f i else 0) = ∑ i ∈ I, if P then f i else 0 := by
  by_cases h : P <;> simp [h]

theorem rel_iff {i j q e : ℕ} (hc : q.Coprime e) :
    related (q*e) false i j ↔
      i.Coprime (q*e) ∧ j.Coprime (q*e) ∧ i % e = j % e ∧ i % q = j % q := by
  simp only [related,← Nat.modEq_and_modEq_iff_modEq_mul hc,
    Bool.false_eq_true, false_implies, and_true]
  simp only [Nat.ModEq]
  tauto

theorem full_expand (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) :
    fullZero M N Q T β F e = ∑ q ∈ outer Q e, block false M N Q T β F e q := by
  apply sum_congr rfl
  intro q hq
  have hc := (mem_filter.mp hq).2
  rw [block,mul_assoc]
  apply congrArg (_ * ·)
  simp only [sum_filter,link,map_sum,sum_mul]
  simp only [mul_sum,if_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ =>
    sum_congr rfl fun u _ => ?_
  simp only [atom,rel_iff hc,Bool.false_eq_true,false_implies,and_true]
  have hc' : (M:ℂ)/q * bumpHat 0 *
      (β t / (t:ℂ) * (F i:ℂ) * conj (β u / (u:ℂ) * (F j:ℂ))) = coeff M q β F i j t u := by
    simp [coeff,jointZero]
    ring
  simp only [ite_and,mul_ite,mul_zero]
  simp only [apply_ite (starRingEnd ℂ),map_zero,ite_mul,zero_mul]
  simp only [mul_ite,mul_zero,hc']

theorem coprime_mod {i j q : ℕ} (hij : i.Coprime j) (h : i ≡ j [MOD q]) :
    i.Coprime q := by
  have ha := Nat.gcd_dvd_left i q
  have hb : i.gcd q ∣ j := h.gcd_eq.symm ▸ Nat.gcd_dvd_left j q
  exact Nat.dvd_one.mp (hij.gcd_eq_one ▸ Nat.dvd_gcd ha hb : i.gcd q ∣ 1)

theorem good_iff {i j q e : ℕ} (hc : q.Coprime e) (hi : 1 < i) :
    i.Coprime e ∧ j.Coprime e ∧ i % e = j % e ∧ pairCond q i j ↔
      related (q*e) false i j ∧ i.Coprime j := by
  rw [rel_iff hc]
  constructor
  · rintro ⟨h₁,h₂,h₃,_,hij,hq⟩
    have hq' : i ≡ j [MOD q] := hq
    exact ⟨⟨Nat.coprime_mul_iff_right.mpr ⟨coprime_mod hij hq',h₁⟩,
      Nat.coprime_mul_iff_right.mpr ⟨coprime_mod hij.symm hq'.symm,h₂⟩,h₃,hq⟩,hij⟩
  · rintro ⟨⟨h₁,h₂,h₃,hq⟩,hij⟩
    refine ⟨(Nat.coprime_mul_iff_right.mp h₁).2,(Nat.coprime_mul_iff_right.mp h₂).2,
      h₃,?_,hij,hq⟩
    intro he
    subst j
    have := hij.gcd_eq_one
    rw [Nat.gcd_self] at this
    omega

theorem weighted_expand {N : ℕ} (hN : 0 < N) (M Q R S : ℕ)
    (β : ℕ → ℂ) (F : ℕ → ℝ) (e : ℕ) :
    weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u) =
      ∑ q ∈ outer Q e, block true M N Q (bulkT R S) β F e q := by
  apply sum_congr rfl
  intro q hq
  rw [block]
  apply congrArg (_ * ·)
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' : 1 < i := lt_of_le_of_lt hN (mem_Ioc.mp hi).1
  simp only [good_iff (j := j) (mem_filter.mp hq).2 hi']
  simp only [mul_sum,if_sum]
  refine sum_congr rfl fun t ht => sum_congr rfl fun u hu => ?_
  have ht' := (mem_filter.mp (mem_filter.mp ht).1).2
  have hu' := (mem_filter.mp (mem_filter.mp hu).1).2
  simp only [atom,coeff,modCond,ht',hu',true_and,true_implies,mul_ite,mul_zero]
  split_ifs <;> first | rfl | tauto

end DistributionSieve.High.Zero
end

end SourceZeroExpand

section SourceZeroEnergy

noncomputable section
open Finset Real TwinSwitch.Disp
open scoped Classical
namespace DistributionSieve.High.Zero

def logCost (B : ℕ) := 2*(2^(2*B+1))
def shortCost := 8 + logCost 4

def left (F : ℕ → ℝ) (i : ℕ) := |F i|
def right (β : ℕ → ℂ) (t : ℕ) := ‖β t‖ / (t:ℝ)

theorem left_nonneg (F : ℕ → ℝ) (i : ℕ) : 0 ≤ left F i := abs_nonneg _
theorem right_nonneg (β : ℕ → ℂ) (t : ℕ) : 0 ≤ right β t := by
  unfold right
  positivity

theorem small_log {H n : ℕ} (hH : 0 < H) (hl : 5 ≤ log H)
    (hn : 0 < n) (hn' : n ≤ 4*(H*H)) : 1 + log n ≤ log H ^ 2 := by
  have h := log_le_log (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) (Nat.cast_le.mpr hn')
  push_cast at h
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity)] at h
  nlinarith only [h,hl,log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))]

theorem energy_estimate {H n : ℕ} {I : Finset ℕ} {f : ℕ → ℝ} (B : ℕ) (C : ℝ)
    (hH : 0 < H) (hl : 5 ≤ log H)
    (hn : 0 < n) (hn' : n ≤ 4*(H*H)) (hs : I ⊆ Icc 1 n)
    (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ C * (i.divisors.card:ℝ)^B) :
    energy I f ≤ C^2 * ((n:ℝ) * log H ^ logCost B) := by
  have hlog := log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)
  have h := (divisor_moment (2*B+1) hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (small_log hH hl hn hn') _)
      (Nat.cast_nonneg n))
  rw [← pow_mul] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg C))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hf i hi).1 (hf i hi).2 2) (by positivity : (0:ℝ) ≤ i.divisors.card)).trans_eq ?_
  rw [mul_pow,← pow_mul,mul_assoc,← pow_succ,mul_comm B 2]

theorem left_energy {H N K : ℕ} {F : ℕ → ℝ} (hH : 0 < H) (hl : 5 ≤ log H)
    (hN : 0 < N) (hN' : N ≤ H) (hf : ShortWeight H N K F) :
    energy (Ioc N (2*N)) (left F) ≤ 2*N * log H ^ shortCost := by
  have hs : Ioc N (2*N) ⊆ Icc 1 (2*N) :=
    fun i hi => mem_Icc.mpr ⟨le_trans (by omega : 1 ≤ N) (mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  have h := energy_estimate (f := left F) 4 (log H ^ 4) hH hl (by omega : 0 < 2*N)
    (by nlinarith) hs (fun i hi => ⟨left_nonneg _ _,by rw [← mul_pow]; exact hf.size i hi⟩)
  refine h.trans_eq ?_
  rw [shortCost,pow_add]
  push_cast
  ring

theorem right_energy {H R S B : ℕ} {u : ℝ} {β : ℕ → ℂ} (hH : 0 < H) (hl : 5 ≤ log H)
    (hT : 0 < R*S) (hT' : R*S ≤ H*H) (hb : ColumnWeight H R S B u β) (e : ℕ) :
    energy (inner (bulkT R S) e) (right β) ≤ 4 * log H ^ logCost B / (R*S:ℕ) := by
  have hs (t : ℕ) (ht : t ∈ inner (bulkT R S) e) :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp ht).1).1
  have h := energy_estimate (I := inner (bulkT R S) e) (f := right β) B (1 / (R*S:ℕ):ℝ)
    hH hl (by omega : 0 < 4*(R*S)) (by omega)
    (fun t ht => mem_Icc.mpr ⟨hT.trans_le (hs t ht).1,(hs t ht).2⟩)
    (fun t ht => ⟨right_nonneg _ _,by
      rw [one_div,inv_mul_eq_div]
      exact div_le_div₀ (by positivity) (hb.size t (mem_filter.mp ht).1)
        (Nat.cast_pos.mpr hT) (Nat.cast_le.mpr (hs t ht).1)⟩)
  refine h.trans_eq ?_
  rw [Nat.cast_mul (m := 4),Nat.cast_ofNat]
  have ht : (0:ℝ) < (R*S:ℕ) := Nat.cast_pos.mpr hT
  field_simp

end DistributionSieve.High.Zero
end

end SourceZeroEnergy

section SourceZeroBound

noncomputable section
open Finset Real TwinSwitch.Disp TwinSwitch.ETwo SwitchSqrt
open scoped Classical ComplexConjugate
namespace DistributionSieve.High.Zero

theorem coeff_bound (M q : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (i j t u : ℕ) :
    ‖coeff M q β F i j t u‖ ≤ 2*M/q *
      (left F i * left F j * (right β t * right β u)) := by
  obtain ⟨c,h₁,h₂,h⟩ := bumpHat_zero_real
  have hb : ‖bumpHat 0‖ ≤ 2 := by
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)]
    exact h₂
  simp only [coeff,jointZero,norm_mul,norm_div,Complex.norm_conj,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,left,right]
  rw [← mul_assoc _ _ ‖bumpHat 0‖,← mul_assoc _ _ ‖bumpHat 0‖]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  ring

def pair (f : ℕ → ℝ) (d : ℕ) (bad : Bool) (i j : ℕ) : ℝ :=
  if related d bad i j then f i * f j else 0

theorem pair_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (d : ℕ) (bad : Bool) (i j : ℕ) :
    0 ≤ pair f d bad i j :=
  ite_nonneg (mul_nonneg (hf i) (hf j)) le_rfl

theorem atom_bound (M q e : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (i j t u : ℕ) :
    ‖atom false M q e β F i j t u - atom true M q e β F i j t u‖ ≤
      2*M/q * (pair (left F) (q*e) true i j * pair (right β) 1 false t u +
        pair (left F) (q*e) false i j * pair (right β) 1 true t u) := by
  have h₁ := pair_nonneg (left_nonneg F) (q*e) true i j
  have h₂ := pair_nonneg (right_nonneg β) 1 false t u
  have h₃ := pair_nonneg (left_nonneg F) (q*e) false i j
  have h₄ := pair_nonneg (right_nonneg β) 1 true t u
  have htu : related 1 false t u := by simp [related,Nat.ModEq,Nat.mod_one]
  by_cases h : related (q*e) false i j ∧ i.Coprime t ∧ j.Coprime u
  · by_cases hg : i.Coprime j ∧ t.Coprime u
    · have h₅ : atom false M q e β F i j t u = atom true M q e β F i j t u := by
        have h' (b : Bool) : atom b M q e β F i j t u = coeff M q β F i j t u :=
          ite_eq_left ⟨h.1,h.2.1,h.2.2,fun _ => hg⟩
        rw [h',h']
      rw [h₅,sub_self,norm_zero]
      positivity
    have hfalse : atom false M q e β F i j t u = coeff M q β F i j t u :=
      ite_eq_left ⟨h.1,h.2.1,h.2.2,by simp⟩
    have htrue : atom true M q e β F i j t u = 0 :=
      ite_eq_right fun h' => hg (h'.2.2.2 rfl)
    rw [hfalse,htrue,sub_zero]
    refine (coeff_bound M q β F i j t u).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases not_and_or.mp hg with hij | ht
    · have hb : related (q*e) true i j := ⟨h.1.1,h.1.2.1,h.1.2.2.1,fun _ => hij⟩
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg h₃ h₄))
      rw [pair,pair,ite_eq_left hb,ite_eq_left htu]
    · have hb : related 1 true t u := ⟨htu.1,htu.2.1,htu.2.2.1,fun _ => ht⟩
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg h₁ h₂))
      rw [pair,pair,ite_eq_left h.1,ite_eq_left hb]
  · have hz (b : Bool) : atom b M q e β F i j t u = 0 :=
      ite_eq_right fun h' => h ⟨h'.1,h'.2.1,h'.2.2.1⟩
    rw [hz,hz,sub_self,norm_zero]
    positivity

theorem block_bound (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (e q : ℕ) :
    ‖block false M N Q T β F e q - block true M N Q T β F e q‖ ≤
    2*M/q * (rowMass (Ioc N (2*N)) (left F) (q*e) true * rowMass (inner T e) (right β) 1 false +
      rowMass (Ioc N (2*N)) (left F) (q*e) false * rowMass (inner T e) (right β) 1 true) := by
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  rw [block,block,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  simp only [← sum_sub_distrib,rowMass,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  exact atom_bound M q e β F i j t u

end DistributionSieve.High.Zero
end

end SourceZeroBound

end PsLibPSieve034Scope

section PsLibPBase001Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base001
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of FrequencyDefs.
noncomputable section
open Finset TwinSwitch.ETwo DistributionSwitch
open scoped Classical ComplexConjugate

namespace Pascal

def shiftInner (a₀ S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (f b c : ℕ) : ℂ :=
  if Odd b ∧ Odd c ∧ b.Coprime c then
    ∑ s ∈ Icc S (2*S), if s.Coprime c then
      v s * ∑ h ∈ freq, g h * phaseInv (b*s) c ((a₀:ℤ)*h*f)
    else 0
  else 0

def shiftFour (a₀ N Q R S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) : ℝ :=
  ∑ k ∈ DistributionSwitch.DispLabel.keyWindow N Q R S,
    ‖shiftInner a₀ S freq v g k.1 k.2.1 k.2.2‖^2

end Pascal
end

end PsLibPBase001Scope

section PsLibPBase003Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base003
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of Scales.
open Filter Real TwinSwitch.Disp DistributionSwitch

namespace Pascal
noncomputable section

structure Scales (η : ℝ) (P X M N Q R S : ℕ) : Prop where
  Mpos : 0 < M
  Npos : 0 < N
  Qpos : 0 < Q
  Rpos : 0 < R
  Spos : 0 < S
  lower : (X:ℝ)^(59/1000:ℝ) ≤ N
  upper : (N:ℝ) ≤ (X:ℝ)^(3/8:ℝ)
  product : M*N ≤ X
  close : (X:ℝ)/log X^P ≤ (M:ℝ)*N
  Qle : (Q:ℝ) ≤ (X:ℝ)^(log (N:ℝ)/log (X:ℝ)-η/4)
  Rle : (R:ℝ) ≤ (X:ℝ)^(3/8-log (N:ℝ)/log (X:ℝ))
  Sle : (S:ℝ) ≤ (X:ℝ)^(1/4-η/2)
  high : (X:ℝ)^(1/2-η/10^8) ≤ ((8*Q*R*S:ℕ):ℝ)
  bulk : 4*(R*S) ≤ X

def ShiftPower (a P : ℕ) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {M N Q R S L : ℕ}, Scales η P X M N Q R S →
      1 ≤ L → (L:ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ (σ : ℕ → ℂ) (D ω : ℝ), 0 ≤ D →
      (∀ s ∈ Finset.Icc S (2*S), σ s ≠ 0 → Odd s) →
      (∀ s ∈ Finset.Icc S (2*S), ‖σ s‖ ≤ D) →
      |ω| *(L:ℝ) ≤ 12*dispY X (η/100) →
      shiftFour a N Q R S (positiveFreq L) σ (positiveFreqWeight L ω) ≤
        C*D^2*(N:ℝ)^2*R^2*S^3*(X:ℝ)^(-((η/100)/10))

end
end Pascal

end PsLibPBase003Scope

section PsLibPBase023Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base023
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of LiftGeometry, Frequency, ShiftPower, Defs.
section SourceLiftGeometry

open Filter Real TwinSwitch.Disp DistributionSwitch
noncomputable section
namespace Pascal
namespace Lift

variable {a P X M N Q R S : ℕ} {η : ℝ}

structure Ready (a P : ℕ) (η : ℝ) (X : ℕ) : Prop where
  large : 1 < X
  extra : 16*(a:ℝ) ≤ (X:ℝ)^(η/10^6)
  gain : 2*(a:ℝ)*log X^P ≤ (X:ℝ)^(η/1000)

theorem ready (a P : ℕ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, Ready a P η X := by
  have ha := (tendsto_rpow_atTop (show 0 < η/10^6 by positivity)).eventually_ge_atTop (16*(a:ℝ))
  have hp := ((isLittleO_log_rpow_rpow_atTop (P:ℝ) (show 0 < η/1000 by positivity)).const_mul_left
    (2*(a:ℝ))).eventuallyLE
  filter_upwards [eventually_gt_atTop 1,tendsto_natCast_atTop_atTop.eventually ha,
    tendsto_natCast_atTop_atTop.eventually hp] with X hx he hg
  refine ⟨hx,he,?_⟩
  have hlog : 0 ≤ log (X:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hx.le)
  simpa only [Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 2*(a:ℝ) * log X^P by positivity),
    abs_of_nonneg (show 0 ≤ (X:ℝ)^(η/1000) by positivity)] using hg

lemma quot_ge {y z : ℕ} (hz : 0 < z) (h : z ≤ y) :
    (y:ℝ) ≤ 2*(z:ℝ)*((y/z:ℕ):ℝ) := by
  have h₁ := Nat.mod_lt y hz
  have h₂ := Nat.div_add_mod y z
  have h₃ : z ≤ z * (y/z) := Nat.le_mul_of_pos_right _ (Nat.div_pos h hz)
  have : y ≤ 2*z*(y/z) := by rw [mul_assoc]; omega
  exact_mod_cast this

lemma short_length (b : Scales η P X M N Q R S) (hx : 1 < X) :
    (X:ℝ)^(59/1000:ℝ) ≤ ((N*R:ℕ):ℝ) ∧
    ((N*R:ℕ):ℝ) ≤ (X:ℝ)^(3/8:ℝ) ∧ N*R ≤ X := by
  have hx' : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr hx.le
  have hx₀ := zero_lt_one.trans_le hx'
  have h : ((N*R:ℕ):ℝ) ≤ (X:ℝ)^(3/8:ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (N:ℝ) * (X:ℝ)^(3/8-log N/log X) := by gcongr; exact b.Rle
      _ = _ := by
        rw [rpow_sub hx₀, Rough.short_exponent hx b.Npos]
        have hn := b.Npos
        field_simp
  refine ⟨b.lower.trans (by exact_mod_cast Nat.le_mul_of_pos_right N b.Rpos),h,?_⟩
  have hz : (X:ℝ)^(3/8:ℝ) ≤ (X:ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (3/8:ℝ) ≤ 1))
  exact_mod_cast h.trans hz

lemma liftedQ (b : Scales η P X M N Q R S) (h : Ready a P η X)
    (ha : 1 ≤ a) (he : 0 < η) :
    a ≤ Q*R ∧ (X:ℝ)^(1/2-(η/8)/10000) ≤ 8*((Q*R/a:ℕ):ℝ)*1*S := by
  have hx : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr h.large.le
  have hx₀ := zero_lt_one.trans_le hx
  have hb := b.high
  push_cast at hb
  have ha₀ : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hs : 0 < (S:ℝ) := Nat.cast_pos.mpr b.Spos
  have hqa : (a:ℝ) ≤ (Q:ℝ)*R := by
    apply le_of_mul_le_mul_right _ (show 0 < 8*(S:ℝ) by positivity)
    calc
      _ ≤ (X:ℝ)^(η/10^6)*(X:ℝ)^(1/4-η/2) := by
        rw [← mul_assoc]
        gcongr
        · exact le_trans (by linarith : (a:ℝ)*8 ≤ 16*a) h.extra
        · exact b.Sle
      _ ≤ (X:ℝ)^(1/2-η/10^8) := by
        rw [← rpow_add hx₀]
        exact rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := hb.trans_eq (by ring)
  have hq : a ≤ Q*R := by exact_mod_cast hqa
  refine ⟨hq,?_⟩
  have hf := quot_ge ha hq
  rw [Nat.cast_mul] at hf
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a:ℝ) by positivity)
  calc
    _ ≤ (X:ℝ)^(η/10^6)*(X:ℝ)^(1/2-(η/8)/10000) :=
      mul_le_mul_of_nonneg_right ((by linarith : 2*(a:ℝ) ≤ 16*a).trans h.extra) (by positivity)
    _ ≤ (X:ℝ)^(1/2-η/10^8) := by
      rw [← rpow_add hx₀]
      exact rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ _ := hb.trans (by
      have hb' := mul_le_mul_of_nonneg_right hf hs.le
      linarith only [hb'])

lemma movedM (b : Scales η P X M N Q R S) (hx : 1 < X) :
    (R:ℝ) * ((X/(N*R):ℕ):ℝ) ≤ log X^P * M := by
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx
  have hL := log_pos hx'
  have he := (div_le_iff₀ (pow_pos hL P)).mp b.close
  have hi : (N:ℝ) * R * ((X/(N*R):ℕ):ℝ) ≤ X := by
    exact_mod_cast Nat.mul_div_le X (N*R)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr b.Npos)
  linarith only [hi,he]

lemma cap (b : Scales η P X M N Q R S) (h : Ready a P η X)
    (ha : 1 ≤ a) (he : 0 < η) :
    2*dispY X (η/100)*baseModulus Q R S/M ≤
      2*dispY X (η/8)*baseModulus (Q*R/a) 1 S / ((X/(N*R):ℕ):ℝ) := by
  have hx : 1 < (X:ℝ) := Nat.one_lt_cast.mpr h.large
  have hx₀ := zero_lt_one.trans hx
  have hM := b.Mpos
  have hM' := Nat.div_pos (short_length b h.large).2.2 (Nat.mul_pos b.Npos b.Rpos)
  have hq := quot_ge ha (liftedQ b h ha he).1
  rw [Nat.cast_mul] at hq
  have ht : dispY X (η/100) * (2*(a:ℝ)*log X^P) ≤ dispY X (η/8) := by
    unfold dispY
    apply (mul_le_mul_of_nonneg_left h.gain (Real.rpow_nonneg hx₀.le ((η/100)/100))).trans
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hm := movedM b h.large
  have hL := log_pos hx
  have hy : 0 < dispY X (η/100) := by unfold dispY; positivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold baseModulus
  push_cast
  calc
    _ = 2*dispY X (η/100)*((Q:ℝ)*R)*((R:ℝ)*((X/(N*R):ℕ):ℝ))*S^2 := by ring
    _ ≤ 2*dispY X (η/100)*(2*(a:ℝ)*((Q*R/a:ℕ):ℝ))*(log X^P * M)*S^2 := by gcongr
    _ = (dispY X (η/100)*(2*(a:ℝ)*log X^P))*(2*((Q*R/a:ℕ):ℝ)*S^2*M) := by ring
    _ ≤ dispY X (η/8)*(2*((Q*R/a:ℕ):ℝ)*S^2*M) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem regular (a : ℕ) (b : Scales η P X M N Q R S) (h : 1 < X)
    (he : 0 < η) (hu : η ≤ 1/10000) :
    ∃ t : ℝ, 1/20 ≤ t ∧ t ≤ 1 ∧
      DistributionShape.TripleShape (η/8) t (t-η/4) 0 (1/4-η/2) ∧
      (X:ℝ)^t = ((N*R:ℕ):ℝ) ∧
      ((Q*R/a:ℕ):ℝ) ≤ 2*(X:ℝ)^(t-η/4) := by
  let t := log ((N*R:ℕ):ℝ)/log X
  have hx : 1 < (X:ℝ) := Nat.one_lt_cast.mpr h
  have h₀ := zero_lt_one.trans hx
  have ht : (X:ℝ)^t = ((N*R:ℕ):ℝ) := Rough.short_exponent h (Nat.mul_pos b.Npos b.Rpos)
  obtain ⟨hl,hh,_⟩ := short_length b h
  have ht₁ : 59/1000 ≤ t := (rpow_le_rpow_left_iff hx).mp (hl.trans_eq ht.symm)
  have ht₂ : t ≤ 3/8 := (rpow_le_rpow_left_iff hx).mp (ht.trans_le hh)
  refine ⟨t,by linarith,by linarith,?_,ht,?_⟩
  · constructor <;> linarith
  · have hQ := b.Qle
    rw [rpow_sub h₀, Rough.short_exponent h b.Npos] at hQ
    rw [rpow_sub h₀,ht,Nat.cast_mul]
    calc
      _ ≤ (Q:ℝ)*R := by exact_mod_cast Nat.div_le_self (Q*R) a
      _ ≤ ((N:ℝ)/(X:ℝ)^(η/4))*R := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ _ := by rw [div_mul_eq_mul_div]; exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Lift
end Pascal
end

end SourceLiftGeometry

section SourceFrequency

noncomputable section
open Finset TwinSwitch.ETwo DistributionSwitch
open scoped Classical ComplexConjugate

namespace Pascal

private lemma shiftInner_le {a S f b c t d : ℕ} (hc : 0 < c)
    (htd : t*d = 2)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) :
    ‖shiftInner a S freq v g f b c‖^2 ≤
      ‖wFourInner S freq v g (a*f) (b*t) (c*d)‖^2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at htd
  have ht2 : t ∣ 2 := ⟨d,htd.symm⟩
  have hd2 : d ∣ 2 := ⟨t,by rw [mul_comm,htd]⟩
  rw [shiftInner]
  split
  next h =>
    obtain ⟨hb,hc',hbc⟩ := h
    have htc := (Nat.coprime_two_left.mpr hc').coprime_dvd_left ht2
    have hbd := (Nat.coprime_two_right.mpr hb).coprime_dvd_right hd2
    have hcop : t.Coprime d := by
      rcases (Nat.dvd_prime Nat.prime_two).mp ht2 with h | h
      · simp [h]
      · have : d = 1 := by rw [h] at htd; omega
        simp [this]
    have hlarge : (b*t).Coprime (c*d) :=
      (hbc.mul_right hbd).mul_left (htc.mul_right hcop)
    rw [wFourInner,ite_eq_left hlarge]
    apply le_of_eq
    refine congrArg (fun z : ℂ => ‖z‖^2) ?_
    apply sum_congr rfl
    intro s hs
    by_cases hvs : v s = 0
    · simp [hvs]
    have hsd := (Nat.coprime_two_right.mpr (hv s hs hvs)).coprime_dvd_right hd2
    by_cases hsc : s.Coprime c
    · rw [ite_eq_left hsc, ite_eq_left (hsc.mul_right hsd)]
      refine congrArg (fun z : ℂ => v s * z) ?_
      apply sum_congr rfl
      intro h _
      have hcop' : (b*s*t).Coprime (c*d) := by
        rw [mul_right_comm]
        exact hlarge.mul_left (hsc.mul_right hsd)
      rw [phaseInv_scale hc hd hcop', mul_right_comm b s t,
        show (a:ℤ)*h*f*t*d = 2*h*((a*f:ℕ):ℤ) by
          rw [mul_assoc _ (t:ℤ), ← Nat.cast_mul, htd]
          push_cast
          ring]
    · rw [ite_eq_right hsc, ite_eq_right (fun h => hsc (Nat.coprime_mul_iff_right.mp h).1)]
  next => rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity

private abbrev Triple := ℕ × ℕ × ℕ

private def liftKey (a t d : ℕ) (k : Triple) : Triple :=
  (a*k.1,k.2.1*t,k.2.2*d)

private theorem liftKey_inj {a t d : ℕ} (ha : 0 < a) (ht : 0 < t) (hd : 0 < d) :
    Function.Injective (liftKey a t d) := by
  rintro ⟨f,b,c⟩ ⟨f',b',c'⟩ he
  simp only [liftKey, Prod.mk.injEq] at he ⊢
  exact ⟨Nat.eq_of_mul_eq_mul_left ha he.1,
    Nat.eq_of_mul_eq_mul_right ht he.2.1, Nat.eq_of_mul_eq_mul_right hd he.2.2⟩

private theorem encodes_f {a f N Q R : ℕ} (ha : 0 < a) (hQ : a ≤ Q*R)
    (hf : f ∈ Icc 1 (2*N/Q)) :
    a*f ∈ Icc 1 (2*(N*R)/(Q*R/a)) := by
  obtain ⟨hf,hf'⟩ := mem_Icc.mp hf
  refine mem_Icc.mpr ⟨Nat.mul_pos ha hf, (Nat.le_div_iff_mul_le (Nat.div_pos hQ ha)).mpr ?_⟩
  calc
    a*f*(Q*R/a) = f*(Q*R/a*a) := by ring
    _ ≤ f*(Q*R) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = (f*Q)*R := by ring
    _ ≤ 2*N*R := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right Q hf').trans (Nat.div_mul_le_self _ _))
    _ = 2*(N*R) := by ring

private theorem block_le {a S t d : ℕ} (ha : 0 < a) (htd : t*d = 2) (U V : Finset Triple)
    (hpos : ∀ k ∈ U, 0 < k.2.2)
    (hUV : ∀ k ∈ U, liftKey a t d k ∈ V)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) :
    ∑ k ∈ U, ‖shiftInner a S freq v g k.1 k.2.1 k.2.2‖^2 ≤
      ∑ k ∈ V, ‖wFourInner S freq v g k.1 k.2.1 k.2.2‖^2 := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at htd
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at htd
  apply sum_le_sum_of_injOn (liftKey a t d) (liftKey_inj ha ht hd).injOn
  · intro k hk
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hk
    exact hUV k' hk'
  · exact fun k hk => shiftInner_le (hpos k hk) htd freq v g hv
  · exact fun _ _ _ => sq_nonneg _

theorem shiftFour_le {a N Q R S : ℕ} (ha : 0 < a) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S) (hQ : a ≤ Q*R)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) :
    shiftFour a N Q R S freq v g ≤
      wFour (N*R) (Q*R/a) 1 S freq v g + wFour (2*(N*R)) (Q*R/a) 1 S freq v g := by
  let p : Triple → Prop := fun k => k.2.1 ≤ 2*(N*R)
  have hp : ∀ k ∈ DispLabel.keyWindow N Q R S, 0 < k.2.2 := by
    intro k hk
    exact (Nat.mul_pos (Nat.mul_pos hN hR) hS).trans_le
      (mem_Icc.mp (mem_product.mp (mem_product.mp hk).2).2).1
  rw [shiftFour, ← sum_filter_add_sum_filter_not _ p]
  apply add_le_add
  · refine block_le (t:=2) (d:=1) ha (by decide) _ _
      (fun k hk => hp k (mem_filter.mp hk).1) ?_ freq v g hv
    rintro ⟨f,b,c⟩ hk
    simp only [p, mem_filter, DispLabel.keyWindow, mem_product] at hk
    obtain ⟨⟨hf,hb,hc⟩,hbb⟩ := hk
    simp only [liftKey, DispLabel.keyWindow, mem_product, mul_one]
    exact ⟨encodes_f ha hQ hf, mem_Icc.mpr (by obtain ⟨_,_⟩ := mem_Icc.mp hb; omega), hc⟩
  · refine block_le (t:=1) (d:=2) ha (by decide) _ _
      (fun k hk => hp k (mem_filter.mp hk).1) ?_ freq v g hv
    rintro ⟨f,b,c⟩ hk
    simp only [p, mem_filter, DispLabel.keyWindow, mem_product] at hk
    obtain ⟨⟨hf,hb,hc⟩,hbb⟩ := hk
    simp only [liftKey, DispLabel.keyWindow, mem_product, mul_one, mem_Icc]
    obtain ⟨hfl,hfu⟩ := mem_Icc.mp (encodes_f ha hQ hf)
    obtain ⟨hbl,hbu⟩ := mem_Icc.mp hb
    obtain ⟨hcl,hcu⟩ := mem_Icc.mp hc
    exact ⟨⟨hfl,hfu.trans (Nat.div_le_div_right (by omega))⟩,
      ⟨by omega,by omega⟩, by rw [mul_assoc 2 (N*R) S]; omega⟩

end Pascal
end

end SourceFrequency

section SourceShiftPower

open Filter Real TwinSwitch.Disp DistributionSwitch
noncomputable section
namespace Pascal
open Lift

set_option maxHeartbeats 1800000 in
theorem shift_power (a P : ℕ) {η : ℝ}
    (ha : 1 ≤ a) (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ShiftPower a P η := by
  obtain ⟨C,hC,hw⟩ := Spectral.wFour_power (κ := 1/20) (μ := η/8)
    (by norm_num) (by positivity) (by linarith)
  refine ⟨5*C, by positivity, ?_⟩
  filter_upwards [ready a P hη, tendsto_natCast_atTop_atTop.eventually hw] with X hx h
  intro M N Q R S L b hl hcap σ D ω hD hodd hσ hω
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx.large
  have hx₀ := zero_lt_one.trans hx'
  have hb := Nat.mul_pos b.Npos b.Rpos
  have hb' := (short_length b hx.large).2.2
  have hbM : 0 < X/(N*R) := Nat.div_pos hb' hb
  have hprod := quot_ge hb hb'
  have hprod' : ((N*R:ℕ):ℝ) * ((X/(N*R):ℕ):ℝ) ≤ (X:ℝ) := by
    exact_mod_cast Nat.mul_div_le X (N*R)
  obtain ⟨t,ht,ht',hs,he,hq⟩ := regular a b hx.large hη hη'
  obtain ⟨hqr,hh⟩ := liftedQ b hx ha hη
  have hH := hcap.trans (cap b hx ha hη)
  have hS : (S:ℝ) ≤ 2*(X:ℝ)^(1/4-η/2) :=
    b.Sle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hω' : |ω| * (L:ℝ) ≤ 12*dispY X (η/8) := by
    apply hω.trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx'.le
      (by linarith : η/100/100 ≤ η/8/100)) (by norm_num)
  have applyAt (B : ℕ) (h₁ : N*R ≤ B) (h₂ : B ≤ 2*(N*R)) :
      wFour B (Q*R/a) 1 S (positiveFreq L) σ (positiveFreqWeight L ω) ≤
        C*D^2*(B:ℝ)^2*(1:ℝ)^2*S^3*(X:ℝ)^(-((η/8)/10)) := by
    have h₁' : ((N*R:ℕ):ℝ) ≤ B := by exact_mod_cast h₁
    have h₂' : (B:ℝ) ≤ 2*((N*R:ℕ):ℝ) := by exact_mod_cast h₂
    have hB : (X:ℝ)^t/2 ≤ B := by rw [he]; linarith
    have hB' := h₂'.trans_eq (congrArg ((2:ℝ)*·) he.symm)
    have hM : (X:ℝ)/3 ≤ (B:ℝ)*((X/(N*R):ℕ):ℝ) := by
      have hd := mul_le_mul_of_nonneg_right h₁' (Nat.cast_nonneg (α := ℝ) (X/(N*R)))
      linarith only [hprod, hd, hx₀]
    have hM' : (B:ℝ)*((X/(N*R):ℕ):ℝ) ≤ 2*X := by
      have hd := mul_le_mul_of_nonneg_right h₂' (Nat.cast_nonneg (α := ℝ) (X/(N*R)))
      linarith only [hd,hprod']
    simpa only [Nat.cast_one] using
      h (M:=X/(N*R)) (N:=B) (Q:=Q*R/a) (R:=1) (S:=S) (H:=L)
        ht ht' hs hB hB' hM hM' hq (by norm_num) hS
        (by simpa only [Nat.cast_one] using hh)
        hbM (hb.trans_le h₁) (Nat.div_pos hqr ha) le_rfl b.Spos hl
        hH σ D ω hD hσ hω'
  have hbound := add_le_add (applyAt (N*R) le_rfl (by omega))
    (applyAt (2*(N*R)) (by omega) le_rfl)
  apply (shiftFour_le ha b.Npos b.Rpos b.Spos hqr (positiveFreq L) σ
    (positiveFreqWeight L ω) hodd).trans
  apply hbound.trans
  push_cast
  calc
    _ = 5*C*D^2*(N:ℝ)^2*R^2*S^3*(X:ℝ)^(-((η/8)/10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx'.le (by linarith)) (by positivity)

end Pascal
end

end SourceShiftPower

section SourceDefs

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal

def RoughAt (w : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p:ℝ)

structure ShortWeight (H N K : ℕ) (F : ℕ → ℝ) : Prop where
  size : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H * (i.divisors.card:ℝ))^6
  rough : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → RoughAt (log H ^ K) i

structure ColumnWeight (H R S B K : ℕ) (β : ℕ → ℂ) : Prop where
  size : ∀ t ∈ bulkT R S, ‖β t‖ ≤ (t.divisors.card:ℝ)^B
  rough : ∀ t ∈ bulkT R S, β t ≠ 0 → RoughAt (log H ^ K) t

 
def hit (a d m i : ℕ) : Prop := m*i ≡ a [MOD d]

def link (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (i : ℕ) : ℂ :=
  ∑ t ∈ T, β t / (t:ℂ) * (if i.Coprime t then (F i:ℂ) else 0)

def count (a N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q m : ℕ) : ℂ :=
  ∑ i ∈ Ioc N (2*N), ∑ t ∈ T, if hit a (q*t) m i then (F i:ℂ)*β t else 0

def expected (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  (∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime q), link T β F i) / (q.totient:ℂ)

def center (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q m : ℕ) : ℂ :=
  if m.Coprime q then expected N T β F q else 0

def smooth (M : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) * (f m * conj (g m))

def mean (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  ((M:ℂ) / q * bumpHat 0) * (q.totient:ℂ) *
    (expected N T β F q * conj (expected N T β F q))

def fullZero (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  ((M:ℂ) / q * bumpHat 0) *
    ∑ i ∈ (Ioc N (2*N)).filter (fun n => n.Coprime q),
    ∑ j ∈ (Ioc N (2*N)).filter (fun n => n.Coprime q),
      if i % q = j % q then link T β F i * conj (link T β F j) else 0

def pairCount (a M q t u i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => hit a (q*t) m i ∧ hit a (q*u) m j),
    bumpC ((m:ℝ)/M)

def weightedPairs (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
    if pairCond q i j then
      (F i:ℂ)*(F j:ℂ)*∑ t ∈ T, ∑ u ∈ T,
        if modCond i j t u then β t * conj (β u) * g q t u i j else 0
    else 0

def variance (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (3*M), bumpFun ((m:ℝ)/M) *
    ‖count a N T β F q m - center N T β F q m‖^2

end Pascal
end

end SourceDefs

end PsLibPBase023Scope

section PsLibPActual061Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Actual061
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of ActualRows, ActualEnergy, ActualEntry, ActualLoss, ActualCollect.
section SourceActualRows

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

def spoiled (a : ℕ) (w : ℝ) (q m i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ i*(m*i-a) ∧ w ≤ (p:ℝ) ∧ j ≡ i [MOD q*p]

lemma hit_dvd {a d m i : ℕ} (h : hit a d m i) : d ∣ m*i-a := by
  exact (Nat.ModEq.symm h).dvd'

lemma hit_cp {a m i d : ℕ} (had : d.Coprime a) (h : hit a d m i) :
    (m*i).Coprime d := by
  change m*i % d = a % d at h
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,h,← Nat.gcd_rec]
  exact had.gcd_eq_one

lemma hit_pair {a m i j d : ℕ} (had : d.Coprime a) (hi : hit a d m i)
    (hj : hit a d m j) : j ≡ i [MOD d] := by
  exact Nat.ModEq.cancel_left_of_coprime
    ((hit_cp had hi).of_dvd_left (dvd_mul_right m i)).symm.gcd_eq_one
    (Nat.ModEq.trans hj (Nat.ModEq.symm hi))

lemma spoiled_of_hits {a q t u i j m : ℕ} {w : ℝ} (hqi : hit a (q*t) m i)
    (hqj : hit a (q*u) m j) (haq : q.Coprime a) (hat : t.Coprime a) (hau : u.Coprime a)
    (hto : Odd t) (huo : Odd u) (hi : 1 < i) (hir : RoughAt w i) (htr : RoughAt w t)
    (hbad : ¬ (pairCond q i j ∧ modCond i j t u)) :
    spoiled a w q m i j := by
  have hiq : hit a q m i := Nat.ModEq.of_dvd (dvd_mul_right q t) hqi
  have hjq : hit a q m j := Nat.ModEq.of_dvd (dvd_mul_right q u) hqj
  have hq := hit_pair haq hiq hjq
  by_cases hij : i.Coprime j
  · have hne : i ≠ j := by
      rintro rfl
      have hh : i = 1 := by simpa using hij
      omega
    have hit₁ := (hit_cp (haq.mul_left hat) hqi).of_dvd (dvd_mul_left i m) (dvd_mul_left t q)
    have hit₂ := (hit_cp (haq.mul_left hau) hqj).of_dvd (dvd_mul_left j m) (dvd_mul_left u q)
    have htu : ¬ t.Coprime u := fun h => hbad ⟨⟨hne,hij,hq.symm⟩,⟨h,hto,huo,hit₁,hit₂⟩⟩
    obtain ⟨p,hp,hpt,hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp htu
    have hpt' : hit a (q*p) m i := Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left q hpt) hqi
    have hpu' : hit a (q*p) m j := Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left q hpu) hqj
    have hqp := hit_pair (haq.mul_left (hat.of_dvd_left hpt)) hpt' hpu'
    exact ⟨p,hp,dvd_mul_of_dvd_right ((dvd_mul_left p q).trans (hit_dvd hpt')) i,
      htr p hp hpt,hqp⟩
  · obtain ⟨p,hp,hpi,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hij
    refine ⟨p,hp,dvd_mul_of_dvd_left hpi _,hir p hp hpi,?_⟩
    have hiq' := (hit_cp haq hiq).of_dvd_left (dvd_mul_left i m)
    exact (Nat.modEq_and_modEq_iff_modEq_mul (hiq'.of_dvd_left hpi).symm).mp
      ⟨hq,hpj.modEq_zero_nat.trans hpi.zero_modEq_nat⟩

end Pascal.Actual
end

end SourceActualRows

section SourceActualEnergy

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

def hits (a : ℕ) (T : Finset ℕ) (q m i : ℕ) : Finset ℕ :=
  T.filter (fun t => hit a (q*t) m i)

def entry (a : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (q m i j : ℕ) : ℂ :=
  ∑ t ∈ hits a T q m i, ∑ u ∈ hits a T q m j,
    if g q i j t u then ((F i:ℂ)*β t) * conj ((F j:ℂ)*β u) else 0

def energy (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℂ :=
  ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) *
    ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), entry a T β F g q m i j

def retained (q i j t u : ℕ) : Prop := pairCond q i j ∧ modCond i j t u

lemma exact_energy (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    smooth M (count a N T β F q) (count a N T β F q) =
    energy a M N T β F q (fun _ _ _ _ _ => True) := by
  unfold smooth energy
  refine sum_congr rfl fun m _ => congrArg (_ * ·) ?_
  have h : count a N T β F q m =
      ∑ i ∈ Ioc N (2*N), ∑ t ∈ hits a T q m i, (F i:ℂ)*β t := by
    simp only [count,hits,sum_filter]
  rw [h]
  simp only [map_sum,entry,ite_true,sum_mul_sum]

lemma swap_sums {α β : Type} (A : Finset α) (B : Finset β) (f : α → β → ℂ) (w : α → ℂ) :
    ∑ a ∈ A, w a * ∑ b ∈ B, f a b = ∑ b ∈ B, ∑ a ∈ A, w a * f a b := by
  simp only [mul_sum]
  rw [sum_comm]

lemma kept_energy (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) :
    energy a M N T β F q retained = weightedPairs N T β F q (pairCount a M) := by
  unfold energy weightedPairs
  rw [swap_sums]
  refine sum_congr rfl fun i _ => ?_
  rw [swap_sums]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : pairCond q i j
  · rw [ite_eq_left h]
    have aux (P : Prop) [Decidable P] (G : ℕ → ℂ) :
        (if P then ∑ u ∈ T, G u else 0) =
        ∑ u ∈ T, if P then G u else 0 := by by_cases hP : P <;> simp [hP]
    simp only [entry,retained,h,true_and,hits,sum_filter,aux]
    rw [swap_sums,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [swap_sums,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases htu : modCond i j t u
    · simp only [htu,ite_true,pairCount,sum_filter,mul_sum]
      refine sum_congr rfl fun m _ => ?_
      by_cases h1 : hit a (q*t) m i <;> by_cases h2 : hit a (q*u) m j <;>
        simp [h1,h2]; ring
    · simp [htu]
  · simp [h,entry,retained]

end Pascal.Actual
end

end SourceActualEnergy

section SourceActualEntry

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

def tau (z : ℕ) : ℝ := z.divisors.card

lemma tau_nn (z : ℕ) : 0 ≤ tau z := Nat.cast_nonneg _

lemma tau_mono {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : tau a ≤ tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' h))

lemma shifted_pos {a N i m : ℕ} (hNa : a ≤ N) (hm : 0 < m) (hi : i ∈ Ioc N (2*N)) :
    0 < m*i-a := Nat.sub_pos_of_lt <| (hNa.trans_lt (mem_Ioc.mp hi).1).trans_le
      (Nat.le_mul_of_pos_left _ hm)

def size (a H J z : ℕ) : ℝ := (log H*tau z)^6 * tau (z-a)^J

def losses (a H J : ℕ) (w : ℝ) (q m i j : ℕ) : ℝ :=
  if q ∣ m*i-a ∧ spoiled a w q m i j then (tau (m*i-a) * size a H J (m*i))^2 else 0

lemma losses_nn (a H J : ℕ) (w : ℝ) (q m i j : ℕ) :
    0 ≤ losses a H J w q m i j := by unfold losses; split <;> positivity

lemma size_nn (a H J z : ℕ) : 0 ≤ size a H J z := by
  exact mul_nonneg (by positivity) (pow_nonneg (tau_nn _) _)

lemma hits_card (T : Finset ℕ) {a m i : ℕ} (q : ℕ) (hp : 0 < m*i-a) :
    ((hits a T q m i).card:ℝ) ≤ tau (m*i-a) := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro t ht
  exact Nat.mem_divisors.mpr ⟨(dvd_mul_left t q).trans (hit_dvd (mem_filter.mp ht).2),hp.ne'⟩

lemma hits_size {a H N K J R S q m i t : ℕ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S J K β)
    (hNa : a ≤ N) (hm : 0 < m) (hi : i ∈ Ioc N (2*N))
    (ht : t ∈ hits a (bulkT R S) q m i) : ‖(F i:ℂ)*β t‖ ≤ size a H J (m*i) := by
  have hi' : 0 < i := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have ht' := (mem_filter.mp ht).1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul ((hF.size i hi).trans ?_) ((hβ.size t ht').trans ?_) (by positivity)
    (pow_nonneg (mul_nonneg (log_natCast_nonneg _) (tau_nn _)) _)
  · exact pow_le_pow_left₀ (mul_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (tau_mono (Nat.mul_pos hm hi') (dvd_mul_left i m))
        (log_natCast_nonneg _)) _
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (tau_mono (shifted_pos hNa hm hi) ((dvd_mul_left t q).trans (hit_dvd (mem_filter.mp ht).2))) _

lemma retained_symm {q i j t u : ℕ} (h : retained q i j t u) :
    retained q j i u t :=
  ⟨⟨Ne.symm h.1.1,h.1.2.1.symm,h.1.2.2.symm⟩,
    ⟨h.2.1.symm,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩⟩

lemma entry_norm {a H N K J R S q m i j : ℕ} {w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S J K β) (hf : w ≤ log H ^ K)
    (hq : q.Coprime a) (ha : ∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a)
    (hN : 0 < N) (hNa : a ≤ N) (hm : 0 < m)
    (hi : i ∈ Ioc N (2*N)) (hj : j ∈ Ioc N (2*N)) :
    ‖entry a (bulkT R S) β F (fun _ _ _ _ _ => True) q m i j -
      entry a (bulkT R S) β F retained q m i j‖ ≤
      losses a H J w q m i j + losses a H J w q m j i := by
  let U := fun i t => (F i:ℂ)*β t
  let T := bulkT R S
  let D := fun i j => q ∣ m*i-a ∧ spoiled a w q m i j
  have hpos := add_nonneg (losses_nn a H J w q m i j) (losses_nn a H J w q m j i)
  simp only [entry,ite_true,← sum_sub_distrib]
  by_cases hd : D i j ∧ D j i
  · have hmj := size_nn a H J (m*j)
    have hmi := size_nn a H J (m*i)
    have hnn : 0 ≤ size a H J (m*i)*size a H J (m*j) := mul_nonneg hmi hmj
    unfold losses
    rw [ite_eq_left hd.1,ite_eq_left hd.2]
    refine (norm_sum_le _ _).trans ?_
    apply le_trans (b := ∑ _t ∈ hits a T q m i,
      ∑ _s ∈ hits a T q m j, size a H J (m*i)*size a H J (m*j))
    · refine sum_le_sum fun t ht => (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      split
      · simpa using hnn
      · rw [sub_zero,norm_mul,RCLike.norm_conj]
        exact mul_le_mul (hits_size hF hβ hNa hm hi ht) (hits_size hF hβ hNa hm hj hs)
          (norm_nonneg _) hmi
    · simp only [sum_const,nsmul_eq_mul]
      calc
        _ ≤ tau (m*i-a) * (tau (m*j-a) * (size a H J (m*i)*size a H J (m*j))) :=
          mul_le_mul (hits_card _ q (shifted_pos hNa hm hi))
            (mul_le_mul_of_nonneg_right (hits_card _ q (shifted_pos hNa hm hj)) hnn)
            (mul_nonneg (Nat.cast_nonneg _) hnn) (tau_nn _)
        _ ≤ _ := by
          nlinarith only [sq_nonneg (tau (m*i-a)*size a H J (m*i) - tau (m*j-a)*size a H J (m*j)),
            sq_nonneg (tau (m*i-a)*size a H J (m*i)),sq_nonneg (tau (m*j-a)*size a H J (m*j))]
  · suffices hz : ∀ t ∈ hits a T q m i, ∀ s ∈ hits a T q m j,
        U i t * conj (U j s) - (if retained q i j t s then U i t * conj (U j s) else 0) = 0 by
      rw [sum_eq_zero (fun t ht => sum_eq_zero (hz t ht)),norm_zero]
      exact hpos
    intro t ht s hs
    by_cases h : retained q i j t s
    · simp [h]
    by_cases hfi : F i = 0
    · simp [U,hfi,h]
    by_cases hfj : F j = 0
    · simp [U,hfj,h]
    by_cases hbt : β t = 0
    · simp [U,hbt,h]
    by_cases hbs : β s = 0
    · simp [U,hbs,h]
    obtain ⟨htT,hti⟩ := mem_filter.mp ht
    obtain ⟨hsT,hsj⟩ := mem_filter.mp hs
    have hto := (mem_filter.mp htT).2
    have hso := (mem_filter.mp hsT).2
    have hr (k) (hk : k ∈ Ioc N (2*N)) (hn : F k ≠ 0) : RoughAt w k :=
      fun p hp hd => hf.trans (hF.rough k hk hn p hp hd)
    have hc (t) (ht : t ∈ T) (hn : β t ≠ 0) : RoughAt w t :=
      fun p hp hd => hf.trans (hβ.rough t ht hn p hp hd)
    exact (hd ⟨⟨(dvd_mul_right q t).trans (hit_dvd hti),
      spoiled_of_hits hti hsj hq (ha t htT hbt) (ha s hsT hbs) hto hso
        (lt_of_le_of_lt hN (mem_Ioc.mp hi).1) (hr i hi hfi) (hc t htT hbt) h⟩,
      ⟨(dvd_mul_right q s).trans (hit_dvd hsj),
        spoiled_of_hits hsj hti hq (ha s hsT hbs) (ha t htT hbt) hso hto
          (lt_of_le_of_lt hN (mem_Ioc.mp hj).1) (hr j hj hfj) (hc s hsT hbs)
          (fun h' => h (retained_symm h'))⟩⟩).elim

end Pascal.Actual
end

end SourceActualEntry

section SourceActualLoss

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

lemma tau_mul_le (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [← Nat.cast_mul,Nat.divisors_mul]
  exact Nat.cast_le.mpr card_mul_le

def badRow (a : ℕ) (w : ℝ) (q m i N : ℕ) :=
  (Ioc N (2*N)).filter (fun j => spoiled a w q m i j)

lemma badRow_le {w : ℝ} {a i m q Q N : ℕ} (hi : i ∈ Ioc N (2*N)) (hm : 0 < m)
    (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hq : Q ≤ q) (hgeom : (Q:ℝ)*w ≤ N) :
    ((badRow a w q m i N).card:ℝ) ≤ tau (m*i) * tau (m*i-a) * (3*N/(Q*w)) := by
  have hi' := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have hp := shifted_pos hNa hm hi
  have hcount : ((badRow a w q m i N).card:ℝ) ≤
      tau (i*(m*i-a)) * (((2*N:ℕ):ℝ)/((q:ℝ)*w)+1) := by
    apply DistributionSieve.High.rough_row_card (i := i) (Nat.mul_pos hi' hp) (hQ.trans_le hq) hw
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2,h⟩
  have ht := (tau_mul_le i (m*i-a)).trans (mul_le_mul_of_nonneg_right
    (tau_mono (Nat.mul_pos hm hi') (dvd_mul_left i m)) (tau_nn _))
  refine hcount.trans (mul_le_mul ht ?_ (by positivity) (mul_nonneg (tau_nn _) (tau_nn _)))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 2*(N:ℝ)/(Q*w)+1 := by gcongr
    _ ≤ _ := by
      rw [← le_sub_iff_add_le',← sub_div,← sub_mul]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hgeom])

lemma row_le {a H J Q N m i q : ℕ} {w : ℝ} (hi : i ∈ Ioc N (2*N)) (hm : 0 < m)
    (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hq : Q ≤ q) (hgeom : (Q:ℝ)*w ≤ N) :
    ∑ j ∈ Ioc N (2*N), losses a H J w q m i j ≤
      if q ∣ m*i-a then tau (m*i) * tau (m*i-a) * (3*N/(Q*w)) *
        (tau (m*i-a)*size a H J (m*i))^2 else 0 := by
  by_cases h : q ∣ m*i-a
  · simp only [losses,h,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (badRow_le hi hm hNa hQ hw hq hgeom) (sq_nonneg _)
  · simp [losses,h]

lemma multiplicity_le {ι : Type} [DecidableEq ι] {Q B z : ℕ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) (hz : 0 < z) {C : ℝ} (hC : 0 ≤ C) :
    (∑ b ∈ I,∑ q ∈ mods b, if q ∣ z then C else 0) ≤ tau z * (tau z ^ B * C) := by
  let U := (Icc Q (2*Q)).filter (fun q => q ∣ z)
  have hd : (U.card:ℝ) ≤ tau z := Nat.cast_le.mpr (card_le_card
    (fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hz.ne'⟩))
  calc
    _ = ∑ b ∈ I, ∑ q ∈ Icc Q (2*Q), if q ∈ mods b then (if q ∣ z then C else 0) else 0 := by
      refine sum_congr rfl fun b hb => ?_
      symm
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW b hb)]
    _ = ∑ q ∈ U, ((I.filter (fun b => q ∈ mods b)).card:ℝ)*C := by
      rw [sum_comm]
      unfold U
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      split <;> simp
    _ ≤ ∑ _q ∈ U, tau z ^ B * C := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ hC
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      exact (hmult q h₁).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hz h₂) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd (mul_nonneg (pow_nonneg (tau_nn _) _) hC)

lemma sum_losses_le {ι : Type} [DecidableEq ι] {a H J B Q N m i : ℕ} {w : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q))
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (hi : i ∈ Ioc N (2*N)) (hm : 0 < m)
    (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hgeom : (Q:ℝ)*w ≤ N) :
    (∑ b ∈ I, ∑ q ∈ mods b, ∑ j ∈ Ioc N (2*N), losses a H J w q m i j) ≤
      (3*N/(Q*w) * log H ^ 12) * (tau (m*i)^13 * tau (m*i-a)^(2*J+B+4)) := by
  refine (sum_le_sum fun b hb => sum_le_sum fun q hq => row_le hi hm hNa hQ hw
    (mem_Icc.mp (hW b hb hq)).1 hgeom).trans ?_
  have ht := tau_nn (m*i)
  have hu := tau_nn (m*i-a)
  refine (multiplicity_le I mods hW hmult (shifted_pos hNa hm hi) (by positivity)).trans_eq ?_
  unfold size
  rw [pow_add,pow_add,mul_comm 2 J,pow_mul]
  ring

end Pascal.Actual
end

end SourceActualLoss

section SourceActualCollect

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate
namespace Pascal.Actual

lemma norm_weighted {ι : Type} (I : Finset ι) (g f f' : ι → ℂ)
    (h : ∀ i ∈ I, ‖g i‖ ≤ 1) :
    ‖(∑ i ∈ I, g i * f i) - (∑ i ∈ I, g i * f' i)‖ ≤
      ∑ i ∈ I, ‖f i - f' i‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i hi)

lemma bump_norm (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma two_rows {a H J N R S q m K : ℕ} {w : ℝ} {F : ℕ → ℝ} {β : ℕ → ℂ}
    (hF : ShortWeight H N K F) (hβ : ColumnWeight H R S J K β) (hf : w ≤ log H ^ K)
    (hq : q.Coprime a) (ha : ∀ t ∈ bulkT R S, β t ≠ 0 → t.Coprime a)
    (hN : 0 < N) (hNa : a ≤ N) (hm : 0 < m) :
    ‖(∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
      entry a (bulkT R S) β F (fun _ _ _ _ _ => True) q m i j) -
      ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), entry a (bulkT R S) β F retained q m i j‖ ≤
    2 * ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses a H J w q m i j := by
  simp only [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => entry_norm hF hβ hf hq ha hN hNa hm hi hj)).trans_eq ?_
  simp only [sum_add_distrib]
  rw [two_mul (∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses a H J w q m i j)]
  exact congrArg (fun x => (∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N), losses a H J w q m i j) + x) sum_comm

lemma sum_comm_groups {ι : Type} (I : Finset ι) (mods : ι → Finset ℕ)
    (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ b ∈ I,∑ q ∈ mods b,∑ s ∈ S,f q s) =
      ∑ s ∈ S,∑ b ∈ I,∑ q ∈ mods b,f q s := by
  have h (b : ι) : (∑ q ∈ mods b,∑ s ∈ S,f q s) = ∑ s ∈ S,∑ q ∈ mods b,f q s := sum_comm
  simp_rw [h]
  rw [sum_comm]

lemma all_moduli {ι : Type} [DecidableEq ι] {a H J B Q M N R S K : ℕ} {w : ℝ}
    (I : Finset ι) (mods : ι → Finset ℕ)
    (hW : ∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) (hq : ∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a)
    (hmult : ∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B)
    (β : ι → ℕ → ℂ) (F : ℕ → ℝ)
    (hβ : ∀ b ∈ I, ColumnWeight H R S J K (β b))
    (ha : ∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a)
    (hF : ShortWeight H N K F) (hf : w ≤ log H ^ K)
    (hN : 0 < N) (hNa : a ≤ N) (hQ : 0 < Q) (hw : 0 < w) (hgeom : (Q:ℝ)*w ≤ N) :
    (∑ b ∈ I, ∑ q ∈ mods b,
      ‖smooth M (count a N (bulkT R S) (β b) F q) (count a N (bulkT R S) (β b) F q) -
        weightedPairs N (bulkT R S) (β b) F q (pairCount a M)‖) ≤
    2 * ((3*N/(Q*w) * log H ^ 12) *
      ∑ m ∈ Icc 1 (3*M), ∑ i ∈ Ioc N (2*N), tau (m*i)^13 * tau (m*i-a)^(2*J+B+4)) := by
  simp only [exact_energy,← kept_energy,energy]
  refine (sum_le_sum fun b hb => sum_le_sum fun q hq' =>
    (norm_weighted _ _ _ _ (fun _ _ => bump_norm _)).trans
      (sum_le_sum fun m hm => two_rows hF (hβ b hb) hf (hq b hb q hq') (ha b hb)
        hN hNa (mem_Icc.mp hm).1)).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sum_comm_groups,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm_groups,mul_sum]
  exact sum_le_sum fun i hi => sum_losses_le I mods hW hmult hi
    (mem_Icc.mp hm).1 hNa hQ hw hgeom

end Pascal.Actual
end

end SourceActualCollect

end PsLibPActual061Scope
