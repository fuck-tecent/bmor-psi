import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Sieve033
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli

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
