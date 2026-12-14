import Conjectures.Goldbach.Ogp00ElliottAll.Part01
import Conjectures.Goldbach.Ogp00ElliottAll.Part05
import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.Ogp00ElliottAll.Part03
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringExpansion
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset DirectedSpectral ComplexConjugate
open scoped Classical
noncomputable section

def extractionPhase (f g : ℕ → ℂ) (r : ℕ) := star (sgn0 (f r*g r))

theorem extractionPhase_split (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f)
    (hg : IsOneBoundedMultiplicative g) {r z : ℕ} (hr : 0 < r) (hz : 0 < z) (hc : r.Coprime z) :
    extractionPhase f g (r*z)*(f r*g r) = (‖f r*g r‖:ℂ) * extractionPhase f g z := by
  unfold extractionPhase
  rw [hf.2.2 _ _ hr hz hc,hg.2.2 _ _ hr hz hc,
    show f r*f z*(g r*g z) = (f r*g r)*(f z*g z) by ring,sgn0_mul,star_mul',
    ← star_sgn0_mul_self (f r*g r)]
  ring

theorem congruent_iff (G : Stage2Graph.Data) (n d q : ℕ) :
    G.congruent n d q ↔ (n:ZMod G.l) = (G.b:ZMod G.l)*((q*d:ℕ):ZMod G.l) := by
  rw [congruent,← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [mul_assoc]

def dilationSum (G : Stage2Graph.Data) (f g : ℕ → ℂ) (N r z : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 (N/r), if (v:ZMod G.l) = (G.b:ZMod G.l)*z then
    f (r*v)*g (r*(v+G.h*z)) else 0

theorem binPair_factors (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) :
    Squarefree d ∧ 0 < q ∧ q.Coprime d ∧ (q*d).Coprime G.l := by
  obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
  change _ ∧ _ ∧ (paddingProduct s).Coprime (G.tupleProduct x) ∧ _
  have hsQ := mem_powerset.mp hs
  have hterm (p : ℕ) (hp : p ∈ G.Q ∪ G.P) : p.Coprime G.l :=
    (ha.2.2.2.2.2.2.2.1 _ hp).of_dvd_right (dvd_mul_right ..)
  have eqprod : (∏ p ∈ (G.tupleProduct x).primeFactors, p) = G.tupleProduct x := by
    rw [G.tuple_primeFactors ha x,prod_image (G.tuple_entry_injective ha x).injOn]
    rfl
  have hsqd := Nat.squarefree_prod_primeFactors (G.tupleProduct x)
  rw [eqprod] at hsqd
  refine ⟨hsqd,prod_pos fun p hp => (G.q_prime ha (hsQ hp)).1.pos,
    (G.tuple_padding_coprime ha x hsQ).symm,Nat.coprime_mul_iff_left.mpr ⟨?_,?_⟩⟩
  · exact Nat.coprime_prod_left_iff.mpr fun p hp => hterm p (mem_union_left _ (hsQ hp))
  · apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    exact hterm _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,(x i).2⟩))

private theorem split_prime_subsets {d : ℕ} (hd : Squarefree d) (F : ℕ → ℕ → ℂ) :
    (∑ t ∈ d.primeFactors.powerset, F (∏ p ∈ d.primeFactors \ t,p) (∏ p ∈ t,p)) =
    ∑ d' ∈ d.divisors, F d' (d/d') := by
  rw [← Nat.sum_divisorsAntidiagonal, Nat.sum_divisorsAntidiagonal']
  apply sum_bij (fun t _ => ∏ p ∈ t,p)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_,hd.ne_zero⟩
    have hdvd := Finset.prod_dvd_prod_of_subset t d.primeFactors (fun p : ℕ => p) (mem_powerset.mp ht)
    rwa [Nat.prod_primeFactors_of_squarefree hd] at hdvd
  · intro t ht s hs e
    simpa only [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp)),
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors ((mem_powerset.mp hs) hp))]
        using congrArg Nat.primeFactors e
  · intro n hn
    have hn' := Nat.dvd_of_mem_divisors hn
    exact ⟨n.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hn' hd.ne_zero),
      Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd hn')⟩
  · intro t ht
    rw [Nat.prod_primeFactors_sdiff_of_squarefree hd (mem_powerset.mp ht)]

theorem centered_term_expansion (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) (N : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N,G.summand a f g n d q) =
      (u q:ℂ)*a d q * ∑ d' ∈ d.divisors, let z := d/d'
        (-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹ * G.dilationSum f g N (q*d') z := by
  obtain ⟨hd,hq,hc,hl⟩ := G.binPair_factors ha he
  let : NeZero G.l := ⟨Nat.ne_of_gt ha.2.2.2.2.1⟩
  let P := d.primeFactors
  have hp (p : ℕ) (hh : p ∈ P) := Nat.prime_of_mem_primeFactors hh
  have hprod : (∏ p ∈ P,p) = d := Nat.prod_primeFactors_of_squarefree hd
  have hraw := HighFrequency.raw_centered_prefix q N P (G.b:ZMod G.l) hq hp
    (hprod.symm ▸ hc) (hprod.symm ▸ hl) (fun n => f n*g (G.arrival n d q)) (fun _ => 1)
  dsimp only at hraw
  rw [hprod] at hraw
  simp only [map_one,mul_one] at hraw
  let F (d' z : ℕ) := (-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹ * G.dilationSum f g N (q*d') z
  change _ = (u q:ℂ)*a d q * ∑ d' ∈ d.divisors, F d' (d/d')
  rw [← split_prime_subsets hd F]
  trans (u q:ℂ)*a d q * ∑ n ∈ Icc 1 N,
    (∏ p ∈ P, ((if p∣n then (1:ℂ) else 0)-(p:ℂ)⁻¹)) *
      (if q∣n ∧ (n:ZMod G.l)=(G.b:ZMod G.l)*((q*d:ℕ):ZMod G.l)
        then f n*g (G.arrival n d q) else 0)
  · rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [summand,G.congruent_iff]
    split
    · simp only [Complex.ofReal_mul,centered,Complex.ofReal_prod,Complex.ofReal_sub,
        Complex.ofReal_inv,Complex.ofReal_natCast,incidence,Int.natCast_dvd_natCast,apply_ite,
        Complex.ofReal_one,Complex.ofReal_zero,P]
      ring
    · simp
  · rw [hraw]
    congr 1
    apply sum_congr rfl
    intro t ht
    let d' := ∏ p ∈ P \ t,p
    let z := ∏ p ∈ t,p
    have hpz : z.primeFactors = t := Nat.primeFactors_prod fun p hp' => hp _ ((mem_powerset.mp ht) hp')
    have hd'z : d'*z=d := (prod_sdiff (mem_powerset.mp ht)).trans hprod
    change (-1:ℂ)^t.card*(z:ℂ)⁻¹ * _ = F d' z
    dsimp only [F, dilationSum]
    rw [hpz]
    congr 1
    apply sum_congr rfl
    intro v _
    split <;> rename_i hv
    · change f ((q*d')*v)*g (G.arrival ((q*d')*v) d q) = f ((q*d')*v)*g ((q*d')*(v+G.h*z))
      rw [arrival,← hd'z]
      ring_nf
    · rfl

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringGeometry
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real
noncomputable section

variable (G : Stage2Graph.Data)

theorem quotient_prefix_floor (t : ℝ) {r : ℕ} (hr : 0 < r) (ht : 0 ≤ t) :
    ⌊t⌋₊/r = ⌊t/r⌋₊ := by
  apply Nat.le_antisymm
  · apply (Nat.le_floor (by
      apply (le_div_iff₀ (by exact_mod_cast hr)).mpr
      calc
        (↑(⌊t⌋₊/r):ℝ)*r ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊t⌋₊ r
        _ ≤ _ := Nat.floor_le ht))
  · apply (Nat.le_div_iff_mul_le hr).mpr
    apply Nat.le_floor
    have h := (le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))).mp
      (Nat.floor_le (div_nonneg ht (Nat.cast_nonneg r)))
    exact_mod_cast h

theorem binPair_scale {A : ℝ} (ha : G.Admissible A) {j d q : ℕ}
    (he : (d,q) ∈ G.binPairs j) :
    G.X * exp (-G.η) < G.T j / (d*q:ℕ) ∧ G.T j / (d*q:ℕ) ≤ G.X := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have hx : 0 < G.X := (exp_pos _).trans_le ha.2.1
  have hp : 0 < ((d*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  obtain ⟨hlo,hhi⟩ := (mem_filter.mp he).2.2
  have hupper := (le_log_iff_exp_le hp).mp hlo
  have hlower := (log_lt_iff_lt_exp hp).mp hhi
  rw [Nat.cast_add_one,add_mul,one_mul,exp_add] at hlower
  constructor
  · rw [lt_div_iff₀ hp,T,mul_assoc,mul_lt_mul_iff_right₀ hx,exp_neg,inv_mul_eq_div,
      div_lt_iff₀ (exp_pos _)]
    exact hlower
  · rw [div_le_iff₀ hp,T]
    exact mul_le_mul_of_nonneg_left hupper hx.le

theorem splitPrefix_scale {A : ℝ} (ha : G.Admissible A) {j d q d' z : ℕ}
    (he : (d,q) ∈ G.binPairs j) (hd : d'*z=d) (hz : 0 < z) :
    (G.X * exp (-G.η))*z < G.T j / (q*d':ℕ) ∧ G.T j / (q*d':ℕ) ≤ G.X*z := by
  obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
  have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun h => hsq.ne_zero (by simpa [h] using hd.symm))
  have heq : G.T j / (q*d':ℕ) = (G.T j / (d*q:ℕ))*z := by
    rw [← hd]
    push_cast
    field_simp
  rw [heq]
  obtain ⟨hlo,hhi⟩ := G.binPair_scale ha he
  exact ⟨mul_lt_mul_of_pos_right hlo (by exact_mod_cast hz),mul_le_mul_of_nonneg_right hhi (Nat.cast_nonneg _)⟩

theorem binPair_quotient_range {A : ℝ} (ha : G.Admissible A) (hA : 1000 ≤ A)
    (hlarge : 10 ≤ G.L) {j d q d' z : ℕ} (he : (d,q) ∈ G.binPairs j)
    (hd : d'*z=d) (hz : 2 ≤ z) :
    G.X/2 ≤ (↑(⌊G.T j⌋₊/(q*d')):ℝ) ∧ (↑(⌊G.T j⌋₊/(q*d')):ℝ) ≤ G.X^2 := by
  have hl : 1 ≤ G.L := ha.1
  have hx : 0 < G.X := (exp_pos _).trans_le ha.2.1
  have heta : G.η ≤ 1/2 := by
    have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hprob : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
  have hdpos : 0 < d' := Nat.pos_of_ne_zero (fun h => hsq.ne_zero (by simpa [h] using hd.symm))
  have hT : 0 ≤ G.T j := mul_nonneg hx.le (exp_nonneg _)
  have hy := G.splitPrefix_scale ha he hd (by omega : 0 < z)
  rw [quotient_prefix_floor _ (Nat.mul_pos hq hdpos) hT]
  have hzR : 2 ≤ (z:ℝ) := by exact_mod_cast hz
  have hX2 : 2 ≤ G.X := by
    have hh := add_one_le_exp (G.L^A)
    linarith only [hh,ha.2.1,one_le_rpow hl (show 0 ≤ A by linarith)]
  constructor
  · have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hprob hx.le) hzR
      (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hx.le (exp_nonneg _))
    linarith only [hbound,hy.1,Nat.lt_floor_add_one (G.T j / (q*d':ℕ)),hX2]
  · have hzle : z ≤ d := by exact Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) ⟨d',by rw [← hd,mul_comm]⟩
    obtain ⟨x,_,hprod⟩ := mem_image.mp (mem_product.mp (mem_filter.mp he).1).1
    change G.tupleProduct x=d at hprod
    have hlog := G.tuple_log_bound ha x
    rw [hprod] at hlog
    have hdX : (d:ℝ) ≤ G.X := by
      apply (exp_log (by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero : 0 < (d:ℝ))).symm.le.trans
      apply (exp_le_exp.mpr hlog.le).trans
      apply (exp_le_exp.mpr ?_).trans ha.2.1
      have hle := rpow_le_rpow_of_exponent_le hl (by linarith : (2:ℝ) ≤ A)
      rw [rpow_two] at hle
      exact (by nlinarith only [sq_nonneg (G.L-2),hlarge] : 2*G.L ≤ G.L^2).trans hle
    have h := (Nat.floor_le (div_nonneg hT (Nat.cast_nonneg _))).trans hy.2
    exact h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left ((by exact_mod_cast hzle : (z:ℝ) ≤ d).trans hdX) hx.le)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.TruncatedPadding.MassRetention
namespace AllScalesEPSElliott

open Finset Filter Real
open scoped Topology

noncomputable section

def paddingPrimes (L : ℝ) (C l : ℕ) : Finset ℕ :=
  (primesTo (exp L)).filter (fun p => L ^ C < p ∧ p % 5 ≠ 1 ∧ ¬p ∣ l)

def paddingWeight (t : Finset ℕ) : ℝ := ∏ p ∈ t, (4 / (p : ℝ))

def paddingMass (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1 + 4 / (p : ℝ))

theorem paddingWeight_eq (t : Finset ℕ) :
    paddingWeight t = (4 : ℝ) ^ t.card / ((∏ p ∈ t, p : ℕ) : ℝ) := by
  simp [paddingWeight, Finset.prod_div_distrib]

theorem paddingMass_eq_sum (Q : Finset ℕ) :
    paddingMass Q = ∑ t ∈ Q.powerset, paddingWeight t := Finset.prod_one_add Q

private theorem weight_nonneg (t : Finset ℕ) : 0 ≤ paddingWeight t :=
  Finset.prod_nonneg fun p _ => by positivity

private theorem paddingMass_pos (t : Finset ℕ) : 0 < paddingMass t :=
  Finset.prod_pos fun p _ => by positivity

theorem paddingMoment (Q : Finset ℕ) (F : ℕ → ℝ) :
    (∑ t ∈ Q.powerset, paddingWeight t * ∑ p ∈ t, F p) =
      paddingMass Q * ∑ p ∈ Q, (4 / (p : ℝ)) / (1 + 4 / (p : ℝ)) * F p := by
  induction Q using Finset.induction_on with
  | empty => simp [paddingWeight]
  | @insert a Q ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have e (t : Finset ℕ) (ht : t ∈ Q.powerset) :
        paddingWeight (insert a t) * ∑ p ∈ insert a t, F p =
          (4 / (a : ℝ)) * F a * paddingWeight t +
            (4 / (a : ℝ)) * (paddingWeight t * ∑ p ∈ t, F p) := by
      have hh := Finset.notMem_mono (Finset.mem_powerset.mp ht) ha
      simp only [paddingWeight, prod_insert hh, sum_insert hh]
      ring
    have hpos : 0 < 1 + 4 / (a : ℝ) := by positivity
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← paddingMass_eq_sum, ih, Finset.sum_insert ha]
    have hm : paddingMass (insert a Q) = (1 + 4 / (a : ℝ)) * paddingMass Q :=
      Finset.prod_insert ha
    rw [hm]
    field_simp
    ring

private theorem log_radical_le (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, log p ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have h := Real.log_le_log (by exact_mod_cast hpos)
    (show ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ n by exact_mod_cast hle)
  push_cast at h
  rwa [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at h

private theorem weighted_log_bound (Q : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hQ : Q ⊆ Nat.primesLE N) : ∑ p ∈ Q, log p / p ≤ 2 * log N := by
  let A (p i : ℕ) := if p ∣ i + 1 then log (p : ℝ) else 0
  have hcol (p : ℕ) : (∑ i ∈ range N, A p i) = ((N / p : ℕ) : ℝ) * log p := by
    simp only [A, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
  have hrow (i : ℕ) (hi : i ∈ range N) : ∑ p ∈ Q, A p i ≤ log N := by
    simp only [A, ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := (i+1).primeFactors) ?_
      (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
    · intro p hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      exact (Nat.prime_of_mem_primesLE (hQ hp)).mem_primeFactors hd (Nat.succ_ne_zero _)
    · refine (log_radical_le _ (Nat.succ_pos i)).trans ?_
      exact Real.log_le_log (by positivity) (by exact_mod_cast Finset.mem_range.mp hi)
  have hs : ∑ p ∈ Q, ((N / p : ℕ) : ℝ) * log p ≤ N * log N := by
    simp_rw [← hcol]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hrow
  have hterm (p : ℕ) (hp : p ∈ Q) :
      (N : ℝ) * (log p / p) ≤ 2 * (((N / p : ℕ) : ℝ) * log p) := by
    obtain ⟨hpN, hp'⟩ := Nat.mem_primesLE.mp (hQ hp)
    have qpos : 1 ≤ N / p := Nat.div_pos hpN hp'.pos
    have hrem := Nat.mod_lt N hp'.pos
    have hdecomp := Nat.div_add_mod N p
    have hnat : N ≤ 2 * (N / p) * p := by
      have := Nat.mul_le_mul_left p qpos
      nlinarith only [hdecomp, hrem, this]
    have hreal : (N : ℝ) / p ≤ 2 * (N / p : ℕ) := by
      rw [div_le_iff₀ (by exact_mod_cast hp'.pos)]
      exact_mod_cast hnat
    calc
      _ = ((N : ℝ) / p) * log p := by ring
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hreal (Real.log_natCast_nonneg p)
  have h := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  exact le_of_mul_le_mul_left (by linarith only [h, hs] :
    (N : ℝ) * (∑ p ∈ Q, log p / p) ≤ N * (2 * log N)) (by exact_mod_cast hN)

private theorem reciprocal_bound (h : MertensInput) :
    ∀ᶠ L : ℝ in atTop, primeMass (primesTo (exp L)) ≤ 2 * log L := by
  obtain ⟨M, B, hB, hb⟩ := h.estimate
  filter_upwards [Real.tendsto_exp_atTop.eventually hb,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (M + B)),
    eventually_ge_atTop (1 : ℝ)] with L hest hbig hL
  simp only [Real.log_exp] at hest
  have hdiv : B / L ≤ B := div_le_self hB.le hL
  linarith only [(abs_le.mp hest).2, hdiv, hbig]

private theorem moment_le (Q : Finset ℕ) (F : ℕ → ℝ) (hf : ∀ p ∈ Q, 0 ≤ F p) :
    (∑ t ∈ Q.powerset, paddingWeight t * ∑ p ∈ t, F p) ≤
      paddingMass Q * (4 * ∑ p ∈ Q, F p / p) := by
  rw [paddingMoment]
  apply mul_le_mul_of_nonneg_left _ (paddingMass_pos _).le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h := div_le_self (by positivity : 0 ≤ 4 / (p : ℝ))
    (by linarith only [show 0 ≤ 4 / (p : ℝ) by positivity] : 1 ≤ 1 + 4 / (p : ℝ))
  calc
    _ ≤ 4 / (p : ℝ) * F p := mul_le_mul_of_nonneg_right h (hf _ hp)
    _ = _ := by ring

private theorem retained_ge_half (Q : Finset ℕ) {L : ℝ} (hL : 0 < L) (hlog : 0 < log L)
    (h1 : (∑ t ∈ Q.powerset, paddingWeight t * ∑ p ∈ t, log p) ≤ paddingMass Q * (8 * L))
    (h2 : (∑ t ∈ Q.powerset, paddingWeight t * (t.card : ℝ)) ≤ paddingMass Q * (8 * log L)) :
    paddingMass Q / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
      (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), paddingWeight t := by
  let good (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  have h (t : Finset ℕ) : paddingWeight t ≤
      (if good t then paddingWeight t else 0) +
      paddingWeight t * (∑ p ∈ t, log p) / (98 * L) +
      paddingWeight t * t.card / (100 * log L) := by
    have hw := weight_nonneg t
    have hsum : 0 ≤ ∑ p ∈ t, log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hc : 0 ≤ paddingWeight t * t.card / (100 * log L) := by positivity
    have hs : 0 ≤ paddingWeight t * (∑ p ∈ t, log p) / (98 * L) := by positivity
    by_cases hg : good t
    · simp only [hg, ↓reduceIte]; linarith only [hs, hc]
    · simp only [hg, ↓reduceIte, zero_add]
      rcases not_and_or.mp hg with hb | hb
      · have ht : 98 * L ≤ ∑ p ∈ t, log p := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 98 * L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hc]
      · have ht : 100 * log L ≤ t.card := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 100 * log L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hs]
  have hh := Finset.sum_le_sum (s := Q.powerset) (fun t _ => h t)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_div,
    ← paddingMass_eq_sum] at hh
  have h1' := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 98 * L)
  have h2' := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 100 * log L)
  have e1 : paddingMass Q * (8 * L) / (98 * L) = (8 / 98 : ℝ) * paddingMass Q := by
    field_simp
  have e2 : paddingMass Q * (8 * log L) / (100 * log L) = (8 / 100 : ℝ) * paddingMass Q := by
    field_simp
  rw [e1] at h1'
  rw [e2] at h2'
  change _ ≤ ∑ t ∈ Q.powerset.filter good, paddingWeight t
  linarith only [hh, h1', h2', (paddingMass_pos Q).le]

theorem paddingMass_retained (h : MertensInput) :
    ∀ᶠ L : ℝ in atTop, ∀ C l : ℕ, let Q := paddingPrimes L C l
      paddingMass Q / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
        (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), paddingWeight t := by
  filter_upwards [reciprocal_bound h, eventually_gt_atTop (1 : ℝ)] with L hrec hL
  intro C l
  let Q := paddingPrimes L C l
  have hQ : Q ⊆ Nat.primesLE ⌊exp L⌋₊ := Finset.filter_subset _ _
  have hN : 0 < ⌊exp L⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by linarith))
  apply retained_ge_half Q (by linarith) (Real.log_pos hL)
  · refine (moment_le Q (fun p => log p) (fun p _ => Real.log_natCast_nonneg p)).trans ?_
    have hlog := Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (Real.exp_pos L).le)
    rw [Real.log_exp] at hlog
    exact mul_le_mul_of_nonneg_left (by linarith only [weighted_log_bound Q _ hN hQ, hlog])
      (paddingMass_pos Q).le
  · have hh := moment_le Q (fun _ => 1) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_div] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (paddingMass_pos Q).le)
    have hs : ∑ p ∈ Q, (p : ℝ)⁻¹ ≤ primeMass (primesTo (exp L)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p _ _ => by positivity)
    linarith only [hs, hrec]

def paddingBin (η : ℝ) (d : ℕ) (t : Finset ℕ) : ℕ :=
  ⌊(log d + ∑ p ∈ t, log p) / η⌋₊

theorem paddingBin_spec {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : d ≠ 0)
    (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    paddingBin η d t * η ≤ log ((d * ∏ p ∈ t, p : ℕ) : ℝ) ∧
    log ((d * ∏ p ∈ t, p : ℕ) : ℝ) < (paddingBin η d t + 1) * η := by
  have hpos : (∏ p ∈ t, (p : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (ht p hp).ne_zero)
  push_cast
  rw [Real.log_mul (by exact_mod_cast hd) hpos,
    Real.log_prod (fun p hp => by exact_mod_cast (ht p hp).ne_zero)]
  let x := log d + ∑ p ∈ t, log p
  have hx : 0 ≤ x := add_nonneg (Real.log_natCast_nonneg d)
    (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)
  exact ⟨(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hx hη.le)),
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (x / η))⟩

def paddingBinMass (L η : ℝ) (D Q : Finset ℕ) : ℝ :=
  ∑ d ∈ D, (1 / (d : ℝ)) * ∑ j ∈ Finset.range (⌊100 * L / η⌋₊ + 1),
    ∑ t ∈ Q.powerset, if (t.card : ℝ) ≤ 100 * log L ∧ paddingBin η d t = j then
      paddingWeight t else 0

theorem paddingBinMass_bounds (h : MertensInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (C l : ℕ) (η : ℝ), 0 < η → ∀ D : Finset ℕ,
      (∀ d ∈ D, log d ≤ 2 * L) → let Q := paddingPrimes L C l
      paddingMass Q * (∑ d ∈ D, 1 / (d : ℝ)) / 2 ≤ paddingBinMass L η D Q ∧
      paddingBinMass L η D Q ≤ paddingMass Q * ∑ d ∈ D, 1 / (d : ℝ) := by
  filter_upwards [paddingMass_retained h] with L hret
  intro C l η hη D hD
  let Q := paddingPrimes L C l
  let G (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  let cut := ⌊100 * L / η⌋₊ + 1
  let W (d : ℕ) := ∑ j ∈ range cut, ∑ t ∈ Q.powerset,
    if (t.card : ℝ) ≤ 100 * log L ∧ paddingBin η d t = j then paddingWeight t else 0
  have hW (d : ℕ) : W d = ∑ t ∈ Q.powerset, if (t.card : ℝ) ≤ 100 * log L ∧
      paddingBin η d t < cut then paddingWeight t else 0 := by
    unfold W
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (t.card : ℝ) ≤ 100 * log L <;> simp [ht, eq_comm]
  have bound (d : ℕ) (hd : d ∈ D) : paddingMass Q / 2 ≤ W d ∧ W d ≤ paddingMass Q := by
    rw [hW]
    constructor
    · refine (hret C l).trans ?_
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro t _
      by_cases hgood : G t
      · have hj : paddingBin η d t < cut := Nat.lt_succ_of_le
          (Nat.floor_mono (div_le_div_of_nonneg_right
            (by linarith only [hD d hd, hgood.1] : log d + ∑ p ∈ t, log p ≤ 100 * L) hη.le))
        simp [hgood.1, hgood.2, hj]
      · simp only [show ¬((∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L) from hgood,
          ↓reduceIte]
        split <;> simp [weight_nonneg]
    · rw [paddingMass_eq_sum]
      exact Finset.sum_le_sum fun t _ => by split <;> simp [weight_nonneg]
  change _ ≤ ∑ d ∈ D, (1 / (d : ℝ)) * W d ∧ _
  constructor
  · calc
      _ = ∑ d ∈ D, (1 / (d : ℝ)) * (paddingMass Q / 2) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (bound d hd).1 (by positivity)
  · calc
      _ ≤ ∑ d ∈ D, (1 / (d : ℝ)) * paddingMass Q :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (bound d hd).2 (by positivity)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]

end

end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelection
namespace AllScalesEPSElliott

open Finset Real

noncomputable section

def effectiveBandMass (P : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, r p / p

def bandDefect (P : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (1 - r p) / p

def effectivePaddingMass (Q : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ p ∈ Q, (1 + 4 * r p / p)

theorem effectiveBandMass_add_defect (P : Finset ℕ) (r : ℕ → ℝ) :
    effectiveBandMass P r + bandDefect P r = primeMass P := by
  rw [effectiveBandMass,bandDefect,primeMass,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

theorem sum_bandDefect_le (S : Finset ℕ) (P : ℕ → Finset ℕ) (R : Finset ℕ)
    (hP : ∀ i ∈ S, P i ⊆ R) (hd : (S : Set ℕ).PairwiseDisjoint P)
    (r₁ r₂ : ℕ → ℝ) (h₁ : ∀ p ∈ R, r₁ p ∈ Set.Icc 0 1)
    (h₂ : ∀ p ∈ R, r₂ p ∈ Set.Icc 0 1) :
    ∑ i ∈ S, bandDefect (P i) (fun p => r₁ p * r₂ p) ≤
      bandDefect R r₁ + bandDefect R r₂ := by
  dsimp only [bandDefect]
  rw [← Finset.sum_biUnion hd, ← sum_add_distrib]
  have hsub : S.biUnion P ⊆ R := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact hP i hi hp
  refine (sum_le_sum (g := fun p : ℕ => (1 - r₁ p) / p + (1 - r₂ p) / p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro p hp
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (h₁ _ (hsub hp)).2)
      (sub_nonneg.mpr (h₂ _ (hsub hp)).2)]
  · intro p hp _
    exact add_nonneg (div_nonneg (sub_nonneg.mpr (h₁ _ hp).2) (Nat.cast_nonneg p))
      (div_nonneg (sub_nonneg.mpr (h₂ _ hp).2) (Nat.cast_nonneg p))

theorem selected_band_count (L W : ℝ) :
    bandCount L W / 2 = ⌊log L / (2400 * W)⌋₊ := by
  unfold bandCount
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  ring

theorem good_band_selection {L W : ℝ} (hW : 10 ≤ W) (hM : 25 ≤ bandCount L W)
    (E : ℕ → ℝ) (hE : ∀ i < bandCount L W, 0 ≤ E i)
    (hs : ∑ i ∈ range (bandCount L W), E i ≤ 2 * (1 / (200000 * W)) * log L) :
    let M := bandCount L W
    let bad := (range M).filter (fun i => W / 100 < E i)
    8 * bad.card ≤ M ∧ ∃ S ⊆ range M, S.card = M / 2 ∧ ∀ i ∈ S, E i ≤ W / 100 := by
  intro M bad
  have hWpos : 0 < W := by linarith only [hW]
  have hbad : bad ⊆ range M := filter_subset _ _
  have hsum : bad.card * (W / 100) ≤ ∑ i ∈ range M, E i := by
    calc
      _ = ∑ _i ∈ bad, W / 100 := by simp
      _ ≤ ∑ i ∈ bad, E i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hbad fun i hi _ => hE i (mem_range.mp hi)
  have hx : log L < ((M : ℝ)+1)*(1200*W) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (log L / (1200*W)))
  have H := mul_le_mul_of_nonneg_right (hsum.trans hs) (show 0 ≤ 200000*W by positivity)
  have hx' : (bad.card:ℝ)*W*W ≤ (6/5:ℝ)*((M:ℝ)+1)*W := by
    field_simp at H
    nlinarith only [H,hx]
  have hcount := le_of_mul_le_mul_right hx' hWpos
  have hm : (25:ℝ) ≤ M := by exact_mod_cast hM
  have hb : 8*bad.card ≤ M := by
    exact_mod_cast (show 8*(bad.card:ℝ) ≤ M by
      nlinarith only [hm,hcount,mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg bad.card)])
  refine ⟨hb,?_⟩
  have hcard := card_sdiff_of_subset hbad
  rw [card_range] at hcard
  obtain ⟨S,hS,heq⟩ := exists_subset_card_eq (show M / 2 ≤ ((range M) \ bad).card by omega)
  refine ⟨S,fun i hi => (mem_sdiff.mp (hS hi)).1,heq,?_⟩
  intro i hi
  obtain ⟨hr,hn⟩ := mem_sdiff.mp (hS hi)
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hr,h⟩)

theorem good_band_euler_ratio (S : Finset ℕ) (P : ℕ → Finset ℕ) (r : ℕ → ℝ)
    {W : ℝ} (hW : 0 < W) (hV : ∀ i ∈ S, W ≤ primeMass (P i))
    (hE : ∀ i ∈ S, bandDefect (P i) r ∈ Set.Icc 0 (W/100)) :
    log ((∏ i ∈ S, primeMass (P i)) / ∏ i ∈ S, effectiveBandMass (P i) r) ≤
      100 / (99*W) * ∑ i ∈ S, bandDefect (P i) r := by
  have he (i : ℕ) (hi : i ∈ S) : 0 < effectiveBandMass (P i) r := by
    linarith only [effectiveBandMass_add_defect (P i) r, hV i hi,(hE i hi).2,hW]
  rw [Real.log_div (prod_pos fun i hi => hW.trans_le (hV i hi)).ne' (prod_pos he).ne',
    Real.log_prod (fun i hi => (hW.trans_le (hV i hi)).ne'),
    Real.log_prod (fun i hi => (he i hi).ne'), ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  have hv := hV i hi
  have hd := hE i hi
  have heq := effectiveBandMass_add_defect (P i) r
  rw [← Real.log_div (hW.trans_le hv).ne' (he i hi).ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hW.trans_le hv) (he i hi))).trans
  rw [div_sub_one (he i hi).ne', ← heq, add_sub_cancel_left, div_le_iff₀ (he i hi)]
  have hh : 99*W ≤ 100*effectiveBandMass (P i) r := by linarith only [hd.2,hv,heq]
  have ht := mul_le_mul_of_nonneg_right hh hd.1
  field_simp
  linarith only [ht]

theorem padding_euler_ratio (Q : Finset ℕ) (r : ℕ → ℝ)
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p ∈ Q, r p ∈ Set.Icc 0 1) :
    log (paddingMass Q / effectivePaddingMass Q r) =
        ∑ p ∈ Q, log (1 + 4*(1-r p)/((p:ℝ)+4*r p)) ∧
    log (paddingMass Q / effectivePaddingMass Q r) ≤ 4 * bandDefect Q r := by
  have hp (p : ℕ) (h : p ∈ Q) : 0 < (p:ℝ) := by exact_mod_cast hQ p h
  have he (p : ℕ) (h : p ∈ Q) : 0 < 1 + 4*r p/(p:ℝ) := by
    have := (hr p h).1
    positivity
  have heq : log (paddingMass Q / effectivePaddingMass Q r) =
      ∑ p ∈ Q, log (1 + 4*(1-r p)/((p:ℝ)+4*r p)) := by
    rw [paddingMass,effectivePaddingMass,← prod_div_distrib,
      Real.log_prod (fun p h => div_ne_zero (by positivity) (he p h).ne')]
    apply sum_congr rfl
    intro p h
    congr 1
    have hr0 := (hr p h).1
    have hpos := hp p h
    have hp' : 0 < (p:ℝ)+4*r p := by positivity
    field_simp
    ring
  refine ⟨heq,?_⟩
  rw [heq, bandDefect, mul_sum]
  apply sum_le_sum
  intro p h
  have hp0 := hp p h
  have hr0 := (hr p h).1
  have hd := sub_nonneg.mpr (hr p h).2
  have hp' : 0 < (p:ℝ)+4*r p := by positivity
  calc
    _ ≤ (1 + 4*(1-r p)/((p:ℝ)+4*r p))-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = 4*((1-r p)/((p:ℝ)+4*r p)) := by ring
    _ ≤ _ := by gcongr; linarith only [hr0]

theorem effective_product_lower (S : Finset ℕ) (P : ℕ → Finset ℕ) (Q : Finset ℕ)
    (r : ℕ → ℝ) {W L lam : ℝ} (hW : 10 ≤ W) (hL : 1 ≤ L) (hlam : 0 ≤ lam)
    (hV : ∀ i ∈ S, W ≤ primeMass (P i))
    (hE : ∀ i ∈ S, bandDefect (P i) r ∈ Set.Icc 0 (W/100))
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p ∈ Q, r p ∈ Set.Icc 0 1)
    (hS : ∑ i ∈ S, bandDefect (P i) r ≤ 2*lam*log L)
    (hq : bandDefect Q r ≤ 2*lam*log L) :
    let V := ∏ i ∈ S, primeMass (P i)
    let Ve := ∏ i ∈ S, effectiveBandMass (P i) r
    0 < L^(-11*lam) * (paddingMass Q*V) ∧
      L^(-11*lam) * (paddingMass Q*V) ≤ effectivePaddingMass Q r * Ve := by
  intro V Ve
  have hWp : 0 < W := by linarith only [hW]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hpV : 0 < V := prod_pos fun i hi => hWp.trans_le (hV _ hi)
  have hpE : 0 < Ve := by
    apply prod_pos
    intro i hi
    linarith only [effectiveBandMass_add_defect (P i) r, hWp,(hE i hi).2,hV i hi]
  have hps : 0 < paddingMass Q := prod_pos fun p _ => by positivity
  have hpe : 0 < effectivePaddingMass Q r := by
    apply prod_pos
    intro p hp
    have := (hr p hp).1
    positivity
  have hlog := good_band_euler_ratio S P r hWp hV hE
  change log (V/Ve) ≤ _ at hlog
  have hs := (padding_euler_ratio Q r hQ hr).2
  have hcoef : 100/(99*W) ≤ 3/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hW]
  have hsum := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 100/(99*W))
  have hcoef' := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hlam) (Real.log_nonneg hL))
  have hp' := mul_pos (rpow_pos_of_pos hLp (-11*lam)) (mul_pos hps hpV)
  refine ⟨hp',(Real.log_le_log_iff hp' (mul_pos hpe hpE)).mp ?_⟩
  rw [Real.log_mul (rpow_pos_of_pos hLp _).ne' (mul_pos hps hpV).ne',
    Real.log_mul hps.ne' hpV.ne',Real.log_mul hpe.ne' hpE.ne',Real.log_rpow hLp]
  rw [Real.log_div hpV.ne' hpE.ne'] at hlog
  rw [Real.log_div hps.ne' hpe.ne'] at hs
  linarith only [hs,hlog,hsum,hcoef',hq]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionPrimeSums
namespace AllScalesEPSElliott

open Real Filter Finset MeasureTheory
open scoped Topology

noncomputable section

private def classCoeff (ones : Bool) (n : ℕ) : ℝ :=
  if n.Prime ∧ decide (n % 5 = 1) = ones then log n else 0

private def density (ones : Bool) : ℝ := if ones then 1/4 else 3/4

private theorem classCoeff_sum (ones : Bool) (x : ℝ) :
    ∑ n ∈ Icc 0 ⌊x⌋₊, classCoeff ones n = thetaModFive ones x := by
  unfold thetaModFive primesTo classCoeff
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp [Nat.mem_primesLE, and_left_comm,and_assoc,and_comm]

private theorem uniform_theta (h : ModFiveThetaInput) :
    ∀ᶠ x : ℝ in atTop, ∀ ones : Bool, |thetaModFive ones x - density ones*x| ≤ x/100 := by
  obtain ⟨c,hc,B,hB,hθ⟩ := h.estimate
  have ht := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (100*B/c)
  filter_upwards [hθ,ht,eventually_ge_atTop (1:ℝ)] with x hx hbig hx1 ones
  change 100*B/c ≤ √(log x) at hbig
  have hE : 100*B ≤ exp (c*√(log x)) := by
    have hb := (div_le_iff₀ hc).mp hbig
    linarith only [hb,Real.add_one_le_exp (c*√(log x))]
  refine (hx ones).trans ?_
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right hE (by linarith only [hx1] : 0 ≤ x)]

private theorem class_weight_comparison (ones : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hθ : ∀ x ∈ Set.Icc a b, |thetaModFive ones x-density ones*x| ≤ x/100)
    (hfd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hfi : IntegrableOn (deriv f) (Set.Icc a b))
    (hn : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ deriv f x ≤ 0) :
    |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * classCoeff ones n) -
      density ones * (∫ x in a..b, f x)| ≤ ((∫ x in a..b, f x) + 2*a*f a)/100 := by
  let C := density ones
  let D := fun x => deriv f x * x
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi
  have hiD : IntervalIntegrable D volume a b := hi.mul_continuousOn continuousOn_id
  have hiθ : IntervalIntegrable (fun x => deriv f x * thetaModFive ones x) volume a b := by
    simp_rw [← classCoeff_sum]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc (classCoeff ones) ha hfi)
  have hsum := sum_mul_eq_sub_sub_integral_mul (classCoeff ones) ha hab hfd hfi
  simp_rw [classCoeff_sum] at hsum
  rw [← intervalIntegral.integral_of_le hab] at hsum
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) := (hfd x (Set.uIcc_of_le hab ▸ hx)).hasDerivAt
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hi intervalIntegrable_const
  simp only [mul_one,id_eq] at hI
  have hlow := intervalIntegral.integral_mono_on hab ((hiD.const_mul (C+1/100))) hiθ
    (fun x hx => by
      change (C+1/100)*(deriv f x*x) ≤ deriv f x*thetaModFive ones x
      have hh := (abs_le.mp (hθ x hx)).2
      have := mul_le_mul_of_nonpos_left
        (show thetaModFive ones x ≤ (C+1/100)*x by dsimp [C]; linarith only [hh]) (hn x hx).2
      linarith only [this])
  have hhigh := intervalIntegral.integral_mono_on hab hiθ ((hiD.const_mul (C-1/100)))
    (fun x hx => by
      change deriv f x*thetaModFive ones x ≤ (C-1/100)*(deriv f x*x)
      have hh := (abs_le.mp (hθ x hx)).1
      have := mul_le_mul_of_nonpos_left
        (show (C-1/100)*x ≤ thetaModFive ones x by dsimp [C]; linarith only [hh]) (hn x hx).2
      linarith only [this])
  rw [intervalIntegral.integral_const_mul] at hlow hhigh
  have hend (x : ℝ) (hx : x ∈ Set.Icc a b) :
      -(f x*x/100) ≤ f x*(thetaModFive ones x-C*x) ∧
        f x*(thetaModFive ones x-C*x) ≤ f x*x/100 := by
    have hh := abs_le.mp (hθ x hx)
    exact ⟨by dsimp [C]; linarith only [mul_le_mul_of_nonneg_left hh.1 (hn x hx).1],
      by dsimp [C]; linarith only [mul_le_mul_of_nonneg_left hh.2 (hn x hx).1]⟩
  have hb := hend b ⟨hab,le_rfl⟩
  have ha' := hend a ⟨le_rfl,hab⟩
  change ∫ t in a..b, f t = f b*b-f a*a-∫ t in a..b, D t at hI
  rw [hsum,hI,abs_le]
  change _ ≤ _ - C*_ ∧ _ - C*_ ≤ _
  constructor <;> linarith only [ha'.1,ha'.2,hb.1,hb.2,hlow,hhigh]

private def recWeight (x : ℝ) := (x * log x)⁻¹

private theorem recWeight_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt recWeight (-(log x+1)/(x*log x)^2) x := by
  have hp := zero_lt_one.trans hx
  convert ((hasDerivAt_id x).mul (hasDerivAt_log hp.ne')).inv
    (mul_pos hp (log_pos hx)).ne' using 1
  · rfl
  · dsimp
    field_simp

private theorem recWeight_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, recWeight t) = log (log b) - log (log a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => log (log x))
  · intro x hx
    have hx1 := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
    have hh := (hasDerivAt_log (log_pos hx1).ne').comp x (hasDerivAt_log (zero_lt_one.trans hx1).ne')
    simpa [recWeight,mul_comm, Function.comp_def] using hh
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.mul (continuousOn_id.log (fun x hx =>
      (zero_lt_one.trans (ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1)).ne'))).inv₀
      fun x hx => by
        have hx1 := ha.trans_le (Set.uIcc_of_le hab ▸ hx : x ∈ Set.Icc a b).1
        exact (mul_pos (zero_lt_one.trans hx1) (log_pos hx1)).ne'

def modFiveInterval (ones : Bool) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n => n.Prime ∧ decide (n % 5=1) = ones

theorem modFive_interval_reciprocal (h : ModFiveThetaInput) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ ones : Bool,
      |primeMass (modFiveInterval ones a b) -
        (if ones then 1/4 else 3/4)*(log (log b)-log (log a))| ≤
      ((log (log b)-log (log a))+2)/100 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (uniform_theta h)
  filter_upwards [eventually_ge_atTop x₀,eventually_ge_atTop (exp 1)] with a hax ha b hab ones
  have ha1 : 1 < a := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le ha
  have hx1 {x : ℝ} (hx : x ∈ Set.Icc a b) := ha1.trans_le hx.1
  have hc : ContinuousOn (deriv recWeight) (Set.Icc a b) := by
    have hl : ContinuousOn log (Set.Icc a b) :=
      continuousOn_id.log (fun x hx => (zero_lt_one.trans (hx1 hx)).ne')
    apply ContinuousOn.congr (f := fun x => -(log x + 1)/(x*log x)^2) _ (fun x hx => (recWeight_deriv (hx1 hx)).deriv)
    exact (hl.add continuousOn_const).neg.div ((continuousOn_id.mul hl).pow 2)
      fun x hx => pow_ne_zero 2 (mul_pos (zero_lt_one.trans (hx1 hx)) (log_pos (hx1 hx))).ne'
  have hh := class_weight_comparison ones (zero_lt_one.trans ha1).le hab recWeight
    (fun x hx => hx₀ x (hax.trans hx.1) ones)
    (fun x hx => (recWeight_deriv (hx1 hx)).differentiableAt) hc.integrableOn_Icc
    (fun x hx => by
      rw [(recWeight_deriv (hx1 hx)).deriv]
      have := (log_pos (hx1 hx)).le
      constructor
      · exact inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans (hx1 hx)).le this)
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) (sq_nonneg _))
  have hsum : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, recWeight n * classCoeff ones n) =
      primeMass (modFiveInterval ones a b) := by
    rw [primeMass,modFiveInterval,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hh : n.Prime ∧ decide (n % 5=1) = ones
    · have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hh.1.one_lt)
      simp [classCoeff,hh,recWeight]
      field_simp
    · simp [classCoeff,hh]
  rw [hsum,recWeight_integral ha1 hab] at hh
  refine hh.trans ?_
  have hla : 1 ≤ log a := (le_log_iff_exp_le (zero_lt_one.trans ha1)).mpr ha
  have ha0 := zero_lt_one.trans ha1
  have hal : a * recWeight a = (log a)⁻¹ := by unfold recWeight; field_simp
  linarith only [show 2*a*recWeight a ≤ 2 by
    rw [mul_assoc,hal]; linarith only [inv_le_one_of_one_le₀ hla]]

theorem modFive_interval_log_weight (h : ModFiveThetaInput) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, ∀ ones : Bool,
      |(∑ p ∈ modFiveInterval ones a b, log p / p) -
        (if ones then 1/4 else 3/4)*(log b-log a)| ≤ ((log b-log a)+2)/100 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (uniform_theta h)
  filter_upwards [eventually_ge_atTop x₀,eventually_gt_atTop (0:ℝ)] with a hax ha b hab ones
  have hp {x : ℝ} (hx : x ∈ Set.Icc a b) := ha.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt (fun t : ℝ => t⁻¹) (-(x^2)⁻¹) x := by
    convert (hasDerivAt_id x).inv (hp hx).ne' using 1
    · rfl
    · simp [div_eq_mul_inv]
  have H : ContinuousOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) :=
    (((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hp hx).ne')).neg).congr
      (fun x hx => (hd x hx).deriv)
  have hh := class_weight_comparison ones ha.le hab (fun t : ℝ => t⁻¹)
    (fun x hx => hx₀ x (hax.trans hx.1) ones) (fun x hx => (hd x hx).differentiableAt)
    H.integrableOn_Icc (fun x hx => ⟨inv_nonneg.mpr (hp hx).le,
      (hd x hx).deriv ▸ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))⟩)
  rw [integral_inv_of_pos ha (ha.trans_le hab), log_div (ha.trans_le hab).ne' ha.ne'] at hh
  have heq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n:ℝ)⁻¹ * classCoeff ones n) =
      ∑ p ∈ modFiveInterval ones a b, log p / p := by
    rw [modFiveInterval,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime ∧ decide (n % 5=1) = ones <;> simp [classCoeff,h,div_eq_mul_inv,mul_comm]
  simpa [heq, density, mul_assoc,ha.ne'] using hh

end
end AllScalesEPSElliott
