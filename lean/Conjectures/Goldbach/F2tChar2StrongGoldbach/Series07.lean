import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27a3ALocalPhaseAnd3StepFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2ABinPackAndRankinFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27b2CSplitAndRegimesFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series06
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

-- Adapted for this bundle from SuperPolyChar2.Part64EvenRowScale. See entry for licenses and changes.
section Part64EvenRowScale
namespace SuperPolyChar2.Part64

open Polynomial Finset UniqueFactorizationMonoid
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_factors_scale {c : K} {D : K[X]} (hc : c ≠ 0) (hD : D ≠ 0) :
    normalizedFactors (C c*D) = normalizedFactors D := by
  rw [normalizedFactors_mul (C_ne_zero.mpr hc) hD,
    normalizedFactors_of_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),zero_add]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_oddModulus_support {D : K[X]} (hD : D ≠ 0) :
    irredSuppK (oddModulus D) = irredSuppK D ∧
      sqfreePartK (oddModulus D) = sqfreePartK D ∧ sqfullPartK (oddModulus D) = sqfullPartK D := by
  have hc : D.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hD)
  have heq := goldbachEvenRow_factors_scale hc hD
  simp [oddModulus,irredSuppK,sqfreePartK,sqfullPartK,multK,heq]

set_option maxHeartbeats 4000000 in
private theorem goldbachEvenRow_cube_scaling {L : Type*} [Field L] {s : L}
    (hs : s ≠ 0) (a b t d : L) :
    (s*b+t*(s*d))^3/((s*d)^2*(s*a+t^2*(s*b))) =
      (b+t*d)^3/(d^2*(a+t^2*b)) := by
  calc
    _ = (s^3*((b+t*d)^3))/(s^3*(d^2*(a+t^2*b))) := by congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero _ hs)

set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_localPhase_scale (P D E : K[X]) {c : K} (hc : c ≠ 0)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    localPhiSimpleK P (C c*D) (split0K (C c*E)) (split1K (C c*E)) =
      localPhiSimpleK P D (split0K E) (split1K E) := by
  let s : AdjoinRoot P := AdjoinRoot.mk P (C (sqrtK c))
  have hs : s ≠ 0 :=
    ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ((sqrtK_eq_zero_iff c).not.mpr hc))).map
      (AdjoinRoot.mk P)).ne_zero
  simp only [localPhiSimpleK,dLocalK,split0K_C_mul,split1K_C_mul,map_mul]
  apply congrArg (trEF2 P)
  exact goldbachEvenRow_cube_scaling hs _ _ _ _

set_option maxHeartbeats 4000000 in
private theorem goldbachEvenRow_chiAux_scale (P D E : K[X]) {c : K} (hc : c ≠ 0)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    chiMultiPKaux P (C c*D) {0} (splitPairK (C c*E)) =
      chiMultiPKaux P D {0} (splitPairK E) := by
  have hSet : poleSetK P ({0}:Finset K[X]) = ({0}:Finset (AdjoinRoot P)) := by
    simp [poleSetK,etaLocalK]
  have hMul : P ∣ C c*E ↔ P ∣ E := by
    constructor
    · intro hd
      have h := dvd_mul_of_dvd_right hd (C c⁻¹)
      rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h
    · exact fun hd => dvd_mul_of_dvd_right hd _
  have hGate : poleCoordK P (splitPairK (C c*E)) ∈ poleSetK P {0} ↔
      poleCoordK P (splitPairK E) ∈ poleSetK P {0} := by
    simp only [hSet,mem_singleton,poleCoordK_eq_zero_iff,frobNormMapK_splitPairK,hMul]
  simp only [chiMultiPKaux,hGate,sum_singleton,split0K_zero,split1K_zero,add_zero]
  simp only [splitPairK]
  rw [goldbachEvenRow_localPhase_scale P D E hc]

set_option maxHeartbeats 4000000 in
theorem goldbachEvenRow_chi_scale (P D E : K[X]) {c : K} (hc : c ≠ 0) :
    chiMultiPK (C c*D) {0} P (splitPairK (C c*E)) =
      chiMultiPK D {0} P (splitPairK E) := by
  by_cases hP : Irreducible P
  · let _ : Fact (Irreducible P) := ⟨hP⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    simp only [chiMultiPK,dite_eq_left hP]
    exact goldbachEvenRow_chiAux_scale P D E hc
  · simp only [chiMultiPK,dite_eq_right hP]

end
end SuperPolyChar2.Part64

end Part64EvenRowScale

-- Adapted for this bundle from SuperPolyChar2.Part46dSemiprimeStrip. See entry for licenses and changes.
section Part46dSemiprimeStrip
namespace SuperPolyChar2.Part46d

open Polynomial UniqueFactorizationMonoid Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part46a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
noncomputable def stripLayer (K : Type*) [Field K] [Fintype K] (n k : ℕ) : Finset K[X] :=
  ((monicIrredFinsetK K k) ×ˢ (monicIrredFinsetK K (n-k))).image (fun t => t.1*t.2)

set_option maxHeartbeats 4000000 in
noncomputable def stripPolynomials (K : Type*) [Field K] [Fintype K] (n y : ℕ) : Finset K[X] :=
  (Icc (y+1) (n/2)).biUnion (stripLayer K n)

set_option maxHeartbeats 4000000 in
private theorem ordered_pair_mem {P Q : K[X]} {n y : ℕ}
    (hP : P.Monic) (iP : Irreducible P) (hQ : Q.Monic) (iQ : Irreducible Q)
    (hd : P.natDegree + Q.natDegree = n) (hy : y < P.natDegree)
    (ho : P.natDegree ≤ Q.natDegree) :
    P*Q ∈ stripPolynomials K n y := by
  classical
  apply mem_biUnion.mpr
  refine ⟨P.natDegree, mem_Icc.mpr ⟨hy, by omega⟩, mem_image.mpr ?_⟩
  exact ⟨(P,Q), mem_product.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨hP,iP,rfl⟩,
    mem_monicIrredFinsetK_iff.mpr ⟨hQ,iQ,by change Q.natDegree = n-P.natDegree; omega⟩⟩, rfl⟩

set_option maxHeartbeats 4000000 in
theorem mem_stripPolynomials {F : K[X]} {n y : ℕ} :
    F ∈ stripPolynomials K n y ↔ F.Monic ∧ F.natDegree = n ∧ Strip y F := by
  classical
  constructor
  · intro h
    obtain ⟨k,hk,ht⟩ := mem_biUnion.mp h
    obtain ⟨⟨P,Q⟩,hpq,rfl⟩ := mem_image.mp ht
    obtain ⟨hP,hQ⟩ := mem_product.mp hpq
    obtain ⟨hmP,hiP,hdP⟩ := mem_monicIrredFinsetK_iff.mp hP
    obtain ⟨hmQ,hiQ,hdQ⟩ := mem_monicIrredFinsetK_iff.mp hQ
    change P.natDegree = k at hdP
    change Q.natDegree = n-k at hdQ
    obtain ⟨hky,hkn⟩ := mem_Icc.mp hk
    have hs : normalizedFactors (P*Q) = {P,Q} := by
      rw [normalizedFactors_mul hmP.ne_zero hmQ.ne_zero, normalizedFactors_irreducible hiP,
        normalizedFactors_irreducible hiQ, hmP.normalize_eq_self, hmQ.normalize_eq_self]
      simp
    change (P*Q).Monic ∧ (P*Q).natDegree = n ∧ Strip y (P*Q)
    refine ⟨hmP.mul hmQ, by rw [natDegree_mul hmP.ne_zero hmQ.ne_zero]; change P.natDegree + Q.natDegree = n; omega,
      by simp [hs], ?_⟩
    intro R hR
    rw [hs] at hR
    have hR : R = P ∨ R = Q := by simpa using hR
    rcases hR with rfl | rfl <;> omega
  · rintro ⟨hm,hd,hc,hr⟩
    obtain ⟨P,Q,hs⟩ := Multiset.card_eq_two.mp hc
    have hP : P ∈ normalizedFactors F := by simp [hs]
    have hQ : Q ∈ normalizedFactors F := by simp [hs]
    obtain ⟨hiP,hmP,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hP
    obtain ⟨hiQ,hmQ,_⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ
    have hpq : P*Q = F := by
      simpa [hm.leadingCoeff,hs] using leadingCoeff_mul_prod_normalizedFactors F
    have hdeg : P.natDegree+Q.natDegree=n := by
      rw [← natDegree_mul hmP.ne_zero hmQ.ne_zero, hpq,hd]
    rcases le_total P.natDegree Q.natDegree with ho | ho
    · rw [← hpq]
      exact ordered_pair_mem hmP hiP hmQ hiQ hdeg (hr P hP) ho
    · rw [← hpq, mul_comm]
      exact ordered_pair_mem hmQ hiQ hmP hiP (by omega) (hr Q hQ) ho

set_option maxHeartbeats 4000000 in
theorem strip_count (K : Type*) [Field K] [Fintype K] [CharP K 2] (n y : ℕ) :
    (y+1)^2 * (stripPolynomials K n y).card ≤ (n/2-y) * (qK K)^n := by
  classical
  have hbound (k : ℕ) (hk : k ∈ Icc (y+1) (n/2)) :
      (y+1)^2 * (stripLayer K n k).card ≤ (qK K)^n := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
    have hcount : (stripLayer K n k).card ≤ Iq K k * Iq K (n-k) := by
      simpa only [stripLayer, card_product, Iq] using (card_image_le (s :=
        (monicIrredFinsetK K k) ×ˢ (monicIrredFinsetK K (n-k))) (f:=fun t => t.1*t.2))
    have hs : (y+1)^2 ≤ k*(n-k) := by
      rw [pow_two]
      exact Nat.mul_le_mul hlo (by omega)
    calc
      _ ≤ (k * (n-k)) * (Iq K k * Iq K (n-k)) := Nat.mul_le_mul hs hcount
      _ = (k*Iq K k)*((n-k)*Iq K (n-k)) := by ring
      _ ≤ (qK K)^k * (qK K)^(n-k) := Nat.mul_le_mul
        (Iq_upper_bound (K:=K) (by omega)) (Iq_upper_bound (K:=K) (by omega))
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (y+1)^2 * ∑ k ∈ Icc (y+1) (n/2), (stripLayer K n k).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ k ∈ Icc (y+1) (n/2), (y+1)^2 * (stripLayer K n k).card := mul_sum ..
    _ ≤ ∑ _k ∈ Icc (y+1) (n/2), (qK K)^n := sum_le_sum hbound
    _ = _ := by simp [Nat.card_Icc]

set_option maxHeartbeats 4000000 in
theorem strip_prime_ratio (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) (y : ℕ) :
    ((stripPolynomials K n y).card : ℝ) / Iq K n ≤
      2 * n * ((n/2-y : ℕ) : ℝ) / ((y+1 : ℕ) : ℝ)^2 := by
  have hq : 0 < qK K ^ n := pow_pos (by have := two_le_qK (K:=K); omega) _
  have hlow := Iq_lower_bound (K:=K) hn
  have hI : 0 < Iq K n := by
    by_contra! h
    have hh := hq.trans_le hlow
    rw [Nat.eq_zero_of_le_zero h, mul_zero, mul_zero] at hh
    exact Nat.lt_irrefl _ hh
  have h : (y+1)^2 * (stripPolynomials K n y).card ≤
      (n/2-y) * (2*(n*Iq K n)) :=
    (strip_count K n y).trans (Nat.mul_le_mul_left _ hlow)
  have hcast : ((y+1 : ℕ) : ℝ)^2 * (stripPolynomials K n y).card ≤
      ((n/2-y : ℕ) : ℝ) * (2*((n:ℝ)*Iq K n)) := by exact_mod_cast h
  apply (div_le_div_iff₀ (by exact_mod_cast hI) (by positivity)).mpr
  linarith

end SuperPolyChar2.Part46d

end Part46dSemiprimeStrip

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoRankin. See entry for licenses and changes.
section Part63S86CaseTwoRankin
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
def smoothSupport (y : ℝ) (F : K[X]) : Finset K[X] :=
  (irredSuppK F).filter (fun P => (P.natDegree:ℝ) < y)

set_option maxHeartbeats 4000000 in
def smoothPart (y : ℝ) (F : K[X]) : K[X] :=
  ∏ P ∈ smoothSupport y F, P ^ multK F P

set_option maxHeartbeats 4000000 in
theorem smoothPart_monic (y : ℝ) (F : K[X]) : (smoothPart y F).Monic := by
  apply monic_prod_of_monic
  intro P hp
  exact (monic_of_mem_irredSuppK (mem_filter.mp hp).1).pow _

set_option maxHeartbeats 4000000 in
theorem smoothPart_degree (y : ℝ) (F : K[X]) :
    (smoothPart y F).natDegree = ∑ P ∈ smoothSupport y F, P.natDegree * multK F P := by
  rw [smoothPart, natDegree_prod_of_monic (smoothSupport y F) (fun P => P ^ multK F P) (fun _ hp =>
    (monic_of_mem_irredSuppK (mem_filter.mp hp).1).pow _)]
  exact sum_congr rfl (fun P hp => by simpa only [Nat.mul_comm] using (monic_of_mem_irredSuppK (mem_filter.mp hp).1).natDegree_pow (multK F P))

set_option maxHeartbeats 4000000 in
theorem smoothPart_degree_le_distinct_add_sqfull (y : ℝ) (F : K[X]) :
    (smoothPart y F).natDegree ≤
    (∑ P ∈ smoothSupport y F, P.natDegree) + (sqfullPartK F).natDegree := by
  rw [smoothPart_degree, sqfullPartK,
    natDegree_prod_of_monic _ _ (fun _ hp =>
      (monic_of_mem_irredSuppK (mem_filter.mp hp).1).pow _)]
  have H {P : K[X]} (hp : P ∈ irredSuppK F) : (P ^ multK F P).natDegree =
      P.natDegree * multK F P :=
    by simpa only [Nat.mul_comm] using (monic_of_mem_irredSuppK hp).natDegree_pow (multK F P)

  rw [smoothSupport, sum_filter]
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro P hp
  rw [H hp]
  split_ifs with hs hr
  · exact Nat.le_add_left _ _
  · have he : multK F P = 1 := by
      have := multK_pos_of_mem_irredSuppK hp
      omega
    simp [he]
  · positivity
  · rfl

set_option maxHeartbeats 4000000 in
theorem heavy_rankin (F : K[X]) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hd : 0 < δ)
    (hqf : ((sqfullPartK F).natDegree:ℝ) ≤ δ*n)
    (hU : (2:ℝ)/5*n < ((smoothPart (δ*n) F).natDegree:ℝ)) :
    1 ≤ Real.exp (-(1:ℝ)/(25*δ)) * Real.exp (1/10) *
      ∏ P ∈ smoothSupport (δ*n) F, Real.exp ((P.natDegree:ℝ)/(10*δ*n)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hδn : 0 < δ*(n:ℝ) := mul_pos hd hnR
  have HS : ((smoothPart (δ*n) F).natDegree:ℝ) ≤
      (∑ P ∈ smoothSupport (δ*n) F, (P.natDegree:ℝ)) + ((sqfullPartK F).natDegree:ℝ) := by
    exact_mod_cast smoothPart_degree_le_distinct_add_sqfull (δ*n) F
  have hS : (2:ℝ)/5*n - δ*n ≤ ∑ P ∈ smoothSupport (δ*n) F, (P.natDegree:ℝ) := by
    linarith only [HS,hU,hqf]
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.one_le_exp
  simp_rw [div_eq_mul_inv, ← sum_mul]
  have h := mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr
    (show 0 ≤ (10:ℝ)*δ*n by positivity))
  have e : ((2:ℝ)/5*n - δ*n)*((10:ℝ)*δ*n)⁻¹ = 1/(25*δ) - 1/10 := by
    field_simp
    ring
  rw [e] at h
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  linarith only [h]

set_option maxHeartbeats 4000000 in
theorem heavy_rankin_factor_lt_two {d : ℕ} {y : ℝ} (hy : 0 < y) (hd : (d:ℝ) < y) :
    Real.exp ((d:ℝ)/(10*y)) < 2 := by
  have E : (d:ℝ)/(10*y) ≤ 1/10 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply (Real.exp_le_exp.mpr E).trans_lt
  calc
    Real.exp (1/10:ℝ) ≤ 1/(1-(1/10:ℝ)) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ < 2 := by norm_num

set_option maxHeartbeats 4000000 in
theorem heavy_rankin_absorb (A : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^A * Real.exp (- x / 25) ≤ (A.factorial:ℝ) * 100^A * Real.exp (-3*x/100) := by
  have he := Real.pow_div_factorial_le_exp (x/100) (by positivity) A
  have hF : 0 < (A.factorial:ℝ) := by exact_mod_cast A.factorial_pos
  have hp := (div_le_iff₀ hF).mp he
  have H := mul_le_mul_of_nonneg_right hp (show 0 ≤ (100:ℝ)^A by positivity)
  rw [div_pow, div_mul_cancel₀ _ (by positivity : (100:ℝ)^A ≠ 0)] at H
  calc
    _ ≤ (Real.exp (x/100) * (A.factorial:ℝ) * 100^A) * Real.exp (-x/25) :=
      mul_le_mul_of_nonneg_right H (Real.exp_pos _).le
    _ = _ := by
      rw [show Real.exp (x/100)*(A.factorial:ℝ)*100^A*Real.exp (-x/25) =
        (A.factorial:ℝ)*100^A*(Real.exp (x/100)*Real.exp (-x/25)) by ring,
        ← Real.exp_add]
      congr 2
      ring

set_option maxHeartbeats 4000000 in
theorem heavy_crt_degree_budget {n a b c d : ℕ}
    (ha : 100*a ≤ n) (hb : 100*b ≤ n)
    (hc : 1000*c ≤ 12*n) (hd : 1000*d ≤ 12*n) :
    1000*(a+b+c+d) ≤ 44*n ∧ a+b+c+d ≤ n := by omega

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoRankin

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoPack. See entry for licenses and changes.
section Part63S86CaseTwoPack
namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem distinct_degree_le {F : K[X]} (f0 : F ≠ 0) {S : Finset K[X]}
    (hs : S ⊆ irredSuppK F) :
    (∑ P ∈ S, P.natDegree) ≤ F.natDegree := by
  have sm (P : K[X]) (hp : P∈ S) := monic_of_mem_irredSuppK (hs hp)
  have sd : (∏ P ∈ S,P) ∣ F :=
    (prod_monic_primes_dvd_iff_K sm (fun P hp => prime_of_mem_irredSuppK (hs hp)) F).mpr
      (fun P hp => (mem_irredSuppK_iff f0).mp (hs hp) |>.2.2)
  have he := natDegree_prod_of_monic S id sm
  simp only [id_eq] at he
  rw [←he]
  exact natDegree_le_of_dvd sd f0

set_option maxHeartbeats 4000000 in
private theorem prime_dvd_list_member {P : K[X]} (hp : Prime P) {l : List K[X]}
    (hd : P∣l.prod) : ∃ B∈ l, P∣B := by
  induction l with
  | nil => rw [List.prod_nil] at hd; exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_or_dvd hd with hl | hr
    · exact ⟨a,List.mem_cons_self,hl⟩
    · obtain ⟨B,hB,hD⟩ := ih hr
      exact ⟨B,List.mem_cons_of_mem _ hB,hD⟩

set_option maxHeartbeats 4000000 in
theorem short_pack_divisor {F : K[X]} (fm : F.Monic) {S : Finset K[X]}
    (hs : S ⊆ irredSuppK F) (sz : ∀ P∈ S, P.natDegree ≤ F.natDegree/100) :
    ∃ D : K[X], D.Monic ∧ Squarefree D ∧ D∣F ∧ D.natDegree ≤ F.natDegree/100 ∧
      irredSuppK D ⊆ S ∧ S.card ≤ 202*(irredSuppK D).card := by
  let W := F.natDegree/100
  let Ps := S.toList
  let Bs := greedyBinPackK W Ps
  have mon (P : K[X]) (hp : P ∈ Ps) := monic_of_mem_irredSuppK (hs (mem_toList.mp hp))
  have pr (P : K[X]) (hp : P ∈ Ps) := prime_of_mem_irredSuppK (hs (mem_toList.mp hp))
  have hprod : Ps.prod = ∏ P ∈ S,P := by simp [Ps,Finset.prod_toList]
  have hdvd : Bs.prod ∣ F := by
    rw [show Bs.prod = Ps.prod from greedyBinPackK_prod W Ps,hprod]
    exact (prod_monic_primes_dvd_iff_K (fun P hp => mon P (mem_toList.mpr hp))
      (fun P hp => pr P (mem_toList.mpr hp)) F).mpr
      (fun P hp => ((mem_irredSuppK_iff fm.ne_zero).mp (hs hp)).2.2)
  have Le : Bs.length ≤ 202 := by
    apply card_greedyBinPackK_le_two_mul_s (s:=101) (by decide) mon
    have degree : (Ps.map natDegree).sum ≤ F.natDegree := by
      rw [show (Ps.map natDegree).sum = ∑ P ∈ S,P.natDegree by
        simp [Ps]]
      exact distinct_degree_le fm.ne_zero hs
    dsimp only [W]
    omega
  have cov : S ⊆ Bs.toFinset.biUnion irredSuppK := by
    intro P hp
    have hp1 : P ∈ Ps := mem_toList.mpr hp
    have hpd : P ∣ Bs.prod := by
      rw [show Bs.prod = Ps.prod from greedyBinPackK_prod W Ps]
      exact List.dvd_prod hp1
    obtain ⟨D,hd,hPD⟩ := prime_dvd_list_member (pr P hp1) hpd
    exact mem_biUnion.mpr ⟨D,List.mem_toFinset.mpr hd,
      (mem_irredSuppK_iff (greedyBinPackK_monic mon D hd).ne_zero).mpr
        ⟨mon P hp1,(pr P hp1).irreducible,hPD⟩⟩
  by_cases h : Bs.toFinset.Nonempty
  · obtain ⟨D,hd,hl⟩ := exists_max_image Bs.toFinset (fun U => (irredSuppK U).card) h
    have hd' := List.mem_toFinset.mp hd
    have hDs : Squarefree D := by
      apply (squarefree_of_monic_prod_primes_K S (fun P hp => mon P (mem_toList.mpr hp))
        (fun P hp => pr P (mem_toList.mpr hp))).squarefree_of_dvd
      rw [←hprod,←greedyBinPackK_prod W Ps]
      exact List.dvd_prod hd'
    refine ⟨D,greedyBinPackK_monic mon D hd',hDs,(List.dvd_prod hd').trans hdvd,
      greedyBinPackK_cap mon (fun P hp => sz P (mem_toList.mp hp)) D hd',
      (fun P hp => mem_toList.mp (greedyBinPackK_irredSuppK_subset mon pr D hd' P hp)),?_⟩
    calc
      _ ≤ (Bs.toFinset.biUnion irredSuppK).card := card_le_card cov
      _ ≤ Bs.toFinset.card*(irredSuppK D).card := card_biUnion_le_card_mul _ _ _ hl
      _ ≤ _ := Nat.mul_le_mul_right _ ((List.toFinset_card_le (l:=Bs)).trans Le)
  · have hB : Bs.toFinset = ∅ := not_nonempty_iff_eq_empty.mp h
    have hS : S = ∅ := by simpa [hB] using cov
    exact ⟨1,monic_one,squarefree_one,one_dvd _,by simp,by simp [irredSuppK],by simp [hS]⟩

set_option maxHeartbeats 4000000 in
theorem high_factor_card {F : K[X]} (f0 : F ≠ 0) {S : Finset K[X]}
    (hs : S ⊆ irredSuppK F) (sz : ∀ P∈ S, F.natDegree/100 < P.natDegree) :
    S.card ≤ 99 := by
  by_contra! h
  have hc : (F.natDegree/100+1)*S.card ≤ ∑ P∈ S,P.natDegree := by
    calc
      _ = ∑ _P ∈ S, (F.natDegree/100+1) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun P hp => sz P hp
  have H : 100*(F.natDegree/100+1) ≤ (F.natDegree/100+1)*S.card := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ h
  have E := (H.trans hc).trans (distinct_degree_le f0 hs)
  omega

set_option maxHeartbeats 4000000 in
theorem large_factor_pack {F : K[X]} (fm : F.Monic) {S : Finset K[X]}
    (ss : S ⊆ irredSuppK F) {B : ℝ} (hB : 1 ≤ B) (u : K[X] → ℝ)
    (u0 : ∀ P ∈ S, 0 ≤ u P) (uB : ∀ P ∈ S, u P ≤ B) :
    ∃ D : K[X], D.Monic ∧ Squarefree D ∧ D ∣ F ∧ D.natDegree ≤ F.natDegree/100 ∧
      irredSuppK D ⊆ S ∧ (∏ P∈ S,u P) ≤ B^99*(B^202)^(irredSuppK D).card := by
  let T := S.filter (fun P => P.natDegree ≤ F.natDegree/100)
  let U := S.filter (fun P => ¬P.natDegree ≤ F.natDegree/100)
  obtain ⟨D,hd,hDs,hD,hdg,hDT,H⟩ := short_pack_divisor fm
    (fun P hp => ss (mem_filter.mp hp).1) (fun P hp => (mem_filter.mp hp).2)
  have hu : U.card ≤ 99 := high_factor_card fm.ne_zero
    (fun P hp => ss (mem_filter.mp hp).1) (fun P hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  refine ⟨D,hd,hDs,hD,hdg,hDT.trans (filter_subset _ _),?_⟩
  have hs : S.card = T.card+U.card := (card_filter_add_card_filter_not (s:=S) _).symm
  calc
    _ ≤ ∏ _P∈ S,B := prod_le_prod₀ u0 uB
    _ = B^S.card := by simp
    _ ≤ B^(99+202*(irredSuppK D).card) :=
      pow_le_pow_right₀ hB (by dsimp only [T] at hs; omega)
    _ = _ := by rw [pow_add,pow_mul]

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoPack

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseTwoPhase. See entry for licenses and changes.
section Part63S86CaseTwoPhase
namespace SuperPolyChar2.Part63.S86CaseTwo
noncomputable section

set_option maxHeartbeats 4000000 in
def freqCut (x t : ℝ) : ℕ := ⌊x/(1000*(1+|t|))⌋₊

set_option maxHeartbeats 4000000 in
def freqWeight (x t : ℝ) (d : ℕ) : ℝ :=
  ‖Complex.exp (Complex.I * ((2*Real.pi*t*(d:ℝ)/x:ℝ):ℂ)) - 1‖

set_option maxHeartbeats 4000000 in
def rankinFreq (x t : ℝ) (d : ℕ) : ℝ :=
  (if (d:ℝ)< x then Real.exp ((d:ℝ)/(10*x)) else 1)*freqWeight x t d

set_option maxHeartbeats 4000000 in
theorem freqCut_fit {x t : ℝ} (hx : 0 ≤ x) :
    ((freqCut x t:ℕ):ℝ) ≤ x/(1000*(1+|t|)) :=
  Nat.floor_le (by positivity)

set_option maxHeartbeats 4000000 in
theorem freqCut_next (x t : ℝ) :
    x/(1000*(1+|t|)) < ((freqCut x t:ℕ):ℝ)+1 :=
  Nat.lt_floor_add_one _

set_option maxHeartbeats 4000000 in
theorem freqCut_degrees {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (n : ℕ) (ξ t : ℝ) :
    1000*max (freqCut (δ*n) ξ) (freqCut n t) ≤ n := by
  have N : (0:ℝ)≤ n := by positivity
  have L (x u : ℝ) (hx0 : 0≤ x) (hxn : x≤ n) : 1000*freqCut x u ≤ n := by
    have H := mul_le_mul_of_nonneg_left (freqCut_fit (t:=u) hx0) (show (0:ℝ)≤1000 by norm_num)
    have H' : (1000:ℝ)*(freqCut x u:ℝ) ≤ x/(1+|u|) := by
      apply H.trans_eq
      field_simp
    have X : x/(1+|u|)≤ x := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg hx0 (abs_nonneg u)]
    exact_mod_cast (H'.trans X).trans hxn
  by_cases hh : freqCut (δ*n) ξ ≤ freqCut n t
  · rw [max_eq_right hh]
    exact L n t N le_rfl
  · rw [max_eq_left (le_of_not_ge hh)]
    exact L (δ*n) ξ (mul_nonneg hδ N) (by nlinarith only [mul_le_mul_of_nonneg_right hδ1 N])

set_option maxHeartbeats 4000000 in
theorem freqWeight_nonneg (x t : ℝ) (d : ℕ) : 0 ≤ freqWeight x t d := norm_nonneg _

set_option maxHeartbeats 4000000 in
theorem freqWeight_le_two (x t : ℝ) (d : ℕ) : freqWeight x t d ≤ 2 := by
  unfold freqWeight
  exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_I_mul_ofReal,norm_one]; norm_num)

set_option maxHeartbeats 4000000 in
theorem rankinFreq_nonneg (x t : ℝ) (d : ℕ) : 0 ≤ rankinFreq x t d := by
  unfold rankinFreq
  split_ifs <;> exact mul_nonneg (by positivity) (freqWeight_nonneg x t d)

set_option maxHeartbeats 4000000 in
theorem rankinFreq_le_four {x : ℝ} (hx : 0< x) (t : ℝ) (d : ℕ) : rankinFreq x t d≤4 := by
  unfold rankinFreq
  have f : (if (d:ℝ)< x then Real.exp ((d:ℝ)/(10*x)) else 1) ≤ 2 := by
    split_ifs with H
    · exact (heavy_rankin_factor_lt_two hx H).le
    · norm_num
  simpa only [show (2:ℝ)*2=4 by norm_num] using
    mul_le_mul f (freqWeight_le_two x t d) (freqWeight_nonneg _ _ _) (by norm_num : (0:ℝ)≤2)

set_option maxHeartbeats 4000000 in
theorem freqWeight_le_linear {x : ℝ} (hx : 0< x) (t : ℝ) (d : ℕ) :
    freqWeight x t d ≤ 8* |t| *(d:ℝ)/x := by
  unfold freqWeight
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*t*(d:ℝ)/x)).trans ?_
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi),
    abs_of_nonneg (by positivity : (0:ℝ)≤ d),abs_of_pos hx]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [Real.pi_lt_four] : (2:ℝ)*Real.pi≤8) (abs_nonneg t)) (by positivity)) hx.le

set_option maxHeartbeats 4000000 in
theorem rankinFreq_le_linear {x : ℝ} (hx : 0< x) (t : ℝ) (d : ℕ) :
    rankinFreq x t d ≤ 16* |t| *(d:ℝ)/x := by
  unfold rankinFreq
  have f : (if (d:ℝ)< x then Real.exp ((d:ℝ)/(10*x)) else 1) ≤ 2 := by
    split_ifs with H
    · exact (heavy_rankin_factor_lt_two hx H).le
    · norm_num
  apply (mul_le_mul f (freqWeight_le_linear hx t d) (freqWeight_nonneg _ _ _) (by norm_num)).trans_eq
  ring

set_option maxHeartbeats 4000000 in
private theorem weighted_cutoff {x : ℝ} (hx : 0< x) (t : ℝ) {d : ℕ}
    (hd : d ≤ freqCut x t) :
    |t| * (d:ℝ)/x ≤ 1/1000 := by
  have H : (d:ℝ) ≤ x/(1000*(1+|t|)) :=
    (show (d:ℝ)≤ freqCut x t from by exact_mod_cast hd).trans (freqCut_fit hx.le)
  have Dh := (le_div_iff₀ (by positivity : 0<(1000:ℝ)*(1+|t|))).mp H
  apply (div_le_iff₀ hx).mpr
  nlinarith only [Dh,show 0≤(d:ℝ) by positivity]

set_option maxHeartbeats 4000000 in
theorem rankinFreq_small {x : ℝ} (hx : 0< x) {t : ℝ} {d : ℕ} (hd : d≤ freqCut x t) :
    rankinFreq x t d ≤ 16/1000 := by
  apply (rankinFreq_le_linear hx t d).trans
  have H := mul_le_mul_of_nonneg_left (weighted_cutoff hx t hd) (show (0:ℝ)≤16 by norm_num)
  calc
    _ = 16*(|t| *(d:ℝ)/x) := by ring
    _ ≤ _ := by norm_num at H ⊢; exact H

set_option maxHeartbeats 4000000 in
theorem freqWeight_small {x : ℝ} (hx : 0< x) {t : ℝ} {d : ℕ} (hd : d≤ freqCut x t) :
    freqWeight x t d ≤ 8/1000 := by
  apply (freqWeight_le_linear hx t d).trans
  have H := mul_le_mul_of_nonneg_left (weighted_cutoff hx t hd) (show (0:ℝ)≤8 by norm_num)
  calc
    _ = 8*(|t| *(d:ℝ)/x) := by ring
    _ ≤ _ := by norm_num at H ⊢; exact H

end
end SuperPolyChar2.Part63.S86CaseTwo

end Part63S86CaseTwoPhase

-- Adapted for this bundle from SuperPolyChar2.Part36aConductorSquaredBarrier. See entry for licenses and changes.
section Part36aConductorSquaredBarrier
namespace SuperPolyChar2.Part36a

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a3A
open SuperPolyChar2.FrobObstruction
open scoped Classical

section FrobeniusFreezing

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem frob_freeze_poly_eq (c a H : K[X]) :
    c ^ 2 * a + H =
      (c * split0K a + split0K H) ^ 2 + Polynomial.X * (c * split1K a + split1K H) ^ 2 := by
  rw [CharTwo.add_sq, CharTwo.add_sq]
  have ha := frobenius_split_exists_K a
  have hH := frobenius_split_exists_K H
  calc c ^ 2 * a + H
      = c ^ 2 * (split0K a ^ 2 + Polynomial.X * split1K a ^ 2) +
          (split0K H ^ 2 + Polynomial.X * split1K H ^ 2) := by
        conv_lhs => rw [ha, hH]
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem liouville_frob_freeze_identity_Fq {b : K[X]} (hb : b ≠ 0) (a h : K[X]) :
    lambdaK (b * a + h) = lambdaK b * lambdaK (b ^ 2 * a + b * h) ∧
    b ^ 2 * a + b * h =
      (b * split0K a + split0K (b * h)) ^ 2 + Polynomial.X * (b * split1K a + split1K (b * h)) ^ 2 := by
  have hlam_sq : lambdaK b * lambdaK b = 1 := by
    unfold lambdaK
    rw [ite_eq_right hb, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  refine ⟨?_, frob_freeze_poly_eq b a (b * h)⟩
  rw [show b ^ 2 * a + b * h = b * (b * a + h) by ring, lambdaK_mul, ← mul_assoc, hlam_sq, one_mul]

set_option maxHeartbeats 4000000 in
theorem mobius_frob_freeze_identity_Fq {b S_b R_b h : K[X]}
    (hfac : b = S_b * R_b ^ 2) (hSsf : Squarefree S_b) (hcop : IsCoprime S_b h) (a : K[X]) :
    let c_b := S_b * R_b
    muK (b * a + h) = muK S_b * muK (c_b ^ 2 * a + S_b * h) ∧
    c_b ^ 2 * a + S_b * h =
      (c_b * split0K a + split0K (S_b * h)) ^ 2 +
        Polynomial.X * (c_b * split1K a + split1K (S_b * h)) ^ 2 := by
  intro c_b
  have hmul_eq : c_b ^ 2 * a + S_b * h = S_b * (b * a + h) := by
    dsimp only [c_b]; rw [hfac]; ring
  have hcop_ba : IsCoprime S_b (b * a + h) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u - v * R_b ^ 2 * a, v, ?_⟩
    rw [hfac]; linear_combination huv
  have hmu_sq : muK S_b * muK S_b = 1 := by
    unfold muK
    rw [ite_eq_left hSsf, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  refine ⟨?_, frob_freeze_poly_eq c_b a (S_b * h)⟩
  rw [hmul_eq, muK_mul_coprime hcop_ba, ← mul_assoc, hmu_sq, one_mul]

set_option maxHeartbeats 4000000 in
theorem isCoprime_sqfreeCore_split1_Fq {S_b h : K[X]} (hSsf : Squarefree S_b)
    (hcop : IsCoprime S_b h) : IsCoprime S_b (split1K (S_b * h)) := by
  by_contra hncop
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd S_b (split1K (S_b * h))) := fun hu => by
    obtain ⟨u, hu_eq⟩ := hu
    have hgab := EuclideanDomain.gcd_eq_gcd_ab S_b (split1K (S_b * h))
    rw [← hu_eq] at hgab
    exact hncop ⟨↑u⁻¹ * EuclideanDomain.gcdA S_b (split1K (S_b * h)),
      ↑u⁻¹ * EuclideanDomain.gcdB S_b (split1K (S_b * h)), by
      have h1 : (↑u⁻¹ : K[X]) * ↑u = 1 := Units.inv_mul u
      calc (↑u⁻¹ * EuclideanDomain.gcdA S_b (split1K (S_b * h))) * S_b +
            (↑u⁻¹ * EuclideanDomain.gcdB S_b (split1K (S_b * h))) * split1K (S_b * h)
          = ↑u⁻¹ * (S_b * EuclideanDomain.gcdA S_b (split1K (S_b * h)) +
              split1K (S_b * h) * EuclideanDomain.gcdB S_b (split1K (S_b * h))) := by ring
        _ = ↑u⁻¹ * ↑u := by rw [← hgab]
        _ = 1 := h1⟩
  have hgcd0 : EuclideanDomain.gcd S_b (split1K (S_b * h)) ≠ 0 := fun h0 =>
    hSsf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨P, hPirr, hPgcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
  have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
  have hPS : P ∣ S_b := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_left _ _)
  have hPD : P ∣ split1K (S_b * h) := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_right _ _)
  have hPSh : P ∣ S_b * h := dvd_mul_of_dvd_left hPS h
  have hsp := frobenius_split_exists_K (S_b * h)
  have hPE2 : P ∣ (split0K (S_b * h)) ^ 2 := by
    have h1 : (split0K (S_b * h)) ^ 2 = S_b * h - Polynomial.X * (split1K (S_b * h)) ^ 2 := by
      linear_combination -hsp
    rw [h1]
    exact dvd_sub hPSh (dvd_mul_of_dvd_right (dvd_trans hPD (dvd_pow_self _ (by decide))) _)
  have hPE : P ∣ split0K (S_b * h) := hPpr.dvd_of_dvd_pow hPE2
  have hP2Sh : P ^ 2 ∣ S_b * h := by
    rw [hsp]
    exact dvd_add (pow_dvd_pow_of_dvd hPE 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPD 2) Polynomial.X)
  have hPnh : ¬ (P ∣ h) := fun hPh => hPirr.not_isUnit (hcop.isUnit_of_dvd' hPS hPh)
  have hP2S : P ^ 2 ∣ S_b := (hPpr.irreducible.coprime_iff_not_dvd.mpr hPnh).pow_left.dvd_of_dvd_mul_right hP2Sh
  rw [sq] at hP2S
  exact hPirr.not_isUnit (hSsf P hP2S)

set_option maxHeartbeats 4000000 in
theorem isCoprime_sqfreeCore_split0_of_not_X_dvd_Fq {S_b h : K[X]} (hSsf : Squarefree S_b)
    (hcop : IsCoprime S_b h) (hXnd : ¬ (Polynomial.X ∣ S_b)) :
    IsCoprime S_b (split0K (S_b * h)) := by
  by_contra hncop
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd S_b (split0K (S_b * h))) := fun hu => by
    obtain ⟨u, hu_eq⟩ := hu
    have hgab := EuclideanDomain.gcd_eq_gcd_ab S_b (split0K (S_b * h))
    rw [← hu_eq] at hgab
    exact hncop ⟨↑u⁻¹ * EuclideanDomain.gcdA S_b (split0K (S_b * h)),
      ↑u⁻¹ * EuclideanDomain.gcdB S_b (split0K (S_b * h)), by
      have h1 : (↑u⁻¹ : K[X]) * ↑u = 1 := Units.inv_mul u
      calc (↑u⁻¹ * EuclideanDomain.gcdA S_b (split0K (S_b * h))) * S_b +
            (↑u⁻¹ * EuclideanDomain.gcdB S_b (split0K (S_b * h))) * split0K (S_b * h)
          = ↑u⁻¹ * (S_b * EuclideanDomain.gcdA S_b (split0K (S_b * h)) +
              split0K (S_b * h) * EuclideanDomain.gcdB S_b (split0K (S_b * h))) := by ring
        _ = ↑u⁻¹ * ↑u := by rw [← hgab]
        _ = 1 := h1⟩
  have hgcd0 : EuclideanDomain.gcd S_b (split0K (S_b * h)) ≠ 0 := fun h0 =>
    hSsf.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
  obtain ⟨P, hPirr, hPgcd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
  have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
  have hPS : P ∣ S_b := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_left _ _)
  have hPE : P ∣ split0K (S_b * h) := dvd_trans hPgcd (EuclideanDomain.gcd_dvd_right _ _)
  have hPSh : P ∣ S_b * h := dvd_mul_of_dvd_left hPS h
  have hsp := frobenius_split_exists_K (S_b * h)
  have hPXD2 : P ∣ Polynomial.X * (split1K (S_b * h)) ^ 2 := by
    have h1 : Polynomial.X * (split1K (S_b * h)) ^ 2 = S_b * h - (split0K (S_b * h)) ^ 2 := by
      linear_combination -hsp
    rw [h1]
    exact dvd_sub hPSh (dvd_trans hPE (dvd_pow_self _ (by decide)))
  have hPndX : ¬ (P ∣ Polynomial.X) := fun hPX => by
    rcases Polynomial.irreducible_X.dvd_iff.mp hPX with hu | hass
    · exact hPirr.not_isUnit hu
    · exact hXnd (dvd_trans hass.dvd hPS)
  have hPD : P ∣ split1K (S_b * h) :=
    hPpr.dvd_of_dvd_pow ((hPpr.irreducible.coprime_iff_not_dvd.mpr hPndX).dvd_of_dvd_mul_left hPXD2)
  have hP2Sh : P ^ 2 ∣ S_b * h := by
    rw [hsp]
    exact dvd_add (pow_dvd_pow_of_dvd hPE 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPD 2) Polynomial.X)
  have hPnh : ¬ (P ∣ h) := fun hPh => hPirr.not_isUnit (hcop.isUnit_of_dvd' hPS hPh)
  have hP2S : P ^ 2 ∣ S_b := (hPpr.irreducible.coprime_iff_not_dvd.mpr hPnh).pow_left.dvd_of_dvd_mul_right hP2Sh
  rw [sq] at hP2S
  exact hPirr.not_isUnit (hSsf P hP2S)

set_option maxHeartbeats 4000000 in
theorem X_dvd_split0_of_X_dvd_sqfreeCore_Fq {S_b h : K[X]} (hXd : Polynomial.X ∣ S_b) :
    Polynomial.X ∣ split0K (S_b * h) := by
  have hsp := frobenius_split_exists_K (S_b * h)
  have hXE2 : Polynomial.X ∣ (split0K (S_b * h)) ^ 2 := by
    have h1 : (split0K (S_b * h)) ^ 2 = S_b * h - Polynomial.X * (split1K (S_b * h)) ^ 2 := by
      linear_combination -hsp
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_left hXd h) (dvd_mul_right Polynomial.X _)
  exact Polynomial.prime_X.dvd_of_dvd_pow hXE2

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem exact_deg_core_identity_Fq {b g S R : K[X]} (hg : g.Monic) (hS : S.Monic) (hR : R.Monic)
    (hfac : b = g * (S * R ^ 2)) :
    let c := S * R
    b.natDegree + S.natDegree = g.natDegree + 2 * c.natDegree ∧
    (g * c).natDegree ≤ b.natDegree := by
  intro c
  have hcm : c.Monic := hS.mul hR
  have hbc : b.natDegree = g.natDegree + S.natDegree + 2 * R.natDegree := by
    rw [hfac, Polynomial.natDegree_mul hg.ne_zero (hS.mul (hR.pow 2)).ne_zero,
      Polynomial.natDegree_mul hS.ne_zero (hR.pow 2).ne_zero, hR.natDegree_pow 2]
    ring
  have hcd : c.natDegree = S.natDegree + R.natDegree :=
    Polynomial.natDegree_mul hS.ne_zero hR.ne_zero
  have hgcd : (g * c).natDegree = g.natDegree + c.natDegree :=
    Polynomial.natDegree_mul hg.ne_zero hcm.ne_zero
  omega

end FrobeniusFreezing

section ConductorSquaredBarrier

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem sq_dvd_iff_dvd_split_K {P : K[X]} (hIrr : Irreducible P) (F : K[X]) :
    P ^ 2 ∣ F ↔ P ∣ split0K F ∧ P ∣ split1K F := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  constructor
  · intro hP2
    obtain ⟨Q, hQ⟩ := hP2
    have hsp : F = (P * split0K Q) ^ 2 + Polynomial.X * (P * split1K Q) ^ 2 := by
      conv_lhs => rw [hQ, frobenius_split_exists_K Q]
      ring
    have huniq := frobNormMapK_injective (K := K) (a₁ := (split0K F, split1K F))
      (a₂ := (P * split0K Q, P * split1K Q)) (by
        unfold frobNormMapK; dsimp only; rw [← frobenius_split_exists_K F, hsp])
    have h0 : split0K F = P * split0K Q := congrArg Prod.fst huniq
    have h1 : split1K F = P * split1K Q := congrArg Prod.snd huniq
    exact ⟨⟨split0K Q, h0⟩, ⟨split1K Q, h1⟩⟩
  · rintro ⟨h0, h1⟩
    rw [frobenius_split_exists_K F]
    exact dvd_add (pow_dvd_pow_of_dvd h0 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h1 2) Polynomial.X)

set_option maxHeartbeats 4000000 in
noncomputable def polyModP2EquivKProd (P : K[X]) (hPm : P.Monic) [Fact (Irreducible P)] :
    Polynomial.degreeLT K (2 * P.natDegree) ≃ AdjoinRoot P × AdjoinRoot P := by
  let _ : Fintype (Polynomial.degreeLT K (2 * P.natDegree)) := fintypeDegreeLTK K (2 * P.natDegree)
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  have hIrr : Irreducible P := Fact.out
  let f : Polynomial.degreeLT K (2 * P.natDegree) → AdjoinRoot P × AdjoinRoot P :=
    fun a => (AdjoinRoot.mk P (split0K a.1), AdjoinRoot.mk P (split1K a.1))
  have hinj : Function.Injective f := fun a b hab => by
    have h0 : AdjoinRoot.mk P (split0K (a.1 - b.1)) = 0 := by
      have hsub : split0K (a.1 - b.1) = split0K a.1 - split0K b.1 := by
        have h1 := congrArg Prod.fst (splitPairK_add a.1 b.1)
        have hadd : a.1 - b.1 = a.1 + b.1 := CharTwo.sub_eq_add a.1 b.1
        have hadd' : split0K a.1 - split0K b.1 = split0K a.1 + split0K b.1 := CharTwo.sub_eq_add _ _
        rw [hadd, hadd']; exact h1
      rw [hsub, map_sub, sub_eq_zero]; exact congrArg Prod.fst hab
    have h1 : AdjoinRoot.mk P (split1K (a.1 - b.1)) = 0 := by
      have hsub : split1K (a.1 - b.1) = split1K a.1 - split1K b.1 := by
        have h1' := congrArg Prod.snd (splitPairK_add a.1 b.1)
        have hadd : a.1 - b.1 = a.1 + b.1 := CharTwo.sub_eq_add a.1 b.1
        have hadd' : split1K a.1 - split1K b.1 = split1K a.1 + split1K b.1 := CharTwo.sub_eq_add _ _
        rw [hadd, hadd']; exact h1'
      rw [hsub, map_sub, sub_eq_zero]; exact congrArg Prod.snd hab
    have hP2 : P ^ 2 ∣ a.1 - b.1 :=
      (sq_dvd_iff_dvd_split_K hIrr (a.1 - b.1)).mpr ⟨AdjoinRoot.mk_eq_zero.mp h0, AdjoinRoot.mk_eq_zero.mp h1⟩
    have hmem : a.1 - b.1 ∈ Polynomial.degreeLT K (2 * P.natDegree) := sub_mem a.2 b.2
    have hzero : a.1 - b.1 = 0 := by
      by_contra hne
      have hlt := natDegree_lt_of_mem_degreeLTK hmem hne
      have hle := Polynomial.natDegree_le_of_dvd hP2 hne
      rw [hPm.natDegree_pow 2] at hle
      omega
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hcard : Fintype.card (Polynomial.degreeLT K (2 * P.natDegree)) =
      Fintype.card (AdjoinRoot P × AdjoinRoot P) := by
    rw [card_degreeLTK, Fintype.card_prod, card_adjoinRootK P, ← pow_add, two_mul]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

set_option maxHeartbeats 4000000 in
noncomputable def localPhaseModP2 (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (dP : AdjoinRoot P)
    (η w₁ : AdjoinRoot P) : ℤ :=
  if η = 0 then 0
  else signZ2 (trEF2 P ((w₁ + sigmaRootK P * dP) ^ 3 / (dP ^ 2 * η)))

set_option maxHeartbeats 4000000 in
theorem chiMultiPKaux_eq_localPhaseModP2 {P M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (x : K[X] × K[X]) :
    chiMultiPKaux P M {0} x =
      localPhaseModP2 P (dLocalK P M) (poleCoordK P x) (AdjoinRoot.mk P x.2) := by
  unfold chiMultiPKaux localPhaseModP2 poleSetK
  have hsp0 : split0K (0 : K[X]) = 0 := by ext n; rw [coeff_split0K]; simp
  have hsp1 : split1K (0 : K[X]) = 0 := by ext n; rw [coeff_split1K]; simp
  have h0 : etaLocalK P (0 : K[X]) = 0 := by
    unfold etaLocalK; simp [hsp0, hsp1]
  have hmem : (poleCoordK P x ∈ ({0} : Finset K[X]).image (fun u => etaLocalK P u)) ↔
      poleCoordK P x = 0 := by
    simp only [Finset.image_singleton, Finset.mem_singleton, h0]
  simp only [hmem]
  split_ifs with hη
  · rfl
  · congr 1
    rw [Finset.sum_singleton]
    unfold localPhiSimpleK poleCoordK
    simp only [hsp0, hsp1, add_zero]

set_option maxHeartbeats 4000000 in
theorem exists_localPhaseModP2_flip {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] {dP : AdjoinRoot P} (hdP : dP ≠ 0) :
    ∃ η w₁ w₁' : AdjoinRoot P, η ≠ 0 ∧
      localPhaseModP2 P dP η w₁ = 1 ∧ localPhaseModP2 P dP η w₁' = -1 := by
  obtain ⟨z, hz⟩ := trEF2_ne_zero P hPm
  have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0, map_zero])
  have hz1 : trEF2 P z = 1 := by
    generalize ht : trEF2 P z = t at hz ⊢
    fin_cases t
    · exact absurd rfl hz
    · rfl
  set η : AdjoinRoot P := (dP ^ 2 * z)⁻¹
  have hη : η ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hdP) hz0)
  set w₁ : AdjoinRoot P := sigmaRootK P * dP
  set w₁' : AdjoinRoot P := sigmaRootK P * dP + 1
  refine ⟨η, w₁, w₁', hη, ?_, ?_⟩
  · unfold localPhaseModP2
    rw [ite_eq_right hη]
    have hadd0 : w₁ + sigmaRootK P * dP = 0 := CharTwo.add_self_eq_zero _
    rw [hadd0, zero_pow (by decide), zero_div, map_zero, signZ2_zero]
  · unfold localPhaseModP2
    rw [ite_eq_right hη]
    have hadd1 : w₁' + sigmaRootK P * dP = 1 := by
      dsimp only [w₁']
      rw [add_assoc, add_comm 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hdiv : (1 : AdjoinRoot P) ^ 3 / (dP ^ 2 * η) = z := by
      rw [one_pow]; dsimp only [η]
      field_simp [hdP, hz0]
    rw [hadd1, hdiv, hz1]
    decide

set_option maxHeartbeats 4000000 in
theorem thm_localPhase_not_periodic_mod_P {P M b₁ E₁ : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M) (hb1 : ¬ (P ∣ b₁)) :
    ∃ a₀ r : K[X],
      P ∣ (b₁ * (a₀ + P * r) + E₁) - (b₁ * a₀ + E₁) ∧
      chiMultiPK M {0} P (splitPairK (b₁ * a₀ + E₁)) ≠
        chiMultiPK M {0} P (splitPairK (b₁ * (a₀ + P * r) + E₁)) := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  have hdP : dLocalK P M ≠ 0 := dLocalK_ne_zero hP1 hP2
  obtain ⟨η, w₁, w₁', hη, hval1, hval2⟩ := exists_localPhaseModP2_flip hPm hdP

  set α : AdjoinRoot P := η + (sigmaRootK P) ^ 2 * w₁
  set α' : AdjoinRoot P := η + (sigmaRootK P) ^ 2 * w₁'
  obtain ⟨A, hA⟩ := AdjoinRoot.mk_surjective α
  obtain ⟨B, hB⟩ := AdjoinRoot.mk_surjective w₁
  obtain ⟨A', hA'⟩ := AdjoinRoot.mk_surjective α'
  obtain ⟨B', hB'⟩ := AdjoinRoot.mk_surjective w₁'
  set U : K[X] := A ^ 2 + Polynomial.X * B ^ 2
  set U' : K[X] := A' ^ 2 + Polynomial.X * B' ^ 2
  have hspU : splitPairK U = (A, B) := splitPairK_frobNormMapK (A, B)
  have hspU' : splitPairK U' = (A', B') := splitPairK_frobNormMapK (A', B')
  have hηU : poleCoordK P (splitPairK U) = η := by
    rw [hspU]; unfold poleCoordK; dsimp only [α] at hA
    rw [hA, hB, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hηU' : poleCoordK P (splitPairK U') = η := by
    rw [hspU']; unfold poleCoordK; dsimp only [α'] at hA'
    rw [hA', hB', add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hPU_diff : P ∣ U' - U := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
    have h1 : AdjoinRoot.mk P U = η ^ 2 := by
      rw [← etaLocalK_sq P U]; unfold etaLocalK
      have h0 : split0K U = A := congrArg Prod.fst hspU
      have h1' : split1K U = B := congrArg Prod.snd hspU
      rw [h0, h1']; exact congrArg (· ^ 2) (by rw [← hηU, hspU]; rfl)
    have h2 : AdjoinRoot.mk P U' = η ^ 2 := by
      rw [← etaLocalK_sq P U']; unfold etaLocalK
      have h0 : split0K U' = A' := congrArg Prod.fst hspU'
      have h1' : split1K U' = B' := congrArg Prod.snd hspU'
      rw [h0, h1']; exact congrArg (· ^ 2) (by rw [← hηU', hspU']; rfl)
    rw [h1, h2]

  have hcop : IsCoprime b₁ (P ^ 2) := (hIrr.coprime_iff_not_dvd.mpr hb1).symm.pow_right
  obtain ⟨u, v, huv⟩ := hcop
  set a₀ : K[X] := u * (U - E₁)
  set a₀' : K[X] := u * (U' - E₁)
  have hPa : P ∣ a₀' - a₀ := by
    have : a₀' - a₀ = u * (U' - U) := by dsimp only [a₀, a₀']; ring
    rw [this]; exact dvd_mul_of_dvd_right hPU_diff u
  obtain ⟨r, hr⟩ := hPa
  have ha₀'_eq : a₀' = a₀ + P * r := by linear_combination hr
  have hcong1 : P ^ 2 ∣ (b₁ * a₀ + E₁) - U := by
    have h1 : (b₁ * a₀ + E₁) - U = (u * b₁ - 1) * (U - E₁) := by dsimp only [a₀]; ring
    rw [h1]
    exact dvd_mul_of_dvd_left ⟨-v, by linear_combination huv⟩ _
  have hcong2 : P ^ 2 ∣ (b₁ * (a₀ + P * r) + E₁) - U' := by
    rw [← ha₀'_eq]
    have h1 : (b₁ * a₀' + E₁) - U' = (u * b₁ - 1) * (U' - E₁) := by dsimp only [a₀']; ring
    rw [h1]
    exact dvd_mul_of_dvd_left ⟨-v, by linear_combination huv⟩ _
  have hchi_eq : ∀ F G : K[X], P ^ 2 ∣ F - G →
      chiMultiPK M {0} P (splitPairK F) = chiMultiPK M {0} P (splitPairK G) := fun F G hFG => by
    obtain ⟨h0, h1⟩ := (sq_dvd_iff_dvd_split_K hIrr (F - G)).mp hFG
    rw [chiMultiPK_modByMonic M {0} hPm (splitPairK F), chiMultiPK_modByMonic M {0} hPm (splitPairK G)]
    congr 1
    apply Prod.ext <;> dsimp only [splitPairK]
    · have hsub : split0K F - split0K G = split0K (F - G) := by
        rw [CharTwo.sub_eq_add F G, CharTwo.sub_eq_add]
        exact (congrArg Prod.fst (splitPairK_add F G)).symm
      rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, hsub]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr h0
    · have hsub : split1K F - split1K G = split1K (F - G) := by
        rw [CharTwo.sub_eq_add F G, CharTwo.sub_eq_add]
        exact (congrArg Prod.snd (splitPairK_add F G)).symm
      rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, hsub]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr h1
  refine ⟨a₀, r, ?_, ?_⟩
  · have : (b₁ * (a₀ + P * r) + E₁) - (b₁ * a₀ + E₁) = P * (b₁ * r) := by ring
    rw [this]; exact dvd_mul_right P _
  · rw [hchi_eq _ _ hcong1, hchi_eq _ _ hcong2]
    unfold chiMultiPK
    simp only [dite_eq_left hIrr]
    have haux1 : chiMultiPKaux P M {0} (splitPairK U) = 1 := by
      rw [chiMultiPKaux_eq_localPhaseModP2, hηU, hspU, hB]; exact hval1
    have haux2 : chiMultiPKaux P M {0} (splitPairK U') = -1 := by
      rw [chiMultiPKaux_eq_localPhaseModP2, hηU', hspU', hB']; exact hval2
    rw [haux1, haux2]
    decide

set_option maxHeartbeats 4000000 in
theorem sum_signZ2_trEF2_eq {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (z : AdjoinRoot P) :
    (∑ ξ : AdjoinRoot P, signZ2 (trEF2 P (ξ * z))) =
      if z = 0 then (qK K : ℤ) ^ P.natDegree else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, map_zero, signZ2_zero, Finset.sum_const, Finset.card_univ,
      card_adjoinRootK P, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow]
  · rw [ite_eq_right hz]
    obtain ⟨w, hw⟩ := trEF2_ne_zero P hPm
    have hw1 : trEF2 P w = 1 := by
      generalize ht : trEF2 P w = t at hw ⊢
      fin_cases t
      · exact absurd rfl hw
      · rfl
    set δ : AdjoinRoot P := w * z⁻¹
    have htrδ : trEF2 P (δ * z) = 1 := by
      dsimp only [δ]; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one, hw1]
    set S : ℤ := ∑ ξ : AdjoinRoot P, signZ2 (trEF2 P (ξ * z))
    have hshift : S = -S := by
      calc S = ∑ ξ : AdjoinRoot P, signZ2 (trEF2 P ((ξ + δ) * z)) :=
            (Equiv.sum_comp (Equiv.addRight δ) (fun ξ => signZ2 (trEF2 P (ξ * z)))).symm
        _ = ∑ ξ : AdjoinRoot P, (-signZ2 (trEF2 P (ξ * z))) :=
            Finset.sum_congr rfl (fun ξ _ => by
              rw [add_mul, map_add, htrδ, signZ2_add]; unfold signZ2; simp)
        _ = -S := Finset.sum_neg_distrib _
    omega

set_option maxHeartbeats 4000000 in
noncomputable def dft2D_localPhase (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (dP : AdjoinRoot P)
    (ξ₀ ξ₁ : AdjoinRoot P) : ℤ :=
  ∑ η : AdjoinRoot P, ∑ w₁ : AdjoinRoot P,
    localPhaseModP2 P dP η w₁ * signZ2 (trEF2 P (ξ₀ * η + ξ₁ * w₁))

set_option maxHeartbeats 4000000 in
theorem dft2D_localPhase_zero_freq {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] {dP : AdjoinRoot P} (hdP : dP ≠ 0)
    (ξ₁ : AdjoinRoot P) :
    dft2D_localPhase P dP 0 ξ₁ =
      if ξ₁ = 0 then 0 else (qK K : ℤ) ^ P.natDegree * signZ2 (trEF2 P (ξ₁ * (sigmaRootK P * dP))) := by
  unfold dft2D_localPhase
  simp only [zero_mul, zero_add]
  rw [Finset.sum_comm]
  have hinner : ∀ w₁ : AdjoinRoot P,
      (∑ η : AdjoinRoot P, localPhaseModP2 P dP η w₁ * signZ2 (trEF2 P (ξ₁ * w₁))) =
        (if w₁ = sigmaRootK P * dP then (qK K : ℤ) ^ P.natDegree - 1 else -1) *
          signZ2 (trEF2 P (ξ₁ * w₁)) := fun w₁ => by
    rw [← Finset.sum_mul]; congr 1
    by_cases hw : w₁ = sigmaRootK P * dP
    · rw [ite_eq_left hw]
      have hterm : ∀ η : AdjoinRoot P, localPhaseModP2 P dP η w₁ = if η = 0 then 0 else 1 := fun η => by
        unfold localPhaseModP2
        split_ifs with hη
        · rfl
        · rw [hw, CharTwo.add_self_eq_zero, zero_pow (by decide), zero_div, map_zero, signZ2_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0)).card = qK K ^ P.natDegree - 1 := by
        rw [show Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0) = Finset.univ.erase (0 : AdjoinRoot P) by
          ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_adjoinRootK P]
      rw [hcard, Nat.cast_sub (Nat.one_le_pow _ _ (qK_pos (K := K))), Nat.cast_pow, Nat.cast_one]
    · rw [ite_eq_right hw]
      set c : AdjoinRoot P := (w₁ + sigmaRootK P * dP) ^ 3 / dP ^ 2
      have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero 3 (fun h0 => hw ((add_eq_zero_iff_eq_K.mp h0)))) (pow_ne_zero 2 hdP)

      have hbij : (∑ η : AdjoinRoot P, localPhaseModP2 P dP η w₁) =
          (∑ u : AdjoinRoot P, signZ2 (trEF2 P u)) - 1 := by
        have hstep1 : (∑ η : AdjoinRoot P, localPhaseModP2 P dP η w₁) =
            ∑ η ∈ Finset.univ.erase (0 : AdjoinRoot P), signZ2 (trEF2 P (c * η⁻¹)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AdjoinRoot P))]
          have hz : localPhaseModP2 P dP 0 w₁ = 0 := by simp [localPhaseModP2]
          rw [hz, zero_add]
          refine Finset.sum_congr rfl (fun η hη => ?_)
          have hη0 : η ≠ 0 := (Finset.mem_erase.mp hη).1
          unfold localPhaseModP2; rw [ite_eq_right hη0]; congr 2; dsimp only [c]; ring
        have hstep2 : (∑ η ∈ Finset.univ.erase (0 : AdjoinRoot P), signZ2 (trEF2 P (c * η⁻¹))) =
            ∑ u ∈ Finset.univ.erase (0 : AdjoinRoot P), signZ2 (trEF2 P u) := by
          refine Finset.sum_nbij (fun η => c * η⁻¹) (fun η hη => ?_) (fun a ha b hb hab => ?_) (fun u hu => ?_) (fun _ _ => rfl)
          · exact Finset.mem_erase.mpr ⟨mul_ne_zero hc0 (inv_ne_zero (Finset.mem_erase.mp hη).1), Finset.mem_univ _⟩
          · exact inv_injective (mul_left_cancel₀ hc0 hab)
          · have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
            exact ⟨c * u⁻¹, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨mul_ne_zero hc0 (inv_ne_zero hu0), Finset.mem_univ _⟩), by
              field_simp [hc0, hu0]⟩
        rw [hstep1, hstep2]
        have h0 := Finset.add_sum_erase Finset.univ (fun u : AdjoinRoot P => signZ2 (trEF2 P u)) (Finset.mem_univ (0 : AdjoinRoot P))
        simp only [map_zero, signZ2_zero] at h0
        linarith
      rw [hbij]
      have horth := sum_signZ2_trEF2_eq hPm (1 : AdjoinRoot P)
      simp only [mul_one, one_ne_zero, ↓reduceIte] at horth
      linarith
  simp_rw [hinner]
  set s₀ : AdjoinRoot P := sigmaRootK P * dP
  have hsum_all : (∑ w₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * w₁))) =
      if ξ₁ = 0 then (qK K : ℤ) ^ P.natDegree else 0 := by
    have := sum_signZ2_trEF2_eq hPm ξ₁
    simpa [mul_comm] using this
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  have hrest : (∑ w₁ ∈ Finset.univ.erase s₀,
      (if w₁ = s₀ then (qK K : ℤ) ^ P.natDegree - 1 else -1) * signZ2 (trEF2 P (ξ₁ * w₁))) =
      -(∑ w₁ ∈ Finset.univ.erase s₀, signZ2 (trEF2 P (ξ₁ * w₁))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun w₁ hw₁ => ?_)
    rw [ite_eq_right (Finset.mem_erase.mp hw₁).1]; ring
  have herase : (∑ w₁ ∈ Finset.univ.erase s₀, signZ2 (trEF2 P (ξ₁ * w₁))) =
      (∑ w₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * w₁))) - signZ2 (trEF2 P (ξ₁ * s₀)) := by
    have := Finset.add_sum_erase Finset.univ (fun w₁ => signZ2 (trEF2 P (ξ₁ * w₁))) (Finset.mem_univ s₀)
    linarith
  rw [ite_eq_left rfl, hrest, herase, hsum_all]
  split_ifs with hξ
  · subst hξ; simp [signZ2_zero]
  · ring

set_option maxHeartbeats 4000000 in
theorem thm_localPhaseModP2_parseval_rms {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (dP : AdjoinRoot P) :
    (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ((dft2D_localPhase P dP ξ₀ ξ₁ : ℝ) ^ 2)) =
      (qK K : ℝ) ^ (3 * P.natDegree) * ((qK K : ℝ) ^ P.natDegree - 1) ∧
    Real.sqrt ((∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ((dft2D_localPhase P dP ξ₀ ξ₁ : ℝ) ^ 2)) /
      (qK K : ℝ) ^ (2 * P.natDegree)) =
      Real.sqrt (1 - (qK K : ℝ) ^ (-(P.natDegree : ℤ))) * (qK K : ℝ) ^ P.natDegree := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hparseval_Z :
      (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, (dft2D_localPhase P dP ξ₀ ξ₁) ^ 2) =
        ((qK K : ℤ) ^ P.natDegree) ^ 3 * ((qK K : ℤ) ^ P.natDegree - 1) := by
    let Φ : AdjoinRoot P × AdjoinRoot P → ℤ := fun p => localPhaseModP2 P dP p.1 p.2
    have hsq_exp : ∀ ξ₀ ξ₁ : AdjoinRoot P, (dft2D_localPhase P dP ξ₀ ξ₁) ^ 2 =
        ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := fun ξ₀ ξ₁ => by
      have hdft : dft2D_localPhase P dP ξ₀ ξ₁ =
          ∑ p : AdjoinRoot P × AdjoinRoot P, Φ p * signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2)) := by
        unfold dft2D_localPhase; rw [Fintype.sum_prod_type]
      rw [hdft, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hch : signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2)) * signZ2 (trEF2 P (ξ₀ * r.1 + ξ₁ * r.2)) =
          signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := by
        rw [← signZ2_add, ← signZ2_add, ← map_add, ← map_add]
        congr 2; ring
      calc (Φ p * signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2))) * (Φ r * signZ2 (trEF2 P (ξ₀ * r.1 + ξ₁ * r.2)))
          = Φ p * Φ r * (signZ2 (trEF2 P (ξ₀ * p.1 + ξ₁ * p.2)) * signZ2 (trEF2 P (ξ₀ * r.1 + ξ₁ * r.2))) := by ring
        _ = _ := by rw [hch]; ring
    simp_rw [hsq_exp]
    rw [Finset.sum_comm]
    have hswap1 : ∀ p : AdjoinRoot P × AdjoinRoot P,
        (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
        ∑ r : AdjoinRoot P × AdjoinRoot P, Φ p * Φ r *
          (∑ ξ₀ : AdjoinRoot P, signZ2 (trEF2 P (ξ₀ * (p.1 + r.1)))) *
          (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) := fun p => by
      have h1 : ∀ ξ₀ : AdjoinRoot P,
          (∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
            Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
          ∑ r : AdjoinRoot P × AdjoinRoot P,
            Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) *
              (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) := fun ξ₀ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun r _ => by rw [← Finset.mul_sum])
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hpull : (∑ ξ₀ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
        ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := by
      rw [Finset.sum_comm]
    have hinner_comm : (∑ ξ₁ : AdjoinRoot P, ∑ ξ₀ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) =
        ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * (∑ ξ₀ : AdjoinRoot P, signZ2 (trEF2 P (ξ₀ * (p.1 + r.1)))) *
            (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2)))) := by
      rw [Finset.sum_comm]
      calc (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
              Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))))
          = ∑ ξ₀ : AdjoinRoot P, ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
              Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ p : AdjoinRoot P × AdjoinRoot P, ∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ∑ r : AdjoinRoot P × AdjoinRoot P,
              Φ p * Φ r * signZ2 (trEF2 P (ξ₀ * (p.1 + r.1))) * signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))) := hpull
        _ = _ := Finset.sum_congr rfl (fun p _ => hswap1 p)
    rw [hinner_comm]
    have hdiag : ∀ p : AdjoinRoot P × AdjoinRoot P,
        (∑ r : AdjoinRoot P × AdjoinRoot P,
          Φ p * Φ r * (∑ ξ₀ : AdjoinRoot P, signZ2 (trEF2 P (ξ₀ * (p.1 + r.1)))) *
            (∑ ξ₁ : AdjoinRoot P, signZ2 (trEF2 P (ξ₁ * (p.2 + r.2))))) =
        Φ p ^ 2 * ((qK K : ℤ) ^ P.natDegree) ^ 2 := fun p => by
      rw [Finset.sum_eq_single p]
      · rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
          sum_signZ2_trEF2_eq hPm 0, ite_eq_left rfl]; ring
      · intro r _ hrp
        rw [sum_signZ2_trEF2_eq hPm, sum_signZ2_trEF2_eq hPm]
        have hne : p.1 + r.1 ≠ 0 ∨ p.2 + r.2 ≠ 0 := by
          by_contra h; push Not at h
          exact hrp (Prod.ext (add_eq_zero_iff_eq_K.mp h.1).symm (add_eq_zero_iff_eq_K.mp h.2).symm)
        rcases hne with h1 | h2
        · rw [ite_eq_right h1]; ring
        · rw [ite_eq_right h2]; ring
      · intro hnot; exact absurd (Finset.mem_univ p) hnot
    simp_rw [hdiag, ← Finset.sum_mul]
    have hL2 : (∑ p : AdjoinRoot P × AdjoinRoot P, Φ p ^ 2) =
        (qK K : ℤ) ^ P.natDegree * ((qK K : ℤ) ^ P.natDegree - 1) := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ η w₁ : AdjoinRoot P, Φ (η, w₁) ^ 2 = if η = 0 then 0 else 1 := fun η w₁ => by
        dsimp only [Φ]; unfold localPhaseModP2
        split_ifs
        · norm_num
        · rw [← sq_abs, abs_signZ2_K, one_pow]
      simp_rw [hterm]
      have hinner_w : ∀ η : AdjoinRoot P, (∑ _w₁ : AdjoinRoot P, (if η = 0 then (0 : ℤ) else 1)) =
          if η = 0 then 0 else (qK K : ℤ) ^ P.natDegree := fun η => by
        split_ifs
        · simp
        · simp [Finset.sum_const, Finset.card_univ, card_adjoinRootK P]
      simp_rw [hinner_w, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0)).card = qK K ^ P.natDegree - 1 := by
        rw [show Finset.univ.filter (fun η : AdjoinRoot P => η ≠ 0) = Finset.univ.erase (0 : AdjoinRoot P) by
          ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_adjoinRootK P]
      rw [hcard, Nat.cast_sub (Nat.one_le_pow _ _ (qK_pos (K := K))), Nat.cast_pow, Nat.cast_one]; ring
    rw [hL2]; ring
  have hparseval_R :
      (∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, ((dft2D_localPhase P dP ξ₀ ξ₁ : ℝ) ^ 2)) =
        (qK K : ℝ) ^ (3 * P.natDegree) * ((qK K : ℝ) ^ P.natDegree - 1) := by
    have hcast : ((∑ ξ₀ : AdjoinRoot P, ∑ ξ₁ : AdjoinRoot P, (dft2D_localPhase P dP ξ₀ ξ₁) ^ 2 : ℤ) : ℝ) =
        (((qK K : ℤ) ^ P.natDegree) ^ 3 * ((qK K : ℤ) ^ P.natDegree - 1) : ℤ) := by
      exact_mod_cast hparseval_Z
    push_cast at hcast
    rw [← pow_mul, mul_comm P.natDegree 3] at hcast
    exact hcast
  refine ⟨hparseval_R, ?_⟩
  rw [hparseval_R]
  have hdiv : ((qK K : ℝ) ^ (3 * P.natDegree) * ((qK K : ℝ) ^ P.natDegree - 1)) /
      (qK K : ℝ) ^ (2 * P.natDegree) =
      (1 - (qK K : ℝ) ^ (-(P.natDegree : ℤ))) * ((qK K : ℝ) ^ P.natDegree) ^ 2 := by
    rw [zpow_neg, zpow_natCast]
    have h1 : (qK K : ℝ) ^ (3 * P.natDegree) = (qK K : ℝ) ^ (2 * P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
      rw [← pow_add]; congr 1; omega
    rw [h1]
    field_simp [hqpos.ne']
  rw [hdiv, Real.sqrt_mul (by
    rw [zpow_neg, zpow_natCast, sub_nonneg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [qK_cast_ge_two (K := K)]))),
    Real.sqrt_sq (by positivity)]

end ConductorSquaredBarrier

section SubsetSumLemma

set_option maxHeartbeats 4000000 in
theorem subset_sum_third_half_partition {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (_hpos : ∀ i ∈ s, 0 < x i)
    (hsum : ∑ i ∈ s, x i = 1)
    (hle : ∀ i ∈ s, x i ≤ 1 / 2) :
    ∃ I ⊆ s, I.Nonempty ∧ 1 / 3 ≤ ∑ i ∈ I, x i ∧ ∑ i ∈ I, x i ≤ 1 / 2 := by
  have hsne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨a₁, ha₁s, ha₁max⟩ := Finset.exists_max_image s x hsne
  by_cases h1 : 1 / 3 ≤ x a₁
  · exact ⟨{a₁}, Finset.singleton_subset_iff.mpr ha₁s, Finset.singleton_nonempty a₁,
      by simpa using h1, by simpa using hle a₁ ha₁s⟩
  · push Not at h1
    have hs1ne : (s.erase a₁).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have heq : s = {a₁} := by
        ext i; constructor
        · intro hi
          by_contra hne
          have hmem : i ∈ s.erase a₁ := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hi⟩
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        · intro hi; rw [Finset.mem_singleton.mp hi]; exact ha₁s
      rw [heq, Finset.sum_singleton] at hsum; linarith
    obtain ⟨a₂, ha₂e, ha₂max⟩ := Finset.exists_max_image (s.erase a₁) x hs1ne
    have ha₂s : a₂ ∈ s := Finset.mem_of_mem_erase ha₂e
    have ha₂ne : a₂ ≠ a₁ := Finset.ne_of_mem_erase ha₂e
    have hx₂lt : x a₂ < 1 / 3 := lt_of_le_of_lt (ha₁max a₂ ha₂s) h1
    by_cases h12gt : 1 / 2 < x a₁ + x a₂
    ·
      set I : Finset ι := (s.erase a₁).erase a₂
      have hIsub : I ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hIsum : ∑ i ∈ I, x i = 1 - x a₁ - x a₂ := by
        have h1' := Finset.add_sum_erase s x ha₁s
        have h2' := Finset.add_sum_erase (s.erase a₁) x ha₂e
        dsimp only [I]; linarith
      have hIne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hIsum
        linarith
      exact ⟨I, hIsub, hIne, by linarith, by linarith⟩
    · push Not at h12gt
      by_cases h12ge : 1 / 3 ≤ x a₁ + x a₂
      · refine ⟨{a₁, a₂}, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro i hi; rcases Finset.mem_insert.mp hi with rfl | h2
          · exact ha₁s
          · rw [Finset.mem_singleton.mp h2]; exact ha₂s
        · rw [Finset.sum_pair ha₂ne.symm]; exact h12ge
        · rw [Finset.sum_pair ha₂ne.symm]; exact h12gt
      · push Not at h12ge

        have hrem_lt : ∀ b ∈ (s.erase a₁).erase a₂, x b < 1 / 6 := fun b hb => by
          have hb1 : b ∈ s.erase a₁ := Finset.mem_of_mem_erase hb
          have hba₂ : x b ≤ x a₂ := ha₂max b hb1
          have ha₂a₁ : x a₂ ≤ x a₁ := ha₁max a₂ ha₂s
          linarith

        have hgreedy : ∀ (R : Finset ι), Disjoint R {a₁, a₂} →
            (∀ b ∈ R, x b < 1 / 6) →
            1 / 3 ≤ x a₁ + x a₂ + ∑ b ∈ R, x b →
            ∃ J ⊆ R, 1 / 3 ≤ x a₁ + x a₂ + ∑ b ∈ J, x b ∧ x a₁ + x a₂ + ∑ b ∈ J, x b ≤ 1 / 2 := by
          intro R
          induction R using Finset.induction_on with
          | empty => intro _ _ hge; simp at hge; linarith
          | insert b t hbt ih =>
            intro hdisj hlt hge
            have hdisj_t : Disjoint t {a₁, a₂} :=
              Finset.disjoint_of_subset_left (Finset.subset_insert b t) hdisj
            have hlt_t : ∀ c ∈ t, x c < 1 / 6 := fun c hc => hlt c (Finset.mem_insert_of_mem hc)
            by_cases ht : 1 / 3 ≤ x a₁ + x a₂ + ∑ c ∈ t, x c
            · obtain ⟨J, hJt, hlo, hhi⟩ := ih hdisj_t hlt_t ht
              exact ⟨J, hJt.trans (Finset.subset_insert b t), hlo, hhi⟩
            · push Not at ht
              rw [Finset.sum_insert hbt] at hge
              have hxb := hlt b (Finset.mem_insert_self b t)
              exact ⟨insert b t, Subset.rfl, by rw [Finset.sum_insert hbt]; linarith,
                by rw [Finset.sum_insert hbt]; linarith⟩
        set R : Finset ι := (s.erase a₁).erase a₂
        have hRdisj : Disjoint R {a₁, a₂} := by
          rw [Finset.disjoint_right]
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | h2
          · exact fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
          · rw [Finset.mem_singleton.mp h2]; exact fun h => (Finset.mem_erase.mp h).1 rfl
        have hRsum : x a₁ + x a₂ + ∑ b ∈ R, x b = 1 := by
          have h1' := Finset.add_sum_erase s x ha₁s
          have h2' := Finset.add_sum_erase (s.erase a₁) x ha₂e
          dsimp only [R]; linarith
        obtain ⟨J, hJR, hJlo, hJhi⟩ := hgreedy R hRdisj hrem_lt (by linarith)
        have hJdisj : Disjoint J {a₁, a₂} := Finset.disjoint_of_subset_left hJR hRdisj
        refine ⟨J ∪ {a₁, a₂}, ?_, ?_, ?_, ?_⟩
        · refine Finset.union_subset (hJR.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) ?_
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | h2
          · exact ha₁s
          · rw [Finset.mem_singleton.mp h2]; exact ha₂s
        · exact ⟨a₁, Finset.mem_union_right J (Finset.mem_insert_self a₁ _)⟩
        · rw [Finset.sum_union hJdisj, Finset.sum_pair ha₂ne.symm]; linarith
        · rw [Finset.sum_union hJdisj, Finset.sum_pair ha₂ne.symm]; linarith

end SubsetSumLemma

end SuperPolyChar2.Part36a

end Part36aConductorSquaredBarrier

