import Conjectures.TwinPrimes.ChenAllRangeGrh.Core1D

namespace ChenMidRange
open Finset Real
namespace OrdinaryRows
open ChenSections UpperSupportProof
theorem ap_one_mod_three {x : ℕ} (hx : 3 ≤ x) :
    WeightedChenRows.ap (oddPrimeSupport x) (weight x) (fun p => p+2) 1 =
      TwinMidQuadratic.weightedPrimeAP x 3 1 + TwinMidQuadratic.weightedPrimeAP x 3 2 +
        weight x 3 - weight x 2 := by
  classical
  let P (a p : ℕ) := if p.Prime ∧ Nat.ModEq 3 p a then weight x p else 0
  have e (a : ℕ) : TwinMidQuadratic.weightedPrimeAP x 3 a = ∑ p ∈ range (x+1), P a p := by
    simp only [TwinMidQuadratic.weightedPrimeAP,Nat.floor_natCast,← Nat.range_succ_eq_Icc_zero,P,weight]
  have ec (c : ℕ) (hc : c ≤ x) : weight x c =
      ∑ p ∈ range (x+1), if p = c then weight x c else 0 := by
    simp [show c < x+1 by omega]
  rw [e,e,ec 3 hx,ec 2 (by omega),← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  unfold WeightedChenRows.ap oddPrimeSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h2 : p = 2
  · subst p; norm_num [P,Nat.ModEq]
  by_cases h3 : p = 3
  · subst p; norm_num [P,Nat.ModEq]
  by_cases hp : p.Prime
  · have ho : 2 < p := by have := hp.two_le; omega
    have hn : Nat.mod p 3 ≠ 0 := fun h =>
      h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have ht : Nat.mod p 3 < 3 := Nat.mod_lt _ (by decide)
    have hh : Nat.mod p 3 = 1 ∨ Nat.mod p 3 = 2 := by omega
    have he (a : ℕ) : Nat.ModEq 3 p a ↔ Nat.mod p 3 = Nat.mod a 3 := Iff.rfl
    rcases hh with h | h <;> simp [P,hp,ho,h2,h3,he,h,
      show Nat.mod 1 3 = 1 from rfl, show Nat.mod 2 3 = 2 from rfl]
  · simp [P,hp,h2,h3]
theorem unit_ap_error (H : GRH) {x : ℕ} (hx : 4*10^20 ≤ x) :
    WeightedChenRows.err (oddPrimeSupport x) (weight x) (fun p => p+2) ((x:ℝ)/6) 1 ≤
      2*(0.322 * Conjectures.Goldbach.GmUnsmoothPsiApAux.rhsBound x 3 +
        (Real.log 4 * Real.sqrt x + 2 * (x:ℝ)^(1/3:ℝ) * Real.log x)/4) + Real.log x/4 := by
  have h1 := TwinMidQuadratic.quadratic_prime_grh H (x:=x) (d:=3) (a:=1)
    (by exact_mod_cast hx) (by decide) (by decide)
  have h2 := TwinMidQuadratic.quadratic_prime_grh H (x:=x) (d:=3) (a:=2)
    (by exact_mod_cast hx) (by decide) (by decide)
  rw [show Nat.totient 3 = 2 by decide] at h1 h2
  norm_num1 at h1 h2
  have hw2 := weight_bounds (x:=x) (p:=2) (by omega) (by omega)
  have hw3 := weight_bounds (x:=x) (p:=3) (by omega) (by omega)
  have hlog : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))
  have hnn : 0 ≤ Real.log 4 * Real.sqrt x + 2 * (x:ℝ)^(1/3:ℝ) * Real.log x := by positivity
  unfold WeightedChenRows.err
  rw [ap_one_mod_three (by omega : 3 ≤ x)]
  simp only [Nat.totient_one, Nat.cast_one, div_one]
  apply abs_le.mpr
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hw2.1,hw2.2,hw3.1,hw3.2]
open WeightedChenRows ChenSections.UpperBranchWeights ChenSections.UpperBranchProof
def rowSupport (Q : Finset ℕ) (L : DivisorRow) (U : ℕ → DivisorRow) :=
  L.divisors ∪ Q.biUnion (fun q => (U q).divisors.image (fun d => q*d))
noncomputable def rowCoeff (Q : Finset ℕ) (L : DivisorRow) (U : ℕ → DivisorRow) (m : ℕ) : ℝ :=
  signedForm Q L U (fun n => if n = m then 1 else 0)
def jointSupport (Q P : Finset ℕ) (L : DivisorRow) (U S : ℕ → DivisorRow) :=
  rowSupport Q L U ∪ P.biUnion (fun q => (S q).divisors.image (fun d => q^2*d))
noncomputable def jointCoeff (Q P : Finset ℕ) (L : DivisorRow) (U S : ℕ → DivisorRow) (m : ℕ) : ℝ :=
  rowCoeff Q L U m - ∑ q ∈ P, rowForm (q^2) (S q) (fun n => if n=m then 1 else 0)
theorem joint_signed_collect (Q P : Finset ℕ) (L : DivisorRow) (U S : ℕ → DivisorRow) (E : ℕ → ℝ) :
    signedForm Q L U E - (∑ q ∈ P, rowForm (q^2) (S q) E) =
      ∑ m ∈ jointSupport Q P L U S, jointCoeff Q P L U S m * E m := by
  classical
  let D := jointSupport Q P L U S
  have hor : signedForm Q L U E = ∑ m ∈ D, rowCoeff Q L U m * E m := by
    apply signedForm_collect
    · exact fun _ hd => mem_union_left _ (mem_union_left _ hd)
    · exact fun q hq d hd => mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨q,hq,mem_image.mpr ⟨d,hd,rfl⟩⟩))
  have hsq (q : ℕ) (hq : q ∈ P) : rowForm (q^2) (S q) E =
      ∑ m ∈ D, rowForm (q^2) (S q) (fun n => if n=m then 1 else 0) * E m := by
    exact rowForm_collect _ _ D _ fun d hd => mem_union_right _ (mem_biUnion.mpr
      ⟨q,hq,mem_image.mpr ⟨d,hd,rfl⟩⟩)
  rw [hor, Finset.sum_congr rfl hsq, Finset.sum_comm (s:=P) (t:=D), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun m _ => by simp only [jointCoeff,sub_mul,Finset.sum_mul])
open WeightedChenRows.Folded ChenSections.UpperErrorCharacterAbel
end OrdinaryRows
noncomputable def profile (x : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  if n ≤ x then ((n:ℝ)/x)*(1-(n:ℝ)/x)*(log x*(1+log ((n:ℝ)/x)/b)) else 0
theorem profile_moments (x a : ℕ) (hx : 0 < x) (ha : 0 < a) (b : ℝ) (hb : b ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p ∧ a*p ≤ x) :
    let U := (x:ℝ)/a
    (∑ p ∈ P, profile x b (a*p)) / U = log x *
      ((1-log U/b)*((∑ p ∈ P, (p:ℝ))/U^2 - (∑ p ∈ P, (p:ℝ)^2)/U^3) +
      (1/b)*((∑ p ∈ P, (p:ℝ)*log p)/U^2 - (∑ p ∈ P, (p:ℝ)^2*log p)/U^3)) := by
  let U := (x:ℝ)/a
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hU : 0 < U := div_pos hx' ha'
  let f (p : ℕ) := log (x:ℝ) * ((1-log U/b)*((p:ℝ)/U^2-(p:ℝ)^2/U^3) +
    (1/b)*(((p:ℝ)*log p)/U^2-((p:ℝ)^2*log p)/U^3))
  have he (p : ℕ) (hp : p ∈ P) : profile x b (a*p) / U = f p := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hP p hp).1
    have heq : (a:ℝ)*p/x = p/U := by dsimp [U]; field_simp
    unfold profile
    rw [ite_eq_left (hP p hp).2,Nat.cast_mul,heq,Real.log_div hp0.ne' hU.ne']
    dsimp only [f]
    field_simp
    ring
  change (∑ p ∈ P, profile x b (a*p))/U = _
  rw [Finset.sum_div, Finset.sum_congr rfl he]
  dsimp only [f]
  simp only [Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, mul_sub, mul_add]
  ring
theorem shifted_weight_pointwise {x p : ℕ} {b : ℝ} (hx : 2 ≤ x) (hp : 0 < p)
    (hpx : p ≤ x) (hb : log (x:ℝ) ≤ b) :
    weight x p ≤ profile x b (p+2) + (2/(x:ℝ))*log p := by
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have hL : 0 < log (x:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < x))
  have hb0 : 0 < b := hL.trans_le hb
  let u : ℝ := (p:ℝ)/x
  let v : ℝ := ((p+2:ℕ):ℝ)/x
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := (div_le_one hx0).mpr (by exact_mod_cast hpx)
  have hv : 0 < v := by unfold v; positivity
  have hvu : v = u + 2/(x:ℝ) := by unfold u v; push_cast; ring
  have huv : u ≤ v := by rw [hvu]; linarith [show 0 ≤ 2/(x:ℝ) by positivity]
  have hlp : 0 ≤ log (p:ℝ) := Real.log_natCast_nonneg _
  unfold weight profile
  by_cases hn : p+2 ≤ x
  · rw [ite_eq_left hn]
    change u*(1-u)*log p ≤ v*(1-v)*(log x*(1+log v/b)) + 2/(x:ℝ)*log p
    have hv1 : v ≤ 1 := (div_le_one hx0).mpr (by exact_mod_cast hn)
    have hquad : u*(1-u) ≤ v*(1-v)+2/(x:ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2-u-v by linarith)]
    have hlogv : log v ≤ 0 := Real.log_nonpos hv.le hv1
    have hratio : log (x:ℝ) / b ≤ 1 := (div_le_one hb0).mpr hb
    have hscaled : log v ≤ (log (x:ℝ)/b)*log v := by
      simpa using mul_le_mul_of_nonpos_right hratio hlogv
    have heq : log (x:ℝ) + log v = log ((p+2:ℕ):ℝ) := by
      rw [show log v = log ((p+2:ℕ):ℝ) - log (x:ℝ) by
        unfold v; rw [Real.log_div (by positivity) hx0.ne']]
      ring
    have hpl : log (p:ℝ) ≤ log ((p+2:ℕ):ℝ) :=
      Real.log_le_log hp0 (by exact_mod_cast (by omega : p ≤ p+2))
    have hmajor : log (p:ℝ) ≤ log x*(1+log v/b) := by
      calc
        _ ≤ log (x:ℝ) + log v := heq.symm ▸ hpl
        _ ≤ log (x:ℝ) + (log (x:ℝ)/b)*log v := by linarith
        _ = _ := by ring
    have hqw : 0 ≤ v*(1-v) := mul_nonneg hv.le (sub_nonneg.mpr hv1)
    nlinarith only [mul_le_mul_of_nonneg_right hquad hlp, mul_le_mul_of_nonneg_left hmajor hqw]
  · rw [ite_eq_right hn,zero_add]
    change u*(1-u)*log p ≤ 2/(x:ℝ)*log p
    have hv1 : 1 ≤ v := (one_le_div hx0).mpr (by exact_mod_cast (by omega : x ≤ p+2))
    apply mul_le_mul_of_nonneg_right _ hlp
    nlinarith [sq_nonneg (1-u)]
theorem shifted_weight_sum (x z y : ℕ) (b : ℝ) (hx : 2 ≤ x) (hb : log (x:ℝ) ≤ b) :
    (∑ p ∈ sifted x z, switchedWeight y (p+2) (weight x p)) ≤
      (∑ p ∈ sifted x z, switchedWeight y (p+2) (profile x b (p+2))) + 2*log 4 := by
  classical
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hinfo {p : ℕ} (hp : p ∈ sifted x z) : p.Prime ∧ p ≤ x := by
    simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.2.1, by omega⟩
  have hrow (p : ℕ) (hp : p ∈ sifted x z) :
      switchedWeight y (p+2) (weight x p) ≤ switchedWeight y (p+2) (profile x b (p+2)) +
        (2/(x:ℝ))*log p := by
    have h := shifted_weight_pointwise hx (hinfo hp).1.pos (hinfo hp).2 hb
    have hfee : 0 ≤ (2/(x:ℝ))*log p := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    unfold switchedWeight
    split_ifs <;> linarith
  have htheta : (∑ p ∈ sifted x z, log (p:ℝ)) ≤ Chebyshev.theta x := by
    rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hinfo hp).1.one_le,(hinfo hp).2⟩,(hinfo hp).1⟩
    · exact fun i _ _ => Real.log_natCast_nonneg i
  have he := (Finset.sum_le_sum hrow)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at he
  have ht := mul_le_mul_of_nonneg_left
    (htheta.trans (Chebyshev.theta_le_log4_mul_x hx0.le)) (show 0 ≤ 2/(x:ℝ) by positivity)
  have hid : (2/(x:ℝ))*(log 4*x) = 2*log 4 := by field_simp
  rw [hid] at ht
  linarith only [he,ht]
end ChenMidRange
namespace ChenMidRange.OrdinaryRows
open Finset Real WeightedChenRows.Folded BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.SmoothExplicitFormula
noncomputable section
def mangoldtWeight (x n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * ordQuadKernel ((n:ℝ)/x)
theorem primitive_mangoldt_column (H : GRH) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℕ} (hx : 0 < x) :
    |column (Icc 1 x) (mangoldtWeight x) χ| ≤
      (50/193 * log r - 1/16) * sqrt x + 1/2 + (log r + 70) * (x:ℝ)^(-(1/4:ℝ)) := by
  have line : BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine :=
    fun _ _ _ hp _ h₀ h₁ hz => GoldbachR581.Triangular.re_eq_half_of_grh H hp h₀ h₁ hz
  have hcol : column (Icc 1 x) (mangoldtWeight x) χ =
      (star (χ (-2 : ZMod r)) * smoothedPsiChar ordQuadKernel (x:ℝ) χ).re := by
    unfold smoothedPsiChar column mangoldtWeight kernel
    rw [Nat.floor_natCast, mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro n hn
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  rw [hcol]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_star]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Z,hZ,h⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum χ hχ hne line
    (Nat.cast_pos.mpr hx) hε
  have hz := mul_le_mul_of_nonneg_right (quad_zero_sum_bound_primitive χ hχ hne line Z hZ)
    (sqrt_nonneg (x:ℝ))
  have hpar : (if χ (-1) = 1 then (1/2:ℝ) else 0) ≤ 1/2 := by split_ifs <;> norm_num
  linarith only [h,hz,hpar]
theorem mangoldt_to_primes {x : ℕ} (hx : 2 ≤ x) (g : ℕ → ℝ)
    (hg : ∀ n ∈ Icc 1 x, ¬(n.Prime ∧ 2 < n) → g n ≤ 1) :
    (∑ n ∈ Icc 1 x, mangoldtWeight x n * g n) -
      (∑ p ∈ oddPrimeSupport x, weight x p * g p) ≤
      (log 4 * sqrt x + 2*(x:ℝ)^(1/3:ℝ) * log x)/4 + weight x 2 := by
  classical
  let K (n : ℕ) := (n:ℝ)/x*(1-(n:ℝ)/x)
  let W (n : ℕ) := K n * ArithmeticFunction.vonMangoldt n
  let P (n : ℕ) := if n.Prime then weight x n else 0
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hw (n : ℕ) (hn : n ∈ Icc 1 x) : mangoldtWeight x n = W n ∧ 0 ≤ W n := by
    have hn0 : 0 < (n:ℝ)/x := div_pos (by exact_mod_cast (mem_Icc.mp hn).1) hx0
    have hn1 : (n:ℝ)/x ≤ 1 := (div_le_one hx0).mpr (by exact_mod_cast (mem_Icc.mp hn).2)
    refine ⟨by simp [mangoldtWeight,ordQuadKernel,hn0,hn1,W,K,mul_comm], ?_⟩
    exact mul_nonneg (mul_nonneg hn0.le (sub_nonneg.mpr hn1)) ArithmeticFunction.vonMangoldt_nonneg
  have hP (p : ℕ) (hp : p.Prime) : W p = weight x p := by
    simp [W,K,weight,ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hset : oddPrimeSupport x = (Icc 1 x).filter (fun n => n.Prime ∧ 2<n) := by
    ext i
    simp only [oddPrimeSupport,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨hi,hp,h₂⟩
      exact ⟨⟨by omega,by omega⟩,hp,h₂⟩
    · rintro ⟨⟨_,hi⟩,hp,h₂⟩
      exact ⟨by omega,hp,h₂⟩
  rw [hset,sum_filter,← sum_sub_distrib]
  have hf : (∑ n ∈ Icc 1 x, (mangoldtWeight x n * g n -
      (if n.Prime ∧ 2<n then weight x n * g n else 0))) ≤
      ∑ n ∈ Icc 1 x, (W n - P n + if n=2 then weight x 2 else 0) := by
    apply sum_le_sum
    intro n hn
    rw [(hw n hn).1]
    by_cases hp : n.Prime
    · rw [hP n hp]
      by_cases hn2 : n = 2
      · subst n
        have h := mul_le_mul_of_nonneg_left (hg 2 hn (by omega)) (weight_bounds (by omega) hx).1
        simpa [P,Nat.prime_two] using h
      · have ht : 2 < n := by have := hp.two_le; omega
        simp [P,hp,ht,hn2]
    · have hn2 : n ≠ 2 := fun he => hp (he ▸ Nat.prime_two)
      simpa [P,hp,hn2] using mul_le_mul_of_nonneg_left (hg n hn (by simp [hp])) (hw n hn).2
  apply hf.trans
  rw [sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (mem_Icc.mpr ⟨by decide,hx⟩),sum_sub_distrib]
  apply add_le_add_left
  have h := (TwinMidQuadratic.prime_power_loss (x:=(x:ℝ)) (by exact_mod_cast hx) 1 0).2
  have hI : Icc 0 x = insert 0 (Icc 1 x) := by ext n; simp only [mem_Icc,mem_insert]; omega
  simpa [TwinMidQuadratic.weightedAP,TwinMidQuadratic.coeff,TwinMidQuadratic.weightedPrimeAP,
    Nat.floor_natCast,hI,Finset.sum_insert,weight,W,P,K,Nat.modEq_one] using h
open WeightedChenRows ChenSections.UpperBranchProof ChenSections.UpperBranchWeights
open ChenSections.UpperSupportProof
def powerDebit (x : ℕ) : ℝ :=
  (log 4 * sqrt x + 2*(x:ℝ)^(1/3:ℝ)*log x)/4 + weight x 2
open ChenSections.PrimitiveCharacters ChenSections.SquarefreeCharacters in
theorem primitive_card_coprime {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    (primitiveFamily (m*n)).card = (primitiveFamily m).card * (primitiveFamily n).card := by
  rw [← primitiveFamily_image hc,card_image_of_injective _ (glue_bijective hc).injective,card_product]
open ChenSections.PrimitiveCharacters in
theorem primitive_card_squarefree {n : ℕ} (hn : Squarefree n) :
    (primitiveFamily n).card = ∏ p ∈ n.primeFactors, (p-2) := by
  classical
  have prod (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
      (primitiveFamily (∏ p ∈ S, p)).card = ∏ p ∈ S, (p-2) := by
    induction S using Finset.induction_on with
    | empty =>
      have h : primitiveFamily 1 = {1} := by
        ext χ
        have he := Subsingleton.elim χ (1 : DirichletCharacter ℂ 1)
        rw [Finset.mem_singleton,he]
        simp only [primitiveFamily,mem_filter,mem_univ,true_and,iff_true]
        exact DirichletCharacter.conductor_one
      simp [h]
    | @insert p S hp ih =>
      have hP : p.Prime := hs p (mem_insert_self _ _)
      have hS : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      let : Fact p.Prime := ⟨hP⟩
      let : NeZero (∏ q ∈ S, q) := ⟨prod_ne_zero_iff.mpr fun q hq => (hS q hq).ne_zero⟩
      have hc : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hP (hS q hq)).mpr (fun he => hp (he ▸ hq))
      rw [prod_insert hp,prod_insert hp,primitive_card_coprime hc,primitiveFamily_card,ih hS]
  exact (congrArg (fun k => (primitiveFamily k).card) (Nat.prod_primeFactors_of_squarefree hn)).symm.trans
    (prod n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp))
open ChenSections.PrimitiveCharacters in
open ChenSections.PrimitiveCharacters in
theorem primitive_card_divisors {m : ℕ} (hm : 0 < m) :
    (∑ s ∈ m.divisors, ((primitiveFamily s).card : ℝ)) = m.totient := by
  let : NeZero m := ⟨hm.ne'⟩
  have hc : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,hc] using
    (all_conductors (d:=m) (fun _ => (1:ℝ))).symm
def columnBound (x r : ℕ) : ℝ :=
  if r = 1 then
    2*(0.322 * Conjectures.Goldbach.GmUnsmoothPsiApAux.rhsBound x 3 +
      (log 4 * sqrt x + 2*(x:ℝ)^(1/3:ℝ)*log x)/4) + log x/4 + powerDebit x
  else ((ChenSections.PrimitiveCharacters.primitiveFamily r).card : ℝ) *
    ((50/193 * log r - 1/16) * sqrt x + 1/2 + (log r + 70)*(x:ℝ)^(-(1/4:ℝ)))
def mangoldtFee (x : ℕ) (D : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  (∑ r ∈ D.biUnion Nat.divisors, |signedCoeff D a r| * columnBound x r) +
    ∑ d ∈ D, |a d| * (d.primeFactors.card * (log x/4))
open ChenSections.PrimitiveCharacters in
theorem sum_mark_conductors (D : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hdpos : ∀ d ∈ D, 0 < d) (hc : ∀ d ∈ D, m.Coprime d) (f : ℕ → ℝ) :
    (∑ u ∈ (D.image (fun d => m*d)).biUnion Nat.divisors, f u) =
      ∑ r ∈ D.biUnion Nat.divisors, ∑ s ∈ m.divisors, f (s*r) := by
  classical
  let T := D.biUnion Nat.divisors
  have cpr {r : ℕ} (hr : r ∈ T) : r.Coprime m := by
    obtain ⟨d,hd,hrd⟩ := mem_biUnion.mp hr
    exact (hc d hd).symm.of_dvd_left (Nat.dvd_of_mem_divisors hrd)
  let mult := fun t : ℕ × ℕ => t.2*t.1
  have hg {r s : ℕ} (hr : r ∈ T) (hs : s ∈ m.divisors) : (s*r).gcd m = s := by
    rw [(cpr hr).gcd_mul_right_cancel s, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hs)]
  have inj : Set.InjOn mult ↑(T ×ˢ m.divisors) := by
    rintro ⟨r,s⟩ h ⟨r',s'⟩ h' he
    obtain ⟨hr,hs⟩ := mem_product.mp h
    obtain ⟨hr',hs'⟩ := mem_product.mp h'
    change s*r = s'*r' at he
    have eqs : s = s' := (hg hr hs).symm.trans ((congrArg (fun v : ℕ => v.gcd m) he).trans (hg hr' hs'))
    subst s'
    have eqr := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hs) he
    exact Prod.ext eqr rfl
  have he : (D.image (fun d => m*d)).biUnion Nat.divisors = (T ×ˢ m.divisors).image mult := by
    ext k
    constructor
    · intro hk
      obtain ⟨v,hv,hk⟩ := mem_biUnion.mp hk
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      obtain ⟨s,r,hs,hr,he⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hk)
      exact mem_image.mpr ⟨(r,s), mem_product.mpr ⟨mem_biUnion.mpr ⟨d,hd,
        Nat.mem_divisors.mpr ⟨hr,(hdpos d hd).ne'⟩⟩,Nat.mem_divisors.mpr ⟨hs,hm.ne'⟩⟩,he⟩
    · intro hk
      obtain ⟨⟨r,s⟩,hp,rfl⟩ := mem_image.mp hk
      obtain ⟨ht,hs⟩ := mem_product.mp hp
      obtain ⟨d,hd,hr⟩ := mem_biUnion.mp ht
      exact mem_biUnion.mpr ⟨m*d,mem_image.mpr ⟨d,hd,rfl⟩, Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hs) (Nat.dvd_of_mem_divisors hr),
         (Nat.mul_pos hm (hdpos d hd)).ne'⟩⟩
  rw [he,Finset.sum_image inj,Finset.sum_product]
theorem deleted_mangoldt (x d : ℕ) (hx : 0 < x) (hd : 0 < d) :
    deleted (Icc 1 x) (mangoldtWeight x) d ≤ d.primeFactors.card * (log x/4) := by
  classical
  let A := (Icc 1 x).filter (fun n => ¬n.Coprime d)
  have hterm (n : ℕ) : |mangoldtWeight x n| ≤ ArithmeticFunction.vonMangoldt n /4 := by
    have hl := @ArithmeticFunction.vonMangoldt_nonneg n
    unfold mangoldtWeight ordQuadKernel
    split_ifs with h
    · rw [abs_of_nonneg (mul_nonneg hl (mul_nonneg h.1.le (sub_nonneg.mpr h.2)))]
      have hu : (n:ℝ)/x*(1-(n:ℝ)/x) ≤ 1/4 := by nlinarith [sq_nonneg ((n:ℝ)/x-1/2)]
      linarith only [mul_le_mul_of_nonneg_left hu hl]
    · rw [mul_zero,abs_zero]
      exact div_nonneg hl (by norm_num)
  have hs : A ⊆ (range (x+1)).filter (fun n => ¬n.Coprime d) := by
    intro n hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2),hc⟩
  calc
    _ = ∑ n ∈ A, |mangoldtWeight x n| := by simp [deleted,A,sum_filter,ite_not]
    _ ≤ ∑ n ∈ A, ArithmeticFunction.vonMangoldt n /4 := sum_le_sum fun n _ => hterm n
    _ = (∑ n ∈ A, ArithmeticFunction.vonMangoldt n)/4 := (Finset.sum_div _ _ _).symm
    _ ≤ _ := by
      have hb := (sum_le_sum_of_subset_of_nonneg hs
        (fun n _ _ => @ArithmeticFunction.vonMangoldt_nonneg n)).trans
          (Conjectures.Goldbach.FiniteFixedNonunitMangoldt d x hd hx)
      linarith only [hb]
theorem mangoldt_discrepancy (H : GRH) {x : ℕ} (hx : 4*10^20 ≤ x) (D : Finset ℕ)
    (a : ℕ → ℝ) (ho : ∀ d ∈ D, Odd d) :
    |∑ d ∈ D, a d * (ap (Icc 1 x) (mangoldtWeight x) (fun n => n+2) d -
      (x:ℝ)/6/d.totient)| ≤ mangoldtFee x D a := by
  classical
  apply (centered_error _ D _ a _ ho).trans
  apply add_le_add
  · apply sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases he : r = 1
    · subst r
      rw [primSum_one]
      simp only [columnBound,ite_true]
      have h₁ := mangoldt_to_primes (x:=x) (by omega) (fun _ => 1) (by intros; rfl)
      have h₂ := mangoldt_to_primes (x:=x) (by omega) (fun _ => -1) (by intros; norm_num)
      simp only [mul_one,mul_neg_one,sum_neg_distrib] at h₁ h₂
      have hp := unit_ap_error H hx
      simp only [WeightedChenRows.err,ap,one_dvd,ite_true,Nat.totient_one,Nat.cast_one,div_one] at hp
      unfold powerDebit
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hp).1,h₂],
        by linarith only [(abs_le.mp hp).2,h₁]⟩
    · obtain ⟨d,hd,hrd⟩ := mem_biUnion.mp hr
      let : NeZero r := ⟨(Nat.pos_of_mem_divisors hrd).ne'⟩
      simp only [columnBound,he,ite_false,sub_zero,primSum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _χ ∈ ChenSections.PrimitiveCharacters.primitiveFamily r,
            ((50/193 * log r - 1/16) * sqrt x + 1/2 + (log r + 70)*(x:ℝ)^(-(1/4:ℝ))) := by
          apply sum_le_sum
          intro χ hχ
          have hp := (mem_filter.mp hχ).2
          exact primitive_mangoldt_column H χ hp (fun heq => he (by
            simpa only [heq,DirichletCharacter.conductor_one] using hp.symm)) (by omega)
        _ = _ := by rw [sum_const,nsmul_eq_mul]
  · exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
      (deleted_mangoldt x d (by omega) (by obtain ⟨k,hk⟩ := ho d hd; omega)) (abs_nonneg _)
private def survives (z : ℝ) (q n : ℕ) : ℝ :=
  if q ∣ n+2 ∧ ∀ p ∈ eligiblePrimes 2 z, ¬p ∣ n+2 then 1 else 0
private def score (z : ℝ) (Q : Finset ℕ) (n : ℕ) : ℝ :=
  survives z 1 n - (∑ q ∈ Q, survives z q n)/2
private theorem score_le_one (z : ℝ) (Q : Finset ℕ) (n : ℕ) : score z Q n ≤ 1 := by
  have hu : survives z 1 n ≤ 1 := by unfold survives; split_ifs <;> norm_num
  have hl : 0 ≤ ∑ q ∈ Q, survives z q n := sum_nonneg fun q _ => by
    unfold survives; split_ifs <;> norm_num
  unfold score
  linarith only [hu,hl]
private theorem survive_sum (A : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) (q : ℕ) :
    sift A w (fun n => n+2) z q = ∑ n ∈ A, w n * survives z q n := by
  rw [sift,sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hd : q ∣ n+2 <;> simp [survives,hd]
private theorem score_sum (A : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) (Q : Finset ℕ) :
    (∑ n ∈ A, w n * score z Q n) = sift A w (fun n => n+2) z 1 -
      (∑ q ∈ Q, sift A w (fun n => n+2) z q)/2 := by
  simp_rw [survive_sum]
  rw [Finset.sum_comm (s:=Q) (t:=A),Finset.sum_div,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← mul_sum]
  unfold score
  ring
private theorem score_square_sum (A : Finset ℕ) (w : ℕ → ℝ) (z : ℝ) (Q P : Finset ℕ) :
    (∑ n ∈ A, w n * (score z Q n - ∑ q ∈ P, survives z (q^2) n)) =
      (sift A w (fun n => n+2) z 1 - (∑ q ∈ Q, sift A w (fun n => n+2) z q)/2) -
      ∑ q ∈ P, sift A w (fun n => n+2) z (q^2) := by
  simp_rw [mul_sub,Finset.mul_sum]
  rw [sum_sub_distrib,score_sum,Finset.sum_comm (s:=A) (t:=P)]
  simp_rw [survive_sum]
def markedRowFee (x m : ℕ) (R : DivisorRow) : ℝ :=
  mangoldtFee x (R.divisors.image (fun d => m*d)) (fun v => R.coefficient (v/m))
theorem marked_row_discrepancy (H : GRH) {x m : ℕ} (hx : 4*10^20 ≤ x)
    (hm : 0 < m) (R : DivisorRow) (ho : ∀ d ∈ R.divisors, Odd (m*d)) :
    |rowForm m R (fun d => ap (Icc 1 x) (mangoldtWeight x) (fun n => n+2) d -
      (x:ℝ)/6/d.totient)| ≤ markedRowFee x m R := by
  classical
  have hodd (v : ℕ) (hv : v ∈ R.divisors.image (fun d => m*d)) : Odd v := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact ho d hd
  have h := mangoldt_discrepancy H hx _ (fun v => R.coefficient (v/m)) hodd
  rw [sum_image (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hm hij)] at h
  simpa only [rowForm,Nat.mul_div_cancel_left _ hm,markedRowFee] using h
def separateRowFees (x : ℕ) (Q P : Finset ℕ) (L : DivisorRow) (U S : ℕ → DivisorRow) : ℝ :=
  markedRowFee x 1 L + (∑ q ∈ Q, markedRowFee x q (U q))/2 +
    ∑ q ∈ P, markedRowFee x (q^2) (S q)
theorem mangoldt_discrepancy_by_mark (H : GRH) {x : ℕ} (hx : 4*10^20 ≤ x)
    (Q P : Finset ℕ) (L : DivisorRow) (U S : ℕ → DivisorRow)
    (hQ : ∀ q ∈ Q, 0 < q) (hP : ∀ q ∈ P, 0 < q)
    (ho : ∀ d ∈ jointSupport Q P L U S, Odd d) :
    let E (d : ℕ) := ap (Icc 1 x) (mangoldtWeight x) (fun n => n+2) d - (x:ℝ)/6/d.totient
    |signedForm Q L U E - ∑ q ∈ P, rowForm (q^2) (S q) E| ≤ separateRowFees x Q P L U S := by
  classical
  dsimp only
  let E (d : ℕ) := ap (Icc 1 x) (mangoldtWeight x) (fun n => n+2) d - (x:ℝ)/6/d.totient
  have lower : |rowForm 1 L E| ≤ markedRowFee x 1 L := by
    apply marked_row_discrepancy H hx (by decide)
    intro d hd
    simpa only [one_mul] using ho d (mem_union_left _ (mem_union_left _ hd))
  have upper (q : ℕ) (hq : q ∈ Q) : |rowForm q (U q) E| ≤ markedRowFee x q (U q) := by
    apply marked_row_discrepancy H hx (hQ q hq)
    intro d hd
    exact ho _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨d,hd,rfl⟩⟩)))
  have square (q : ℕ) (hq : q ∈ P) : |rowForm (q^2) (S q) E| ≤ markedRowFee x (q^2) (S q) := by
    apply marked_row_discrepancy H hx (pow_pos (hP q hq) 2)
    intro d hd
    exact ho _ (mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_image.mpr ⟨d,hd,rfl⟩⟩))
  have hU := (Finset.abs_sum_le_sum_abs (fun q => rowForm q (U q) E) Q).trans (sum_le_sum upper)
  have hS := (Finset.abs_sum_le_sum_abs (fun q => rowForm (q^2) (S q) E) P).trans (sum_le_sum square)
  change |rowForm 1 L E - (∑ q ∈ Q, rowForm q (U q) E)/2 - ∑ q ∈ P, rowForm (q^2) (S q) E| ≤ _
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) hS)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add lower (div_le_div_of_nonneg_right hU (by norm_num))
theorem ordinary_mangoldt_square_rows_of_tail (H : GRH) {x z y R : ℕ} (hx : 4*10^20 ≤ x)
    (L : DivisorRow) (U S : ℕ → DivisorRow)
    (hl : ∀ n ∈ Icc 1 x, L.value (n+2) ≤
      (if ∀ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)), ¬p ∣ n+2 then 1 else 0))
    (hu : ∀ q ∈ medium z y, ∀ n ∈ Icc 1 x, q ∣ n+2 →
      (if ∀ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)), ¬p ∣ n+2 then 1 else 0) ≤ (U q).value (n+2))
    (hc : ∀ q ∈ medium z y, ∀ d ∈ (U q).divisors, q.Coprime d)
    (hs : ∀ q ∈ medium z R, ∀ n ∈ Icc 1 x, q^2 ∣ n+2 →
      (if ∀ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)), ¬p ∣ n+2 then 1 else 0) ≤ (S q).value (n+2))
    (hd : ∀ q ∈ medium z R, ∀ d ∈ (S q).divisors, (q^2).Coprime d)
    (ho : ∀ d ∈ jointSupport (medium z y) (medium z R) L U S, Odd d)
    (tail : ℝ) (htail : (∑ p ∈ sifted x z, if Squarefree (p+2) then 0 else weight x p) ≤
      (∑ q ∈ medium z R, sift (oddPrimeSupport x) (weight x) (fun p => p+2) (↑(z+1:ℕ)) (q^2)) + tail) :
    let Q := medium z y
    let P := medium z R
    let W := (x:ℝ)/6
    W*L.mass - (∑ q ∈ Q, W/q.totient*(U q).mass)/2 -
      (∑ q ∈ P, W/(q^2).totient*(S q).mass) -
      min (mangoldtFee x (jointSupport Q P L U S) (jointCoeff Q P L U S))
        (separateRowFees x Q P L U S) - powerDebit x -
      tail ≤
      ∑ p ∈ sifted x z, ordinaryWeight y (p+2) (weight x p) := by
  classical
  dsimp only
  let Q := medium z y
  let P := medium z R
  let Z : ℝ := ↑(z+1:ℕ)
  let A := Icc 1 x
  let W := (x:ℝ)/6
  let D := jointSupport Q P L U S
  let E (d : ℕ) := ap A (mangoldtWeight x) (fun n => n+2) d - W/d.totient
  have hw (n : ℕ) (_ : n ∈ A) : 0 ≤ mangoldtWeight x n := by
    unfold mangoldtWeight ordQuadKernel
    split_ifs with h
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2))
    · simp
  have hrow := ordinary_signed A _ _ W Z Q L U hw hl hu hc
  have hsq (q : ℕ) (hq : q ∈ P) : sift A (mangoldtWeight x) (fun n => n+2) Z (q^2) ≤
      W/(q^2).totient*(S q).mass + rowForm (q^2) (S q) E := by
    unfold E
    rw [← expand_signed A _ _ W (q^2) (S q) (hd q hq)]
    apply sum_le_sum
    intro n hn
    obtain ⟨hn,hq'⟩ := mem_filter.mp hn
    exact mul_le_mul_of_nonneg_left (hs q hq n hn hq') (hw n hn)
  have hsum := sum_le_sum hsq
  rw [sum_add_distrib] at hsum
  have hfund := (abs_le.mp (mangoldt_discrepancy H hx D (jointCoeff Q P L U S) ho)).1
  change -mangoldtFee x D (jointCoeff Q P L U S) ≤ ∑ d ∈ D, jointCoeff Q P L U S d * E d at hfund
  rw [← joint_signed_collect] at hfund
  have hmark := (abs_le.mp (mangoldt_discrepancy_by_mark H hx Q P L U S
    (fun _ hq => (mem_filter.mp hq).2.pos) (fun _ hq => (mem_filter.mp hq).2.pos) ho)).1
  have hboth : -(min (mangoldtFee x D (jointCoeff Q P L U S)) (separateRowFees x Q P L U S)) ≤
      signedForm Q L U E - ∑ q ∈ P, rowForm (q^2) (S q) E := by
    rcases le_total (mangoldtFee x D (jointCoeff Q P L U S)) (separateRowFees x Q P L U S) with h | h
    · simpa only [min_eq_left h] using hfund
    · simpa only [min_eq_right h] using hmark
  have hpow := mangoldt_to_primes (by omega : 2 ≤ x)
    (fun n => score Z Q n - ∑ q ∈ P, survives Z (q^2) n) (fun n _ _ =>
      (sub_le_self _ (sum_nonneg (fun q _ => by unfold survives; split_ifs <;> norm_num))).trans
        (score_le_one _ _ _))
  rw [score_square_sum,score_square_sum] at hpow
  rw [ordinary_decomposition]
  dsimp only [P,Q,A,W,D,E,Z] at hrow hsum hboth hpow
  unfold powerDebit
  linarith only [hrow,hsum,hboth,hpow,htail]
open ChenSections.UpperMassProof
def sievePrimes (z : ℕ) : List ℕ :=
  ((List.range (z+1)).filter (fun p => decide (2 < p ∧ p.Prime))).reverse
theorem sievePrimes_nodup (z : ℕ) : (sievePrimes z).Nodup := by
  simp only [sievePrimes,List.nodup_reverse]
  exact List.nodup_range.filter _
theorem sievePrimes_sorted (z : ℕ) : (sievePrimes z).Pairwise (· ≥ ·) := by
  rw [sievePrimes,List.pairwise_reverse]
  exact (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)).filter _
theorem mem_sievePrimes {p z : ℕ} :
    p ∈ sievePrimes z ↔ (2 < p ∧ p ≤ z) ∧ p.Prime := by
  simp [sievePrimes,and_left_comm,and_comm]
private theorem sievePrimes_eligible {p z : ℕ} :
    p ∈ sievePrimes z ↔ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)) := by
  rw [mem_sievePrimes, mem_eligible]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    exact ⟨⟨hp,by exact_mod_cast (show p < z+1 by omega)⟩,
      fun h => (not_le_of_gt hlo) (Nat.le_of_dvd (by decide) h)⟩
  · rintro ⟨⟨hp,hpz⟩,hne⟩
    have hu : p < z+1 := by exact_mod_cast hpz
    have htwo : p ≠ 2 := by rintro rfl; exact hne (dvd_refl _)
    exact ⟨⟨by have := hp.two_le; omega,by omega⟩,hp⟩
def stoppedRow (passes : List ℕ → ℕ → Bool) (upper : Bool) (z : ℕ) : DivisorRow :=
  ⟨((retainedWords passes upper (sievePrimes z) []).map List.prod).toFinset,
    retainedCoefficient passes upper (sievePrimes z)⟩
private theorem stoppedRow_sum (passes : List ℕ → ℕ → Bool) (b : Bool) (z : ℕ) (F : ℕ → ℝ) :
    let R := stoppedRow passes b z
    (∑ d ∈ R.divisors, R.coefficient d * F d) =
      ∑ d ∈ possibleModuli (sievePrimes z), retainedCoefficient passes b (sievePrimes z) d * F d := by
  have hnd : (sievePrimes z).Nodup := sievePrimes_nodup z
  have hp : ∀ p ∈ sievePrimes z, p.Prime := fun _ h => (mem_sievePrimes.mp h).2
  rw [sum_on_possibleModuli passes b _ hnd hp F]
  dsimp only [stoppedRow]
  rw [List.sum_toFinset _ (retained_moduli_nodup passes b _ [] hnd hp)]
  simp only [List.map_map,Function.comp_def]
open scoped Classical in
theorem stoppedRow_pointwise (passes : List ℕ → ℕ → Bool) (z n : ℕ) :
    (stoppedRow passes false z).value n ≤
        (if ∀ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)), ¬p ∣ n then 1 else 0) ∧
    (if ∀ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)), ¬p ∣ n then 1 else 0) ≤
        (stoppedRow passes true z).value n := by
  classical
  have he (b : Bool) : (stoppedRow passes b z).value n =
      ∑ d ∈ possibleModuli (sievePrimes z), if d ∣ n then retainedCoefficient passes b (sievePrimes z) d else 0 := by
    calc
      _ = ∑ d ∈ (stoppedRow passes b z).divisors,
          (stoppedRow passes b z).coefficient d * (if d ∣ n then 1 else 0) := by
        unfold DivisorRow.value ChenSections.UpperBranchProof.divisorWeight
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d ∣ n <;> simp [hd]
      _ = _ := by
        simpa only [mul_ite,mul_one,mul_zero] using stoppedRow_sum passes b z (fun d => if d ∣ n then 1 else 0)
  rw [he,he]
  have h := pointwise_divisor_sandwich passes (sievePrimes z) (sievePrimes_nodup z)
    (fun _ h => (mem_sievePrimes.mp h).2) n
  by_cases he : ∀ p ∈ eligiblePrimes 2 (↑(z+1:ℕ)), ¬p ∣ n
  · have hl : ∀ p ∈ sievePrimes z, ¬p ∣ n := fun p hp => he p (sievePrimes_eligible.mp hp)
    simpa only [ite_eq_left he,ite_eq_left hl] using h
  · have hl : ¬∀ p ∈ sievePrimes z, ¬p ∣ n := fun h => he fun p hp => h p (sievePrimes_eligible.mpr hp)
    simpa only [ite_eq_right he,ite_eq_right hl] using h
theorem stoppedRow_mass (passes : List ℕ → ℕ → Bool) (b : Bool) (z : ℕ) :
    (stoppedRow passes b z).mass =
      if b then (ChenSections.UpperMass.rosserMass primeDensity passes (sievePrimes z) []).1
      else (ChenSections.UpperMass.rosserMass primeDensity passes (sievePrimes z) []).2 := by
  rw [← coefficient_totient_sum passes b (sievePrimes z) (sievePrimes_nodup z) (fun _ h => (mem_sievePrimes.mp h).2)]
  simpa only [DivisorRow.mass,div_eq_mul_inv] using stoppedRow_sum passes b z (fun d => (d.totient:ℝ)⁻¹)
theorem stoppedRow_arithmetic (passes : List ℕ → ℕ → Bool) (b : Bool) {d z : ℕ}
    (hd : d ∈ (stoppedRow passes b z).divisors) :
    Odd d ∧ ∀ q, q.Prime → q ∣ d → q ≤ z := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  have hs := retained_sublist passes b (sievePrimes z) [] w hw
  have hw' := fun p hp => mem_sievePrimes.mp (hs.subset (a:=p) hp)
  refine ⟨?_,fun q hq hdiv => (hw' q (prime_dvd_list_product q hq w (fun p hp => (hw' p hp).2) hdiv)).1.2⟩
  have hodd : ∀ p ∈ w, Odd p := fun p hp =>
    (hw' p hp).2.odd_of_ne_two (ne_of_gt (hw' p hp).1.1)
  clear hw' hs hw hd
  induction w with
  | nil => simp
  | cons p w ih =>
    exact (hodd p (by simp)).mul (ih (fun q hq => hodd q (List.mem_cons_of_mem _ hq)))
def binGate (degree : ℕ → ℕ) (K : ℕ) (selected : List ℕ) (p : ℕ) : Bool :=
  decide ((selected.map degree).sum + 3*degree p < K)
def nextGap (K j : ℕ) (s : Bool × ℕ) : Option (Bool × ℕ) :=
  if s.1 && decide (K ≤ s.2+3*j) then none else some (!s.1,j+s.2)
def gapColumn (degree : ℕ → ℕ) (g : ℕ → ℝ) (K : ℕ) :
    List ℕ → Option (Bool × ℕ) → ℝ
  | [], none => 1
  | [], some _ => 0
  | p::ps, none => (1-g p) * gapColumn degree g K ps none
  | p::ps, some s => gapColumn degree g K ps (some s) +
      g p * gapColumn degree g K ps (nextGap K (degree p) s)
theorem gapColumn_volume (degree : ℕ → ℕ) (g : ℕ → ℝ) (K : ℕ) (ps : List ℕ) :
    gapColumn degree g K ps none = ChenSections.UpperMass.sieveProduct g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [gapColumn,ChenSections.UpperMass.sieveProduct,ih]
theorem gapColumn_rejection (degree : ℕ → ℕ) (g : ℕ → ℝ) (K : ℕ) (ps w : List ℕ) :
    let G := ChenSections.UpperMass.rejectedMass g (binGate degree K) ps w
    gapColumn degree g K ps (some (true,(w.map degree).sum)) = G.1 ∧
      gapColumn degree g K ps (some (false,(w.map degree).sum)) = G.2 := by
  induction ps generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨h1,h2⟩ := ih w
    obtain ⟨h3,h4⟩ := ih (p::w)
    simp only [List.map_cons,List.sum_cons] at h3 h4
    by_cases h : (w.map degree).sum+3*degree p < K
    · simp [gapColumn,ChenSections.UpperMass.rejectedMass,binGate,nextGap,h,Nat.not_le_of_lt h,
        h1,h2,h3,h4]
    · simp [gapColumn,ChenSections.UpperMass.rejectedMass,binGate,nextGap,h,Nat.le_of_not_gt h,
        gapColumn_volume,h1,h2,h3]
theorem binRow_mass_gaps (degree : ℕ → ℕ) (K z : ℕ) :
    let ps := sievePrimes z
    let V := ChenSections.UpperMass.sieveProduct primeDensity ps
    (stoppedRow (binGate degree K) true z).mass - V =
      gapColumn degree primeDensity K ps (some (true,0)) ∧
    V - (stoppedRow (binGate degree K) false z).mass =
      gapColumn degree primeDensity K ps (some (false,0)) := by
  let ps := sievePrimes z
  have h := ChenSections.UpperMass.firstRejectionDecomposition primeDensity (binGate degree K) ps []
  have e := gapColumn_rejection degree primeDensity K ps []
  simp only [List.map_nil,List.sum_nil] at e
  rw [stoppedRow_mass,stoppedRow_mass]
  exact ⟨h.1.trans e.1.symm,h.2.trans e.2.symm⟩
end
end ChenMidRange.OrdinaryRows
namespace ChenMidRange
open Finset Real
namespace SwitchedRows
open ChenSections UpperSupportProof UpperMassProof UpperBranchWeights
open scoped Classical
noncomputable def rowWeight (x y : ℕ) (b : ℝ) (p : ℕ) : ℝ :=
  switchedWeight y (p+2) (profile x b (p+2))
theorem profile_nonneg {x n : ℕ} {b : ℝ} (hx : 1 < x) (hn : 0 < n)
    (hb : log (x : ℝ) ≤ b) : 0 ≤ profile x b n := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : 0 < log (x : ℝ) := log_pos (by exact_mod_cast hx)
  have hb' := hL.trans_le hb
  unfold profile
  split_ifs with h
  · have hu : (n : ℝ) / x ≤ 1 := (div_le_one hx').mpr (by exact_mod_cast h)
    have hl : 0 ≤ 1 + log ((n : ℝ) / x) / b := by
      rw [Real.log_div hn'.ne' hx'.ne']
      have hre : -1 ≤ (log (n : ℝ) - log (x : ℝ)) / b :=
        (le_div_iff₀ hb').mpr (by linarith [Real.log_natCast_nonneg n])
      linarith
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (mul_nonneg hL.le hl)
  · exact le_rfl
theorem charged_factors {n z y : ℕ} (hn : 0 < n) (hs : Squarefree n)
    (hl : n.primeFactorsList.length = 3) (hr : ∀ q ∈ n.primeFactors, z < q)
    (hm : mediumCount y n ≤ 1) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ z < a ∧ a < b ∧ b < c ∧
      y < b ∧ n = a*b*c ∧ (mediumCount y n = 0 ↔ y < a) := by
  classical
  have hprod := Nat.prod_primeFactorsList hn.ne'
  have hsort := (Nat.primeFactorsList_sorted n).pairwise
  have hnodup := hs.nodup_primeFactorsList
  match he : n.primeFactorsList with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp [he] at hl
  | [a,b,c] =>
    rw [he] at hprod hsort hnodup
    have hset : n.primeFactors = {a,b,c} := by rw [← Nat.toFinset_factors, he]; simp
    have ham : a ∈ n.primeFactors := by simp [hset]
    have hbm : b ∈ n.primeFactors := by simp [hset]
    have hcm : c ∈ n.primeFactors := by simp [hset]
    have hab' := (List.pairwise_cons.mp hsort).1 b (by simp)
    have hbc' := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 c (by simp)
    have hab : a < b := lt_of_le_of_ne hab' (fun h => (List.nodup_cons.mp hnodup).1 (by simp [h]))
    have hbc : b < c := lt_of_le_of_ne hbc' (fun h => (List.nodup_cons.mp
      (List.nodup_cons.mp hnodup).2).1 (by simp [h]))
    have hyb : y < b := by
      by_contra! h
      exact (not_lt_of_ge hm) (Finset.one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ham,hab.le.trans h⟩,
        b, mem_filter.mpr ⟨hbm,h⟩, hab.ne⟩)
    refine ⟨a,b,c, Nat.prime_of_mem_primeFactors ham, Nat.prime_of_mem_primeFactors hbm,
      Nat.prime_of_mem_primeFactors hcm, hr a ham, hab, hbc, hyb, ?_, ?_⟩
    · simpa [mul_assoc] using hprod.symm
    · unfold mediumCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro hh
        exact lt_of_not_ge (hh ham)
      · intro hh q hq
        rw [hset] at hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> omega
theorem small_endpoint_vanish {x z y p : ℕ} (b : ℝ) (hp : p ∈ sifted x z)
    (hsmall : p+2 < (z+1)*(y+1)^2) :
    rowWeight x y b p = 0 := by
  classical
  by_cases h : Squarefree (p+2) ∧ (p+2).primeFactorsList.length = 3
  · by_cases hm : mediumCount y (p+2) ≤ 1
    · simp only [sifted, mem_filter] at hp
      obtain ⟨a,b',c,_,_,_,ha,_,hbc,hyb,hprod,_⟩ :=
        charged_factors (by omega) h.1 h.2 hp.2.2.2 hm
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul ha hyb) (hyb.trans hbc)
      rw [hprod] at hsmall
      exact False.elim ((not_le_of_gt hsmall) (by simpa [pow_two, Nat.mul_assoc] using hmul))
    · simp [rowWeight, switchedWeight, h, show mediumCount y (p+2) ≠ 0 by omega,
        show mediumCount y (p+2) ≠ 1 by omega]
  · simp [rowWeight, switchedWeight, h]
end SwitchedRows
theorem switched_kernel_norm (s : ℂ) (hs : s.re = 1 / 2) {b : ℝ} (hb : 2 / 3 ≤ b) :
    ‖(((s + 1) * (s + 2))⁻¹) * (1 - ((s + 1)⁻¹ + (s + 2)⁻¹) / (b : ℂ))‖ ≤
      ‖((s + 1) * (s + 2))⁻¹‖ := by
  let u := (s + 1)⁻¹
  let v := (s + 2)⁻¹
  have h₁ : (s + 1).re = 3 / 2 := by simp [hs]; norm_num
  have h₂ : (s + 2).re = 5 / 2 := by simp [hs]; norm_num
  have hu : u.re = 3 / 2 * Complex.normSq u := by
    dsimp [u]
    rw [Complex.inv_re, Complex.normSq_inv, h₁, div_eq_mul_inv]
  have hv : v.re = 5 / 2 * Complex.normSq v := by
    dsimp [v]
    rw [Complex.inv_re, Complex.normSq_inv, h₂, div_eq_mul_inv]
  have hadd : Complex.normSq (u + v) ≤ 2 * Complex.normSq u + 2 * Complex.normSq v := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith only [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  have hsum : Complex.normSq (u + v) ≤ (4 / 3) * (u + v).re := by
    rw [Complex.add_re, hu, hv]
    linarith only [hadd, Complex.normSq_nonneg v]
  have hn : 0 ≤ (u + v).re := by
    rw [Complex.add_re, hu, hv]
    linarith only [Complex.normSq_nonneg u, Complex.normSq_nonneg v]
  have hbig := mul_le_mul_of_nonneg_right hb hn
  have hquad : Complex.normSq (u + v) ≤ 2 * b * (u + v).re := by linarith only [hsum, hbig]
  have hb' : 0 < b := by linarith
  have hw : Complex.normSq (1 - (u + v) / (b : ℂ)) ≤ 1 := by
    rw [Complex.normSq_apply] at hquad ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, zero_sub, neg_mul_neg]
    field_simp [hb'.ne']
    nlinarith only [hquad]
  have hn' : ‖1 - (u + v) / (b : ℂ)‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hw
    nlinarith only [hw, sq_nonneg (‖1 - (u + v) / (b : ℂ)‖ - 1)]
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hn'
section
open Complex Finset MeasureTheory Set Filter
open scoped Topology
noncomputable def betaKernel (t : ℝ) : ℂ := (Ioc (0:ℝ) 1).indicator (fun u : ℝ => (u:ℂ)*(1-u)) t
theorem betaKernel_mellin {s : ℂ} (hs : -1 < s.re) :
    HasMellin betaKernel s (((s+1)*(s+2))⁻¹) := by
  have heq : betaKernel = (fun t : ℝ =>
      (Ioc (0:ℝ) 1).indicator (fun u : ℝ => (u:ℂ) ^ (1:ℂ)) t -
      (Ioc (0:ℝ) 1).indicator (fun u : ℝ => (u:ℂ) ^ (2:ℂ)) t) := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [betaKernel, ht]; ring
  rw [heq]
  have h := SchoenfeldRH.Lemmas.p6.mellin_f_eq (s := s) (a := 1) (b := 2)
    (by simp; linarith) (by simp; linarith)
  refine ⟨h.1, h.2.trans ?_⟩
  have h₁ : s+1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have h₂ : s+2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  field_simp
  ring
theorem betaKernel_log_mellin {s : ℂ} (hs : -1 < s.re) :
    HasMellin (fun t => Real.log t • betaKernel t) s
      (-(((s+1)*(s+2))⁻¹) * ((s+1)⁻¹ + (s+2)⁻¹)) := by
  have hc : Continuous (fun t : ℝ => (t:ℂ)*(1-t)) := by fun_prop
  have hint : Integrable betaKernel :=
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have htop : betaKernel =O[atTop] (fun t : ℝ => t ^ (-(s.re+1))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with t ht
    simp [betaKernel, Set.indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h => (not_le_of_gt ht) h.2)]
  have hbot : betaKernel =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ => t ^ (-(-1:ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with t
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · rw [neg_neg, Real.rpow_one, Real.norm_eq_abs, abs_of_pos ht.1, one_mul, betaKernel,
        Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith [sq_nonneg t]
    · simp [betaKernel, ht]
  have hd := mellin_hasDerivAt_of_isBigO_rpow (f := betaKernel) (a := s.re+1) (b := -1)
    (hint.locallyIntegrable.locallyIntegrableOn _) htop (by linarith) hbot hs
  refine ⟨hd.1, ?_⟩
  have heq : (fun z : ℂ => ((z+1)*(z+2))⁻¹) =ᶠ[𝓝 s] mellin betaKernel := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (-1:ℝ)) continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact (betaKernel_mellin hz).2.symm
  have h₁ : s+1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have h₂ : s+2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  apply (hd.2.congr_of_eventuallyEq heq).unique
  convert ((((hasDerivAt_id s).add_const (1:ℂ)).mul ((hasDerivAt_id s).add_const 2)).inv (mul_ne_zero h₁ h₂)) using 1
  · rfl
  · simp only [Pi.mul_apply, id_eq, one_mul, mul_one]
    field_simp
theorem betaKernel_profile_mellin {s : ℂ} (hs : -1 < s.re) (b : ℝ) :
    HasMellin (fun t => betaKernel t * (1 + (Real.log t : ℂ) / b)) s
      ((((s+1)*(s+2))⁻¹) * (1 - ((s+1)⁻¹ + (s+2)⁻¹) / (b:ℂ))) := by
  have hb := betaKernel_mellin hs
  have hl := betaKernel_log_mellin hs
  have hc := hasMellin_const_smul hl.1 ((b:ℂ)⁻¹)
  have h := hasMellin_add hb.1 hc.1
  have hf : (fun t => betaKernel t * (1 + (Real.log t : ℂ) / b)) =
      (fun t => betaKernel t + (b:ℂ)⁻¹ • (Real.log t • betaKernel t)) := by
    funext t
    simp only [smul_eq_mul, Complex.real_smul, div_eq_mul_inv]
    ring
  rw [hf]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hb.2,hc.2,hl.2]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring
theorem profile_eq_betaKernel {x : ℕ} (hx : 0 < x) (b : ℝ) (n : ℕ) :
    (profile x b n : ℂ) = (Real.log x : ℂ) *
      (betaKernel ((n:ℝ)/x) * (1 + (Real.log ((n:ℝ)/x) : ℂ) / b)) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [profile,betaKernel]
  have hn' : 0 < (n:ℝ)/x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) hx'
  have hle : (n:ℝ)/x ≤ 1 ↔ n ≤ x := by rw [div_le_one hx']; exact_mod_cast Iff.rfl
  by_cases hn : n ≤ x
  · rw [profile,ite_eq_left hn,betaKernel,indicator_of_mem (show (n:ℝ)/x ∈ Ioc (0:ℝ) 1 from ⟨hn',hle.mpr hn⟩)]
    push_cast
    ring
  · rw [profile,ite_eq_right hn,betaKernel,indicator_of_notMem (show (n:ℝ)/x ∉ Ioc (0:ℝ) 1 from fun h => hn (hle.mp h.2))]
    simp
theorem betaKernel_poisson {s : ℂ} (hs : s.re = 1/2) :
    ‖((s+1)*(s+2))⁻¹‖ ≤ 1 / ((193/100:ℝ)^2 + s.im^2) := by
  have hsq : ((193/100:ℝ)^2+s.im^2)^2 ≤ ‖(s+1)*(s+2)‖^2 := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, Complex.re_ofNat, Complex.im_ofNat, hs, add_zero]
    nlinarith [sq_nonneg s.im]
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (le_of_sq_le_sq hsq (norm_nonneg _))
end
open Real Finset Conjectures.Goldbach.GmUnsmoothPsiApAux
theorem log_lower {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x) : (759 : ℝ) / 16 ≤ Real.log x := by
  have ht := Real.sum_range_le_log_div (show (0 : ℝ) ≤ 1 / 9 by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at ht
  have hlog : Real.log ((2 : ℝ) ^ 62 * (5 / 4 : ℝ) ^ 20) ≤ Real.log x :=
    Real.log_le_log (by positivity) (by
      norm_num
      exact hx)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  linarith [Real.log_two_gt_d9]
structure CellSpec where
  lo : ℕ
  hi : ℕ
  logZ : ℕ
  logY : ℕ
  reportedVol : ℕ
  budget : ℕ
  main : ℕ
  remainder : ℕ
  endpoint : ℕ
deriving DecidableEq
namespace CellSpec
noncomputable def cut (a : ℕ) := ⌊Real.exp ((a : ℝ) / 16)⌋₊
private theorem exp_grid_bounds :
    (1064494458917859429:ℝ)/10^18 ≤ exp (1/16) ∧
      exp (1/16) ≤ (1064494458917859430:ℝ)/10^18 := by
  have hl := Real.sum_le_exp_of_nonneg (x:=(1/16:ℝ)) (by norm_num) 12
  have hu := Real.exp_bound' (x:=(1/16:ℝ)) (by norm_num) (by norm_num) (n:=12) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl hu
  constructor <;> linarith only [hl,hu]
theorem cut_eq_of_powers {a n : ℕ}
    (lo : n * (10^18)^a ≤ 1064494458917859429^a)
    (hi : 1064494458917859430^a < (n+1) * (10^18)^a) : cut a = n := by
  apply (Nat.floor_eq_iff (exp_pos _).le).mpr
  rw [show (a:ℝ)/16 = a*(1/16:ℝ) by ring,Real.exp_nat_mul]
  constructor
  · apply le_trans _ (pow_le_pow_left₀ (by norm_num) exp_grid_bounds.1 a)
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast lo
  · apply lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_grid_bounds.2 a)
    rw [div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast hi
noncomputable def volume (z : ℕ) : ℝ :=
  ∏ q ∈ (Finset.range (z + 1)).filter (fun q => q.Prime ∧ 2 < q), (1 - 1 / ((q : ℝ) - 1))
end CellSpec
open CellSpec
namespace SmallArithmetic
def gridHi : ℕ := 272
def gridCheck (k : ℕ) : Bool := decide
  (gridCut k*(10^18)^k ≤ 1064494458917859429^k ∧
    1064494458917859430^k < (gridCut k+1)*(10^18)^k)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem gridChecked : (List.range (gridHi+1-gridLo)).all
    (fun j => gridCheck (gridLo+j)) = true := by decide +kernel
def snapshots := PrimeBitmap.allBlocks.flatten.toArray
def locate (v lo hi : ℕ) : ℕ → Option ℕ
  | 0 => none
  | gas+1 => do
    guard (lo < hi)
    let i := (lo+hi)/2
    let e ← snapshots[i]?
    if v = e.1 then return i
    if v < e.1 then locate v lo i gas else locate v (i+1) hi gas
def readEntry (arr : Array PrimeBitmap.Entry) (v : ℕ) (idx : Option ℕ) :
    Option (ℕ × ℕ) := do
  let i ← idx
  let e ← arr[i]?
  guard (v = e.1)
  return e.2
theorem readEntry_mem (arr : Array PrimeBitmap.Entry) (idx : Option ℕ)
    {v : ℕ} {s : ℕ × ℕ} (h : readEntry arr v idx = some s) : (v,s) ∈ arr := by
  cases idx with
  | none => simp [readEntry] at h
  | some i =>
    cases he : arr[i]? with
    | none => simp [readEntry,he] at h
    | some e =>
      by_cases hkey : v = e.1
      · have hout : e.2 = s := by simpa [readEntry,he,hkey] using h
        rw [hkey,←hout]
        exact Array.mem_of_getElem? he
      · simp [readEntry,he,hkey] at h
def fastLookup? (v : ℕ) : Option (ℕ × ℕ) :=
  readEntry snapshots v (locate v 0 snapshots.size 12)
theorem fastLookup_entry {v : ℕ} {s : ℕ × ℕ} (h : fastLookup? v = some s) :
    (v,s) ∈ PrimeBitmap.allBlocks.flatten := List.mem_toArray.mp (readEntry_mem _ _ h)
theorem fastLookup_correct {v : ℕ} {s : ℕ × ℕ} (h : fastLookup? v = some s) :
    PrimeBitmap.prefixStats v = s := PrimeBitmap.entry_correct (fastLookup_entry h)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem gridBounds {k : ℕ} (hlo : gridLo ≤ k) (hhi : k ≤ gridHi) :
    gridCut k*(10^18)^k ≤ 1064494458917859429^k ∧
      1064494458917859430^k < (gridCut k+1)*(10^18)^k := by
  have hj : k-gridLo ∈ List.range (gridHi+1-gridLo) := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp gridChecked (k-gridLo) hj
  simpa [gridCheck,Nat.add_sub_of_le hlo] using h
theorem gridCut_eq {k : ℕ} (hk : gridLo ≤ k) (hk' : k ≤ gridHi) :
    CellSpec.cut k = gridCut k :=
  CellSpec.cut_eq_of_powers (gridBounds hk hk').1 (gridBounds hk hk').2
end SmallArithmetic
section
open Finset Real WeightedChenRows ChenSections.UpperSupportProof
  ChenSections.PrimitiveCharacters ChenSections.UpperBranchWeights
end
section
open Finset Real WeightedChenRows ChenSections.UpperBranchWeights ChenSections.PrimitiveCharacters ChenSections.UpperSupportProof
end
end ChenMidRange
namespace SwitchedWindowProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
noncomputable def trapW (lo a b hi v : ℝ) : ℝ :=
  if v ≤ lo then 0
  else if v ≤ a then (v - lo) / (a - lo)
  else if v ≤ b then 1
  else if v ≤ hi then (hi - v) / (hi - b)
  else 0
theorem trapW_nonneg {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    0 ≤ trapW lo a b hi v := by
  unfold trapW
  split_ifs with c1 c2 c3 c4
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl
theorem trapW_eq_one_of_mem {lo a b hi v : ℝ} (h1 : lo < a) (h2 : a ≤ b) (_h3 : b < hi)
    (hv1 : a ≤ v) (hv2 : v ≤ b) : trapW lo a b hi v = 1 := by
  unfold trapW
  have hc1 : ¬ v ≤ lo := by linarith
  simp only [hc1, ite_false]
  by_cases hc2 : v ≤ a
  · have hva : v = a := le_antisymm hc2 hv1
    subst hva; simp only [le_refl, ite_true]; exact div_self (by linarith)
  · simp only [hc2, ite_false, hv2, ite_true]
theorem trapW_continuous {lo a b hi : ℝ} (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    Continuous (trapW lo a b hi) := by
  have heq : trapW lo a b hi = fun v => max 0 (min 1 (min ((v - lo) / (a - lo)) ((hi - v) / (hi - b)))) := by
    funext v
    unfold trapW
    have hlo : 0 < a - lo := sub_pos.mpr h1
    have hhi : 0 < hi - b := sub_pos.mpr h3
    split_ifs with c1 c2 c3 c4
    · have hl : (v - lo) / (a - lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hlo.le
      have hr : 1 ≤ (hi - v) / (hi - b) := (one_le_div hhi).mpr (by linarith)
      rw [min_eq_left (hl.trans (by linarith)), min_eq_right (hl.trans (by norm_num)), max_eq_left hl]
    · have hl0 : 0 ≤ (v - lo) / (a - lo) := div_nonneg (by linarith) hlo.le
      have hl1 : (v - lo) / (a - lo) ≤ 1 := (div_le_one hlo).mpr (by linarith)
      have hr1 : 1 ≤ (hi - v) / (hi - b) := (one_le_div hhi).mpr (by linarith)
      rw [min_eq_left (hl1.trans hr1), min_eq_right hl1, max_eq_right hl0]
    · have hl1 : 1 ≤ (v - lo) / (a - lo) := (one_le_div hlo).mpr (by linarith)
      have hr1 : 1 ≤ (hi - v) / (hi - b) := (one_le_div hhi).mpr (by linarith)
      rw [min_eq_left (le_min hl1 hr1), max_eq_right (by norm_num)]
    · have hl1 : 1 ≤ (v - lo) / (a - lo) := (one_le_div hlo).mpr (by linarith)
      have hr0 : 0 ≤ (hi - v) / (hi - b) := div_nonneg (by linarith) hhi.le
      have hr1 : (hi - v) / (hi - b) ≤ 1 := (div_le_one hhi).mpr (by linarith)
      rw [min_eq_right (hr1.trans hl1), min_eq_right hr1, max_eq_right hr0]
    · have hr0 : (hi - v) / (hi - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hhi.le
      have hl1 : 1 ≤ (v - lo) / (a - lo) := (one_le_div hlo).mpr (by linarith)
      rw [min_eq_right (hr0.trans (by linarith)), min_eq_right (hr0.trans (by norm_num)), max_eq_left hr0]
  rw [heq]
  fun_prop
noncomputable def smoothH (lo a b hi : ℝ) (s : ℂ) : ℂ :=
  ∫ v in lo..hi, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))
theorem ibp_exp_interval {u w : ℝ} {s : ℂ} (hs : s ≠ 0) (f f' : ℝ → ℂ)
    (hderiv : ∀ v ∈ Set.uIcc u w, HasDerivAt f (f' v) v)
    (hf'_int : IntervalIntegrable f' volume u w) :
    ∫ v in u..w, f v * Complex.exp (s * (v : ℂ)) =
      (f w * Complex.exp (s * (w : ℂ)) - f u * Complex.exp (s * (u : ℂ))) / s -
      (1 / s) * ∫ v in u..w, f' v * Complex.exp (s * (v : ℂ)) := by
  have hexp_deriv : ∀ v ∈ Set.uIcc u w,
      HasDerivAt (fun x : ℝ => Complex.exp (s * (x : ℂ)) / s) (Complex.exp (s * (v : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul s
    have h2 := (Complex.hasDerivAt_exp (s * (v : ℂ))).comp v h1
    simpa [mul_div_cancel_right₀ _ hs] using h2.div_const s
  have hcont_exp : Continuous (fun x : ℝ => Complex.exp (s * (x : ℂ))) := by fun_prop
  have hcont_f : ContinuousOn f (Set.uIcc u w) :=
    fun v hv => (hderiv v hv).continuousAt.continuousWithinAt
  have hint_prod : IntervalIntegrable (fun v : ℝ => f' v * (Complex.exp (s * (v : ℂ)) / s)) volume u w :=
    hf'_int.mul_continuousOn ((hcont_exp.div_const s).continuousOn)
  have hint_main : IntervalIntegrable (fun v : ℝ => f v * Complex.exp (s * (v : ℂ))) volume u w :=
    (hcont_f.mul hcont_exp.continuousOn).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv hexp_deriv
    (hf'_int) (hcont_exp.intervalIntegrable u w)
  have hrew : ∫ v in u..w, f' v * (Complex.exp (s * (v : ℂ)) / s) =
      (1 / s) * ∫ v in u..w, f' v * Complex.exp (s * (v : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  rw [hibp, hrew]
  ring
noncomputable def trapI0 (lo a b hi : ℝ) : ℝ :=
  Real.log (b / a) + (hi / (hi - b)) * Real.log (hi / b) - (lo / (a - lo)) * Real.log (a / lo)
theorem integral_trapW_div {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    ∫ v in lo..hi, trapW lo a b hi v / v = trapI0 lo a b hi := by
  have hcont_w := trapW_continuous h1 h2 h3
  have hcont_div : ContinuousOn (fun v => trapW lo a b hi v / v) (Icc lo hi) :=
    hcont_w.continuousOn.div continuousOn_id (fun v hv => by linarith [hv.1])
  have hint1 : IntervalIntegrable (fun v => trapW lo a b hi v / v) volume lo a :=
    (hcont_div.mono (Set.uIcc_of_le h1.le ▸ Icc_subset_Icc_right (h2.trans h3.le))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun v => trapW lo a b hi v / v) volume a b :=
    (hcont_div.mono (Set.uIcc_of_le h2 ▸ Icc_subset_Icc h1.le h3.le)).intervalIntegrable
  have hint3 : IntervalIntegrable (fun v => trapW lo a b hi v / v) volume b hi :=
    (hcont_div.mono (Set.uIcc_of_le h3.le ▸ Icc_subset_Icc_left (h1.le.trans h2))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hseg1 : ∫ v in lo..a, trapW lo a b hi v / v = 1 - (lo / (a - lo)) * Real.log (a / lo) := by
    have hcongr : ∫ v in lo..a, trapW lo a b hi v / v =
        ∫ v in lo..a, (1 / (a - lo) - (lo / (a - lo)) * v⁻¹) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
      rw [Set.uIoc_of_le h1.le] at hv
      have hv_ne : v ≠ 0 := by linarith [hv.1]
      unfold trapW
      have hc1 : ¬ v ≤ lo := not_le.mpr hv.1
      simp only [hc1, ite_false, hv.2, ite_true]
      field_simp [hv_ne, (sub_pos.mpr h1).ne']
    rw [hcongr]
    have hderiv : ∀ v ∈ Set.uIcc lo a,
        HasDerivAt (fun x => x / (a - lo) - (lo / (a - lo)) * Real.log x)
          (1 / (a - lo) - (lo / (a - lo)) * v⁻¹) v := fun v hv => by
      rw [Set.uIcc_of_le h1.le] at hv
      have hv_ne : v ≠ 0 := by linarith [hv.1]
      have hd := ((hasDerivAt_id v).div_const (a - lo)).sub
        ((Real.hasDerivAt_log hv_ne).const_mul (lo / (a - lo)))
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp) |>.congr_deriv ?_
      simp [one_div]
    have hci : ContinuousOn (fun v => 1 / (a - lo) - (lo / (a - lo)) * v⁻¹) (Set.uIcc lo a) := by
      rw [Set.uIcc_of_le h1.le]
      exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.inv₀ fun v hv =>
        show v ≠ 0 by linarith [hv.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci.intervalIntegrable]
    rw [Real.log_div (by linarith) h0.ne']
    field_simp [(sub_pos.mpr h1).ne']; ring
  have hseg2 : ∫ v in a..b, trapW lo a b hi v / v = Real.log (b / a) := by
    have hcongr : ∫ v in a..b, trapW lo a b hi v / v = ∫ v in a..b, v⁻¹ := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
      rw [Set.uIoc_of_le h2] at hv
      rw [trapW_eq_one_of_mem h1 h2 h3 hv.1.le hv.2, one_div]
    rw [hcongr, integral_inv_of_pos (by linarith) (by linarith)]
  have hseg3 : ∫ v in b..hi, trapW lo a b hi v / v = (hi / (hi - b)) * Real.log (hi / b) - 1 := by
    have hcongr : ∫ v in b..hi, trapW lo a b hi v / v =
        ∫ v in b..hi, ((hi / (hi - b)) * v⁻¹ - 1 / (hi - b)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
      rw [Set.uIoc_of_le h3.le] at hv
      have hv_ne : v ≠ 0 := by linarith [hv.1]
      unfold trapW
      have hc1 : ¬ v ≤ lo := by linarith [hv.1]
      have hc2 : ¬ v ≤ a := by linarith [hv.1]
      have hc3 : ¬ v ≤ b := not_le.mpr hv.1
      simp only [hc1, hc2, hc3, ite_false, hv.2, ite_true]
      field_simp [hv_ne, (sub_pos.mpr h3).ne']
    rw [hcongr]
    have hderiv : ∀ v ∈ Set.uIcc b hi,
        HasDerivAt (fun x => (hi / (hi - b)) * Real.log x - x / (hi - b))
          ((hi / (hi - b)) * v⁻¹ - 1 / (hi - b)) v := fun v hv => by
      rw [Set.uIcc_of_le h3.le] at hv
      have hv_ne : v ≠ 0 := by linarith [hv.1]
      have hd := ((Real.hasDerivAt_log hv_ne).const_mul (hi / (hi - b))).sub
        ((hasDerivAt_id v).div_const (hi - b))
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp) |>.congr_deriv ?_
      simp [one_div]
    have hci : ContinuousOn (fun v : ℝ => (hi / (hi - b)) * v⁻¹ - 1 / (hi - b)) (Set.uIcc b hi) := by
      rw [Set.uIcc_of_le h3.le]
      exact (continuousOn_const.mul ((continuous_id : Continuous (fun v : ℝ => v)).continuousOn.inv₀ fun v hv =>
        show v ≠ 0 by linarith [hv.1])).sub continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci.intervalIntegrable]
    rw [Real.log_div (by linarith) (by linarith)]
    field_simp [(sub_pos.mpr h3).ne']; ring
  rw [hseg1, hseg2, hseg3]
  unfold trapI0
  ring
theorem pi_div_two_sub_inv_le_arctan {x : ℝ} (hx : 0 < x) :
    Real.pi / 2 - 1 / x ≤ Real.arctan x := by
  have h1 : Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
    let g : ℝ → ℝ := fun u => Real.arctan u + Real.arctan u⁻¹
    have hdg : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 u := fun u hu => by
      have hu0 : u ≠ 0 := hu.ne'
      have hd1 := Real.hasDerivAt_arctan u
      have hd2 := (Real.hasDerivAt_arctan u⁻¹).comp u (hasDerivAt_inv hu0)
      have hadd := hd1.add hd2
      refine hadd.congr_deriv ?_
      have hp1 : 1 + u ^ 2 ≠ 0 := by nlinarith
      have hp2 : 1 + (u⁻¹) ^ 2 ≠ 0 := by positivity
      field_simp [hu0, hp1, hp2]
      ring
    have hconst : g x = g 1 := by
      apply (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun u hu => (hdg u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hdg u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (isOpen_Ioi.uniqueDiffWithinAt hu)]
          simp)
        hx (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    dsimp [g] at hconst
    rw [inv_one, Real.arctan_one] at hconst
    linarith
  have h2 : Real.arctan x⁻¹ ≤ x⁻¹ := by
    have hmono : MonotoneOn (fun u => u - Real.arctan u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun t _ => ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt)
        (fun t _ => by
          have hdt : HasDerivAt (fun u : ℝ => u - Real.arctan u) (1 - 1 / (1 + t ^ 2)) t := by
            have h0 := (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
            exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          rw [hdt.deriv, one_div]
          have hle : (1 + t ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by nlinarith)
          linarith)
    have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr (inv_nonneg.mpr hx.le))
      (inv_nonneg.mpr hx.le)
    simp only [Real.arctan_zero, sub_zero] at h0
    linarith
  rw [one_div]
  linarith
theorem poisson_integral_ge_of_mem {α T ext t γ : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (hext : 0 < ext) (hγ : |γ - t| ≤ T) :
    2 * (Real.pi - α / ext - α / (2 * T + ext)) ≤
      ∫ u in (t - T - ext)..(t + T + ext), (2 * α) / (α ^ 2 + (u - γ) ^ 2) := by
  have hderiv : ∀ u ∈ Set.uIcc (t - T - ext) (t + T + ext),
      HasDerivAt (fun x => 2 * Real.arctan ((x - γ) / α)) ((2 * α) / (α ^ 2 + (u - γ) ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => (x - γ) / α) (1 / α) u := by
      simpa using ((hasDerivAt_id u).sub_const γ).div_const α
    have h2 := ((Real.hasDerivAt_arctan ((u - γ) / α)).comp u h1).const_mul 2
    refine h2.congr_deriv ?_
    have hpos : α ^ 2 + (u - γ) ^ 2 ≠ 0 := by nlinarith
    have h1p : 1 + ((u - γ) / α) ^ 2 ≠ 0 := by positivity
    field_simp [hα.ne', hpos, h1p]
  have hcont : Continuous (fun u : ℝ => (2 * α) / (α ^ 2 + (u - γ) ^ 2)) :=
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun u => show α ^ 2 + (u - γ) ^ 2 ≠ 0 by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  let A := t + T + ext - γ
  let B := γ - (t - T - ext)
  have hA_ge : ext ≤ A := by dsimp [A]; linarith [(abs_le.mp hγ).2]
  have hB_ge : ext ≤ B := by dsimp [B]; linarith [(abs_le.mp hγ).1]
  have hAB_sum : A + B = 2 * T + 2 * ext := by dsimp [A, B]; ring
  have hA_pos : 0 < A := hext.trans_le hA_ge
  have hB_pos : 0 < B := hext.trans_le hB_ge
  have harcA := pi_div_two_sub_inv_le_arctan (div_pos hA_pos hα)
  have harcB := pi_div_two_sub_inv_le_arctan (div_pos hB_pos hα)
  have hneg : Real.arctan ((t - T - ext - γ) / α) = -Real.arctan (B / α) := by
    rw [show (t - T - ext - γ) / α = -(B / α) by dsimp [B]; ring, Real.arctan_neg]
  rw [hneg]
  have hAB_prod : ext * (2 * T + ext) ≤ A * B := by
    have hA_le : A ≤ 2 * T + ext := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hA_ge) (sub_nonneg.mpr hA_le)]
  have hinv_sum : 1 / A + 1 / B ≤ 1 / ext + 1 / (2 * T + ext) := by
    have h1 : 1 / A + 1 / B = (2 * T + 2 * ext) / (A * B) := by
      field_simp [hA_pos.ne', hB_pos.ne']; linarith
    have h2 : 1 / ext + 1 / (2 * T + ext) = (2 * T + 2 * ext) / (ext * (2 * T + ext)) := by
      field_simp [hext.ne', (by linarith : 2 * T + ext ≠ 0)]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hAB_prod
  have h1A : 1 / (A / α) = α / A := by field_simp [hα.ne', hA_pos.ne']
  have h1B : 1 / (B / α) = α / B := by field_simp [hα.ne', hB_pos.ne']
  rw [h1A] at harcA
  rw [h1B] at harcB
  have hmul := mul_le_mul_of_nonneg_left hinv_sum hα.le
  have hmul' : α / A + α / B ≤ α / ext + α / (2 * T + ext) := by
    simpa only [mul_add, mul_one_div] using hmul
  change 2 * (Real.pi - α / ext - α / (2 * T + ext)) ≤ 2 * Real.arctan (A / α) - 2 * (-Real.arctan (B / α))
  linarith
theorem abel_sum_le_grid {ι : Type*} (S : Finset ι) (m x : ι → ℝ) (E : ℝ → ℝ)
    (K : ℕ) (T : ℕ → ℝ) (N : ℕ → ℝ) (tail : ℝ)
    (hm : ∀ i ∈ S, 0 ≤ m i)
    (hx : ∀ i ∈ S, 0 ≤ x i)
    (hE_nn : ∀ u ≥ 0, 0 ≤ E u)
    (hE_anti : AntitoneOn E (Set.Ici 0))
    (hT0 : T 0 = 0)
    (hT_mono : ∀ k < K, T k ≤ T (k + 1))
    (hN : ∀ k ≤ K, ∑ i ∈ S.filter (fun i => x i ≤ T k), m i ≤ N k)
    (htail : ∑ i ∈ S.filter (fun i => T K < x i), m i * E (x i) ≤ tail) :
    ∑ i ∈ S, m i * E (x i) ≤
      (∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * N (k + 1)) +
      E (T K) * N K + tail := by
  classical
  have hsplit : ∑ i ∈ S, m i * E (x i) =
      (∑ i ∈ S.filter (fun i => x i ≤ T K), m i * E (x i)) +
      (∑ i ∈ S.filter (fun i => T K < x i), m i * E (x i)) := by
    have hcomp : S.filter (fun i => T K < x i) = S.filter (fun i => ¬ x i ≤ T K) := by
      ext i; simp [not_le]
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  refine add_le_add ?_ htail
  have hT_nn : ∀ k ≤ K, 0 ≤ T k := by
    intro k hk
    induction k with
    | zero => rw [hT0]
    | succ k ih => exact (ih (by omega)).trans (hT_mono k (by omega))
  have hpt : ∀ i ∈ S.filter (fun i => x i ≤ T K),
      E (x i) ≤ E (T K) + ∑ k ∈ Finset.range K,
        if x i ≤ T (k + 1) then E (T k) - E (T (k + 1)) else 0 := by
    intro i hi
    obtain ⟨hiS, hiK⟩ := Finset.mem_filter.mp hi
    have hxi0 : 0 ≤ x i := hx i hiS
    suffices hgen : ∀ j ≤ K, x i ≤ T j →
        E (x i) ≤ E (T j) + ∑ k ∈ Finset.range j,
          if x i ≤ T (k + 1) then E (T k) - E (T (k + 1)) else 0 from hgen K le_rfl hiK
    intro j hj
    induction j with
    | zero =>
      intro h0
      have heq : x i = 0 := le_antisymm (hT0 ▸ h0) hxi0
      simp [heq, hT0]
    | succ j ih =>
      intro hsucc
      rw [Finset.sum_range_succ, ite_eq_left hsucc]
      by_cases hprev : x i ≤ T j
      · have h1 := ih (by omega) hprev
        linarith
      · have hgt : T j < x i := lt_of_not_ge hprev
        have hE_le : E (x i) ≤ E (T j) := hE_anti (hT_nn j (by omega)) hxi0 hgt.le
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range j,
            if x i ≤ T (k + 1) then E (T k) - E (T (k + 1)) else 0 := by
          refine Finset.sum_nonneg fun k hk => ?_
          split_ifs
          · have hk' := Finset.mem_range.mp hk
            have := hE_anti (hT_nn k (by omega)) (hT_nn (k + 1) (by omega)) (hT_mono k (by omega))
            linarith
          · exact le_rfl
        linarith
  have h1 : ∑ i ∈ S.filter (fun i => x i ≤ T K), m i * E (x i) ≤
      ∑ i ∈ S.filter (fun i => x i ≤ T K),
        (m i * E (T K) + ∑ k ∈ Finset.range K,
          if x i ≤ T (k + 1) then m i * (E (T k) - E (T (k + 1))) else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hmi := hm i (Finset.mem_filter.mp hi).1
    have hmul := mul_le_mul_of_nonneg_left (hpt i hi) hmi
    refine hmul.trans_eq ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
  have hlast : (∑ i ∈ S.filter (fun i => x i ≤ T K), m i) * E (T K) ≤ E (T K) * N K := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hN K le_rfl) (hE_nn (T K) (hT_nn K le_rfl))
  have hmid : (∑ k ∈ Finset.range K, ∑ i ∈ S.filter (fun i => x i ≤ T K),
        if x i ≤ T (k + 1) then m i * (E (T k) - E (T (k + 1))) else 0) ≤
      ∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * N (k + 1) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hdiff_nn : 0 ≤ E (T k) - E (T (k + 1)) := by
      have := hE_anti (hT_nn k (by omega)) (hT_nn (k + 1) (by omega)) (hT_mono k (by omega))
      linarith
    have hTkK : T (k + 1) ≤ T K := by
      have hinc : ∀ a b, a ≤ b → b ≤ K → T a ≤ T b := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ b hab ihb => exact (ihb (by omega)).trans (hT_mono b (by omega))
      exact hinc (k + 1) K (by omega) le_rfl
    have hfilt : (S.filter (fun i => x i ≤ T K)).filter (fun i => x i ≤ T (k + 1)) =
        S.filter (fun i => x i ≤ T (k + 1)) := by
      ext i; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hS, _⟩, hk1⟩; exact ⟨hS, hk1⟩
      · rintro ⟨hS, hk1⟩; exact ⟨⟨hS, hk1.trans hTkK⟩, hk1⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hN (k + 1) (by omega)) hdiff_nn
  linarith
end SwitchedWindowProto
namespace SwitchedWindowProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
theorem norm_exp_le_max_endpoints {u w v : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (s : ℂ) :
    ‖Complex.exp (s * (v : ℂ))‖ ≤ max (Real.exp (s.re * u)) (Real.exp (s.re * w)) := by
  rw [Complex.norm_exp]
  have hre : (s * (v : ℂ)).re = s.re * v := by simp
  rw [hre]
  rcases le_or_gt 0 s.re with hs | hs
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvw hs)).trans (le_max_right _ _)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left huv hs.le)).trans (le_max_left _ _)
theorem norm_integral_inv_sq_exp_zero {u w : ℝ} (hu : 0 < u) (huw : u ≤ w) (s : ℂ) :
    ‖∫ v in u..w, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
      (1 / u - 1 / w) * max (Real.exp (s.re * u)) (Real.exp (s.re * w)) := by
  let M := max (Real.exp (s.re * u)) (Real.exp (s.re * w))
  have hM : 0 ≤ M := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hint_rhs : IntervalIntegrable (fun v : ℝ => (v ^ 2)⁻¹ * M) volume u w := by
    have hc : ContinuousOn (fun v : ℝ => (v ^ 2)⁻¹ * M) (Set.uIcc u w) := by
      rw [Set.uIcc_of_le huw]
      exact ((continuousOn_pow 2).inv₀ fun v hv => pow_ne_zero 2 (by linarith [hv.1])).mul continuousOn_const
    exact hc.intervalIntegrable
  have hle : ‖∫ v in u..w, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
      ∫ v in u..w, (v ^ 2)⁻¹ * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le huw (ae_of_all _ fun v hv => ?_) hint_rhs
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg v)]
    exact mul_le_mul_of_nonneg_left (norm_exp_le_max_endpoints hv.1.le hv.2 s) (by positivity)
  have hval : ∫ v in u..w, (v ^ 2)⁻¹ * M = (1 / u - 1 / w) * M := by
    rw [intervalIntegral.integral_mul_const]
    have hderiv : ∀ v ∈ Set.uIcc u w, HasDerivAt (fun x : ℝ => -(x⁻¹)) (v ^ 2)⁻¹ v := by
      intro v hv
      rw [Set.uIcc_of_le huw] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hd := (hasDerivAt_inv hv0).neg
      convert hd using 1
      ring
    have hc : ContinuousOn (fun v : ℝ => (v ^ 2)⁻¹) (Set.uIcc u w) := by
      rw [Set.uIcc_of_le huw]
      exact (continuousOn_pow 2).inv₀ fun v hv => pow_ne_zero 2 (by linarith [hv.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
    ring
  linarith
theorem norm_integral_inv_sq_exp_one {u w : ℝ} (hu : 0 < u) (huw : u ≤ w) {s : ℂ} (hs : s ≠ 0) :
    ‖∫ v in u..w, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
      (2 / u ^ 2) * max (Real.exp (s.re * u)) (Real.exp (s.re * w)) / ‖s‖ := by
  let M := max (Real.exp (s.re * u)) (Real.exp (s.re * w))
  have hM : 0 ≤ M := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hderiv : ∀ v ∈ Set.uIcc u w,
      HasDerivAt (fun x : ℝ => ((x ^ 2 : ℝ)⁻¹ : ℂ)) (((-2 * (v ^ 3)⁻¹ : ℝ) : ℂ)) v := by
    intro v hv
    rw [Set.uIcc_of_le huw] at hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    have hr : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-2 * (v ^ 3)⁻¹) v := by
      have h1 := ((hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv0))
      convert h1 using 1
      field_simp [hv0]; ring
    have hc := hr.ofReal_comp
    simpa only [Complex.ofReal_inv] using hc
  have hf'_int : IntervalIntegrable (fun v : ℝ => (((-2 * (v ^ 3)⁻¹ : ℝ) : ℂ))) volume u w := by
    have hc : ContinuousOn (fun v : ℝ => (((-2 * (v ^ 3)⁻¹ : ℝ) : ℂ))) (Set.uIcc u w) := by
      rw [Set.uIcc_of_le huw]
      exact Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_const.mul ((continuousOn_pow 3).inv₀ fun v hv => pow_ne_zero 3 (by linarith [hv.1])))
        (mapsTo_univ _ _)
    exact hc.intervalIntegrable
  rw [ibp_exp_interval hs _ _ hderiv hf'_int]
  have hbd1 : ‖(((w ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (w : ℂ)) -
      ((u ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (u : ℂ))) / s‖ ≤
      ((1 / w ^ 2 + 1 / u ^ 2) * M) / ‖s‖ := by
    rw [norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg w), Real.norm_of_nonneg (sq_nonneg u)]
    have hwM := norm_exp_le_max_endpoints huw le_rfl s
    have huM := norm_exp_le_max_endpoints le_rfl huw s
    have h1 := mul_le_mul_of_nonneg_left hwM (by positivity : 0 ≤ (w ^ 2)⁻¹)
    have h2 := mul_le_mul_of_nonneg_left huM (by positivity : 0 ≤ (u ^ 2)⁻¹)
    simp only [one_div]
    linarith
  have hbd2 : ‖(1 / s) * ∫ v in u..w, (((-2 * (v ^ 3)⁻¹ : ℝ) : ℂ)) * Complex.exp (s * (v : ℂ))‖ ≤
      ((1 / u ^ 2 - 1 / w ^ 2) * M) / ‖s‖ := by
    rw [norm_mul, norm_div, norm_one, one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    have hint_r : IntervalIntegrable (fun v : ℝ => 2 * (v ^ 3)⁻¹ * M) volume u w := by
      have hc : ContinuousOn (fun v : ℝ => 2 * (v ^ 3)⁻¹ * M) (Set.uIcc u w) := by
        rw [Set.uIcc_of_le huw]
        exact (continuousOn_const.mul ((continuousOn_pow 3).inv₀ fun v hv => pow_ne_zero 3 (by linarith [hv.1]))).mul
          continuousOn_const
      exact hc.intervalIntegrable
    have hle : ‖∫ v in u..w, (((-2 * (v ^ 3)⁻¹ : ℝ) : ℂ)) * Complex.exp (s * (v : ℂ))‖ ≤
        ∫ v in u..w, 2 * (v ^ 3)⁻¹ * M := by
      refine intervalIntegral.norm_integral_le_of_norm_le huw (ae_of_all _ fun v hv => ?_) hint_r
      have hv0 : 0 < v := hu.trans hv.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (by positivity : 0 ≤ (v ^ 3)⁻¹)]
      exact mul_le_mul_of_nonneg_left (norm_exp_le_max_endpoints hv.1.le hv.2 s) (by positivity)
    have hval : ∫ v in u..w, 2 * (v ^ 3)⁻¹ * M = (1 / u ^ 2 - 1 / w ^ 2) * M := by
      rw [intervalIntegral.integral_mul_const]
      have hd3 : ∀ v ∈ Set.uIcc u w, HasDerivAt (fun x : ℝ => -((x ^ 2)⁻¹)) (2 * (v ^ 3)⁻¹) v := by
        intro v hv
        rw [Set.uIcc_of_le huw] at hv
        have hv0 : v ≠ 0 := by linarith [hv.1]
        have h1 := ((hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv0)).neg
        convert h1 using 1
        field_simp [hv0]; ring
      have hc3 : ContinuousOn (fun v : ℝ => 2 * (v ^ 3)⁻¹) (Set.uIcc u w) := by
        rw [Set.uIcc_of_le huw]
        exact continuousOn_const.mul ((continuousOn_pow 3).inv₀ fun v hv => pow_ne_zero 3 (by linarith [hv.1]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd3 hc3.intervalIntegrable]
      ring
    linarith
  have htri := (norm_sub_le _ _).trans (add_le_add hbd1 hbd2)
  refine htri.trans_eq ?_
  ring
theorem smoothH_ibp_decomp {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    {s : ℂ} (hs : s ≠ 0) :
    smoothH lo a b hi s =
      -(1 / s) * (
        ((lo / (a - lo) : ℝ) : ℂ) * (∫ v in lo..a, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) -
        (∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) -
        ((hi / (hi - b) : ℝ) : ℂ) * (∫ v in b..hi, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ)))) := by
  have hcont_w := trapW_continuous h1 h2 h3
  have hcont_g : ContinuousOn (fun v => ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))) (Icc lo hi) :=
    (Complex.continuous_ofReal.continuousOn.comp
      (hcont_w.continuousOn.div continuousOn_id fun v hv => show v ≠ 0 by linarith [hv.1])
      (mapsTo_univ _ _)).mul (by fun_prop)
  have hint1 : IntervalIntegrable (fun v => ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))) volume lo a :=
    (hcont_g.mono (Set.uIcc_of_le h1.le ▸ Icc_subset_Icc_right (h2.trans h3.le))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun v => ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))) volume a b :=
    (hcont_g.mono (Set.uIcc_of_le h2 ▸ Icc_subset_Icc h1.le h3.le)).intervalIntegrable
  have hint3 : IntervalIntegrable (fun v => ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))) volume b hi :=
    (hcont_g.mono (Set.uIcc_of_le h3.le ▸ Icc_subset_Icc_left (h1.le.trans h2))).intervalIntegrable
  unfold smoothH
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hseg1 : ∫ v in lo..a, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ)) =
      (((1 / a : ℝ) : ℂ) * Complex.exp (s * (a : ℂ))) / s -
      (1 / s) * (((lo / (a - lo) : ℝ) : ℂ) * ∫ v in lo..a, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) := by
    let g1 : ℝ → ℂ := fun v => (((1 - lo * v⁻¹) / (a - lo) : ℝ) : ℂ)
    have hcongr : ∫ v in lo..a, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ)) =
        ∫ v in lo..a, g1 v * Complex.exp (s * (v : ℂ)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
      rw [Set.uIoc_of_le h1.le] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      congr 1; dsimp [g1]; norm_cast
      unfold trapW; simp only [not_le.mpr hv.1, ite_false, hv.2, ite_true]
      field_simp [hv0, (sub_pos.mpr h1).ne']
    rw [hcongr]
    have hd1 : ∀ v ∈ Set.uIcc lo a, HasDerivAt g1 (((lo / (a - lo) * (v ^ 2)⁻¹ : ℝ) : ℂ)) v := by
      intro v hv; rw [Set.uIcc_of_le h1.le] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hr : HasDerivAt (fun x : ℝ => (1 - lo * x⁻¹) / (a - lo)) (lo / (a - lo) * (v ^ 2)⁻¹) v := by
        have h' := ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_inv hv0).const_mul lo)).div_const (a - lo)
        convert h' using 1; field_simp [hv0, (sub_pos.mpr h1).ne']; ring
      exact hr.ofReal_comp
    have hi1 : IntervalIntegrable (fun v : ℝ => (((lo / (a - lo) * (v ^ 2)⁻¹ : ℝ) : ℂ))) volume lo a := by
      have hc : ContinuousOn (fun v : ℝ => (((lo / (a - lo) * (v ^ 2)⁻¹ : ℝ) : ℂ))) (Set.uIcc lo a) := by
        rw [Set.uIcc_of_le h1.le]
        exact Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun v hv => pow_ne_zero 2 (by linarith [hv.1])))
          (mapsTo_univ _ _)
      exact hc.intervalIntegrable
    rw [ibp_exp_interval hs g1 _ hd1 hi1]
    have hg1_lo : g1 lo = 0 := by dsimp [g1]; rw [mul_inv_cancel₀ h0.ne', sub_self, zero_div, Complex.ofReal_zero]
    have hg1_a : g1 a = ((1 / a : ℝ) : ℂ) := by
      dsimp [g1]; norm_cast; field_simp [(by linarith : a ≠ 0), (sub_pos.mpr h1).ne']
    rw [hg1_lo, zero_mul, sub_zero, hg1_a]
    congr 1; congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    push_cast; ring
  have hseg2 : ∫ v in a..b, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ)) =
      (((1 / b : ℝ) : ℂ) * Complex.exp (s * (b : ℂ)) - ((1 / a : ℝ) : ℂ) * Complex.exp (s * (a : ℂ))) / s +
      (1 / s) * ∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ)) := by
    let g2 : ℝ → ℂ := fun v => ((v⁻¹ : ℝ) : ℂ)
    have hcongr : ∫ v in a..b, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ)) =
        ∫ v in a..b, g2 v * Complex.exp (s * (v : ℂ)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
      rw [Set.uIoc_of_le h2] at hv
      rw [trapW_eq_one_of_mem h1 h2 h3 hv.1.le hv.2, one_div]
    rw [hcongr]
    have hd2 : ∀ v ∈ Set.uIcc a b, HasDerivAt g2 (((-((v ^ 2)⁻¹) : ℝ) : ℂ)) v := by
      intro v hv; rw [Set.uIcc_of_le h2] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      exact (hasDerivAt_inv hv0).ofReal_comp
    have hi2 : IntervalIntegrable (fun v : ℝ => (((-((v ^ 2)⁻¹) : ℝ) : ℂ))) volume a b := by
      have hc : ContinuousOn (fun v : ℝ => (((-((v ^ 2)⁻¹) : ℝ) : ℂ))) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le h2]
        exact Complex.continuous_ofReal.continuousOn.comp
          ((continuousOn_pow 2).inv₀ fun v hv => pow_ne_zero 2 (by linarith [hv.1])).neg
          (mapsTo_univ _ _)
      exact hc.intervalIntegrable
    rw [ibp_exp_interval hs g2 _ hd2 hi2]
    have hneg : ∫ v in a..b, (((-((v ^ 2)⁻¹) : ℝ) : ℂ)) * Complex.exp (s * (v : ℂ)) =
        -∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun v _ => ?_
      push_cast; ring
    rw [hneg]; dsimp [g2]; simp only [one_div]; ring
  have hseg3 : ∫ v in b..hi, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ)) =
      -(((1 / b : ℝ) : ℂ) * Complex.exp (s * (b : ℂ))) / s +
      (1 / s) * (((hi / (hi - b) : ℝ) : ℂ) * ∫ v in b..hi, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) := by
    let g3 : ℝ → ℂ := fun v => (((hi * v⁻¹ - 1) / (hi - b) : ℝ) : ℂ)
    have hcongr : ∫ v in b..hi, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ)) =
        ∫ v in b..hi, g3 v * Complex.exp (s * (v : ℂ)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => ?_)
      rw [Set.uIoc_of_le h3.le] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      congr 1; dsimp [g3]; norm_cast
      unfold trapW
      have hc1 : ¬ v ≤ lo := by linarith [hv.1]
      have hc2 : ¬ v ≤ a := by linarith [hv.1]
      have hc3 : ¬ v ≤ b := not_le.mpr hv.1
      simp only [hc1, hc2, hc3, ite_false, hv.2, ite_true]
      field_simp [hv0, (sub_pos.mpr h3).ne']
    rw [hcongr]
    have hd3 : ∀ v ∈ Set.uIcc b hi, HasDerivAt g3 (((-(hi / (hi - b) * (v ^ 2)⁻¹) : ℝ) : ℂ)) v := by
      intro v hv; rw [Set.uIcc_of_le h3.le] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1]
      have hr : HasDerivAt (fun x : ℝ => (hi * x⁻¹ - 1) / (hi - b)) (-(hi / (hi - b) * (v ^ 2)⁻¹)) v := by
        have h' := (((hasDerivAt_inv hv0).const_mul hi).sub (hasDerivAt_const v (1 : ℝ))).div_const (hi - b)
        convert h' using 1; field_simp [hv0, (sub_pos.mpr h3).ne']; ring
      exact hr.ofReal_comp
    have hi3 : IntervalIntegrable (fun v : ℝ => (((-(hi / (hi - b) * (v ^ 2)⁻¹) : ℝ) : ℂ))) volume b hi := by
      have hc : ContinuousOn (fun v : ℝ => (((-(hi / (hi - b) * (v ^ 2)⁻¹) : ℝ) : ℂ))) (Set.uIcc b hi) := by
        rw [Set.uIcc_of_le h3.le]
        exact Complex.continuous_ofReal.continuousOn.comp
          ((continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun v hv => pow_ne_zero 2 (by linarith [hv.1]))).neg)
          (mapsTo_univ _ _)
      exact hc.intervalIntegrable
    rw [ibp_exp_interval hs g3 _ hd3 hi3]
    have hg3_hi : g3 hi = 0 := by
      dsimp [g3]; rw [mul_inv_cancel₀ (by linarith : hi ≠ 0), sub_self, zero_div, Complex.ofReal_zero]
    have hg3_b : g3 b = ((1 / b : ℝ) : ℂ) := by
      dsimp [g3]; norm_cast; field_simp [(by linarith : b ≠ 0), (sub_pos.mpr h3).ne']
    rw [hg3_hi, zero_mul, zero_sub, hg3_b]
    have hneg : ∫ v in b..hi, (((-(hi / (hi - b) * (v ^ 2)⁻¹) : ℝ) : ℂ)) * Complex.exp (s * (v : ℂ)) =
        -(((hi / (hi - b) : ℝ) : ℂ) * ∫ v in b..hi, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun v _ => ?_
      push_cast; ring
    rw [hneg]; ring
  rw [hseg1, hseg2, hseg3]
  ring
noncomputable def trapPieceEnv (lo a b hi tau : ℝ) : ℝ :=
  if tau ≤ 0 then trapI0 lo a b hi
  else min (trapI0 lo a b hi)
    ((min (1 / a) (2 / ((a - lo) * lo * tau)) +
      min (1 / a - 1 / b) (2 / (a ^ 2 * tau)) +
      min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * tau))) / tau)
theorem norm_smoothH_le_pieceEnv {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (s : ℂ) :
    ‖smoothH lo a b hi s‖ ≤
      trapPieceEnv lo a b hi ‖s‖ * max (Real.exp (s.re * lo)) (Real.exp (s.re * hi)) := by
  let M := max (Real.exp (s.re * lo)) (Real.exp (s.re * hi))
  have hM_nn : 0 ≤ M := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hzero : ‖smoothH lo a b hi s‖ ≤ trapI0 lo a b hi * M := by
    have hcont_w := trapW_continuous h1 h2 h3
    have hint_r : IntervalIntegrable (fun v => (trapW lo a b hi v / v) * M) volume lo hi := by
      have hc : ContinuousOn (fun v => (trapW lo a b hi v / v) * M) (Set.uIcc lo hi) := by
        rw [Set.uIcc_of_le (h1.le.trans (h2.trans h3.le))]
        exact (hcont_w.continuousOn.div continuousOn_id fun v hv => show v ≠ 0 by linarith [hv.1]).mul continuousOn_const
      exact hc.intervalIntegrable
    unfold smoothH
    have hle : ‖∫ v in lo..hi, ((trapW lo a b hi v / v : ℝ) : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
        ∫ v in lo..hi, (trapW lo a b hi v / v) * M := by
      refine intervalIntegral.norm_integral_le_of_norm_le (h1.le.trans (h2.trans h3.le))
        (ae_of_all _ fun v hv => ?_) hint_r
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (trapW_nonneg h1 h2 h3 v) (by linarith [hv.1]))]
      exact mul_le_mul_of_nonneg_left (norm_exp_le_max_endpoints hv.1.le hv.2 s)
        (div_nonneg (trapW_nonneg h1 h2 h3 v) (by linarith [hv.1]))
    rw [intervalIntegral.integral_mul_const, integral_trapW_div h0 h1 h2 h3] at hle
    exact hle
  unfold trapPieceEnv
  by_cases hs0 : s = 0
  · subst hs0
    simp only [norm_zero, le_refl, ite_true]
    simpa only [M, Complex.zero_re, zero_mul, Real.exp_zero, max_self, mul_one] using hzero
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  rw [ite_eq_right (not_le.mpr hs_pos), min_mul_of_nonneg _ _ hM_nn]
  refine le_min hzero ?_
  rw [smoothH_ibp_decomp h0 h1 h2 h3 hs0, norm_mul, norm_neg, norm_div, norm_one]
  have hM_sub : ∀ u w, lo ≤ u → u ≤ w → w ≤ hi →
      max (Real.exp (s.re * u)) (Real.exp (s.re * w)) ≤ M := fun u w hu huw hw => by
    refine max_le ?_ ?_
    · rcases le_or_gt 0 s.re with hsr | hsr
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (huw.trans hw) hsr)).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu hsr.le)).trans (le_max_left _ _)
    · rcases le_or_gt 0 s.re with hsr | hsr
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hsr)).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hu.trans huw) hsr.le)).trans (le_max_left _ _)
  have hp1 : ‖((lo / (a - lo) : ℝ) : ℂ) * ∫ v in lo..a, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
      min (1 / a) (2 / ((a - lo) * lo * ‖s‖)) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg h0.le (sub_pos.mpr h1).le)]
    rw [min_mul_of_nonneg _ _ hM_nn]
    have hM1 := hM_sub lo a le_rfl h1.le (h2.trans h3.le)
    refine le_min ?_ ?_
    · have h := (norm_integral_inv_sq_exp_zero h0 h1.le s).trans
        (mul_le_mul_of_nonneg_left hM1 (sub_nonneg.mpr (one_div_le_one_div_of_le h0 h1.le)))
      have hm := mul_le_mul_of_nonneg_left h (div_nonneg h0.le (sub_pos.mpr h1).le)
      refine hm.trans_eq ?_
      field_simp [h0.ne', (by linarith : a ≠ 0), (sub_pos.mpr h1).ne']
    · have h := (norm_integral_inv_sq_exp_one h0 h1.le hs0).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 (by positivity)) hs_pos.le)
      have hm := mul_le_mul_of_nonneg_left h (div_nonneg h0.le (sub_pos.mpr h1).le)
      refine hm.trans_eq ?_
      field_simp [h0.ne', (sub_pos.mpr h1).ne', hs_pos.ne']
  have hp2 : ‖∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
      min (1 / a - 1 / b) (2 / (a ^ 2 * ‖s‖)) * M := by
    rw [min_mul_of_nonneg _ _ hM_nn]
    have hM2 := hM_sub a b h1.le h2 h3.le
    refine le_min ?_ ?_
    · exact (norm_integral_inv_sq_exp_zero (by linarith) h2 s).trans
        (mul_le_mul_of_nonneg_left hM2 (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) h2)))
    · have h := (norm_integral_inv_sq_exp_one (by linarith) h2 hs0).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by positivity)) hs_pos.le)
      refine h.trans_eq ?_
      field_simp [(by linarith : a ≠ 0), hs_pos.ne']
  have hp3 : ‖((hi / (hi - b) : ℝ) : ℂ) * ∫ v in b..hi, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))‖ ≤
      min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * ‖s‖)) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (sub_pos.mpr h3).le)]
    rw [min_mul_of_nonneg _ _ hM_nn]
    have hM3 := hM_sub b hi (h1.le.trans h2) h3.le le_rfl
    refine le_min ?_ ?_
    · have h := (norm_integral_inv_sq_exp_zero (by linarith) h3.le s).trans
        (mul_le_mul_of_nonneg_left hM3 (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) h3.le)))
      have hm := mul_le_mul_of_nonneg_left h (div_nonneg (by linarith : (0 : ℝ) ≤ hi) (sub_pos.mpr h3).le)
      refine hm.trans_eq ?_
      field_simp [(by linarith : b ≠ 0), (by linarith : hi ≠ 0), (sub_pos.mpr h3).ne']
    · have h := (norm_integral_inv_sq_exp_one (by linarith) h3.le hs0).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 (by positivity)) hs_pos.le)
      have hm := mul_le_mul_of_nonneg_left h (div_nonneg (by linarith : (0 : ℝ) ≤ hi) (sub_pos.mpr h3).le)
      refine hm.trans_eq ?_
      field_simp [(by linarith : b ≠ 0), (sub_pos.mpr h3).ne', hs_pos.ne']
  have hsum : ‖((lo / (a - lo) : ℝ) : ℂ) * (∫ v in lo..a, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) -
        (∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) -
        ((hi / (hi - b) : ℝ) : ℂ) * (∫ v in b..hi, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ)))‖ ≤
      (min (1 / a) (2 / ((a - lo) * lo * ‖s‖)) +
        min (1 / a - 1 / b) (2 / (a ^ 2 * ‖s‖)) +
        min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * ‖s‖))) * M := by
    have ht1 := norm_sub_le
      (((lo / (a - lo) : ℝ) : ℂ) * (∫ v in lo..a, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))) -
        (∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))))
      (((hi / (hi - b) : ℝ) : ℂ) * (∫ v in b..hi, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))))
    have ht2 := norm_sub_le
      (((lo / (a - lo) : ℝ) : ℂ) * (∫ v in lo..a, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ))))
      (∫ v in a..b, ((v ^ 2 : ℝ)⁻¹ : ℂ) * Complex.exp (s * (v : ℂ)))
    linarith
  have hfin := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hs_pos.le)
  refine hfin.trans_eq ?_
  ring
end SwitchedWindowProto
namespace SwitchedMomentsProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
theorem integral_even_eq_two_mul_Ioi (f : ℝ → ℝ) (hf : Integrable (fun t : ℝ => f |t|)) :
    ∫ t : ℝ, f |t| = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
  have h1 : (∫ t : ℝ, f |t|) = (∫ t in Set.Iic (0 : ℝ), f |t|) + ∫ t in Set.Ioi (0 : ℝ), f |t| := by
    have h := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf
    rw [compl_Iic] at h
    exact h.symm
  have hpos : ∫ t in Set.Ioi (0 : ℝ), f |t| = ∫ t in Set.Ioi (0 : ℝ), f t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]
  have hneg : ∫ t in Set.Iic (0 : ℝ), f |t| = ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hIio : (Set.Iic (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) := by
      rw [ae_eq_set]
      have h1' : Set.Iic (0 : ℝ) \ Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ) := by
        intro x hx; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt] at hx
        exact le_antisymm hx.1 hx.2
      have h2' : Set.Iio (0 : ℝ) \ Set.Iic (0 : ℝ) = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        intro h; linarith [h.1, h.2]
      exact ⟨measure_mono_null h1' (measure_singleton 0), by rw [h2', measure_empty]⟩
    rw [setIntegral_congr_set hIio,
        ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator f t) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t < 0
    · have hnt : 0 < -t := neg_pos.mpr ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mem_Ioi.mpr hnt), abs_of_neg ht]
    · have hnt : ¬ 0 < -t := by linarith
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hnt)]
  rw [h1, hneg, hpos]
  ring
theorem arctan_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let g : ℝ → ℝ := fun u => Real.arctan u - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7)
  have hd : ∀ u : ℝ, HasDerivAt g (u ^ 8 / (1 + u ^ 2)) u := fun u => by
    have h1 := Real.hasDerivAt_arctan u
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := by
      have hall := (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const (3 : ℝ))).add
        ((hasDerivAt_pow 5 u).div_const (5 : ℝ))).sub ((hasDerivAt_pow 7 u).div_const (7 : ℝ))
      refine hall.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      ring
    have hsub := h1.sub h2
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    have hpos : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u _ => by rw [(hd u).deriv]; positivity)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at h0; simp only [Real.arctan_zero] at h0; linarith
theorem arctan_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let g : ℝ → ℝ := fun u => (u - u ^ 3 / 3 + u ^ 5 / 5) - Real.arctan u
  have hd : ∀ u : ℝ, HasDerivAt g (u ^ 6 / (1 + u ^ 2)) u := fun u => by
    have h1 := Real.hasDerivAt_arctan u
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 3 + t ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := by
      have hall := ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const (3 : ℝ))).add
        ((hasDerivAt_pow 5 u).div_const (5 : ℝ))
      refine hall.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      ring
    have hsub := h2.sub h1
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    have hpos : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u _ => by rw [(hd u).deriv]; positivity)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at h0; simp only [Real.arctan_zero] at h0; linarith
theorem arctan_add_arctan_inv {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  let g : ℝ → ℝ := fun u => Real.arctan u + Real.arctan u⁻¹
  have hdg : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 u := fun u hu => by
    have hu0 : u ≠ 0 := hu.ne'
    have hadd := (Real.hasDerivAt_arctan u).add ((Real.hasDerivAt_arctan u⁻¹).comp u (hasDerivAt_inv hu0))
    refine hadd.congr_deriv ?_
    have hp1 : 1 + u ^ 2 ≠ 0 := by positivity
    have hp2 : 1 + (u⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [hu0, hp1, hp2]; ring
  have hconst : g x = g 1 :=
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hdg u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hdg u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hu)]
        simp)
      hx (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
  dsimp [g] at hconst; rw [inv_one, Real.arctan_one] at hconst; linarith
def atanLBQ (q : ℚ) : ℚ :=
  if q ≤ 1 then q - q ^ 3 / 3 + q ^ 5 / 5 - q ^ 7 / 7
  else (31415 / 10000 : ℚ) / 2 - (q⁻¹ - (q⁻¹) ^ 3 / 3 + (q⁻¹) ^ 5 / 5)
theorem atanLBQ_le_arctan {q : ℚ} (hq : 0 ≤ q) :
    (atanLBQ q : ℝ) ≤ Real.arctan (q : ℝ) := by
  unfold atanLBQ
  split_ifs with h1
  · push_cast; exact arctan_ge_poly7 (by exact_mod_cast hq)
  · have hqpos : (0 : ℝ) < (q : ℝ) := by
      have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_not_ge h1
      linarith
    have hsum := arctan_add_arctan_inv hqpos
    have hup := arctan_le_poly5 (inv_nonneg.mpr hqpos.le)
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    push_cast; linarith
theorem integrableOn_and_integral_Ioi_log_div_sq {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => Real.log (4 + t) / (4 + t) ^ 2) (Set.Ioi T) ∧
    ∫ t in Set.Ioi T, Real.log (4 + t) / (4 + t) ^ 2 = (Real.log (4 + T) + 1) / (4 + T) := by
  let F : ℝ → ℝ := fun t => -((Real.log (4 + t) + 1) / (4 + t))
  have hderiv : ∀ t ∈ Set.Ici T, HasDerivAt F (Real.log (4 + t) / (4 + t) ^ 2) t := fun t ht => by
    have h4 : 0 < 4 + t := by linarith [Set.mem_Ici.mp ht]
    have h4x : HasDerivAt (fun x : ℝ => 4 + x) 1 t := (hasDerivAt_id t).const_add 4
    have hlog : HasDerivAt (fun x : ℝ => Real.log (4 + x)) (4 + t)⁻¹ t := by
      have h := (Real.hasDerivAt_log h4.ne').comp t h4x
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      ring
    have hdiv := ((hlog.add_const (1 : ℝ)).div h4x h4.ne').neg
    refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    field_simp [h4.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1) |>.tendsto_div_nhds_zero
    have h2 : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hadd : Tendsto (fun u : ℝ => -((Real.log u + 1) / u)) atTop (𝓝 0) := by
      have h := (h1.add h2).neg; simp only [add_zero, neg_zero] at h
      exact h.congr fun u => by ring
    exact hadd.comp (tendsto_atTop_add_const_left atTop (4 : ℝ) tendsto_id)
  have hint : IntegrableOn (fun t : ℝ => Real.log (4 + t) / (4 + t) ^ 2) (Set.Ioi T) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t ht => div_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (sq_nonneg _)) hlim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  exact ⟨hint, by simpa [F] using heq⟩
theorem integrableOn_and_integral_Ioi_log_sq_div_sq {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (Real.log (4 + t)) ^ 2 / (4 + t) ^ 2) (Set.Ioi T) ∧
    ∫ t in Set.Ioi T, (Real.log (4 + t)) ^ 2 / (4 + t) ^ 2 =
      ((Real.log (4 + T)) ^ 2 + 2 * Real.log (4 + T) + 2) / (4 + T) := by
  let F : ℝ → ℝ := fun t => -(((Real.log (4 + t)) ^ 2 + 2 * Real.log (4 + t) + 2) / (4 + t))
  have hderiv : ∀ t ∈ Set.Ici T, HasDerivAt F ((Real.log (4 + t)) ^ 2 / (4 + t) ^ 2) t := fun t ht => by
    have h4 : 0 < 4 + t := by linarith [Set.mem_Ici.mp ht]
    have h4x : HasDerivAt (fun x : ℝ => 4 + x) 1 t := (hasDerivAt_id t).const_add 4
    have hlog : HasDerivAt (fun x : ℝ => Real.log (4 + x)) (4 + t)⁻¹ t := by
      have h := (Real.hasDerivAt_log h4.ne').comp t h4x
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      ring
    have hnum : HasDerivAt (fun x : ℝ => (Real.log (4 + x)) ^ 2 + 2 * Real.log (4 + x) + 2)
        ((2 * Real.log (4 + t) + 2) * (4 + t)⁻¹) t := by
      have hall := ((hlog.pow 2).add (hlog.const_mul (2 : ℝ))).add_const (2 : ℝ)
      refine hall.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      ring
    have hdiv := (hnum.div h4x h4.ne').neg
    refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
    field_simp [h4.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hhalf := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    have hsq : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
      have hm := hhalf.mul hhalf; simp only [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      rw [← mul_div_mul_comm, ← sq, ← Real.rpow_add hu]; norm_num
    have h1 : Tendsto (fun u : ℝ => 2 * (Real.log u / u)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1) |>.tendsto_div_nhds_zero).const_mul (2 : ℝ)
      simpa [Real.rpow_one] using h
    have h2 : Tendsto (fun u : ℝ => (2 : ℝ) / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hadd : Tendsto (fun u : ℝ => -(((Real.log u) ^ 2 + 2 * Real.log u + 2) / u)) atTop (𝓝 0) := by
      have h := ((hsq.add h1).add h2).neg; simp only [add_zero, neg_zero] at h
      exact h.congr fun u => by ring
    exact hadd.comp (tendsto_atTop_add_const_left atTop (4 : ℝ) tendsto_id)
  have hint : IntegrableOn (fun t : ℝ => (Real.log (4 + t)) ^ 2 / (4 + t) ^ 2) (Set.Ioi T) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) hlim
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  exact ⟨hint, by simpa [F] using heq⟩
theorem integral_inv_sq_mul_log_pow_le (k : ℕ) (hk : k = 1 ∨ k = 2)
    (m : ℕ) (hm : 1 ≤ m) (tg lg : ℕ → ℚ)
    (ht0 : tg 0 = 0)
    (hmono : ∀ i < m, tg i < tg (i + 1) ∧ lg i ≤ lg (i + 1))
    (hlog : ∀ i ≤ m, 0 ≤ lg i ∧ Real.log (4 + (tg i : ℝ)) ≤ (lg i : ℝ)) :
    let a : ℝ := 193 / 100
    let T : ℝ := (tg m : ℝ)
    let LT : ℝ := (lg m : ℝ)
    let stepSum : ℝ :=
      (LT ^ k) * (Real.pi / 2) -
        ∑ i ∈ Finset.range (m - 1),
          ((lg (i + 2) : ℝ) ^ k - (lg (i + 1) : ℝ) ^ k) *
            (atanLBQ (tg (i + 1) / (193 / 100 : ℚ)) : ℝ)
    (∫ t : ℝ, (Real.log (4 + |t|)) ^ k / (a ^ 2 + t ^ 2)) ≤
      2 * (stepSum / a +
        ((4 + T) / T) ^ 2 *
          (if k = 1 then (LT + 1) / (4 + T) else (LT ^ 2 + 2 * LT + 2) / (4 + T))) := by
  intro a T LT stepSum
  have ha : 0 < a := by dsimp [a]; norm_num
  have htg_nn : ∀ i ≤ m, (0 : ℚ) ≤ tg i := by
    intro i hi
    induction i with
    | zero => rw [ht0]
    | succ i ih => exact (ih (by omega)).trans (hmono i (by omega)).1.le
  have hT_pos : 0 < T := by
    have hpos : ∀ j, 1 ≤ j → j ≤ m → (0 : ℚ) < tg j := by
      intro j hj1 hjm
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hj0 : j = 0
        · subst hj0; rw [← ht0]; exact (hmono 0 (by omega)).1
        · exact (ih (by omega) (by omega)).trans (hmono j (by omega)).1
    dsimp [T]; exact_mod_cast hpos m hm le_rfl
  have hf_cont : Continuous (fun t : ℝ => (Real.log (4 + |t|)) ^ k / (a ^ 2 + t ^ 2)) := by
    refine Continuous.div ?_ (continuous_const.add (continuous_pow 2))
      (fun t => show a ^ 2 + t ^ 2 ≠ 0 by positivity)
    exact ((continuous_const.add continuous_abs).log fun t =>
      show (4 : ℝ) + |t| ≠ 0 by have := abs_nonneg t; linarith).pow k
  have hf_tail_dom : ∀ t ∈ Set.Ioi T,
      (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) ≤
        ((4 + T) / T) ^ 2 * ((Real.log (4 + t)) ^ k / (4 + t) ^ 2) := by
    intro t ht
    have htT : T < t := ht
    have h4T : 0 < 4 + T := by linarith
    have h4t : 0 < 4 + t := by linarith
    have hratio : (T / (4 + T)) * (4 + t) ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h4T]
      nlinarith
    have hsq : (T / (4 + T)) ^ 2 * (4 + t) ^ 2 ≤ a ^ 2 + t ^ 2 := by
      have h1 : ((T / (4 + T)) * (4 + t)) ^ 2 ≤ t ^ 2 := by
        nlinarith [mul_nonneg (div_nonneg hT_pos.le h4T.le) h4t.le]
      nlinarith
    have hnum_nn : 0 ≤ (Real.log (4 + t)) ^ k := pow_nonneg (Real.log_nonneg (by linarith)) k
    have hden_pos : 0 < (T / (4 + T)) ^ 2 * (4 + t) ^ 2 := by positivity
    have h1 := div_le_div_of_nonneg_left hnum_nn hden_pos hsq
    refine h1.trans_eq ?_
    field_simp [hT_pos.ne', h4T.ne', h4t.ne']
  have htail_base : IntegrableOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (4 + t) ^ 2) (Set.Ioi T) := by
    rcases hk with rfl | rfl
    · simpa [pow_one] using (integrableOn_and_integral_Ioi_log_div_sq hT_pos).1
    · exact (integrableOn_and_integral_Ioi_log_sq_div_sq hT_pos).1
  have hf_int_Ioi_T : IntegrableOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) (Set.Ioi T) :=
    (htail_base.const_mul (((4 + T) / T) ^ 2)).mono'
      ((hf_cont.continuousOn.congr fun t ht => by rw [abs_of_pos (hT_pos.trans ht)]).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg (Real.log_nonneg (by linarith [hT_pos.trans ht])) k) (by positivity))]
        exact hf_tail_dom t ht)
  have hf_int_Ioc : IntegrableOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) (Set.Ioc 0 T) :=
    (hf_cont.continuousOn.congr fun t ht => by rw [abs_of_nonneg ht.1]).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf_int_Ioi : IntegrableOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT_pos.le]
    exact hf_int_Ioc.union hf_int_Ioi_T
  have hf_int_univ : Integrable (fun t : ℝ => (Real.log (4 + |t|)) ^ k / (a ^ 2 + t ^ 2)) := by
    have hpos : IntegrableOn (fun t : ℝ => (Real.log (4 + |t|)) ^ k / (a ^ 2 + t ^ 2)) (Set.Ioi 0) :=
      hf_int_Ioi.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
    have hneg : IntegrableOn (fun t : ℝ => (Real.log (4 + |t|)) ^ k / (a ^ 2 + t ^ 2)) (Set.Iio 0) := by
      have hc : IntegrableOn (fun t : ℝ => (Real.log (4 + |-t|)) ^ k / (a ^ 2 + (-t) ^ 2)) (Set.Iio 0) := by
        simpa [neg_Ioi, neg_zero] using hpos.comp_neg
      exact hc.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
    have hunion : (Set.univ : Set ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
      rw [ae_eq_set]
      have h1' : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) ⊆ ({0} : Set ℝ) := by
        intro x hx; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          true_and, not_or, not_lt] at hx
        exact le_antisymm hx.2 hx.1
      exact ⟨measure_mono_null h1' (measure_singleton 0), by simp⟩
    rw [← integrableOn_univ]
    exact (hneg.union hpos).congr_set_ae hunion
  have heven : (∫ t : ℝ, (Real.log (4 + |t|)) ^ k / (a ^ 2 + t ^ 2)) =
      2 * ∫ t in Set.Ioi (0 : ℝ), (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) := by
    have h := integral_even_eq_two_mul_Ioi (fun u : ℝ => (Real.log (4 + u)) ^ k / (a ^ 2 + u ^ 2))
      (by simpa [sq_abs] using hf_int_univ)
    simpa [sq_abs] using h
  rw [heven]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) =
      (∫ t in Set.Ioc 0 T, (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) +
      ∫ t in Set.Ioi T, (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int_Ioc hf_int_Ioi_T,
        Set.Ioc_union_Ioi_eq_Ioi hT_pos.le]
  rw [hsplit]
  refine add_le_add ?_ ?_
  ·
    rw [← intervalIntegral.integral_of_le hT_pos.le]
    have hseg_le : ∀ i < m,
        ∫ t in (tg i : ℝ)..(tg (i + 1) : ℝ), (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) ≤
          ((lg (i + 1) : ℝ) ^ k) *
            ((Real.arctan ((tg (i + 1) : ℝ) / a) - Real.arctan ((tg i : ℝ) / a)) / a) := by
      intro i hi
      have hlt : (tg i : ℝ) ≤ (tg (i + 1) : ℝ) := by exact_mod_cast (hmono i hi).1.le
      have hnn : (0 : ℝ) ≤ (tg i : ℝ) := by exact_mod_cast htg_nn i (by omega)
      have hlog_hi := hlog (i + 1) (by omega)
      have hpt : ∀ t ∈ Set.Icc (tg i : ℝ) (tg (i + 1) : ℝ),
          (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) ≤
            ((lg (i + 1) : ℝ) ^ k) * (a ^ 2 + t ^ 2)⁻¹ := by
        intro t ht
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hlt_log : Real.log (4 + t) ≤ Real.log (4 + (tg (i + 1) : ℝ)) :=
          Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
        exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1])) (hlt_log.trans hlog_hi.2) k
      have hci1 : IntervalIntegrable (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) volume
          (tg i : ℝ) (tg (i + 1) : ℝ) := by
        have hc : ContinuousOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2))
            (Set.uIcc (tg i : ℝ) (tg (i + 1) : ℝ)) := by
          rw [Set.uIcc_of_le hlt]
          exact hf_cont.continuousOn.congr fun t ht => by
            dsimp only; rw [abs_of_nonneg (hnn.trans ht.1)]
        exact hc.intervalIntegrable
      have hci2 : IntervalIntegrable (fun t : ℝ => ((lg (i + 1) : ℝ) ^ k) * (a ^ 2 + t ^ 2)⁻¹) volume
          (tg i : ℝ) (tg (i + 1) : ℝ) :=
        ((continuous_const.mul ((continuous_const.add (continuous_pow 2)).inv₀
          (fun t => show a ^ 2 + t ^ 2 ≠ 0 by positivity)))).intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hlt hci1 hci2 hpt
      have heval : ∫ t in (tg i : ℝ)..(tg (i + 1) : ℝ), (a ^ 2 + t ^ 2)⁻¹ =
          (Real.arctan ((tg (i + 1) : ℝ) / a) - Real.arctan ((tg i : ℝ) / a)) / a := by
        have hderiv : ∀ t ∈ Set.uIcc (tg i : ℝ) (tg (i + 1) : ℝ),
            HasDerivAt (fun x => Real.arctan (x / a) / a) (a ^ 2 + t ^ 2)⁻¹ t := fun t _ => by
          have h1 := ((hasDerivAt_id t).div_const a).arctan.div_const a
          refine h1.congr_deriv ?_
          have hpos : a ^ 2 + t ^ 2 ≠ 0 := by positivity
          have h1p : 1 + (t / a) ^ 2 ≠ 0 := by positivity
          simp only [id_eq]; field_simp [ha.ne', hpos, h1p]
        have hc : Continuous (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ (fun t => show a ^ 2 + t ^ 2 ≠ 0 by positivity)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]; ring
      rw [intervalIntegral.integral_const_mul, heval] at hle
      exact hle
    have htel : ∀ r ≤ m,
        ∫ t in (0 : ℝ)..(tg r : ℝ), (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) =
          ∑ i ∈ Finset.range r,
            ∫ t in (tg i : ℝ)..(tg (i + 1) : ℝ), (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2) := by
      intro r hr
      induction r with
      | zero => rw [ht0]; simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hnn : (0 : ℝ) ≤ (tg r : ℝ) := by exact_mod_cast htg_nn r (by omega)
        have hlt : (tg r : ℝ) ≤ (tg (r + 1) : ℝ) := by exact_mod_cast (hmono r (by omega)).1.le
        have h1 : IntervalIntegrable (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) volume
            (0 : ℝ) (tg r : ℝ) := by
          have hc : ContinuousOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2))
              (Set.uIcc (0 : ℝ) (tg r : ℝ)) := by
            rw [Set.uIcc_of_le hnn]
            exact hf_cont.continuousOn.congr fun t ht => by dsimp only; rw [abs_of_nonneg ht.1]
          exact hc.intervalIntegrable
        have h2 : IntervalIntegrable (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) volume
            (tg r : ℝ) (tg (r + 1) : ℝ) := by
          have hc : ContinuousOn (fun t : ℝ => (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2))
              (Set.uIcc (tg r : ℝ) (tg (r + 1) : ℝ)) := by
            rw [Set.uIcc_of_le hlt]
            exact hf_cont.continuousOn.congr fun t ht => by dsimp only; rw [abs_of_nonneg (hnn.trans ht.1)]
          exact hc.intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    dsimp [T]; rw [htel m le_rfl]
    have hsum_le : (∑ i ∈ Finset.range m,
          ∫ t in (tg i : ℝ)..(tg (i + 1) : ℝ), (Real.log (4 + t)) ^ k / (a ^ 2 + t ^ 2)) ≤
        (∑ i ∈ Finset.range m,
          ((lg (i + 1) : ℝ) ^ k) *
            (Real.arctan ((tg (i + 1) : ℝ) / a) - Real.arctan ((tg i : ℝ) / a))) / a := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_div_assoc]
      exact hseg_le i (Finset.mem_range.mp hi)
    refine hsum_le.trans (div_le_div_of_nonneg_right ?_ ha.le)
    let Lf : ℕ → ℝ := fun j => (lg j : ℝ) ^ k
    let Af : ℕ → ℝ := fun j => Real.arctan ((tg j : ℝ) / a)
    have hA0 : Af 0 = 0 := by dsimp [Af]; rw [ht0]; simp
    have habel : ∀ r : ℕ,
        ∑ i ∈ Finset.range (r + 1), Lf (i + 1) * (Af (i + 1) - Af i) =
          Lf (r + 1) * Af (r + 1) - Lf 1 * Af 0 -
            ∑ i ∈ Finset.range r, (Lf (i + 2) - Lf (i + 1)) * Af (i + 1) := by
      intro r; induction r with
      | zero => simp; ring
      | succ r ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    change ∑ i ∈ Finset.range ((m - 1) + 1), Lf (i + 1) * (Af (i + 1) - Af i) ≤ stepSum
    rw [habel (m - 1), hA0, mul_zero, sub_zero]
    dsimp [stepSum]
    have hLlast : Lf ((m - 1) + 1) = LT ^ k := by dsimp [Lf, LT]; rw [← hm1]
    have hLT_nn : 0 ≤ LT ^ k := pow_nonneg (by dsimp [LT]; exact_mod_cast (hlog m le_rfl).1) k
    have htop : Lf ((m - 1) + 1) * Af ((m - 1) + 1) ≤ (LT ^ k) * (Real.pi / 2) := by
      rw [hLlast]; exact mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le hLT_nn
    have hbot : ∑ i ∈ Finset.range (m - 1),
          ((lg (i + 2) : ℝ) ^ k - (lg (i + 1) : ℝ) ^ k) *
            (atanLBQ (tg (i + 1) / (193 / 100 : ℚ)) : ℝ) ≤
        ∑ i ∈ Finset.range (m - 1), (Lf (i + 2) - Lf (i + 1)) * Af (i + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi2 : i + 1 < m := by have := Finset.mem_range.mp hi; omega
      have hdiff_nn : 0 ≤ Lf (i + 2) - Lf (i + 1) := by
        dsimp [Lf]
        have hnn1 : (0 : ℝ) ≤ (lg (i + 1) : ℝ) := by exact_mod_cast (hlog (i + 1) (by omega)).1
        have hle12 : (lg (i + 1) : ℝ) ≤ (lg (i + 2) : ℝ) := by exact_mod_cast (hmono (i + 1) hi2).2
        linarith [pow_le_pow_left₀ hnn1 hle12 k]
      have hatan_le : (atanLBQ (tg (i + 1) / (193 / 100 : ℚ)) : ℝ) ≤ Af (i + 1) := by
        have hqnn : (0 : ℚ) ≤ tg (i + 1) / (193 / 100 : ℚ) :=
          div_nonneg (htg_nn (i + 1) (by omega)) (by norm_num)
        have h := atanLBQ_le_arctan hqnn
        dsimp [Af, a]; simpa [Rat.cast_div] using h
      exact mul_le_mul_of_nonneg_left hatan_le hdiff_nn
    linarith
  ·
    have hmono_int := setIntegral_mono_on hf_int_Ioi_T (htail_base.const_mul (((4 + T) / T) ^ 2))
      measurableSet_Ioi hf_tail_dom
    rw [integral_const_mul] at hmono_int
    refine hmono_int.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hlast_log := hlog m le_rfl
    have hlog_nn : 0 ≤ Real.log (4 + T) := Real.log_nonneg (by linarith)
    rcases hk with rfl | rfl
    · simp only [pow_one, ite_true]
      rw [(integrableOn_and_integral_Ioi_log_div_sq hT_pos).2]
      exact div_le_div_of_nonneg_right (by linarith [hlast_log.2]) (by linarith)
    · simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
      rw [(integrableOn_and_integral_Ioi_log_sq_div_sq hT_pos).2]
      exact div_le_div_of_nonneg_right (by nlinarith [hlast_log.2]) (by linarith)
def expTaylor14 (q : ℚ) : ℚ :=
  (Finset.range 14).sum fun j => q ^ j / (Nat.factorial j : ℚ)
theorem log_le_of_expTaylor14 {x : ℚ} {q : ℚ} (hx : 0 < x) (hq : 0 ≤ q)
    (h : x ≤ expTaylor14 q) : Real.log (x : ℝ) ≤ (q : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [Real.log_le_iff_le_exp hxR]
  have h1 : (x : ℝ) ≤ (expTaylor14 q : ℝ) := by exact_mod_cast h
  have h2 : (expTaylor14 q : ℝ) ≤ Real.exp (q : ℝ) := by
    unfold expTaylor14; push_cast
    exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hq) 14
  exact h1.trans h2
end SwitchedMomentsProto
